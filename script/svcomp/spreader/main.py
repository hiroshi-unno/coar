#!/usr/bin/env python3
"""
Spreader - Benchmark Execution and Google Spreadsheet Update Tool
"""

import argparse
import json
import subprocess
import sys
import time
import yaml
from pathlib import Path
from typing import Dict, List, Optional, Tuple, Set
from concurrent.futures import ThreadPoolExecutor, as_completed
from threading import Lock
from spreadsheet_manager import SpreadsheetManager
from gspread.exceptions import APIError


# Config file for default spreadsheet ID
CONFIG_FILE = Path(__file__).parent / '.spreader_config.json'

# Target properties
TARGET_PROPERTIES = [
    'no-overflow.prp',
    'termination.prp',
    'unreach-call.prp',
    'valid-memcleanup.prp',
    'valid-memsafety.prp'
]

# Color mapping for results
COLORS = {
    'N/A': None,  # No color
    'N/C': {'red': 1.0, 'green': 0.9, 'blue': 0.9},  # Light red
    'Pass': {'red': 0.85, 'green': 1.0, 'blue': 0.85},  # Green
    'Fail': {'red': 1.0, 'green': 0.85, 'blue': 0.85},  # Red
    'timeout': {'red': 1.0, 'green': 1.0, 'blue': 0.85},  # Yellow
    'Unknown': {'red': 0.95, 'green': 0.95, 'blue': 0.95},  # Light gray
    'Error': {'red': 1.0, 'green': 0.7, 'blue': 0.7},  # Dark red
}

# Valid status values
VALID_STATUSES = ['Pass', 'Fail', 'Error', 'timeout', 'N/C']


def load_config() -> Dict:
    """Load configuration from file"""
    if CONFIG_FILE.exists():
        try:
            with open(CONFIG_FILE, 'r') as f:
                return json.load(f)
        except Exception:
            return {}
    return {}


def save_config(config: Dict):
    """Save configuration to file"""
    try:
        with open(CONFIG_FILE, 'w') as f:
            json.dump(config, f, indent=2)
    except Exception as e:
        print(f"Warning: Failed to save configuration file: {e}")


def get_default_spreadsheet_id() -> Optional[str]:
    """Get default spreadsheet ID from config file"""
    config = load_config()
    return config.get('default_spreadsheet_id')


def set_default_spreadsheet_id(spreadsheet_id: str):
    """Set default spreadsheet ID in config file"""
    config = load_config()
    config['default_spreadsheet_id'] = spreadsheet_id
    save_config(config)
    print(f"Default spreadsheet ID saved: {spreadsheet_id}")


def check_docker_image_exists(image_name: str) -> bool:
    """Check if Docker image exists"""
    try:
        result = subprocess.run(
            ['docker', 'image', 'inspect', image_name],
            capture_output=True,
            text=True,
            timeout=10
        )
        return result.returncode == 0
    except Exception:
        return False


def get_property_column_index(prop_name: str) -> Optional[int]:
    """Get the column index for a property (0-based)"""
    if prop_name not in TARGET_PROPERTIES:
        return None
    
    prop_index = TARGET_PROPERTIES.index(prop_name)
    return 3 + (prop_index * 2)


def get_input_file_from_yml(yml_path: Path) -> Optional[str]:
    """Get the actual input file name from yml file"""
    try:
        with open(yml_path, 'r') as f:
            data = yaml.safe_load(f)
        return data.get('input_files', '')
    except Exception:
        return None


class BatchUpdater:
    """Batch updates to reduce API calls"""
    def __init__(self, worksheet, batch_size: int = 10):
        self.worksheet = worksheet
        self.batch_size = batch_size
        self.pending_updates = []
        self.pending_formats = []
    
    def add_update(self, row: int, col: int, result: str, time_sec: float):
        """Add an update to the batch"""
        result_col_letter = chr(ord('A') + col)
        time_col_letter = chr(ord('A') + col + 1)
        
        time_str = f'{time_sec:.2f}' if time_sec >= 0 else ''
        
        self.pending_updates.append({
            'range': f'{result_col_letter}{row}',
            'values': [[result]]
        })
        self.pending_updates.append({
            'range': f'{time_col_letter}{row}',
            'values': [[time_str]]
        })
        
        if result in COLORS and COLORS[result] is not None:
            self.pending_formats.append({
                'range': f'{result_col_letter}{row}',
                'format': {'backgroundColor': COLORS[result]}
            })
    
    def flush(self, retry_count: int = 5, wait_after_flush: float = 3.0):
        """Flush all pending updates with retry on rate limit"""
        if not self.pending_updates:
            return
        
        for attempt in range(retry_count):
            try:
                count = len(self.pending_updates) // 2
                
                for i, update in enumerate(self.pending_updates):
                    self.worksheet.update(values=update['values'], range_name=update['range'])
                    
                    if (i + 1) % 5 == 0:
                        time.sleep(1.2)
                
                if self.pending_formats:
                    for fmt in self.pending_formats:
                        self.worksheet.format(fmt['range'], fmt['format'])
                
                print(f"    ✓ Updated {count} results.")
                self.pending_updates = []
                self.pending_formats = []
                
                if wait_after_flush > 0:
                    time.sleep(wait_after_flush)
                
                return
                
            except APIError as e:
                if '429' in str(e) or 'Quota exceeded' in str(e):
                    if attempt < retry_count - 1:
                        wait_time = (2 ** attempt) * 15
                        print(f"    ⚠ Rate limit detected, waiting for {wait_time} seconds... (Attempt {attempt+1}/{retry_count})")
                        time.sleep(wait_time)
                    else:
                        print(f"    ✗ Rate limit exceeded even after {retry_count} retries.")
                        with open('/tmp/failed_updates.json', 'w') as f:
                            json.dump({
                                'updates': self.pending_updates,
                                'formats': self.pending_formats
                            }, f, indent=2)
                        print(f"    Failed updates saved to /tmp/failed_updates.json")
                        raise
                else:
                    print(f"    ✗ API error: {e}")
                    raise


def run_benchmark_in_docker(
    docker_image: str,
    input_file: Path,
    property_file: Path,
    bench_dir: Path,
    timeout: int = 300
) -> Tuple[str, float, str, str]:
    """Run a single benchmark in Docker and return (verdict, time, stdout, stderr)"""
    
    # Calculate relative paths
    rel_input = input_file.relative_to(bench_dir)
    rel_property = property_file.relative_to(bench_dir)
    
    # Docker command
    cmd = [
        'docker', 'run', '--rm',
        '-v', f'{bench_dir}:/bench:ro',
        '-w', '/bench',
        docker_image,
        'bash', '-c',
        f'/opt/coar/helpers/solver.sh --property=/bench/{rel_property} /bench/{rel_input}'
    ]
    
    start_time = time.time()
    
    try:
        result = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout
        )
        execution_time = time.time() - start_time
        
        stdout = result.stdout.strip()
        stderr = result.stderr.strip()
        first_line = stdout.split('\n')[0].strip().upper() if stdout else ''
        
        # Check for specific error patterns
        full_output = stdout + '\n' + stderr
        
        if first_line in ['YES', 'TRUE']:
            verdict = 'Pass'
        elif first_line in ['NO', 'FALSE']:
            verdict = 'Fail'
        elif first_line in ['UNKNOWN', 'MAYBE']:
            verdict = 'Unknown'
        elif first_line == 'TIMEOUT' or 'TIMEOUT' in stdout:
            verdict = 'timeout'
        elif 'syntax error' in full_output.lower():
            # Syntax errors indicate unsupported constructs
            verdict = 'Unknown'
        elif 'uncaught exception' in full_output.lower():
            # Uncaught exceptions are typically parsing/analysis errors
            verdict = 'Unknown'
        elif result.returncode != 0:
            verdict = 'Error'
        elif not stdout and not stderr:
            verdict = 'Error'
        else:
            verdict = 'Unknown'
        
        return verdict, execution_time, result.stdout, result.stderr
        
    except subprocess.TimeoutExpired:
        execution_time = time.time() - start_time
        return 'timeout', execution_time, '', 'Actual Timeout'
    except Exception as e:
        execution_time = time.time() - start_time
        return 'Error', execution_time, '', str(e)


def main():
    parser = argparse.ArgumentParser(
        description='Benchmark Execution and Google Spreadsheet Update Tool',
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""
Usage examples:
  # Basic execution
  %(prog)s --property termination.prp --limit 10 --timeout 30 --jobs 4

  # Execute multiple properties
  %(prog)s --property termination.prp unreach-call.prp --limit 100 --jobs 8

  # Specify multiple sets
  %(prog)s --property termination.prp --set ControlFlow Arrays --limit 50

  # Execute only specific statuses
  %(prog)s --property termination.prp --exec N/C --jobs 10

  # Skip specific statuses
  %(prog)s --property termination.prp --skip Pass Fail --jobs 10

  # Set default spreadsheet ID
  %(prog)s --set-default-spreadsheet YOUR_SPREADSHEET_ID

  # Specify Docker image
  %(prog)s --property termination.prp --docker-image myimage:tag
        """
    )
    
    # Spreadsheet settings
    parser.add_argument('--spreadsheet-id', type=str,
                       help='Spreadsheet ID (uses default if not specified)')
    parser.add_argument('--set-default-spreadsheet', type=str, metavar='ID',
                       help='Set default spreadsheet ID and exit')
    parser.add_argument('--sheet-name', type=str, default='Benchmark Matrix',
                       help='Sheet name (default: Benchmark Matrix)')
    
    # Benchmark settings
    parser.add_argument('--bench-dir', type=Path,
                       default=Path(__file__).resolve().parent.parent / 'bench-defs' / 'sv-benchmarks' / 'c',
                       help='Benchmark directory path')
    parser.add_argument('--property', type=str, nargs='+', required=False,
                       help='Property file (multiple allowed, e.g., termination.prp unreach-call.prp)')
    parser.add_argument('--set', type=str, nargs='+',
                       help='Set name to filter (multiple allowed, e.g., ControlFlow Arrays)')
    parser.add_argument('--limit', type=int, default=100,
                       help='Number of benchmarks to execute (default: 100)')
    parser.add_argument('--timeout', type=int, default=30,
                       help='Timeout in seconds per benchmark (default: 30)')
    
    # Filter settings
    parser.add_argument('--skip', type=str, nargs='+', choices=VALID_STATUSES,
                       help=f'Statuses to skip (choices: {", ".join(VALID_STATUSES)})')
    parser.add_argument('--exec', type=str, nargs='+', choices=VALID_STATUSES,
                       help=f'Statuses to execute (choices: {", ".join(VALID_STATUSES)})')
    
    # Execution settings
    parser.add_argument('--docker-image', type=str, default='coar:svcomp',
                       help='Docker image name (default: coar:svcomp)')
    parser.add_argument('--jobs', '-j', type=int, default=1,
                       help='Number of parallel jobs (default: 1)')
    parser.add_argument('--batch-size', type=int, default=10,
                       help='Spreadsheet update batch size (default: 10)')
    
    # Other settings
    parser.add_argument('--credentials', type=Path,
                       help='Path to service account JSON credentials')
    parser.add_argument('--verbose', '-v', action='store_true',
                       help='Display solver output')
    
    args = parser.parse_args()
    
    # Handle --set-default-spreadsheet
    if args.set_default_spreadsheet:
        set_default_spreadsheet_id(args.set_default_spreadsheet)
        return
    
    # Validate arguments
    if args.skip and args.exec:
        print("Error: --skip and --exec cannot be specified simultaneously")
        sys.exit(1)
    
    if not args.property:
        print("Error: --property must be specified")
        parser.print_help()
        sys.exit(1)
    
    # Get spreadsheet ID
    spreadsheet_id = args.spreadsheet_id or get_default_spreadsheet_id()
    if not spreadsheet_id:
        print("Error: Spreadsheet ID is not specified")
        print("\nPlease run one of the following:")
        print("  1. Specify ID with --spreadsheet-id option")
        print("  2. Set default ID with --set-default-spreadsheet")
        sys.exit(1)
    
    # Check Docker image
    print(f"Docker image check: {args.docker_image}")
    if not check_docker_image_exists(args.docker_image):
        print(f"\nError: Docker image '{args.docker_image}' not found")
        print("\nPlease run one of the following:")
        print(f"  1. docker pull {args.docker_image}")
        print("  2. Specify correct image name with --docker-image option")
        print("\nAvailable images:")
        try:
            subprocess.run(['docker', 'images'], check=False)
        except Exception:
            pass
        sys.exit(1)
    print(f"  ✓ Docker image found")
    
    try:
        # Initialize spreadsheet manager
        print("\nInitializing spreadsheet manager...")
        manager = SpreadsheetManager(args.credentials)
        
        spreadsheet = manager.client.open_by_key(spreadsheet_id)
        worksheet = spreadsheet.worksheet(args.sheet_name)
        
        print(f"Connected: {spreadsheet.title} / {args.sheet_name}")
        print(f"URL: https://docs.google.com/spreadsheets/d/{spreadsheet_id}")
        
        # Load spreadsheet data
        print("\nLoading spreadsheet data...")
        all_data = worksheet.get_all_values()
        print(f"  {len(all_data)} rows loaded")
        
        # Collect benchmarks to run
        print(f"\nSearching for benchmarks...")
        print(f"  Property: {', '.join(args.property)}")
        if args.set:
            print(f"  Set filter: {', '.join(args.set)}")
        if args.skip:
            print(f"  Skip: {', '.join(args.skip)}")
        if args.exec:
            print(f"  Exec: {', '.join(args.exec)}")
        
        benchmarks_to_run = []
        
        for prop in args.property:
            prop_col = get_property_column_index(prop)
            if prop_col is None:
                print(f"Warning: Property {prop} is not in TARGET_PROPERTIES")
                continue
            
            for i, row in enumerate(all_data[1:], start=2):
                if len(row) < prop_col + 1:
                    continue
                
                # Filter by set name
                if args.set and len(row) >= 1:
                    if row[0] not in args.set:
                        continue
                
                cell_value = row[prop_col] if prop_col < len(row) else ''
                
                # Filter by status
                if args.skip:
                    if cell_value in args.skip:
                        continue
                
                if args.exec:
                    if cell_value not in args.exec:
                        continue
                
                # Check if benchmark is applicable
                if cell_value and cell_value not in ['N/A', '']:
                    if len(row) >= 3:
                        benchmarks_to_run.append({
                            'row': i,
                            'set_name': row[0],
                            'directory': row[1],
                            'benchmark': row[2],
                            'property': prop,
                            'property_col': prop_col,
                            'current_value': cell_value
                        })
                
                if len(benchmarks_to_run) >= args.limit:
                    break
            
            if len(benchmarks_to_run) >= args.limit:
                break
        
        print(f"\n{len(benchmarks_to_run)} benchmarks to run")
        
        if not benchmarks_to_run:
            print("No benchmarks to run")
            sys.exit(0)
        
        # Run benchmarks
        print(f"\n{'='*70}")
        print(f"Running benchmarks")
        print(f"  Docker: {args.docker_image}")
        print(f"  Timeout: {args.timeout} seconds")
        print(f"  Parallelism: {args.jobs}")
        print(f"  Batch: {args.batch_size}")
        print(f"{'='*70}\n")
        
        success_count = 0
        fail_count = 0
        timeout_count = 0
        error_count = 0
        unknown_count = 0
        update_lock = Lock()
        batch_updater = BatchUpdater(worksheet, batch_size=args.batch_size)
        
        def run_single_benchmark(idx: int, bench: Dict) -> Tuple[int, Dict, Optional[Tuple]]:
            """Run a single benchmark and return results"""
            yml_path = args.bench_dir / bench['directory'] / f"{bench['benchmark']}.yml"
            
            if not yml_path.exists():
                return idx, bench, None
            
            input_filename = get_input_file_from_yml(yml_path)
            if not input_filename:
                return idx, bench, None
            
            input_file = args.bench_dir / bench['directory'] / input_filename
            if not input_file.exists():
                return idx, bench, None
            
            property_file = args.bench_dir / 'properties' / bench['property']
            if not property_file.exists():
                return idx, bench, None
            
            verdict, exec_time, stdout, stderr = run_benchmark_in_docker(
                args.docker_image,
                input_file,
                property_file,
                args.bench_dir,
                args.timeout
            )
            
            return idx, bench, (verdict, exec_time, stdout, stderr)
        
        completed = 0
        
        if args.jobs == 1:
            # Sequential execution
            for idx, bench in enumerate(benchmarks_to_run, 1):
                print(f"[{idx}/{len(benchmarks_to_run)}] {bench['property']} - {bench['directory']}/{bench['benchmark']}")
                print(f"  Running... ", end='', flush=True)
                
                idx_result, bench_result, result = run_single_benchmark(idx, bench)
                
                if result is None:
                    print("⚠ Skipping")
                    continue
                
                verdict, exec_time, stdout, stderr = result
                print(f"{verdict} ({exec_time:.2f} seconds)")
                
                if args.verbose:
                    if verdict in ['Error', 'Unknown']:
                        # Show more details for errors and unknowns
                        print(f"    stdout: {stdout[:200]}")
                        if stderr:
                            print(f"    stderr: {stderr[:200]}")
                        # Check for specific error patterns
                        full_output = stdout + '\n' + stderr
                        if 'syntax error' in full_output.lower():
                            print(f"    → Syntax error detected: The solver does not support the contained syntax")
                        elif 'uncaught exception' in full_output.lower():
                            print(f"    → Exception occurred: A parsing/analysis error has occurred")
                    else:
                        print(f"    stdout: {stdout[:100]}")
                        if stderr:
                            print(f"    stderr: {stderr[:100]}")
                
                batch_updater.add_update(bench['row'], bench['property_col'], verdict, exec_time)
                
                if len(batch_updater.pending_updates) >= batch_updater.batch_size * 2:
                    batch_updater.flush()
                
                if verdict == 'Pass':
                    success_count += 1
                elif verdict == 'Fail':
                    fail_count += 1
                elif verdict == 'timeout':
                    timeout_count += 1
                elif verdict == 'Error':
                    error_count += 1
                elif verdict == 'Unknown':
                    unknown_count += 1
        
        else:
            # Parallel execution
            with ThreadPoolExecutor(max_workers=args.jobs) as executor:
                futures = {
                    executor.submit(run_single_benchmark, idx, bench): (idx, bench)
                    for idx, bench in enumerate(benchmarks_to_run, 1)
                }
                
                for future in as_completed(futures):
                    idx, bench = futures[future]
                    
                    try:
                        idx_result, bench_result, result = future.result()
                        
                        with update_lock:
                            completed += 1
                            print(f"[{completed}/{len(benchmarks_to_run)}] {bench['property']} - {bench['directory']}/{bench['benchmark']}")
                            
                            if result is None:
                                print("  ⚠ Skipping")
                                continue
                            
                            verdict, exec_time, stdout, stderr = result
                            print(f"  {verdict} ({exec_time:.2f} seconds)")
                            
                            if args.verbose:
                                if verdict in ['Error', 'Unknown']:
                                    # Show more details for errors and unknowns
                                    print(f"    stdout: {stdout[:200]}")
                                    if stderr:
                                        print(f"    stderr: {stderr[:200]}")
                                    # Check for specific error patterns
                                    full_output = stdout + '\n' + stderr
                                    if 'syntax error' in full_output.lower():
                                        print(f"    → Syntax error detected: The solver does not support the contained syntax")
                                    elif 'uncaught exception' in full_output.lower():
                                        print(f"    → Exception occurred: A parsing/analysis error has occurred")
                                else:
                                    print(f"    stdout: {stdout[:100]}")
                                    if stderr:
                                        print(f"    stderr: {stderr[:100]}")
                            
                            batch_updater.add_update(bench['row'], bench['property_col'], verdict, exec_time)
                            
                            if len(batch_updater.pending_updates) >= batch_updater.batch_size * 2:
                                batch_updater.flush()
                            
                            if verdict == 'Pass':
                                success_count += 1
                            elif verdict == 'Fail':
                                fail_count += 1
                            elif verdict == 'timeout':
                                timeout_count += 1
                            elif verdict == 'Error':
                                error_count += 1
                            elif verdict == 'Unknown':
                                unknown_count += 1
                    
                    except Exception as e:
                        with update_lock:
                            print(f"  ✗ Error: {e}")
        
        # Flush remaining updates
        print()
        batch_updater.flush()
        
        # Summary
        print(f"\n{'='*70}")
        print("Summary:")
        print(f"  Pass:    {success_count}")
        print(f"  Fail:    {fail_count}")
        print(f"  Timeout: {timeout_count}")
        print(f"  Error:   {error_count}")
        print(f"  Unknown: {unknown_count}")
        print(f"  Total:   {len(benchmarks_to_run)}")
        print(f"\n✓ Spreadsheet updates completed!")
        print(f"  URL: https://docs.google.com/spreadsheets/d/{spreadsheet_id}")
        
    except KeyboardInterrupt:
        print("\n\nInterrupted")
        sys.exit(130)
    except Exception as e:
        print(f"Error: {e}")
        import traceback
        traceback.print_exc()
        sys.exit(1)


if __name__ == '__main__':
    main()
