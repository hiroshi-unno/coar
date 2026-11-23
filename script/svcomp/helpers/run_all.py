#!/usr/bin/env python3
"""
Smoke test runner for SV-COMP 2026 verification tools.
This script runs test cases defined in test_manifest.yaml and validates the results.
"""

import argparse
import os
import shutil
import subprocess
import sys
import yaml
from pathlib import Path
from typing import Dict, List, Optional, Tuple
from dataclasses import dataclass
from enum import Enum

class Color:
    """ANSI color codes for terminal output"""
    GREEN = '\033[92m'
    RED = '\033[91m'
    YELLOW = '\033[93m'
    BLUE = '\033[94m'
    MAGENTA = '\033[95m'
    CYAN = '\033[96m'
    BOLD = '\033[1m'
    END = '\033[0m'

class TestResult(Enum):
    """Test result status"""
    PASS = "PASS"
    FAIL = "FAIL"
    ERROR = "ERROR"
    SKIP = "SKIP"

@dataclass
class TestCase:
    """Represents a single test case"""
    file: str
    expected: str
    description: str
    track: str
    property_file: str
    category: str

@dataclass
class TestRun:
    """Result of a test run"""
    test_case: TestCase
    result: TestResult
    actual: Optional[str]
    error_message: Optional[str]
    execution_time: float

def check_docker_environment() -> bool:
    """Check if running inside Docker container"""
    if os.path.exists('/.dockerenv'):
        return True
    
    try:
        with open('/proc/1/cgroup', 'r') as f:
            return 'docker' in f.read()
    except:
        pass
    
    return False

def load_test_manifest(manifest_path: Path) -> Dict:
    """Load test manifest from YAML file"""
    try:
        with open(manifest_path, 'r') as f:
            return yaml.safe_load(f)
    except FileNotFoundError:
        print(f"{Color.RED}Error: Test manifest not found at {manifest_path}{Color.END}")
        sys.exit(1)
    except yaml.YAMLError as e:
        print(f"{Color.RED}Error parsing test manifest: {e}{Color.END}")
        sys.exit(1)

def parse_test_cases(manifest: Dict, track_filter: Optional[str] = None) -> List[TestCase]:
    """Parse test cases from manifest"""
    test_cases = []
    tracks = manifest.get('tracks', {})
    
    for track_name, track_data in tracks.items():
        if track_filter and track_name != track_filter:
            continue
        
        property_file = track_data.get('property')
        category = track_data.get('category')
        
        test_case_list = track_data.get('test_cases', [])
        if test_case_list is None:
            print(f"{Color.YELLOW}Warning: No test cases found for the {track_name} track, skipping.{Color.END}")
            continue
        
        for test_case_data in test_case_list:
            test_cases.append(TestCase(
                file=test_case_data['file'],
                expected=test_case_data['expected'],
                description=test_case_data.get('description', ''),
                track=track_name,
                property_file=property_file,
                category=category
            ))
    
    return test_cases

def run_solver(test_case: TestCase, benchmark_dir: Path, timeout: int = 300, debug: bool = False,
               solver_args: Optional[List[str]] = None) -> Tuple[str, str, int]:
    """Run solver on a test case"""
    test_file = benchmark_dir / test_case.file
    property_path = benchmark_dir / test_case.property_file
    
    if not test_file.exists():
        raise FileNotFoundError(f"Test file not found: {test_file}")
    
    # Determine solver path - try multiple locations
    script_dir = Path(__file__).resolve().parent
    solver_paths = [
        Path('/opt/coar/bin/solver'),           # Standard Docker installation
        Path('/opt/coar/helpers/solver.sh'),    # Alternative Docker path
        Path('/root/coar/bin/solver'),          # test_zip environment
        Path('/root/coar/helpers/solver.sh'),   # test_zip alternative
        script_dir / 'solver.sh',               # Relative to this script
        script_dir.parent / 'bin' / 'solver',   # ../bin/solver
    ]
    
    # A location this user cannot read (/root outside the container) counts as absent.
    def exists(path: Path) -> bool:
        try:
            return path.exists()
        except OSError:
            return False

    solver_cmd = None
    if debug:
        print(f"  Debug: Searching for solver in:")
        for p in solver_paths:
            print(f"    {p}: {'EXISTS' if exists(p) else 'not found'}")
    
    for path in solver_paths:
        if exists(path):
            solver_cmd = str(path.resolve())
            if debug:
                print(f"  Debug: Using solver at: {solver_cmd}")
            break
    
    if not solver_cmd:
        # Try to find in PATH
        solver_in_path = shutil.which('solver')
        if solver_in_path:
            solver_cmd = solver_in_path
        else:
            # Last resort: try ./solver.sh from script directory
            solver_cmd = str(script_dir / 'solver.sh')
    
    cmd = [
        solver_cmd,
        f'--property={property_path}',
        f'--timeout={timeout}',
        *(solver_args or []),
        str(test_file)
    ]
    
    try:
        result = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout + 10,
            cwd=benchmark_dir
        )
        
        return result.stdout.strip(), result.stderr.strip(), result.returncode
    except subprocess.TimeoutExpired:
        return 'TIMEOUT', '', 124
    except FileNotFoundError as e:
        return '', f"solver command not found: {e}", 127
    except Exception as e:
        return '', str(e), 1

def parse_solver_output(stdout: str, stderr: str, returncode: int) -> str:
    """Parse solver output to extract verdict"""
    output = stdout + stderr
    print("=" * 8 + " stdout " + "=" * 8, file=sys.stderr)
    print(f"{stdout}", file=sys.stderr)

    print("=" * 8 + " stderr " + "=" * 8, file=sys.stderr)
    print(f"{stderr}", file=sys.stderr)
    
    print("=" * 16, file=sys.stderr)
    
    # Check for common verdicts
    for line in output.split('\n'):
        line = line.strip()
        if line in ['YES', 'NO', 'TRUE', 'FALSE', 'UNKNOWN', 'TIMEOUT', 'ERROR']:
            return line
        # Check for SAT/UNSAT style outputs
        if line.startswith('sat') or line.startswith('unsat'):
            return line.upper()
    
    # If no clear verdict, check last line
    last_line = stdout.strip().split('\n')[-1] if stdout.strip() else ''
    if last_line:
        return last_line
    
    return 'UNKNOWN'

def normalize_verdict(verdict: str) -> str:
    """Normalize verdict to standard format"""
    verdict_upper = verdict.upper()
    
    # Map various formats to standard verdicts
    if verdict_upper in ['YES', 'TRUE', 'SAT', 'SAFE']:
        return 'TRUE'
    elif verdict_upper in ['NO', 'FALSE', 'UNSAT', 'UNSAFE']:
        return 'FALSE'
    elif verdict_upper in ['TIMEOUT', 'UNKNOWN', 'ERROR']:
        return verdict_upper
    
    return verdict

def run_test(test_case: TestCase, benchmark_dir: Path, timeout: int, verbose: bool,
             solver_args: Optional[List[str]] = None) -> TestRun:
    """Run a single test case"""
    import time
    
    start_time = time.time()
    
    try:
        stdout, stderr, returncode = run_solver(test_case, benchmark_dir, timeout, debug=verbose,
                                                solver_args=solver_args)
        execution_time = time.time() - start_time
        
        actual = parse_solver_output(stdout, stderr, returncode)
        actual_normalized = normalize_verdict(actual)
        expected_normalized = normalize_verdict(test_case.expected)
        
        if verbose:
            print(f"\n  Output: {stdout[:200]}")
            if stderr:
                print(f"  Stderr: {stderr[:200]}")
        
        # If output is empty or UNKNOWN, show error for debugging
        if actual == 'UNKNOWN' and verbose:
            print(f"  Debug: stdout='{stdout[:100]}', stderr='{stderr[:100]}', returncode={returncode}")
        
        if actual_normalized == expected_normalized:
            result = TestResult.PASS
            error_message = None
        else:
            result = TestResult.FAIL
            error_message = f"Expected {test_case.expected}, got {actual}"
        
    except FileNotFoundError as e:
        execution_time = time.time() - start_time
        result = TestResult.ERROR
        actual = None
        error_message = str(e)
    except Exception as e:
        execution_time = time.time() - start_time
        result = TestResult.ERROR
        actual = None
        error_message = f"Unexpected error: {str(e)}"
    
    return TestRun(
        test_case=test_case,
        result=result,
        actual=actual,
        error_message=error_message,
        execution_time=execution_time
    )

def print_test_header(test_case: TestCase, index: int, total: int):
    """Print test case header"""
    print(f"\n{Color.CYAN}[{index}/{total}] {Color.BOLD}{test_case.track}{Color.END}")
    print(f"  File: {test_case.file}")
    print(f"  Description: {test_case.description}")
    print(f"  Expected: {test_case.expected}", end=' ')

def print_test_result(test_run: TestRun):
    """Print test result"""
    result_colors = {
        TestResult.PASS: Color.GREEN,
        TestResult.FAIL: Color.RED,
        TestResult.ERROR: Color.RED,
        TestResult.SKIP: Color.YELLOW
    }
    
    color = result_colors.get(test_run.result, Color.END)
    print(f"→ {color}{test_run.result.value}{Color.END} ", end='')
    
    if test_run.actual:
        print(f"(got {test_run.actual})", end=' ')
    
    print(f"[{test_run.execution_time:.2f}s]")
    
    if test_run.error_message:
        print(f"  {Color.RED}Error: {test_run.error_message}{Color.END}")

def print_summary(test_runs: List[TestRun]):
    """Print test summary"""
    total = len(test_runs)
    passed = sum(1 for r in test_runs if r.result == TestResult.PASS)
    failed = sum(1 for r in test_runs if r.result == TestResult.FAIL)
    errors = sum(1 for r in test_runs if r.result == TestResult.ERROR)
    
    print(f"\n{'='*60}")
    print(f"{Color.BOLD}Test Summary{Color.END}")
    print(f"{'='*60}")
    print(f"Total:  {total}")
    print(f"{Color.GREEN}Passed: {passed}{Color.END}")
    print(f"{Color.RED}Failed: {failed}{Color.END}")
    print(f"{Color.RED}Errors: {errors}{Color.END}")
    print(f"Success rate: {passed/total*100:.1f}%" if total > 0 else "N/A")
    
    if failed > 0 or errors > 0:
        print(f"\n{Color.RED}Failed/Error tests:{Color.END}")
        for test_run in test_runs:
            if test_run.result in [TestResult.FAIL, TestResult.ERROR]:
                print(f"  - {test_run.test_case.file}: {test_run.error_message}")

def main():
    parser = argparse.ArgumentParser(
        description='Run smoke tests for SV-COMP 2026 verification tools',
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""
Examples:
  # Run all tests
  smoketest.py
  
  # Run only termination tests
  smoketest.py --track termination
  
  # Run with verbose output
  smoketest.py --verbose
  
  # List available tracks
  smoketest.py --list-tracks

  # The llvm2lts frontend with the new Ptr2Arr
  smoketest.py --solver-arg=--frontend=llvm2lts --solver-arg=--ptr2arr=fc
        """
    )
    
    parser.add_argument('--track', type=str, help='Run only tests for specific track')
    parser.add_argument('--timeout', type=int, default=300, help='Timeout per test in seconds (default: 300)')
    parser.add_argument('--verbose', '-v', action='store_true', help='Verbose output')
    parser.add_argument('--list-tracks', action='store_true', help='List available tracks and exit')
    parser.add_argument('--solver-arg', action='append', default=[], metavar='ARG',
                        help='An extra argument for the solver, placed before the input file '
                             '(repeatable), e.g. --solver-arg=--frontend=llvm2lts')
    
    # Default benchmark directory: ../benchmarks relative to this script
    default_benchmark_dir = Path(__file__).resolve().parent.parent / 'benchmarks'
    parser.add_argument('--benchmark-dir', type=Path, default=default_benchmark_dir,
                        help=f'Path to benchmarks directory (default: {default_benchmark_dir})')
    parser.add_argument('--manifest', type=Path, help='Path to test manifest file')
    
    args = parser.parse_args()
    
    # Check if running in Docker
    if not check_docker_environment():
        print(f"{Color.YELLOW}Warning: Not running inside Docker container.{Color.END}")
        print(f"{Color.YELLOW}Please run this script inside the Docker container:{Color.END}")
        print(f"\n  docker run --rm -it coar:svcomp /opt/coar/helpers/smoketest.py\n")
    
    # Determine manifest path
    if args.manifest:
        manifest_path = args.manifest
    else:
        manifest_path = args.benchmark_dir / 'test_manifest.yaml'
    
    # Load test manifest
    manifest = load_test_manifest(manifest_path)
    
    # List tracks if requested
    if args.list_tracks:
        print(f"{Color.BOLD}Available tracks:{Color.END}")
        for track_name, track_data in manifest.get('tracks', {}).items():
            print(f"\n  {Color.CYAN}{track_name}{Color.END}")
            print(f"    Property: {track_data.get('property')}")
            print(f"    Category: {track_data.get('category')}")
            print(f"    Description: {track_data.get('description')}")
            print(f"    Test cases: {len(track_data.get('test_cases', []))}")
        sys.exit(0)
    
    # Parse test cases
    test_cases = parse_test_cases(manifest, args.track)
    
    if not test_cases:
        print(f"{Color.YELLOW}No test cases found.{Color.END}")
        sys.exit(0)
    
    # Print header
    print(f"{Color.BOLD}{Color.MAGENTA}{'='*60}{Color.END}")
    print(f"{Color.BOLD}{Color.MAGENTA}SV-COMP 2026 Smoke Test Runner{Color.END}")
    print(f"{Color.BOLD}{Color.MAGENTA}{'='*60}{Color.END}")
    print(f"\nRunning {len(test_cases)} test(s)...")
    if args.track:
        print(f"Track filter: {args.track}")
    print(f"Timeout: {args.timeout}s per test")
    if args.solver_arg:
        print(f"Solver arguments: {' '.join(args.solver_arg)}")
    
    # Run tests
    test_runs = []
    for i, test_case in enumerate(test_cases, 1):
        print_test_header(test_case, i, len(test_cases))
        test_run = run_test(test_case, args.benchmark_dir, args.timeout, args.verbose,
                            solver_args=args.solver_arg)
        print_test_result(test_run)
        test_runs.append(test_run)
    
    # Print summary
    print_summary(test_runs)
    
    # Exit with appropriate code
    failed = sum(1 for r in test_runs if r.result in [TestResult.FAIL, TestResult.ERROR])
    sys.exit(1 if failed > 0 else 0)

if __name__ == '__main__':
    main()

