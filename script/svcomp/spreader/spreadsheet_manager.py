#!/usr/bin/env python3
"""
Google Spreadsheet Manager for Benchmark Results
Manages benchmark results using Google Sheets API with service account credentials.
"""

import json
import os
import sys
from pathlib import Path
from datetime import datetime
from typing import List, Dict, Any, Optional

import gspread
from google.oauth2.service_account import Credentials


SCOPES = [
    'https://www.googleapis.com/auth/spreadsheets',
    'https://www.googleapis.com/auth/drive'
]


class SpreadsheetManager:
    """Manages Google Spreadsheet operations"""
    
    def __init__(self, credentials_path: Optional[Path] = None):
        """Initialize with service account credentials"""
        if credentials_path is None:
            credentials_path = Path(__file__).parent / 'service_account.json'
        
        if not credentials_path.exists():
            # Try alternative key file
            alt_key = Path(__file__).parent / 'key.json'
            if alt_key.exists():
                credentials_path = alt_key
            else:
                raise FileNotFoundError(
                    f"Service account credentials not found.\n"
                    f"Expected at: {credentials_path} or {alt_key}\n"
                    f"Please download service account JSON key from Google Cloud Console."
                )
        
        self.credentials = Credentials.from_service_account_file(
            str(credentials_path),
            scopes=SCOPES
        )
        self.client = gspread.authorize(self.credentials)
    
    def create_spreadsheet(self, title: str) -> str:
        """Create a new spreadsheet and return its ID"""
        spreadsheet = self.client.create(title)
        print(f"Created spreadsheet: {title}")
        print(f"URL: https://docs.google.com/spreadsheets/d/{spreadsheet.id}")
        return spreadsheet.id
    
    def get_or_create_spreadsheet(self, title: str) -> str:
        """Get existing spreadsheet by title or create new one"""
        try:
            spreadsheet = self.client.open(title)
            print(f"Opened existing spreadsheet: {title}")
            print(f"URL: https://docs.google.com/spreadsheets/d/{spreadsheet.id}")
            return spreadsheet.id
        except gspread.SpreadsheetNotFound:
            return self.create_spreadsheet(title)
    
    def write_benchmark_results(self, spreadsheet_id: str, results: Dict[str, Any], 
                                 sheet_name: Optional[str] = None):
        """Write benchmark results to spreadsheet"""
        spreadsheet = self.client.open_by_key(spreadsheet_id)
        
        if sheet_name is None:
            sheet_name = datetime.now().strftime("%Y-%m-%d_%H:%M:%S")
        
        # Try to get existing worksheet or create new one
        try:
            worksheet = spreadsheet.worksheet(sheet_name)
            print(f"Updating existing sheet: {sheet_name}")
            worksheet.clear()
        except gspread.WorksheetNotFound:
            worksheet = spreadsheet.add_worksheet(title=sheet_name, rows=1000, cols=20)
            print(f"Created new sheet: {sheet_name}")
        
        # Prepare header
        headers = [
            'Input File',
            'Property',
            'Expected',
            'Actual',
            'Result',
            'Time (s)',
            'Return Code'
        ]
        
        # Prepare data
        data = [headers]
        for task in results.get('tasks', []):
            data.append([
                task.get('input_file', ''),
                task.get('property_file', ''),
                str(task.get('expected_verdict', '')),
                str(task.get('actual_verdict', '')),
                task.get('result', ''),
                f"{task.get('execution_time', 0):.2f}",
                str(task.get('returncode', ''))
            ])
        
        # Add summary
        summary = results.get('summary', {})
        data.append([])  # Empty row
        data.append(['Summary', '', '', '', '', '', ''])
        data.append(['Total', str(summary.get('total', 0)), '', '', '', '', ''])
        data.append(['Correct', str(summary.get('correct', 0)), '', '', '', '', ''])
        data.append(['Incorrect', str(summary.get('incorrect', 0)), '', '', '', '', ''])
        data.append(['Errors', str(summary.get('errors', 0)), '', '', '', '', ''])
        data.append(['Timeouts', str(summary.get('timeouts', 0)), '', '', '', '', ''])
        data.append(['Unknown', str(summary.get('unknown', 0)), '', '', '', '', ''])
        
        if summary.get('total', 0) > 0:
            success_rate = (summary.get('correct', 0) / summary.get('total', 1)) * 100
            data.append(['Success Rate', f'{success_rate:.1f}%', '', '', '', '', ''])
        
        # Write to sheet
        worksheet.update('A1', data)
        
        # Format header row
        worksheet.format('A1:G1', {
            'textFormat': {'bold': True},
            'backgroundColor': {'red': 0.8, 'green': 0.8, 'blue': 0.8}
        })
        
        print(f"Wrote {len(data)-1} rows to {sheet_name}")
    
    def share_spreadsheet(self, spreadsheet_id: str, email: str, role: str = 'reader'):
        """Share spreadsheet with specific email"""
        spreadsheet = self.client.open_by_key(spreadsheet_id)
        spreadsheet.share(email, perm_type='user', role=role)
        print(f"Shared spreadsheet with {email} as {role}")


def main():
    """Test spreadsheet manager"""
    import argparse
    
    parser = argparse.ArgumentParser(description='Test Google Spreadsheet Manager')
    parser.add_argument('--create', action='store_true', help='Create a test spreadsheet')
    parser.add_argument('--title', default='CoAR Benchmark Results - Test', help='Spreadsheet title')
    parser.add_argument('--results', type=Path, help='JSON results file to upload')
    parser.add_argument('--credentials', type=Path, help='Path to service account JSON credentials')
    
    args = parser.parse_args()
    
    try:
        manager = SpreadsheetManager(args.credentials)
        
        if args.create or args.results:
            spreadsheet_id = manager.get_or_create_spreadsheet(args.title)
            
            if args.results:
                with open(args.results, 'r') as f:
                    results = json.load(f)
                manager.write_benchmark_results(spreadsheet_id, results)
        else:
            print("No action specified. Use --create to create a test spreadsheet.")
            print("Or use --results <file.json> to upload results.")
    
    except FileNotFoundError as e:
        print(f"Error: {e}")
        print("\nTo use this script, you need a Google Cloud service account JSON key file.")
        print("Steps to create one:")
        print("1. Go to https://console.cloud.google.com/")
        print("2. Create or select a project")
        print("3. Enable Google Sheets API")
        print("4. Create a service account")
        print("5. Download JSON key and save as 'service_account.json' or 'key.json'")
        sys.exit(1)
    except Exception as e:
        print(f"Error: {e}")
        sys.exit(1)


if __name__ == '__main__':
    main()

