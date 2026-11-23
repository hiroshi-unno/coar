# Setup Instructions

1. Access the [Google Cloud Console](https://console.cloud.google.com/)
2. Create or select a project
3. Enable the following from “APIs & Services” → “Library”:
   * Google Sheets API
   * Google Drive API
4. Go to “IAM & Admin” → “Service Accounts”
5. Create a service account, or use an existing one
6. Create and download a JSON key for the service account
7. Save the downloaded JSON file as `service_account.json`
8. Add the created service account address (`xxxx@gserver-nnnnnn.iam.gserviceaccount.com`) as an editor of the spreadsheet.