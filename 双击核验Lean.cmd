@echo off
setlocal
chcp 65001 >nul
cd /d "%~dp0"
echo Checking the Lean proof. This may take a moment on the first run.
powershell.exe -NoLogo -NoProfile -Command "$tools=-join [char[]](0x6570,0x5b66,0x5de5,0x5177); $bin=Join-Path (Join-Path (Split-Path -Parent (Get-Location).Path) $tools) 'lean-4.12.0-windows\bin'; if(Test-Path -LiteralPath (Join-Path $bin 'lake.exe')){$env:PATH=$bin+';'+$env:PATH}; if(-not(Get-Command lake -ErrorAction SilentlyContinue)){Write-Host 'Lean not found. See README.md.';exit 1}; lean --version; lake build; if($LASTEXITCODE -ne 0){exit 1}; lake env lean Audit.lean; exit $LASTEXITCODE"
if errorlevel 1 goto fail
echo.
echo PASS - General bounds, periodic equalities and axiom audit verified.
pause
exit /b 0
:fail
echo.
echo FAIL - See the error messages above.
pause
exit /b 1
