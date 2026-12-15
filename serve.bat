@echo off
setlocal
where.exe node.exe >nul 2>&1
if errorlevel 1 (
  echo GameTheoryLib needs Node.js 20 or newer. Install it from https://nodejs.org/
  pause
  exit /b 1
)

node.exe "%~dp0website\build.mjs" --serve --open
if errorlevel 1 (
  pause
  exit /b 1
)
