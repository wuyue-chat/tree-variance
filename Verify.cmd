@echo off
setlocal
cd /d "%~dp0" || exit /b 1
set "PATH=%USERPROFILE%\.elan\bin;%LOCALAPPDATA%\Programs\MinGit-Lean\cmd;%PATH%"
set "LEAN_NUM_THREADS=2"
chcp 65001 >nul
echo [1/3] Building proof modules
lean --version || goto failed
lake build || goto failed
echo [2/3] Auditing definitions, statements and permitted axioms
lake env lean Audit.lean || goto failed
echo [3/3] Replaying project modules in the Lean kernel
lake env leanchecker -v TreeVariance || goto failed
echo PASS - build, axiom audit and kernel replay succeeded.
if /i not "%~1"=="--no-pause" pause
exit /b 0
:failed
echo FAILED - see the first error above.
if /i not "%~1"=="--no-pause" pause
exit /b 1
