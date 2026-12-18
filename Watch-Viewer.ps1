param([switch]$Setup)
$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
function Invoke-ViewerStep([string]$Program, [string[]]$Options) {
    Write-Host "> $Program $($Options -join ' ')" -ForegroundColor Cyan
    & $Program @Options
    if ($LASTEXITCODE -ne 0) { throw "$Program exited with $LASTEXITCODE" }
}
try {
    if ($Setup) {
        Invoke-ViewerStep powershell.exe @('-NoProfile','-File','tools/proof-view/Install-Chapter8-Dependencies.ps1')
        Invoke-ViewerStep lake @('build','+SignalY.ThreeLatticeSequence','+SignalY.ProjectionBoundary','+SignalY.Tetracode')
    }
    Invoke-ViewerStep cargo @('run','--locked','--manifest-path','rust/Cargo.toml','--bin','proof_view','--','--chapter8')
} finally { Pop-Location }