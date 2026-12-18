param([switch]$Plan)

$ErrorActionPreference = 'Stop'
$root = (Resolve-Path (Join-Path $PSScriptRoot '../..')).Path
$lane = Join-Path $root 'verification/mathlib'
$engine = Get-Content (Join-Path $root 'rust/src/bin/proof_view_gui/chapter8.rs') -Raw
$sourcePattern = 'include_str!\("\.\./\.\./\.\./\.\./(verification/mathlib/Physics[A-Za-z0-9]+\.lean)"\)'
$sources = @([regex]::Matches($engine,$sourcePattern) | ForEach-Object { $_.Groups[1].Value } | Sort-Object -Unique)
if ($sources.Count -ne 21) { throw "Expected 21 pinned Chapter 8 proof sources; got $($sources.Count)." }
$importPattern = '(?m)^import[ \t]+(Mathlib\.[A-Za-z0-9_.]+)[ \t]*\r?$'
$modules = @($sources | ForEach-Object {
    $text = Get-Content (Join-Path $root $_) -Raw
    [regex]::Matches($text,$importPattern) | ForEach-Object { $_.Groups[1].Value }
} | Sort-Object -Unique)
if ($modules.Count -ne 31 -or $modules -contains 'Mathlib.Tactic') {
    throw "Unexpected Chapter 8 Mathlib import set; review the pinned sources before fetching."
}
if ($Plan) {
    $modules
    return
}
Push-Location $lane
try {
    & lake exe cache get @modules
    if ($LASTEXITCODE -ne 0) { throw "Mathlib cache setup failed (exit $LASTEXITCODE)." }
} finally {
    Pop-Location
}
