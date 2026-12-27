[CmdletBinding()]
param([string]$Packages = "", [switch]$FetchCache)
$ErrorActionPreference = "Stop"
Push-Location -LiteralPath $PSScriptRoot
try {
    $opts = @()
    if ($Packages) { $opts = @("--packages=$Packages") }
    if ($FetchCache) {
        & lake @opts exe cache get
        if ($LASTEXITCODE -ne 0) { throw "Cache retrieval failed." }
    }
    & lake @opts build
    if ($LASTEXITCODE -ne 0) { throw "Build failed." }
    & lake @opts env lean Audit.lean
    if ($LASTEXITCODE -ne 0) { throw "Statement and axiom audit failed." }
    & lake @opts env lean --run Replay.lean
    if ($LASTEXITCODE -ne 0) { throw "Kernel replay failed." }
} finally {
    Pop-Location
}
