$ErrorActionPreference="Stop"
Add-Type -Path (Join-Path $PSScriptRoot Search.cs) -CompilerOptions "/optimize+"
$search=[WienerSearch]::new()
foreach ($order in 2..25) {
    $search.Run($order).TrimEnd()
}
