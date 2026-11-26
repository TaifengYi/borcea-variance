param(
  [Parameter(Mandatory)][ValidatePattern('^[A-Z][A-Za-z0-9]*$')][string] $Family,
  [ValidateRange(1,8)][int] $Workers = 2,
  [int] $First = 0,
  [int] $Last = [int]::MaxValue,
  [switch] $Finish
)
$ErrorActionPreference = 'Stop'
$modules = @(Get-ChildItem -LiteralPath "Borcea/$Family" -Filter 'Proof*.lean' |
  Where-Object { $_.BaseName -match '^Proof\d+$' } |
  Sort-Object { [int]$_.BaseName.Substring(5) })
$names = @($modules | Where-Object {
  $index = [int]$_.BaseName.Substring(5)
  $First -le $index -and $index -le $Last
} | ForEach-Object { $_.BaseName })
if ($Finish) { $names += @('Geometry','Complete') }
$env:LEAN_PATH = (lake env powershell -NoProfile -Command '[Environment]::GetEnvironmentVariable("LEAN_PATH")')
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
$target = ".lake/build/lib/lean/Borcea/$Family"
New-Item -ItemType Directory -Force -Path $target | Out-Null
foreach ($name in $names) {
  $src = "Borcea/$Family/$name.lean"
  $dest = "$target/$name.olean"
  $log = ".lake/low-degree-cover/$Family-$name-replay.log"
  Write-Output "$(Get-Date -Format o) $Family.$name"
  lean -j $Workers -o $dest $src *> $log
  if ($LASTEXITCODE -ne 0) { Get-Content -LiteralPath $log -Tail 12; exit $LASTEXITCODE }
}
