param(
  [Parameter(Mandatory)][ValidateRange(8,10)][int] $Degree,
  [ValidateRange(1,4)][int] $Workers = 2,
  [switch] $InputsOnly,
  [switch] $ThroughPhysical,
  [switch] $GeometryOnly,
  [int] $FirstGroup = 0,
  [int] $LastGroup = [int]::MaxValue,
  [switch] $SkipGeometry
)
$ErrorActionPreference = 'Stop'
$base = 'RefinedSmallBank'+$Degree
$family = 'Fast'+$base
$scratch = '.lake/low-degree-cover'
$locks = "$scratch/module-locks"
New-Item -ItemType Directory -Force -Path $locks | Out-Null
$register = "$scratch/compressed$Degree-refined.json"
$library = '.lake/build/lib/lean'
$env:LEAN_PATH = (lake env powershell -NoProfile -Command '[Environment]::GetEnvironmentVariable("LEAN_PATH")')
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

function Build-Module([string]$mod) {
  $rel = $mod.Replace('.','/')
  $src = "$rel.lean"
  $dest = "$library/$rel.olean"
  $sourceTime = (Get-Item -LiteralPath $src).LastWriteTimeUtc
  # Compare the direct project imports as well as the declaration source.
  foreach($line in [IO.File]::ReadLines((Resolve-Path $src))) {
    if ($line -notmatch '^import ([A-Za-z0-9_.]+)$') { break }
    $dep = "$library/"+$Matches[1].Replace('.','/')+'.olean'
    if(Test-Path -LiteralPath $dep) {
      $depTime = (Get-Item -LiteralPath $dep).LastWriteTimeUtc
      if ($depTime -gt $sourceTime) { $sourceTime = $depTime }
    }
  }
  if(Test-Path -LiteralPath $dest) {
    $old = Get-Item -LiteralPath $dest
    if($old.Length -gt 0 -and $old.LastWriteTimeUtc -ge $sourceTime) { return }
  }
  $lock = $null
  while(!$lock) {
    try { $lock = [IO.File]::Open((Join-Path $pwd "$locks/$mod.lock"),'OpenOrCreate','ReadWrite','None') }
    catch [IO.IOException] { Start-Sleep -Seconds 2 }
  }
  try {
    if(Test-Path -LiteralPath $dest) {
      $old = Get-Item -LiteralPath $dest
      if($old.Length -gt 0 -and $old.LastWriteTimeUtc -ge $sourceTime) { return }
    }
    New-Item -ItemType Directory -Force -Path (Split-Path $dest) | Out-Null
    $log = "$scratch/$mod-kernel.log"
    Write-Output "$(Get-Date -Format o) $mod"
    for($attempt = 1; $attempt -le 4; $attempt++) {
      lean -j $Workers -M 4600 -o $dest $src *> $log
      if($LASTEXITCODE -eq 0) { break }
      $sharingViolation = Select-String -LiteralPath $log -Pattern "failed to open file '.+': 32\s*$" -Quiet
      if(!$sharingViolation -or $attempt -eq 4) { break }
      Start-Sleep -Seconds (2 * $attempt)
    }
    if($LASTEXITCODE -ne 0) {
      Get-Content -LiteralPath $log -Tail 10
      throw "Lean rejected $mod; see $log"
    }
  } finally {
    $lock.Dispose()
  }
}

if ($Degree -gt 8) {
  $ordinary = "DeferredOrdinary$Degree"
  Build-Module "Borcea.$ordinary.Core"
  foreach($line in [IO.File]::ReadLines((Resolve-Path "Borcea/$ordinary.lean"))) {
    if($line -notmatch '^import (Borcea\.\w+\.Part\d+)$') { break }
    Build-Module $Matches[1]
  }
  Build-Module "Borcea.$ordinary"
}
Build-Module "Borcea.SmallIndex$Degree"
Build-Module "Borcea.$base.Tables"
if ($InputsOnly) { return }

if(!(Test-Path -LiteralPath "Borcea/$family/Complete.lean")) {
  $transcripts = @(Get-ChildItem -LiteralPath $scratch -Filter "$base-staged-0-*-fast-short.tsv")
  if($transcripts.Count -ne 1) { throw "Missing unique complete transcript for degree $Degree" }
  $env:BORCEA_SMALL_DEFERRED = if($Degree -gt 8){'1'}else{'0'}
  $env:BORCEA_SMALL_INDEX = '1'
  $env:BORCEA_SMALL_ASYNC = '1'
  $env:BORCEA_SMALL_GROUP = '768'
  node tools/stage-small-bank.cjs export $base $register $transcripts[0].FullName
  if($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
Build-Module "Borcea.$family.Data"
Build-Module "Borcea.$family.Physical"
if($ThroughPhysical){return}
if($GeometryOnly){Build-Module "Borcea.$family.Geometry";return}
$full = $FirstGroup -eq 0 -and $LastGroup -eq [int]::MaxValue -and !$SkipGeometry
if(!$full -and !$SkipGeometry){Build-Module "Borcea.$family.Geometry"}
foreach($part in (Get-ChildItem -LiteralPath "Borcea/$family" -Filter 'Proof*.lean' | Sort-Object Name)) {
  if($part.BaseName -notmatch '^Proof(\d+)$'){continue}
  $digits = $Matches[1]
  if([int]$digits -lt $FirstGroup -or [int]$digits -gt $LastGroup){continue}
  $sum = 'Sum'+$family
  if(Test-Path -LiteralPath "$library/Borcea/$sum/Pure$digits.olean") {
    $reader = [IO.File]::OpenText($part.FullName)
    try { $current = $reader.ReadLine() } finally { $reader.Dispose() }
    if((Test-Path -LiteralPath "$library/Borcea/$sum/Proof$digits.olean") -or $current -eq "import Borcea.$sum.Proof$digits") {
      Build-Module "Borcea.$sum.Proof$digits"
      if($current -ne "import Borcea.$sum.Proof$digits") {
        node tools/adopt-small-panel-sums.cjs $family ([int]$digits)
        if($LASTEXITCODE -ne 0){exit $LASTEXITCODE}
      }
    } else {
      node tools/adopt-small-panel-sums.cjs --inline $family ([int]$digits)
      if($LASTEXITCODE -ne 0){exit $LASTEXITCODE}
    }
  }
  Build-Module "Borcea.$family.Proof$digits"
}
if(!$full){return}
Build-Module "Borcea.$family.Geometry"
Build-Module "Borcea.$family.Complete"
$probe = "$scratch/$family-axioms.lean"
[IO.File]::WriteAllText((Join-Path $pwd $probe),"import Borcea.$family.Complete"+[Environment]::NewLine+
  "#print axioms Borcea.LowDegreeCover.$family.degreeBound"+[Environment]::NewLine)
$audit = "$scratch/$family-axioms.log"
lean -j 1 $probe *> $audit
if($LASTEXITCODE -ne 0){Get-Content $audit;exit $LASTEXITCODE}
Get-Content -LiteralPath $audit
