# ポスターの Lean 証明を確かめる（PowerShell）
$ErrorActionPreference = "Stop"
Set-Location $PSScriptRoot

if (-not (Test-Path ".lake\packages\mathlib")) {
  $shared = Join-Path $HOME "projects\my_math_project\.lake\packages"
  if (Test-Path (Join-Path $shared "mathlib")) {
    New-Item -ItemType Directory -Force .lake | Out-Null
    New-Item -ItemType Junction -Path ".lake\packages" -Target $shared | Out-Null
  } else {
    lake exe cache get
  }
}

Write-Output "== 1. sorry / admit / native_decide / axiom が書かれていないこと"
$bad = Select-String -Path PosterProofs\*.lean -Pattern '\b(sorry|admit|native_decide)\b|^axiom '
if ($bad) { $bad; throw "NG" }
Write-Output "OK"

Write-Output "== 2. 型検査（lake build）"
lake build | Select-String -Pattern "error|Build completed"
if ($LASTEXITCODE -ne 0) { throw "NG: ビルドに失敗" }

Write-Output "== 3. 主な定理が使う公理（標準の propext, Classical.choice, Quot.sound だけのはず）"
$out = lake env lean Axioms.lean 2>&1 | Where-Object { $_ -notmatch "module system" }
$out
if ($out -match "sorryAx|ofReduceBool|error") { throw "NG: 標準以外の公理またはエラー" }
Write-Output "== すべて OK"
