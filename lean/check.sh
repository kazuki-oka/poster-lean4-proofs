#!/usr/bin/env bash
# ポスターの Lean 証明を確かめる（Git Bash / Linux / macOS）
set -euo pipefail
cd "$(dirname "$0")"

# Mathlib の準備：既存の my_math_project のビルド済み Mathlib を共有する。なければダウンロードする。
if [ ! -d .lake/packages/mathlib ]; then
  SHARED="$HOME/projects/my_math_project/.lake/packages"
  if [ -d "$SHARED/mathlib" ] && command -v cmd >/dev/null 2>&1; then
    mkdir -p .lake
    cmd //c "mklink /J .lake\packages $(cygpath -w "$SHARED")" >/dev/null
  else
    lake exe cache get
  fi
fi

echo "== 1. sorry / admit / native_decide / axiom が書かれていないこと"
if grep -nE '\b(sorry|admit|native_decide)\b|^axiom ' PosterProofs/*.lean; then
  echo "NG: 上の行を確認してください"; exit 1
fi
echo "OK"

echo "== 2. 型検査（lake build）"
lake build 2>&1 | grep -E "error|Build completed" || true
lake build >/dev/null 2>&1 || { echo "NG: ビルドに失敗"; exit 1; }

echo "== 3. 主な定理が使う公理（標準の propext, Classical.choice, Quot.sound だけのはず）"
out=$(lake env lean Axioms.lean 2>&1 | grep -v "module system")
echo "$out"
if echo "$out" | grep -qE "sorryAx|ofReduceBool|error"; then
  echo "NG: 標準以外の公理またはエラー"; exit 1
fi
echo "== すべて OK"
