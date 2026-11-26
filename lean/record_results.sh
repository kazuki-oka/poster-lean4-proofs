#!/usr/bin/env bash
# 検証を最初からやり直し，環境の情報と結果を results/ にログとして残す
set -euo pipefail
cd "$(dirname "$0")"

if [ -n "$(git status --porcelain -- .)" ]; then
  echo "lean/ に未コミットの変更があります。先にコミットしてください（ログに記録するコミットと中身を一致させるため）"
  exit 1
fi

mkdir -p ../results
log="../results/lean-check-$(date +%Y-%m-%d).log"
mathlib_rev=$(python -c "import json;m=json.load(open('lake-manifest.json'));print([p['rev'] for p in m['packages'] if p['name']=='mathlib'][0])")

{
  echo "# ポスターの主張の Lean 4 による検証ログ"
  echo "日時:             $(date '+%Y-%m-%d %H:%M:%S %z')"
  echo "検証したコミット: $(git rev-parse HEAD)"
  echo "OS:               $(uname -srm)"
  echo "Lean:             $(lake env lean --version)"
  echo "lean-toolchain:   $(cat lean-toolchain)"
  echo "Mathlib:          $mathlib_rev"
  echo "ビルド:           最初から（.lake/build を削除してから型検査）"
  echo
  rm -rf .lake/build
  start=$(date +%s)
  ./check.sh
  echo "所要時間:         $(( $(date +%s) - start )) 秒"
} 2>&1 | tee "$log"

echo
echo "ログ: $log"
