# 卒業研究: ランダム二分木 / β-splitting の解析

## scripts/
- `split_law_check.py` — 二分木の分割則の検証（厳密計算）
- `beta_check.py` — β-splitting 分布の小さい N での厳密検証（`python beta_check.py out.txt`）
- `beta_big.py` — β-splitting の期待値の大規模数値計算（numpy, `python beta_big.py out.txt`）

## lean/
ポスターの主張の Lean 4 による証明。`lean/check.sh`（または `lean\check.ps1`）で確かめられる。詳細は `lean/README.md`。

## 検証の結果
- 手元（Windows）：`results/lean-check-2026-11-26.log`（すべて OK）
- GitHub Actions（Linux）：push のたびに自動で検証している（Actions タブの ✔）

## 確かめ方
1. `git clone https://github.com/kazuki-oka/poster-lean4-proofs.git` で取得する
2. [elan](https://github.com/leanprover/elan) をインストールする
3. `cd poster-lean4-proofs/lean` で移動し、`lake exe cache get` でビルド済みの Mathlib を取得する
4. `./check.sh`（PowerShell なら `.\check.ps1`）を実行し、「すべて OK」と出れば成功
