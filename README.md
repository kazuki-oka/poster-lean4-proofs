# 卒業研究: ランダム二分木 / β-splitting の解析

## scripts/
- `split_law_check.py` — 二分木の分割則の検証（厳密計算）
- `beta_check.py` — β-splitting 分布の小さい N での厳密検証（`python beta_check.py out.txt`）
- `beta_big.py` — β-splitting の期待値の大規模数値計算（numpy, `python beta_big.py out.txt`）

## lean/
ポスターの主張の Lean 4 による証明。`lean/check.sh`（または `lean\check.ps1`）で確かめられる。詳細は `lean/README.md`。
