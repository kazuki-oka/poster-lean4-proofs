# ポスターの主張の Lean 4 による検証

ポスター「Catalan モデルとランダム二分探索木モデルにおける二分木再構成の比較回数の Lean 4 による形式化の組み立て」（改良版6）に書かれている主張を、Lean 4 と Mathlib で証明したもの。

既存の開発（論文 [3, 4]、`yokoyama-lab/2026_Makinen_analysis`）はこの PC になかったので、その開発のコードは使っていない。定義から証明まですべて書き直した、**独立な再検証**である。

## 確かめ方

```bash
./check.sh          # Git Bash
```
```powershell
.\check.ps1         # PowerShell
```

スクリプトは次の 3 つを確かめる（2 回目以降は 40 秒ほどで終わる）。

1. ソースに `sorry`・`admit`・`native_decide`・`axiom` が書かれていない
2. `lake build` で型検査が通る
3. 主な定理が使う公理（`Axioms.lean`）が標準の `propext`・`Classical.choice`・`Quot.sound` だけである

- Lean `v4.36.0-rc2`、Mathlib `v4.36.0-rc2`（`lean-toolchain`、`lake-manifest.json`）
- Mathlib は `~/projects/my_math_project` のビルド済みファイルをジャンクションで共有する。それがない環境では `lake exe cache get` で取得する（数 GB）。
- `import Mathlib` 全体は読み込みに 8 分以上かかるので、必要なモジュールだけを import している。

## ポスターの主張と Lean の定理

| ポスターの箇所 | 主張 | Lean の定理 | ファイル |
|---|---|---|---|
| 何を調べているか | `A_M = 3n − 1 − h`（算法 M、木ごと） | `central_M_exec` | Exec.lean |
| 何を調べているか | `A_N = 2n + 1 − h + L`（算法 N、木ごと） | `central_N_exec` | Exec.lean |
| 何を調べているか | h は「右があれば右、なければ左」へ降りて左へ降りた回数 + 1 で、最終スタック高に等しい | `T.h` の定義、`length_finSt` | Tree.lean, Exec.lean |
| 分裂則で引数化した層 | どの分裂則でも `E[A_M] = 3n − 1 − E[h]` | `mb_EAM` | Prob.lean |
| （同上の N 版） | どの分裂則でも `E[A_N] = 2n + 1 − E[h] + E[L]` | `mb_EAN` | Prob.lean |
| BST の層 | 根での分解（`bstE_succ`） | `E_succ` | Prob.lean |
| BST の層 | 重みの総和が 1 | `E_one` | Prob.lean |
| BST の層 | `P(h ≥ m) = 1/m!`（`bst_Pge`） | `bst_Pge` | Prob.lean |
| BST の層 | `bstE(n, cmpsM ∘ ip) = 3n − 1 − Σ_{m=1}^{n} 1/m!`（`bst_EAM`） | `bst_EAM` | Prob.lean |
| 分裂則で引数化した層 | BST：`q(n, k) = 1/n` で `mbW = bstW` | `mbW_bstQ` | Prob.lean |
| 分裂則で引数化した層 | 一様：`q(n, k) = C_k C_{n−1−k}/C_n` で、すべての形が `1/C_n` | `mbW_unifQ` | Prob.lean |
| 分裂則で引数化した層 | 一様：`C_n E_n[h] = C_{n+1} − C_n` | `unif_sum_h` | Prob.lean |
| 分裂則で引数化した層 | 一様：`(1/C_n) Σ_t cmpsM(ip(t)) = 3n − C_{n+1}/C_n` | `unif_EAM` | Prob.lean |
| 分裂則で引数化した層 | β 分裂：`a_k = (β+2)_k/(k+1)!`、`β > −2` で `E[A_M] = 3n − 1 − E[h]`（`beta_EAM`） | `betaQ_law`, `beta_EAM` | Prob.lean |
| 分裂則で引数化した層 | β = 0 が BST | `mbW_beta_zero` | Prob.lean |
| 分裂則で引数化した層 | β = −3/2 が一様（`a_k = C_k/4^k` による） | `betaA_half`, `mbW_beta_half` | Prob.lean |
| n = 3 の表 | 5 本で全部、h = 1 2 1 2 3、A_M = 7 6 7 6 5 | `table3_complete`, `table3_h`, `table3_AM` | Checks.lean |
| n = 3 の表 | 一様 1/5、BST 1/6 1/6 1/3 1/6 1/6 | `table3_unif`, `table3_bst` | Checks.lean |
| n = 3 の表 | E[A_M] は一様で 31/5、BST で 19/3 | `unif_EAM_3`, `bst_EAM_3` | Checks.lean |
| BST の箇条書き | 形 t の確率は `∏_v 1/|t_v|` | `bstW_eq_hook` | Checks.lean |
| BST の箇条書き | n = 3 では両側に子を持つ木だけが挿入順 102, 120 の 2 通りから生じる | `n3_balanced_orders`, `n3_other_orders` | Checks.lean |
| 検証の方法 | n ≤ 10 の全 23,713 本、1 ≤ n ≤ 15 の全 13,402,696 本（本数） | `sum_catalan_10`, `sum_catalan_15` | Checks.lean |
| 発展 | 恒等式 `A_N = 2n+1−h+L` が 1 ≤ n ≤ 15 の全木で成り立つ | `central_N_exec`（すべての n について証明） | Exec.lean |
| 発展 | 一様：`C_n E_n[L] = n C_{n−1}` | `unif_sum_L`, `unif_EL` | Leaves.lean |
| 発展 | 一様：`E_n[A_N] = 2n + 2 − C_{n+1}/C_n + n C_{n−1}/C_n`（中心極限定理の中心化に使う平均） | `unif_EAN` | Leaves.lean |
| 発展 | 同じ値の有理式 `2n + 2 − 2(2n+1)/(n+2) + n(n+1)/(2(2n−1))`（主要項 `9n/4`） | `unif_EAN_rat` | Leaves.lean |
| （参考） | 節点数 n の木の個数は `C_n` | `length_trees`, `mem_trees` | Tree.lean |
| （参考） | n = 3 の算法 N の比較回数 7 6 8 6 5 | `table3_AN` | Checks.lean |

## 証明していないもの

| ポスターの箇所 | 主張 | 状況 |
|---|---|---|
| 発展 | 一様モデルでの算法 N の中心極限定理 `4(A_N − E_n[A_N])/√n → N(0, 1)` | **未証明**。測度論的な極限定理で、今回の範囲外 |
| 順列の挿入との接続 | `bst_perm_law`：重みによる期待値は n! 通りの挿入順の平均に等しい（任意の n） | **一般の n は未証明**。n ≤ 4 の全数検査（`perm_law_small`）だけ |
| 分裂則で引数化した層 | 符号語経由の値との一致（`EAM_two_routes`） | 対象外。符号語を使わずに証明したため |
| 漸化式で定義する場合 | `Q(n, m) = P(h_n ≥ m)` の漸化式 | 定義にはしていない。`bst_Pge` の証明の中で、重みから導いている |
| — | 算法 M・N が実際に木 t を再構成すること（正しさ） | 対象外。比較回数だけを扱った |

## 機械で確かめていないこと

- **流れ図からの書き写し**。`stepM`・`stepN`（Exec.lean）は、ポスターの流れ図 (b)(c) を読んで書いたスタック機械である。特に算法 N は、2 回目の比較「top ≤ pᵢ ?」が「はい」のときだけ α 判定「i = n ?」をする、と読んだ。この読み方で、ポスターの式 `A_N = 2n + 1 − h + L` がそのまま証明できたことは、読み方が正しいことの強い傍証にはなる。ただし、原論文の擬似コードとの一致は機械では確かめていない。
- ラベルは `1, …, n`、番兵は `X = n + 1`、`Y = n + 2` とした。

## ファイル

| ファイル | 内容 |
|---|---|
| `PosterProofs/Tree.lean` | 二分木 `T`、`size`・`h`・`leaves`・`ip`、木の列挙 `trees`、木の上の和 `tsum` と根での分解 |
| `PosterProofs/Exec.lean` | 実行の層：算法 M・N のスタック機械と木ごとの恒等式 |
| `PosterProofs/Prob.lean` | 確率の層：分裂則 `mbW`、BST・一様・β 分裂 |
| `PosterProofs/Leaves.lean` | 発展：一様モデルの葉の数 `E_n[L]` と算法 N の期待値 `E_n[A_N]` |
| `PosterProofs/Checks.lean` | n = 3 の表などの具体的な数値 |
| `Axioms.lean` | 主な定理が使う公理の表示 |
| `check.sh` / `check.ps1` | 確認スクリプト |
