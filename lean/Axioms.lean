import PosterProofs

/-! 主な定理が使う公理の一覧。標準の 3 つ（propext, Classical.choice, Quot.sound）だけなら，
`sorry`（sorryAx）や `native_decide`（Lean.ofReduceBool）に頼っていない。 -/

open Poster

-- 実行の層
#print axioms central_M_exec
#print axioms central_N_exec
-- 分裂則で引数化した層
#print axioms mb_EAM
#print axioms mb_EAN
-- BST の層
#print axioms mbW_bstQ
#print axioms bst_Pge
#print axioms bst_Eh
#print axioms bst_EAM
-- 一様の層
#print axioms mbW_unifQ
#print axioms unif_sum_h
#print axioms unif_EAM
-- β 分裂
#print axioms beta_EAM
#print axioms mbW_beta_zero
#print axioms mbW_beta_half
-- 具体的な数値
#print axioms table3_complete
#print axioms table3_h
#print axioms table3_AM
#print axioms table3_AN
#print axioms table3_bst
#print axioms table3_unif
#print axioms unif_EAM_3
#print axioms bst_EAM_3
#print axioms n3_balanced_orders
#print axioms n3_other_orders
#print axioms perm_law_small
#print axioms sum_catalan_10
#print axioms sum_catalan_15
-- 発展：一様モデルでの葉の数と算法 N の期待値
#print axioms unif_sum_L
#print axioms unif_EL
#print axioms unif_EAN
#print axioms unif_EAN_rat
