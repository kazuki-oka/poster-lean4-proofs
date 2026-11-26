import PosterProofs.Prob

/-!
# ポスターの具体的な数値の検証

* n = 3 の表（h，A_M，BST と一様の確率）と E[A_M] = 31/5（一様），19/3（BST）
* 両側に子を持つ木だけが 2 通りの挿入順 102, 120 から生じる
* `C_1 + … + C_10 = 23,713`，`C_1 + … + C_15 = 13,402,696`
-/

namespace Poster
open T Finset

/-! ## n = 3 の表 -/

/-- 表の左から順に：右の鎖，右–左，両側，左–右，左の鎖 -/
def t1 : T := node nil (node nil (node nil nil))
def t2 : T := node nil (node (node nil nil) nil)
def t3 : T := node (node nil nil) (node nil nil)
def t4 : T := node (node nil (node nil nil)) nil
def t5 : T := node (node (node nil nil) nil) nil

def table3 : List T := [t1, t2, t3, t4, t5]

/-- 5 本はちょうど節点数 3 の木の全体（重複なし，個数 C_3 = 5） -/
theorem table3_complete : (∀ t ∈ table3, t ∈ trees 3) ∧ table3.Nodup ∧
    (trees 3).length = table3.length := by
  refine ⟨fun t ht => ?_, by decide, ?_⟩
  · simp only [table3, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact mem_trees.2 rfl
  · rw [length_trees, catalan_three]; rfl

theorem table3_h : table3.map T.h = [1, 2, 1, 2, 3] := by decide

theorem table3_AM : table3.map (fun t => cmpsM (ip t)) = [7, 6, 7, 6, 5] := by decide

theorem table3_AN : table3.map (fun t => cmpsN (ip t)) = [7, 6, 8, 6, 5] := by decide

theorem table3_bst : table3.map bstW = [1/6, 1/6, 1/3, 1/6, 1/6] := by
  simp [table3, t1, t2, t3, t4, t5, bstW, size]; norm_num

theorem table3_unif : table3.map (mbW unifQ) = [1/5, 1/5, 1/5, 1/5, 1/5] := by
  simp [table3, mbW_unifQ, t1, t2, t3, t4, t5, size, catalan_three]

theorem catalan_four : catalan 4 = 14 := by
  rw [catalan_eq_centralBinom_div]; decide

/-- 一様モデルで E[A_M] = 31/5（n = 3） -/
theorem unif_EAM_3 : E (mbW unifQ) 3 (fun t => (cmpsM (ip t) : ℚ)) = 31 / 5 := by
  rw [unif_EAM 3 (by norm_num), catalan_four, catalan_three]; norm_num

/-- BST モデルで E[A_M] = 19/3（n = 3） -/
theorem bst_EAM_3 : E bstW 3 (fun t => (cmpsM (ip t) : ℚ)) = 19 / 3 := by
  rw [bst_EAM 3 (by norm_num)]
  simp [sum_range_succ, Nat.factorial]; norm_num

/-! ## 挿入順（キー 0, …, n−1） -/

/-- キーつきの二分探索木 -/
inductive KT where
  | leaf : KT
  | node : KT → ℕ → KT → KT
  deriving DecidableEq

/-- 二分探索木への挿入 -/
def KT.insert (x : ℕ) : KT → KT
  | leaf => node leaf x leaf
  | node l k r => if x < k then node (l.insert x) k r else node l k (r.insert x)

/-- キーを忘れた形 -/
def KT.shape : KT → T
  | leaf => .nil
  | node l _ r => .node l.shape r.shape

/-- 置換の列挙（`x` を各位置に差し込む。構造的再帰なので `decide` で計算できる） -/
def insertAll (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

def perms : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertAll x)

/-- `perms (0, …, n−1)` は重複のない `n!` 個の置換（n ≤ 5） -/
theorem perms_ok : ∀ n ∈ [1, 2, 3, 4, 5],
    (perms (List.range n)).length = n.factorial ∧ (perms (List.range n)).Nodup ∧
      ∀ σ ∈ perms (List.range n), σ.Perm (List.range n) := by
  decide +kernel

/-- 列 σ の順に挿入してできる木の形 -/
def bstShape (σ : List ℕ) : T := (σ.foldl (fun t x => t.insert x) KT.leaf).shape

/-- n = 3：両側に子を持つ木を生む挿入順はちょうど 102 と 120 の 2 通り（6 通り中） -/
theorem n3_balanced_orders :
    ((perms [0, 1, 2]).filter (fun σ => bstShape σ = t3)).Perm
      [[1, 0, 2], [1, 2, 0]] := by
  decide

/-- n = 3：ほかの 4 つの形はそれぞれ 1 通りの挿入順から生じる -/
theorem n3_other_orders :
    [t1, t2, t4, t5].map (fun t => ((perms [0, 1, 2]).filter
      (fun σ => bstShape σ = t)).length) = [1, 1, 1, 1] := by
  decide

/-- 形 `t` の各節点 `v` の部分木の大きさの積 `∏_v |t_v|` -/
def hookProd : T → ℕ
  | .nil => 1
  | .node l r => (l.size + r.size + 1) * hookProd l * hookProd r

theorem hookProd_pos (t : T) : 0 < hookProd t := by
  induction t with
  | nil => simp [hookProd]
  | node l r ihl ihr => simp only [hookProd]; positivity

/-- `bstW t = 1 / ∏_v |t_v|`（ポスター「形 t の確率は ∏_v 1/|t_v|」） -/
theorem bstW_eq_hook (t : T) : bstW t = 1 / hookProd t := by
  induction t with
  | nil => simp [bstW, hookProd]
  | node l r ihl ihr =>
    simp only [bstW, hookProd, ihl, ihr]; push_cast
    have := hookProd_pos l
    have := hookProd_pos r
    field_simp

/-- n ≤ 4 の全数検査：各挿入順 σ について，σ と同じ形を生む挿入順の数は `n! · bstW = n! / ∏_v |t_v|`
（ポスターの `bst_perm_law` の小さい n での確認。一般の n の証明ではない） -/
theorem perm_law_small :
    ∀ n ∈ [1, 2, 3, 4], ∀ σ ∈ perms (List.range n),
      ((perms (List.range n)).filter (fun τ => bstShape τ = bstShape σ)).length *
        hookProd (bstShape σ) = n.factorial := by
  decide +kernel

/-! ## Catalan 数の和 -/

theorem catalan_eq (n : ℕ) : catalan n = (2 * n).factorial / (n.factorial * n.factorial) / (n + 1) := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_eq_factorial_div_factorial (by omega), show 2 * n - n = n by omega]

/-- `C_1 + … + C_10 = 23,713`（n ≤ 10 の木の総数） -/
theorem sum_catalan_10 : ∑ n ∈ Icc 1 10, catalan n = 23713 := by
  simp only [catalan_eq]; decide

/-- `C_1 + … + C_15 = 13,402,696`（1 ≤ n ≤ 15 の木の総数） -/
theorem sum_catalan_15 : ∑ n ∈ Icc 1 15, catalan n = 13402696 := by
  simp only [catalan_eq]; decide

end Poster
