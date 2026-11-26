import PosterProofs.Exec
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-!
# 確率の層：分裂則で引数化した層と，その実例

* `mbW q`     : 分裂則 `q(n, k)`（`n` 節点の木の左部分木が `k` 節点になる確率）による木の重み
* `E w n f`   : 重み `w` による，節点数 `n` の木の上の `f` の期待値（有理数の有限和）
* `mb_EAM`    : どの分裂則でも `E[A_M] = 3n − 1 − E[h]`
* `mb_EAN`    : どの分裂則でも `E[A_N] = 2n + 1 − E[h] + E[L]`
* BST の層    : `bstW = mbW (1/n)`，`P(h ≥ m) = 1/m!`（`bst_Pge`），
                `E[A_M] = 3n − 1 − Σ_{m=1}^{n} 1/m!`（`bst_EAM`）
* 一様の層    : すべての形が `1/C_n`，`C_n E_n[h] = C_{n+1} − C_n`，`E[A_M] = 3n − C_{n+1}/C_n`
* β 分裂      : `a_k = (β+2)_k/(k+1)!`，`β > −2` で分裂則（`beta_EAM`），
                `β = 0` が BST，`β = −3/2` が一様
-/

namespace Poster
open T Finset

/-! ## 和の補題 -/

theorem tsum_mul_right (n : ℕ) (c : ℚ) (f : T → ℚ) :
    tsum n (fun t => f t * c) = tsum n f * c := by
  simp_rw [mul_comm _ c]; exact tsum_mul_left n c f

theorem tsum_zero' (n : ℕ) : tsum n (fun _ => 0) = 0 := by
  simpa using tsum_mul_left n 0 (fun _ => 0)

/-- 左右独立な積の和は和の積 -/
theorem tsum_prod (k m : ℕ) (a b : T → ℚ) :
    tsum k (fun l => tsum m (fun r => a l * b r)) = tsum k a * tsum m b := by
  simp_rw [tsum_mul_left]; exact tsum_mul_right k _ a

theorem tsum_sum_range (n K : ℕ) (g : ℕ → T → ℚ) :
    tsum n (fun t => ∑ m ∈ range K, g m t) = ∑ m ∈ range K, tsum n (g m) := by
  induction K with
  | zero => simpa using tsum_zero' n
  | succ K ih => simp_rw [sum_range_succ]; rw [tsum_add, ih]

theorem catalan_pos (n : ℕ) : 0 < catalan n := by
  have := succ_mul_catalan_eq_centralBinom n
  have := Nat.centralBinom_pos n
  rcases Nat.eq_zero_or_pos (catalan n) with h | h
  · simp_all
  · exact h

/-- 数え上げ：`Σ_{j<n} [a ≤ j] = n − a` -/
theorem sum_range_ite_le (n a : ℕ) (c : ℚ) :
    ∑ j ∈ range n, (if a ≤ j then c else 0) = ((n - a : ℕ) : ℚ) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    split_ifs with h
    · rw [show n + 1 - a = (n - a) + 1 by omega]; push_cast; ring
    · rw [show n + 1 - a = n - a by omega]; ring

/-- `x ≤ n` なら `x = Σ_{m<n} [m + 1 ≤ x]` -/
theorem sum_range_indicator (n x : ℕ) (hx : x ≤ n) :
    ∑ m ∈ range n, (if m + 1 ≤ x then (1 : ℚ) else 0) = x := by
  have e : ∀ m ∈ range n, (if m + 1 ≤ x then (1 : ℚ) else 0) = 1 - (if x ≤ m then 1 else 0) := by
    intro m _
    by_cases h1 : m + 1 ≤ x <;> by_cases h2 : x ≤ m <;> simp [h1, h2] <;> omega
  rw [sum_congr rfl e, sum_sub_distrib, sum_range_ite_le]
  simp [Nat.cast_sub hx]

/-! ## 分裂則で引数化した層 -/

/-- 分裂則 `q` による木の重み（ポスターの `mbW`） -/
def mbW (q : ℕ → ℕ → ℚ) : T → ℚ
  | nil => 1
  | node l r => q (l.size + r.size + 1) l.size * mbW q l * mbW q r

/-- 重み `w` による期待値 -/
def E (w : T → ℚ) (n : ℕ) (f : T → ℚ) : ℚ := tsum n (fun t => w t * f t)

/-- 分裂則：各 `n ≥ 1` で `Σ_{k<n} q(n, k) = 1` -/
def IsSplitLaw (q : ℕ → ℕ → ℚ) : Prop := ∀ n, ∑ k ∈ range (n + 1), q (n + 1) k = 1

/-- 根での分解（ポスターの `bstE_succ` の分裂則版） -/
theorem E_succ (q : ℕ → ℕ → ℚ) (n : ℕ) (f : T → ℚ) :
    E (mbW q) (n + 1) f = ∑ k ∈ range (n + 1), q (n + 1) k *
      tsum k (fun l => tsum (n - k) (fun r => mbW q l * mbW q r * f (node l r))) := by
  rw [E, tsum_succ]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  rw [← tsum_mul_left]
  apply tsum_congr; intro l hl
  rw [← tsum_mul_left]
  apply tsum_congr; intro r hr
  simp only [mbW, hl, hr, show k + (n - k) + 1 = n + 1 by omega]
  ring

/-- 重みの総和は 1 -/
theorem E_one {q : ℕ → ℕ → ℚ} (hq : IsSplitLaw q) (n : ℕ) :
    E (mbW q) n (fun _ => 1) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [E, tsum_zero, mbW]
    | succ n =>
      rw [E_succ]
      conv_rhs => rw [← hq n]
      refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.1 hk
      have h1 := ih k (by omega)
      have h2 := ih (n - k) (by omega)
      simp only [E, mul_one] at h1 h2 ⊢
      rw [tsum_prod, h1, h2, mul_one, mul_one]

theorem E_linear_const {q : ℕ → ℕ → ℚ} (hq : IsSplitLaw q) (n : ℕ) (c : ℚ) (f : T → ℚ) :
    E (mbW q) n (fun t => c - f t) = c - E (mbW q) n f := by
  have h1 := E_one hq n
  simp only [E, mul_one] at h1 ⊢
  simp_rw [mul_sub]
  rw [tsum_sub, tsum_mul_right, h1, one_mul]

/-- **どの分裂則でも** `E[A_M] = 3n − 1 − E[h]`（ポスターの `mb_EAM`） -/
theorem mb_EAM {q : ℕ → ℕ → ℚ} (hq : IsSplitLaw q) (n : ℕ) (hn : 1 ≤ n) :
    E (mbW q) n (fun t => (cmpsM (ip t) : ℚ)) = 3 * n - 1 - E (mbW q) n (fun t => (t.h : ℚ)) := by
  rw [← E_linear_const hq]
  unfold E
  apply tsum_congr; intro t ht
  have := central_M_exec t (fun h => by subst h; simp [size] at ht; omega)
  congr 1
  have : (cmpsM (ip t) : ℚ) + t.h + 1 = 3 * t.size := by exact_mod_cast this
  rw [← ht]; linarith

/-- **どの分裂則でも** `E[A_N] = 2n + 1 − E[h] + E[L]` -/
theorem mb_EAN {q : ℕ → ℕ → ℚ} (hq : IsSplitLaw q) (n : ℕ) (hn : 1 ≤ n) :
    E (mbW q) n (fun t => (cmpsN (ip t) : ℚ)) =
      2 * n + 1 - E (mbW q) n (fun t => (t.h : ℚ)) + E (mbW q) n (fun t => (t.leaves : ℚ)) := by
  have hE : E (mbW q) n (fun t => (cmpsN (ip t) : ℚ)) =
      E (mbW q) n (fun t => (2 * n + 1) - ((t.h : ℚ) - t.leaves)) := by
    unfold E
    apply tsum_congr; intro t ht
    have := central_N_exec t (fun h => by subst h; simp [size] at ht; omega)
    congr 1
    have : (cmpsN (ip t) : ℚ) + t.h = 2 * t.size + 1 + t.leaves := by exact_mod_cast this
    rw [← ht]; linarith
  rw [hE, E_linear_const hq]
  simp only [E]; simp_rw [mul_sub]; rw [tsum_sub]; ring

/-! ## BST の層 -/

/-- ポスターの `bstW`：`bstW ⟨l, r⟩ = bstW l · bstW r / (|l| + |r| + 1)` -/
def bstW : T → ℚ
  | nil => 1
  | node l r => bstW l * bstW r / (l.size + r.size + 1)

/-- BST の分裂則 `q(n, k) = 1/n` -/
def bstQ (n _k : ℕ) : ℚ := 1 / n

/-- `q(n, k) = 1/n` で `mbW = bstW` -/
theorem mbW_bstQ (t : T) : mbW bstQ t = bstW t := by
  induction t with
  | nil => rfl
  | node l r ihl ihr => simp only [mbW, bstW, bstQ, ihl, ihr]; push_cast; ring

theorem bstQ_law : IsSplitLaw bstQ := by
  intro n; simp [bstQ]; field_simp

theorem bstW_pos (t : T) : 0 < bstW t := by
  induction t with
  | nil => simp [bstW]
  | node l r ihl ihr => simp only [bstW]; positivity

/-- 指示関数 `[m ≤ h]` -/
def hge (m : ℕ) (t : T) : ℚ := if m ≤ t.h then 1 else 0

/-- `P(hₙ ≥ m)` の値の形 -/
def Pval (n m : ℕ) : ℚ := if m = 0 then 1 else if m ≤ n then 1 / (m.factorial : ℚ) else 0

/-- `P(hₙ ≥ m) = 1/m!`（`1 ≤ m ≤ n`），`m > n` なら 0（ポスターの `bst_Pge`） -/
theorem bst_Pge (n m : ℕ) : E (mbW bstQ) n (hge m) = Pval n m := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have := E_one bstQ_law n
      simp only [hge, Nat.zero_le, if_true, Pval] at this ⊢; exact this
    cases n with
    | zero =>
      simp [E, tsum_zero, hge, h, Pval, show m ≠ 0 by omega, show ¬ m ≤ 0 by omega]
    | succ n =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [E_succ, sum_range_succ]
      -- 右部分木が空でない（k < n）：h は右部分木の h
      have hk : ∀ k ∈ range n, bstQ (n + 1) k *
          tsum k (fun l => tsum (n - k) (fun r =>
            mbW bstQ l * mbW bstQ r * hge (m' + 1) (node l r))) =
          (1 / (n + 1 : ℚ)) * Pval (n - k) (m' + 1) := by
        intro k hk
        have hk := mem_range.1 hk
        have e : tsum k (fun l => tsum (n - k) (fun r =>
            mbW bstQ l * mbW bstQ r * hge (m' + 1) (node l r))) =
            tsum k (fun l => tsum (n - k) (fun r => mbW bstQ l * (mbW bstQ r * hge (m' + 1) r))) := by
          apply tsum_congr; intro l _; apply tsum_congr; intro r hr
          have : r ≠ nil := fun h' => by subst h'; simp [size] at hr; omega
          simp only [hge, h, this, if_false]; ring
        rw [e, tsum_prod]
        have h1 := E_one bstQ_law k
        have h2 := ih (n - k) (by omega) (m' + 1)
        simp only [E, mul_one] at h1 h2
        simp only [h1, h2, one_mul, bstQ, Nat.cast_add, Nat.cast_one]
      -- 右部分木が空（k = n）：h は左部分木の h + 1
      have hn : bstQ (n + 1) n *
          tsum n (fun l => tsum (n - n) (fun r =>
            mbW bstQ l * mbW bstQ r * hge (m' + 1) (node l r))) =
          (1 / (n + 1 : ℚ)) * Pval n m' := by
        rw [Nat.sub_self]
        simp only [tsum_zero, mbW, mul_one, hge, h, if_true, bstQ]
        have h2 := ih n (by omega) m'
        simp only [E, hge] at h2
        rw [← h2]; push_cast
        congr 1
      rw [sum_congr rfl hk, hn, ← mul_sum, ← mul_add]
      -- 閉じた形の計算
      have hsum : ∑ k ∈ range n, Pval (n - k) (m' + 1) =
          ∑ j ∈ range n, (if m' ≤ j then 1 / ((m' + 1).factorial : ℚ) else 0) := by
        rw [← sum_range_reflect (fun j => if m' ≤ j then 1 / ((m' + 1).factorial : ℚ) else 0) n]
        refine sum_congr rfl fun k hk => ?_
        have hk := mem_range.1 hk
        simp only [Pval, Nat.add_one_ne_zero, ite_false]
        split_ifs <;> first | rfl | omega
      rw [hsum, sum_range_ite_le]
      have hf : ((m' + 1).factorial : ℚ) = (m' + 1) * (m'.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfp : (0 : ℚ) < m'.factorial := by exact_mod_cast Nat.factorial_pos m'
      by_cases hle : m' ≤ n
      · have hP : Pval n m' = 1 / (m'.factorial : ℚ) := by
          unfold Pval
          split_ifs with h0
          · subst h0; simp
          · rfl
        rw [hP]
        unfold Pval
        rw [if_neg (Nat.add_one_ne_zero m'), if_pos (show m' + 1 ≤ n + 1 by omega)]
        rw [hf, Nat.cast_sub hle]
        field_simp
        ring
      · have hP : Pval n m' = 0 := by
          unfold Pval; rw [if_neg (show m' ≠ 0 by omega), if_neg hle]
        rw [hP, show n - m' = 0 by omega]
        unfold Pval
        rw [if_neg (Nat.add_one_ne_zero m'), if_neg (show ¬ m' + 1 ≤ n + 1 by omega)]
        simp

/-- BST モデルで `E[h] = Σ_{m=1}^{n} 1/m!` -/
theorem bst_Eh (n : ℕ) :
    E (mbW bstQ) n (fun t => (t.h : ℚ)) = ∑ m ∈ range n, 1 / ((m + 1).factorial : ℚ) := by
  have e : E (mbW bstQ) n (fun t => (t.h : ℚ)) =
      ∑ m ∈ range n, E (mbW bstQ) n (hge (m + 1)) := by
    unfold E
    rw [← tsum_sum_range]
    apply tsum_congr; intro t ht
    rw [← mul_sum]; congr 1
    simp only [hge]
    rw [sum_range_indicator n t.h (ht ▸ h_le_size t)]
  rw [e]
  refine sum_congr rfl fun m hm => ?_
  rw [bst_Pge]; simp [Pval, show m + 1 ≤ n from mem_range.1 hm]

/-- **BST モデル**：`E[A_M] = 3n − 1 − Σ_{m=1}^{n} 1/m!`（ポスターの `bst_EAM`） -/
theorem bst_EAM (n : ℕ) (hn : 1 ≤ n) :
    E bstW n (fun t => (cmpsM (ip t) : ℚ)) =
      3 * n - 1 - ∑ m ∈ range n, 1 / ((m + 1).factorial : ℚ) := by
  have : bstW = mbW bstQ := funext fun t => (mbW_bstQ t).symm
  rw [this, mb_EAM bstQ_law n hn, bst_Eh]

/-! ## 一様（Catalan）の層 -/

/-- 一様モデルの分裂則 `q(n, k) = C_k C_{n−1−k} / C_n` -/
def unifQ (n k : ℕ) : ℚ := (catalan k * catalan (n - 1 - k) : ℚ) / catalan n

theorem catalan_conv (n : ℕ) :
    ∑ k ∈ range (n + 1), (catalan k * catalan (n - k) : ℚ) = catalan (n + 1) := by
  rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; push_cast; rfl

theorem unifQ_law : IsSplitLaw unifQ := by
  intro n
  simp only [unifQ, show ∀ k, n + 1 - 1 - k = n - k from fun k => by omega]
  rw [← sum_div, catalan_conv]
  have := catalan_pos (n + 1)
  field_simp

/-- 一様モデルでは，すべての形の重みが `1/C_n` -/
theorem mbW_unifQ (t : T) : mbW unifQ t = 1 / catalan t.size := by
  induction t with
  | nil => simp [mbW, size]
  | node l r ihl ihr =>
    simp only [mbW, unifQ, ihl, ihr, size, show l.size + r.size + 1 - 1 - l.size = r.size by omega]
    have := catalan_pos l.size
    have := catalan_pos r.size
    have := catalan_pos (l.size + r.size + 1)
    field_simp

/-- `Σ_{|t|=n} h(t) = C_{n+1} − C_n`，すなわち `C_n E_n[h] = C_{n+1} − C_n` -/
theorem unif_sum_h (n : ℕ) :
    tsum n (fun t => (t.h : ℚ)) = catalan (n + 1) - catalan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [tsum_zero, h, catalan_one]
    | succ n =>
      rw [tsum_succ, sum_range_succ]
      have hk : ∀ k ∈ range n, tsum k (fun l => tsum (n - k) (fun r => ((node l r).h : ℚ))) =
          catalan k * (catalan (n - k + 1) - catalan (n - k)) := by
        intro k hk
        have hk := mem_range.1 hk
        have e : tsum k (fun l => tsum (n - k) (fun r => ((node l r).h : ℚ))) =
            tsum k (fun l => tsum (n - k) (fun r => (fun _ => (1 : ℚ)) l * (r.h : ℚ))) := by
          apply tsum_congr; intro l _; apply tsum_congr; intro r hr
          have : r ≠ nil := fun h' => by subst h'; simp [size] at hr; omega
          simp [h, this]
        rw [e, tsum_prod, tsum_one, ih (n - k) (by omega)]
      have hn : tsum n (fun l => tsum (n - n) (fun r => ((node l r).h : ℚ))) =
          (catalan (n + 1) - catalan n) + catalan n := by
        rw [Nat.sub_self]
        simp only [tsum_zero, h, if_true]
        push_cast
        rw [tsum_add, ih n (by omega), tsum_one]
      rw [sum_congr rfl hk, hn]
      -- Catalan 数の畳み込みで整理
      have c1 := catalan_conv (n + 1)
      have c0 := catalan_conv n
      rw [sum_range_succ, sum_range_succ] at c1
      rw [sum_range_succ] at c0
      simp only [show n + 1 - n = 1 by omega, show n + 1 - (n + 1) = 0 by omega,
        Nat.sub_self, catalan_zero, catalan_one] at c1 c0
      have e2 : ∑ k ∈ range n, (catalan k : ℚ) * (catalan (n - k + 1) - catalan (n - k)) =
          ∑ k ∈ range n, (catalan k * catalan (n + 1 - k) : ℚ) -
            ∑ k ∈ range n, (catalan k * catalan (n - k) : ℚ) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k hk => ?_
        rw [show n + 1 - k = n - k + 1 by have := mem_range.1 hk; omega]; ring
      rw [e2]
      push_cast at c1 c0
      linarith

/-- **一様モデル**：`E[A_M] = 3n − C_{n+1}/C_n` -/
theorem unif_EAM (n : ℕ) (hn : 1 ≤ n) :
    E (mbW unifQ) n (fun t => (cmpsM (ip t) : ℚ)) = 3 * n - catalan (n + 1) / catalan n := by
  rw [mb_EAM unifQ_law n hn]
  have e : E (mbW unifQ) n (fun t => (t.h : ℚ)) = (catalan (n + 1) - catalan n) / catalan n := by
    unfold E
    rw [tsum_congr (g := fun t => (1 / (catalan n : ℚ)) * (t.h : ℚ))
      (fun t ht => by rw [mbW_unifQ, ht]), tsum_mul_left, unif_sum_h]
    ring
  rw [e]
  have := catalan_pos n
  field_simp
  ring

/-! ## Aldous の β 分裂 -/

/-- 重み `a_k = (β+2)_k / (k+1)!`（上昇階乗） -/
def betaA (β : ℚ) (k : ℕ) : ℚ := (∏ i ∈ range k, (β + 2 + i)) / ((k + 1).factorial : ℚ)

/-- β 分裂の分裂則 `q(n, k) = a_k a_{n−1−k} / Σ_j a_j a_{n−1−j}` -/
def betaQ (β : ℚ) (n k : ℕ) : ℚ :=
  betaA β k * betaA β (n - 1 - k) / ∑ j ∈ range n, betaA β j * betaA β (n - 1 - j)

theorem betaA_pos {β : ℚ} (hβ : -2 < β) (k : ℕ) : 0 < betaA β k := by
  unfold betaA
  apply div_pos
  · apply prod_pos; intro i _; have : (0 : ℚ) ≤ i := Nat.cast_nonneg i; linarith
  · exact_mod_cast Nat.factorial_pos _

/-- `β > −2` なら分裂則になる -/
theorem betaQ_law {β : ℚ} (hβ : -2 < β) : IsSplitLaw (betaQ β) := by
  intro n
  simp only [betaQ]
  rw [← sum_div]
  apply div_self
  apply ne_of_gt
  apply sum_pos (fun j _ => mul_pos (betaA_pos hβ _) (betaA_pos hβ _)) (by simp)

/-- **β 分裂**：`β > −2` のすべてで `E[A_M] = 3n − 1 − E[h]`（ポスターの `beta_EAM`） -/
theorem beta_EAM {β : ℚ} (hβ : -2 < β) (n : ℕ) (hn : 1 ≤ n) :
    E (mbW (betaQ β)) n (fun t => (cmpsM (ip t) : ℚ)) =
      3 * n - 1 - E (mbW (betaQ β)) n (fun t => (t.h : ℚ)) :=
  mb_EAM (betaQ_law hβ) n hn

theorem betaA_zero (k : ℕ) : betaA 0 k = 1 := by
  unfold betaA
  have : ∀ k, ∏ i ∈ range k, ((0 : ℚ) + 2 + i) = ((k + 1).factorial : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [prod_range_succ, ih, Nat.factorial_succ (k + 1)]; push_cast; ring
  rw [this]
  exact div_self (by exact_mod_cast (Nat.factorial_pos _).ne')

/-- `β = 0` は BST モデル（`mbW_beta_zero`） -/
theorem mbW_beta_zero (t : T) : mbW (betaQ 0) t = bstW t := by
  have : betaQ 0 = bstQ := by
    funext n k; simp [betaQ, betaA_zero, bstQ]
  rw [this, mbW_bstQ]

/-- `β = −3/2` では `a_k = C_k / 4^k` -/
theorem betaA_half (k : ℕ) : betaA (-3 / 2) k = catalan k / 4 ^ k := by
  induction k with
  | zero => simp [betaA]
  | succ k ih =>
    have hrec : betaA (-3 / 2) (k + 1) = betaA (-3 / 2) k * ((-3 / 2 + 2 + k) / (k + 2)) := by
      unfold betaA
      rw [prod_range_succ, Nat.factorial_succ (k + 1)]
      have := Nat.factorial_pos (k + 1)
      push_cast
      field_simp
      ring
    have hc : ((k + 2) * catalan (k + 1) : ℚ) = 2 * (2 * k + 1) * catalan k := by
      have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
      have h2 := succ_mul_catalan_eq_centralBinom k
      have h3 := Nat.succ_mul_centralBinom_succ k
      have : (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (2 * (2 * k + 1) * catalan k) := by
        rw [h1, h3, ← h2]; ring
      have := Nat.eq_of_mul_eq_mul_left (by omega) this
      exact_mod_cast this
    rw [hrec, ih]
    have hk : (0 : ℚ) < k + 2 := by positivity
    have : (catalan (k + 1) : ℚ) = 2 * (2 * k + 1) * catalan k / (k + 2) := by
      field_simp; linarith
    rw [this]
    field_simp
    ring

/-- `β = −3/2` は一様モデル（`mbW_beta_half`）：すべての形の重みが `1/C_n` -/
theorem mbW_beta_half (t : T) : mbW (betaQ (-3 / 2)) t = 1 / catalan t.size := by
  rw [← mbW_unifQ]
  induction t with
  | nil => rfl
  | node l r ihl ihr =>
    simp only [mbW, ihl, ihr]
    congr 2
    simp only [betaQ, unifQ, betaA_half, show l.size + r.size + 1 - 1 - l.size = r.size by omega]
    have e : ∀ j ∈ range (l.size + r.size + 1),
        (catalan j / 4 ^ j : ℚ) * (catalan (l.size + r.size + 1 - 1 - j) /
          4 ^ (l.size + r.size + 1 - 1 - j)) =
        (catalan j * catalan (l.size + r.size - j) : ℚ) / 4 ^ (l.size + r.size) := by
      intro j hj
      have hj := mem_range.1 hj
      rw [show l.size + r.size + 1 - 1 - j = l.size + r.size - j by omega]
      rw [show (4 : ℚ) ^ (l.size + r.size) = 4 ^ j * 4 ^ (l.size + r.size - j) by
        rw [← pow_add]; congr 1; omega]
      field_simp
    rw [sum_congr rfl e, ← sum_div, catalan_conv]
    rw [show (4 : ℚ) ^ (l.size + r.size) = 4 ^ l.size * 4 ^ r.size by rw [pow_add]]
    have := catalan_pos (l.size + r.size + 1)
    field_simp

end Poster
