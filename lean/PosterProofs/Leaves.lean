import PosterProofs.Prob

/-!
# 発展：一様モデルでの葉の数と算法 N の期待値

ポスター「発展」の中心極限定理 `4(A_N − E_n[A_N])/√n → N(0, 1)` で中心化に使う
平均 `E_n[A_N]` の閉じた形を与える。

* `unif_sum_L` : `Σ_{|t|=n} L(t) = n C_{n−1}`，すなわち一様モデルで `C_n E_n[L] = n C_{n−1}`
* `unif_EL`    : 一様モデルで `E_n[L] = n C_{n−1} / C_n`
* `unif_EAN`   : 一様モデルで `E_n[A_N] = 2n + 2 − C_{n+1}/C_n + n C_{n−1}/C_n`
* `unif_EAN_rat` : 同じ値の有理式 `2n + 2 − 2(2n+1)/(n+2) + n(n+1)/(2(2n−1))`
-/

namespace Poster
open T Finset

theorem leaves_node {l r : T} (h : ¬(l = nil ∧ r = nil)) :
    (node l r).leaves = l.leaves + r.leaves := by
  simp [leaves, h]

/-- 重みつきの Catalan 畳み込み：`2 Σ_{j=0}^{m} (j+1) C_j C_{m−j} = (m+2) C_{m+1}`。
`j ↔ m − j` の対称性で `(j+1) + (m−j+1) = m + 2` とまとめる。 -/
theorem catalan_conv_weighted (m : ℕ) :
    2 * ∑ j ∈ range (m + 1), ((j + 1 : ℚ) * catalan j * catalan (m - j)) =
      (m + 2) * catalan (m + 1) := by
  have hr : ∑ j ∈ range (m + 1), ((j + 1 : ℚ) * catalan j * catalan (m - j)) =
      ∑ j ∈ range (m + 1), ((((m - j : ℕ) : ℚ) + 1) * catalan (m - j) * catalan j) := by
    rw [← sum_range_reflect (fun j => (((m - j : ℕ) : ℚ) + 1) * catalan (m - j) * catalan j) (m + 1)]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    simp only [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
  rw [two_mul]
  nth_rewrite 2 [hr]
  rw [← sum_add_distrib, ← catalan_conv, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [Nat.cast_sub (by omega : j ≤ m)]
  ring

/-- `Σ_{|t|=n} L(t) = n C_{n−1}`，すなわち一様モデルで `C_n E_n[L] = n C_{n−1}` -/
theorem unif_sum_L (n : ℕ) :
    tsum n (fun t => (t.leaves : ℚ)) = n * catalan (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [tsum_zero, leaves]
    | 1, _ => simp [tsum_succ, tsum_zero, leaves]
    | m + 2, ih =>
      rw [tsum_succ]
      -- 節点数が 2 以上なので L(⟨l, r⟩) = L(l) + L(r)
      have hk : ∀ k ∈ range (m + 2),
          tsum k (fun l => tsum (m + 1 - k) (fun r => ((node l r).leaves : ℚ))) =
          catalan (m + 1 - k) * ((k : ℚ) * catalan (k - 1)) +
            catalan k * (((m + 1 - k : ℕ) : ℚ) * catalan (m + 1 - k - 1)) := by
        intro k hk
        have hk := mem_range.1 hk
        have e : tsum k (fun l => tsum (m + 1 - k) (fun r => ((node l r).leaves : ℚ))) =
            tsum k (fun l => (catalan (m + 1 - k) : ℚ) * l.leaves +
              tsum (m + 1 - k) (fun r => (r.leaves : ℚ))) := by
          apply tsum_congr; intro l hl
          have e2 : tsum (m + 1 - k) (fun r => ((node l r).leaves : ℚ)) =
              tsum (m + 1 - k) (fun r => (l.leaves : ℚ) + r.leaves) := by
            apply tsum_congr; intro r hr
            have : ¬(l = nil ∧ r = nil) := by
              rintro ⟨rfl, rfl⟩; simp [size] at hl hr; omega
            rw [leaves_node this]; push_cast; rfl
          rw [e2, tsum_add, tsum_const, length_trees]
        rw [e, tsum_add, tsum_mul_left, tsum_const, length_trees, ih k (by omega),
          ih (m + 1 - k) (by omega)]
      rw [sum_congr rfl hk, sum_add_distrib]
      -- 左の項：k = 0 を外して添字をずらす
      have h1 : ∑ k ∈ range (m + 2), (catalan (m + 1 - k) : ℚ) * ((k : ℚ) * catalan (k - 1)) =
          ∑ j ∈ range (m + 1), ((j + 1 : ℚ) * catalan j * catalan (m - j)) := by
        rw [sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        refine sum_congr rfl fun j hj => ?_
        simp only [show m + 1 - (j + 1) = m - j by omega, Nat.add_sub_cancel]
        push_cast; ring
      -- 右の項：k = m + 1 を外して添字を反転する
      have h2 : ∑ k ∈ range (m + 2),
          (catalan k : ℚ) * (((m + 1 - k : ℕ) : ℚ) * catalan (m + 1 - k - 1)) =
          ∑ j ∈ range (m + 1), ((j + 1 : ℚ) * catalan j * catalan (m - j)) := by
        rw [sum_range_succ]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
        rw [← sum_range_reflect (fun j => ((j + 1 : ℚ) * catalan j * catalan (m - j))) (m + 1)]
        refine sum_congr rfl fun k hk => ?_
        have hk := mem_range.1 hk
        simp only [show m + 1 - 1 - k = m - k by omega, show m - (m - k) = k by omega,
          show m + 1 - k - 1 = m - k by omega]
        rw [show m + 1 - k = (m - k) + 1 by omega]
        push_cast; ring
      rw [h1, h2, ← two_mul, catalan_conv_weighted]
      push_cast
      simp

/-- **一様モデル**：`E_n[L] = n C_{n−1} / C_n` -/
theorem unif_EL (n : ℕ) :
    E (mbW unifQ) n (fun t => (t.leaves : ℚ)) = n * catalan (n - 1) / catalan n := by
  unfold E
  rw [tsum_congr (g := fun t => (1 / (catalan n : ℚ)) * (t.leaves : ℚ))
    (fun t ht => by rw [mbW_unifQ, ht]), tsum_mul_left, unif_sum_L]
  ring

/-- 一様モデルで `E_n[h] = (C_{n+1} − C_n)/C_n` -/
theorem unif_Eh (n : ℕ) :
    E (mbW unifQ) n (fun t => (t.h : ℚ)) = (catalan (n + 1) - catalan n) / catalan n := by
  unfold E
  rw [tsum_congr (g := fun t => (1 / (catalan n : ℚ)) * (t.h : ℚ))
    (fun t ht => by rw [mbW_unifQ, ht]), tsum_mul_left, unif_sum_h]
  ring

/-- **一様モデル**：`E_n[A_N] = 2n + 2 − C_{n+1}/C_n + n C_{n−1}/C_n` -/
theorem unif_EAN (n : ℕ) (hn : 1 ≤ n) :
    E (mbW unifQ) n (fun t => (cmpsN (ip t) : ℚ)) =
      2 * n + 2 - catalan (n + 1) / catalan n + n * catalan (n - 1) / catalan n := by
  rw [mb_EAN unifQ_law n hn, unif_Eh, unif_EL]
  have := catalan_pos n
  field_simp
  ring

/-- Catalan 数の比：`(n+2) C_{n+1} = 2(2n+1) C_n` -/
theorem catalan_succ_ratio (n : ℕ) :
    ((n + 2) * catalan (n + 1) : ℚ) = 2 * (2 * n + 1) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 := Nat.succ_mul_centralBinom_succ n
  have : (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
    rw [h1, h3, ← h2]; ring
  have := Nat.eq_of_mul_eq_mul_left (by omega) this
  exact_mod_cast this

/-- **一様モデル**：`E_n[A_N] = 2n + 2 − 2(2n+1)/(n+2) + n(n+1)/(2(2n−1))`（`n ≥ 1`）。
主要項は `9n/4` で，`A_N` の中心極限定理の中心化に使う平均である。 -/
theorem unif_EAN_rat (n : ℕ) (hn : 1 ≤ n) :
    E (mbW unifQ) n (fun t => (cmpsN (ip t) : ℚ)) =
      2 * n + 2 - 2 * (2 * n + 1) / (n + 2) + n * (n + 1) / (2 * (2 * n - 1)) := by
  rw [unif_EAN n hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have r1 := catalan_succ_ratio (m + 1)
  have r0 := catalan_succ_ratio m
  have c0 := catalan_pos m
  have c1 := catalan_pos (m + 1)
  push_cast at r1 r0 ⊢
  have hC1 : (catalan (m + 1 + 1) : ℚ) = 2 * (2 * (m + 1) + 1) * catalan (m + 1) / (m + 1 + 2) := by
    field_simp; linarith
  have hC0 : (catalan m : ℚ) = (m + 2) * catalan (m + 1) / (2 * (2 * m + 1)) := by
    field_simp; linarith
  rw [hC1, hC0]
  have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have e1 : (2 * (m : ℚ) + 1) ≠ 0 := by linarith
  have e2 : (2 * ((m : ℚ) + 1) - 1) ≠ 0 := by linarith
  have e3 : ((m : ℚ) + 1 + 2) ≠ 0 := by linarith
  have e4 : ((m : ℚ) + 2) ≠ 0 := by linarith
  rw [show 2 * ((m : ℚ) + 1) - 1 = 2 * m + 1 by ring]
  field_simp
  ring

end Poster
