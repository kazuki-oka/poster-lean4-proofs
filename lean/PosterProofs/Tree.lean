import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 二分木・木ごとの量・木の列挙

ポスター「列から二分木へ」「何を調べているか」の定義。

* `T`        : 二分木（ラベルなし）
* `T.size`   : 節点数 `n = |t|`
* `T.h`      : 最終スタック高 `h`。根から「右があれば右，なければ左」へ降り，
               左へ降りた回数に 1 を加えた値
* `T.leaves` : 葉（子を持たない節点）の数 `L`
* `T.ip`     : 節点を中間順に `1, …, n` と番号づけ，その番号を先行順に並べた列 `ip(t)`
* `trees n`  : 節点数 `n` の木をすべて並べたリスト（重複なし・長さ `C_n`）
-/

namespace Poster

inductive T where
  | nil : T
  | node : T → T → T
  deriving DecidableEq, Repr

namespace T

/-- 節点数 -/
def size : T → ℕ
  | nil => 0
  | node l r => l.size + r.size + 1

/-- 最終スタック高 `h`：右があれば右へ，なければ左へ降り，左へ降りた回数 + 1。 -/
def h : T → ℕ
  | nil => 0
  | node l r => if r = nil then l.h + 1 else r.h

/-- 葉（左右とも空の節点）の数 `L` -/
def leaves : T → ℕ
  | nil => 0
  | node l r => if l = nil ∧ r = nil then 1 else l.leaves + r.leaves

/-- 中間順の番号を `k, k+1, …` から振り，先行順に並べた列 -/
def ipFrom : T → ℕ → List ℕ
  | nil, _ => []
  | node l r, k => (k + l.size) :: (ipFrom l k ++ ipFrom r (k + l.size + 1))

/-- 入力列 `ip(t)`（番号は `1, …, n`） -/
def ip (t : T) : List ℕ := ipFrom t 1

theorem size_pos_of_ne_nil {t : T} (ht : t ≠ nil) : 0 < t.size := by
  cases t with
  | nil => exact absurd rfl ht
  | node l r => simp [size]

theorem eq_nil_of_size_eq_zero {t : T} (ht : t.size = 0) : t = nil := by
  cases t with
  | nil => rfl
  | node l r => simp [size] at ht

theorem h_le_size (t : T) : t.h ≤ t.size := by
  induction t with
  | nil => simp [h]
  | node l r ihl ihr =>
    simp only [h, size]; split <;> omega

theorem h_pos_of_ne_nil {t : T} (ht : t ≠ nil) : 1 ≤ t.h := by
  induction t with
  | nil => exact absurd rfl ht
  | node l r _ ihr =>
    simp only [h]; split
    · omega
    · exact ihr ‹_›

theorem leaves_pos_of_ne_nil {t : T} (ht : t ≠ nil) : 1 ≤ t.leaves := by
  induction t with
  | nil => exact absurd rfl ht
  | node l r ihl ihr =>
    simp only [leaves]; split
    · omega
    · by_cases hl : l = nil
      · have : r ≠ nil := fun hr => ‹¬(l = nil ∧ r = nil)› ⟨hl, hr⟩
        have := ihr this; omega
      · have := ihl hl; omega

theorem length_ipFrom (t : T) (k : ℕ) : (t.ipFrom k).length = t.size := by
  induction t generalizing k with
  | nil => rfl
  | node l r ihl ihr => simp [ipFrom, size, ihl, ihr]

/-- `ipFrom t k` の各要素は `k ≤ x < k + |t|` -/
theorem mem_ipFrom {t : T} {k x : ℕ} (hx : x ∈ t.ipFrom k) : k ≤ x ∧ x < k + t.size := by
  induction t generalizing k with
  | nil => simp [ipFrom] at hx
  | node l r ihl ihr =>
    simp only [ipFrom, List.mem_cons, List.mem_append] at hx
    simp only [size]
    rcases hx with rfl | hx | hx
    · omega
    · have := ihl hx; omega
    · have := ihr hx; omega

end T

open T

/-! ## 木の列挙 -/

/-- 節点数 `n` の木をすべて並べたリスト。左部分木の節点数 `k` で場合分けする。 -/
def trees : ℕ → List T
  | 0 => [nil]
  | n + 1 => (List.finRange (n + 1)).flatMap fun (k : Fin (n + 1)) =>
      (trees k.val).flatMap fun l => (trees (n - k.val)).map fun r => node l r
  decreasing_by all_goals (have := k.isLt; omega)

theorem trees_zero : trees 0 = [nil] := by rw [trees]

theorem trees_succ (n : ℕ) : trees (n + 1) = (List.finRange (n + 1)).flatMap fun (k : Fin (n + 1)) =>
    (trees k.val).flatMap fun l => (trees (n - k.val)).map fun r => node l r := by
  rw [trees]

/-- `trees n` はちょうど節点数 `n` の木の全体 -/
theorem mem_trees {n : ℕ} {t : T} : t ∈ trees n ↔ t.size = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases n with
    | zero =>
      rw [trees_zero]; constructor
      · intro h; simp at h; subst h; rfl
      · intro h; simp [eq_nil_of_size_eq_zero h]
    | succ n =>
      rw [trees_succ]
      cases t with
      | nil => simp [size]
      | node l r =>
        simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, node.injEq, true_and,
          size]
        constructor
        · rintro ⟨⟨k, hk⟩, l', hl', r', hr', rfl, rfl⟩
          rw [ih _ (by omega)] at hl'
          rw [ih _ (by omega)] at hr'
          omega
        · intro hs
          refine ⟨⟨l.size, by omega⟩, l, ?_, r, ?_, rfl, rfl⟩
          · exact (ih _ (by omega)).2 rfl
          · exact (ih _ (by omega)).2 (by simp; omega)

/-! ## 木の上の和 -/

/-- 節点数 `n` の木すべてにわたる `f` の和 -/
def tsum (n : ℕ) (f : T → ℚ) : ℚ := ((trees n).map f).sum

theorem list_sum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → ℚ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem tsum_zero (f : T → ℚ) : tsum 0 f = f nil := by simp [tsum, trees_zero]

/-- 根での分解：左部分木の節点数 `k` ごとに分ける -/
theorem tsum_succ (n : ℕ) (f : T → ℚ) :
    tsum (n + 1) f = ∑ k ∈ Finset.range (n + 1),
      tsum k (fun l => tsum (n - k) (fun r => f (node l r))) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => tsum k (fun l => tsum (n - k) (fun r => f (node l r)))),
    Fin.sum_univ_def]
  simp only [tsum, trees_succ, list_sum_flatMap, List.map_map]
  rfl

theorem tsum_add (n : ℕ) (f g : T → ℚ) : tsum n (fun t => f t + g t) = tsum n f + tsum n g := by
  simp [tsum, List.sum_map_add]

theorem tsum_mul_left (n : ℕ) (c : ℚ) (f : T → ℚ) : tsum n (fun t => c * f t) = c * tsum n f := by
  simp [tsum, List.sum_map_mul_left]

theorem tsum_sub (n : ℕ) (f g : T → ℚ) : tsum n (fun t => f t - g t) = tsum n f - tsum n g := by
  unfold tsum
  induction trees n with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem tsum_congr {n : ℕ} {f g : T → ℚ} (h : ∀ t, t.size = n → f t = g t) :
    tsum n f = tsum n g := by
  unfold tsum; congr 1
  exact List.map_congr_left fun t ht => h t (mem_trees.1 ht)

theorem tsum_const (n : ℕ) (c : ℚ) : tsum n (fun _ => c) = (trees n).length * c := by
  simp [tsum]

/-- 木の個数は Catalan 数 -/
theorem length_trees (n : ℕ) : (trees n).length = catalan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [trees_zero]
    | succ n =>
      have key : ((trees (n + 1)).length : ℚ) = tsum (n + 1) (fun _ => 1) := by
        simp [tsum_const]
      have : ((trees (n + 1)).length : ℚ) = (catalan (n + 1) : ℚ) := by
        rw [key, tsum_succ, catalan_succ']
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        push_cast
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk := Finset.mem_range.1 hk
        simp only [tsum_const, mul_one]
        rw [ih k (by omega), ih (n - k) (by omega)]
      exact_mod_cast this

theorem tsum_one (n : ℕ) : tsum n (fun _ => 1) = catalan n := by
  simp [tsum_const, length_trees]

end Poster
