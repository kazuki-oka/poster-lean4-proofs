import PosterProofs.Tree

/-!
# 実行の層：スタック機械の比較回数

ポスター「列から二分木へ」の流れ図 (b)(c) をそのままスタック機械として書き，
木ごとの恒等式

* `central_M_exec` : `A_M = 3n − 1 − h`   （Mäkinen の算法 M）
* `central_N_exec` : `A_N = 2n + 1 − h + L`（Glück と Yokoyama の算法 N）

を証明する。スタックはリストで表し，先頭が頂上。ラベルは `1, …, n`，
番兵は `X = n + 1`，`Y = n + 2`（すべてのラベル < X < Y）。
-/

namespace Poster
open T

/-! ## スタック操作 -/

/-- 頂上 `top` について「top > x ?」を調べ，いいえなら pop することを繰り返す。
返り値は (pop した回数, 残りのスタック)。 -/
def popWhile (x : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | top :: s => if x < top then (0, top :: s) else ((popWhile x s).1 + 1, (popWhile x s).2)

/-- `x` より小さい要素の列 `u` が上に積まれ，その下が `x` より大きいなら，ちょうど `u` が pop される -/
theorem popWhile_append (x : ℕ) (u s : List ℕ) (hu : ∀ y ∈ u, y < x) (hs : ∀ y ∈ s, x < y) :
    popWhile x (u ++ s) = (u.length, s) := by
  induction u with
  | nil =>
    cases s with
    | nil => rfl
    | cons top s => simp [popWhile, hs top (by simp)]
  | cons y u ih =>
    have hy := hu y (by simp)
    have : ¬ x < y := by omega
    simp [popWhile, this, ih (fun z hz => hu z (by simp [hz]))]

/-! ## 算法 M（流れ図 (b)） -/

/-- 算法 M の 1 ステップ（`i ≥ 1`）。β 比較は「top > pᵢ ?」で，
pop するたびにもう一度比べるので，回数は pop 回数 + 1。その後 `pᵢ` を push。 -/
def stepM (x : ℕ) (s : List ℕ) : ℕ × List ℕ :=
  ((popWhile x s).1 + 1, x :: (popWhile x s).2)

/-- `p₁, p₂, …` を順に処理する。返り値は (β 比較回数の合計, 最後のスタック)。 -/
def runM : List ℕ → List ℕ → ℕ × List ℕ
  | [], s => (0, s)
  | x :: xs, s => ((stepM x s).1 + (runM xs (stepM x s).2).1, (runM xs (stepM x s).2).2)

/-- 算法 M の比較回数 `A_M`。α 判定「i < n ?」は `i = 1, …, n` の `n` 回，
β 比較は `i = 1, …, n − 1` で行う。初期スタックは `X, p₀`（`X = n + 1`）。 -/
def cmpsM : List ℕ → ℕ
  | [] => 0
  | p0 :: rest => (rest.length + 1) + (runM rest [p0, rest.length + 2]).1

/-! ## 算法 N（流れ図 (c)） -/

/-- 算法 N の `i` 番目（`1 ≤ i ≤ n`）の処理。`isLast` は α 判定「i = n ?」の答え。
返り値は (比較回数, 続けるなら新しいスタック / 終了なら `none`)。

* β「top > pᵢ ?」はい → 左の子として push（1 回）
* いいえ → `prev ← pop()`，β「top ≤ pᵢ ?」
  * いいえ → `prev` の右の子として push（2 回）
  * はい → α「i = n ?」はい → 終了（3 回）
  * はい → α いいえ → `prev ← pop()` を top > pᵢ まで反復（pop ごとに 1 回比べる）して push -/
def stepN (x : ℕ) (isLast : Bool) : List ℕ → ℕ × Option (List ℕ)
  | [] => (0, none)
  | top :: s =>
    if x < top then (1, some (x :: top :: s))
    else
      match s with
      | [] => (2, none)
      | top2 :: _ =>
        if top2 ≤ x then
          (if isLast then (3, none)
           else (3 + (popWhile x s).1, some (x :: (popWhile x s).2)))
        else (2, some (x :: s))

/-- `p₁, …, pₙ` を順に処理したときの比較回数の合計 -/
def runN : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | x :: xs, s =>
    (stepN x xs.isEmpty s).1 +
      match (stepN x xs.isEmpty s).2 with
      | some s' => runN xs s'
      | none => 0

/-- 算法 N の比較回数 `A_N`。`pₙ ← Y`（`Y = n + 2`），初期スタックは `X, p₀`。 -/
def cmpsN : List ℕ → ℕ
  | [] => 0
  | p0 :: rest => runN (rest ++ [rest.length + 3]) [p0, rest.length + 2]

/-! ## 木の構造による再帰（部分木ごとの比較回数と，部分木を読み終えたときのスタック） -/

/-- 部分木 `t`（中間順の番号が `lo` から）を読み終えたとき，番兵側の部分 `s` の上に残る節点。
`u` は読み始めたときに `s` の上に積まれていた（`t` のラベルより小さい）節点。 -/
def finSt : T → ℕ → List ℕ → List ℕ
  | nil, _, u => u
  | node l r, lo, _ => finSt r (lo + l.size + 1) (finSt l lo [] ++ [lo + l.size])

/-- 算法 M で部分木 `t` を読む間の β 比較回数 -/
def cM : T → ℕ → List ℕ → ℕ
  | nil, _, _ => 0
  | node l r, lo, u =>
    (u.length + 1) + cM l lo [] + cM r (lo + l.size + 1) (finSt l lo [] ++ [lo + l.size])

/-- 算法 N で 1 ステップに `k` 個 pop するときの比較回数 -/
def gN : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => k + 4

/-- 算法 N で部分木 `t` を読む間の比較回数 -/
def cN : T → ℕ → List ℕ → ℕ
  | nil, _, _ => 0
  | node l r, lo, u =>
    gN u.length + cN l lo [] + cN r (lo + l.size + 1) (finSt l lo [] ++ [lo + l.size])

theorem finSt_lt (t : T) (lo : ℕ) (u : List ℕ) (hu : ∀ y ∈ u, y < lo) :
    ∀ y ∈ finSt t lo u, y < lo + t.size := by
  induction t generalizing lo u with
  | nil => simpa [finSt, size] using hu
  | node l r ihl ihr =>
    intro y hy
    simp only [finSt] at hy
    have hl := ihl lo [] (by simp)
    have := ihr (lo + l.size + 1) (finSt l lo [] ++ [lo + l.size]) (by
      intro z hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · have := hl z hz; omega
      · omega) y hy
    simp only [size]; omega

theorem length_finSt (t : T) (lo : ℕ) (u : List ℕ) :
    (finSt t lo u).length = if t = nil then u.length else t.h := by
  induction t generalizing lo u with
  | nil => simp [finSt]
  | node l r ihl ihr =>
    simp only [finSt, ihr, List.length_append, ihl, List.length_nil, List.length_singleton,
      reduceCtorEq, ite_false, h]
    by_cases hr : r = nil
    · subst hr; by_cases hl : l = nil
      · subst hl; simp [h]
      · simp [hl]
    · simp [hr]

/-! ## 機械と構造の対応 -/

theorem runM_append (xs ys s : List ℕ) :
    runM (xs ++ ys) s = ((runM xs s).1 + (runM ys (runM xs s).2).1, (runM ys (runM xs s).2).2) := by
  induction xs generalizing s with
  | nil => simp [runM]
  | cons x xs ih => simp only [List.cons_append, runM, ih, Prod.mk.injEq, and_true]; omega

/-- 算法 M で `ipFrom t lo` を読むと，比較回数は `cM t lo u`，スタックは `finSt t lo u ++ s` -/
theorem runM_ipFrom (t : T) (lo : ℕ) (u s : List ℕ) (hu : ∀ y ∈ u, y < lo)
    (hs : ∀ y ∈ s, lo + t.size ≤ y) :
    runM (t.ipFrom lo) (u ++ s) = (cM t lo u, finSt t lo u ++ s) := by
  induction t generalizing lo u s with
  | nil => simp [ipFrom, runM, cM, finSt]
  | node l r ihl ihr =>
    simp only [size] at hs
    have hpop : popWhile (lo + l.size) (u ++ s) = (u.length, s) :=
      popWhile_append _ _ _ (fun y hy => by have := hu y hy; omega)
        (fun y hy => by have := hs y hy; omega)
    have hl := ihl lo [] ((lo + l.size) :: s) (by simp) (by
      intro y hy; simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · have := hs y hy; omega)
    have hr := ihr (lo + l.size + 1) (finSt l lo [] ++ [lo + l.size]) s (by
      intro z hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · have := finSt_lt l lo [] (by simp) z hz; omega
      · omega) (fun y hy => by have := hs y hy; omega)
    simp only [List.nil_append] at hl
    simp only [List.append_assoc, List.singleton_append] at hr
    simp only [ipFrom, runM, stepM, hpop, runM_append]
    rw [hl]
    simp only
    rw [hr]
    simp only [cM, finSt, Prod.mk.injEq, and_true]
    omega

theorem cM_add_length_finSt (t : T) (lo : ℕ) (u : List ℕ) :
    cM t lo u + (finSt t lo u).length = 2 * t.size + u.length := by
  induction t generalizing lo u with
  | nil => simp [cM, finSt, size]
  | node l r ihl ihr =>
    have hl := ihl lo []
    have hr := ihr (lo + l.size + 1) (finSt l lo [] ++ [lo + l.size])
    simp only [List.length_append, List.length_nil, List.length_singleton] at hl hr
    simp only [cM, finSt, size]
    omega

/-- **木ごとの恒等式（算法 M）**：`A_M + h + 1 = 3n`，すなわち `A_M = 3n − 1 − h`。 -/
theorem central_M_exec (t : T) (ht : t ≠ nil) : cmpsM (ip t) + t.h + 1 = 3 * t.size := by
  cases t with
  | nil => exact absurd rfl ht
  | node l r =>
    have hX : ∀ y ∈ [l.size + r.size + 2], 1 + (node l r).size ≤ y := by simp [size]; omega
    have hlink := runM_ipFrom (node l r) 1 [] [l.size + r.size + 2] (by simp) hX
    have hcnt := cM_add_length_finSt (node l r) 1 []
    rw [length_finSt] at hcnt
    simp only [reduceCtorEq, ite_false, List.length_nil] at hcnt
    have hlen1 := length_ipFrom l 1
    have hlen2 := length_ipFrom r (1 + l.size + 1)
    simp only [ip, ipFrom, cmpsM, List.length_append, hlen1, hlen2] at hlink ⊢
    simp only [List.nil_append, runM, stepM] at hlink
    have hp : popWhile (1 + l.size) [l.size + r.size + 2] = (0, [l.size + r.size + 2]) := by
      simp [popWhile]; omega
    rw [hp] at hlink
    simp only [Prod.mk.injEq] at hlink
    have e : l.size + r.size + 2 = (l.size + r.size) + 2 := rfl
    simp only [size] at hcnt ⊢
    omega

/-! ## 算法 N -/

theorem stepN_append (x : ℕ) (u s : List ℕ) (hu : ∀ y ∈ u, y < x) (hs : ∀ y ∈ s, x < y)
    (hs0 : s ≠ []) : stepN x false (u ++ s) = (gN u.length, some (x :: s)) := by
  match u, s, hs0 with
  | [], top :: s', _ =>
    have : x < top := hs top (by simp)
    simp [stepN, this, gN]
  | [a], top2 :: s', _ =>
    have ha : ¬ x < a := by have := hu a (by simp); omega
    have h2 : ¬ top2 ≤ x := by have := hs top2 (by simp); omega
    simp [stepN, ha, h2, gN]
  | a :: b :: u', s, _ =>
    have ha : ¬ x < a := by have := hu a (by simp); omega
    have hb : b ≤ x := by have := hu b (by simp); omega
    have hpop := popWhile_append x (b :: u') s (fun y hy => hu y (by simp_all)) hs
    simp only [List.cons_append] at hpop
    simp [stepN, ha, hb, hpop, gN]
    omega

theorem runN_ipFrom (t : T) (lo : ℕ) (u s ys : List ℕ) (hys : ys ≠ [])
    (hu : ∀ y ∈ u, y < lo) (hs : ∀ y ∈ s, lo + t.size ≤ y) (hs0 : s ≠ []) :
    runN (t.ipFrom lo ++ ys) (u ++ s) = cN t lo u + runN ys (finSt t lo u ++ s) := by
  induction t generalizing lo u s ys with
  | nil => simp [ipFrom, cN, finSt]
  | node l r ihl ihr =>
    simp only [size] at hs
    have hstep : stepN (lo + l.size) false (u ++ s) = (gN u.length, some ((lo + l.size) :: s)) :=
      stepN_append _ _ _ (fun y hy => by have := hu y hy; omega)
        (fun y hy => by have := hs y hy; omega) hs0
    have hl := ihl lo [] ((lo + l.size) :: s) (r.ipFrom (lo + l.size + 1) ++ ys) (by simp [hys])
      (by simp) (by
        intro y hy; simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · have := hs y hy; omega) (by simp)
    have hr := ihr (lo + l.size + 1) (finSt l lo [] ++ [lo + l.size]) s ys hys (by
      intro z hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · have := finSt_lt l lo [] (by simp) z hz; omega
      · omega) (fun y hy => by have := hs y hy; omega) hs0
    simp only [List.nil_append] at hl
    simp only [List.append_assoc, List.singleton_append] at hr
    have hne : ((l.ipFrom lo ++ r.ipFrom (lo + l.size + 1)) ++ ys).isEmpty = false := by
      simp [hys]
    simp only [ipFrom, List.cons_append, runN, List.append_assoc] at hne ⊢
    rw [hne, hstep]
    simp only [hl, hr, cN, finSt, List.append_assoc, List.singleton_append]
    omega

/-- 最後に `Y` を読むと 3 回比べて終了する -/
theorem runN_last (Y : ℕ) (st : List ℕ) (h2 : 2 ≤ st.length) (hY : ∀ y ∈ st, y ≤ Y) :
    runN [Y] st = 3 := by
  match st, h2 with
  | top :: top2 :: s', _ =>
    have h1 : ¬ Y < top := by have := hY top (by simp); omega
    have h2 : top2 ≤ Y := hY top2 (by simp)
    simp [runN, stepN, h1, h2]

theorem cN_count (t : T) (lo : ℕ) (u : List ℕ) :
    cN t lo u + (finSt t lo u).length + (if t = nil then 0 else 1) =
      2 * t.size + u.length + t.leaves + (if t ≠ nil ∧ 2 ≤ u.length then 1 else 0) := by
  induction t generalizing lo u with
  | nil => simp [cN, finSt, size, leaves]
  | node l r ihl ihr =>
    have hl := ihl lo []
    have hr := ihr (lo + l.size + 1) (finSt l lo [] ++ [lo + l.size])
    have hA := length_finSt l lo []
    simp only [List.length_append, List.length_nil, List.length_singleton] at hl hr hA
    simp only [cN, finSt, size, leaves, reduceCtorEq, ite_false, ne_eq, not_false_eq_true,
      true_and]
    have hg : gN u.length = u.length + 1 + (if 2 ≤ u.length then 1 else 0) := by
      rcases u.length with _ | _ | k
      · rfl
      · rfl
      · simp only [gN]; split_ifs <;> omega
    rw [hg]
    rcases eq_or_ne l nil with hln | hln <;> rcases eq_or_ne r nil with hrn | hrn
    · subst hln; subst hrn
      simp [cN, finSt, leaves, size] at hl hr ⊢
      omega
    · subst hln
      have h1 := h_pos_of_ne_nil hrn
      simp [cN, finSt, leaves, size, hrn] at hl hr ⊢
      omega
    · subst hrn
      have h1 := h_pos_of_ne_nil hln
      simp [cN, finSt, leaves, size, hln] at hl hr hA ⊢
      omega
    · have h1 := h_pos_of_ne_nil hln
      simp [hln, hrn] at hl hr hA ⊢
      have : 2 ≤ l.h + 1 := by omega
      split_ifs at hr <;> omega

/-- **木ごとの恒等式（算法 N）**：`A_N + h = 2n + 1 + L`，すなわち `A_N = 2n + 1 − h + L`。 -/
theorem central_N_exec (t : T) (ht : t ≠ nil) :
    cmpsN (ip t) + t.h = 2 * t.size + 1 + t.leaves := by
  cases t with
  | nil => exact absurd rfl ht
  | node l r =>
    set n := (node l r).size with hn
    have hlen1 := length_ipFrom l 1
    have hlen2 := length_ipFrom r (1 + l.size + 1)
    have hX : ∀ y ∈ [n + 1], 1 + (node l r).size ≤ y := by simp [hn]; omega
    have hlink := runN_ipFrom (node l r) 1 [] [n + 1] [n + 2] (by simp) (by simp) hX (by simp)
    have hfl := length_finSt (node l r) 1 []
    simp only [reduceCtorEq, ite_false] at hfl
    have hfin_lt := finSt_lt (node l r) 1 [] (by simp)
    have hlast : runN [n + 2] (finSt (node l r) 1 [] ++ [n + 1]) = 3 := by
      apply runN_last
      · simp [hfl]; have := h_pos_of_ne_nil ht; omega
      · intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · have := hfin_lt y hy; omega
        · omega
    have hcnt := cN_count (node l r) 1 []
    simp only [reduceCtorEq, ite_false, List.length_nil, hfl, ne_eq, not_false_eq_true,
      true_and] at hcnt
    rw [hlast] at hlink
    unfold ip
    have hroot : runN ((node l r).ipFrom 1 ++ [n + 2]) [n + 1] =
        1 + cmpsN ((node l r).ipFrom 1) := by
      have hn' : n = l.size + r.size + 1 := rfl
      simp only [ipFrom, cmpsN, List.cons_append, runN, List.length_append, hlen1, hlen2]
      have hne : (l.ipFrom 1 ++ r.ipFrom (1 + l.size + 1) ++ [n + 2]).isEmpty = false := by
        simp
      rw [hne]
      have hs : stepN (1 + l.size) false [n + 1] = (1, some [1 + l.size, n + 1]) := by
        simp [stepN]; omega
      rw [hs]
      simp only
      have e1 : l.size + r.size + 3 = n + 2 := by omega
      have e2 : l.size + r.size + 2 = n + 1 := by omega
      rw [e1, e2]
    simp only [List.nil_append] at hlink
    rw [hroot] at hlink
    simp only [hn] at hcnt hlink ⊢
    have e0 : (if 2 ≤ 0 then 1 else 0 : ℕ) = 0 := rfl
    rw [e0] at hcnt
    omega

end Poster
