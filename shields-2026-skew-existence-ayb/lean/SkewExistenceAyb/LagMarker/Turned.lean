/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.HeadData
import SkewExistenceAyb.Induction.Heights

/-!
# The turned comparison of `subsec:two-jump-raw`

The bare solution on the negative offsets, read backwards from the base of a placement, is a
compensated row of the gap of the turned word which starts there.  Two turned gaps with a common
beginning have equal rows through that beginning; past it the rows are equal when the rows of the
two remaining gaps are.  Hence the two placements have a common negative input.
-/

namespace SkewExistenceAyb.LagMarker

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
  SkewExistenceAyb.History
open PowerSeries (coeff)

variable {A B : Diagram} {N g G k n : ℕ}

private theorem cut_of_turned (hA : IsConnectedSkew A) (hN : span A = N) {c : ℕ}
    (cut : IsCut (rotate A) c) : IsCut A (N - 1 - c) := by
  have cN : c < N := by
    have := cut.1
    rwa [span_rotate, hN] at this
  refine ⟨by omega, ?_⟩
  have := Induction.heightB_rotate hA (k := c) (by omega)
  rw [hN] at this
  rw [← this]
  exact cut.2

/-- **The negative solution is a turned row.**  Read `m` places before the base `o = N + 1 - g`,
the solution of the column `p` places before it is the entry `m - 1` of the compensated row
`p - 1` of the turned gap `[g, g + G]`, and it vanishes past the gap. -/
theorem backInput_eq_turned (hA : IsConnectedSkew A) (hN : span A = N) (g0 : 0 < g)
    (cut₀ : IsCut (rotate A) (g - 1)) (cut₁ : IsCut (rotate A) (g + G)) (gN : g + G < N)
    {p : ℕ} (p0 : 0 < p) (pG : p ≤ G + 1) (y : Fin (N + 1)) (hy : y.val + p = N + 1 - g)
    (m : ℕ) (m1 : 1 ≤ m) :
    backInput hA hN (N + 1 - g) y m
      = if h : m ≤ G + 1 then
          postRow (uS (isConnectedSkew_rotate hA))
            (gapMask (isConnectedSkew_rotate hA) g0 cut₀ cut₁).inverse ⟨p - 1, by omega⟩ 0
            ⟨m - 1, by omega⟩
        else 0 := by
  set hB := isConnectedSkew_rotate hA with hBdef
  have hBN : span (rotate A) = N := span_rotate.trans hN
  have cutA : IsCut A (N - g) := by
    have := cut_of_turned hA hN cut₀
    rwa [show N - 1 - (g - 1) = N - g by omega] at this
  have cutS : IsCut A (N - 1 - (g + G)) := cut_of_turned hA hN cut₁
  set v := uS hB with hv
  -- entries of the solution across the two cuts
  have zero : ∀ z : Fin (N + 1), z.val ≤ N - g → ∀ q : Fin (N + 1), N - g < q.val →
      lM hA hN z q = 0 := fun z hz q hq => lM_eq_zero_of_cut hA hN cutA hz hq
  have load : ∀ q : Fin (N + 1), kernelLoad hA y q
      = if y.val ≤ q.val then coeff (q.val - y.val) v⁻¹ else 0 := fun q => kernelLoad_apply hA y q
  unfold backInput
  by_cases hm : m ≤ G + 1
  swap
  · rw [dite_eq_right hm]
    split_ifs with h
    swap
    · rfl
    change ∑ q, lM hA hN ⟨N + 1 - g - m, h.2⟩ q * kernelLoad hA y q = 0
    refine sum_eq_zero fun q _ => ?_
    rcases Nat.lt_or_ge (N - 1 - (g + G)) q.val with c | c
    · rw [lM_eq_zero_of_cut hA hN cutS (y := ⟨N + 1 - g - m, h.2⟩) (x := q)
        (by change N + 1 - g - m ≤ N - 1 - (g + G); omega) c, zero_mul]
    · rw [load, ite_eq_right (by omega), mul_zero]
  rw [dite_eq_left hm]
  have h : m ≤ N + 1 - g ∧ N + 1 - g - m < N + 1 := ⟨by omega, by omega⟩
  rw [dite_eq_left h]
  set z : Fin (N + 1) := ⟨N + 1 - g - m, h.2⟩ with hz
  set W := gapMask hB g0 cut₀ cut₁ with hW
  -- the turned entries
  have turned : ∀ (x : Fin (G + 1)) (q : Fin (N + 1)), q.val = N - g - x.val →
      W.inverse x ⟨m - 1, by omega⟩ = lM hA hN z q := by
    intro x q hq
    have xG := x.isLt
    rw [hW, gapMask_inverse hB hBN g0 cut₀ cut₁ gN, lM_rotate hA hN hBN, submatrix_apply,
      transpose_apply]
    congr 1
    · exact Fin.ext (by
        rw [Fin.val_rev]
        change N + 1 - (g + (m - 1) + 1) = N + 1 - g - m
        omega)
    · exact Fin.ext (by
        rw [Fin.val_rev, hq]
        change N + 1 - (g + x.val + 1) = N - g - x.val
        omega)
  have pG' : p - 1 < G + 1 := by omega
  change ∑ q, lM hA hN z q * kernelLoad hA y q = _
  have rhs : postRow v W.inverse ⟨p - 1, pG'⟩ 0 ⟨m - 1, by omega⟩
      = ∑ j ∈ range p, coeff j v⁻¹
          * (if h : p - 1 - j < G + 1 then W.inverse ⟨p - 1 - j, h⟩ ⟨m - 1, by omega⟩ else 0) := by
    rw [postRow, zero_mul, sub_zero]
    change (toep G v⁻¹ *ᵥ fun x => W.inverse x ⟨m - 1, by omega⟩) ⟨p - 1, pG'⟩ = _
    have e : (fun x : Fin (G + 1) => W.inverse x ⟨m - 1, by omega⟩)
        = fun x : Fin (G + 1) => (fun t => if h : t < G + 1 then
            W.inverse ⟨t, h⟩ ⟨m - 1, by omega⟩ else 0) x.val := by
      funext x
      simp [x.isLt]
    rw [e, toep_mulVec_range v⁻¹ (fun t => if h : t < G + 1 then
        W.inverse ⟨t, h⟩ ⟨m - 1, by omega⟩ else 0) ⟨p - 1, pG'⟩]
    change ∑ j ∈ range (p - 1 + 1), coeff (p - 1 - j) v⁻¹ * _ = _
    rw [show p - 1 + 1 = p by omega, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [show p - 1 - (p - 1 - j) = j by omega]
  rw [rhs]
  -- the columns of the load which meet the gap
  refine (sum_of_injOn (fun j => (⟨min (y.val + j) N, by omega⟩ : Fin (N + 1)))
    (fun a ha b hb e => ?_) (fun _ _ => mem_univ _) (fun q _ hq => ?_) (fun j hj => ?_)).symm
  · have a' := mem_range.1 (mem_coe.1 ha)
    have b' := mem_range.1 (mem_coe.1 hb)
    have := congrArg Fin.val e
    change min (y.val + a) N = min (y.val + b) N at this
    omega
  · by_cases c : y.val ≤ q.val
    swap
    · rw [load, ite_eq_right c, mul_zero]
    rcases Nat.lt_or_ge (N - g) q.val with d | d
    · rw [zero z (by change N + 1 - g - m ≤ N - g; omega) q d, zero_mul]
    refine absurd ⟨q.val - y.val, mem_coe.2 (mem_range.2 (by omega)), Fin.ext ?_⟩ hq
    change min (y.val + (q.val - y.val)) N = q.val
    have := q.isLt
    omega
  · have jp := mem_range.1 hj
    have le : y.val + j ≤ N := by omega
    have t : p - 1 - j < G + 1 := by omega
    rw [dite_eq_left t, load]
    have c : y.val ≤ min (y.val + j) N := by omega
    change coeff j v⁻¹ * W.inverse ⟨p - 1 - j, t⟩ ⟨m - 1, by omega⟩
      = lM hA hN z ⟨min (y.val + j) N, by omega⟩
        * (if y.val ≤ min (y.val + j) N then coeff (min (y.val + j) N - y.val) v⁻¹ else 0)
    rw [ite_eq_left c, show min (y.val + j) N - y.val = j by omega,
      turned ⟨p - 1 - j, t⟩ ⟨min (y.val + j) N, by omega⟩ (by
        change min (y.val + j) N = N - g - (p - 1 - j)
        omega), mul_comm]

/-! ## Rows of two gaps with a common beginning -/

/-- **Rows of two gaps with a common beginning.**  The gaps `[g₁, g₁ + k + n]` and
`[g₂, g₂ + k + n]` begin with the same masks on `k` positions, ended by cuts.  Their compensated
rows agree through the beginning, and past it wherever the rows of the two remaining gaps do. -/
theorem rows_of_common_beginning (hA : IsConnectedSkew A) (hN : span A = N) {g₁ g₂ : ℕ}
    (g₁0 : 0 < g₁) (g₂0 : 0 < g₂)
    (cut₁₀ : IsCut A (g₁ - 1)) (cut₁₁ : IsCut A (g₁ + (k + n)))
    (cut₂₀ : IsCut A (g₂ - 1)) (cut₂₁ : IsCut A (g₂ + (k + n)))
    (h₁ : g₁ + (k + n) < N) (h₂ : g₂ + (k + n) < N)
    (s₁ : IsCut A (g₁ + k - 1)) (s₂ : IsCut A (g₂ + k - 1))
    (e₁ : IsCut A (g₁ + k + n)) (e₂ : IsCut A (g₂ + k + n))
    (common : 0 < k → gapS A g₁ (k - 1) = gapS A g₂ (k - 1) ∧
      gapP A g₁ (k - 1) = gapP A g₂ (k - 1))
    (u : PowerSeries HField) (r : Fin (k + n + 1))
    (suffix : ∀ w : Fin (n + 1), r.val = k + w.val →
      postRow u (gapMask hA (s := g₁ + k) (by omega) s₁ e₁).inverse w 0
        = postRow u (gapMask hA (s := g₂ + k) (by omega) s₂ e₂).inverse w 0)
    (j : Fin (k + n + 1)) :
    postRow u (gapMask hA g₁0 cut₁₀ cut₁₁).inverse r 0 j
      = postRow u (gapMask hA g₂0 cut₂₀ cut₂₁).inverse r 0 j := by
  set V₁ := gapMask hA g₁0 cut₁₀ cut₁₁ with hV₁
  set V₂ := gapMask hA g₂0 cut₂₀ cut₂₁ with hV₂
  set W₁ := gapMask hA (s := g₁ + k) (by omega) s₁ e₁ with hW₁
  set W₂ := gapMask hA (s := g₂ + k) (by omega) s₂ e₂ with hW₂
  have row : ∀ V : WeakMask (k + n), postRow u V.inverse r 0 j
      = ∑ x : Fin (k + n + 1), toep (k + n) u⁻¹ r x * V.inverse x j := fun V => by
    rw [postRow, zero_mul, sub_zero, mul_apply]
  -- the blocks of the two squares, as entries of the word
  have entry : ∀ (g : ℕ) (g0 : 0 < g) (c₀ : IsCut A (g - 1)) (c₁ : IsCut A (g + (k + n)))
      (h : g + (k + n) < N) (x y : Fin (k + n + 1)),
      (gapMask hA g0 c₀ c₁).inverse x y
        = lM hA hN ⟨g + x.val, by have := x.isLt; omega⟩ ⟨g + y.val, by have := y.isLt; omega⟩ :=
    fun g g0 c₀ c₁ h x y => gapMask_inverse hA hN g0 c₀ c₁ h x y
  -- the block of the beginning is common
  have first : ∀ (x y : ℕ), x < k → y < k → ∀ (a : g₁ + x < N + 1) (b : g₁ + y < N + 1)
      (c : g₂ + x < N + 1) (d : g₂ + y < N + 1),
      lM hA hN ⟨g₁ + x, a⟩ ⟨g₁ + y, b⟩ = lM hA hN ⟨g₂ + x, c⟩ ⟨g₂ + y, d⟩ := by
    intro x y xk yk a b c d
    have k0 : 0 < k := by omega
    have c₁ : IsCut A (g₁ + (k - 1)) := by rwa [show g₁ + (k - 1) = g₁ + k - 1 by omega]
    have c₂ : IsCut A (g₂ + (k - 1)) := by rwa [show g₂ + (k - 1) = g₂ + k - 1 by omega]
    have e := gapMask_inverse hA hN g₁0 cut₁₀ c₁ (by omega) ⟨x, by omega⟩ ⟨y, by omega⟩
    have f := gapMask_inverse hA hN g₂0 cut₂₀ c₂ (by omega) ⟨x, by omega⟩ ⟨y, by omega⟩
    have masks : gapMask hA g₁0 cut₁₀ c₁ = gapMask hA g₂0 cut₂₀ c₂ := by
      unfold gapMask
      simp only [(common k0).1, (common k0).2]
    rw [masks] at e
    exact e.symm.trans f
  have across : ∀ (g : ℕ) (g0 : 0 < g) (s : IsCut A (g + k - 1)) (x y : ℕ), x < k → k ≤ y →
      ∀ (a : g + x < N + 1) (b : g + y < N + 1), lM hA hN ⟨g + x, a⟩ ⟨g + y, b⟩ = 0 :=
    fun g g0 s x y xk ky a b => lM_eq_zero_of_cut hA hN s
      (by change g + x ≤ g + k - 1; omega) (by change g + k - 1 < g + y; omega)
  by_cases rk : r.val < k
  · rw [row, row]
    refine sum_congr rfl fun x _ => ?_
    by_cases xr : x ≤ r
    swap
    · rw [toep, of_apply, ite_eq_right xr, zero_mul, zero_mul]
    have xk : x.val < k := lt_of_le_of_lt (Fin.le_def.1 xr) rk
    congr 1
    rw [hV₁, hV₂, entry g₁ g₁0 cut₁₀ cut₁₁ h₁, entry g₂ g₂0 cut₂₀ cut₂₁ h₂]
    rcases Nat.lt_or_ge j.val k with c | c
    · exact first _ _ xk c _ _ _ _
    · rw [across g₁ g₁0 s₁ _ _ xk c, across g₂ g₂0 s₂ _ _ xk c]
  -- past the beginning
  have rlt := r.isLt
  set w : Fin (n + 1) := ⟨r.val - k, by omega⟩ with hw
  have wv : w.val = r.val - k := rfl
  have rows := suffix w (by omega)
  -- split the row at the beginning
  have split : ∀ V : WeakMask (k + n), postRow u V.inverse r 0 j
      = (∑ x ∈ range k, coeff (r.val - x) u⁻¹
          * (if h : x < k + n + 1 then V.inverse ⟨x, h⟩ j else 0))
        + ∑ i ∈ range (w.val + 1), coeff (w.val - i) u⁻¹
          * (if h : k + i < k + n + 1 then V.inverse ⟨k + i, h⟩ j else 0) := by
    intro V
    rw [postRow, zero_mul, sub_zero]
    change (toep (k + n) u⁻¹ *ᵥ fun x => V.inverse x j) r = _
    have e : (fun x : Fin (k + n + 1) => V.inverse x j)
        = fun x : Fin (k + n + 1) => (fun t => if h : t < k + n + 1 then
            V.inverse ⟨t, h⟩ j else 0) x.val := by
      funext x
      simp [x.isLt]
    rw [e, toep_mulVec_range u⁻¹ (fun t => if h : t < k + n + 1 then V.inverse ⟨t, h⟩ j else 0) r,
      show r.val + 1 = k + (w.val + 1) by omega, sum_range_add]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [show r.val - (k + i) = w.val - i by omega]
  -- the suffix block of each square is the square of the remaining gap
  have tail : ∀ (g : ℕ) (g0 : 0 < g) (c₀ : IsCut A (g - 1)) (c₁ : IsCut A (g + (k + n)))
      (s : IsCut A (g + k - 1)) (e : IsCut A (g + k + n)) (h : g + (k + n) < N)
      (a b : Fin (n + 1)),
      (gapMask hA g0 c₀ c₁).inverse ⟨k + a.val, by have := a.isLt; omega⟩
          ⟨k + b.val, by have := b.isLt; omega⟩
        = (gapMask hA (s := g + k) (by omega) s e).inverse a b := by
    intro g g0 c₀ c₁ s e h a b
    rw [entry g g0 c₀ c₁ h, gapMask_inverse hA hN (by omega) s e (by omega)]
    congr 1 <;> exact Fin.ext (by
      change g + (k + _) = g + k + _
      omega)
  -- the columns of the beginning, solved on the remaining gap
  have solved : ∀ (g : ℕ) (g0 : 0 < g) (c₀ : IsCut A (g - 1)) (c₁ : IsCut A (g + (k + n)))
      (s : IsCut A (g + k - 1)) (e : IsCut A (g + k + n)) (h : g + (k + n) < N)
      (y : ℕ) (yk : y < k) (a : Fin (n + 1)),
      (gapMask hA g0 c₀ c₁).inverse ⟨k + a.val, by have := a.isLt; omega⟩ ⟨y, by omega⟩
        = ((gapMask hA (s := g + k) (by omega) s e).inverse *ᵥ fun x : Fin (n + 1) =>
            -∑ t ∈ range k, hK (k + x.val - t)
              * (if h' : g + t < N + 1 then
                  lM hA hN ⟨g + t, h'⟩ ⟨g + y, by omega⟩ else 0)) a := by
    intro g g0 c₀ c₁ s e h y yk a
    have alt := a.isLt
    set col : Fin (N + 1) → HField := Pi.single ⟨g + y, by omega⟩ 1 with hcol
    have val : ∀ z, (lM hA hN *ᵥ col) z = lM hA hN z ⟨g + y, by omega⟩ := fun z => by
      rw [hcol, mulVec_single_one]
      rfl
    have sol := gap_solve hA hN (s := g + k) (n := n) (by omega) s e (by omega) col a
    rw [val] at sol
    rw [entry g g0 c₀ c₁ h]
    have pos : (⟨g + (k + a.val), by omega⟩ : Fin (N + 1)) = ⟨g + k + a.val, by omega⟩ :=
      Fin.ext (by change g + (k + a.val) = g + k + a.val; omega)
    rw [pos, sol]
    congr 2
    funext x
    have xlt := x.isLt
    unfold gapLoad
    have c0 : col ⟨g + k + x.val, by omega⟩ = 0 := by
      rw [hcol, Pi.single_eq_of_ne]
      intro q
      have := congrArg Fin.val q
      change g + k + x.val = g + y at this
      omega
    rw [c0, zero_sub]
    congr 1
    -- the solution before the remaining gap lives on the beginning
    have before : ∀ z : Fin (N + 1), z.val < g → (lM hA hN *ᵥ col) z = 0 := fun z hz => by
      rw [val]
      exact lM_eq_zero_of_cut hA hN c₀ (by omega) (by change g - 1 < g + y; omega)
    symm
    refine sum_of_injOn (fun t => (⟨min (g + t) N, by omega⟩ : Fin (N + 1)))
      (fun p hp q hq eq => ?_) (fun t ht => ?_) (fun z hz hz' => ?_) (fun t ht => ?_)
    · have p' := mem_range.1 (mem_coe.1 hp)
      have q' := mem_range.1 (mem_coe.1 hq)
      have := congrArg Fin.val eq
      change min (g + p) N = min (g + q) N at this
      omega
    · have := mem_range.1 (mem_coe.1 ht)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      change min (g + t) N < g + k
      omega
    · have zlt : z.val < g + k := (mem_filter.1 hz).2
      rcases Nat.lt_or_ge z.val g with c | c
      · rw [before z c, mul_zero]
      refine absurd ⟨z.val - g, mem_coe.2 (mem_range.2 (by omega)), Fin.ext ?_⟩ hz'
      change min (g + (z.val - g)) N = z.val
      have := z.isLt
      omega
    · have tk := mem_range.1 ht
      have le : g + t < N + 1 := by omega
      have m : (⟨min (g + t) N, by omega⟩ : Fin (N + 1)) = ⟨g + t, le⟩ :=
        Fin.ext (by change min (g + t) N = g + t; omega)
      rw [dite_eq_left le, m, val]
      congr 1
      rw [toep, of_apply, ite_eq_left (show (⟨g + t, le⟩ : Fin (N + 1)) ≤ ⟨g + k + x.val, by omega⟩
        from Fin.le_def.2 (by change g + t ≤ g + k + x.val; omega)), hS, PowerSeries.coeff_mk]
      congr 1
      change k + x.val - t = g + k + x.val - (g + t)
      omega
  rw [split, split]
  have jlt := j.isLt
  rcases Nat.lt_or_ge j.val k with c | c
  swap
  · -- columns of the remaining gap
    obtain ⟨b, hb⟩ : ∃ b : Fin (n + 1), j = ⟨k + b.val, by have := b.isLt; omega⟩ :=
      ⟨⟨j.val - k, by omega⟩, Fin.ext (by change j.val = k + (j.val - k); omega)⟩
    have zeroes : ∀ (g : ℕ) (g0 : 0 < g) (c₀ : IsCut A (g - 1)) (c₁ : IsCut A (g + (k + n)))
        (s : IsCut A (g + k - 1)) (h : g + (k + n) < N),
        ∑ x ∈ range k, coeff (r.val - x) u⁻¹
          * (if h' : x < k + n + 1 then (gapMask hA g0 c₀ c₁).inverse ⟨x, h'⟩ j else 0) = 0 := by
      intro g g0 c₀ c₁ s h
      refine sum_eq_zero fun x hx => ?_
      have xk := mem_range.1 hx
      rw [dite_eq_left (show x < k + n + 1 by omega), entry g g0 c₀ c₁ h,
        across g g0 s _ _ xk c, mul_zero]
    have tails : ∀ (g : ℕ) (g0 : 0 < g) (c₀ : IsCut A (g - 1)) (c₁ : IsCut A (g + (k + n)))
        (s : IsCut A (g + k - 1)) (e : IsCut A (g + k + n)) (h : g + (k + n) < N),
        ∑ i ∈ range (w.val + 1), coeff (w.val - i) u⁻¹
          * (if h' : k + i < k + n + 1 then
              (gapMask hA g0 c₀ c₁).inverse ⟨k + i, h'⟩ j else 0)
          = postRow u (gapMask hA (s := g + k) (by omega) s e).inverse w 0 b := by
      intro g g0 c₀ c₁ s e h
      rw [postRow, zero_mul, sub_zero]
      set W := gapMask hA (s := g + k) (by omega) s e with hW
      change _ = (toep n u⁻¹ *ᵥ fun x => W.inverse x b) w
      have f : (fun x : Fin (n + 1) => W.inverse x b)
          = fun x : Fin (n + 1) => (fun t => if h' : t < n + 1 then W.inverse ⟨t, h'⟩ b else 0)
              x.val := by
        funext x
        simp [x.isLt]
      rw [f, toep_mulVec_range u⁻¹ (fun t => if h' : t < n + 1 then W.inverse ⟨t, h'⟩ b else 0) w]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      have wlt := w.isLt
      rw [dite_eq_left (show k + i < k + n + 1 by omega), dite_eq_left (show i < n + 1 by omega),
        hb,
        tail g g0 c₀ c₁ s e h ⟨i, by omega⟩ b]
    rw [zeroes g₁ g₁0 cut₁₀ cut₁₁ s₁ h₁, zeroes g₂ g₂0 cut₂₀ cut₂₁ s₂ h₂,
      tails g₁ g₁0 cut₁₀ cut₁₁ s₁ e₁ h₁, tails g₂ g₂0 cut₂₀ cut₂₁ s₂ e₂ h₂, ← hW₁, ← hW₂, rows]
  · -- columns of the beginning
    set c' : Fin (n + 1) → HField := fun x => -∑ t ∈ range k, hK (k + x.val - t)
      * (if h' : g₁ + t < N + 1 then lM hA hN ⟨g₁ + t, h'⟩ ⟨g₁ + j.val, by omega⟩ else 0) with hc
    have same : (fun x : Fin (n + 1) => -∑ t ∈ range k, hK (k + x.val - t)
        * (if h' : g₂ + t < N + 1 then lM hA hN ⟨g₂ + t, h'⟩ ⟨g₂ + j.val, by omega⟩ else 0))
        = c' := by
      funext x
      simp only [hc]
      congr 1
      refine sum_congr rfl fun t ht => ?_
      have tk := mem_range.1 ht
      rw [dite_eq_left (show g₂ + t < N + 1 by omega), dite_eq_left (show g₁ + t < N + 1 by omega),
        first t j.val tk c]
    have head : ∑ x ∈ range k, coeff (r.val - x) u⁻¹
          * (if h' : x < k + n + 1 then V₁.inverse ⟨x, h'⟩ j else 0)
        = ∑ x ∈ range k, coeff (r.val - x) u⁻¹
          * (if h' : x < k + n + 1 then V₂.inverse ⟨x, h'⟩ j else 0) := by
      refine sum_congr rfl fun x hx => ?_
      have xk := mem_range.1 hx
      rw [dite_eq_left (show x < k + n + 1 by omega), dite_eq_left (show x < k + n + 1 by omega),
        hV₁, hV₂, entry g₁ g₁0 cut₁₀ cut₁₁ h₁, entry g₂ g₂0 cut₂₀ cut₂₁ h₂]
      congr 1
      exact first _ _ xk c _ _ _ _
    have tails : ∀ (g : ℕ) (g0 : 0 < g) (c₀ : IsCut A (g - 1)) (c₁ : IsCut A (g + (k + n)))
        (s : IsCut A (g + k - 1)) (e : IsCut A (g + k + n)) (h : g + (k + n) < N),
        ∑ i ∈ range (w.val + 1), coeff (w.val - i) u⁻¹
          * (if h' : k + i < k + n + 1 then
              (gapMask hA g0 c₀ c₁).inverse ⟨k + i, h'⟩ j else 0)
          = postRow u (gapMask hA (s := g + k) (by omega) s e).inverse w 0 ⬝ᵥ
              fun x : Fin (n + 1) => -∑ t ∈ range k, hK (k + x.val - t)
                * (if h' : g + t < N + 1 then
                    lM hA hN ⟨g + t, h'⟩ ⟨g + j.val, by omega⟩ else 0) := by
      intro g g0 c₀ c₁ s e h
      set W := gapMask hA (s := g + k) (by omega) s e with hW
      set d : Fin (n + 1) → HField := fun x => -∑ t ∈ range k, hK (k + x.val - t)
        * (if h' : g + t < N + 1 then lM hA hN ⟨g + t, h'⟩ ⟨g + j.val, by omega⟩ else 0) with hd
      have assoc : postRow u W.inverse w 0 ⬝ᵥ d = (toep n u⁻¹ *ᵥ (W.inverse *ᵥ d)) w := by
        rw [mulVec_mulVec]
        refine congrArg (· ⬝ᵥ d) (funext fun y => ?_)
        rw [postRow, zero_mul, sub_zero]
      have f : (W.inverse *ᵥ d) = fun x : Fin (n + 1) =>
          (fun t => if h' : t < n + 1 then (W.inverse *ᵥ d) ⟨t, h'⟩ else 0) x.val := by
        funext x
        simp [x.isLt]
      rw [assoc, f, toep_mulVec_range u⁻¹ (fun t => if h' : t < n + 1 then
        (W.inverse *ᵥ d) ⟨t, h'⟩ else 0) w]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      have wlt := w.isLt
      rw [dite_eq_left (show k + i < k + n + 1 by omega), dite_eq_left (show i < n + 1 by omega)]
      exact congrArg (coeff (w.val - i) u⁻¹ * ·)
        (solved g g0 c₀ c₁ s e h j.val c ⟨i, by omega⟩)
    rw [head, tails g₁ g₁0 cut₁₀ cut₁₁ s₁ e₁ h₁, tails g₂ g₂0 cut₂₀ cut₂₁ s₂ e₂ h₂, same, ← hc,
      ← hW₁, ← hW₂, rows]

end SkewExistenceAyb.LagMarker
