/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.Far
import SkewExistenceAyb.LagMarker.Union

/-!
# The lag marker after a common substitution

`lem:lag-marker` and `eq:lag-polynomial` of `shields-2026-skew-existence-ayb.tex`, with every
hypothesis on the substituted entries `X' = substXY φ (ent h.xM)`: the visible rows, the last input
`m = D + J₀` of the row `D`, the far borders `X'_{y+D, y+m}`, and the vertical and transverse
tests.

Here `[X]_{i,j}` is `ent h.xM i (N - j)`, `φ = z θ`, and `θ_j` is the coefficient of `z^{j+1}` in
`φ`.

**Differs from the paper's route.**  Before the tests only the rows past `m` are physically empty;
the rows `D < i ≤ m` become so order by order, as the substitution is shown to be trivial.
-/

namespace SkewExistenceAyb.LagMarker

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Caps
open PowerSeries (coeff)

variable {F G : Diagram} {N D m : ℕ}

theorem substXY_neg (φ : PowerSeries HField) (M : ℕ → ℕ → HField) (i a : ℕ) :
    substXY φ (fun p q => -M p q) i a = -substXY φ M i a := by
  unfold substXY
  simp only [mul_neg, sum_neg_distrib]

theorem substXY_rot (h : Coequal F G N) (φ : PowerSeries HField) (i a : ℕ) :
    substXY φ (ent h.rot.xM) i a = -substXY φ (ent h.xM) i a := by
  rw [← substXY_neg]
  congr 1
  funext p q
  exact h.ent_rot p q

/-- The head of `lem:lag-marker` from the substituted entries: the data of both readings, the
physical extreme, the zero rectangle past `m`, and the one change. -/
theorem head_of_subst (h : Coequal F G N) (hD : 0 < D) (hDm : D ≤ m) (h2 : m < 2 * D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (visible : ∀ i j, D < i → i ≤ m → i ≤ j → j ≤ N → substXY φ (ent h.xM) i (N - j) = 0)
    (input : substXY φ (ent h.xM) D (N - m) ≠ 0)
    (last : ∀ a < N - m, substXY φ (ent h.xM) D a = 0) :
    EndData F G N D (m - D) ∧ IsCut F m ∧ IsCut G m ∧ changes F G D m = 1 ∧
      ent h.xM D (N - m) ≠ 0 ∧ ∀ p ≤ m, ∀ a < N - m, ent h.xM p a = 0 := by
  obtain ⟨hmN, -, -, cF, cG, one, input', rect⟩ :=
    lag_corner_subst h hD hDm h2 low ne h0 h1 visible input last
  obtain ⟨lowT, neT⟩ := turned_lag h hD (by omega) low input'
  obtain ⟨-, -, -, cFT, cGT, oneT, -, -⟩ := lag_corner_subst h.rot hD hDm h2 lowT neT h0 h1
    (fun i j a b c d => by rw [substXY_rot h, visible i j a b c d, neg_zero])
    (by rw [substXY_rot h]; exact neg_ne_zero.2 input)
    (fun a ha => by rw [substXY_rot h, last a ha, neg_zero])
  exact ⟨endData_of_cuts h hD hDm h2 low ne cF cG one cFT cGT oneT input', cF, cG, one, input',
    rect⟩

/-- **The intersection fragments** from the substituted entries. -/
theorem lag_caps_subst (h : Coequal F G N) (hD : 0 < D) (hDm : D ≤ m) (h2 : m < 2 * D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (visible : ∀ i j, D < i → i ≤ m → i ≤ j → j ≤ N → substXY φ (ent h.xM) i (N - j) = 0)
    (input : substXY φ (ent h.xM) D (N - m) ≠ 0)
    (last : ∀ a < N - m, substXY φ (ent h.xM) D a = 0) :
    GaussUnit (ent h.xM D (N - m)) ∧
      ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
        span P = m ∧ span Z = m ∧ cellSchur P = cellSchur Z ∧
        ∀ i < D, ent h.xM D (N - m + i) = ent h.xM D (N - m) * coeff i (uS hZ * (uS hP)⁻¹) := by
  obtain ⟨E, -, -, -, -, rect⟩ := head_of_subst h hD hDm h2 low ne h0 h1 visible input last
  exact lag_caps_of_data h hD hDm E low ne fun a ha => rect D hDm a ha

/-- The vertical entry under a substitution flat to order `j - 1`, when the row `D + j` vanishes
on the columns it reads. -/
theorem vertical_short (h : Coequal F G N) {j : ℕ} (hD : 0 < D) (hDm : D ≤ m) (hmN : m ≤ N)
    (hj : 0 < j) (hjN : D + j ≤ N) (low : ∀ i < D, uA h.left i = uA h.right i)
    (last : ∀ a < N - m, ent h.xM D a = 0)
    (short : ∀ q, q + j ≤ N - m → ent h.xM (D + j) q = 0)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0) :
    substXY φ (ent h.xM) (D + j) (N - m)
      = ent h.xM (D + j) (N - m) + D * coeff (j + 1) φ * ent h.xM D (N - m) := by
  classical
  have col : ∀ p, (p = D ∨ p = D + j) →
      ∑ q ∈ range (N - m + 1), powC φ (N - m) q * ent h.xM p q = ent h.xM p (N - m) := by
    intro p hp
    rw [sum_eq_single (N - m), powC_self h0 h1, one_mul]
    · intro q hq hne
      have := mem_range.mp hq
      rcases Nat.lt_or_ge (N - m - q) j with c | c
      · have e := powC_near h0 h1 hj flat q (N - m - q) c.le
        rw [Nat.add_sub_cancel' (by omega), ite_eq_right (by omega), ite_eq_right c.ne,
          add_zero] at e
        rw [e, zero_mul]
      have z : ent h.xM p q = 0 := by
        rcases hp with rfl | rfl
        · exact last q (by omega)
        · exact short q (by omega)
      rw [z, mul_zero]
    · intro c
      exact absurd (mem_range.mpr (Nat.lt_succ_self _)) c
  have e : substXY φ (ent h.xM) (D + j) (N - m)
      = ∑ p ∈ range (D + j + 1), powC φ (D + j) p
          * ∑ q ∈ range (N - m + 1), powC φ (N - m) q * ent h.xM p q := by
    unfold substXY
    exact sum_congr rfl fun p _ => by
      rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  rw [e, ← sum_subset (s₁ := {D, D + j}), sum_pair (by omega), col D (Or.inl rfl),
    col (D + j) (Or.inr rfl), powC_self h0 h1, one_mul, powC_near h0 h1 hj flat D j le_rfl,
    ite_eq_right hj.ne', ite_eq_left rfl, zero_add, add_comm]
  · intro p hp
    rw [mem_insert, mem_singleton] at hp
    exact mem_range.mpr (by omega)
  · intro p hp hnot
    have := mem_range.mp hp
    rw [mem_insert, mem_singleton, not_or] at hnot
    rcases Nat.lt_or_ge p D with c | c
    · rw [sum_eq_zero, mul_zero]
      intro q hq
      have := mem_range.mp hq
      rcases Nat.lt_or_ge N q with d | d
      · unfold ent
        rw [dite_eq_right fun x => by omega, mul_zero]
      rw [rows_below_lag h hD low c (by omega) q d, mul_zero]
    · have e := powC_near h0 h1 hj flat p (D + j - p) (by omega)
      rw [Nat.add_sub_cancel' (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        add_zero] at e
      rw [e, zero_mul]

/-- With `θ = 1` through order `j`, a row `D + i`, `i ≤ j`, is substituted in its columns
only. -/
theorem substXY_row_flat (h : Coequal F G N) {j i : ℕ} (hD : 0 < D) (hj : 0 < j) (hij : i ≤ j)
    (low : ∀ i < D, uA h.left i = uA h.right i)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ j + 1 → coeff t φ = 0) (a : ℕ) :
    substXY φ (ent h.xM) (D + i) a = ∑ q ∈ range (a + 1), powC φ a q * ent h.xM (D + i) q := by
  unfold substXY
  rw [sum_eq_single (D + i)]
  · exact sum_congr rfl fun q _ => by rw [powC_self h0 h1, one_mul]
  · intro p hp ne
    have := mem_range.mp hp
    refine sum_eq_zero fun q _ => ?_
    rcases Nat.lt_or_ge p D with c | c
    · have z : ent h.xM p q = 0 := by
        by_cases hpq : p ≤ N ∧ q ≤ N
        · exact rows_below_lag h hD low c hpq.1 q hpq.2
        · unfold ent
          rw [dite_eq_right fun x => hpq ⟨by omega, by omega⟩]
      rw [z, mul_zero]
    · have e := powC_near (j := j + 1) h0 h1 (by omega) flat p (D + i - p) (by omega)
      rw [Nat.add_sub_cancel' (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        add_zero] at e
      rw [e, zero_mul, zero_mul]
  · exact fun c => absurd (mem_range.mpr (Nat.lt_succ_self _)) c

/-- With `θ = 1` through order `j`, the visible zeros of the rows `D < i ≤ D + j` are
physical. -/
theorem visible_of_flat (h : Coequal F G N) {j : ℕ} (hD : 0 < D) (hj : 0 < j)
    (low : ∀ i < D, uA h.left i = uA h.right i)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ j + 1 → coeff t φ = 0)
    (visible : ∀ i c, D < i → i ≤ D + j → i ≤ c → c ≤ N → substXY φ (ent h.xM) i (N - c) = 0) :
    ∀ i c, D < i → i ≤ D + j → i ≤ c → c ≤ N → ent h.xM i (N - c) = 0 := by
  intro i c hi hij ic cN
  obtain ⟨k, rfl⟩ : ∃ k, i = D + k := ⟨i - D, by omega⟩
  have row : ∀ a, a + (D + k) ≤ N → ent h.xM (D + k) a = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha
      have v := visible (D + k) (N - a) hi hij (by omega) (by omega)
      rw [show N - (N - a) = a by omega,
        substXY_row_flat h hD hj (by omega) low h0 h1 flat, sum_range_succ, powC_self h0 h1,
        one_mul, sum_eq_zero (fun q hq => by
          have := mem_range.mp hq
          rw [ih q this (by omega), mul_zero]), zero_add] at v
      exact v
  exact row _ (by omega)

/-- **`lem:lag-marker`(1), after substitution.**  If `θ = 1` through order `j - 1` and the vertical
test holds, then `D θ_j` is integral at every prime; if also `θ_j = 0`, the entire row `D + j`
vanishes before and after the substitution. -/
theorem lag_marker_vertical_subst (h : Coequal F G N) {J₀ j : ℕ} (hD : 0 < D) (hJ : J₀ < D)
    (hj : 0 < j) (hjD : j < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (visible : ∀ i c, D < i → i ≤ D + max J₀ j → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0)
    (input : substXY φ (ent h.xM) D (N - (D + J₀)) ≠ 0)
    (last : ∀ a < N - (D + J₀), substXY φ (ent h.xM) D a = 0)
    (far : ∀ y, D + J₀ < y → y ≤ D + j → y + (D + J₀) ≤ N →
      substXY φ (ent h.xM) (y + D) (N - (y + (D + J₀))) = 0)
    (flat : ∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0)
    (test : substXY φ (ent h.xM) (D + j) (N - (D + J₀)) = 0) :
    GaussIntegral (D * coeff (j + 1) φ) ∧
      (coeff (j + 1) φ = 0 →
        (∀ a ≤ N, ent h.xM (D + j) a = 0) ∧ ∀ q ≤ N, substXY φ (ent h.xM) (D + j) q = 0) := by
  have vis' : ∀ i c, D < i → i ≤ D + J₀ → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0 := fun i c a b d e => visible i c a (by omega) d e
  have hDm : D ≤ D + J₀ := by omega
  have h2 : D + J₀ < 2 * D := by omega
  obtain ⟨E, cF, cG, one, input', rect⟩ :=
    head_of_subst h hD hDm h2 low ne h0 h1 vis' input last
  have unit := (lag_caps_subst h hD hDm h2 low ne h0 h1 vis' input last).1
  have mN : D + J₀ < N := h.span_left ▸ cF.1
  have half : 2 * D < N := by
    have hne : ¬ IsTranslate F G := fun ht => ne (congrFun
      (uA_congr h.left h.right (h.span_left.trans h.span_right.symm)
        fun k hk => words_of_isTranslate h.left ht hk) D)
    exact h.span_left ▸ eq_half h.left h.right h.schur hne hD low ne
  have past : ∀ i c, D + J₀ < i → i ≤ D + j → i ≤ c → c ≤ N → ent h.xM i (N - c) = 0 :=
    fun i c a b d e => (rect_of_subst h (r := D + max J₀ j) hD hDm (by omega) mN.le low h0 h1
      visible last).2.2 i c a (by omega) d e
  have short : ∀ q, q + j ≤ N - (D + J₀) → ent h.xM (D + j) q = 0 := by
    intro q hq
    rcases Nat.lt_or_ge (D + J₀) (D + j) with c | c
    · have v := past (D + j) (N - q) c le_rfl (by omega) (by omega)
      rwa [show N - (N - q) = q by omega] at v
    · exact rect (D + j) c q (by omega)
  have last' : ∀ a < N - (D + J₀), ent h.xM D a = 0 := fun a ha => rect D hDm a ha
  have vert := vertical_short h hD hDm mN.le hj (by omega) low last' short h0 h1 flat
  rw [test] at vert
  refine ⟨GaussIntegral.of_mul_unit unit ?_, fun θ0 => ?_⟩
  · rw [show D * coeff (j + 1) φ * ent h.xM D (N - (D + J₀)) = -ent h.xM (D + j) (N - (D + J₀)) by
      linear_combination -vert]
    exact (gaussIntegral_xM h _ _).neg
  have flat1 : ∀ t, 2 ≤ t → t ≤ j + 1 → coeff t φ = 0 := fun t a b => by
    rcases b.lt_or_eq with q | rfl
    · exact flat t a (by omega)
    · exact θ0
  have phys := visible_of_flat h hD hj low h0 h1 flat1
    (fun i c a b d e => visible i c a (by omega) d e)
  have marker : ent h.xM (D + j) (N - (D + J₀)) = 0 := by
    rw [θ0, mul_zero, zero_mul, add_zero] at vert
    exact vert.symm
  have row : ∀ a ≤ N, ent h.xM (D + j) a = 0 := by
    rcases Nat.lt_or_ge J₀ j with c | c
    · exact lag_marker_subst h hD c hjD low ne h0 h1 far
        (fun i k a b d e => phys i k (by omega) b d e) rect cF cG one input' last' marker
    · refine lag_corner_row h hD hDm h2 low ne cF one input' last' (by omega) (by omega)
        fun b hb => ?_
      rcases hb.lt_or_eq with q | rfl
      · exact rect (D + j) (by omega) b q
      · exact marker
  refine ⟨row, fun q hq => ?_⟩
  rw [substXY_row_flat h hD hj le_rfl low h0 h1 flat1]
  refine sum_eq_zero fun r hr => ?_
  have := mem_range.mp hr
  rw [row r (by omega), mul_zero]

/-- **`lem:lag-marker`(2), after substitution.**  With both tests through `s < D`, the substitution
is trivial through order `s`, and the entire rows `D + j`, `0 < j ≤ s`, vanish before and after
it. -/
theorem lag_marker_tests_subst (h : Coequal F G N) {J₀ s : ℕ} (hD : 0 < D) (hJ : J₀ < D)
    (hs : s < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (visible : ∀ i c, D < i → i ≤ D + max J₀ s → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0)
    (input : substXY φ (ent h.xM) D (N - (D + J₀)) ≠ 0)
    (last : ∀ a < N - (D + J₀), substXY φ (ent h.xM) D a = 0)
    (far : ∀ y, D + J₀ < y → y ≤ D + s → y + (D + J₀) ≤ N →
      substXY φ (ent h.xM) (y + D) (N - (y + (D + J₀))) = 0)
    (vertical : ∀ j, 0 < j → j ≤ s → substXY φ (ent h.xM) (D + j) (N - (D + J₀)) = 0)
    (transverse : ∀ j, 0 < j → j ≤ s → substXY φ (ent h.xM) D (N - (D + J₀) + j) = 0) :
    (∀ t, 2 ≤ t → t ≤ s + 1 → coeff t φ = 0) ∧
      ∀ j, 0 < j → j ≤ s →
        ent h.xM D (N - (D + J₀) + j) = 0 ∧ (∀ a ≤ N, ent h.xM (D + j) a = 0) ∧
          ∀ q ≤ N, substXY φ (ent h.xM) (D + j) q = 0 := by
  classical
  have vis' : ∀ i c, D < i → i ≤ D + J₀ → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0 := fun i c a b d e => visible i c a (by omega) d e
  have hDm : D ≤ D + J₀ := by omega
  have h2 : D + J₀ < 2 * D := by omega
  obtain ⟨E, cF, -, -, input', rect⟩ := head_of_subst h hD hDm h2 low ne h0 h1 vis' input last
  obtain ⟨-, P, Z, hP, hZ, sP, sZ, -, amp⟩ := lag_caps_subst h hD hDm h2 low ne h0 h1 vis' input
    last
  have mN : D + J₀ < N := h.span_left ▸ cF.1
  have last' : ∀ a < N - (D + J₀), ent h.xM D a = 0 := fun a ha => rect D hDm a ha
  have gap : D < N - (D + J₀) := by
    by_contra c
    rcases (not_lt.1 c).lt_or_eq with lt | eq
    · apply input'
      rw [h.ent_skew, rows_below_lag h hD low lt (by omega) D (by omega), neg_zero]
    · apply input'
      have s := h.ent_skew D D
      rw [eq]
      have two : (2 : HField) * ent h.xM D D = 0 := by linear_combination s
      exact (mul_eq_zero.1 two).resolve_left two_ne_zero
  have step : ∀ j, 0 < j → j ≤ s → (∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0) →
      (∀ i, 0 < i → i < j → ent h.xM D (N - (D + J₀) + i) = 0) →
      coeff (j + 1) φ = 0 ∧ ent h.xM D (N - (D + J₀) + j) = 0 := by
    intro j j0 js flat zeros
    have tr := transverse_entry h hD (show D ≤ N by omega) j0 low last' h0 h1 flat
    rw [transverse j j0 js] at tr
    have coeffj := amp j (by omega)
    have Sj : coeff j (uS hZ * (uS hP)⁻¹)
        = -(((N - (D + J₀) : ℕ) : HField) * coeff (j + 1) φ) := by
      have : ent h.xM D (N - (D + J₀))
          * (coeff j (uS hZ * (uS hP)⁻¹) + (N - (D + J₀) : ℕ) * coeff (j + 1) φ) = 0 := by
        linear_combination -tr - coeffj
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left input')
    have θ0 : coeff (j + 1) φ = 0 := by
      refine first_discrepancy hP hZ (sP.trans sZ.symm) hD j0 gap (fun i i0 hi => ?_) Sj
        (lag_marker_vertical_subst h hD hJ j0 (by omega) low ne h0 h1
          (fun i c a b d e => visible i c a (by omega) d e) input last
          (fun y a b c => far y a (by omega) c) flat (vertical j j0 js)).1
      have z := amp i (by omega)
      rw [zeros i i0 hi] at z
      exact (mul_eq_zero.1 z.symm).resolve_left input'
    refine ⟨θ0, ?_⟩
    rw [θ0, mul_zero, zero_mul, add_zero] at tr
    exact tr.symm
  have flat : ∀ j ≤ s, (∀ t, 2 ≤ t → t ≤ j + 1 → coeff t φ = 0) ∧
      ∀ i, 0 < i → i ≤ j → ent h.xM D (N - (D + J₀) + i) = 0 := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨fun t a b => by omega, fun i a b => by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨f, z⟩ := ih (by omega)
      obtain ⟨θ0, e0⟩ := step (j + 1) (by omega) hj f fun i a b => z i a (by omega)
      refine ⟨fun t a b => ?_, fun i a b => ?_⟩
      · rcases b.lt_or_eq with q | rfl
        · exact f t a (by omega)
        · exact θ0
      · rcases b.lt_or_eq with q | rfl
        · exact z i a (by omega)
        · exact e0
  obtain ⟨all, zeros⟩ := flat s le_rfl
  refine ⟨all, fun j j0 js => ⟨zeros j j0 js, ?_⟩⟩
  exact (lag_marker_vertical_subst h hD hJ j0 (by omega) low ne h0 h1
    (fun i c a b d e => visible i c a (by omega) d e) input last
    (fun y a b c => far y a (by omega) c) (fun t a b => all t a (by omega))
    (vertical j j0 js)).2 (all (j + 1) (by omega) (by omega))

/-- **`lem:lag-marker`(2), the unions, after substitution.**  With the tests through `s ≥ ω`, the
two unions of the heads at `D` and at `N - m` are the initial mask through `ω`, the two
intersections are the final mask, and the heads are exchanged between the two ends. -/
theorem lag_marker_unions_subst (h : Coequal F G N) {J₀ s : ℕ} (hD : 0 < D) (hJs : J₀ ≤ s)
    (hs : s < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (visible : ∀ i c, D < i → i ≤ D + s → i ≤ c → c ≤ N → substXY φ (ent h.xM) i (N - c) = 0)
    (input : substXY φ (ent h.xM) D (N - (D + J₀)) ≠ 0)
    (last : ∀ a < N - (D + J₀), substXY φ (ent h.xM) D a = 0)
    (far : ∀ y, D + J₀ < y → y ≤ D + s → y + (D + J₀) ≤ N →
      substXY φ (ent h.xM) (y + D) (N - (y + (D + J₀))) = 0)
    (vertical : ∀ j, 0 < j → j ≤ s → substXY φ (ent h.xM) (D + j) (N - (D + J₀)) = 0)
    (transverse : ∀ j, 0 < j → j ≤ s → substXY φ (ent h.xM) D (N - (D + J₀) + j) = 0) :
    labels F D J₀ ∪ labels G D J₀ = labels F 0 J₀ ∧
      labels F D J₀ ∩ labels G D J₀ = labels F (N - J₀) J₀ ∧
      labels F (N - (D + J₀)) J₀ ∪ labels G (N - (D + J₀)) J₀ = labels F 0 J₀ ∧
      labels F (N - (D + J₀)) J₀ ∩ labels G (N - (D + J₀)) J₀ = labels F (N - J₀) J₀ ∧
      labels F (N - (D + J₀)) J₀ = labels G D J₀ ∧
      labels G (N - (D + J₀)) J₀ = labels F D J₀ := by
  have max : max J₀ s = s := max_eq_right hJs
  obtain ⟨-, rows⟩ := lag_marker_tests_subst h hD (by omega) hs low ne h0 h1
    (by rw [max]; exact visible) input last far vertical transverse
  have E := (head_of_subst h hD (show D ≤ D + J₀ by omega) (by omega) low ne h0 h1
    (fun i c a b d e => visible i c a (by omega) d e) input last).1
  rw [show D + J₀ - D = J₀ by omega] at E
  have tr : ∀ j, 0 < j → j < s + 1 → ent E.pair.xM D (N - (D + J₀) + j) = 0 :=
    fun j j0 js => (rows j j0 (by omega)).1
  have resp : ∀ i, 0 < i → i ≤ J₀ → ent E.pair.xM (D + i) (N - (D + J₀)) = 0 :=
    fun i i0 ic => (rows i i0 (by omega)).2.1 _ (by omega)
  have u := heads_union_inter E (b := s + 1) (by omega) (by omega) tr resp
  have r := heads_reverse E (b := s + 1) (by omega) (by omega) tr resp
  exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2, r.1, r.2⟩

/-! ## `eq:lag-polynomial` -/

/-- **`eq:lag-polynomial`.**  Let `R = U_G / U_F` and `δ < D`.  There are a cut `e ≥ D + δ` and the
union word `W`, of span `e - D + 1`, with `R[D + j] = R[D] P_j` for `j ≤ δ`, where
`P_j = [z^j] (U_W / U_F)` is a polynomial in the letters from `D` on over the letters below `D`.
Past `m` and up to `e` the two words agree and their items have width below `D`.
The factor `R[D]` has highest letter `h_m`, with slope `[X]_{D,m} ≠ 0`. -/
theorem lag_polynomial_union (h : Coequal F G N) {J₀ δ : ℕ} (hD : 0 < D) (hJ : J₀ < D)
    (hδ : δ < D) (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (visible : ∀ i c, D < i → i ≤ D + max J₀ δ → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0)
    (input : substXY φ (ent h.xM) D (N - (D + J₀)) ≠ 0)
    (last : ∀ a < N - (D + J₀), substXY φ (ent h.xM) D a = 0)
    (far : ∀ y, D + J₀ < y → y ≤ D + max J₀ δ → y + (D + J₀) ≤ N →
      substXY φ (ent h.xM) (y + D) (N - (y + (D + J₀))) = 0) :
    ∃ (e : ℕ) (W : Diagram) (hW : IsConnectedSkew W),
      D + max J₀ δ ≤ e ∧ IsCut F e ∧ IsCut G e ∧ span W = e - D + 1 ∧
      (∀ k ≤ e - D, wordX W k = min (wordX F (D + k)) (wordX G (D + k)) ∧
        wordY W k = max (wordY F (D + k)) (wordY G (D + k))) ∧
      (∀ k, D + J₀ < k → k ≤ e → wordX G k = wordX F k ∧ wordY G k = wordY F k) ∧
      (∀ a b, D + J₀ ≤ a → a < b → b ≤ e → IsCut F a → IsCut F b →
        (∀ x, a < x → x < b → ¬ IsCut F x) → b ≤ a + D) ∧
      coeff D (uS h.right * (uS h.left)⁻¹) = uA h.right D - uA h.left D ∧
      (∀ am : ℕ+, (am : ℕ) = D + J₀ →
        dh am (uA h.right D - uA h.left D) = ent h.xM D (N - (D + J₀)) ∧
          dh am (uA h.right D - uA h.left D) ≠ 0) ∧
      ∀ j ≤ δ,
        coeff (D + j) (uS h.right * (uS h.left)⁻¹)
          = coeff D (uS h.right * (uS h.left)⁻¹) * coeff j (uS hW * (uS h.left)⁻¹) ∧
        coeff j (uS hW * (uS h.left)⁻¹) ∈ abovePoly D := by
  classical
  have hFN := h.span_left
  have vis' : ∀ i c, D < i → i ≤ D + J₀ → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0 := fun i c a b d e => visible i c a (by omega) d e
  have hDm : D ≤ D + J₀ := by omega
  have h2 : D + J₀ < 2 * D := by omega
  obtain ⟨-, cF, cG, one, input', rect⟩ :=
    head_of_subst h hD hDm h2 low ne h0 h1 vis' input last
  have mN : D + J₀ < N := hFN ▸ cF.1
  have last' : ∀ a < N - (D + J₀), ent h.xM D a = 0 := fun a ha => rect D hDm a ha
  have past := (rect_of_subst h (r := D + max J₀ δ) hD hDm (by omega) mN.le low h0 h1 visible
    last).2.2
  have half : 2 * D < N := by
    have hne : ¬ IsTranslate F G := fun ht => ne (congrFun
      (uA_congr h.left h.right (h.span_left.trans h.span_right.symm)
        fun k hk => words_of_isTranslate h.left ht hk) D)
    exact hFN ▸ eq_half h.left h.right h.schur hne hD low ne
  have δD : max J₀ δ < D := max_lt hJ hδ
  have ex : ∃ c, D + max J₀ δ ≤ c ∧ IsCut F c := by
    refine ⟨N - 1, by omega, by omega, ?_⟩
    have := (closedWord_wordX_wordY h.left).height_pred
    rw [hFN] at this
    exact this
  obtain ⟨e, he⟩ : ∃ e, e = Nat.find ex := ⟨_, rfl⟩
  have eprop : D + max J₀ δ ≤ e ∧ IsCut F e := he ▸ Nat.find_spec ex
  have efirst : ∀ k, D + max J₀ δ ≤ k → k < e → ¬ IsCut F k := fun k a b q =>
    Nat.find_min ex (he ▸ b) ⟨a, q⟩
  obtain ⟨am, ham⟩ : ∃ am : ℕ+, (am : ℕ) = D + J₀ := ⟨⟨D + J₀, by omega⟩, rfl⟩
  obtain ⟨top, above⟩ := letters_of_row h hD (by omega : D ≤ N) mN.le low input' last' am ham
  obtain ⟨cGe, ag, widths⟩ := words_after_head_subst h hD hDm low cF cG am ham top above h0 h1 rect
    far past e (by omega) efirst eprop.2
  obtain ⟨W, hW, sW, letters, -, ratio⟩ := union_word_input h hD hDm (by omega) low ne cF cG one
    input' eprop.2 ag
  have RD : coeff D (uS h.right * (uS h.left)⁻¹) = uA h.right D - uA h.left D := by
    have c0 : coeff 0 (uS hW * (uS h.left)⁻¹) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
        constantCoeff_uS_one, constantCoeff_uS_one, inv_one, mul_one]
    have := ratio 0 (Nat.zero_le _)
    rwa [Nat.add_zero, c0, mul_one] at this
  have ΔD : uA h.right D - uA h.left D ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  refine ⟨e, W, hW, eprop.1, eprop.2, cGe, sW, letters, ag, widths, RD,
    fun a ha => ?_, fun j hj => ?_⟩
  · have : a = am := PNat.coe_injective (ha.trans ham.symm)
    subst this
    refine ⟨(row_of_letters h hD (by omega : D ≤ N) (by omega) mN.le low above).2 a ham, top⟩
  have eq := ratio j (by omega)
  refine ⟨by rw [RD]; exact eq, ?_⟩
  obtain ⟨lam, mem, el⟩ : ∃ lam ∈ abovePoly D, coeff (D + j) (uS h.right * (uS h.left)⁻¹)
      = (uA h.right D - uA h.left D) * lam := by
    rcases Nat.lt_or_ge j J₀ with c | c
    · obtain ⟨cc, zl, factor⟩ := log_factor h hD hDm h2 low ne cF one
      have val : ∀ i, 0 < i → i < 2 * D → cc i = coeff i (uS h.right * (uS h.left)⁻¹) := by
        intro i i0 i2
        have a := zl i i2
        rw [zlog_sub h hD low i i2] at a
        exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr i0.ne') a).symm
      obtain ⟨lam, el, free⟩ := factor (D + j) (by omega) (by omega)
      refine ⟨lam, Below.mem free, ?_⟩
      rw [val (D + j) (by omega) (by omega), val D hD (by omega), RD] at el
      exact el
    · exact lag_polynomial_subst h hD c (by omega) low ne h0 h1
        (fun y a b d => far y a (by omega) d) (fun i k a b d f => past i k a (by omega) d f) rect
        cF cG one input' last'
  rw [eq] at el
  rw [mul_left_cancel₀ ΔD el]
  exact mem

end SkewExistenceAyb.LagMarker
