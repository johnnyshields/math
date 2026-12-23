/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import SkewRibbonThickening.BoundaryBoard
import SkewRibbonThickening.BoundaryResponse.Affine
import SkewRibbonThickening.BoundaryResponse.Asymmetry
import SkewRibbonThickening.BoundaryResponse.Components
import SkewRibbonThickening.BoundaryResponse.PolynomialStream
import SkewRibbonThickening.BoundaryResponse.ResidueJet

/-!
# Physical boundary responses

Index bounds and leading changes for the actual coefficient streams in
`sec:distinct`, `sec:caps`, and `sec:reflection`.
-/

open scoped BigOperators Matrix

namespace SkewRibbonThickening.BoundaryResponse

open BoundaryBoard Matrix

variable {K : Type*} [Field K] {r : ℕ} {B : Period (r + 1)}

/-- Two physical alphabets agree at every index up to and including `k`. -/
def AgreeThrough (k : ℤ) (h h' : ℤ → K) : Prop := ∀ j ≤ k, h' j = h j

/-- The cap donor and the profile Jacobi–Trudi board use the same rational alphabet. -/
theorem completeFrac_eq_gluing (i : ℤ) :
    completeFrac i = SkewCoframeRigidity.RowCap.toFrac (SkewGluing.hh i) := by
  unfold completeFrac
  congr 1
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · rw [SkewCofactorIndependence.complete_of_neg hi, SkewGluing.hh_of_neg hi]
  · simp
  · let j : ℕ+ := ⟨i.toNat, by omega⟩
    have hj : (j : ℤ) = i := Int.toNat_of_nonneg hi.le
    rw [← hj, SkewGluing.hh_pnat]
    exact SkewCofactorIndependence.complete_nat j

private theorem cut_lower (hb : B.Valid) (i : Fin (r + 1)) : B.a ≤ B.cut i :=
  hb.first ▸ hb.mono.monotone (Fin.zero_le i)

private theorem cut_upper (hb : B.Valid) (i : Fin (r + 1)) : B.cut i + B.a ≤ B.d :=
  (Nat.add_le_add_right (hb.mono.monotone (Fin.le_last i)) _).trans hb.last

/-- The largest repeated-block entry has index at most `nd+S_r`. -/
theorem G_index_le (hb : B.Valid) (n : ℤ) (i j : Fin (r + 1)) :
    n * B.d + B.a + B.cut i - B.cut j ≤ n * B.d + B.cut (Fin.last r) := by
  have hi := hb.mono.monotone (Fin.le_last i)
  have hj := cut_lower hb j
  omega

/-- The largest positive forcing entry has index at most `nd+a+S_r`. -/
theorem A_index_le (hb : B.Valid) (n : ℤ) (i : Fin (r + 1)) :
    n * B.d + B.a + B.cut i ≤ n * B.d + B.a + B.cut (Fin.last r) := by
  have hi := hb.mono.monotone (Fin.le_last i)
  omega

/-- The row of grid-to-repeated entries sees no index above `nd`. -/
theorem C_index_le (hb : B.Valid) (n : ℤ) (i : Fin (r + 1)) :
    n * B.d + B.a - B.cut i ≤ n * B.d := by
  have hi := cut_lower hb i
  omega

/-- A repeated-block entry has index at most `(n+1)d-a`. -/
theorem G_period_bound (hb : B.Valid) (n : ℤ) (i j : Fin (r + 1)) :
    n * B.d + B.a + B.cut i - B.cut j ≤ (n + 1) * B.d - B.a := by
  have h := G_index_le hb n i j
  have hb' := hb.last
  rw [add_mul, one_mul]
  omega

/-- A forcing entry has index at most `(n+1)d`, strictly below at unequal ends. -/
theorem A_period_bound (hb : B.Valid) (n : ℤ) (i : Fin (r + 1)) :
    n * B.d + B.a + B.cut i ≤ (n + 1) * B.d := by
  have h := cut_upper hb i
  rw [add_mul, one_mul]
  omega

/-- Every earlier repeated block agrees under a perturbation of the open period. -/
theorem G_eq_of_period (hb : B.Valid) {n k : ℤ} {h h' : ℤ → K}
    (he : AgreeThrough (n * B.d) h h') (hk : k < n) : G B h' k = G B h k := by
  ext i j
  apply he
  refine (G_period_bound hb k i j).trans ?_
  have hh := mul_le_mul_of_nonneg_right (show k + 1 ≤ n by omega) (show (0 : ℤ) ≤ B.d by exact_mod_cast Nat.zero_le B.d)
  omega

/-- Every earlier column forcing agrees under a perturbation of the open period. -/
theorem A_eq_of_period (hb : B.Valid) {n k : ℤ} {h h' : ℤ → K}
    (he : AgreeThrough (n * B.d) h h') (hk : k < n) : A B h' k = A B h k := by
  funext i
  apply he
  refine (A_period_bound hb k i).trans ?_
  exact mul_le_mul_of_nonneg_right (show k + 1 ≤ n by omega) (by positivity)

/-- The current and earlier grid rows agree under a perturbation of the open period. -/
theorem C_eq_of_period (hb : B.Valid) {n k : ℤ} {h h' : ℤ → K}
    (he : AgreeThrough (n * B.d) h h') (hk : k ≤ n) : C B h' k = C B h k := by
  funext i
  apply he
  exact (C_index_le hb k i).trans (mul_le_mul_of_nonneg_right hk (by positivity))

/-- The inverse recurrence uses only the current and preceding blocks. -/
theorem inverseCoeff_congr {g g' : ℤ → Matrix (Fin (r + 1)) (Fin (r + 1)) K}
    (n : ℕ) (he : ∀ k : ℕ, k ≤ n → g' k = g k) : inverseCoeff g' n = inverseCoeff g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hz : g' 0 = g 0 := by simpa only [Nat.cast_zero] using he 0 le_rfl
      simp only [inverseCoeff_zero, hz]
    | succ n =>
      have hz : g' 0 = g 0 := by simpa only [Nat.cast_zero] using he 0 (Nat.zero_le _)
      rw [inverseCoeff_succ, inverseCoeff_succ, hz]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      rw [he (j.val + 1) (by omega)]
      exact congrArg (fun M => g (j.val + 1 : ℕ) * M)
        (ih (n - j.val) (by omega) (fun k hk => he k (by omega)))

/-- The first varying inverse coefficient is the exact first inverse response. -/
theorem inverseCoeff_sub_first {g g' : ℤ → Matrix (Fin (r + 1)) (Fin (r + 1)) K}
    (n : ℕ) (hn : 0 < n) (he : ∀ k : ℕ, k < n → g' k = g k) :
    inverseCoeff g' n - inverseCoeff g n =
      -(g 0)⁻¹ * (g' (n : ℤ) - g n) * (g 0)⁻¹ := by
  cases n with
  | zero => omega
  | succ n =>
    have hneg (X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) K) : -X - -Y = -(X - Y) := by abel
    have hz : g' 0 = g 0 := by simpa only [Nat.cast_zero] using he 0 hn
    rw [inverseCoeff_succ, inverseCoeff_succ, hz, ← mul_sub,
      hneg, ← Finset.sum_sub_distrib]
    have hsum : (∑ j : Fin (n + 1),
        (g' (j.val + 1 : ℕ) * inverseCoeff g' (n - j.val) -
          g (j.val + 1 : ℕ) * inverseCoeff g (n - j.val))) =
        (g' (n + 1 : ℕ) - g (n + 1 : ℕ)) * (g 0)⁻¹ := by
      rw [Finset.sum_eq_single (Fin.last n)]
      · simp only [Fin.val_last, Nat.sub_self, inverseCoeff_zero, hz, sub_mul]
      · intro j _ hj
        have hjlt : j.val < n := by
          have h := (lt_of_le_of_ne (Fin.le_last j) hj : j < Fin.last n)
          exact h
        rw [he (j.val + 1) (by omega), inverseCoeff_congr (n - j.val) (fun k hk => he k (by omega)), sub_self]
      · simp
    rw [hsum]
    simp only [mul_neg, neg_mul, mul_assoc]

private theorem inverseCoeffInt_congr_of_period (hb : B.Valid) {h h' : ℤ → K} {n k : ℤ}
    (he : AgreeThrough (n * B.d) h h') (hk : k < n) :
    inverseCoeffInt (G B h') k = inverseCoeffInt (G B h) k := by
  by_cases hneg : k < 0
  · simp [hneg]
  · simp only [inverseCoeffInt, hneg, ite_false]
    apply inverseCoeff_congr
    intro q hq
    exact G_eq_of_period hb he (by omega)

/-- With `A₋₁=0`, the left forcing convention does not affect either stream. -/
theorem stream_ignore_zero_forcing {h : ℤ → K} (hv : A B h (-1) = 0)
    (takeCorner : Bool) {n : ℤ} (hn : -1 ≤ n) :
    stream B h takeCorner true n = stream B h takeCorner false n := by
  classical
  have hI : Finset.Icc (-1 : ℤ) n = insert (-1) (Finset.Icc 0 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  simp only [stream, ite_true, ite_eq_right (show ¬ (false : Bool) = true by decide)]
  simp [hI, Finset.sum_insert, hv, show (-1 : ℤ) ∉ Finset.Icc 0 n by simp]

/-- Only the scalar `Uₙ` responds in `Tₙ` to changes above index `nd`. -/
theorem T_period_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ}
    (he : AgreeThrough (n * B.d) h h') :
    stream B h' false false n - stream B h false false n = U B h' n - U B h n := by
  classical
  have hsum : (∑ i ∈ Finset.Icc (1 : ℤ) (n + 1), ∑ j ∈ Finset.Icc (0 : ℤ) n,
      C B h' i ⬝ᵥ (inverseCoeffInt (G B h') (n - i - j) *ᵥ A B h' j)) =
      ∑ i ∈ Finset.Icc (1 : ℤ) (n + 1), ∑ j ∈ Finset.Icc (0 : ℤ) n,
        C B h i ⬝ᵥ (inverseCoeffInt (G B h) (n - i - j) *ᵥ A B h j) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    by_cases hz : n - i - j < 0
    · simp [hz]
    · rw [C_eq_of_period hb he (by omega), A_eq_of_period hb he (by omega),
        inverseCoeffInt_congr_of_period hb he (by omega)]
  simp only [stream, ite_eq_right (show ¬ (false : Bool) = true by decide), hsum]
  ring

/-- The exact `Tₙ` change in the physical coordinate `nd+a` (`eq:two-leading`, `eq:translate`). -/
theorem T_index_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ}
    (he : AgreeThrough (n * B.d) h h') :
    stream B h' false false n - stream B h false false n =
      h' (n * B.d + B.a) - h (n * B.d + B.a) :=
  T_period_response hb he

private theorem corner_interval (n : ℤ) (hn : -1 ≤ n) :
    Finset.Icc (0 : ℤ) (n + 1) = insert 0 (Finset.Icc 1 (n + 1)) := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private theorem forcing_interval (n : ℤ) (hn : -1 ≤ n) :
    Finset.Icc (-1 : ℤ) n = insert (-1) (Finset.Icc 0 n) := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Retaining the degree-zero row changes `T` by just the contraction against `A₊`. -/
theorem P_eq_T_sub {h : ℤ → K} {n : ℤ} (hn : -1 ≤ n) :
    stream B h true false n = stream B h false false n -
      ∑ j ∈ Finset.Icc (0 : ℤ) n,
        C B h 0 ⬝ᵥ (inverseCoeffInt (G B h) (n - j) *ᵥ A B h j) := by
  have hi : (0 : ℤ) ∉ Finset.Icc 1 (n + 1) := by simp
  simp only [stream, ite_true, ite_eq_right (show ¬ (false : Bool) = true by decide),
    corner_interval n hn, Finset.sum_insert hi, sub_zero]
  ring

/-- Retaining the degree-minus-one forcing changes `T` by its full contraction. -/
theorem Q_eq_T_sub {h : ℤ → K} {n : ℤ} (hn : -1 ≤ n) :
    stream B h false true n = stream B h false false n -
      ∑ i ∈ Finset.Icc (1 : ℤ) (n + 1),
        C B h i ⬝ᵥ (inverseCoeffInt (G B h) (n - i + 1) *ᵥ A B h (-1)) := by
  have hj : (-1 : ℤ) ∉ Finset.Icc 0 n := by simp
  simp only [stream, ite_true, ite_eq_right (show ¬ (false : Bool) = true by decide),
    forcing_interval n hn, Finset.sum_insert hj, sub_neg_eq_add, Finset.sum_add_distrib]
  ring

/-- Including both boundaries adds exactly one mixed corner term to inclusion-exclusion. -/
theorem Z_eq_P_add_Q_sub_T {h : ℤ → K} {n : ℤ} (hn : -1 ≤ n) :
    stream B h true true n = stream B h true false n + stream B h false true n -
      stream B h false false n -
      C B h 0 ⬝ᵥ (inverseCoeffInt (G B h) (n + 1) *ᵥ A B h (-1)) := by
  have hi : (0 : ℤ) ∉ Finset.Icc 1 (n + 1) := by simp
  have hj : (-1 : ℤ) ∉ Finset.Icc 0 n := by simp
  simp only [stream, ite_true, ite_eq_right (show ¬ (false : Bool) = true by decide),
    forcing_interval n hn, corner_interval n hn, Finset.sum_insert hi, Finset.sum_insert hj,
    sub_zero, sub_neg_eq_add, Finset.sum_add_distrib]
  ring

/-- The constant term of `T` does not use any inverse entries. -/
@[simp] theorem T_zero (h : ℤ → K) : stream B h false false 0 = h B.a := by
  norm_num [stream, inverseCoeffInt, U]

/-- The left component response in `eq:base`, before identifying the cap. -/
theorem P_zero (h : ℤ → K) :
    stream B h true false 0 = h B.a -
      C B h 0 ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h 0) := by
  rw [P_eq_T_sub (by omega)]
  norm_num [inverseCoeffInt]

/-- The right component response in `eq:base`, before reflection. -/
theorem Q_zero (h : ℤ → K) :
    stream B h false true 0 = h B.a -
      C B h 1 ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h (-1)) := by
  rw [Q_eq_T_sub (by omega)]
  norm_num [inverseCoeffInt]

/-- The degree-one inverse coefficient in `eq:Z-zero` and `eq:W-one`. -/
theorem inverseCoeff_one (g : ℤ → Matrix (Fin (r + 1)) (Fin (r + 1)) K) :
    inverseCoeff g 1 = -(g 0)⁻¹ * g 1 * (g 0)⁻¹ := by
  rw [inverseCoeff_succ g 0]
  simp [mul_neg, neg_mul, mul_assoc]

/-- The native four terms of `eq:Z-zero`. -/
theorem Z_zero (h : ℤ → K) :
    stream B h true true 0 = h B.a -
      C B h 0 ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h 0) -
      C B h 1 ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h (-1)) +
      C B h 0 ⬝ᵥ (((G B h 0)⁻¹ * G B h 1 * (G B h 0)⁻¹) *ᵥ A B h (-1)) := by
  rw [Z_eq_P_add_Q_sub_T (by omega), P_zero, Q_zero, T_zero]
  simp [inverseCoeffInt, inverseCoeff_one, neg_mul, Matrix.neg_mulVec, dotProduct_neg]
  ring

/-- Well below the one possible negative corner term, the physical stream vanishes. -/
theorem stream_zero_of_lt_neg_one {h : ℤ → K} (hb : B.Valid)
    (hh : ∀ j < 0, h j = 0) (corner forcing : Bool) {n : ℤ} (hn : n < -1) :
    stream B h corner forcing n = 0 := by
  have hd := hb.last
  have hp := hb.pos
  have hh' : n * (B.d : ℤ) ≤ (-2) * B.d :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hni : n * (B.d : ℤ) + B.a < 0 := by omega
  cases corner <;> cases forcing <;>
    simp [stream, U, hh _ hni, Finset.Icc_eq_empty_of_lt (show n + 1 < 0 by omega),
      Finset.Icc_eq_empty_of_lt (show n + 1 < 1 by omega)]

/-- The only possible strictly negative term in the interior is the inverse corner at `-1`. -/
theorem Z_neg_one {h : ℤ → K} (hb : B.Valid) (hh : ∀ j < 0, h j = 0) :
    stream B h true true (-1) =
      -(C B h 0 ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h (-1))) := by
  have hlast := cut_lower hb (Fin.last r)
  have hd := hb.last
  have hp := hb.pos
  have hni : -(B.d : ℤ) + B.a < 0 := by omega
  norm_num [stream, U, hh _ hni, inverseCoeffInt]

private theorem sum_change_at_endpoints (f f' : ℤ → K) {a b : ℤ} (hab : a < b)
    (h : ∀ j ∈ Finset.Icc a b, j ≠ a → j ≠ b → f' j = f j) :
    (∑ j ∈ Finset.Icc a b, f' j) - ∑ j ∈ Finset.Icc a b, f j =
      (f' a - f a) + (f' b - f b) := by
  classical
  have hsub : {a, b} ⊆ Finset.Icc a b := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [hab.le]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset hsub]
  · simp [hab.ne]
    ring
  · intro j hj hmem
    rw [h j hj (fun he => hmem (by simp [he])) (fun he => hmem (by simp [he])), sub_self]

@[simp] private theorem inverseCoeffInt_zero
    (g : ℤ → Matrix (Fin (r + 1)) (Fin (r + 1)) K) :
    inverseCoeffInt g 0 = (g 0)⁻¹ := by simp [inverseCoeffInt]

/-- In `Pₙ` the only changing terms besides `Uₙ` are the two ends of the
convolution with the degree-zero row (`eq:translate`). -/
theorem P_period_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ} (hn : 0 < n)
    (he : AgreeThrough (n * B.d) h h') :
    stream B h' true false n - stream B h true false n = U B h' n - U B h n -
      (C B h 0 ⬝ᵥ (inverseCoeffInt (G B h') n *ᵥ A B h 0) -
        C B h 0 ⬝ᵥ (inverseCoeffInt (G B h) n *ᵥ A B h 0)) -
      (C B h 0 ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h' n) -
        C B h 0 ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h n)) := by
  rw [P_eq_T_sub (by omega), P_eq_T_sub (by omega)]
  have hC := C_eq_of_period hb he (show (0 : ℤ) ≤ n from hn.le)
  have hG := G_eq_of_period hb he hn
  have hA := A_eq_of_period hb he hn
  rw [hC]
  let f (j : ℤ) := C B h 0 ⬝ᵥ (inverseCoeffInt (G B h) (n - j) *ᵥ A B h j)
  let f' (j : ℤ) := C B h 0 ⬝ᵥ (inverseCoeffInt (G B h') (n - j) *ᵥ A B h' j)
  have hdiff := sum_change_at_endpoints f f' hn (fun j hj h0 h1 => by
    rw [Finset.mem_Icc] at hj
    dsimp only [f, f']
    rw [A_eq_of_period hb he (by omega), inverseCoeffInt_congr_of_period hb he (by omega)])
  simp only [f, f', sub_zero, sub_self, inverseCoeffInt_zero, hG, hA] at hdiff
  have hT := T_period_response hb he
  linear_combination hT - hdiff

/-- In `Qₙ` the only changes after `Uₙ` come from the two ends of the
convolution with the degree-minus-one forcing (`eq:translate`). -/
theorem Q_period_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ} (hn : 0 < n)
    (he : AgreeThrough (n * B.d) h h') :
    stream B h' false true n - stream B h false true n = U B h' n - U B h n -
      (C B h 1 ⬝ᵥ (inverseCoeffInt (G B h') n *ᵥ A B h (-1)) -
        C B h 1 ⬝ᵥ (inverseCoeffInt (G B h) n *ᵥ A B h (-1))) -
      (C B h' (n + 1) ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h (-1)) -
        C B h (n + 1) ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h (-1))) := by
  rw [Q_eq_T_sub (by omega), Q_eq_T_sub (by omega)]
  have hA := A_eq_of_period hb he (show (-1 : ℤ) < n by omega)
  have hG := G_eq_of_period hb he hn
  have hC := C_eq_of_period hb he (show (1 : ℤ) ≤ n by omega)
  rw [hA]
  let f (i : ℤ) := C B h i ⬝ᵥ (inverseCoeffInt (G B h) (n - i + 1) *ᵥ A B h (-1))
  let f' (i : ℤ) := C B h' i ⬝ᵥ (inverseCoeffInt (G B h') (n - i + 1) *ᵥ A B h (-1))
  have hdiff := sum_change_at_endpoints f f' (show (1 : ℤ) < n + 1 by omega)
    (fun i hi h0 h1 => by
      rw [Finset.mem_Icc] at hi
      dsimp only [f, f']
      rw [C_eq_of_period hb he (by omega), inverseCoeffInt_congr_of_period hb he (by omega)])
  simp only [f, f', show n - 1 + 1 = n by omega, show n - (n + 1) + 1 = 0 by omega,
    inverseCoeffInt_zero, hC, hG] at hdiff
  have hT := T_period_response hb he
  linear_combination hT - hdiff

/-- The response of the preceding interior coefficient is entirely at its inverse corner. -/
theorem Z_prev_period_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ} (hn : 0 < n)
    (he : AgreeThrough (n * B.d) h h') :
    stream B h' true true (n - 1) - stream B h true true (n - 1) =
      C B h 0 ⬝ᵥ (inverseCoeffInt (G B h) n *ᵥ A B h (-1)) -
      C B h 0 ⬝ᵥ (inverseCoeffInt (G B h') n *ᵥ A B h (-1)) := by
  have hT : stream B h' false false (n - 1) = stream B h false false (n - 1) := by
    apply sub_eq_zero.mp
    rw [T_period_response hb (n := n - 1) (fun j hj => he j
      (hj.trans (mul_le_mul_of_nonneg_right (by omega) (by positivity))))]
    apply sub_eq_zero.mpr
    apply he
    rw [sub_mul, one_mul]
    have hh := hb.last
    omega
  have hP : stream B h' true false (n - 1) = stream B h true false (n - 1) := by
    rw [P_eq_T_sub (by omega), P_eq_T_sub (by omega), hT]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [C_eq_of_period hb he hn.le, A_eq_of_period hb he (by omega),
      inverseCoeffInt_congr_of_period hb he (by omega)]
  have hQ : stream B h' false true (n - 1) = stream B h false true (n - 1) := by
    rw [Q_eq_T_sub (by omega), Q_eq_T_sub (by omega), hT]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [C_eq_of_period hb he (by omega), A_eq_of_period hb he (by omega),
      inverseCoeffInt_congr_of_period hb he (by omega)]
  rw [Z_eq_P_add_Q_sub_T (by omega), Z_eq_P_add_Q_sub_T (by omega), hT, hP, hQ,
    C_eq_of_period hb he hn.le, A_eq_of_period hb he (show (-1 : ℤ) < n by omega)]
  simp only [show n - 1 + 1 = n by omega]
  ring

/-- The two direct terms and the two inverse-response terms giving the first difference
between the left and right reads, with no hypothesis on the end components. -/
theorem W_one_exact (h : ℤ → K) :
    stream B h true false 1 - stream B h false true 1 =
      (C B h 2 ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h (-1)) -
        C B h 0 ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h 1)) +
      (C B h 0 ⬝ᵥ (((G B h 0)⁻¹ * G B h 1 * (G B h 0)⁻¹) *ᵥ A B h 0) -
        C B h 1 ⬝ᵥ (((G B h 0)⁻¹ * G B h 1 * (G B h 0)⁻¹) *ᵥ A B h (-1))) := by
  have h01 : Finset.Icc (0 : ℤ) 1 = {0, 1} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h12 : Finset.Icc (1 : ℤ) (1 + 1) = {1, 2} := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [P_eq_T_sub (by omega), Q_eq_T_sub (by omega), h01, h12]
  norm_num [Finset.sum_pair, inverseCoeffInt, inverseCoeff_one, neg_mul,
    Matrix.neg_mulVec, dotProduct_neg]
  ring

section Connected

open SkewCoframeRigidity.RowCap

/-- There is no block break when every proper internal gap is at most the width. -/
def ConnectedCuts (B : Period (r + 1)) : Prop :=
  ∀ i : Fin r, B.cut i.succ ≤ B.cut i.castSucc + B.a

/-- The actual normalized flags of a connected repeated block. -/
def connectedFlags (hb : B.Valid) (hc : ConnectedCuts B) : Flags r where
  x i := B.cut i
  y i := (B.cut i : ℤ) - B.a
  x_strictMono := by
    intro i j hij
    change (B.cut i : ℤ) < (B.cut j : ℤ)
    exact_mod_cast hb.mono hij
  y_strictMono := by
    intro i j hij
    have hh := hb.mono hij
    dsimp
    omega
  y_zero := by simp [hb.first]
  diag_pos := by
    intro i
    have hp := hb.pos
    omega
  adjacent := by
    intro i
    have hh := hc i
    omega

/-- The repeated matrix of a single connected block is its physical cap denominator. -/
theorem G_zero_eq_connected_matrix (hb : B.Valid) (hc : ConnectedCuts B) :
    G B completeFrac 0 = componentMatrix (connectedFlags hb hc) := by
  ext i j
  simp only [componentMatrix_apply, connectedFlags]
  change completeFrac (0 * B.d + B.a + B.cut i - B.cut j) =
    completeFrac ((B.cut i : ℤ) - (B.cut j - B.a))
  congr 1
  ring

/-- For one block, the actual left constant is exactly the native cap response in `eq:base`. -/
theorem P_zero_eq_connected_cap (hb : B.Valid) (hc : ConnectedCuts B) :
    stream B completeFrac true false 0 =
      completeFrac B.a - (connectedFlags hb hc).ratio B.a := by
  rw [P_zero, C_zero hb (fun _ h => completeFrac_of_neg h) completeFrac_zero,
    G_zero_eq_connected_matrix hb hc, cap_ratio_eq_inverse_mulVec, single_dotProduct, one_mul]
  have hA : A B completeFrac 0 = fun i => completeFrac ((B.a : ℤ) + (connectedFlags hb hc).x i) := by
    funext i
    simp [A, connectedFlags]
  rw [hA]

end Connected

section Reflection

/-- Reverse the cuts and read them from the opposite end at equal width. -/
def reflectedPeriod (B : Period (r + 1)) : Period (r + 1) where
  d := B.d
  a := B.a
  cut i := B.d - B.cut i.rev

private theorem cut_le_period (hb : B.Valid) (i : Fin (r + 1)) : B.cut i ≤ B.d := by
  have h := cut_upper hb i
  omega

theorem reflectedPeriod_valid (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d) :
    (reflectedPeriod B).Valid where
  pos := hb.pos
  mono := by
    intro i j hij
    have hh := hb.mono (Fin.rev_lt_rev.mpr hij)
    have hi := cut_le_period hb i.rev
    have hj := cut_le_period hb j.rev
    change B.d - B.cut i.rev < B.d - B.cut j.rev
    omega
  first := by
    simp [reflectedPeriod, Fin.rev_zero]
    omega
  last := by
    have ha := cut_le_period hb 0
    simp only [reflectedPeriod, Fin.rev_last, hb.first] at ha ⊢
    omega

theorem connectedCuts_reflected (hb : B.Valid) (hc : ConnectedCuts B) :
    ConnectedCuts (reflectedPeriod B) := by
  intro i
  have hh := hc i.rev
  have h1 := cut_le_period hb i.rev.succ
  have h2 := cut_le_period hb i.rev.castSucc
  change B.d - B.cut i.succ.rev ≤ B.d - B.cut i.castSucc.rev + B.a
  rw [Fin.rev_succ, Fin.rev_castSucc]
  omega

/-- The repeated matrix in the opposite reading is the reversed transpose, with all
indices (including negative ones and physical units) unchanged. -/
theorem G_reflected (hb : B.Valid) (h : ℤ → K) (n : ℤ) :
    G (reflectedPeriod B) h n = (G B h n)ᵀ.submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  change h (n * B.d + B.a + ((B.d - B.cut i.rev : ℕ) : ℤ) -
      ((B.d - B.cut j.rev : ℕ) : ℤ)) = h (n * B.d + B.a + B.cut j.rev - B.cut i.rev)
  rw [Nat.cast_sub (cut_le_period hb _), Nat.cast_sub (cut_le_period hb _)]
  congr 1
  ring

/-- The reflected forcing column is literally the reversed facing row one degree later. -/
theorem A_reflected (hb : B.Valid) (h : ℤ → K) (n : ℤ) (i : Fin (r + 1)) :
    A (reflectedPeriod B) h n i = C B h (n + 1) i.rev := by
  change h (n * B.d + B.a + ((B.d - B.cut i.rev : ℕ) : ℤ)) =
    h ((n + 1) * B.d + B.a - B.cut i.rev)
  rw [Nat.cast_sub (cut_le_period hb _)]
  congr 1
  ring

/-- At equal ends the right constant is the left constant of the reversed read. -/
theorem Q_zero_eq_reflected_P (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d)
    {h : ℤ → K} (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1) :
    stream B h false true 0 = stream (reflectedPeriod B) h true false 0 := by
  have hr := reflectedPeriod_valid hb he
  rw [Q_zero, P_zero, A_neg_one hb hh h0, ite_eq_left he, C_zero hr hh h0, single_dotProduct, one_mul,
    G_reflected hb h 0, Matrix.inv_submatrix_equiv, ← Matrix.transpose_nonsing_inv]
  change h B.a - (C B h 1 ⬝ᵥ ((G B h 0)⁻¹ *ᵥ Pi.single (Fin.last r) 1)) =
    h B.a - (((G B h 0)⁻¹)ᵀ.submatrix Fin.revPerm Fin.revPerm *ᵥ A (reflectedPeriod B) h 0) 0
  congr 1
  have hv : (G B h 0)⁻¹ *ᵥ Pi.single (Fin.last r) 1 =
      fun i => (G B h 0)⁻¹ i (Fin.last r) := by
    funext i
    exact dotProduct_single_one _ _
  rw [hv]
  simp only [Matrix.mulVec_apply_eq_sum, dotProduct]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun i => ?_)
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Fin.revPerm_apply,
    Fin.rev_zero, A_reflected hb h, zero_add, Fin.rev_rev]
  ring

/-- A connected period and its different opposite read have genuinely different base caps. -/
theorem connected_W_zero_ne (hb : B.Valid) (hc : ConnectedCuts B)
    (he : B.cut (Fin.last r) + B.a = B.d)
    (hneq : ¬ (connectedFlags hb hc).SameFlags
      (connectedFlags (reflectedPeriod_valid hb he) (connectedCuts_reflected hb hc))) :
    stream B completeFrac true false 0 - stream B completeFrac false true 0 ≠ 0 := by
  rw [Q_zero_eq_reflected_P hb he (fun _ h => completeFrac_of_neg h) completeFrac_zero,
    P_zero_eq_connected_cap hb hc,
    P_zero_eq_connected_cap (reflectedPeriod_valid hb he) (connectedCuts_reflected hb hc)]
  intro hh
  apply hneq
  apply SkewCoframeRigidity.RowCap.Flags.ratio_injective _ _ (c := (B.a : ℤ))
  · exact_mod_cast hb.pos
  · have hsub := sub_eq_zero.mp hh
    change completeFrac B.a - (connectedFlags hb hc).ratio B.a =
      completeFrac B.a - (connectedFlags (reflectedPeriod_valid hb he)
        (connectedCuts_reflected hb hc)).ratio B.a at hsub
    exact sub_right_inj.mp hsub

end Reflection

section Blocks

open SkewCoframeRigidity.RowCap

/-- Every increasing cut restriction of the degree-zero board is nonsingular. -/
theorem G_zero_submatrix_det_ne_zero (hb : B.Valid) {s : ℕ}
    (e : Fin s → Fin (r + 1)) (he : StrictMono e) :
    ((G B completeFrac 0).submatrix e e).det ≠ 0 := by
  let x (i : Fin s) : ℤ := B.cut (e i)
  let y (i : Fin s) : ℤ := B.cut (e i) - (B.a : ℤ)
  have hm : (G B completeFrac 0).submatrix e e =
      (board x y).map toFrac := by
    ext i j
    change completeFrac (0 * B.d + B.a + B.cut (e i) - B.cut (e j)) =
      completeFrac (x i - y j)
    congr 1
    dsimp [x, y]
    ring
  rw [hm]
  change (toFrac.mapMatrix (board x y)).det ≠ 0
  rw [← toFrac.map_det, toFrac_ne_zero]
  apply board_det_ne_zero
  · intro i j hij
    change (B.cut (e i) : ℤ) < (B.cut (e j) : ℤ)
    exact_mod_cast hb.mono (he hij)
  · intro i j hij
    have h := hb.mono (he hij)
    dsimp [y]
    omega
  · intro i
    dsimp [x, y]
    omega

/-- The physical repeated matrix is nonsingular without a connectivity assumption. -/
theorem G_zero_det_ne_zero (hb : B.Valid) : (G B completeFrac 0).det ≠ 0 := by
  simpa only [Matrix.submatrix_id_id] using
    G_zero_submatrix_det_ne_zero hb id (fun _ _ h => h)

/-- A large cut gap makes the upper-right block of the actual repeated matrix zero. -/
theorem G_zero_split {p q : ℕ} (hb : B.Valid)
    (e : Fin p ⊕ Fin q ≃ Fin (r + 1))
    (hgap : ∀ i j, B.cut (e (.inl i)) + B.a < B.cut (e (.inr j))) :
    (G B completeFrac 0).submatrix e e = Matrix.fromBlocks
      ((G B completeFrac 0).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
      0
      ((G B completeFrac 0).submatrix (e ∘ Sum.inr) (e ∘ Sum.inl))
      ((G B completeFrac 0).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> try rfl
  apply completeFrac_of_neg
  have h := hgap i j
  omega

/-- Inverting across a large cut gap preserves the zero upper-right block and
restricts on both diagonal blocks to their actual inverses. -/
theorem inverse_G_zero_split {p q : ℕ} (hb : B.Valid)
    (e : Fin p ⊕ Fin q ≃ Fin (r + 1))
    (hl : StrictMono (e ∘ Sum.inl)) (hr : StrictMono (e ∘ Sum.inr))
    (hgap : ∀ i j, B.cut (e (.inl i)) + B.a < B.cut (e (.inr j))) :
    ((G B completeFrac 0)⁻¹).submatrix e e = Matrix.fromBlocks
      (((G B completeFrac 0).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))⁻¹)
      0
      (-(((G B completeFrac 0).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹ *
        ((G B completeFrac 0).submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)) *
        ((G B completeFrac 0).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))⁻¹))
      (((G B completeFrac 0).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))⁻¹) := by
  let M := G B completeFrac 0
  let A := M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  let C := M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  let D := M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  letI : Invertible A := Matrix.invertibleOfIsUnitDet _
    (isUnit_iff_ne_zero.mpr (G_zero_submatrix_det_ne_zero hb _ hl))
  letI : Invertible D := Matrix.invertibleOfIsUnitDet _
    (isUnit_iff_ne_zero.mpr (G_zero_submatrix_det_ne_zero hb _ hr))
  letI : Invertible (Matrix.fromBlocks A 0 C D) := Matrix.fromBlocksZero₁₂Invertible A C D
  change M⁻¹.submatrix e e = Matrix.fromBlocks A⁻¹ 0 (-(D⁻¹ * C * A⁻¹)) D⁻¹
  rw [← Matrix.inv_submatrix_equiv, G_zero_split hb e hgap]
  rw [← Matrix.invOf_eq_nonsing_inv (Matrix.fromBlocks A 0 C D),
    Matrix.invOf_fromBlocks_zero₁₂_eq, Matrix.invOf_eq_nonsing_inv A,
    Matrix.invOf_eq_nonsing_inv D]

/-- The initial interval of cuts has a connected physical component when its
internal gaps are at most the width. -/
def initialComponent (hb : B.Valid) {s : ℕ}
    (e : Fin (s + 1) → Fin (r + 1)) (he : StrictMono e) (h0 : e 0 = 0)
    (hc : ∀ i : Fin s, B.cut (e i.succ) ≤ B.cut (e i.castSucc) + B.a) : Flags s where
  x i := B.cut (e i)
  y i := (B.cut (e i) : ℤ) - B.a
  x_strictMono := by
    intro i j h
    change (B.cut (e i) : ℤ) < (B.cut (e j) : ℤ)
    exact_mod_cast hb.mono (he h)
  y_strictMono := by
    intro i j h
    have hh := hb.mono (he h)
    dsimp
    omega
  y_zero := by simp [h0, hb.first]
  diag_pos := by
    intro i
    have hh := hb.pos
    omega
  adjacent := by
    intro i
    have hh := hc i
    omega

/-- The first inverse row on a split board has only its actual component
entries; its last supported coefficient is the nonzero component corner. -/
theorem initial_component_inverse_row {s q : ℕ} (hb : B.Valid)
    (e : Fin (s + 1) ⊕ Fin q ≃ Fin (r + 1))
    (hl : StrictMono (e ∘ Sum.inl)) (hr : StrictMono (e ∘ Sum.inr))
    (h0 : e (.inl 0) = 0)
    (hgap : ∀ i j, B.cut (e (.inl i)) + B.a < B.cut (e (.inr j)))
    (hc : ∀ i : Fin s, B.cut (e (.inl i.succ)) ≤ B.cut (e (.inl i.castSucc)) + B.a) :
    let J := initialComponent hb (e ∘ Sum.inl) hl h0 hc
    (∀ i, (G B completeFrac 0)⁻¹ 0 (e (.inl i)) = (componentMatrix J)⁻¹ 0 i) ∧
      (∀ i, (G B completeFrac 0)⁻¹ 0 (e (.inr i)) = 0) := by
  let J := initialComponent hb (e ∘ Sum.inl) hl h0 hc
  have hM : (G B completeFrac 0).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = componentMatrix J := by
    apply Matrix.ext
    intro i j
    rw [componentMatrix_apply]
    change completeFrac (0 * B.d + B.a + B.cut (e (.inl i)) - B.cut (e (.inl j))) =
      completeFrac ((B.cut (e (.inl i)) : ℤ) - (B.cut (e (.inl j)) - B.a))
    congr 1
    ring
  have hi := inverse_G_zero_split hb e hl hr hgap
  rw [hM] at hi
  constructor
  · intro i
    have hh := congrFun (congrFun hi (Sum.inl 0)) (Sum.inl i)
    simpa only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, h0] using hh
  · intro i
    have hh := congrFun (congrFun hi (Sum.inl 0)) (Sum.inr i)
    simpa only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, h0] using hh

/-- The left base component identity for a split board (`eq:base`). -/
theorem P_zero_eq_initial_cap {s q : ℕ} (hb : B.Valid)
    (e : Fin (s + 1) ⊕ Fin q ≃ Fin (r + 1))
    (hl : StrictMono (e ∘ Sum.inl)) (hr : StrictMono (e ∘ Sum.inr))
    (h0 : e (.inl 0) = 0)
    (hgap : ∀ i j, B.cut (e (.inl i)) + B.a < B.cut (e (.inr j)))
    (hc : ∀ i : Fin s, B.cut (e (.inl i.succ)) ≤ B.cut (e (.inl i.castSucc)) + B.a) :
    stream B completeFrac true false 0 =
      completeFrac B.a - (initialComponent hb (e ∘ Sum.inl) hl h0 hc).ratio B.a := by
  rw [P_zero, C_zero hb (fun _ h => completeFrac_of_neg h) completeFrac_zero,
    single_dotProduct, one_mul, cap_ratio_eq_inverse_mulVec]
  congr 1
  have hi := initial_component_inverse_row hb e hl hr h0 hgap hc
  unfold Matrix.mulVec dotProduct
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [hi.1, hi.2, zero_mul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp [A, initialComponent]

/-- In the physical alphabet, an initial connected component provides both a
supported inverse row and the nonzero slope at its final cut. -/
theorem initial_component_slope {s q : ℕ} (hb : B.Valid)
    (e : Fin (s + 1) ⊕ Fin q ≃ Fin (r + 1))
    (hl : StrictMono (e ∘ Sum.inl)) (hr : StrictMono (e ∘ Sum.inr))
    (h0 : e (.inl 0) = 0)
    (hgap : ∀ i j, B.cut (e (.inl i)) + B.a < B.cut (e (.inr j)))
    (hc : ∀ i : Fin s, B.cut (e (.inl i.succ)) ≤ B.cut (e (.inl i.castSucc)) + B.a) :
    let u := C B completeFrac 0 ᵥ* (G B completeFrac 0)⁻¹
    let top := e (.inl (Fin.last s))
    (∀ i, top < i → u i = 0) ∧ u top ≠ 0 := by
  have hv := initial_component_inverse_row hb e hl hr h0 hgap hc
  dsimp
  rw [C_zero hb (fun _ h => completeFrac_of_neg h) completeFrac_zero, Matrix.single_one_vecMul]
  constructor
  · intro i hi
    rcases e.surjective i with ⟨j, rfl⟩
    cases j with
    | inl j =>
      have hle := hl.monotone (Fin.le_last j)
      exact (not_lt_of_ge hle hi).elim
    | inr j =>
      exact hv.2 j
  · rw [Matrix.row_apply, hv.1]
    exact component_corner_ne_zero _

/-- At unequal endpoints the fixed interior diagonal is the nonzero physical
cap complement of the first connected component. -/
theorem Z_zero_ne_unequal {s q : ℕ} (hb : B.Valid)
    (hends : B.cut (Fin.last r) + B.a < B.d)
    (e : Fin (s + 1) ⊕ Fin q ≃ Fin (r + 1))
    (hl : StrictMono (e ∘ Sum.inl)) (hr : StrictMono (e ∘ Sum.inr))
    (h0 : e (.inl 0) = 0)
    (hgap : ∀ i j, B.cut (e (.inl i)) + B.a < B.cut (e (.inr j)))
    (hc : ∀ i : Fin s, B.cut (e (.inl i.succ)) ≤ B.cut (e (.inl i.castSucc)) + B.a) :
    stream B completeFrac true true 0 ≠ 0 := by
  have hv : A B completeFrac (-1) = 0 := by
    rw [A_neg_one hb (fun _ h => completeFrac_of_neg h) completeFrac_zero, ite_eq_right hends.ne]
  rw [stream_ignore_zero_forcing hv true (by omega), P_zero_eq_initial_cap hb e hl hr h0 hgap hc]
  exact cap_complement_ne_zero _ (by exact_mod_cast hb.pos)

/-- The first connected component of a valid board exists even when there is
no separating gap, in which case it consists of the entire board. -/
theorem exists_initial_component (hb : B.Valid) :
    ∃ s q : ℕ, ∃ e : Fin (s + 1) ⊕ Fin q ≃ Fin (r + 1),
      StrictMono (e ∘ Sum.inl) ∧ StrictMono (e ∘ Sum.inr) ∧ e (.inl 0) = 0 ∧
        (∀ i j, B.cut (e (.inl i)) + B.a < B.cut (e (.inr j))) ∧
        ∀ i : Fin s, B.cut (e (.inl i.succ)) ≤ B.cut (e (.inl i.castSucc)) + B.a := by
  classical
  let breakAt (k : ℕ) : Prop := r ≤ k ∨ ∃ hk : k < r,
    B.cut (Fin.castSucc ⟨k, hk⟩) + B.a < B.cut (Fin.succ ⟨k, hk⟩)
  have hex : ∃ k, breakAt k := ⟨r, Or.inl le_rfl⟩
  let s := Nat.find hex
  have hsr : s ≤ r := Nat.find_min' hex (Or.inl le_rfl)
  let e : Fin (s + 1) ⊕ Fin (r - s) ≃ Fin (r + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  have heL (i : Fin (s + 1)) : (e (.inl i)).val = i.val := by
    simp [e, finSumFinEquiv_apply_left]
  have heR (i : Fin (r - s)) : (e (.inr i)).val = s + 1 + i.val := by
    simp [e, finSumFinEquiv_apply_right]
  refine ⟨s, r - s, e, ?_, ?_, Fin.ext (heL 0), ?_, ?_⟩
  · intro i j hij
    change (e (.inl i)).val < (e (.inl j)).val
    rwa [heL, heL]
  · intro i j hij
    change (e (.inr i)).val < (e (.inr j)).val
    rw [heR, heR]
    exact Nat.add_lt_add_left hij _
  · intro i j
    have hlt : s < r := by have := j.isLt; omega
    have hbreak : breakAt s := Nat.find_spec hex
    obtain hN | ⟨hs, hgap⟩ := hbreak
    · omega
    · have hi : e (.inl i) ≤ (⟨s, by omega⟩ : Fin (r + 1)) := by
        change (e (.inl i)).val ≤ s
        rw [heL]
        have := i.isLt
        omega
      have hj : (⟨s + 1, by omega⟩ : Fin (r + 1)) ≤ e (.inr j) := by
        change s + 1 ≤ (e (.inr j)).val
        rw [heR]
        omega
      exact (Nat.add_le_add_right (hb.mono.monotone hi) _).trans_lt
        (hgap.trans_le (hb.mono.monotone hj))
  · intro i
    have hi : i.val < r := i.isLt.trans_le hsr
    have hsuc : e (.inl i.succ) = Fin.succ ⟨i.val, hi⟩ := Fin.ext (heL i.succ)
    have hcast : e (.inl i.castSucc) = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext (heL i.castSucc)
    apply le_of_not_gt
    intro h
    rw [hsuc, hcast] at h
    exact Nat.find_min hex i.isLt (Or.inr ⟨hi, h⟩)

/-- An unequal end always supplies the nonzero diagonal needed by the
two-stream determinant selector. -/
theorem unequal_Z_zero_ne (hb : B.Valid) (hends : B.cut (Fin.last r) + B.a < B.d) :
    stream B completeFrac true true 0 ≠ 0 := by
  obtain ⟨s, q, e, hl, hr, h0, hgap, hc⟩ := exists_initial_component hb
  exact Z_zero_ne_unequal hb hends e hl hr h0 hgap hc

/-- The actual initial component always supplies the nonzero one-sided slope. -/
theorem exists_initial_slope (hb : B.Valid) :
    ∃ i₀ : Fin (r + 1),
      (∀ i, i₀ < i → (C B completeFrac 0 ᵥ* (G B completeFrac 0)⁻¹) i = 0) ∧
        (C B completeFrac 0 ᵥ* (G B completeFrac 0)⁻¹) i₀ ≠ 0 := by
  obtain ⟨s, q, e, hl, hr, h0, hgap, hc⟩ := exists_initial_component hb
  exact ⟨e (.inl (Fin.last s)), initial_component_slope hb e hl hr h0 hgap hc⟩

/-- The span bound follows from the actual cut gap (`eq:span-gap`). -/
theorem span_gap (hb : B.Valid) (i j : Fin (r + 1)) (hg : B.cut i + B.a < B.cut j) :
    B.a + B.cut i + (B.d - B.cut j) < B.d := by
  have hh := cut_le_period hb j
  omega

/-- The physical forcing contraction has exactly one coefficient at its last supported cut. -/
theorem forcing_corner_slope (hb : B.Valid) (n : ℤ) (i₀ : Fin (r + 1))
    (u : Fin (r + 1) → K) (hu : ∀ i, i₀ < i → u i = 0) {h h' : ℤ → K}
    (he : AgreeThrough (n * B.d + B.a + B.cut i₀ - 1) h h') :
    (u ⬝ᵥ A B h' n) - (u ⬝ᵥ A B h n) =
      u i₀ * (h' (n * B.d + B.a + B.cut i₀) - h (n * B.d + B.a + B.cut i₀)) := by
  rw [← dotProduct_sub]
  unfold dotProduct
  rw [Fintype.sum_eq_single i₀]
  · rfl
  · intro i hi
    by_cases hit : i₀ < i
    · simp [hu i hit]
    · have hlt := hb.mono (lt_of_le_of_ne (le_of_not_gt hit) hi)
      change u i * (h' (n * B.d + B.a + B.cut i) - h (n * B.d + B.a + B.cut i)) = 0
      rw [he _ (by omega), sub_self, mul_zero]

/-- In the double corner term only the extreme pair of supported cuts can carry the
largest physical index, with multiplier the product of the two inverse corners. -/
theorem repeated_corner_slope (hb : B.Valid) (n : ℤ) (i₀ j₀ : Fin (r + 1))
    (u v : Fin (r + 1) → K) (hu : ∀ i, i₀ < i → u i = 0)
    (hv : ∀ j, j < j₀ → v j = 0) {h h' : ℤ → K}
    (he : AgreeThrough (n * B.d + B.a + B.cut i₀ - B.cut j₀ - 1) h h') :
    u ⬝ᵥ (G B h' n *ᵥ v) - u ⬝ᵥ (G B h n *ᵥ v) =
      u i₀ * v j₀ *
      (h' (n * B.d + B.a + B.cut i₀ - B.cut j₀) -
        h (n * B.d + B.a + B.cut i₀ - B.cut j₀)) := by
  rw [← dotProduct_sub, ← Matrix.sub_mulVec]
  have hnz (i j : Fin (r + 1)) (hi : i ≤ i₀) (hj : j₀ ≤ j)
      (hne : i ≠ i₀ ∨ j ≠ j₀) : (G B h' n - G B h n) i j = 0 := by
    have hi' := hb.mono.monotone hi
    have hj' := hb.mono.monotone hj
    have hle : n * B.d + B.a + B.cut i - B.cut j ≤
        n * B.d + B.a + B.cut i₀ - B.cut j₀ - 1 := by
      rcases hne with hne | hne
      · have ht := hb.mono (lt_of_le_of_ne hi hne)
        omega
      · have ht := hb.mono (lt_of_le_of_ne hj (Ne.symm hne))
        omega
    change h' _ - h _ = 0
    rw [he _ hle, sub_self]
  simp only [Matrix.mulVec_apply_eq_sum, dotProduct]
  rw [Fintype.sum_eq_single i₀]
  · rw [Fintype.sum_eq_single j₀]
    · change u i₀ * ((h' _ - h _) * v j₀) = _
      ring
    · intro j hj
      by_cases hjt : j < j₀
      · rw [hv j hjt, mul_zero]
      · rw [hnz _ _ le_rfl (le_of_not_gt hjt) (Or.inr hj), zero_mul]
  · intro i hi
    by_cases hit : i₀ < i
    · rw [hu i hit, zero_mul]
    · suffices he' : (∑ j, (G B h' n - G B h n) i j * v j) = 0 by rw [he', mul_zero]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hjt : j < j₀
      · rw [hv j hjt, mul_zero]
      · rw [hnz _ _ (le_of_not_gt hit) (le_of_not_gt hjt) (Or.inl hi), zero_mul]

end Blocks

section Translated

private theorem inverseCoeffInt_sub_period (hb : B.Valid) {h h' : ℤ → K} {n : ℤ}
    (hn : 0 < n) (he : AgreeThrough (n * B.d) h h') :
    inverseCoeffInt (G B h') n - inverseCoeffInt (G B h) n =
      -(G B h 0)⁻¹ * (G B h' n - G B h n) * (G B h 0)⁻¹ := by
  have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.le
  have h := inverseCoeff_sub_first (g := G B h) (g' := G B h') n.toNat (by omega)
    (fun k hk => G_eq_of_period hb he (by omega))
  simpa only [inverseCoeffInt, show ¬ n < 0 by omega, ite_false, hcast] using h

private theorem inverse_contraction_change (hb : B.Valid) {h h' : ℤ → K} {n : ℤ}
    (hn : 0 < n) (he : AgreeThrough (n * B.d) h h') (u v : Fin (r + 1) → K) :
    let M := (G B h 0)⁻¹
    u ⬝ᵥ (inverseCoeffInt (G B h') n *ᵥ v) -
      u ⬝ᵥ (inverseCoeffInt (G B h) n *ᵥ v) =
      -((u ᵥ* M) ⬝ᵥ ((G B h' n - G B h n) *ᵥ (M *ᵥ v))) := by
  dsimp
  calc
    _ = u ⬝ᵥ ((inverseCoeffInt (G B h') n - inverseCoeffInt (G B h) n) *ᵥ v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    _ = _ := by
      rw [inverseCoeffInt_sub_period hb hn he]
      simp only [Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec]

/-- The exact three linear forms in the translated increments of `A₀`, `G₀`,
and the scalar entry determine the first-row response in `eq:translate`. -/
theorem P_affine_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ}
    (hn : 0 < n) (he : AgreeThrough (n * B.d) h h') :
    let M := (G B h 0)⁻¹
    stream B h' true false n - stream B h true false n =
      (U B h' n - U B h n) -
      ((C B h 0 ᵥ* M) ⬝ᵥ (A B h' n - A B h n)) +
      ((C B h 0 ᵥ* M) ⬝ᵥ ((G B h' n - G B h n) *ᵥ (M *ᵥ A B h 0))) := by
  dsimp
  rw [P_period_response hb hn he, inverse_contraction_change hb hn he]
  have hforce : C B h 0 ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h' n) -
      C B h 0 ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h n) =
      (C B h 0 ᵥ* (G B h 0)⁻¹) ⬝ᵥ (A B h' n - A B h n) := by
    simp only [dotProduct_mulVec, dotProduct_sub]
  rw [hforce]
  ring

/-- The exact right-row counterpart of `P_affine_response`; no transposed
matrix has to be substituted into the stream coefficient. -/
theorem Q_affine_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ}
    (hn : 0 < n) (he : AgreeThrough (n * B.d) h h') :
    let M := (G B h 0)⁻¹
    stream B h' false true n - stream B h false true n =
      (U B h' n - U B h n) -
      ((C B h' (n + 1) - C B h (n + 1)) ⬝ᵥ (M *ᵥ A B h (-1))) +
      ((C B h 1 ᵥ* M) ⬝ᵥ ((G B h' n - G B h n) *ᵥ (M *ᵥ A B h (-1)))) := by
  dsimp
  rw [Q_period_response hb hn he, inverse_contraction_change hb hn he]
  simp only [sub_dotProduct]
  ring

/-- When the `Z` coefficient is read one place earlier, the translated
increment is the exact bilinear corner response. -/
theorem Z_prev_affine_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ}
    (hn : 0 < n) (he : AgreeThrough (n * B.d) h h') :
    let M := (G B h 0)⁻¹
    stream B h' true true (n - 1) - stream B h true true (n - 1) =
      ((C B h 0 ᵥ* M) ⬝ᵥ ((G B h' n - G B h n) *ᵥ (M *ᵥ A B h (-1)))) := by
  dsimp
  rw [Z_prev_period_response hb hn he]
  calc
    _ = -(C B h 0 ⬝ᵥ (inverseCoeffInt (G B h') n *ᵥ A B h (-1)) -
        C B h 0 ⬝ᵥ (inverseCoeffInt (G B h) n *ᵥ A B h (-1))) := by ring
    _ = _ := by rw [inverse_contraction_change hb hn he, neg_neg]

end Translated

section EqualEnds

/-- At equal ends the only entries at the right period boundary are the same
physical generator in the facing forcing row and column. -/
theorem equal_ends_forcing_boundary (hb : B.Valid) {h : ℤ → K} (n : ℤ)
    (he : B.cut (Fin.last r) + B.a = B.d) :
    A B h n (Fin.last r) = h ((n + 1) * B.d) ∧
      C B h (n + 1) 0 = h ((n + 1) * B.d) := by
  constructor
  · unfold A
    congr 1
    rw [add_mul, one_mul]
    omega
  · unfold C
    rw [hb.first, add_sub_cancel_right]

omit [Field K] in
private theorem lap_end_agree {h h' : ℤ → K} {n : ℤ} (hb : B.Valid)
    (he : AgreeThrough ((n + 1) * B.d - 1) h h') :
    AgreeThrough (n * B.d) h h' := by
  intro i hi
  apply he
  rw [add_mul, one_mul]
  have hh := hb.last
  have hp := hb.pos
  omega

omit [Field K] in
private theorem G_eq_below_lap_end (hb : B.Valid) {h h' : ℤ → K} {n : ℤ}
    (he : AgreeThrough ((n + 1) * B.d - 1) h h') : G B h' n = G B h n := by
  apply Matrix.ext
  intro i j
  apply he
  have hp := hb.pos
  have hh := G_period_bound hb n i j
  omega

/-- The endpoint coefficient of `Pₙ` is exactly the negative inverse corner.
This identity is an exact finite difference, so it also proves affinity there. -/
theorem P_lap_end_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ} (hn : 0 < n)
    (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1)
    (heq : B.cut (Fin.last r) + B.a = B.d)
    (he : AgreeThrough ((n + 1) * B.d - 1) h h') :
    stream B h' true false n - stream B h true false n =
      -(G B h 0)⁻¹ 0 (Fin.last r) * (h' ((n + 1) * B.d) - h ((n + 1) * B.d)) := by
  have hu : U B h' n = U B h n := by
    apply he
    rw [add_mul, one_mul]
    have hx := hb.last
    have hp := hb.pos
    have hcut := cut_lower hb (Fin.last r)
    omega
  have hforce := forcing_corner_slope (K := K) hb n (Fin.last r)
    (C B h 0 ᵥ* (G B h 0)⁻¹) (fun i hi => False.elim (not_lt_of_ge (Fin.le_last i) hi))
    (h := h) (h' := h') (by
      have hs : n * (B.d : ℤ) + B.a + B.cut (Fin.last r) = (n + 1) * B.d := by
        rw [add_mul, one_mul]
        omega
      rwa [hs])
  have hindex : n * (B.d : ℤ) + B.a + B.cut (Fin.last r) = (n + 1) * B.d := by
    rw [add_mul, one_mul]
    omega
  rw [hindex] at hforce
  rw [P_affine_response hb hn (lap_end_agree hb he), hu, sub_self,
    G_eq_below_lap_end hb he, sub_self, Matrix.zero_mulVec, dotProduct_zero, add_zero,
    zero_sub]
  rw [dotProduct_sub, hforce, C_zero hb hh h0, Matrix.single_one_vecMul, Matrix.row_apply, neg_mul]

/-- The endpoint coefficient of `Qₙ` is the same negative inverse corner. -/
theorem Q_lap_end_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ} (hn : 0 < n)
    (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1)
    (heq : B.cut (Fin.last r) + B.a = B.d)
    (he : AgreeThrough ((n + 1) * B.d - 1) h h') :
    stream B h' false true n - stream B h false true n =
      -(G B h 0)⁻¹ 0 (Fin.last r) * (h' ((n + 1) * B.d) - h ((n + 1) * B.d)) := by
  have hu : U B h' n = U B h n := by
    apply he
    rw [add_mul, one_mul]
    have hx := hb.last
    have hp := hb.pos
    have hcut := cut_lower hb (Fin.last r)
    omega
  have hC : C B h' (n + 1) - C B h (n + 1) =
      Pi.single 0 (h' ((n + 1) * B.d) - h ((n + 1) * B.d)) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp only [Pi.sub_apply, Pi.single_eq_same,
        (equal_ends_forcing_boundary (h := h') hb n heq).2,
        (equal_ends_forcing_boundary (h := h) hb n heq).2]
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hi]
      have hh' := hb.mono (Fin.pos_iff_ne_zero.mpr hi)
      rw [hb.first] at hh'
      change h' ((n + 1) * (B.d : ℤ) + B.a - B.cut i) -
        h ((n + 1) * (B.d : ℤ) + B.a - B.cut i) = 0
      rw [he _ (by omega), sub_self]
  rw [Q_affine_response hb hn (lap_end_agree hb he), hu, sub_self,
    G_eq_below_lap_end hb he, sub_self, Matrix.zero_mulVec, dotProduct_zero, add_zero,
    zero_sub, hC, single_dotProduct, A_neg_one hb hh h0, ite_eq_left heq]
  have hd :
      ((G B h 0)⁻¹ *ᵥ Pi.single (Fin.last r) (1 : K)) 0 = (G B h 0)⁻¹ 0 (Fin.last r) :=
    dotProduct_single_one _ _
  rw [hd]
  ring

/-- The degree-`n` difference of the two end readings has no response at the
right period endpoint. -/
theorem W_lap_end_unchanged (hb : B.Valid) {h h' : ℤ → K} {n : ℤ} (hn : 0 < n)
    (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1)
    (heq : B.cut (Fin.last r) + B.a = B.d)
    (he : AgreeThrough ((n + 1) * B.d - 1) h h') :
    stream B h' true false n - stream B h' false true n =
      stream B h true false n - stream B h false true n := by
  linear_combination (P_lap_end_response hb hn hh h0 heq he -
    Q_lap_end_response hb hn hh h0 heq he)

end EqualEnds

section Leading

private theorem G_sub_vecMul_zero (hb : B.Valid) (n : ℤ) (i₀ : Fin (r + 1))
    (u : Fin (r + 1) → K) (hu : ∀ i, i₀ < i → u i = 0)
    {h h' : ℤ → K} (he : AgreeThrough (n * B.d + B.cut i₀) h h') :
    u ᵥ* (G B h' n - G B h n) = 0 := by
  funext j
  unfold Matrix.vecMul dotProduct
  change (∑ i, u i * ((G B h' n - G B h n) i j)) = 0
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i₀ < i
  · rw [hu i hi, zero_mul]
  · have hle := hb.mono.monotone (le_of_not_gt hi)
    have hmin := cut_lower hb j
    change u i * (h' (n * B.d + B.a + B.cut i - B.cut j) -
      h (n * B.d + B.a + B.cut i - B.cut j)) = 0
    rw [he _ (by omega), sub_self, mul_zero]

private theorem G_sub_mulVec_zero (hb : B.Valid) (n : ℤ) (j₀ : Fin (r + 1))
    (v : Fin (r + 1) → K) (hv : ∀ j, j < j₀ → v j = 0)
    {h h' : ℤ → K} (he : AgreeThrough ((n + 1) * B.d - B.cut j₀) h h') :
    (G B h' n - G B h n) *ᵥ v = 0 := by
  funext i
  unfold Matrix.mulVec dotProduct
  change (∑ j, ((G B h' n - G B h n) i j) * v j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j < j₀
  · rw [hv j hj, mul_zero]
  · have hle := hb.mono.monotone (le_of_not_gt hj)
    have hmax := cut_upper hb i
    change (h' (n * B.d + B.a + B.cut i - B.cut j) -
      h (n * B.d + B.a + B.cut i - B.cut j)) * v j = 0
    rw [he _ (by rw [add_mul, one_mul]; omega), sub_self, zero_mul]

/-- The largest supported index in `Pₙ` occurs with the signed first-block corner.
The same result applies to `Zₙ` in the two-stream case. -/
theorem P_leading_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ} (hn : 0 < n)
    (i₀ : Fin (r + 1))
    (hs : ∀ i, i₀ < i → (C B h 0 ᵥ* (G B h 0)⁻¹) i = 0)
    (he : AgreeThrough (n * B.d + B.a + B.cut i₀ - 1) h h') :
    stream B h' true false n - stream B h true false n =
      -(C B h 0 ᵥ* (G B h 0)⁻¹) i₀ *
        (h' (n * B.d + B.a + B.cut i₀) - h (n * B.d + B.a + B.cut i₀)) := by
  have ha := hb.pos
  have hi := cut_lower hb i₀
  have hbase : AgreeThrough (n * B.d) h h' := fun j hj => he j (by omega)
  have hu : U B h' n = U B h n := he _ (by omega)
  have hG := G_sub_vecMul_zero hb n i₀ _ hs (fun j hj => he j (by omega))
  rw [P_affine_response hb hn hbase, hu, sub_self, dotProduct_mulVec, hG, zero_dotProduct,
    add_zero, zero_sub, dotProduct_sub, forcing_corner_slope hb n i₀ _ hs he, neg_mul]

/-- The largest supported index in `Qₙ` occurs with the signed last-block corner. -/
theorem Q_leading_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ} (hn : 0 < n)
    (j₀ : Fin (r + 1))
    (hs : ∀ j, j < j₀ → ((G B h 0)⁻¹ *ᵥ A B h (-1)) j = 0)
    (he : AgreeThrough ((n + 1) * B.d + B.a - B.cut j₀ - 1) h h') :
    stream B h' false true n - stream B h false true n =
      -((G B h 0)⁻¹ *ᵥ A B h (-1)) j₀ *
        (h' ((n + 1) * B.d + B.a - B.cut j₀) - h ((n + 1) * B.d + B.a - B.cut j₀)) := by
  have ha := hb.pos
  have hj := cut_upper hb j₀
  have hbase : AgreeThrough (n * B.d) h h' := fun j hj' => he j (by rw [add_mul, one_mul]; omega)
  have hu : U B h' n = U B h n := he _ (by rw [add_mul, one_mul]; omega)
  have hG := G_sub_mulVec_zero hb n j₀ _ hs (fun j hj' => he j (by omega))
  have hC : ((C B h' (n + 1) - C B h (n + 1)) ⬝ᵥ ((G B h 0)⁻¹ *ᵥ A B h (-1))) =
      (h' ((n + 1) * B.d + B.a - B.cut j₀) - h ((n + 1) * B.d + B.a - B.cut j₀)) *
        ((G B h 0)⁻¹ *ᵥ A B h (-1)) j₀ := by
    unfold dotProduct
    apply Fintype.sum_eq_single j₀
    intro j hne
    by_cases hjt : j < j₀
    · rw [hs j hjt, mul_zero]
    · have hlt := hb.mono (lt_of_le_of_ne (le_of_not_gt hjt) (Ne.symm hne))
      change (h' ((n + 1) * B.d + B.a - B.cut j) -
        h ((n + 1) * B.d + B.a - B.cut j)) * _ = 0
      rw [he _ (by omega), sub_self, zero_mul]
  rw [Q_affine_response hb hn hbase, hu, sub_self, hG, dotProduct_zero, add_zero, zero_sub, hC]
  ring

private theorem inverseCoeff_next_corner
    {g g' : ℤ → Matrix (Fin (r + 1)) (Fin (r + 1)) K}
    (n : ℕ) (hn : 0 < n) (he : ∀ k : ℕ, k < n → g' k = g k)
    (u v : Fin (r + 1) → K)
    (hL : (u ᵥ* (g 0)⁻¹) ᵥ* (g' (n : ℤ) - g n) = 0)
    (hR : (g' (n : ℤ) - g n) *ᵥ ((g 0)⁻¹ *ᵥ v) = 0) :
    u ⬝ᵥ (inverseCoeff g' (n + 1) *ᵥ v) - u ⬝ᵥ (inverseCoeff g (n + 1) *ᵥ v) =
      -((u ᵥ* (g 0)⁻¹) ⬝ᵥ ((g' (n + 1 : ℕ) - g (n + 1 : ℕ)) *ᵥ ((g 0)⁻¹ *ᵥ v))) := by
  have h0 : g' 0 = g 0 := he 0 hn
  have hDv (k : ℕ) (hk : k ≤ n) : inverseCoeff g' k *ᵥ v = inverseCoeff g k *ᵥ v := by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · apply sub_eq_zero.mp
      rw [← Matrix.sub_mulVec, inverseCoeff_sub_first _ hn he]
      simp only [← Matrix.mulVec_mulVec, hR, Matrix.mulVec_zero]
    · rw [inverseCoeff_congr k (fun q hq => he q (hq.trans_lt hlt))]
  let p := u ᵥ* (g 0)⁻¹
  let F (b : ℤ → Matrix (Fin (r + 1)) (Fin (r + 1)) K) (j : Fin (n + 1)) :=
    p ⬝ᵥ (b (j.val + 1 : ℕ) *ᵥ (inverseCoeff b (n - j.val) *ᵥ v))
  have hsum (b : ℤ → Matrix (Fin (r + 1)) (Fin (r + 1)) K) (hb : b 0 = g 0) :
      u ⬝ᵥ (inverseCoeff b (n + 1) *ᵥ v) = -(∑ j, F b j) := by
    rw [inverseCoeff_succ, hb, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
    simp only [F, p, Matrix.neg_mulVec, dotProduct_neg, Matrix.sum_mulVec, dotProduct_sum,
      ← Matrix.mulVec_mulVec]
  rw [hsum g' h0, hsum g rfl]
  have hdiff : (∑ j, F g' j) - ∑ j, F g j =
      p ⬝ᵥ ((g' (n + 1 : ℕ) - g (n + 1 : ℕ)) *ᵥ ((g 0)⁻¹ *ᵥ v)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single (Fin.last n)]
    · simp only [F, Fin.val_last, Nat.sub_self, inverseCoeff_zero, h0,
        Matrix.sub_mulVec, dotProduct_sub]
    · intro j hj
      have hlt : j < Fin.last n := lt_of_le_of_ne (Fin.le_last j) hj
      unfold F
      rw [hDv (n - j.val) (Nat.sub_le _ _), ← dotProduct_sub, ← Matrix.sub_mulVec]
      rcases eq_or_lt_of_le (show j.val + 1 ≤ n by omega) with eq | lt
      · rw [eq, dotProduct_mulVec]
        change ((u ᵥ* (g 0)⁻¹) ᵥ* (g' (n : ℤ) - g n)) ⬝ᵥ _ = 0
        rw [hL, zero_dotProduct]
      · rw [he _ lt, sub_self, Matrix.zero_mulVec, dotProduct_zero]
  linear_combination -hdiff

/-- The part of `Zₙ` above both one-sided leading indices is precisely
the double inverse corner from `eq:high-term`. The earlier repeated block
`Gₙ` may vary there but both end contractions annihilate that variation. -/
theorem Z_high_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ} (hn : 0 < n)
    (i₀ j₀ : Fin (r + 1))
    (hL : ∀ i, i₀ < i → (C B h 0 ᵥ* (G B h 0)⁻¹) i = 0)
    (hR : ∀ j, j < j₀ → ((G B h 0)⁻¹ *ᵥ A B h (-1)) j = 0)
    (heL : AgreeThrough (n * B.d + B.a + B.cut i₀) h h')
    (heR : AgreeThrough ((n + 1) * B.d + B.a - B.cut j₀) h h') :
    stream B h' true true n - stream B h true true n =
      ((C B h 0 ᵥ* (G B h 0)⁻¹) ⬝ᵥ
        ((G B h' (n + 1) - G B h (n + 1)) *ᵥ ((G B h 0)⁻¹ *ᵥ A B h (-1)))) := by
  have ha := hb.pos
  have hbase : AgreeThrough (n * B.d) h h' := fun j hj => heL j (by omega)
  have hT : stream B h' false false n = stream B h false false n := by
    apply sub_eq_zero.mp
    rw [T_index_response hb hbase, heL _ (by omega), sub_self]
  have hP : stream B h' true false n = stream B h true false n := by
    apply sub_eq_zero.mp
    rw [P_leading_response hb hn i₀ hL (fun j hj => heL j (by omega)),
      heL _ le_rfl, sub_self, mul_zero]
  have hQ : stream B h' false true n = stream B h false true n := by
    apply sub_eq_zero.mp
    rw [Q_leading_response hb hn j₀ hR (fun j hj => heR j (by omega)),
      heR _ le_rfl, sub_self, mul_zero]
  have hcorner :=
    inverseCoeff_next_corner (g := G B h) (g' := G B h') n.toNat (by omega)
      (fun k hk => G_eq_of_period hb hbase (by omega)) (C B h 0) (A B h (-1))
      (by simpa only [Int.toNat_of_nonneg hn.le] using
        G_sub_vecMul_zero hb n i₀ _ hL (fun j hj => heL j (by omega)))
      (by simpa only [Int.toNat_of_nonneg hn.le] using
        G_sub_mulVec_zero hb n j₀ _ hR (fun j hj => heR j (by omega)))
  have hncast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.le
  have hnext : (n + 1).toNat = n.toNat + 1 := by omega
  simp only [Nat.cast_add, Nat.cast_one, hncast] at hcorner
  rw [Z_eq_P_add_Q_sub_T (by omega), Z_eq_P_add_Q_sub_T (by omega), hT, hP, hQ,
    C_eq_of_period hb hbase hn.le, A_eq_of_period hb hbase (by omega : (-1 : ℤ) < n)]
  simp only [inverseCoeffInt, show ¬ n + 1 < 0 by omega, ite_false, hnext]
  linear_combination -hcorner

/-- The last supported pair alone gives the highest affine slope in `Zₙ`. -/
theorem Z_leading_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ} (hn : 0 < n)
    (i₀ j₀ : Fin (r + 1))
    (hL : ∀ i, i₀ < i → (C B h 0 ᵥ* (G B h 0)⁻¹) i = 0)
    (hR : ∀ j, j < j₀ → ((G B h 0)⁻¹ *ᵥ A B h (-1)) j = 0)
    (he : AgreeThrough ((n + 1) * B.d + B.a + B.cut i₀ - B.cut j₀ - 1) h h') :
    let j := (n + 1) * (B.d : ℤ) + B.a + B.cut i₀ - B.cut j₀
    stream B h' true true n - stream B h true true n =
      (C B h 0 ᵥ* (G B h 0)⁻¹) i₀ * ((G B h 0)⁻¹ *ᵥ A B h (-1)) j₀ *
        (h' j - h j) := by
  have hi := cut_lower hb i₀
  have hj := cut_upper hb j₀
  have ha := hb.pos
  dsimp
  rw [Z_high_response hb hn i₀ j₀ hL hR
    (fun j hj' => he j (by rw [add_mul, one_mul]; omega))
    (fun j hj' => he j (by omega))]
  have hd := repeated_corner_slope hb (n + 1) i₀ j₀ _ _ hL hR he
  rw [← dotProduct_sub, ← Matrix.sub_mulVec] at hd
  exact hd

end Leading

section ReflectedQuadratic

/-- The interior cut indices in the origin at the first proper grid cut. -/
def interiorCutSet (B : Period (r + 1)) : Finset ℤ :=
  Finset.univ.image fun i => (B.cut i : ℤ) - B.a

/-- The two leading inverse contractions in `eq:quadratic` combine to the
explicit signed quadratic on the actual interior cut set. -/
theorem native_reflected_quadratic (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d)
    (h : ℤ → K) :
    (Pi.single 0 (1 : K)) ⬝ᵥ (G B h 1 *ᵥ A B h 0) -
        C B h 1 ⬝ᵥ (G B h 1 *ᵥ Pi.single (Fin.last r) (1 : K)) =
      reflectedQuadratic (interiorCutSet B) B.a ((B.d : ℤ) - 2 * B.a) h := by
  have hI : interiorCutSet B ⊆ Finset.Icc 0 ((B.d : ℤ) - 2 * B.a) := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    rw [Finset.mem_Icc]
    have hx := cut_lower hb i
    have hy := cut_upper hb i
    omega
  have hinj : Function.Injective (fun i : Fin (r + 1) => (B.cut i : ℤ) - B.a) := by
    intro i j hi
    change (B.cut i : ℤ) - B.a = (B.cut j : ℤ) - B.a at hi
    apply hb.mono.injective
    omega
  rw [reflectedQuadratic_eq_contractions _ _ _ _ hI, interiorCutSet,
    Finset.sum_image (fun _ _ _ _ e => hinj e),
    Finset.sum_image (fun _ _ _ _ e => hinj e),
    single_dotProduct, one_mul, Matrix.mulVec_single_one]
  unfold Matrix.mulVec dotProduct
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [G, A, Matrix.of_apply, one_mul, zero_mul, zero_add, hb.first]
    congr 1 <;> congr 1 <;> ring
  · apply Finset.sum_congr rfl
    intro i _
    simp only [G, C, Matrix.col_apply, Matrix.of_apply, one_mul]
    have hlast : (B.cut (Fin.last r) : ℤ) = (B.d : ℤ) - B.a := by omega
    rw [hlast]
    congr 1 <;> congr 1 <;> ring

end ReflectedQuadratic

section OrderedStreams

omit [Field K] in
private theorem selected_read_agree {τ : Type*} (raw : τ → ℤ) (hraw : Function.Injective raw)
    (h : ℤ → K) (x y : τ → K) (i : τ) (hxy : ∀ j, raw j < raw i → y j = x j) :
    AgreeThrough (raw i - 1) (Function.extend raw x h) (Function.extend raw y h) := by
  intro u hu
  by_cases hm : ∃ j, raw j = u
  · obtain ⟨j, rfl⟩ := hm
    rw [hraw.extend_apply, hraw.extend_apply]
    exact hxy j (by omega)
  · rw [Function.extend_apply' _ _ _ hm, Function.extend_apply' _ _ _ hm]

/-- Exact finite independence of the two left-forcing-free streams, with all
unselected variables taken as coefficients. A selection in increasing physical
order can take arbitrary positive degrees of either stream. -/
theorem two_stream_polynomial_independence {τ : Type*} [Fintype τ] [Infinite K] (hb : B.Valid)
    (h : ℤ → K) (head : Fin (r + 1))
    (hs : ∀ i, head < i → (C B h 0 ᵥ* (G B h 0)⁻¹) i = 0)
    (hcorner : (C B h 0 ᵥ* (G B h 0)⁻¹) head ≠ 0)
    (degree : τ → ℤ) (hd : ∀ i, 0 < degree i) (isLeft : τ → Bool)
    (hord : Function.Injective (fun i => degree i * (B.d : ℤ) + B.a +
      if isLeft i then (B.cut head : ℤ) else 0)) :
    let raw := fun i => degree i * (B.d : ℤ) + B.a +
      if isLeft i then (B.cut head : ℤ) else 0
    AlgebraicIndependent K (fun i =>
      streamFrom B (selectedAlphabet raw h) ((G B h 0)⁻¹.map MvPolynomial.C)
        (isLeft i) false (degree i)) := by
  let raw := fun i => degree i * (B.d : ℤ) + B.a +
    if isLeft i then (B.cut head : ℤ) else 0
  change AlgebraicIndependent K (fun i =>
    streamFrom B (selectedAlphabet raw h) ((G B h 0)⁻¹.map MvPolynomial.C)
      (isLeft i) false (degree i))
  have hraw (i : τ) : (B.d : ℤ) < raw i := by
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ degree i by have := hd i; omega)
      (show (0 : ℤ) ≤ B.d by positivity)
    rw [one_mul] at h1
    have ha := hb.pos
    dsimp [raw]
    split <;> omega
  have hg : G B (selectedAlphabet raw h) 0 = (G B h 0).map MvPolynomial.C := by
    apply Matrix.ext
    intro i j
    apply selectedAlphabet_of_notMem
    rintro ⟨k, hk⟩
    have hgi := G_period_bound hb 0 i j
    have hp := hraw k
    simp only [zero_mul, zero_add, one_mul] at hgi hk
    omega
  apply algebraicIndependent_of_surjective_eval
  have hread (x : τ → K) (i : τ) :
      MvPolynomial.eval x (streamFrom B (selectedAlphabet raw h)
        ((G B h 0)⁻¹.map MvPolynomial.C) (isLeft i) false (degree i)) =
      stream B (Function.extend raw x h) (isLeft i) false (degree i) := by
    rw [polynomial_stream_evaluation B _ _ hg, eval_selectedAlphabet hord]
  simp_rw [hread]
  let slope (i : τ) := if isLeft i then -(C B h 0 ᵥ* (G B h 0)⁻¹) head else 1
  refine surjective_of_distinct_indices raw hord _ (fun _ => slope) (fun _ i => ?_) ?_
  · dsimp [slope]
    split
    · exact neg_ne_zero.mpr hcorner
    · exact one_ne_zero
  · intro x y i hxy
    have he := selected_read_agree raw hord h x y i hxy
    have hb₀ : AgreeThrough (B.d : ℤ) h (Function.extend raw x h) := by
      intro j hj
      apply Function.extend_apply'
      rintro ⟨k, hk⟩
      have := hraw k
      omega
    have hG : G B (Function.extend raw x h) 0 = G B h 0 := by
      apply Matrix.ext
      intro i j
      apply hb₀
      have hh := G_period_bound hb 0 i j
      simp only [zero_mul, zero_add, one_mul] at hh ⊢
      omega
    have hC : C B (Function.extend raw x h) 0 = C B h 0 := by
      funext j
      apply hb₀
      have hh := C_index_le hb 0 j
      simp only [zero_mul, zero_add] at hh ⊢
      omega
    cases hh : isLeft i with
    | false =>
      have herr : AgreeThrough (degree i * B.d) (Function.extend raw x h)
          (Function.extend raw y h) := by
        intro j hj
        apply he
        have hp := hb.pos
        dsimp [raw]
        simp only [hh]
        omega
      have hT := T_index_response hb herr
      have hindex : degree i * (B.d : ℤ) + B.a = raw i := by simp [raw, hh]
      rw [hindex, hord.extend_apply, hord.extend_apply] at hT
      simpa [hh, slope] using hT
    | true =>
      have hindex : degree i * (B.d : ℤ) + B.a + B.cut head = raw i := by simp [raw, hh]
      have hP := P_leading_response hb (hd i) head (fun j hj => by rw [hC, hG]; exact hs j hj)
        (show AgreeThrough (degree i * (B.d : ℤ) + B.a + B.cut head - 1) _ _ by rw [hindex]; exact he)
      rw [hindex, hC, hG, hord.extend_apply, hord.extend_apply] at hP
      simpa [hh, slope] using hP

/-- The leading index from the native response table `lem:four-leading`. -/
def leadingIndex (B : Period (r + 1)) (left right : Fin (r + 1)) (n : ℤ)
    (corner forcing : Bool) : ℤ :=
  n * B.d + B.a + (if corner then (B.cut left : ℤ) else 0) +
    if forcing then (B.d : ℤ) - B.cut right else 0

/-- The leading slope from the native response table `lem:four-leading`. -/
def leadingSlope (x y : K) (corner forcing : Bool) : K :=
  (if corner then -x else 1) * (if forcing then -y else 1)

/-- The exact four-stream affine-leading table in the single physical alphabet. -/
theorem four_stream_leading_response (hb : B.Valid) {h h' : ℤ → K} {n : ℤ}
    (hn : 0 < n) (left right : Fin (r + 1))
    (hL : ∀ i, left < i → (C B h 0 ᵥ* (G B h 0)⁻¹) i = 0)
    (hR : ∀ j, j < right → ((G B h 0)⁻¹ *ᵥ A B h (-1)) j = 0)
    (corner forcing : Bool)
    (he : AgreeThrough (leadingIndex B left right n corner forcing - 1) h h') :
    stream B h' corner forcing n - stream B h corner forcing n =
      leadingSlope ((C B h 0 ᵥ* (G B h 0)⁻¹) left)
        (((G B h 0)⁻¹ *ᵥ A B h (-1)) right) corner forcing *
      (h' (leadingIndex B left right n corner forcing) -
        h (leadingIndex B left right n corner forcing)) := by
  cases corner <;> cases forcing <;>
    simp only [leadingIndex, leadingSlope, ite_true,
      ite_eq_right (show ¬ (false : Bool) = true by decide), add_zero, one_mul, mul_one,
      neg_mul_neg] at he ⊢
  · have hp := hb.pos
    simpa only [one_mul] using T_index_response hb (n := n) (fun i hi => he i (by omega))
  · have hi : n * (B.d : ℤ) + B.a + (B.d - (B.cut right : ℤ)) =
        (n + 1) * B.d + B.a - B.cut right := by ring
    rw [hi] at he ⊢
    exact Q_leading_response hb hn right hR he
  · exact P_leading_response hb hn left hL he
  · have hi : n * (B.d : ℤ) + B.a + B.cut left + (B.d - (B.cut right : ℤ)) =
        (n + 1) * B.d + B.a + B.cut left - B.cut right := by ring
    rw [hi] at he ⊢
    exact Z_leading_response hb hn left right hL hR he

/-- Any finite collection with distinct leading indices can be prescribed,
without changing the signed alphabet through the base period. -/
theorem four_stream_surjective {τ : Type*} [Fintype τ] (hb : B.Valid)
    (h : ℤ → K) (left right : Fin (r + 1))
    (hL : ∀ i, left < i → (C B h 0 ᵥ* (G B h 0)⁻¹) i = 0)
    (hR : ∀ j, j < right → ((G B h 0)⁻¹ *ᵥ A B h (-1)) j = 0)
    (hLn : (C B h 0 ᵥ* (G B h 0)⁻¹) left ≠ 0)
    (hRn : ((G B h 0)⁻¹ *ᵥ A B h (-1)) right ≠ 0)
    (degree : τ → ℤ) (hd : ∀ i, 0 < degree i) (corner forcing : τ → Bool)
    (hord : Function.Injective (fun i => leadingIndex B left right (degree i) (corner i) (forcing i))) :
    ∀ y : τ → K, ∃ g : ℤ → K, AgreeThrough B.d h g ∧
      ∀ i, stream B g (corner i) (forcing i) (degree i) = y i := by
  let raw := fun i => leadingIndex B left right (degree i) (corner i) (forcing i)
  have hraw (i : τ) : (B.d : ℤ) < raw i := by
    have hp := hb.pos
    have hr := cut_upper hb right
    have hm := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ degree i by have := hd i; omega)
      (show (0 : ℤ) ≤ B.d by positivity)
    rw [one_mul] at hm
    dsimp [raw, leadingIndex]
    split <;> split <;> omega
  have hbase (x : τ → K) : AgreeThrough B.d h (Function.extend raw x h) := by
    intro j hj
    apply Function.extend_apply'
    rintro ⟨k, hk⟩
    have := hraw k
    omega
  let slope (i : τ) := leadingSlope ((C B h 0 ᵥ* (G B h 0)⁻¹) left)
    (((G B h 0)⁻¹ *ᵥ A B h (-1)) right) (corner i) (forcing i)
  have hs : Function.Surjective (fun x : τ → K => fun i =>
      stream B (Function.extend raw x h) (corner i) (forcing i) (degree i)) := by
    refine surjective_of_distinct_indices raw hord _ (fun _ => slope) (fun _ i => ?_) ?_
    · dsimp [slope, leadingSlope]
      apply mul_ne_zero
      · split
        · exact neg_ne_zero.mpr hLn
        · exact one_ne_zero
      · split
        · exact neg_ne_zero.mpr hRn
        · exact one_ne_zero
    · intro x y i hxy
      have hG := G_eq_of_period hb (n := 1) (k := 0) (by simpa only [one_mul] using hbase x) (by norm_num)
      have hC := C_eq_of_period hb (n := 1) (k := 0) (by simpa only [one_mul] using hbase x) (by norm_num)
      have hA := A_eq_of_period hb (n := 1) (k := -1) (by simpa only [one_mul] using hbase x) (by norm_num)
      have hresp := four_stream_leading_response hb (hd i) left right
        (fun j hj => by rw [hG, hC]; exact hL j hj)
        (fun j hj => by rw [hG, hA]; exact hR j hj)
        (corner i) (forcing i) (selected_read_agree raw hord h x y i hxy)
      change _ = leadingSlope _ _ (corner i) (forcing i) *
        (Function.extend raw y h (raw i) - Function.extend raw x h (raw i)) at hresp
      rw [hG, hC, hA, hord.extend_apply, hord.extend_apply] at hresp
      exact hresp
  intro y
  obtain ⟨x, hx⟩ := hs y
  exact ⟨Function.extend raw x h, hbase x, congrFun hx⟩

/-- Simultaneous independence of a finite selection of four-stream coefficients
with distinct leading physical indices. In `lem:four-leading`, `eq:span-gap`
places all these indices in their respective periods; unequal spans make the
four leads within the period distinct. -/
theorem four_stream_polynomial_independence {τ : Type*} [Fintype τ] [Infinite K] (hb : B.Valid)
    (h : ℤ → K) (left right : Fin (r + 1))
    (hL : ∀ i, left < i → (C B h 0 ᵥ* (G B h 0)⁻¹) i = 0)
    (hR : ∀ j, j < right → ((G B h 0)⁻¹ *ᵥ A B h (-1)) j = 0)
    (hLn : (C B h 0 ᵥ* (G B h 0)⁻¹) left ≠ 0)
    (hRn : ((G B h 0)⁻¹ *ᵥ A B h (-1)) right ≠ 0)
    (degree : τ → ℤ) (hd : ∀ i, 0 < degree i)
    (corner forcing : τ → Bool)
    (hord : Function.Injective (fun i => leadingIndex B left right (degree i) (corner i) (forcing i))) :
    let raw := fun i => leadingIndex B left right (degree i) (corner i) (forcing i)
    AlgebraicIndependent K (fun i =>
      streamFrom B (selectedAlphabet raw h) ((G B h 0)⁻¹.map MvPolynomial.C)
        (corner i) (forcing i) (degree i)) := by
  let raw := fun i => leadingIndex B left right (degree i) (corner i) (forcing i)
  change AlgebraicIndependent K (fun i =>
    streamFrom B (selectedAlphabet raw h) ((G B h 0)⁻¹.map MvPolynomial.C)
      (corner i) (forcing i) (degree i))
  have hraw (i : τ) : (B.d : ℤ) < raw i := by
    have hp := hb.pos
    have hr := cut_upper hb right
    have hm := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ degree i by have := hd i; omega)
      (show (0 : ℤ) ≤ B.d by positivity)
    rw [one_mul] at hm
    dsimp [raw, leadingIndex]
    split <;> split <;> omega
  have hg : G B (selectedAlphabet raw h) 0 = (G B h 0).map MvPolynomial.C := by
    apply Matrix.ext
    intro i j
    apply selectedAlphabet_of_notMem
    rintro ⟨k, hk⟩
    have hgi := G_period_bound hb 0 i j
    have hp := hraw k
    simp only [zero_mul, zero_add, one_mul] at hgi hk
    omega
  apply algebraicIndependent_of_surjective_eval
  have hread (x : τ → K) (i : τ) :
      MvPolynomial.eval x (streamFrom B (selectedAlphabet raw h)
        ((G B h 0)⁻¹.map MvPolynomial.C) (corner i) (forcing i) (degree i)) =
      stream B (Function.extend raw x h) (corner i) (forcing i) (degree i) := by
    rw [polynomial_stream_evaluation B _ _ hg, eval_selectedAlphabet hord]
  simp_rw [hread]
  let slope (i : τ) := leadingSlope ((C B h 0 ᵥ* (G B h 0)⁻¹) left)
    (((G B h 0)⁻¹ *ᵥ A B h (-1)) right) (corner i) (forcing i)
  refine surjective_of_distinct_indices raw hord _ (fun _ => slope) (fun _ i => ?_) ?_
  · dsimp [slope, leadingSlope]
    apply mul_ne_zero
    · split
      · exact neg_ne_zero.mpr hLn
      · exact one_ne_zero
    · split
      · exact neg_ne_zero.mpr hRn
      · exact one_ne_zero
  · intro x y i hxy
    have hbase : AgreeThrough (B.d : ℤ) h (Function.extend raw x h) := by
      intro j hj
      apply Function.extend_apply'
      rintro ⟨k, hk⟩
      have := hraw k
      omega
    have hG : G B (Function.extend raw x h) 0 = G B h 0 := by
      apply Matrix.ext
      intro i j
      apply hbase
      have hh := G_period_bound hb 0 i j
      simp only [zero_mul, zero_add, one_mul] at hh ⊢
      omega
    have hC : C B (Function.extend raw x h) 0 = C B h 0 := by
      funext j
      apply hbase
      have hh := C_index_le hb 0 j
      simp only [zero_mul, zero_add] at hh ⊢
      omega
    have hA : A B (Function.extend raw x h) (-1) = A B h (-1) := by
      funext j
      apply hbase
      have hh := A_period_bound hb (-1) j
      simp only [neg_add_cancel, zero_mul] at hh
      omega
    have hresp := four_stream_leading_response hb (hd i) left right
      (fun j hj => by rw [hG, hC]; exact hL j hj)
      (fun j hj => by rw [hG, hA]; exact hR j hj)
      (corner i) (forcing i) (selected_read_agree raw hord h x y i hxy)
    change _ = leadingSlope _ _ (corner i) (forcing i) *
      (Function.extend raw y h (raw i) - Function.extend raw x h (raw i)) at hresp
    rw [hG, hC, hA, hord.extend_apply, hord.extend_apply] at hresp
    exact hresp

end OrderedStreams

end SkewRibbonThickening.BoundaryResponse
