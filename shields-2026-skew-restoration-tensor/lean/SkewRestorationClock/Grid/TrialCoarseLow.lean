/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TrialCoarseLow.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.LetterFreeSolve
import SkewRestorationClock.Grid.TrialLow

/-!
# The coarse input of the trial has low coefficients

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "All ratio coefficients through `m` belong to `ℚ(h_1, …, h_{S-1})`"
for the trial `U_{R ∘ E} · l(z^p)`.

The coarse input `l` solves the coarse system of `lem:extension`, whose coefficients are
`σ_i / σ_0`, `σ_i` the signal of the row strip at `i p + s`.  The signal of the row strip has low
coefficients through every degree below a cut `(j + 1) p ≤ S` (`diagSignal_lowCoeffs_row`), so the
coarse letters through `Q` are free of `h_S` when `(Q + 1) p ≤ S`.  If the coarse square (rows `X`,
columns `Y`, through `Q`) has trivial kernel, `l` is free of `h_S` through `Q`
(`lowCoeffs_coarse_input`), and `trial_lowCoeffs_of_coarse` gives `LowCoeffs S m` of the trial for
`m / p ≤ Q`.  The square is the named input.  A truncation at a height-one cut is the full
square of a coarse child, which is nonsingular for independent letters; a truncation inside a
child is not square, and there `l` can depend on later coarse letters, so `Q` has to reach the end
of the child, and a child ending at `t` with `(t + 1) p > S` is outside this lemma.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

variable {ω : MarkedInner} {p : ℕ}

theorem letterFree_X {S : ℕ+} {n : ℕ+} (hn : n ≠ S) :
    LetterFree S (algebraMap Lambda LambdaField (MvPolynomial.X n)) := by
  refine ⟨MvPolynomial.X n, 1, ?_, by simp, one_ne_zero, by simp⟩
  rw [MvPolynomial.vars_X]
  simpa [eq_comm] using hn

/-- The letters `h_j` with `j < S` are free of `h_S`. -/
theorem lowCoeffs_jtSeries {S : ℕ+} {m : ℕ} (hm : m < (S : ℕ)) : LowCoeffs S m jtSeries := by
  intro j hj
  simp only [jtSeries, coeff_mk, hh, hPos]
  by_cases h2 : 0 < j
  · simp only [Int.natCast_nonneg, Int.toNat_natCast, dif_pos h2, show ¬ ((j : ℤ) < 0) by omega,
      if_false]
    exact letterFree_X (n := ⟨j, h2⟩) (by intro h; have h' : j = (S : ℕ) := congrArg PNat.val h; omega)
  · simp only [Int.toNat_natCast, dif_neg h2, show ¬ ((j : ℤ) < 0) by omega, ite_false]
    simpa using (LetterFree.one : LetterFree S 1)

/-- **The signals of the row strip have low coefficients below a cut.** -/
theorem diagSignal_lowCoeffs_row (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {R : Diagram}
    (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {m j : ℕ} (hj : j < N) (hmj : m < (j + 1) * p)
    {S : ℕ+} (hS : (j + 1) * p ≤ (S : ℕ)) (lab : Label) :
    LowCoeffs S m (diagSignal (ω.compose R) lab) := by
  have h1 := diagU_lowCoeffs_row hω hp hf hR hspR hRrow hj hmj hS
  cases lab with
  | Y => exact h1
  | X => exact (lowCoeffs_jtSeries (by omega)).mul h1

/-- **The trial `U_{R ∘ E} · l(z^p)` has low coefficients through `m`, from the coarse system.**
`l` is the coarse input of a coarse layout: `l(0) = 1`, supported on the flags `Y` through some
`Q ≥ m / p` with `(Q + 1) p ≤ S`, with `H_c l` vanishing at the flags `X`, where `H_c` has the
coefficients `σ_i / σ_0` of the row strip's signal at `i p + s` (`s < p`).  The coarse square (rows
`X`, columns `Y`) through `Q` has trivial kernel.  Taking `Q` the end of the coarse child that
contains `m / p` makes this the full square of the child (`coarseNonsingular_of_injective`); this
needs the child to end before `S`, that is `(Q + 1) p ≤ S`. -/
theorem trial_lowCoeffs_of_coarse (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {m Q : ℕ} (hmQ : m / p ≤ Q) (hQN : Q < N)
    {S : ℕ+} (hS : (Q + 1) * p ≤ (S : ℕ)) {s : ℕ} (hs : s < p) {Hc l : LambdaField⟦X⟧}
    (hHc : ∀ i, coeff i Hc = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    {Y X : Finset ℕ} (hY : ∀ y ∈ Y, 1 ≤ y ∧ y ≤ Q) (hX : ∀ e ∈ X, e ≤ Q)
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j ≤ Q → j ∉ Y → coeff j l = 0)
    (hlX : ∀ e ∈ X, coeff e (Hc * l) = 0) (hns : CoarseNonsingular Hc Y X) :
    LowCoeffs S m (diagU (ω.compose R) * gridExpand p l) := by
  have hp0 : 0 < p := by omega
  have hsig := diagSignal_lowCoeffs_row hω hp hf hR hspR hRrow (m := Q * p + s) (j := Q)
    hQN (by nlinarith) hS (xPortLabel ω.case)
  have hlow : LowCoeffs S Q l := by
    refine lowCoeffs_coarse_input hY hX ?_ hl0 hlY hlX hns
    intro i hi
    rw [hHc i, div_eq_mul_inv]
    refine LetterFree.mul (hsig _ ?_) (hsig s ?_).inv
    · nlinarith [Nat.mul_le_mul_right p hi]
    · omega
  have hmN : m / p < N := by omega
  have hS' : (m / p + 1) * p ≤ (S : ℕ) :=
    le_trans (Nat.mul_le_mul_right p (by omega)) hS
  exact trial_lowCoeffs hω hp hf hR hspR hRrow hmN hS' (fun j hj => hlow j (by omega))

end SkewRestorationClock.Grid
