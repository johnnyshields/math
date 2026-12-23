-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Poles/WeakSignSpecialization.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Poles/WeakSignSpecialization.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Poles/WeakSignSpecialization.lean (dependency closure of the cell admission)
import SkewGluing.Irreducibility
import SkewRibbonPeriod.Poles.WeakSign

/-!
# Weak Jacobi--Trudi determinants as symmetric functions

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:weak-sign`).

The weak determinant `det(h_{X_i-Y_j})` is a nonzero element of the ring of symmetric functions,
and for any finite family of such determinants one specialization of the generators to negative
reals, `h₀ = 1`, realizes every sign `(-1)^{η(X,Y)}` at once with every determinant nonzero.

**Differs from the paper's route.**  See `SkewRibbonPeriod.Poles.WeakSign`.  The lexicographically
leading monomial itself is not formalized: every consumer (the shift signs, the pole signs, the
contact rigidity) needs only nonvanishing and the simultaneous signs at one specialization.

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial SkewGluing

/-- The specialization `h_j = -T^{B^j}` of the generators. -/
noncomputable def specGen (T : ℝ) (B : ℕ) : ℕ+ → ℝ := fun j => -(T ^ (B ^ (j : ℕ)))

theorem aeval_hh (T : ℝ) (B : ℕ) (z : ℤ) : aeval (specGen T B) (hh z) = hR T B z := by
  rcases lt_trichotomy z 0 with h | h | h
  · rw [hh_of_neg h, map_zero, hR_of_neg h]
  · subst h
    rw [hh_zero, map_one, hR_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ+, ((k : ℕ) : ℤ) = z := ⟨⟨z.toNat, by omega⟩, by simp; omega⟩
    rw [hh_pnat, aeval_X, hR_of_pos h]
    simp [specGen]

theorem aeval_jtMatrix_det (T : ℝ) (B : ℕ) {n : ℕ} (X Y : Fin n → ℤ) :
    aeval (specGen T B) (jtMatrix X Y).det = (wMat T B X Y).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [jtMatrix, wMat, aeval_hh]

/-- `lem:weak-sign`, nonvanishing: the weak determinant is a nonzero symmetric function. -/
theorem jtMatrix_det_ne_zero {n : ℕ} (X Y : Fin n → ℤ) (hX : StrictAnti X) (hY : StrictAnti Y)
    (hXY : ∀ i, Y i ≤ X i) : (jtMatrix X Y).det ≠ 0 := by
  intro h0
  obtain ⟨T₀, hT₀, h⟩ := weak_sign_real (n + 1) n (Nat.lt_succ_self n) X Y hX hY hXY
  have := (h T₀ le_rfl).1
  rw [← aeval_jtMatrix_det, h0, map_zero, abs_zero] at this
  linarith

/-- `lem:weak-sign`, simultaneity: for a finite family of weak determinants one specialization of
the generators to negative reals (with `h₀ = 1`) gives every determinant the sign
`(-1)^{η(X,Y)}`, and every determinant is nonzero. -/
theorem weak_sign_simultaneous {ι : Type*} [Finite ι] (n : ι → ℕ) (X Y : (k : ι) → Fin (n k) → ℤ)
    (hX : ∀ k, StrictAnti (X k)) (hY : ∀ k, StrictAnti (Y k)) (hXY : ∀ k i, Y k i ≤ X k i) :
    ∃ h : ℕ+ → ℝ, (∀ j, h j < 0) ∧ ∀ k, aeval h (jtMatrix (X k) (Y k)).det ≠ 0 ∧
      0 < (-1 : ℝ) ^ etaSum (X k) (Y k) * aeval h (jtMatrix (X k) (Y k)).det := by
  classical
  have := Fintype.ofFinite ι
  set B : ℕ := ∑ k, n k + 1 with hB
  have hnB : ∀ k, n k < B := fun k => by
    have := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  choose T₀ hT₀ hT using fun k => weak_sign_real B (n k) (hnB k) (X k) (Y k) (hX k) (hY k) (hXY k)
  set T : ℝ := ∑ k, |T₀ k| + 1 with hTdef
  have hTge : ∀ k, T₀ k ≤ T := fun k => by
    have := Finset.single_le_sum (f := fun k => |T₀ k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)
    have := le_abs_self (T₀ k)
    linarith
  have hT1 : 1 ≤ T := by
    have : 0 ≤ ∑ k, |T₀ k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨specGen T B, fun j => ?_, fun k => ?_⟩
  · simp only [specGen]
    have : 0 < T := by linarith
    have := pow_pos this (B ^ (j : ℕ))
    linarith
  · obtain ⟨h1, h2⟩ := hT k T (hTge k)
    rw [aeval_jtMatrix_det]
    refine ⟨fun h => ?_, h2⟩
    rw [h, abs_zero] at h1
    linarith

end SkewRibbonPeriod
