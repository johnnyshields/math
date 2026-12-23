-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/Denominator.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/Denominator.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/Denominator.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.StairCongruence
import SkewRibbonPeriod.Coincident.Entry.StairResidue

/-!
# The normalization of the bordered band matrix is nonzero

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The common nonzero cap/proper factor has been
canceled."

The numerator of the clock trace of the bordered band matrix is divided by the end entry
`r A⁻¹ c` of the inverse of the band-staircase matrix `A`.  For interior blocks with a simple pole
and nonzero cap residues, this entry has pole order `L + 1` and leading residue
`κ_R κ_L (-y)^L ρ^{L-1} ≠ 0` (`hden_ne`), so it is nonzero.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix Finset PoleOrder

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {ε : K}
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem isRegAt_of_resAt_ne {x : K} (h : resAt (F := F) ε x ≠ 0) : IsRegAt (F := F) ε x := by
  by_contra hx
  apply h
  unfold resAt
  rw [dif_neg hx]

/-- **The end entry of the inverse of the band-staircase matrix is nonzero.** -/
theorem hden_ne (hε : Transcendental F ε) {L : ℕ} (hL : 0 < L) {M : ℕ → Matrix n n K}
    {j0 k0 : n} {y ρ : F} {U V : ℕ → n → F}
    (hMu : ∀ a ≤ L, IsUnit (M a).det)
    (hI : ∀ a, 0 < a → a < L → SimpleRankOne ε (M a) j0 k0 ρ (U a) (V a)) (hρ : ρ ≠ 0)
    (hy : y ≠ 0) {r c : n → K}
    (hκR : resAt (F := F) ε (ε * ∑ p, r p * (M L)⁻¹ p j0) ≠ 0)
    (hκL : resAt (F := F) ε (ε * ∑ q, (M 0)⁻¹ k0 q * c q) ≠ 0) :
    (stairEndRow L r *
      (stairMat L M (fun a b => rankOne j0 k0 (adjX (algebraMap F K y) (a - b))))⁻¹ *
        stairEndCol L c) () () ≠ 0 := by
  set x := adjX (algebraMap F K y) with hx
  set Sg := ∑ c' ∈ range L, x (L - c') * portTV (fun a => (M a)⁻¹ k0 j0) x 0 c' with hSg
  set S1 := ∑ p, r p * (M L)⁻¹ p j0 with hS1
  set S2 := ∑ q, (M 0)⁻¹ k0 q * c q with hS2
  have hP : Sg = -stairSigma M x j0 k0 0 L := by
    unfold stairSigma
    rw [neg_neg, hSg, range_eq_Ico]
  have hSigma := stairSigma_adjacent (M := M) (j0 := j0) (k0 := k0) (algebraMap F K y) hL
  rw [stairMat_inv L M _ hMu, stairEnds_apply]
  have hval : ∑ i : n, ∑ j : n, r i * stairInvBlock M (fun a b => rankOne j0 k0 (x (a - b))) L 0
      i j * c j = S1 * S2 * ((-algebraMap F K y) ^ (L - 0) *
        ∏ c' ∈ Ioc 0 (L - 1), (M c')⁻¹ k0 j0) := by
    simp only [stairInvBlock_last_zero M x j0 k0 hL, hSg.symm]
    rw [hP]
    have e : stairSigma M x j0 k0 0 L = (-algebraMap F K y) ^ (L - 0) *
        ∏ c' ∈ Ioc 0 (L - 1), (M c')⁻¹ k0 j0 := hSigma
    rw [e]
    simp only [Finset.mul_sum, Finset.sum_mul, hS1, hS2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hval]
  intro h0
  -- the scaled value is regular with nonzero residue
  have hR1 := isRegAt_of_resAt_ne hκR
  have hR2 := isRegAt_of_resAt_ne hκL
  obtain ⟨hP1, hP2⟩ := prod_port_residue hε hI (a := 1) (b := L - 1) (by omega) (by omega)
  have hIoc : Ioc 0 (L - 1) = Icc 1 (L - 1) := by
    ext c'; simp only [mem_Ioc, mem_Icc]; omega
  rw [hIoc] at h0
  have e : ε * (ε * S1) * 0 = 0 := by ring
  have key : ε ^ (L + 1) * (S1 * S2 * ((-algebraMap F K y) ^ (L - 0) *
      ∏ c' ∈ Icc 1 (L - 1), (M c')⁻¹ k0 j0)) =
      algebraMap F K ((-y) ^ L) * ((ε * S1) * (ε * S2) *
        (ε ^ (L - 1 + 1 - 1) * ∏ c' ∈ Icc 1 (L - 1), (M c')⁻¹ k0 j0)) := by
    rw [map_pow, map_neg, Nat.sub_zero, show L - 1 + 1 - 1 = L - 1 by omega]
    have : ε ^ (L + 1) = ε * ε * ε ^ (L - 1) := by
      rw [← pow_two, ← pow_add]; congr 1; omega
    rw [this]; ring
  have hreg : IsRegAt (F := F) ε ((ε * S1) * (ε * S2) *
      (ε ^ (L - 1 + 1 - 1) * ∏ c' ∈ Icc 1 (L - 1), (M c')⁻¹ k0 j0)) :=
    (hR1.mul hR2).mul hP1
  have hres : resAt (F := F) ε ((ε * S1) * (ε * S2) *
      (ε ^ (L - 1 + 1 - 1) * ∏ c' ∈ Icc 1 (L - 1), (M c')⁻¹ k0 j0)) =
      resAt ε (ε * S1) * resAt ε (ε * S2) * ρ ^ (L - 1 + 1 - 1) := by
    rw [resAt_mul hε (hR1.mul hR2) hP1, resAt_mul hε hR1 hR2, hP2]
  have hz : resAt (F := F) ε (algebraMap F K ((-y) ^ L) * ((ε * S1) * (ε * S2) *
      (ε ^ (L - 1 + 1 - 1) * ∏ c' ∈ Icc 1 (L - 1), (M c')⁻¹ k0 j0))) = 0 := by
    rw [← key, h0, mul_zero, resAt_zero hε]
  rw [resAt_mul hε (isRegAt_algebraMap _) hreg, resAt_algebraMap hε, hres] at hz
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hy)) (mul_ne_zero (mul_ne_zero hκR hκL)
    (pow_ne_zero _ hρ)) hz

end SkewRibbonPeriod
