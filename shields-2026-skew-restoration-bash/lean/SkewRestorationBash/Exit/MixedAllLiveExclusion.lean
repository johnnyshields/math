/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedAllLiveDecomp
import SkewRestorationBash.Exit.MixedAllLiveGradientLink
import SkewRestorationBash.Exit.MixedGridData
import SkewRestorationBash.Exit.ConnectionBias
import SkewRestorationBash.MixedUnitGradient
import SkewRestorationBash.BalancedChangingPrimeBirthProof

/-!
# The exclusion clause of the all-live band decomposition from the unit exclusion

For the all-live mate, the exclusion of a change of the first row of `Z - Z'` at its greatest nonzero
index follows from the product birth of a changing prime at positive offsets and the single
statement `MixedAllLiveUnitExcluded`, the exclusion at offset `0`:

* `Z - Z'` has first row the cap log-gradient of the two actual caps of the mate
  (`mixed_all_live_gradient_link` with the first-row connection difference of the interior bands);
* the stride link is `connection_stride_of_bands` with the bands of the decomposition;
* the grid data of the mixed source is `balanced_grid_data_of_mixed_chart`, the source-grid
  substitute for `balanced_grid_data_of_chart`;
* the product birth is `balanced_changing_prime_birth_of_cap`, which needs no equal-rank
  hypothesis; and the offset-`0` case is `MixedAllLiveUnitExcluded`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The unit exclusion on the all-live shape.**  For the cap log-gradient `d` of the two actual caps
of the mate, with greatest nonzero index `0` (`d_0 = ±1` and `d_q = 0` for `q > 0`), no adjacent
private difference that is lower triangular has a nonzero diagonal entry.  The statement ranges over
the all-live charts and all mates of the same Schur function.  **Not proved.** -/
def MixedAllLiveUnitExcluded : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (_hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hM3 : 3 ≤ span χ.D)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
    MixedUnitExcluded χ.ω χ.D H hH hNH
      (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)

/-- **The exclusion clause of the all-live band decomposition, from the unit exclusion.**  For the
data `Z, Z', A, A', U, X` of the band decomposition of the all-live mate, the change of the first row
of `Z - Z'` is excluded at its greatest nonzero index. -/
theorem mixed_all_live_exclusion (hunit : MixedAllLiveUnitExcluded)
    {H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hM3 : 3 ≤ span χ.D)
    {Z Z' A U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField}
    {X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField}
    (hU : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → U a b = 0)
    (hA : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0)
    (h0f : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0 = Z - A)
    (hj : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
          Z - (1 : CohField) • U + X k ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
          Z' - (1 : CohField) • U - X k)
    (hX : ∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0) :
    BalancedGradientExcluded χ.ω χ.D H hH hNH (fun q : Fin (χ.ω.width + 1) => (Z - Z') 0 q) := by
  classical
  obtain ⟨hM, hw0, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hFTop := cells_top_of_span hF hNF
  obtain ⟨hstat, -, hupper⟩ :=
    mixedAllLiveBands_of_data hχ hW hc hI hph hF hNF hH hs hNH hAL hM3 hU hA h0f hj hX
  have hlinkQ : ∀ q : Fin (χ.ω.width + 1), (Z - Z') 0 q =
      capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q := by
    intro q
    have h := mixed_all_live_gradient_link hχ hW hc hI hph hF hNF hFTop hH hs hNH hAL (by omega)
      hstat hupper hd₀ hd₁ q
    rw [← h, (hj 1 one_pos (by omega)).1, (hj 1 one_pos (by omega)).2]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, one_smul]
    rw [hX 1 (by omega) 0 q (Fin.zero_le _)]
    ring
  have hfit : ∀ k, 0 < k → k < span χ.D →
      k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro k hk hkM
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hcut : ∀ k, 0 < k → k < span χ.D →
      HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH false).diagram
          (k * χ.ω.period.toNat + χ.ω.width + 1) ∧
        HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH true).diagram
          (k * χ.ω.period.toNat + χ.ω.width + 1) := fun k hk hkM => ⟨cH.2 k hkM, cHr.2 k hkM⟩
  have hd : (fun q : Fin (χ.ω.width + 1) => (Z - Z') 0 q) =
      fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q := funext hlinkQ
  rw [hd]
  exact mixed_cap_gradient_excluded hH hNH hd₀ hd₁ hF hs hω.width_lt_period
    (fun B hB _ _ _ => by
      have hcon := connection_stride_of_bands (p := χ.ω.period.toNat) (w := χ.ω.width)
        (M := span χ.D) (oneTailOriginalRead H hH hNH false) (oneTailOriginalRead H hH hNH true)
        Z Z' U X (fun _ => (1 : CohField)) hfit hcut hj hX 1 one_pos (by omega) B
      rw [hcon]
      simp only [Nat.lt_succ_of_le hB, hB, dite_true]
      exact hlinkQ ⟨B, Nat.lt_succ_of_le hB⟩)
    (balanced_grid_data_of_mixed_chart hχ hW hc hI hph hH hs hNF hNH)
    (balanced_changing_prime_birth_of_cap hH hNH hd₀ hd₁ hω hχ.1.1)
    (hunit hχ hW hc hI hph hF hNF hH hs hNH hAL hM3 hd₀ hd₁)

end SkewRestorationBash
