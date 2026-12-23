/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedAllLiveBandsOf
import SkewRestorationBash.BalancedExclusionCap

/-!
# The band statements of the all-live shape from the band decomposition

When every head is live the interior bands of the mate in each reading are a common reference
matrix plus a correction vanishing on and above the diagonal, minus the same first-row matrix at
every interior pin, and the cap band of each reading is the reference minus a first-row matrix
(`subsec:asymmetric-bit-allocations-e13`, `rs:two-cap-energy`).  `MixedAllLiveDecomposition` states
this, and `mixedAllLiveBands_of_decomposition` derives from it the three band statements
`MixedAllLiveBands`: the interior bands agree on and above the diagonal, hence are equal (and the
turned band at the pin `1` is the one at the pin `M - 1`), and the first two forward bands agree
off row zero.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- **The band decomposition of the all-live mate.**  The first bands of the two readings are
`Z - A`, `Z' - A'` with `A`, `A'` first-row matrices; the interior bands are `Z - U + X_k` and
`Z' - U - X_k` with `U` a first-row matrix and `X_k` vanishing on and above the diagonal.  The
clauses on the interior bands, the first bands and the first-row matrices are band parts that the
source itself realizes with `U = 0`, `X = 0` (`mixed_all_live_source_decomposition`); the
vanishing of `X_k` above the diagonal is a statement about the mate, the conclusion of the paper's
band decomposition, carried here as a hypothesis.  The exclusion of a change of the first row of
`Z - Z'` at its greatest nonzero index is not part of the statement: the two caps of the mate have
the different ranks `r` and `r + 1`, so it does not follow from an equality of cap ranks, and it is
discharged from the unit exclusion `MixedAllLiveUnitExcluded` and the chart facts
(`mixed_all_live_exclusion`). -/
def MixedAllLiveDecomposition : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (_hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hM3 : 3 ≤ span χ.D),
    ∃ (Z Z' A A' U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
          SkewCoframeRigidity.Coframe.CohField)
      (X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
          SkewCoframeRigidity.Coframe.CohField),
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → U a b = 0) ∧
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0) ∧
      (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A' a b = 0) ∧
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0 = Z - A ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0 = Z' - A' ∧
      (∀ k, 0 < k → k < span χ.D →
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
            Z - (1 : SkewCoframeRigidity.Coframe.CohField) • U + X k ∧
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
            Z' - (1 : SkewCoframeRigidity.Coframe.CohField) • U - X k) ∧
      (∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0)

/-- **The band statements of the all-live shape from the data of the band decomposition.** -/
theorem mixedAllLiveBands_of_data {H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hM3 : 3 ≤ span χ.D)
    {Z Z' A U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
      SkewCoframeRigidity.Coframe.CohField}
    {X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1))
      SkewCoframeRigidity.Coframe.CohField}
    (hU : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → U a b = 0)
    (hA : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0)
    (h0f : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0 = Z - A)
    (hj : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
          Z - (1 : SkewCoframeRigidity.Coframe.CohField) • U + X k ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
          Z' - (1 : SkewCoframeRigidity.Coframe.CohField) • U - X k)
    (hX : ∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0) :
    oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - 1) ∧
    (∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y) ∧
    (∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0) := by
  have hup : ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y := by
    intro σ j k hj0 hjM hk0 hkM x y hxy
    have e1 := hj j hj0 hjM
    have e2 := hj k hk0 hkM
    have x1 := hX j hjM.le x y hxy
    have x2 := hX k hkM.le x y hxy
    cases σ
    · rw [e1.1, e2.1]
      simp only [Matrix.sub_apply, Matrix.add_apply, x1, x2]
    · rw [e1.2, e2.2]
      simp only [Matrix.sub_apply, Matrix.add_apply, x1, x2]
  refine ⟨?_, hup, ?_⟩
  · obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
      ordinary_one_tail_original_grid hχ hW hI hH hs
    have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
    have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
      (oneTailOriginalRead H hH hNH true).top
    exact band_stationary_of_upper (D := rotate H) hHrT hN hwp cHr (j₁ := 1)
      (j₂ := span χ.D - 1) (by omega) (by omega) (by omega) (by omega)
      (fun i k hik => hup true 1 (span χ.D - 1) (by omega) (by omega) (by omega) (by omega) i k hik)
  · intro i k hi hik
    have e1 := (hj 1 one_pos (by omega)).1
    have hz : (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k =
        X 1 i k - U i k + A i k := by
      rw [e1, h0f]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, one_smul]
      ring
    rw [hz, hX 1 (by omega) i k hik, hU i k hi, hA i k hi]
    ring

/-- **The band statements of the all-live shape from the band decomposition.** -/
theorem mixedAllLiveBands_of_decomposition (hD : MixedAllLiveDecomposition) :
    MixedAllLiveBands := by
  intro H χ N hχ hW hc hI s t hph hF hNF hH hs hNH hAL hM3
  obtain ⟨Z, Z', A, A', U, X, hU, hA, hA', h0f, h0t, hj, hX⟩ :=
    hD hχ hW hc hI hph hF hNF hH hs hNH hAL hM3
  exact mixedAllLiveBands_of_data hχ hW hc hI hph hF hNF hH hs hNH hAL hM3 hU hA h0f hj hX

end SkewRestorationBash
