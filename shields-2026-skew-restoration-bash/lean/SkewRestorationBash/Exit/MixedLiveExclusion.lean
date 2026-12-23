/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedAllLiveGradientLink
import SkewRestorationBash.Exit.MixedAllLiveExclusion
import SkewRestorationBash.Exit.BandStationary

/-!
# The exclusion clause of the live band decomposition from the unit exclusion

The live analog of `mixed_all_live_exclusion` for a source with live and non-live steps whose bits
are symmetric (`bit v = bit (M - v)`): at a live pin `j` whose mirror `M - j` is live, the first-row
connection difference of the bands is the cap log-gradient (`mixed_live_gradient_link`); at every
stride it is the first row of `Z - Z'` (`connection_stride_of_bands` with the live bits as the
coefficients of the first-row matrix); and the exclusion follows from the product birth at positive
offsets and `MixedLiveUnitExcluded` at offset `0`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The unit exclusion on the live shape with symmetric bits.**  The statement of
`MixedAllLiveUnitExcluded` for the charts with some live bit and symmetric bits.  **Not proved.** -/
def MixedLiveUnitExcluded : Prop :=
  ∀ {H : Diagram} {χ : Chart} {N : ℕ}
    (_hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (_hW : χ.ω.W.Nonempty) (_hc : χ.ω.case = .c) (_hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (_hph : χ.ω.IsPhases s t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (_hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (_hlive : ∃ j : ℕ, 0 < j ∧ j < span χ.D ∧ ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (_hsym : ∀ v : ℕ, 0 < v → v < span χ.D →
      ordinarySourceLiveBit χ.D (v : ℤ) = ordinarySourceLiveBit χ.D ((span χ.D - v : ℕ) : ℤ))
    (_hM3 : 3 ≤ span χ.D)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
    MixedUnitExcluded χ.ω χ.D H hH hNH
      (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)

/-- **The exclusion clause of the live band decomposition, from the unit exclusion.** -/
theorem mixed_live_exclusion (hunit : MixedLiveUnitExcluded)
    {H : Diagram} {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hlive : ∃ j : ℕ, 0 < j ∧ j < span χ.D ∧ ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hsym : ∀ v : ℕ, 0 < v → v < span χ.D →
      ordinarySourceLiveBit χ.D (v : ℤ) = ordinarySourceLiveBit χ.D ((span χ.D - v : ℕ) : ℤ))
    (hM3 : 3 ≤ span χ.D)
    {Z Z' A A' U : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField}
    {X : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) CohField}
    (hU : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → U a b = 0)
    (hA : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A a b = 0)
    (hA' : ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 → A' a b = 0)
    (h0f : oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0 = Z - A)
    (h0t : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0 = Z' - A')
    (hj : ∀ k, 0 < k → k < span χ.D →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k =
          Z - (if ordinarySourceLiveBit χ.D (k : ℤ) = true then (1 : CohField) else 0) • U
            + X k ∧
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k =
          Z' - (if ordinarySourceLiveBit χ.D (k : ℤ) = true then (1 : CohField) else 0) • U
            - X k)
    (hX : ∀ j, j ≤ span χ.D → ∀ x y : Fin (χ.ω.width + 1), x ≤ y → X j x y = 0) :
    BalancedGradientExcluded χ.ω χ.D H hH hNH (fun q : Fin (χ.ω.width + 1) => (Z - Z') 0 q) := by
  classical
  obtain ⟨j₀, hj₀, hj₀M, hlf⟩ := hlive
  have hlf' : ordinarySourceLiveBit χ.D ((span χ.D - j₀ : ℕ) : ℤ) = true := by
    rw [← hsym j₀ hj₀ hj₀M]; exact hlf
  obtain ⟨hM, hw0, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hFTop := cells_top_of_span hF hNF
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hjM' : span χ.D - j₀ < span χ.D := by omega
  have hj' : 0 < span χ.D - j₀ := by omega
  let e : ℕ → CohField := fun k => if ordinarySourceLiveBit χ.D (k : ℤ) = true then 1 else 0
  have hee : e (span χ.D - j₀) = e j₀ := by
    simp only [e, hlf, hlf']
  -- the stationarity of the turned band between the live pin and its mirror
  have hstat : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j₀ =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - j₀) := by
    have hup0 : ∀ i k : Fin (χ.ω.width + 1), i ≤ k →
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j₀ i k =
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
            (span χ.D - j₀) i k := by
      intro i k hik
      have e1 := (hj j₀ hj₀ hj₀M).2
      have e2 := (hj (span χ.D - j₀) hj' hjM').2
      have x1 := hX j₀ hj₀M.le i k hik
      have x2 := hX (span χ.D - j₀) hjM'.le i k hik
      rw [e1, e2]
      have h := hee
      simp only [e] at h
      simp only [Matrix.sub_apply, Matrix.smul_apply, x1, x2]
      rw [h]
    exact band_stationary_of_upper (D := rotate H) hHrT hN hwp cHr (j₁ := j₀)
      (j₂ := span χ.D - j₀) hj₀ hj₀M hj' hjM' hup0
  have hup₁ : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j₀ -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0 := by
    intro i k hi hik
    rw [(hj j₀ hj₀ hj₀M).1, h0f]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hX j₀ hj₀M.le i k hik, hU i k hi, hA i k hi]
    ring
  have hup₂ : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
          (span χ.D - j₀) -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0) i k = 0 := by
    intro i k hi hik
    rw [(hj (span χ.D - j₀) hj' hjM').2, h0t]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hX (span χ.D - j₀) hjM'.le i k hik, hU i k hi, hA' i k hi]
    ring
  have hlinkQ : ∀ q : Fin (χ.ω.width + 1), (Z - Z') 0 q =
      capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q := by
    intro q
    have h := mixed_live_gradient_link hχ hW hc hI hph hF hNF hFTop hH hs hNH hlf hlf' hj₀ hj₀M
      hstat hup₁ hup₂ hd₀ hd₁ q
    rw [← h, (hj j₀ hj₀ hj₀M).1, (hj j₀ hj₀ hj₀M).2]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    rw [hX j₀ hj₀M.le 0 q (Fin.zero_le _)]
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
        Z Z' U X e hfit hcut hj hX 1 one_pos (by omega) B
      rw [hcon]
      simp only [Nat.lt_succ_of_le hB, hB, dite_true]
      exact hlinkQ ⟨B, Nat.lt_succ_of_le hB⟩)
    (balanced_grid_data_of_mixed_chart hχ hW hc hI hph hH hs hNF hNH)
    (balanced_changing_prime_birth_of_cap hH hNH hd₀ hd₁ hω hχ.1.1)
    (hunit hχ hW hc hI hph hF hNF hH hs hNH ⟨j₀, hj₀, hj₀M, hlf⟩ hsym hM3 hd₀ hd₁)

end SkewRestorationBash
