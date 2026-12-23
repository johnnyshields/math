/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedFirstEdgeUnchanged
import SkewRestorationBash.Exit.MixedBandStationary
import SkewRestorationBash.Exit.CapEdgeOccupancy

/-!
# The pole facts on the cap edge of the mixed (c) mate, forward owner

Mixed analog of `all_east_cap_edge_pole`.  With the exactness `hexact` of the occupancy counts, the
oriented reading `σ₀` does not change its occupancy on the first edge, so at the owner prime every
offset-`d` entry of `Z_{σ₀} - I_{σ₀}` has residue zero and is regular.  At every other prime the
first-row corner difference is regular (`mixed_corner_regular_forward`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
/-- **The pole facts on the cap edge of the mixed (c) mate, forward owner.** -/
theorem mixed_cap_edge_pole_forward {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val)
    (hexact : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) (σ : Bool),
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 =
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 + 1) :
    ∃ σ₀ : Bool,
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP),
      (∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH σ₀) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH (!σ₀)) χ.ω.period.toNat
            (χ.ω.width + 1)) 0 ⟨χ.ω.width - cf.val, by have := cf.isLt; omega⟩) ∨
        ∀ i k : Fin (χ.ω.width + 1), k.val = i.val + (χ.ω.width - cf.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH σ₀) χ.ω.period.toNat (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH σ₀) 0 (χ.ω.width + 1)) i k := by
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, hcorner⟩ :=
    mixed_owner_package_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf
      hct htf hst hlt
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  have hunch := mixed_first_edge_unchanged_of_pair hχ hW hI hNF hH hs hNH (d := χ.ω.width - cf.val)
    (by omega) (by omega) U σ hmin h1 (hexact U hU hcN hwN hspanU hprime σ) hpair
  have hccF := mixed_corner_regular_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime
  have hccσ : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat
            (χ.ω.width + 1)) 0 ⟨χ.ω.width - cf.val, by omega⟩ := by
    intro P hP cS hπ
    obtain ⟨z, hz⟩ := hccF P hP cS hπ
    cases σ
    · exact ⟨z, hz⟩
    · refine ⟨-z, ?_⟩
      rw [map_neg, map_neg, hz]
      simp only [Matrix.sub_apply, Bool.not_true]
      ring
  have hbandst : ∀ τ : Bool, ∀ a b : Fin (χ.ω.width + 1), a.val + (χ.ω.width - cf.val) < b.val →
      noTailWindow (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat (χ.ω.width + 1) a b =
        noTailWindow (oneTailOriginalRead H hH hNH τ) 0 (χ.ω.width + 1) a b := by
    intro τ a b hab
    have h0 := mixed_band_stationary_above hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut
      hcutr hcf hct htf hst τ a b (by
        have : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - cf.val := by omega
        omega)
    have e1 : oneTailBand (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat χ.ω.width 1 =
        noTailWindow (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat (χ.ω.width + 1) := by
      simp [oneTailBand]
    have e0 : oneTailBand (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat χ.ω.width 0 =
        noTailWindow (oneTailOriginalRead H hH hNH τ) 0 (χ.ω.width + 1) := by
      simp [oneTailBand]
    rwa [e1, e0] at h0
  refine ⟨σ, fun P hP cS => ?_⟩
  by_cases hπ : CornerGluing.cellSchur P hP.1 = CornerGluing.cellSchur U hU.1
  · right
    intro i k hik
    have hspanU' : CornerGluing.span U = χ.ω.width - cf.val := hspanU
    have hspan : CornerGluing.span P = χ.ω.width - cf.val := by
      have hp' : CornerGluing.cellSchur P hP.1 = SkewGluing.cellSchur U :=
        hπ.trans (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
      have h2 := congrArg polynomialSpan hp'
      rw [CornerGluing.polynomialSpan_cellSchur hP, SkewRibbonPeriod.cellSchur_eq_corner hU,
        CornerGluing.polynomialSpan_cellSchur (show CornerGluing.IsConnectedSkew U from hU)] at h2
      exact h2.trans hspanU'
    have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
    have h2p : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
      Nat.mul_le_mul_right _ hM
    have hpos : 0 < χ.ω.period.toNat := by omega
    have ha : χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by omega
    have hfit0 : 0 + (χ.ω.width + 1) ≤ N + 1 := by omega
    set R := oneTailOriginalRead H hH hNH σ with hRdef
    have hR : IsConnectedSkew R.diagram := by
      cases σ
      · simpa [hRdef, oneTailOriginalRead] using hH
      · simpa [hRdef, oneTailOriginalRead] using isConnectedSkew_rotate hH
    have hg : OrdinaryRibbonGridCuts R.diagram (span χ.D) χ.ω.period.toNat χ.ω.width := by
      cases σ
      · exact cH
      · exact cHr
    have a₁ : HasPhysicalSquareCutBefore R.diagram (0 + (χ.ω.width + 1)) := by
      have := hg.2 0 (by omega)
      rwa [show 0 * χ.ω.period.toNat + χ.ω.width + 1 = 0 + (χ.ω.width + 1) by omega] at this
    have b₀ : HasPhysicalSquareCutBefore R.diagram χ.ω.period.toNat := by
      simpa using hg.1 1 (by omega) (by omega)
    have b₁ : HasPhysicalSquareCutBefore R.diagram (χ.ω.period.toNat + (χ.ω.width + 1)) := by
      have := hg.2 1 (by omega)
      rwa [show 1 * χ.ω.period.toNat + χ.ω.width + 1 = χ.ω.period.toNat + (χ.ω.width + 1) by
        omega] at this
    have hcut : BalancedPrivateUpperCut (χ.ω.width - cf.val)
        (noTailWindow R χ.ω.period.toNat (χ.ω.width + 1) - noTailWindow R 0 (χ.ω.width + 1)) := by
      intro a b hab
      have := hbandst σ a b hab
      rw [Matrix.sub_apply, this, sub_self]
    have hcut' : BalancedPrivateUpperCut (CornerGluing.span P)
        (noTailWindow R χ.ω.period.toNat (χ.ω.width + 1) - noTailWindow R 0 (χ.ω.width + 1)) := by
      rw [hspan]; exact hcut
    have hik' : k.val = i.val + CornerGluing.span P := by rw [hspan]; exact hik
    obtain ⟨z, hz1, hz2⟩ := cap_edge_entry_residue cS R hR hpos ha hfit0 a₁ b₀ b₁ hcut' i k hik'
    have hres : cS.regularResidue z = 0 := by
      rw [hz2]
      have hz0 : ((placedBit R (strideWindow ha i) (strideWindow ha k)
            (CornerGluing.cellSchur P hP.1) -
          (if i = 0 then 0 else placedBit R (strideWindow hfit0 i) (strideWindow hfit0 k)
            (CornerGluing.cellSchur P hP.1)) : ℤ)) = 0 := by
        rw [hπ, ← SkewRibbonPeriod.cellSchur_eq_corner hU]
        have hkN : k.val < N + 1 := by have := k.isLt; omega
        have hiN : i.val < N + 1 := by have := i.isLt; omega
        rw [placedBit_eq_seatBit R (χ.ω.period.toNat + i.val) (χ.ω.period.toNat + k.val)
          (by have := i.isLt; omega) (by have := k.isLt; omega) _ _ _ rfl rfl]
        by_cases hi0 : i = 0
        · subst hi0
          simp only [ite_true, sub_zero]
          have := hcorner 1 (by omega)
          unfold occBit at this
          have hkd : k.val = χ.ω.width - cf.val := by simpa using hik
          simp only [le_refl, ↓reduceIte, one_ne_zero, Nat.sub_self, add_zero, one_mul] at this
          simpa [hkd] using this
        · simp only [hi0, ite_false]
          rw [placedBit_eq_seatBit R i.val k.val hiN hkN _ _ _ (by change 0 + i.val = i.val; omega)
            (by change 0 + k.val = k.val; omega)]
          have h1 := hunch k
          unfold occBit at h1
          have hdk : χ.ω.width - cf.val ≤ k.val := by omega
          have hkne : k.val ≠ χ.ω.width - cf.val := by
            intro h0; apply hi0; apply Fin.ext; simp only [Fin.val_zero]; omega
          simp only [hdk, ↓reduceIte, one_ne_zero, hkne] at h1
          have e : k.val - (χ.ω.width - cf.val) = i.val := by omega
          rw [e] at h1
          have e2 : 1 * χ.ω.period.toNat + i.val = χ.ω.period.toNat + i.val := by omega
          have e3 : 1 * χ.ω.period.toNat + k.val = χ.ω.period.toNat + k.val := by omega
          rw [e2, e3] at h1
          linarith
      rw [hz0]; simp
    obtain ⟨Num, hNum, -, -⟩ := window_entry_form R (B := χ.ω.width - cf.val) hfit0 ha
      (fun i => ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩)
      a₁ b₀ b₁ hcut i k hik
    have hz' : cS.regularEmbedding z = cS.regularEmbedding (selectedBirthMonic cS) *
        (originalMap Num / originalMap (properJT R).det) := by
      apply positiveRawEmbedding.injective
      rw [map_mul]
      have h1 : positiveRawEmbedding (cS.regularEmbedding z) =
          positiveRawEmbedding (cS.regularEmbedding (selectedBirthMonic cS)) *
            (noTailWindow R χ.ω.period.toNat (χ.ω.width + 1) -
              noTailWindow R 0 (χ.ω.width + 1)) i k := hz1
      rw [h1, hNum]
    obtain ⟨z', hz''⟩ := regular_of_residue_zero cS _ z hz' hres
    exact ⟨z', by rw [hz'']; exact hNum.symm⟩
  · left
    exact hccσ P hP cS hπ

end SkewRestorationBash
