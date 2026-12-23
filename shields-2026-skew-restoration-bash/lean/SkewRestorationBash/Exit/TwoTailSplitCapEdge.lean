/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedFirstEdgeUnchanged
import SkewRestorationBash.Exit.MixedCapEdgeEnergy
import SkewRestorationBash.Exit.CapEdgeOccupancy
import SkewRestorationBash.Exit.CapEdgeCeiling
import SkewRestorationBash.Exit.TwoTailSplitOwnerData
import SkewRestorationBash.Exit.TwoTailSplitOwnerPackage
import SkewRestorationBash.Exit.TwoTailSplitCornerRegular
import SkewRestorationBash.Exit.TwoTailSplitRowZero
/-!
# The pole facts and the ceiling on the cap edge of the split-zero mate

Split-zero analog of `mixed_cap_edge_pole_forward`, `mixed_cap_edge_ceiling_forward` and their turned
forms.  With the exactness `hexact` of the occupancy counts, the oriented reading does not change its
occupancy on the first edge, so at the owner prime every offset-`d` entry of the change has residue zero
and is regular; at every other prime the first-row corner difference is regular
(`tts_split_corner_regular_forward`).  The pole argument and the energy identity then give the ceiling:
the change from the cap window to the first marked band has no non-first-row entry at an offset at or
above the owner span.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

local notation "inc" => positiveRawEmbedding

set_option maxHeartbeats 3200000 in
/-- **The pole facts on the cap edge of the split-zero mate, forward owner.** -/
theorem tts_split_cap_edge_pole_forward {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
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
    (hcuts : TtsSplitCuts χ cf ct)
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
    tts_split_owner_package_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf
      hct htf hst hlt hcuts
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  have hunch := mixed_first_edge_unchanged_of_pair hχ hW hI hNF hH hs hNH (d := χ.ω.width - cf.val)
    (by omega) (by omega) U σ hmin h1 (hexact U hU hcN hwN hspanU hprime σ) hpair
  have hccF := tts_split_corner_regular_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst hlt hcuts U hU hcN hwN hspanU hprime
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
    have h0 := tts_split_band_stationary_above hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut
      hcutr hcf hct htf hst hcuts.1 hcuts.2 τ a b (by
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

set_option maxHeartbeats 3200000 in
/-- **The ceiling of the first-band change of the split-zero mate, forward owner.** -/
theorem tts_split_cap_edge_ceiling_forward {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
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
    (hcuts : TtsSplitCuts χ cf ct)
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
    ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), 0 < i.val → i.val + (χ.ω.width - cf.val) ≤ j.val →
      (noTailWindow (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width + 1) -
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1)) i j = 0 := by
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hpole' := tts_split_cap_edge_pole_forward hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst hlt hcuts hexact
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrd⟩ := tts_split_source_owner_data hχ hW hHH hI hph ht0 hF
    hNF hFTop hGr hAE hcut hcutr hcf hct htf hst hlt hcuts
  have hband := tts_split_band_stationary_above hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst hcuts.1 hcuts.2
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let h := oneTailOriginalRead H hH hNH
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have ha : p + (w + 1) ≤ N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram (span χ.D) p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hcuts : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) ∧
        HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    intro D hD
    refine ⟨by simpa using (hGrid D hD).1 1 (by omega) (by omega), ?_, ?_⟩
    · have := (hGrid D hD).2 1 (by omega)
      rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
    · have := (hGrid D hD).2 0 (by omega)
      rwa [show 0 * p + w + 1 = w + 1 by omega] at this
  have cut0 : ∀ D : NoTailRead N, HasPhysicalSquareCutBefore D.diagram 0 := fun D i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have band1 : ∀ R : NoTailRead N, oneTailBand R p w 1 = noTailWindow R p (w + 1) := by
    intro R; simp [oneTailBand]
  have band0 : ∀ R : NoTailRead N, oneTailBand R p w 0 = noTailWindow R 0 (w + 1) := by
    intro R; simp [oneTailBand]
  have win : ∀ (R : NoTailRead N) (a : ℕ) (hb : a + (w + 1) ≤ N + 1),
      noTailWindow R a (w + 1) = R.Q.submatrix (strideWindow hb) (strideWindow hb) :=
    fun R a hb => dite_eq_left hb
  have hd0 : 0 < w - cf.val := by omega
  have hdw : w - cf.val ≤ w := by omega
  -- upper cuts of the change, both readings
  have UC : ∀ (σ : Bool) (a b : Fin (w + 1)), a.val + (w - cf.val) < b.val →
      noTailWindow (h σ) p (w + 1) a b = noTailWindow (h σ) 0 (w + 1) a b := by
    intro σ a b hab
    have := hband σ a b (by
      have : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - cf.val := by omega
      omega)
    rwa [band1, band0] at this
  -- the source increments
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (w + 1) = noTailWindow R (0 * p) (w + 1) :=
    fun R => by rw [Nat.zero_mul]
  have hfitS1 : 1 * p + (w + 1) ≤ N + 1 := by omega
  have hfitS0 : 0 * p + (w + 1) ≤ N + 1 := by omega
  have sfP : noTailWindow (f false) p (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (1 * p) w := by
    have := (band1 (f false)).symm.trans (padWin_eq_band_false hF hNF hFTop hfitS1).symm
    exact this
  have sf0 : noTailWindow (f false) 0 (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (0 * p) w := by
    rw [hz0]; exact (padWin_eq_band_false hF hNF hFTop hfitS0).symm
  have stP : noTailWindow (f true) p (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (1 * p) w :=
    (band1 (f true)).symm.trans (padWin_eq_band_true hF hNF hFTop hfitS1).symm
  have st0 : noTailWindow (f true) 0 (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (0 * p) w := by
    rw [hz0]; exact (padWin_eq_band_true hF hNF hFTop hfitS0).symm
  have hSf : noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) r := by
    rw [sfP, sf0]; exact hrS
  have hSt : noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y := by
    rw [stP, st0]; exact hyS
  have hsF : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) i j = 0 := by
    intro i j hi
    rw [hSf]; simp [Matrix.vecMulVec_apply, Pi.single_apply, hi]
  have hsF0 : (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) 0
      ⟨w - cf.val, by omega⟩ = 0 := by
    rw [hSf]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
    exact hrd _ rfl
  have hsFa : ∀ j : Fin (w + 1), w - cf.val < j.val →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) 0 j = 0 := by
    intro j hj
    rw [hSf]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
    exact hrs j hj
  have hsT : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) i j = 0 := by
    intro i j hi
    rw [hSt]; simp [Matrix.vecMulVec_apply, Pi.single_apply, hi]
  have hcs : ∀ i j : Fin (w + 1), i.val + (w - cf.val) < j.val →
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) i j = 0 := by
    intro i j hij
    by_cases hi : i = 0
    · subst hi
      rw [hSt]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
      exact hys j (by simpa using hij)
    · exact hsT i j hi
  have hZpair : noTailWindow (h false) p (w + 1) + noTailWindow (h true) p (w + 1) =
      noTailWindow (f false) p (w + 1) + noTailWindow (f true) p (w + 1) := by
    rw [win _ p ha, win _ p ha, win _ p ha, win _ p ha]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow ha) (strideWindow ha)) hEq
  have hIpair : noTailWindow (h false) 0 (w + 1) + noTailWindow (h true) 0 (w + 1) =
      noTailWindow (f false) 0 (w + 1) + noTailWindow (f true) 0 (w + 1) := by
    rw [win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow hfit0) (strideWindow hfit0)) hEq
  have hpair : (noTailWindow (h false) p (w + 1) - noTailWindow (h false) 0 (w + 1)) +
      (noTailWindow (h true) p (w + 1) - noTailWindow (h true) 0 (w + 1)) =
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) +
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) := by
    rw [sub_add_sub_comm, sub_add_sub_comm, hZpair, hIpair]
  have hdI : (⟨w - cf.val, by omega⟩ : Fin (w + 1)).val = w - cf.val := rfl
  have hIz : ∀ (σ : Bool) (b : Fin (w + 1)), noTailWindow (h σ) 0 (w + 1) 0 b = 0 := by
    intro σ b
    exact window_zero_first_row (h σ) hfit0 (by simpa using (hcuts _ (by cases σ <;> simp)).2.2) b
  have hIzs : ∀ b : Fin (w + 1), noTailWindow (f true) 0 (w + 1) 0 b = 0 :=
    fun b => window_zero_first_row (f true) hfit0 (by simpa using (hcuts _ (by simp)).2.2) b
  have htr := cap_edge_traces h f hEq hpos hd0 hdw ha hcuts
  dsimp only at htr
  obtain ⟨hE, hS1, hS0⟩ := htr
  have hen := cap_edge_energy_first_row (K := CohField) (w := w) (d := w - cf.val) hdw
    (noTailWindow (h false) p (w + 1)) (noTailWindow (h false) 0 (w + 1))
    (noTailWindow (h true) p (w + 1)) (noTailWindow (h true) 0 (w + 1))
    (noTailWindow (f false) p (w + 1)) (noTailWindow (f false) 0 (w + 1))
    (noTailWindow (f true) p (w + 1)) (noTailWindow (f true) 0 (w + 1))
    (fun i j hij => by rw [Matrix.sub_apply, UC false i j hij, sub_self])
    (fun i j hij => by rw [Matrix.sub_apply, UC true i j hij, sub_self])
    hcs hsF hsF0 hsFa hsT hpair
    (hIz false _) (hIz true _) (hIzs _) hE hS1 hS0
  have hoff : ∀ k i : Fin (w + 1), k ≠ 0 →
      (noTailWindow (h false) p (w + 1) - noTailWindow (h false) 0 (w + 1)) k i +
        (noTailWindow (h true) p (w + 1) - noTailWindow (h true) 0 (w + 1)) k i = 0 := by
    intro k i hk
    have h1 := congrFun (congrFun hpair k) i
    simp only [Matrix.add_apply] at h1
    rw [h1, hsF k i hk, hsT k i hk, zero_add]
  have hUpper : ∀ σ : Bool, BalancedPrivateUpperCut (w - cf.val)
      (noTailWindow (h σ) p (w + 1) - noTailWindow (h σ) 0 (w + 1)) := by
    intro σ i j hij
    rw [Matrix.sub_apply, UC σ i j hij, sub_self]
  have hcutσ : ∀ σ : Bool, h σ ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)) := by
    intro σ; cases σ <;> simp
  have ef : ∀ σ : Bool, ∃ q : actualField, positiveRawEmbedding q =
      (noTailWindow (h σ) p (w + 1) - noTailWindow (h σ) 0 (w + 1)) 0 ⟨w - cf.val, by omega⟩ := by
    intro σ
    obtain ⟨Num, h1, -, -⟩ := window_entry_form (h σ) (B := w - cf.val) hfit0 ha (cut0 _)
      (by simpa using (hcuts _ (hcutσ σ)).2.2) (hcuts _ (hcutσ σ)).1 (hcuts _ (hcutσ σ)).2.1
      (hUpper σ) 0 ⟨w - cf.val, by omega⟩ (by simp)
    exact ⟨originalMap Num / originalMap (properJT (h σ)).det, h1.symm⟩
  have step : ∀ σ₀ : Bool,
      (∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP),
      (∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
          ⟨w - cf.val, by omega⟩) ∨
        ∀ i k : Fin (w + 1), k.val = i.val + (w - cf.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) i k) →
      (∑ i : Fin (w + 1), ((ordinaryStrideShift CohField (w + 1) (w - cf.val) *
          (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1))) i i) ^ 2 =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
            ⟨w - cf.val, by omega⟩ *
          ∑ i : Fin (w + 1), (ordinaryStrideShift CohField (w + 1) (w - cf.val) *
            (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1))) i i) →
      ∀ i k : Fin (w + 1), i ≠ 0 → k.val = i.val + (w - cf.val) →
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) i k = 0 := by
    intro σ₀ hσ hid i k hi hik
    obtain ⟨q₀, hq₀⟩ := ef σ₀
    obtain ⟨q₁, hq₁⟩ := ef (!σ₀)
    have hcc : (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
          ⟨w - cf.val, by omega⟩ =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) 0 ⟨w - cf.val, by omega⟩ -
          (noTailWindow (h (!σ₀)) p (w + 1) - noTailWindow (h (!σ₀)) 0 (w + 1)) 0
            ⟨w - cf.val, by omega⟩ := by
      simp only [Matrix.sub_apply, hIz]
      ring
    have hccA : positiveRawEmbedding (q₀ - q₁) =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
          ⟨w - cf.val, by omega⟩ := by
      rw [map_sub, hq₀, hq₁, hcc]
    exact edge_diag_strain_zero (h σ₀) (B := w - cf.val) hfit0 ha (cut0 _)
      (by simpa using (hcuts _ (hcutσ σ₀)).2.2) (hcuts _ (hcutσ σ₀)).1 (hcuts _ (hcutσ σ₀)).2.1
      hd0 (by omega) (hUpper σ₀) _ (q₀ - q₁) hccA hid (by
        intro P hP cS
        rcases hσ P hP cS with ⟨z, hz'⟩ | hall
        · left
          refine ⟨z, positiveRawEmbedding.injective ?_⟩
          rw [hz', hccA]
        · right
          exact hall) i k hik
  obtain ⟨σ₀, hσ₀⟩ := hpole'
  have hx₀ : ∀ i k : Fin (w + 1), i ≠ 0 → k.val = i.val + (w - cf.val) →
      (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) i k = 0 := by
    cases σ₀
    · exact step false hσ₀ hen.1
    · exact step true hσ₀ hen.2
  intro σ i j hi hij
  by_cases hlt : i.val + (w - cf.val) < j.val
  · rw [Matrix.sub_apply, UC σ i j hlt, sub_self]
  · have hj : j.val = i.val + (w - cf.val) := by omega
    have hi0 : i ≠ 0 := fun h0 => by subst h0; simp at hi
    cases σ₀ <;> cases σ
    · exact hx₀ i j hi0 hj
    · have := hoff i j hi0
      rw [hx₀ i j hi0 hj, zero_add] at this
      exact this
    · have := hoff i j hi0
      rw [hx₀ i j hi0 hj, add_zero] at this
      exact this
    · exact hx₀ i j hi0 hj

set_option maxHeartbeats 3200000 in
/-- **The pole facts on the cap edge of the split-zero mate, turned owner.** -/
theorem tts_split_cap_edge_pole_turned {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (hexact : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - ct.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) (σ : Bool),
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 =
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 + 1) :
    ∃ σ₀ : Bool,
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP),
      (∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH σ₀) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH (!σ₀)) χ.ω.period.toNat
            (χ.ω.width + 1)) 0 ⟨χ.ω.width - ct.val, by have := ct.isLt; omega⟩) ∨
        ∀ i k : Fin (χ.ω.width + 1), k.val = i.val + (χ.ω.width - ct.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH σ₀) χ.ω.period.toNat (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH σ₀) 0 (χ.ω.width + 1)) i k := by
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, hcorner⟩ :=
    tts_split_owner_package_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf
      hct htf hst hlt hcuts
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcf0 := hct.pos
  have hcfw := hct.lt
  have hunch := mixed_first_edge_unchanged_of_pair hχ hW hI hNF hH hs hNH (d := χ.ω.width - ct.val)
    (by omega) (by omega) U σ hmin h1 (hexact U hU hcN hwN hspanU hprime σ) hpair
  have hccF := tts_split_corner_regular_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst hlt hcuts U hU hcN hwN hspanU hprime
  have hccσ : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat
            (χ.ω.width + 1)) 0 ⟨χ.ω.width - ct.val, by omega⟩ := by
    intro P hP cS hπ
    obtain ⟨z, hz⟩ := hccF P hP cS hπ
    cases σ
    · exact ⟨z, hz⟩
    · refine ⟨-z, ?_⟩
      rw [map_neg, map_neg, hz]
      simp only [Matrix.sub_apply, Bool.not_true]
      ring
  have hbandst : ∀ τ : Bool, ∀ a b : Fin (χ.ω.width + 1), a.val + (χ.ω.width - ct.val) < b.val →
      noTailWindow (oneTailOriginalRead H hH hNH τ) χ.ω.period.toNat (χ.ω.width + 1) a b =
        noTailWindow (oneTailOriginalRead H hH hNH τ) 0 (χ.ω.width + 1) a b := by
    intro τ a b hab
    have h0 := tts_split_band_stationary_above hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut
      hcutr hcf hct htf hst hcuts.1 hcuts.2 τ a b (by
        have : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - ct.val := by omega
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
    have hspanU' : CornerGluing.span U = χ.ω.width - ct.val := hspanU
    have hspan : CornerGluing.span P = χ.ω.width - ct.val := by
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
    have hcut : BalancedPrivateUpperCut (χ.ω.width - ct.val)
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
          have hkd : k.val = χ.ω.width - ct.val := by simpa using hik
          simp only [le_refl, ↓reduceIte, one_ne_zero, Nat.sub_self, add_zero, one_mul] at this
          simpa [hkd] using this
        · simp only [hi0, ite_false]
          rw [placedBit_eq_seatBit R i.val k.val hiN hkN _ _ _ (by change 0 + i.val = i.val; omega)
            (by change 0 + k.val = k.val; omega)]
          have h1 := hunch k
          unfold occBit at h1
          have hdk : χ.ω.width - ct.val ≤ k.val := by omega
          have hkne : k.val ≠ χ.ω.width - ct.val := by
            intro h0; apply hi0; apply Fin.ext; simp only [Fin.val_zero]; omega
          simp only [hdk, ↓reduceIte, one_ne_zero, hkne] at h1
          have e : k.val - (χ.ω.width - ct.val) = i.val := by omega
          rw [e] at h1
          have e2 : 1 * χ.ω.period.toNat + i.val = χ.ω.period.toNat + i.val := by omega
          have e3 : 1 * χ.ω.period.toNat + k.val = χ.ω.period.toNat + k.val := by omega
          rw [e2, e3] at h1
          linarith
      rw [hz0]; simp
    obtain ⟨Num, hNum, -, -⟩ := window_entry_form R (B := χ.ω.width - ct.val) hfit0 ha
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

set_option maxHeartbeats 3200000 in
/-- **The ceiling of the first-band change of the split-zero mate, turned owner.** -/
theorem tts_split_cap_edge_ceiling_turned {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val)
    (hcuts : TtsSplitCuts χ cf ct)
    (hexact : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - ct.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) (σ : Bool),
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 =
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - ct.val)
          (cellSchur U) χ.ω.width 0 + 1) :
    ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), 0 < i.val → i.val + (χ.ω.width - ct.val) ≤ j.val →
      (noTailWindow (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width + 1) -
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1)) i j = 0 := by
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hpole' := tts_split_cap_edge_pole_turned hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst hlt hcuts hexact
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrd⟩ := tts_split_source_owner_data_turned hχ hW hHH hI
      hph ht0 hF
    hNF hFTop hGr hAE hcut hcutr hcf hct htf hst hlt hcuts
  have hband := tts_split_band_stationary_above hχ hW hHH hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst hcuts.1 hcuts.2
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcf0 := hct.pos
  have hcfw := hct.lt
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let h := oneTailOriginalRead H hH hNH
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have ha : p + (w + 1) ≤ N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram (span χ.D) p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hcuts : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) ∧
        HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    intro D hD
    refine ⟨by simpa using (hGrid D hD).1 1 (by omega) (by omega), ?_, ?_⟩
    · have := (hGrid D hD).2 1 (by omega)
      rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
    · have := (hGrid D hD).2 0 (by omega)
      rwa [show 0 * p + w + 1 = w + 1 by omega] at this
  have cut0 : ∀ D : NoTailRead N, HasPhysicalSquareCutBefore D.diagram 0 := fun D i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have band1 : ∀ R : NoTailRead N, oneTailBand R p w 1 = noTailWindow R p (w + 1) := by
    intro R; simp [oneTailBand]
  have band0 : ∀ R : NoTailRead N, oneTailBand R p w 0 = noTailWindow R 0 (w + 1) := by
    intro R; simp [oneTailBand]
  have win : ∀ (R : NoTailRead N) (a : ℕ) (hb : a + (w + 1) ≤ N + 1),
      noTailWindow R a (w + 1) = R.Q.submatrix (strideWindow hb) (strideWindow hb) :=
    fun R a hb => dite_eq_left hb
  have hd0 : 0 < w - ct.val := by omega
  have hdw : w - ct.val ≤ w := by omega
  -- upper cuts of the change, both readings
  have UC : ∀ (σ : Bool) (a b : Fin (w + 1)), a.val + (w - ct.val) < b.val →
      noTailWindow (h σ) p (w + 1) a b = noTailWindow (h σ) 0 (w + 1) a b := by
    intro σ a b hab
    have := hband σ a b (by
      have : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - ct.val := by omega
      omega)
    rwa [band1, band0] at this
  -- the source increments
  have hz0 : ∀ R : NoTailRead N, noTailWindow R 0 (w + 1) = noTailWindow R (0 * p) (w + 1) :=
    fun R => by rw [Nat.zero_mul]
  have hfitS1 : 1 * p + (w + 1) ≤ N + 1 := by omega
  have hfitS0 : 0 * p + (w + 1) ≤ N + 1 := by omega
  have sfP : noTailWindow (f false) p (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (1 * p) w := by
    have := (band1 (f false)).symm.trans (padWin_eq_band_false hF hNF hFTop hfitS1).symm
    exact this
  have sf0 : noTailWindow (f false) 0 (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false) (0 * p) w := by
    rw [hz0]; exact (padWin_eq_band_false hF hNF hFTop hfitS0).symm
  have stP : noTailWindow (f true) p (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (1 * p) w :=
    (band1 (f true)).symm.trans (padWin_eq_band_true hF hNF hFTop hfitS1).symm
  have st0 : noTailWindow (f true) 0 (w + 1) =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true) (0 * p) w := by
    rw [hz0]; exact (padWin_eq_band_true hF hNF hFTop hfitS0).symm
  have hSf : noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) r := by
    rw [sfP, sf0]; exact hrS
  have hSt : noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField)) y := by
    rw [stP, st0]; exact hyS
  have hsFf : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) i j = 0 := by
    intro i j hi
    rw [hSf]; simp [Matrix.vecMulVec_apply, Pi.single_apply, hi]
  have hsFt : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) i j = 0 := by
    intro i j hi
    rw [hSt]; simp [Matrix.vecMulVec_apply, Pi.single_apply, hi]
  have hsF0 : (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) 0
      ⟨w - ct.val, by omega⟩ = 0 := by
    rw [hSt]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
    exact hrd _ rfl
  have hsFa : ∀ j : Fin (w + 1), w - ct.val < j.val →
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) 0 j = 0 := by
    intro j hj
    rw [hSt]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
    exact hys j hj
  have hcs : ∀ i j : Fin (w + 1), i.val + (w - ct.val) < j.val →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) i j = 0 := by
    intro i j hij
    by_cases hi : i = 0
    · subst hi
      rw [hSf]; simp only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul]
      exact hrs j (by simpa using hij)
    · exact hsFf i j hi
  have hZpair : noTailWindow (h false) p (w + 1) + noTailWindow (h true) p (w + 1) =
      noTailWindow (f false) p (w + 1) + noTailWindow (f true) p (w + 1) := by
    rw [win _ p ha, win _ p ha, win _ p ha, win _ p ha]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow ha) (strideWindow ha)) hEq
  have hIpair : noTailWindow (h false) 0 (w + 1) + noTailWindow (h true) 0 (w + 1) =
      noTailWindow (f false) 0 (w + 1) + noTailWindow (f true) 0 (w + 1) := by
    rw [win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0, win _ 0 hfit0]
    exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow hfit0) (strideWindow hfit0)) hEq
  have hpair : (noTailWindow (h false) p (w + 1) - noTailWindow (h false) 0 (w + 1)) +
      (noTailWindow (h true) p (w + 1) - noTailWindow (h true) 0 (w + 1)) =
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) +
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) := by
    rw [sub_add_sub_comm, sub_add_sub_comm, hZpair, hIpair]
  have hdI : (⟨w - ct.val, by omega⟩ : Fin (w + 1)).val = w - ct.val := rfl
  have hIz : ∀ (σ : Bool) (b : Fin (w + 1)), noTailWindow (h σ) 0 (w + 1) 0 b = 0 := by
    intro σ b
    exact window_zero_first_row (h σ) hfit0 (by simpa using (hcuts _ (by cases σ <;> simp)).2.2) b
  have hIzs : ∀ b : Fin (w + 1), noTailWindow (f false) 0 (w + 1) 0 b = 0 :=
    fun b => window_zero_first_row (f false) hfit0 (by simpa using (hcuts _ (by simp)).2.2) b
  have htr := cap_edge_traces h f hEq hpos hd0 hdw ha hcuts
  dsimp only at htr
  obtain ⟨hE, hS1, hS0⟩ := htr
  have hen := cap_edge_energy_first_row (K := CohField) (w := w) (d := w - ct.val) hdw
    (noTailWindow (h true) p (w + 1)) (noTailWindow (h true) 0 (w + 1))
    (noTailWindow (h false) p (w + 1)) (noTailWindow (h false) 0 (w + 1))
    (noTailWindow (f true) p (w + 1)) (noTailWindow (f true) 0 (w + 1))
    (noTailWindow (f false) p (w + 1)) (noTailWindow (f false) 0 (w + 1))
    (fun i j hij => by rw [Matrix.sub_apply, UC true i j hij, sub_self])
    (fun i j hij => by rw [Matrix.sub_apply, UC false i j hij, sub_self])
    hcs hsFt hsF0 hsFa hsFf ((add_comm _ _).trans (hpair.trans (add_comm _ _)))
    (hIz true _) (hIz false _) (hIzs _) (by linear_combination hE) (by linear_combination hS1)
    (by linear_combination hS0)
  have hoff : ∀ k i : Fin (w + 1), k ≠ 0 →
      (noTailWindow (h false) p (w + 1) - noTailWindow (h false) 0 (w + 1)) k i +
        (noTailWindow (h true) p (w + 1) - noTailWindow (h true) 0 (w + 1)) k i = 0 := by
    intro k i hk
    have h1 := congrFun (congrFun hpair k) i
    simp only [Matrix.add_apply] at h1
    rw [h1, hsFf k i hk, hsFt k i hk, zero_add]
  have hUpper : ∀ σ : Bool, BalancedPrivateUpperCut (w - ct.val)
      (noTailWindow (h σ) p (w + 1) - noTailWindow (h σ) 0 (w + 1)) := by
    intro σ i j hij
    rw [Matrix.sub_apply, UC σ i j hij, sub_self]
  have hcutσ : ∀ σ : Bool, h σ ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)) := by
    intro σ; cases σ <;> simp
  have ef : ∀ σ : Bool, ∃ q : actualField, positiveRawEmbedding q =
      (noTailWindow (h σ) p (w + 1) - noTailWindow (h σ) 0 (w + 1)) 0 ⟨w - ct.val, by omega⟩ := by
    intro σ
    obtain ⟨Num, h1, -, -⟩ := window_entry_form (h σ) (B := w - ct.val) hfit0 ha (cut0 _)
      (by simpa using (hcuts _ (hcutσ σ)).2.2) (hcuts _ (hcutσ σ)).1 (hcuts _ (hcutσ σ)).2.1
      (hUpper σ) 0 ⟨w - ct.val, by omega⟩ (by simp)
    exact ⟨originalMap Num / originalMap (properJT (h σ)).det, h1.symm⟩
  have step : ∀ σ₀ : Bool,
      (∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP),
      (∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
          ⟨w - ct.val, by omega⟩) ∨
        ∀ i k : Fin (w + 1), k.val = i.val + (w - ct.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) i k) →
      (∑ i : Fin (w + 1), ((ordinaryStrideShift CohField (w + 1) (w - ct.val) *
          (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1))) i i) ^ 2 =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
            ⟨w - ct.val, by omega⟩ *
          ∑ i : Fin (w + 1), (ordinaryStrideShift CohField (w + 1) (w - ct.val) *
            (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1))) i i) →
      ∀ i k : Fin (w + 1), i ≠ 0 → k.val = i.val + (w - ct.val) →
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) i k = 0 := by
    intro σ₀ hσ hid i k hi hik
    obtain ⟨q₀, hq₀⟩ := ef σ₀
    obtain ⟨q₁, hq₁⟩ := ef (!σ₀)
    have hcc : (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
          ⟨w - ct.val, by omega⟩ =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) 0 ⟨w - ct.val, by omega⟩ -
          (noTailWindow (h (!σ₀)) p (w + 1) - noTailWindow (h (!σ₀)) 0 (w + 1)) 0
            ⟨w - ct.val, by omega⟩ := by
      simp only [Matrix.sub_apply, hIz]
      ring
    have hccA : positiveRawEmbedding (q₀ - q₁) =
        (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h (!σ₀)) p (w + 1)) 0
          ⟨w - ct.val, by omega⟩ := by
      rw [map_sub, hq₀, hq₁, hcc]
    exact edge_diag_strain_zero (h σ₀) (B := w - ct.val) hfit0 ha (cut0 _)
      (by simpa using (hcuts _ (hcutσ σ₀)).2.2) (hcuts _ (hcutσ σ₀)).1 (hcuts _ (hcutσ σ₀)).2.1
      hd0 (by omega) (hUpper σ₀) _ (q₀ - q₁) hccA hid (by
        intro P hP cS
        rcases hσ P hP cS with ⟨z, hz'⟩ | hall
        · left
          refine ⟨z, positiveRawEmbedding.injective ?_⟩
          rw [hz', hccA]
        · right
          exact hall) i k hik
  obtain ⟨σ₀, hσ₀⟩ := hpole'
  have hx₀ : ∀ i k : Fin (w + 1), i ≠ 0 → k.val = i.val + (w - ct.val) →
      (noTailWindow (h σ₀) p (w + 1) - noTailWindow (h σ₀) 0 (w + 1)) i k = 0 := by
    cases σ₀
    · exact step false hσ₀ hen.2
    · exact step true hσ₀ hen.1
  intro σ i j hi hij
  by_cases hlt : i.val + (w - ct.val) < j.val
  · rw [Matrix.sub_apply, UC σ i j hlt, sub_self]
  · have hj : j.val = i.val + (w - ct.val) := by omega
    have hi0 : i ≠ 0 := fun h0 => by subst h0; simp at hi
    cases σ₀ <;> cases σ
    · exact hx₀ i j hi0 hj
    · have := hoff i j hi0
      rw [hx₀ i j hi0 hj, zero_add] at this
      exact this
    · have := hoff i j hi0
      rw [hx₀ i j hi0 hj, add_zero] at this
      exact this
    · exact hx₀ i j hi0 hj

end SkewRestorationBash
