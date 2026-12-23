/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedShapeBalanced
import SkewRestorationBash.Exit.MixedCapReaderStart
import SkewRestorationBash.Exit.MixedPrivateExcludedCovered
import SkewRestorationBash.Exit.MixedT0aPivots

/-!
# The marked return and the private exclusion of the all-east mixed (c) mate at \(t=0\)

The cap-edge pole and ceiling, the compensated entering traces (`mixed_c_hupper_forward_t0a`), the
marked gradient from the exclusion at the owner offset, the marked return
(`mixed_marked_return_forward_t0a`) and the exclusion of the private gradient
(`mixed_private_excluded_forward_t0a`) of the all-east mixed (c) mate, for the charts with the turned
first cap ending in a unit.  The statements are those of the covered chain with the turned reader
start replaced by `UnitEnd`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

local notation "inc" => positiveRawEmbedding

set_option maxHeartbeats 3200000 in
/-- `mixed_cap_edge_pole_forward` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_cap_edge_pole_forward_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr))
    (hexact : ∀ (U : Diagram) (_hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (_hspanU : span U = χ.ω.width - cf.val)
      (_hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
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
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, hcorner⟩ :=
    mixed_owner_package_forward_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf
      hunit
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  have hunch := mixed_first_edge_unchanged_of_pair hχ hW hI hNF hH hs hNH (d := χ.ω.width - cf.val)
    (by omega) (by omega) U σ hmin h1 (hexact U hU hcN hwN hspanU hprime σ) hpair
  have hccF := mixed_corner_regular_forward_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hunit U hU hcN hwN hspanU hprime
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
    have h0 := mixed_band_stationary_above_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE hcut
      hcutr hcf hunit τ a b (by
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
/-- `mixed_cap_edge_ceiling_forward` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_cap_edge_ceiling_forward_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr))
    (hexact : ∀ (U : Diagram) (_hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (_hspanU : span U = χ.ω.width - cf.val)
      (_hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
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
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hpole' := mixed_cap_edge_pole_forward_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hunit hexact
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrd⟩ := mixed_source_owner_data_t0a hχ hW hc hI hph ht hF
    hNF hFTop hGr hAE hcut hcutr hcf hunit
  have hband := mixed_band_stationary_above_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hunit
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
    rw [hSf]; simp [Matrix.vecMulVec_apply, hi]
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
    rw [hSt]; simp [Matrix.vecMulVec_apply, hi]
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

set_option maxHeartbeats 6400000 in
/-- `mixed_c_hupper_forward` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_c_hupper_forward_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr))
    (hexact : ∀ (U : Diagram) (_hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (_hspanU : span U = χ.ω.width - cf.val)
      (_hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) (σ : Bool),
      occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 + 1 ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 =
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width - cf.val)
          (cellSchur U) χ.ω.width 0 + 1) :
    ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0 := by
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hrd⟩ := mixed_source_owner_data_t0a hχ hW hc hI hph ht hF
    hNF hFTop hGr hAE hcut hcutr hcf hunit
  have hband := mixed_band_stationary_above_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hunit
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
    rw [hSf]; simp [Matrix.vecMulVec_apply, hi]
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
    rw [hSt]; simp [Matrix.vecMulVec_apply, hi]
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
  have ceilM := mixed_cap_edge_ceiling_forward_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hunit hexact
  have hIfs0 : ∀ b : Fin (w + 1), noTailWindow (f false) 0 (w + 1) 0 b = 0 :=
    fun b => window_zero_first_row (f false) hfit0 (by simpa using (hcuts _ (by simp)).2.2) b
  have hIzf : ∀ b : Fin (w + 1), noTailWindow (h false) 0 (w + 1) 0 b = 0 := fun b => hIz false b
  have hIzt : ∀ b : Fin (w + 1), noTailWindow (h true) 0 (w + 1) 0 b = 0 := fun b => hIz true b
  have hrow0 := mixed_pivot_row0_above_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE hcut
    hcutr hcf hunit
  have hceilcorner : ∀ σ : Bool,
      oneTailBand (h σ) p w 1 cf (Fin.last w) = noTailWindow (h σ) 0 (w + 1) cf (Fin.last w) := by
    intro σ
    have h0 := ceilM σ cf (Fin.last w) hcf0 (by simp only [Fin.val_last]; omega)
    rw [Matrix.sub_apply, sub_eq_zero] at h0
    rw [band1]; exact h0
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, -⟩ := mixed_owner_package_forward_t0a hχ hW hc hI hph ht hF
    hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hunit
  obtain ⟨hD0d, hDhi, hDcap⟩ := mixed_c_pivots_forward_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH
    hHTop hAE hcut hcutr hcf hunit U hU hcN hwN hspanU hprime hceilcorner
  have hcutH : HasPhysicalSquareCutBefore H (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hcutHr : HasPhysicalSquareCutBefore (rotate H) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hPair := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hwp hM cF cFr cH cHr
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) w hcut)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) w hcutr)
    (OneTailActualCap.ofCut H w hcutH) (OneTailActualCap.ofCut (rotate H) w hcutHr)
  have hvan := BlockCorner.pair_support_below_of_vanish hw0 _ _ _ _ hPair hcf
    (fun a ha => (BlockCorner.unit_end_column _ hw0 hunit) a (by omega))
  have hXc : ∀ (R : NoTailRead N) (cap : OneTailActualCap R.diagram w),
      (∀ a : Fin (w + 1), a.val < cf.val →
        liveCapNormalized cap.physicalBoard.inverse cap.no_zero a (Fin.last w) = 0) →
      (liveCapNormalized cap.physicalBoard.inverse cap.no_zero).map inc = oneTailBand R p w 0 →
      ∀ a : Fin (w + 1), a.val < cf.val → noTailWindow R 0 (w + 1) a (Fin.last w) = 0 := by
    intro R cap hvanR hcm a ha
    have h1 := congrFun (congrFun hcm a) (Fin.last w)
    rw [hz0 R]
    refine Eq.trans h1.symm ?_
    exact (congrArg positiveRawEmbedding (hvanR a ha)).trans (map_zero _)
  have hXf := hXc (h false) (OneTailActualCap.ofCut H w hcutH) (fun a ha => (hvan a ha).1)
    (ordinary_one_tail_actual_cap_window_map (h false) hN hwp hM cH
      (OneTailActualCap.ofCut H w hcutH))
  have hXt := hXc (h true) (OneTailActualCap.ofCut (rotate H) w hcutHr) (fun a ha => (hvan a ha).2)
    (ordinary_one_tail_actual_cap_window_map (h true) hN hwp hM cHr
      (OneTailActualCap.ofCut (rotate H) w hcutHr))
  have hcuts2 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) :=
    fun D hD => ⟨(hcuts D hD).1, (hcuts D hD).2.1⟩
  have hsrc : ∀ i j : Fin (w + 1), i ≠ 0 →
      (noTailWindow (f false) p (w + 1) - noTailWindow (f false) 0 (w + 1)) i j = 0 ∧
      (noTailWindow (f true) p (w + 1) - noTailWindow (f true) 0 (w + 1)) i j = 0 :=
    fun i j hi => ⟨hsF i j hi, hsT i j hi⟩
  have hceilD : ∀ σ : Bool, ∀ i j : Fin (w + 1), 0 < i.val → i.val + (w - cf.val) ≤ j.val →
      noTailWindow (h σ) p (w + 1) i j = noTailWindow (h σ) 0 (w + 1) i j := by
    intro σ i j hi hij
    have := ceilM σ i j hi hij
    rw [Matrix.sub_apply, sub_eq_zero] at this
    exact this
  have hcd : cf.val + (w - cf.val) = w := by omega
  have hrows := symmetric_E_rows (w := w) (c := cf.val) (d := w - cf.val) hcd
    (noTailWindow (h false) p (w + 1)) (noTailWindow (h false) 0 (w + 1))
    (noTailWindow (h true) p (w + 1)) (noTailWindow (h true) 0 (w + 1))
    (noTailWindow (f false) p (w + 1)) (noTailWindow (f false) 0 (w + 1))
    (noTailWindow (f true) p (w + 1)) (noTailWindow (f true) 0 (w + 1))
    (symmetric_hedge h f hEq hpos (Fin.last w) (by simp [Fin.last]; omega) ha hcuts2)
    hsrc hpair
    (fun i j hij => by
      by_cases hi : i = 0
      · simp [dropFirstRow, hi]
      · simp only [dropFirstRow, hi, ↓reduceIte, Matrix.of_apply]
        exact ceilM false i j (Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))) hij)
    (fun a b ha hb => by
      have ha' : a = cf := Fin.ext ha
      have hb' : b = Fin.last w := Fin.ext hb
      rw [ha', hb']
      have h0 := hDcap
      change (oneTailBand (h false) p w 1 - oneTailBand (h true) p w 1) cf (Fin.last w) ≠ 0 at h0
      simpa only [band1, Matrix.sub_apply] using h0)
    (fun a b ha hb => by
      have hb' : b = Fin.last w := Fin.ext hb
      by_cases ha0 : a = 0
      · have h0 := hDhi b (by rw [hb]; omega)
        change (oneTailBand (h false) p w 1 - oneTailBand (h true) p w 1) 0 b = 0 at h0
        rw [ha0, hb']
        rw [hb'] at h0
        simpa only [band1, Matrix.sub_apply] using h0
      · have hapos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha0 (Fin.ext h0))
        have eF := hceilD false a (Fin.last w) hapos (by simp [Fin.last]; omega)
        have eT := hceilD true a (Fin.last w) hapos (by simp [Fin.last]; omega)
        rw [hb', Matrix.sub_apply, eF, eT, hXf a ha, hXt a ha, sub_zero])
  have hsup : ∀ b : Fin (w + 1), w - cf.val < b.val →
      noTailWindow (h false) p (w + 1) 0 b = 0 ∧ noTailWindow (h true) p (w + 1) 0 b = 0 ∧
        noTailWindow (f true) p (w + 1) 0 b = 0 ∧ noTailWindow (f false) p (w + 1) 0 b = 0 := by
    intro b hb
    have hb' : w - cf.val < b.val := by omega
    obtain ⟨e1, e2⟩ := hrow0 b hb'
    change oneTailBand (h false) p w 1 0 b = 0 at e1
    change oneTailBand (h true) p w 1 0 b = 0 at e2
    refine ⟨by rw [← band1]; exact e1, by rw [← band1]; exact e2, ?_, ?_⟩
    · have := hcs 0 b (by simpa using hb)
      rw [Matrix.sub_apply, hIzs b, sub_zero] at this
      exact this
    · have := hsFa b hb
      rw [Matrix.sub_apply, hIfs0 b, sub_zero] at this
      exact this
  have hcdne : noTailWindow (h false) p (w + 1) 0 ⟨w - cf.val, by omega⟩ -
      noTailWindow (h true) p (w + 1) 0 ⟨w - cf.val, by omega⟩ ≠ 0 := by
    have := hD0d
    change (oneTailBand (h false) p w 1 - oneTailBand (h true) p w 1) 0
      ⟨w - cf.val, by omega⟩ ≠ 0 at this
    simpa only [band1, Matrix.sub_apply] using this
  have hN1 : 1 < N + 1 := by omega
  have hcutLp : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p := fun D hD => (hcuts D hD).1
  have hcutRp : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) := fun D hD => (hcuts D hD).2.1
  have hcutL0 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram 0 := fun D _ => cut0 D
  have hcutR0 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (0 + (w + 1)) := fun D hD => by
    simpa using (hcuts D hD).2.2
  have hdle : w - cf.val ≤ w := by omega
  have hmain := compensated_strict_lower_fr (w := w) (d := w - cf.val) hdle
    (noTailWindow (h false) p (w + 1)) (noTailWindow (h false) 0 (w + 1))
    (noTailWindow (h true) p (w + 1)) (noTailWindow (h true) 0 (w + 1))
    (noTailWindow (f false) p (w + 1)) (noTailWindow (f false) 0 (w + 1))
    (noTailWindow (f true) p (w + 1)) (noTailWindow (f true) 0 (w + 1))
    hIzf hIzt hIfs0 hIzs hsF hsT hpair
    (fun i j hij => by
      by_cases hi : i = 0
      · simp [dropFirstRow, hi]
      · simp only [dropFirstRow, hi, ↓reduceIte, Matrix.of_apply]
        exact ceilM false i j (Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))) hij)
    hrows hsup hcdne
    (fun v hv => mixM_pair_of _ _ _ _ _ _ _ _ ⟨v, by omega⟩ ⟨w - cf.val, by omega⟩
      (cap_self_pair h f hEq (a := p) ha hcutLp hcutRp v (w - cf.val) hdle hd0)
      (cap_self_pair h f hEq (a := 0) hfit0 hcutL0 hcutR0 v (w - cf.val) hdle hd0)
      (cap_edge_entM_pair h f hEq hpos ⟨w - cf.val, by omega⟩ ha hcuts2)
      (cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2))
    (fun v hv => by
      rcases Nat.eq_zero_or_pos v with hv0 | hvpos
      · subst hv0
        exact mixM_pair_of _ _ _ _ _ _ _ _ ⟨0, by omega⟩ ⟨0, by omega⟩
          (cap_self_pair_zero h f hEq (a := p) ha hN1 hcutLp hcutRp)
          (cap_self_pair_zero h f hEq (a := 0) hfit0 hN1 hcutL0 hcutR0)
          (cap_edge_entM_pair h f hEq hpos ⟨0, by omega⟩ ha hcuts2)
          (cap_edge_entM_pair h f hEq hpos ⟨0, by omega⟩ ha hcuts2)
      · exact mixM_pair_of _ _ _ _ _ _ _ _ ⟨v, by omega⟩ ⟨v, by omega⟩
          (cap_self_pair h f hEq (a := p) ha hcutLp hcutRp v v (by omega) hvpos)
          (cap_self_pair h f hEq (a := 0) hfit0 hcutL0 hcutR0 v v (by omega) hvpos)
          (cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2)
          (cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2))
    (fun v hv => by
      have hh := cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2
      have := congrFun (congrFun hh 0) ⟨w - cf.val, by omega⟩
      simpa only [entE_eq_entM, Matrix.add_apply] using this)
    (fun v hv => by
      have hh := cap_edge_entM_pair h f hEq hpos ⟨v, by omega⟩ ha hcuts2
      have := congrFun (congrFun hh 0) ⟨v, by omega⟩
      simpa only [entE_eq_entM, Matrix.add_apply] using this)
  intro i k hi hik
  have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext h0))
  have := hmain i k (by exact_mod_cast hik)
  simp only [dropFirstRow, hi, ↓reduceIte, Matrix.of_apply] at this
  simpa only [oneTailBand, Nat.zero_mul, Nat.one_mul] using this

set_option maxHeartbeats 3200000 in
/-- `mixed_c_marked_gradient_of_excluded_forward` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_c_marked_gradient_of_excluded_forward_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 3 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr))
    (hMarkedExcluded : BalancedOffsetExcluded
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))
      (span χ.D - 1) (χ.ω.width - cf.val)) :
    ∃ grad : ℕ → CohField,
      (∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q) ∧
      (∀ q, χ.ω.width < q → grad q = 0) ∧
      (∀ B, B ≤ χ.ω.width → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
        BalancedOffsetExcluded
          (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) B) := by
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  classical
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime hF hNF hcut hcf
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := mixed_owner_spec_t0a hχ hW hc hI hph ht hF hNF
    hFTop hH hs hNH hHTop hAE hcut hcutr hcf hunit U hU hcN hwN hspanU hprime
  have hsum := mixed_cap_bit_sum_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hcut hcutr hcf hunit U hU hcN hwN hspanU hprime
  obtain ⟨-, hYint, -⟩ := mixed_c_source_window_increments_of_caps_t0a hχ hW hc hI hph ht hF hNF hFTop
    hGr hAE hcut hcutr hcf hunit
  obtain ⟨hXint, -, -⟩ := mixed_c_source_window_increments_of_caps_t0a hχ hW hc hI hph ht hF hNF hFTop
    hGr hAE hcut hcutr hcf hunit
  have hstat := mixed_mate_stationary_above_offset_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hunit
  have hmax : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - cf.val := by omega
  try rw [hmax] at hstat
  have hor := mixed_occupancy_oriented hχ hW hI hF hNF hFTop hH hs hNH hHTop (χ.ω.width - cf.val)
    (by omega) (by omega) (fun j hj a b hab => hstat j hj a b hab) hXint hYint r y hrS hyS hr0 hy0
    hrs hys U hU hspec (fun h1 h2 => by
      have e : (⟨χ.ω.width - (χ.ω.width - cf.val), h1⟩ : Fin (N + 1)) = ⟨cf.val, hcN⟩ :=
        Fin.ext (by simp only; omega)
      rw [e]; exact hsum)
  obtain ⟨σ, -, -, -, -, hcor0⟩ := hor
  obtain ⟨-, hd0, hdw, hspanU', cU, hall⟩ := hspec
  have hrow := mixed_pivot_row0_above_sites_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hunit
  have hsrc := mixed_c_source_marked_const hχ hW hc hI hph hF hNF hAE
  obtain ⟨hzero, hnz⟩ := mixed_marked_connection_data hχ hW hI hF hNF hH hs hNH hM3 hsrc hd0 hdw U
    hU hspanU' cU (fun h1 h2 => (hall h1 h2).1) σ hcor0 (fun s' hs1 hsM τ b hb => by
      have hb' : χ.ω.width - cf.val < b.val := by omega
      cases τ
      · exact (hrow s' hs1 (by omega) b hb').1
      · exact (hrow s' hs1 (by omega) b hb').2)
  refine ⟨fun q =>
    ((noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
      (noTailConnection (oneTailOriginalRead H hH hNH false)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0)) / 2, ?_, ?_, ?_⟩
  · intro q
    field_simp
  · intro q hq
    have hz : ∀ (e : ℕ), (∀ τ : Bool, HasPhysicalSquareCutBefore
        (oneTailOriginalRead H hH hNH τ).diagram (e + χ.ω.width + 1)) →
        noTailConnection (oneTailOriginalRead H hH hNH false) e q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) e q 0 = 0 := by
      intro e he
      rw [noTailConnection_zero_of_cut _ hq (he false), noTailConnection_zero_of_cut _ hq (he true),
        sub_zero]
    have hGrid : ∀ τ : Bool,
        OrdinaryRibbonGridCuts (oneTailOriginalRead H hH hNH τ).diagram (span χ.D)
          χ.ω.period.toNat χ.ω.width := by
      intro τ; cases τ
      · exact cH
      · exact cHr
    simp only
    rw [hz (1 * χ.ω.period.toNat) (fun τ => by simpa using (hGrid τ).2 1 (by omega)),
      hz ((span χ.D - 1 - 1) * χ.ω.period.toNat)
        (fun τ => (hGrid τ).2 (span χ.D - 1 - 1) (by omega))]
    simp
  · intro B hB hne habove
    have hBd : B = χ.ω.width - cf.val := by
      by_contra hBd
      rcases lt_or_gt_of_ne hBd with hlt' | hgt
      · apply hnz
        have h0 := habove (χ.ω.width - cf.val) hlt'
        simp only at h0
        have := h0
        field_simp at this
        linear_combination this
      · apply hne
        have h1 := hzero 1 le_rfl (by omega) B hgt
        have h2 := hzero (span χ.D - 1 - 1) (by omega) (by omega) B hgt
        simp only
        rw [h1, h2]
        simp
    subst hBd
    exact hMarkedExcluded

set_option maxHeartbeats 3200000 in
/-- `mixed_marked_return_forward` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_marked_return_forward_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM2 : 2 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)) :
    ∃ (turn : Bool) (s' t' : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      0 ≤ t' ∧ t' < s' ∧ s' ≤ (χ.ω.width : ℤ) ∧ MixedMarkedFlagProfile X Y χ.ω.width ∧
      s' ∉ Y ∧ t' ∈ Y ∧
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width (span χ.D)
        s' t' X Y live := by
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  classical
  have hexact := mixed_hexact_of_lists_forward hχ hW hI hF hNF hH hs hNH hcut hcutr hcf
    (fun U hU hcN hwN hspanU hprime =>
      mixed_lists_of_cap_head_forward hχ hW hI hph hF hNF hcut hcf U hU hcN hwN hspanU hprime
        (fun {a} h1 h2 =>
          mixed_cap_head_starts_forward_t0a hχ hW hc hI hph ht hF hNF hFTop hAE hcut hcutr hcf hunit U hU hcN hwN hspanU hprime h1 h2))
  have hupper := mixed_c_hupper_forward_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE hcut
    hcutr hcf hunit hexact
  by_cases hM3 : 3 ≤ span χ.D
  · obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, -⟩ :=
      mixed_owner_package_forward_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf
        hunit
    have hint := mixed_occupancy_interior_stationary_of_pair hχ hW hI hNF hH hs hNH
      (d := χ.ω.width - cf.val) (by have := hcf.lt; omega) (by have := hcf.pos; omega) U σ hmin h1
      (hexact U hU hcN hwN hspanU hprime σ) hpair
    have hexcl := mixed_marked_exclusion hχ hW hc hI hph hF hNF hH hs hNH hAE
      (d := χ.ω.width - cf.val) (by have := hcf.lt; omega) (by have := hcf.pos; omega) U hU hspanU
      hint (mixed_corner_regular_forward_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE hcut
        hcutr hcf hunit U hU hcN hwN hspanU hprime)
    obtain ⟨grad, hBias, hgz, hex⟩ := mixed_c_marked_gradient_of_excluded_forward_t0a hχ hW hc hI hph ht
      hF hNF hFTop hH hs hNH hHTop hAE hM3 hcut hcutr hcf hunit hexcl
    obtain ⟨-, hstat⟩ := mixed_c_stationary_inputs_of_gradient hχ hW hc hI hph hF hNF hH hs hNH hAE
      hM3 grad hBias hgz hex
    have hAll := mixed_c_marked_stationary_of_gradient hχ hW hc hI hph hF hNF hH hs hNH hAE grad
      hBias hgz hex
    exact mixed_marked_return_of_upper hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE (by omega) hstat
      hAll
      hupper
  · have hMeq : span χ.D = 2 := by omega
    have hpred : span χ.D - 1 = 1 := by omega
    refine mixed_marked_return_of_upper hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE hM2 ?_ ?_ hupper
    · rw [hpred]
    · intro σ j k hj hjM hk hkM x y hxy
      have h1 : j = 1 := by omega
      have h2 : k = 1 := by omega
      subst h1 h2
      rfl

set_option maxHeartbeats 6400000 in
/-- `mixed_private_excluded_forward` at \(t=0\): the turned first cap ends in a unit (`UnitEnd`) in place of a reader start. -/
theorem mixed_private_excluded_forward_t0a {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : t = 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 2 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hunit : UnitEnd (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr)) :
    BalancedGradientExcluded χ.ω χ.D H hH hNH (privateAvgGradient χ H hH hNH) := by
  obtain ⟨ct, hctw⟩ : ∃ ct : Fin (χ.ω.width + 1), ct.val = χ.ω.width :=
    ⟨⟨χ.ω.width, by omega⟩, rfl⟩
  have htf : t < (cf.val : ℤ) := by have := hcf.pos; omega
  have hst : (χ.ω.width : ℤ) - s < ct.val := by have := hph.1; omega
  have hlt : cf.val < ct.val := by have := hcf.lt; omega
  classical
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime hF hNF hcut hcf
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := mixed_owner_spec_t0a hχ hW hc hI hph ht hF hNF
    hFTop hH hs hNH hHTop hAE hcut hcutr hcf hunit U hU hcN hwN hspanU hprime
  have hsum := mixed_cap_bit_sum_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hcut hcutr hcf hunit U hU hcN hwN hspanU hprime
  obtain ⟨-, hYint, -⟩ := mixed_c_source_window_increments_of_caps_t0a hχ hW hc hI hph ht hF hNF hFTop
    hGr hAE hcut hcutr hcf hunit
  obtain ⟨hXint, -, -⟩ := mixed_c_source_window_increments_of_caps_t0a hχ hW hc hI hph ht hF hNF hFTop
    hGr hAE hcut hcutr hcf hunit
  have hstat := mixed_mate_stationary_above_offset_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hunit
  have hmax : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - cf.val := by omega
  try rw [hmax] at hstat
  have hor := mixed_occupancy_oriented hχ hW hI hF hNF hFTop hH hs hNH hHTop (χ.ω.width - cf.val)
    (by omega) (by omega) (fun j hj a b hab => hstat j hj a b hab) hXint hYint r y hrS hyS hr0 hy0
    hrs hys U hU hspec (fun h1 h2 => by
      have e : (⟨χ.ω.width - (χ.ω.width - cf.val), h1⟩ : Fin (N + 1)) = ⟨cf.val, hcN⟩ :=
        Fin.ext (by simp only; omega)
      rw [e]; exact hsum)
  obtain ⟨σ, h1, -, hmin, -, hcor0⟩ := hor
  obtain ⟨-, hd0, hdw, hspanU', cU, hall⟩ := hspec
  have hrow := mixed_pivot_row0_above_sites_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hunit
  have hsrc := mixed_c_source_marked_const hχ hW hc hI hph hF hNF hAE
  obtain ⟨hzero, hnz, hsite⟩ := mixed_marked_connection_data_J hχ hW hI hF hNF hH hs hNH hM3 hsrc
    hd0 hdw U hU hspanU' cU (fun h1 h2 => (hall h1 h2).1) σ hcor0
    (fun s' hs1 hsM τ b hb => by
      have hb' : χ.ω.width - cf.val < b.val := by omega
      cases τ
      · exact (hrow s' hs1 (by omega) b hb').1
      · exact (hrow s' hs1 (by omega) b hb').2) (span χ.D - 1) (by omega) le_rfl
  have hexact := mixed_hexact_of_lists_forward hχ hW hI hF hNF hH hs hNH hcut hcutr hcf
    (fun U hU hcN hwN hspanU hprime =>
      mixed_lists_of_cap_head_forward hχ hW hI hph hF hNF hcut hcf U hU hcN hwN hspanU hprime
        (fun {a} h1 h2 =>
          mixed_cap_head_starts_forward_t0a hχ hW hc hI hph ht hF hNF hFTop hAE hcut hcutr hcf hunit U hU hcN hwN hspanU hprime h1 h2))
  have hab := mixed_occ_gap_of_owner hχ hW hI hH hs hNF hNH (d := χ.ω.width - cf.val)
    (by omega) (by omega) U σ h1 hmin
  have hcorner := mixed_corner_regular_forward_t0a hχ hW hc hI hph ht hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hunit U hU hcN hwN hspanU hprime
  have h2p : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  have hfit : χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by omega
  refine private_excluded_of_owner hχ hW hI hF hNF hH hs hNH
    (balanced_grid_data_of_mixed_chart hχ hW hc hI hph hH hs hNF hNH) hs
    (d := χ.ω.width - cf.val) (by omega) (by omega) U hU hspanU' cU σ
    (hexact U hU hcN hwN hspanU hprime σ hab) ?_ hsite hzero hnz
  intro P hP cS hne
  obtain ⟨z, hz⟩ := hcorner P hP cS hne
  refine ⟨z, ?_⟩
  rw [hz, conn_eq_window hH hNH false hfit (by omega), conn_eq_window hH hNH true hfit (by omega)]
  simp only [Matrix.sub_apply]

end SkewRestorationBash
