/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceCorners
import SkewRestorationBash.Exit.OneTailFirstRowBits
import SkewRestorationBash.Exit.OneTailReaderUnique
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveCorner

/-!
# Both readings of the mate carry the spanning zero head at every all-east marked band

In the all-east two-tail mark with a spanning zero board `Z` (both coarse bits zero at a pin `k`),
the corner of each source band is `-(panelMonic Z)⁻¹` in both readings.  The paired sum of the
mate's two corners at the pin is therefore `-2 (panelMonic Z)⁻¹`.  Cleared by the monic of the
prime of `Z` (span `w`), each corner has residue minus the placed-prime indicator, so the two
indicators sum to two: both readings of the mate have a placed copy of the prime of `Z` at the top
corner of the band.

The paper (`rs:spanning-zero`): "At every interior reflected pair the one full-band upper corner is
\(-2/\chi_Z\). Its two negative normalized monic terms cannot cancel with a distinct affine pole;
both actual sides are therefore complete connected components of exact whole \(s_Z\)".

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

/-- The corner of a band is the raw corner. -/
theorem band_corner_eq_raw {N : ℕ} (R : NoTailRead N) {p w k : ℕ} (hk : k * p + (w + 1) ≤ N + 1)
    (c₀ : HasPhysicalSquareCutBefore R.diagram (k * p))
    (c₁ : HasPhysicalSquareCutBefore R.diagram (k * p + (w + 1))) :
    oneTailBand R p w k 0 (Fin.last w) =
      ordinaryPrivateRaw R (strideWindow hk 0) (strideWindow hk (Fin.last w)) := by
  obtain ⟨hg, hwin⟩ := ordinary_private_raw_window R hk c₀ c₁
  have h1 := normalizedInverse_toeplitzGaugeUnit_last_inv hg
    ((ordinaryPrivateRaw R).submatrix (strideWindow hk) (strideWindow hk)) 0
    (fun b hb => absurd hb (Fin.not_lt_zero b))
  have e : oneTailBand R p w k = noTailWindow R (k * p) (w + 1) := rfl
  rw [e, hwin, h1]
  rfl

set_option maxHeartbeats 1600000 in
/-- **Both readings of the mate carry the prime of the spanning zero board at an all-east band.**
At an interior pin `k` where both coarse source bits are zero, the top corner of the band at `k`
of each reading of the mate is the corner of a placed copy of the prime of the spanning zero board
`Z`, of span `w`. -/
theorem tts_allEast_mate_placed {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) {k : ℕ} (hk : 0 < k) (hkM : k < span χ.D)
    (hz0 : ordinarySourceLiveBit χ.D k = false)
    (hz1 : ordinarySourceLiveBit (rotate χ.D) k = false) :
    ∀ σ : Bool, ∃ (hkp : k * χ.ω.period.toNat < N + 1)
      (hkw : k * χ.ω.period.toNat + χ.ω.width < N + 1),
      OrdinaryPlacedPrivatePrime (oneTailOriginalRead H hH hNH σ) ⟨k * χ.ω.period.toNat, hkp⟩
        ⟨k * χ.ω.period.toNat + χ.ω.width, hkw⟩
        (SkewGluing.cellSchur (spZ χ.ω s t hTT.2.2)) := by
  classical
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hfit : k * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show k + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hkp : k * χ.ω.period.toNat < N + 1 := by omega
  have hkw : k * χ.ω.period.toNat + χ.ω.width < N + 1 := by omega
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  set Z := spZ χ.ω s t hTT.2.2 with hZdef
  have hsrc := tts_source_corner_values hχ hW hHH hI hph hTT hF hNF hN hk hkM
  simp only [hz0, hz1, Bool.false_eq_true, ite_false] at hsrc
  obtain ⟨s0, s1⟩ := hsrc
  let h := oneTailOriginalRead H hH hNH
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hpair : oneTailBand (h false) χ.ω.period.toNat χ.ω.width k 0 (Fin.last χ.ω.width) +
      oneTailBand (h true) χ.ω.period.toNat χ.ω.width k 0 (Fin.last χ.ω.width) =
      oneTailBand (f false) χ.ω.period.toNat χ.ω.width k 0 (Fin.last χ.ω.width) +
      oneTailBand (f true) χ.ω.period.toNat χ.ω.width k 0 (Fin.last χ.ω.width) := by
    rw [oneTailBand_eq_window _ k hfit, oneTailBand_eq_window _ k hfit,
      oneTailBand_eq_window _ k hfit, oneTailBand_eq_window _ k hfit]
    exact congrFun (congrFun (congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      X.submatrix (strideWindow hfit) (strideWindow hfit)) hEq) 0) (Fin.last χ.ω.width)
  have hGrid : ∀ σ : Bool, OrdinaryRibbonGridCuts (h σ).diagram (span χ.D) χ.ω.period.toNat
      χ.ω.width := by
    intro σ; cases σ
    · exact cH
    · exact cHr
  have hcuts : ∀ σ : Bool, HasPhysicalSquareCutBefore (h σ).diagram (k * χ.ω.period.toNat) ∧
      HasPhysicalSquareCutBefore (h σ).diagram (k * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    intro σ
    refine ⟨(hGrid σ).1 k hk (by omega), ?_⟩
    have := (hGrid σ).2 k hkM
    rwa [show k * χ.ω.period.toNat + χ.ω.width + 1 =
      k * χ.ω.period.toNat + (χ.ω.width + 1) by omega] at this
  have hcutsF : ∀ σ : Bool, HasPhysicalSquareCutBefore (f σ).diagram (k * χ.ω.period.toNat) ∧
      HasPhysicalSquareCutBefore (f σ).diagram (k * χ.ω.period.toNat + (χ.ω.width + 1)) := by
    intro σ
    have g : OrdinaryRibbonGridCuts (f σ).diagram (span χ.D) χ.ω.period.toNat χ.ω.width := by
      cases σ
      · exact cF
      · exact cFr
    refine ⟨g.1 k hk (by omega), ?_⟩
    have := g.2 k hkM
    rwa [show k * χ.ω.period.toNat + χ.ω.width + 1 =
      k * χ.ω.period.toNat + (χ.ω.width + 1) by omega] at this
  have hhR : ∀ σ : Bool, IsConnectedSkew (h σ).diagram := by
    intro σ; cases σ
    · simpa [h, oneTailOriginalRead] using hH
    · simpa [h, oneTailOriginalRead] using isConnectedSkew_rotate hH
  have hrawF := fun σ => band_corner_eq_raw (h σ) hfit (hcuts σ).1 (hcuts σ).2
  have hspanZ : CornerGluing.span Z = χ.ω.width := hZs
  let cZ : SelectedCoordinate Z hZc := (exists_selectedCoordinate hZc).some
  have hmon : privatePhysicalLocal cZ (selectedBirthMonic cZ) =
      noTailPanelMonic (cellProfile Z).2 :=
    ordinary_selected_private_monic cZ _
      ((SkewRibbonPeriod.cellSchur_eq_corner hZc).symm.trans (cellSchur_of_isConnectedSkew hZc))
  have hkp0 : 0 < k * χ.ω.period.toNat := by
    have : 0 < χ.ω.period.toNat := by omega
    exact Nat.mul_pos hk this
  have hres : ∀ σ : Bool, ∃ z : cZ.RegularRing, privatePhysicalLocal cZ z =
      privatePhysicalLocal cZ (selectedBirthMonic cZ) *
        ordinaryPrivateRaw (h σ) ⟨k * χ.ω.period.toNat, hkp⟩
          ⟨k * χ.ω.period.toNat + χ.ω.width, hkw⟩ ∧
      cZ.regularResidue z = if OrdinaryPlacedPrivatePrime (h σ) ⟨k * χ.ω.period.toNat, hkp⟩
        ⟨k * χ.ω.period.toNat + χ.ω.width, hkw⟩ (CornerGluing.cellSchur Z hZc.1)
        then -1 else 0 := fun σ =>
    ordinary_private_raw_span_residue cZ (h σ) (hhR σ) ⟨k * χ.ω.period.toNat, hkp⟩
      ⟨k * χ.ω.period.toNat + χ.ω.width, hkw⟩ hkp0 (by simp only [hspanZ])
  obtain ⟨zf, hzf, hrf⟩ := hres false
  obtain ⟨zt, hzt, hrt⟩ := hres true
  have hmne : noTailPanelMonic (cellProfile Z).2 ≠ 0 := noTailPanelMonic_ne_zero _
  have hsumraw : ordinaryPrivateRaw (h false) ⟨k * χ.ω.period.toNat, hkp⟩
        ⟨k * χ.ω.period.toNat + χ.ω.width, hkw⟩ +
      ordinaryPrivateRaw (h true) ⟨k * χ.ω.period.toNat, hkp⟩
        ⟨k * χ.ω.period.toNat + χ.ω.width, hkw⟩ =
      -2 * (noTailPanelMonic (cellProfile Z).2)⁻¹ := by
    have e0 := hrawF false
    have e1 := hrawF true
    have hidx : ∀ σ : Bool, ordinaryPrivateRaw (h σ) (strideWindow hfit 0)
        (strideWindow hfit (Fin.last χ.ω.width)) =
        ordinaryPrivateRaw (h σ) ⟨k * χ.ω.period.toNat, hkp⟩
          ⟨k * χ.ω.period.toNat + χ.ω.width, hkw⟩ := fun σ => rfl
    rw [hidx] at e0 e1
    rw [← e0, ← e1, hpair, s0, s1]
    ring
  have hloc : privatePhysicalLocal cZ (zf + zt) = -2 := by
    rw [map_add, hzf, hzt, ← mul_add, hsumraw, hmon]
    calc noTailPanelMonic (cellProfile Z).2 * (-2 * (noTailPanelMonic (cellProfile Z).2)⁻¹)
        = -2 * (noTailPanelMonic (cellProfile Z).2 * (noTailPanelMonic (cellProfile Z).2)⁻¹) := by
          ring
      _ = -2 := by rw [mul_inv_cancel₀ hmne, mul_one]
  have hzz : zf + zt = -2 := by
    apply private_physical_local_injective cZ
    rw [hloc, map_neg, map_ofNat]
  have hresum := congrArg cZ.regularResidue hzz
  rw [map_add, hrf, hrt] at hresum
  have h2 : cZ.regularResidue (-2 : cZ.RegularRing) = -2 := by rw [map_neg, map_ofNat]
  rw [h2] at hresum
  have hπ : CornerGluing.cellSchur Z hZc.1 = SkewGluing.cellSchur Z :=
    (SkewRibbonPeriod.cellSchur_eq_corner hZc).symm
  intro σ
  refine ⟨hkp, hkw, ?_⟩
  by_contra hno
  have hbad : ∀ (P Q : Prop) [Decidable P] [Decidable Q], ¬ P →
      ((if P then (-1 : OtherField cZ.top) else 0) + (if Q then -1 else 0) = -2) → False := by
    intro P Q _ _ hP h
    by_cases hQ : Q <;> simp [hP, hQ] at h <;> norm_num at h
  cases σ
  · rw [← hπ] at hno
    exact hbad _ _ hno hresum
  · rw [← hπ] at hno
    have := hresum
    rw [add_comm] at this
    exact hbad _ _ hno this

end SkewRestorationBash
