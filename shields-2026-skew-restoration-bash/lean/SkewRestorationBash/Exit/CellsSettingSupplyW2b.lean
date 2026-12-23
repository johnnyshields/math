/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFrameNativeW2
import SkewRestorationBash.Exit.CellsSinglyFreeCarried
import SkewRestorationBash.Exit.CellsDoubleFreeCarried

/-!
# The carried bodies and the exit from the supply split by both source bits

The chain of `Exit.CellsSettingSupplyW` for frames whose absence of bad grids is the statement of
`CellsFrameNativeW2`: window equality when the source and its half-turn have bit zero at the grid,
flags when one of them has bit one.  `CellsSettingSupplyW'` is the supply of such frames, and
`topologyChartExitAt_cells_of_supplyW'` the exit from it.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

local notation "PS" => PowerSeries CohField

set_option maxHeartbeats 1600000 in
/-- **The singly-free head and seam words of a carried mark, from a frame.**  `ω` has the case
and the overlap words of the frame's mark `η`, the same period and width, and the same phases.  The
frame theorem gives the flags of the free head against the native tables of `η`; those tables are
the tables of `ω`, so `H` has the head words and the seam words of `ω`. -/
theorem carried_singly_free_of_frameW' {ω η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameNativeW2 η s t C H)
    (hω : ω.IsLegalNonempty) (hphω : ω.IsPhases s t) (hper : ω.period = η.period)
    (hwid : ω.width = η.width) (hcase : ω.case = η.case)
    (hW : ∀ x : ℤ, 0 ≤ x → x ≤ η.width → Xw ω.W x = Xw η.W x ∧ Yw ω.W x = Yw η.W x)
    {g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (h1 : ¬ PlacedPositiveComponent (chartBeta H) ((g - 1) * ω.period.toNat)
      ((g - 1) * ω.period.toNat + (ω.period.toNat + ω.width)))
    (h2 : ¬ PlacedPositiveComponent (chartBeta H) (g * ω.period.toNat)
      (g * ω.period.toNat + (ω.period.toNat + ω.width)))
    (hopp : PlacedPositiveComponent (chartBeta (rotate H)) (g * ω.period.toNat)
        (g * ω.period.toNat + (ω.period.toNat + ω.width)) ∨
      PlacedPositiveComponent (chartBeta (rotate H)) ((g - 1) * ω.period.toNat)
        ((g - 1) * ω.period.toNat + (ω.period.toNat + ω.width))) :
    CellsHeadWordsAt H ω s t g ∧
      ((0 ∉ holesB ω.case s t → Xw H ((g : ℤ) * ω.period) = Xw ω.E ω.period) ∧
       (0 ∉ holesA ω.case s t → Yw H ((g : ℤ) * ω.period) = Yw ω.E ω.period)) := by
  have hp' : ω.period.toNat = η.period.toNat := by rw [hper]
  rw [hp', hwid] at h1 h2 hopp
  have hF := hη.1.isConnectedSkew_compose hC
  have hFr := isConnectedSkew_rotate hF
  have hHr := isConnectedSkew_rotate hH
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  have hwp : η.width < η.period.toNat := by
    have h : (η.width : ℤ) < η.period := hη.1.2.2.1.2
    have := Int.toNat_of_nonneg hη.1.period_pos.le
    omega
  have hFSpan : span (η.compose C) = span C * η.period.toNat + η.width := by
    have hpc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.1.period_pos.le
    have h := MarkedInner.span_compose hC hη.1
    rw [← hpc] at h
    exact_mod_cast h
  have hHS := span_eq_of_cellSchur_eq hF hH hwhole
  have hn : span H = (span H - 1) + 1 := by have := span_pos hH; omega
  have hFT : (cellProfile (η.compose C)).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hF, hHS]; exact_mod_cast hn
  have hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hFr, span_rotate, hHS]; exact_mod_cast hn
  have hHT : (cellProfile H).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hH]; exact_mod_cast hn
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hHr, span_rotate]; exact_mod_cast hn
  have hfit : g * η.period.toNat + 0 + (η.width + 1) ≤ span H - 1 + 1 := by
    have : g * η.period.toNat + η.period.toNat ≤ span C * η.period.toNat := by
      have := Nat.mul_le_mul_right η.period.toNat (show g + 1 ≤ span C by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega
  obtain ⟨hspan, hfl⟩ := singly_free_core_flags hη hph hq hC hC₂ hdis hne hH hwhole D.toCore hg1
    hgC hFT hFrT hHT hHrT hfit h1 h2 hopp
  have hZ := NativeZeroTable.transfer (ω := ω) (η := η) hcase hW D.tableZ
  have hO := NativeOneTable.transfer (ω := ω) (η := η) hcase hW D.tableO
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hspan' : g * ω.period.toNat + η.width ≤ span H := by rw [hp']; exact hspan
  have hfl' : HeadFlagsAt H D.N g ω.period.toNat := by rw [hp']; exact hfl
  exact ⟨cellsHeadWordsAt_of_tables_w hH hω hphω hq' hwid (L := D.N) hZ hO hspan' hfl',
    cellsSeamWordsAt_of_tables hH hω hphω hq' hwid (L := D.N) hZ hO hspan' hfl'⟩

set_option maxHeartbeats 1600000 in
/-- **The double-free head and seam words of a carried mark, from a frame.**  `ω` has the case
and the overlap words of the frame's mark `η`, the same period and width, and the same phases.  The
frame theorem gives the flags of the free head against the native tables of `η`; those tables are
the tables of `ω`, so `H` has the head words and the seam words of `ω`. -/
theorem carried_double_free_of_frameW' {ω η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameNativeW2 η s t C H)
    (hω : ω.IsLegalNonempty) (hphω : ω.IsPhases s t) (hper : ω.period = η.period)
    (hwid : ω.width = η.width) (hcase : ω.case = η.case)
    (hW : ∀ x : ℤ, 0 ≤ x → x ≤ η.width → Xw ω.W x = Xw η.W x ∧ Yw ω.W x = Yw η.W x)
    {g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (h1 : ¬ PlacedPositiveComponent (chartBeta H) ((g - 1) * ω.period.toNat)
      ((g - 1) * ω.period.toNat + (ω.period.toNat + ω.width)))
    (h2 : ¬ PlacedPositiveComponent (chartBeta H) (g * ω.period.toNat)
      (g * ω.period.toNat + (ω.period.toNat + ω.width)))
    (h3 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) ((g - 1) * ω.period.toNat)
      ((g - 1) * ω.period.toNat + (ω.period.toNat + ω.width)))
    (h4 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (g * ω.period.toNat)
      (g * ω.period.toNat + (ω.period.toNat + ω.width))) :
    CellsHeadWordsAt H ω s t g ∧
      ((0 ∉ holesB ω.case s t → Xw H ((g : ℤ) * ω.period) = Xw ω.E ω.period) ∧
       (0 ∉ holesA ω.case s t → Yw H ((g : ℤ) * ω.period) = Yw ω.E ω.period)) := by
  have hp' : ω.period.toNat = η.period.toNat := by rw [hper]
  rw [hp', hwid] at h1 h2 h3 h4
  have hF := hη.1.isConnectedSkew_compose hC
  have hFr := isConnectedSkew_rotate hF
  have hHr := isConnectedSkew_rotate hH
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  have hwp : η.width < η.period.toNat := by
    have h : (η.width : ℤ) < η.period := hη.1.2.2.1.2
    have := Int.toNat_of_nonneg hη.1.period_pos.le
    omega
  have hFSpan : span (η.compose C) = span C * η.period.toNat + η.width := by
    have hpc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.1.period_pos.le
    have h := MarkedInner.span_compose hC hη.1
    rw [← hpc] at h
    exact_mod_cast h
  have hHS := span_eq_of_cellSchur_eq hF hH hwhole
  have hn : span H = (span H - 1) + 1 := by have := span_pos hH; omega
  have hFT : (cellProfile (η.compose C)).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hF, hHS]; exact_mod_cast hn
  have hHT : (cellProfile H).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hH]; exact_mod_cast hn
  have hfit : g * η.period.toNat + 0 + (η.width + 1) ≤ span H - 1 + 1 := by
    have : g * η.period.toNat + η.period.toNat ≤ span C * η.period.toNat := by
      have := Nat.mul_le_mul_right η.period.toNat (show g + 1 ≤ span C by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega
  obtain ⟨hspan, hfl⟩ := double_free_core2_flags_W2 hη hph hq hC hC₂ hdis hne hH hwhole
    D.toCore.toCore2 hg1 hgC hFT hHT hfit h1 h2 h3 h4
    (fun a b c d e f => D.noBadZero hFT hHT hg1 hgC a b c d e f)
    (fun a b c d e => D.noBadOne hFT hHT hg1 hgC a b c d e)
  have hZ := NativeZeroTable.transfer (ω := ω) (η := η) hcase hW D.tableZ
  have hO := NativeOneTable.transfer (ω := ω) (η := η) hcase hW D.tableO
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hspan' : g * ω.period.toNat + η.width ≤ span H := by rw [hp']; exact hspan
  have hfl' : HeadFlagsAt H D.N g ω.period.toNat := by rw [hp']; exact hfl
  exact ⟨cellsHeadWordsAt_of_tables_w hH hω hphω hq' hwid (L := D.N) hZ hO hspan' hfl',
    cellsSeamWordsAt_of_tables hH hω hphω hq' hwid (L := D.N) hZ hO hspan' hfl'⟩

/-- **The setting-level supply of native data.**  For every setting, carried mark `ω` and phases,
the native data of the frame of `ω`: the chart's own mark with its outer when `ω` has the chart's
case, phases and overlap words, and the half-turned mark with the half-turned outer when it has
those of the half-turned chart mark.  The two frames cannot both hold in general (the mate pairs
with one native read or the other), so the frame is selected by the carried mark. -/
def CellsSettingSupplyW' (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ → ∀ ω : MarkedInner,
    CellsMarkData H χ ω → CellsCarriedNative χ ω → ∀ s0 t0 : ℤ, χ.ω.IsPhases s0 t0 →
    1 ≤ χ.ω.width → ∀ s t : ℤ, ω.IsPhases s t →
    ((s = s0 ∧ t = t0 ∧ ω.case = χ.ω.case ∧
        (∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.width → Xw ω.W x = Xw χ.ω.W x ∧ Yw ω.W x = Yw χ.ω.W x) ∧
        CarriedWin1 χ H) →
      Nonempty (CellsFrameNativeW2 χ.ω s0 t0 χ.D H)) ∧
    ((s = χ.ω.widthZ - t0 ∧ t = χ.ω.widthZ - s0 ∧ ω.case = χ.ω.rotate.case ∧
        (∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.width →
          Xw ω.W x = Xw χ.ω.rotate.W x ∧ Yw ω.W x = Yw χ.ω.rotate.W x) ∧
        CarriedWin2 χ H) →
      Nonempty (CellsFrameNativeW2 χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) (rotate χ.D) H))

set_option maxHeartbeats 1600000 in
/-- The singly-free head words and the seam words for carried marks, from the supply. -/
theorem cellsSinglyFreeCarried_both_of_supplyW' {n : ℕ} (hsup : CellsSettingSupplyW' n)
    (F H : Diagram) (χ : Chart) (hset : CellsSetting n F H χ) (ω : MarkedInner)
    (hdata : CellsMarkData H χ ω) (hcar : CellsCarriedNative χ ω) (hw : 0 < ω.widthZ)
    (s t : ℤ) (hph : ω.HasPhases s t) (j : ℕ) (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (h1 : ¬ CellsStartsAt H ω (j - 1)) (h2 : ¬ CellsStartsAt H ω j)
    (hopp : CellsStartsAt (rotate H) ω (j - 1) ∨ CellsStartsAt (rotate H) ω j) :
    CellsHeadWordsAt H ω s t j ∧
      ((0 ∉ holesB ω.case s t → Xw H ((j : ℤ) * ω.period) = Xw ω.E ω.period) ∧
       (0 ∉ holesA ω.case s t → Yw H ((j : ℤ) * ω.period) = Yw ω.E ω.period)) := by
  have hset' := hset
  obtain ⟨hχ, hH, hs, hn, hk⟩ := hset
  obtain ⟨hproper, ⟨t1, ht⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hωl⟩ := hproper
  obtain ⟨hωleg, hper, hwid, -⟩ := id hdata
  have hq : 2 ≤ χ.ω.period := by
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by
      exact_mod_cast (show χ.IsProperLegal from ⟨hD, hD2, hE2, hωl⟩).two_le_period
    rw [(show χ.IsProperLegal from ⟨hD, hD2, hE2, hωl⟩).period_toNat] at hnat
    exact hnat
  have hwZ : ω.widthZ = χ.ω.widthZ := by
    change (ω.width : ℤ) = (χ.ω.width : ℤ); rw [hwid]
  have hw1 : 1 ≤ χ.ω.width := by
    have : (0 : ℤ) < ω.widthZ := hw
    rw [hwZ] at this
    change (0 : ℤ) < (χ.ω.width : ℤ) at this
    omega
  have hχN : χ.ω.IsLegalNonempty :=
    ⟨hωl, Finset.nonempty_iff_ne_empty.mpr (ne_empty_of_width_pos hωl hw1)⟩
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.exists_hasPhases' hωl
  have h0 : χ.ω.IsPhases s0 t0 :=
    (hasPhases_nonempty hωl (by change (0 : ℤ) < (χ.ω.width : ℤ); omega) hph0).2
  have hphω : ω.IsPhases s t := (hasPhases_nonempty hωleg hw hph).2
  obtain ⟨hωN, hfr⟩ := carried_frame_windows hdata hH hcar hw1 hχN h0 hphω
  have hsupω := hsup F H χ hset' ω hdata hcar s0 t0 h0 hw1 s t hphω
  have hwhole : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    rw [← hs, ht, cellSchur_translate]
    rfl
  have hdis := hk.2
  have hne := hk.1
  have hgC : j < span χ.D := hjM
  rcases hfr with ⟨hs1, ht1, hcase, hW, hwin⟩ | ⟨hs1, ht1, hcase, hW, hwin⟩
  · obtain ⟨D1⟩ := hsupω.1 ⟨hs1, ht1, hcase, hW, hwin⟩
    subst hs1 ht1
    exact (carried_singly_free_of_frameW' hχN h0 hq hD hD2 hdis hne hH hwhole D1 hωN hphω hper hwid
      hcase hW hj1 hgC h1 h2 hopp.symm)
  · obtain ⟨D2⟩ := hsupω.2 ⟨hs1, ht1, hcase, hW, hwin⟩
    subst hs1 ht1
    have hCr := isConnectedSkew_rotate hD
    obtain ⟨hdisr, hner⟩ := coarse_rotate_discrete hD hdis hne
    have hwholeR : cellSchur (χ.ω.rotate.compose (rotate χ.D)) = cellSchur H := by
      rw [MarkedInner.rotate_compose hD.2.1, cellSchur_rotate, hwhole]
    have hphr := hχN.isPhases_rotate h0
    have hwr : χ.ω.rotate.width = χ.ω.width := MarkedInner.width_rotate χ.ω
    exact (carried_singly_free_of_frameW' hχN.rotate hphr (by exact hq) hCr
      (by rw [Plan.MN.card_rotate]; exact hD2) hdisr hner hH hwholeR D2 hωN hphω
      (by rw [hper]; rfl) (by rw [hwid, hwr])  hcase
      (fun x hx0 hx1 => hW x hx0 (by rw [hwr] at hx1; exact hx1)) hj1
      (by rw [span_rotate]; exact hgC) h1 h2 hopp.symm)

set_option maxHeartbeats 1600000 in
/-- The double-free head words and the seam words for carried marks, from the supply. -/
theorem cellsDoubleFreeCarried_both_of_supplyW' {n : ℕ} (hsup : CellsSettingSupplyW' n)
    (F H : Diagram) (χ : Chart) (hset : CellsSetting n F H χ) (ω : MarkedInner)
    (hdata : CellsMarkData H χ ω) (hcar : CellsCarriedNative χ ω) (hw : 0 < ω.widthZ)
    (s t : ℤ) (hph : ω.HasPhases s t) (j : ℕ) (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (h1 : ¬ CellsStartsAt H ω (j - 1)) (h2 : ¬ CellsStartsAt H ω j)
    (h3 : ¬ CellsStartsAt (rotate H) ω (j - 1)) (h4 : ¬ CellsStartsAt (rotate H) ω j) :
    CellsHeadWordsAt H ω s t j ∧
      ((0 ∉ holesB ω.case s t → Xw H ((j : ℤ) * ω.period) = Xw ω.E ω.period) ∧
       (0 ∉ holesA ω.case s t → Yw H ((j : ℤ) * ω.period) = Yw ω.E ω.period)) := by
  have hset' := hset
  obtain ⟨hχ, hH, hs, hn, hk⟩ := hset
  obtain ⟨hproper, ⟨t1, ht⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hωl⟩ := hproper
  obtain ⟨hωleg, hper, hwid, -⟩ := id hdata
  have hq : 2 ≤ χ.ω.period := by
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by
      exact_mod_cast (show χ.IsProperLegal from ⟨hD, hD2, hE2, hωl⟩).two_le_period
    rw [(show χ.IsProperLegal from ⟨hD, hD2, hE2, hωl⟩).period_toNat] at hnat
    exact hnat
  have hwZ : ω.widthZ = χ.ω.widthZ := by
    change (ω.width : ℤ) = (χ.ω.width : ℤ); rw [hwid]
  have hw1 : 1 ≤ χ.ω.width := by
    have : (0 : ℤ) < ω.widthZ := hw
    rw [hwZ] at this
    change (0 : ℤ) < (χ.ω.width : ℤ) at this
    omega
  have hχN : χ.ω.IsLegalNonempty :=
    ⟨hωl, Finset.nonempty_iff_ne_empty.mpr (ne_empty_of_width_pos hωl hw1)⟩
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.exists_hasPhases' hωl
  have h0 : χ.ω.IsPhases s0 t0 :=
    (hasPhases_nonempty hωl (by change (0 : ℤ) < (χ.ω.width : ℤ); omega) hph0).2
  have hphω : ω.IsPhases s t := (hasPhases_nonempty hωleg hw hph).2
  obtain ⟨hωN, hfr⟩ := carried_frame_windows hdata hH hcar hw1 hχN h0 hphω
  have hsupω := hsup F H χ hset' ω hdata hcar s0 t0 h0 hw1 s t hphω
  have hwhole : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    rw [← hs, ht, cellSchur_translate]
    rfl
  have hdis := hk.2
  have hne := hk.1
  have hgC : j < span χ.D := hjM
  rcases hfr with ⟨hs1, ht1, hcase, hW, hwin⟩ | ⟨hs1, ht1, hcase, hW, hwin⟩
  · obtain ⟨D1⟩ := hsupω.1 ⟨hs1, ht1, hcase, hW, hwin⟩
    subst hs1 ht1
    exact (carried_double_free_of_frameW' hχN h0 hq hD hD2 hdis hne hH hwhole D1 hωN hphω hper hwid
      hcase hW hj1 hgC h1 h2 h3 h4)
  · obtain ⟨D2⟩ := hsupω.2 ⟨hs1, ht1, hcase, hW, hwin⟩
    subst hs1 ht1
    have hCr := isConnectedSkew_rotate hD
    obtain ⟨hdisr, hner⟩ := coarse_rotate_discrete hD hdis hne
    have hwholeR : cellSchur (χ.ω.rotate.compose (rotate χ.D)) = cellSchur H := by
      rw [MarkedInner.rotate_compose hD.2.1, cellSchur_rotate, hwhole]
    have hphr := hχN.isPhases_rotate h0
    have hwr : χ.ω.rotate.width = χ.ω.width := MarkedInner.width_rotate χ.ω
    exact (carried_double_free_of_frameW' hχN.rotate hphr (by exact hq) hCr
      (by rw [Plan.MN.card_rotate]; exact hD2) hdisr hner hH hwholeR D2 hωN hphω
      (by rw [hper]; rfl) (by rw [hwid, hwr])  hcase
      (fun x hx0 hx1 => hW x hx0 (by rw [hwr] at hx1; exact hx1)) hj1
      (by rw [span_rotate]; exact hgC) h1 h2 h3 h4)

/-- **The singly-free head words for carried marks, from the two-part supply.** -/
theorem cellsHeadsSinglyFreeCarried_of_supplyW' {n : ℕ} (hsup : CellsSettingSupplyW' n) :
    CellsHeadsSinglyFreeCarried n := by
  intro F H χ hset ω hdata hcen hcar hw s t hph j hj1 hjM h1 h2 hopp
  exact (cellsSinglyFreeCarried_both_of_supplyW' hsup F H χ hset ω hdata hcar hw s t hph j hj1 hjM
    h1 h2 hopp).1

/-- **The singly-free seam words for carried marks, from the two-part supply.** -/
theorem cellsSeamsSinglyFreeCarried_of_supplyW' {n : ℕ} (hsup : CellsSettingSupplyW' n) :
    CellsSeamsSinglyFreeCarried n := by
  intro F H χ hset ω hdata hcen hcar hw s t hph j hj1 hjM h1 h2 hopp
  exact (cellsSinglyFreeCarried_both_of_supplyW' hsup F H χ hset ω hdata hcar hw s t hph j hj1 hjM
    h1 h2 hopp).2

/-- **The double-free head words for carried marks, from the two-part supply.** -/
theorem cellsHeadsDoubleFreeCarried_of_supplyW' {n : ℕ} (hsup : CellsSettingSupplyW' n) :
    CellsHeadsDoubleFreeCarried n := by
  intro F H χ hset ω hdata hcen hcar hw s t hph j hj1 hjM h1 h2 h3 h4
  exact (cellsDoubleFreeCarried_both_of_supplyW' hsup F H χ hset ω hdata hcar hw s t hph j hj1 hjM
    h1 h2 h3 h4).1

/-- **The double-free seam words for carried marks, from the two-part supply.** -/
theorem cellsSeamsDoubleFreeCarried_of_supplyW' {n : ℕ} (hsup : CellsSettingSupplyW' n) :
    CellsSeamsDoubleFreeCarried n := by
  intro F H χ hset ω hdata hcen hcar hw s t hph j hj1 hjM h1 h2 h3 h4
  exact (cellsDoubleFreeCarried_both_of_supplyW' hsup F H χ hset ω hdata hcar hw s t hph j hj1 hjM
    h1 h2 h3 h4).2

/-- **The pure-cell exit from the two-part supply of native data.** -/
theorem topologyChartExitAt_cells_of_supplyW' {n : ℕ} (hJ : JointPackage n)
    (hsup : CellsSettingSupplyW' n) : TopologyChartExitAt (n + 1) .cells :=
  topologyChartExitAt_cells_of_carried_free hJ (cellsHeadsDoubleFreeCarried_of_supplyW' hsup)
    (cellsHeadsSinglyFreeCarried_of_supplyW' hsup)
    (cellsSeamsFreeFor_of_split (cellsSeamsDoubleFreeCarried_of_supplyW' hsup)
      (cellsSeamsSinglyFreeCarried_of_supplyW' hsup))


end
end SkewRestorationBash
