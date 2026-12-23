/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsRestrictedExit
import SkewRestorationBash.Exit.CellsCarriedWords

/-!
# A carried mark that keeps its native data

`CellsCarried` says only that the overlap of the mark is a translate or a rotation of the chart's.  The
head words of the mate at a free grid are the native words of the mark off its holes, and those depend
on the phases, which depend on the inner `E = Y` and not on the overlap alone.  `CellsCarriedNative`
adds the window clause of the admission: the mark is the admitted mark `γ` of `carried_native_data`,
which has the chart's case and phases and the words of its overlap, or the half-turn of `γ`.

`cellsCentral_carried_native` and `topologyChartExitAtFor_cells_of_free_grids_native` are the copies of
`cellsCentral_carried` and `topologyChartExitAtFor_cells_of_free_grids` that produce and consume it;
they replace those two statements.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

open SkewRibbonPeriod (interior)

/-- `carried_native_data` with the end windows of the admission kept: the admitted inner `Z` and the
chart's inner share the first and last `w + 1` diagonals.  Replaces `carried_native_data`
(`CellsCarriedWords`), whose windows are hidden in its proof. -/
theorem carried_native_data_windows {n : ℕ}
    (hJ : SkewAreaInduction.JointPackage n) {F Y : Diagram}
    {χ : Chart} (hχ : χ.IsSourceMinimal F) (hF : F.card = n + 1)
    (hY : IsConnectedSkew Y) (hSchur : cellSchur χ.ω.E = cellSchur Y)
    (hw : 1 ≤ χ.ω.width) :
    ∃ Z : Diagram, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧ ∃ γ : MarkedInner,
      γ.IsLegalNonempty ∧ γ.E = Z ∧ γ.case = χ.ω.case ∧ γ.v = χ.ω.v ∧ γ.width = χ.ω.width ∧
      (∀ s t, γ.IsPhases s t ↔ χ.ω.IsPhases s t) ∧
      (∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.width →
        Xw γ.W x = Xw χ.ω.W x ∧ Yw γ.W x = Yw χ.ω.W x) ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Z) 0 (span χ.ω.E)
        χ.ω.width := by
  obtain ⟨Z, hr, hM, hLeg, hE, hper, hwid, hcase, hv, hhat⟩ :=
    uniform_original_mark_admission_windows hJ hχ hF hY hSchur
  have M := hM hw
  have hω := hχ.1.2.2.2
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (ne_empty_of_width_pos hω hw)⟩
  let α := χ.ω.translate (-(sw χ.ω.E))
  let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩
  have hα : α.IsLegal := MarkedInner.isLegal_translate _ hω
  have hwα : α.width = χ.ω.width := MarkedInner.width_translate _ _
  have hαn : α.IsLegalNonempty :=
    ⟨hα, Finset.nonempty_iff_ne_empty.mpr (ne_empty_of_width_pos hα (by rw [hwα]; exact hw))⟩
  refine ⟨Z, hr, β.translate (sw Z), ?_⟩
  have hβ : β.IsLegal := by
    have h := MarkedInner.isLegal_translate (-(sw Z)) hLeg
    change (MarkedInner.translate (-(sw Z)) (MarkedInner.translate (sw Z) β)).IsLegal at h
    rwa [MarkedInner.translate_translate, neg_add_cancel, MarkedInner.translate_zero] at h
  have hβn : β.IsLegalNonempty :=
    ⟨hβ, Finset.nonempty_iff_ne_empty.mpr (ne_empty_of_width_pos hβ (by
      change 1 ≤ α.width
      rw [hwα]; exact hw))⟩
  have hγn : (β.translate (sw Z)).IsLegalNonempty :=
    ⟨hLeg, Finset.nonempty_iff_ne_empty.mpr (ne_empty_of_width_pos hLeg (by rw [hwid]; exact hw))⟩
  have hWc : IsConnectedSkew α.W := hαn.nonemptyMark.2.1
  have hWc0 : IsConnectedSkew χ.ω.W := hωn.nonemptyMark.2.1
  have hs : span α.E = span χ.ω.E := SkewGluing.span_translate _
  have hMα : MarkWindows α.E β.E 0 (span α.E) α.width := by
    rw [hs, hwα]
    exact M
  refine ⟨hγn, hE, hcase, hv, hwid, fun s t => ?_, fun x h0 h1 => ?_, M⟩
  · rw [SkewClassInflation.isPhases_translate_iff hβn,
      isPhases_transfer (α := α) (β := β) hα rfl rfl hMα,
      SkewClassInflation.isPhases_translate_iff hωn]
  · have h1' : x ≤ span α.W := by
      change x ≤ α.width
      rw [hwα]; exact h1
    have h2' : x ≤ span χ.ω.W := by
      change x ≤ χ.ω.width
      omega
    have a := words_translate_all hWc (sw Z) h0 h1'
    have b := words_translate_all hWc0 (-(sw χ.ω.E)) h0 h2'
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩

/-- The mark is the admitted mark of the chart's native data, with the end windows of its inner, or
its half-turn. -/
def CellsCarriedNative (χ : Chart) (ω : MarkedInner) : Prop :=
  1 ≤ χ.ω.width → ∃ γ : MarkedInner, γ.IsLegalNonempty ∧ γ.case = χ.ω.case ∧ γ.v = χ.ω.v ∧
    γ.width = χ.ω.width ∧ (∀ s t, γ.IsPhases s t ↔ χ.ω.IsPhases s t) ∧
    (∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.width →
      Xw γ.W x = Xw χ.ω.W x ∧ Yw γ.W x = Yw χ.ω.W x) ∧
    MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize γ.E) 0 (span χ.ω.E)
      χ.ω.width ∧ (ω = γ ∨ ω = γ.rotate)

/-- A legal mark with the chart's period and width whose inner is the given child, carrying the
native data of the chart's mark. -/
theorem exists_mark_native {n : ℕ} (hJ : JointPackage n) {F H Y : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hY : Y ∈ edgeComponents (interior H)) (hYs : cellSchur Y = cellSchur χ.ω.E) :
    ∃ ω : MarkedInner, ω.IsLegal ∧ ω.E = Y ∧ ω.period = χ.ω.period ∧ ω.width = χ.ω.width ∧
      CellsCarriedNative χ ω := by
  by_cases hw : 1 ≤ χ.ω.width
  · have hYc : IsConnectedSkew Y := isConnectedSkew_component
      (CornerGluing.IsSkew.interior hH.1) hY
    obtain ⟨Z, hZ, γ, hγ, hE, hcase, hv, hwid, hph, hW, hM⟩ :=
      carried_native_data_windows hJ hχ hn hYc hYs.symm hw
    have hper : γ.period = χ.ω.period := by
      unfold MarkedInner.period; rw [hv]
    rcases hZ with rfl | rfl
    · exact ⟨γ, hγ.1, hE, hper, hwid, fun _ => ⟨γ, hγ, hcase, hv, hwid, hph, hW, by rw [hE]; exact hM, Or.inl rfl⟩⟩
    · refine ⟨γ.rotate, MarkedInner.isLegal_rotate hγ.1, ?_, ?_, ?_,
        fun _ => ⟨γ, hγ, hcase, hv, hwid, hph, hW, by rw [hE]; exact hM, Or.inr rfl⟩⟩
      · change SkewGluing.rotate γ.E = Y
        rw [hE, SkewGluing.rotate_rotate]
      · rw [MarkedInner.period_rotate]; exact hper
      · rw [MarkedInner.width_rotate]; exact hwid
  · obtain ⟨ω, hωl, hωE, hωp, hωw, -⟩ := cells_exit_mark_carried hJ hχ hn hH hY hYs
    exact ⟨ω, hωl, hωE, hωp, hωw, fun h => absurd h hw⟩

/-- The central words are carried by a mark that also carries the source's native data.  Replaces
`cellsCentral_carried` (`CellsRestrictedExit`) with the window clause of the admission kept. -/
theorem cellsCentral_carried_native {n : ℕ} (hJ : JointPackage n) (F H : Diagram) (χ : Chart)
    (hset : CellsSetting n F H χ) :
    ∃ ω, CellsMarkData H χ ω ∧ CellsCentralWords H χ ω ∧ CellsCarriedNative χ ω := by
  obtain ⟨hχ, hH, hs, hn, hk⟩ := hset
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨hproper, ⟨t, ht⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω⟩ := hproper
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht, cellSchur_translate]
    rfl
  have hspan : span H = (span H - 1) + 1 := by
    have := span_pos hH; omega
  obtain ⟨hpgap⟩ : Nonempty (χ.ω.period = χ.ω.period) := ⟨rfl⟩
  by_cases hgap : χ.ω.widthZ + 1 < χ.ω.period
  · have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hω.period_pos.le
    have hwp : χ.ω.width + 1 + ((χ.ω.period.toNat - χ.ω.width - 2) + 1) = χ.ω.period.toNat := by
      have : (χ.ω.widthZ : ℤ) + 1 < χ.ω.period := hgap
      have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
      omega
    obtain ⟨Y, hY, hYs, hwords⟩ := cells_central_words_gap hω hq hD hD2 hk.2 hk.1 hH hwhole
      (n := span H - 1) (d := χ.ω.period.toNat - χ.ω.width - 2) hm hspan hwp
    obtain ⟨ω, hωl, hωE, hωp, hωw, hcar⟩ := exists_mark_native hJ hχ hn hH hY hYs
    refine ⟨ω, ⟨hωl, hωp, hωw, Y, hY, hYs, hωE⟩, ?_, hcar⟩
    intro j r hj0 hj hr1 hr2
    rw [hωE, hωp]
    rw [show ω.widthZ = χ.ω.widthZ from by
      change (ω.width : ℤ) = (χ.ω.width : ℤ); rw [hωw]] at hr1
    rw [hωp] at hr2
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0).symm⟩
    obtain ⟨i, hi⟩ : ∃ i : ℕ, r = χ.ω.width + 1 + i :=
      ⟨(r - (χ.ω.width + 1)).toNat, by
        have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
        omega⟩
    have hkC : k < span χ.D := by exact_mod_cast hj
    have hiL : i < (χ.ω.period.toNat - χ.ω.width - 2) + 1 := by
      have h4 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
      omega
    have := hwords k hkC ⟨i, hiL⟩
    have e1 : ((k * χ.ω.period.toNat + (χ.ω.width + 1)) + i : ℕ) = ((k : ℤ) * χ.ω.period + r) := by
      rw [hi]; push_cast; rw [hpZ]; ring
    have e2 : (((χ.ω.width + 1) + i : ℕ) : ℤ) = r := by rw [hi]; push_cast; ring
    simp only at this
    rw [e1, e2] at this
    exact this
  · obtain ⟨Y, hY, hYs, -⟩ : ∃ Y ∈ edgeComponents (interior H), cellSchur Y = cellSchur χ.ω.E ∧
        True := by
      obtain ⟨-, -, -, Y, hY, hYs, -⟩ := cells_exit_data hJ hχ hH hs hn hk
      exact ⟨Y, hY, hYs, trivial⟩
    obtain ⟨ω, hωl, hωE, hωp, hωw, hcar⟩ := exists_mark_native hJ hχ hn hH hY hYs
    refine ⟨ω, ⟨hωl, hωp, hωw, Y, hY, hYs, hωE⟩, ?_, hcar⟩
    apply cellsCentralWords_of_no_gap
    have : ω.widthZ = χ.ω.widthZ := by
      change (ω.width : ℤ) = (χ.ω.width : ℤ); rw [hωw]
    rw [this, hωp]
    omega



/-- Head words at free grids, for source marks satisfying `P`. -/
def CellsHeadsFreeForNative (P : MarkedInner → Prop) (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ → P χ.ω →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → CellsCarriedNative χ ω → 0 < ω.widthZ →
      ∀ s t, ω.HasPhases s t →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D → ¬ CellsStartsAt H ω (j - 1) → ¬ CellsStartsAt H ω j →
        CellsHeadWordsAt H ω s t j

/-- Seam words at free grids, for source marks satisfying `P`. -/
def CellsSeamsFreeForNative (P : MarkedInner → Prop) (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ → P χ.ω →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → CellsCarriedNative χ ω → 0 < ω.widthZ →
      ∀ s t, ω.HasPhases s t →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D → ¬ CellsStartsAt H ω (j - 1) → ¬ CellsStartsAt H ω j →
        (0 ∉ holesB ω.case s t → Xw H ((j : ℤ) * ω.period) = Xw ω.E ω.period) ∧
        (0 ∉ holesA ω.case s t → Yw H ((j : ℤ) * ω.period) = Yw ω.E ω.period)

/-- The pure-cell exit for the source marks satisfying `P`, from the free-grid head and seam words
for those marks, with the carried mark of `CellsCarriedNative`.  Replaces
`topologyChartExitAtFor_cells_of_free_grids` (`CellsRestrictedExit`), whose carried mark does not keep
the window clause. -/
theorem topologyChartExitAtFor_cells_of_free_grids_native {P : MarkedInner → Prop} {n : ℕ}
    (hJ : JointPackage n) (hF : CellsHeadsFreeForNative P n) (hS : CellsSeamsFreeForNative P n) :
    TopologyChartExitAtFor P (n + 1) .cells := by
  intro F H χ hχ hH hs hn hk hP
  have hset : CellsSetting n F H χ := ⟨hχ, hH, hs, hn, hk⟩
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨ω, hdata, hcen, hcar⟩ := cellsCentral_carried_native hJ F H χ hset
  obtain ⟨hω, hper, hwid, -⟩ := id hdata
  obtain ⟨s, t, hph⟩ := MarkedInner.exists_hasPhases' hω
  have hwZ : ω.widthZ = χ.ω.widthZ := by
    change (ω.width : ℤ) = (χ.ω.width : ℤ)
    rw [hwid]
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hN' : (span H : ℤ) = span χ.D * ω.period + ω.widthZ := by rw [hper, hwZ]; exact hN
  have hfl := cells_first_last_words hJ hset hdata
  -- head words
  have hHeads : CellsHeadWords H χ ω s t := by
    intro j r hj0 hj hr0 hrw
    by_cases hj1 : j = 0
    · subst hj1
      obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' := ⟨r.toNat, (Int.toNat_of_nonneg hr0.le).symm⟩
      have := hfl.1 r' (by exact_mod_cast hr0) (by
        have h4 : ω.widthZ = (ω.width : ℤ) := rfl
        omega)
      simp only [zero_mul, zero_add]
      exact ⟨fun _ => this.1, fun _ => this.2⟩
    · by_cases hw : 0 < ω.widthZ
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0).symm⟩
        have hk1 : 1 ≤ k := by omega
        have hkM : k < span χ.D := by exact_mod_cast hj
        by_cases h : CellsStartsAt H ω (k - 1) ∨ CellsStartsAt H ω k
        · exact cellsHeadsOccupied n F H χ hset ω hdata hcen hw s t hph k hk1 hkM h r hr0 hrw
        · exact hF F H χ hset hP ω hdata hcen hcar hw s t hph k hk1 hkM (fun h' => h (Or.inl h'))
            (fun h' => h (Or.inr h')) r hr0 hrw
      · exfalso; omega
  -- seam words
  have hSeams : CellsSeamWords H χ ω s t := by
    intro j hj0 hj
    by_cases hjM : j = (span χ.D : ℤ)
    · subst hjM
      have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
      have := hfl.2
      rw [← hpZ]
      have e : ((span χ.D : ℕ) : ℤ) * (ω.period.toNat : ℤ) =
          ((span χ.D * ω.period.toNat : ℕ) : ℤ) := by push_cast; ring
      rw [e]
      exact ⟨fun _ => this.1, fun _ => this.2⟩
    · by_cases hw : 0 < ω.widthZ
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0.le).symm⟩
        have hk1 : 1 ≤ k := by omega
        have hkM : k < span χ.D := by omega
        exact cellsSeamsAt_of_free hset hdata hw hph hk1 hkM
          (fun h1 h2 => hS F H χ hset hP ω hdata hcen hcar hw s t hph k hk1 hkM h1 h2)
      · exact cellsSeamWords_of_width_zero (H := H) (χ := χ) hω (by omega) hph j hj0 hj
  have hTerm := cellsTerminal_of_jointPackage hJ F H χ hset ω hdata hcen s t hph
  obtain ⟨ψ, -, -, hproper, hchart, -⟩ :=
    prescribed_fiber_of_original_band_words hJ hχ hs hn hH hω hq' hph hm hN' hcen hHeads hSeams hTerm
  exact ⟨ψ, hproper, hchart⟩

end SkewRestorationBash
