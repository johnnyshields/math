/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.UniformMarkAdmission
import SkewRestorationBash.SharedHeadWindows

/-!
# The carried mark with its end windows (`a27geometry:shared-heads`)

Every branch of the admission of the original mark produces the two end windows
`MarkWindows (normalize ω.E) (normalize Z) 0 (span ω.E) ω.width`: the child `Z` has the same cells
as `ω.E` on the contents `[0, w]` after southwest normalization, and agrees with a translate of it on
the contents `[N − w − 1, N − 1]`.  Here the mark is recovered from the windows once, and the
windows are exported with the mark for every branch.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- The mark carried to the child follows from the end windows. -/
theorem mark_of_windows {ω : MarkedInner} (hω : ω.IsLegal) {Z : Diagram}
    (M : MarkWindows (SkewGluing.normalize ω.E) (SkewGluing.normalize Z) 0 (span ω.E) ω.width) :
    let α := ω.translate (-(sw ω.E))
    let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, ω.v, ω.case⟩
    let γ := β.translate (sw Z)
    γ.IsLegal ∧ γ.E = Z ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
      γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  intro α β γ
  have hZc : IsConnectedSkew Z := by
    have hz := isConnectedSkew_translate (sw Z) M.conn'
    change IsConnectedSkew (translate (sw Z) (translate (-(sw Z)) Z)) at hz
    simpa only [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero] using hz
  have hα : α.IsLegal := isLegal_translate _ hω
  have hwα : span α.W = ω.width := width_translate _ _
  have L : LocalMark (SkewGluing.normalize ω.E) (span ω.E) ω.width α.W ω.v :=
    localMark_of_legal M.conn M.sw_eq M.span_eq hwα M.one_le hα
  have hβ : β.IsLegal := by
    simpa only [add_zero] using (mark_locality M L ω.case).mp hα
  have hhat : β.hatMark β.W = α.hatMark α.W := by
    have h := M.hatMark_eq L (cs := ω.case)
    rw [add_zero] at h
    change (MarkedInner.mk (SkewGluing.normalize Z) α.W ω.v ω.case).hatMark α.W =
      (MarkedInner.mk (SkewGluing.normalize ω.E) α.W ω.v ω.case).hatMark α.W
    exact h
  refine ⟨isLegal_translate _ hβ, ?_, rfl, ?_, rfl, rfl, hhat⟩
  · change SkewGluing.translate (sw Z) (SkewGluing.normalize Z) = Z
    unfold SkewGluing.normalize
    rw [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]
  · change (β.translate (sw Z)).width = ω.width
    rw [width_translate]
    exact width_translate _ _

/-- A translate of the original cells carries the end windows trivially. -/
theorem windows_of_translate {ω : MarkedInner} (hω : ω.IsLegal) {Z : Diagram} {v : ℤ × ℤ}
    (hZ : Z = SkewGluing.translate v ω.E) (hw : 1 ≤ ω.width) :
    MarkWindows (SkewGluing.normalize ω.E) (SkewGluing.normalize Z) 0
      (SkewGluing.span ω.E) ω.width := by
  have hZc : IsConnectedSkew Z := hZ ▸ isConnectedSkew_translate v hω.1.1
  have hN : SkewGluing.normalize Z = SkewGluing.normalize ω.E := by
    rw [hZ, normalize_translate hω.1.1.2.1]
  have hSZ : SkewGluing.span Z = SkewGluing.span ω.E := by
    rw [hZ, span_translate]
  have hSep : 2 * ω.width < SkewGluing.span ω.E := by
    have hp : (SkewGluing.span ω.E : ℤ) = ω.period + (ω.width : ℤ) := hω.1.span_eq
    have hwn : (ω.width : ℤ) < ω.period := hω.2.2.1.2
    exact_mod_cast (by omega : 2 * (ω.width : ℤ) < SkewGluing.span ω.E)
  refine ⟨isConnectedSkew_normalize hω.1.1, isConnectedSkew_normalize hZc,
    sw_normalize_eq hω.1.1, sw_normalize_eq hZc, span_normalize _,
    (span_normalize _).trans hSZ, hw, hSep, ?_, ?_, by simp [content]⟩
  · intro x _ _
    rw [hN]
  · intro x _ _
    rw [hN, SkewGluing.translate_zero]

/-- Every branch of the admission of the original mark produces the end windows. -/
theorem exists_end_windows {n : ℕ}
    (hJ : SkewAreaInduction.JointPackage n) {F Y : Diagram}
    {χ : Chart} (hχ : χ.IsSourceMinimal F) (hF : F.card = n + 1)
    (hY : IsConnectedSkew Y) (hSchur : cellSchur χ.ω.E = cellSchur Y)
    (hw : 1 ≤ χ.ω.width) :
    ∃ Z : Diagram, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Z) 0
        (SkewGluing.span χ.ω.E) χ.ω.width := by
  have hω := hχ.1.2.2.2
  rcases nondividing_fork hJ hχ hF hY hSchur with hrot | hC
  · rcases hrot with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact ⟨Y, Or.inl rfl, windows_of_translate hω hu hw⟩
    · have hrot : SkewGluing.rotate Y = SkewGluing.translate (-u) χ.ω.E := by
        rw [hu, rotate_translate_eq, SkewGluing.rotate_rotate]
      exact ⟨SkewGluing.rotate Y, Or.inr rfl, windows_of_translate hω hrot hw⟩
  · obtain ⟨C⟩ := hC
    let q := C.source.period.toNat
    have hq : 2 ≤ q := C.period_ge_two
    have hψ := C.source_minimal.1
    obtain ⟨Z, hrotZ, hZ, hSZ⟩ :
        ∃ Z, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧
          C.mate.IsChartOf Z ∧ cellSchur χ.ω.E = cellSchur Z := by
      rcases C.mate_chart with hc | hc
      · exact ⟨Y, Or.inl rfl, hc, hSchur⟩
      · exact ⟨SkewGluing.rotate Y, Or.inr rfl, hc, (cellSchur_rotate Y) ▸ hSchur⟩
    by_cases hsmall : χ.ω.width < q
    · have hwZ : (χ.ω.width : ℤ) < (C.source.period.toNat : ℤ) := by exact_mod_cast hsmall
      rw [hψ.period_toNat] at hwZ
      have hQ : ∃ v, Z = SkewGluing.translate v (C.source.ω.compose C.mate.D) := by
        have hZ' := hZ
        unfold Chart.IsChartOf Chart.parent at hZ'
        rwa [C.same_mark] at hZ'
      exact ⟨Z, hrotZ, (narrow_band_mark_transfer hω hψ.2.2.2 hψ.1 C.mate_proper.1
        hSZ C.source_minimal.2.1 hQ hw hwZ).1⟩
    by_cases hwide : 2 * q - 1 ≤ χ.ω.width
    · have hq₂ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
      change (2 : ℤ) ≤ (C.source.period.toNat : ℤ) at hq₂
      rw [hψ.period_toNat] at hq₂
      have hwNat : 2 * q ≤ χ.ω.width + 1 := by omega
      have hwInt : (2 : ℤ) * (q : ℤ) ≤ (χ.ω.width : ℤ) + 1 := by exact_mod_cast hwNat
      change (2 : ℤ) * (C.source.period.toNat : ℤ) ≤ (χ.ω.width : ℤ) + 1 at hwInt
      rw [hψ.period_toNat] at hwInt
      have hw' : 2 * C.source.period - 1 ≤ χ.ω.widthZ := by
        change 2 * C.source.period - 1 ≤ (χ.ω.width : ℤ)
        omega
      have h := actual_wide_mark_admission hχ hψ C.source_minimal.2.1 hq₂ hw'
        C.period_not_dvd hY hSchur
      exact ⟨Y, Or.inl rfl, h.2.2.1⟩
    have hmid₀ : q ≤ χ.ω.width := Nat.le_of_not_gt hsmall
    have hmid₁ : χ.ω.width ≤ 2 * q - 2 := by omega
    obtain ⟨Z', hr, M, _⟩ := C.two_period_shared_head_coframes hχ hSchur hmid₀ hmid₁
    exact ⟨Z', hr, M⟩

/-- `a27geometry:shared-heads`: the carried mark of the admission of the original mark comes
with the end windows, so the original cells and the carried child have the same first and last
`w + 1` occupied diagonals after southwest normalization. -/
theorem uniform_original_mark_admission_windows {n : ℕ}
    (hJ : SkewAreaInduction.JointPackage n) {F Y : Diagram}
    {χ : Chart} (hχ : χ.IsSourceMinimal F) (hF : F.card = n + 1)
    (hY : IsConnectedSkew Y) (hSchur : cellSchur χ.ω.E = cellSchur Y) :
    ∃ Z : Diagram, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧
      (1 ≤ χ.ω.width →
        MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Z) 0
          (SkewGluing.span χ.ω.E) χ.ω.width) ∧
      let α := χ.ω.translate (-(sw χ.ω.E))
      let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩
      let γ := β.translate (sw Z)
      γ.IsLegal ∧ γ.E = Z ∧ γ.period = χ.ω.period ∧ γ.width = χ.ω.width ∧
        γ.case = χ.ω.case ∧ γ.v = χ.ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  by_cases hw : 1 ≤ χ.ω.width
  · obtain ⟨Z, hr, M⟩ := exists_end_windows hJ hχ hF hY hSchur hw
    exact ⟨Z, hr, fun _ => M, mark_of_windows hχ.1.2.2.2 M⟩
  · obtain ⟨Z, hr, hm⟩ := uniform_original_mark_admission hJ hχ hF hY hSchur
    exact ⟨Z, hr, fun h => absurd h hw, hm⟩

end SkewRestorationBash
