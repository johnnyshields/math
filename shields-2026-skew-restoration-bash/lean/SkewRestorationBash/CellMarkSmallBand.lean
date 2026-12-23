/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.BalancedMarkTransfer

/-!
# The common lower mark fixes both short end windows

With one common actual lower mark of period `q`, the first `q` diagonals
are read on the first copy, and the last `q` diagonals on the reflected
first copy. The companion's full slice lemma includes the mixed supplements.
In the shared southwest frame, Schur equality fixes the northeast position.
This proves the window statement in `a25refine:coequal-fiber-mark-transfer`.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

private theorem normalized_first_lower_window {η : MarkedInner} (hη : η.IsLegal)
    {A : Diagram} (hA : IsConnectedSkew A) {x : ℤ × ℤ} (hx : content x < η.period) :
    x ∈ SkewGluing.normalize (η.compose A) ↔ x ∈ SkewGluing.normalize η.E := by
  rw [mem_normalize, mem_normalize, MarkedInner.sw_compose hη hA]
  have hs : content (sw η.E) = minContent η.E := content_sw hη.1.1.2.1
  have ho : content (η.origin A (sw A)) = minContent A * η.period := by
    rw [content_origin, content_sw hA.2.1]
  have hx' : content (x + (sw η.E + η.origin A (sw A))) ≤
      minContent η.E + minContent A * η.period + η.period - 1 := by
    rw [content_add, content_add, hs, ho]
    omega
  rw [hη.mem_compose_first hA hx', ← add_assoc, add_sub_cancel_right]

private theorem rotated_normalize_eq {D : Diagram} (hD : IsConnectedSkew D) :
    SkewGluing.normalize (SkewGluing.rotate (SkewGluing.normalize D)) =
      SkewGluing.normalize (SkewGluing.rotate D) := by
  change SkewGluing.normalize (SkewGluing.rotate (SkewGluing.translate (-(sw D)) D)) = _
  rw [rotate_translate_eq, normalize_translate (isConnectedSkew_rotate hD).2.1]

private theorem reflected_normalized_window {D : Diagram} (hD : IsConnectedSkew D)
    (x : ℤ × ℤ) :
    ne (SkewGluing.normalize D) - x ∈ SkewGluing.normalize (SkewGluing.rotate D) ↔
      x ∈ SkewGluing.normalize D := by
  rw [← rotated_normalize_eq hD, mem_normalize, sw_rotate (isConnectedSkew_normalize hD),
    mem_rotate]
  have he : -(ne (SkewGluing.normalize D) - x + -ne (SkewGluing.normalize D)) = x := by abel
  rw [he]

/-- The first and last `q` occupied diagonals of actual coequal composites
in the same lower fiber agree in their common southwest frame. No agreement
of the first or last outer *steps* is needed in this shorter band. -/
theorem normalized_coequal_end_windows {η : MarkedInner} (hη : η.IsLegal)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hwhole : cellSchur (η.compose A) = cellSchur (η.compose B)) :
    let E := SkewGluing.normalize (η.compose A)
    let Y := SkewGluing.normalize (η.compose B)
    (∀ x : ℤ × ℤ, content x < η.period → (x ∈ E ↔ x ∈ Y)) ∧
      (∀ x : ℤ × ℤ, (SkewGluing.span E : ℤ) - η.period ≤ content x → (x ∈ E ↔ x ∈ Y)) := by
  let F := η.compose A
  let G := η.compose B
  let E := SkewGluing.normalize F
  let Y := SkewGluing.normalize G
  have hF : IsConnectedSkew F := hη.isConnectedSkew_compose hA
  have hG : IsConnectedSkew G := hη.isConnectedSkew_compose hB
  have hne : ne E = ne Y := coequal_normalized_ne hF hG hwhole
  refine ⟨fun x hx => (normalized_first_lower_window hη hA hx).trans
    (normalized_first_lower_window hη hB hx).symm, ?_⟩
  intro x hx
  change (SkewGluing.span E : ℤ) - η.period ≤ content x at hx
  let y := ne E - x
  have hc : content y = (SkewGluing.span E : ℤ) - 1 - content x := by
    change content (ne E - x) = _
    rw [MarkedInner.content_sub, content_ne (isConnectedSkew_normalize hF).2.1,
      maxContent_normalize hF]
    change (SkewGluing.span F : ℤ) - 1 - content x =
      (SkewGluing.span (SkewGluing.normalize F) : ℤ) - 1 - content x
    rw [span_normalize]
  have hy : content y < η.rotate.period := by rw [hc, period_rotate]; omega
  have hfirst := (normalized_first_lower_window (isLegal_rotate hη)
    (isConnectedSkew_rotate hA) hy).trans
    (normalized_first_lower_window (isLegal_rotate hη) (isConnectedSkew_rotate hB) hy).symm
  rw [MarkedInner.rotate_compose hA.2.1 η, MarkedInner.rotate_compose hB.2.1 η] at hfirst
  have eF := reflected_normalized_window hF x
  have eG := reflected_normalized_window hG x
  change y ∈ SkewGluing.normalize (SkewGluing.rotate F) ↔ x ∈ E at eF
  change ne Y - x ∈ SkewGluing.normalize (SkewGluing.rotate G) ↔ x ∈ Y at eG
  rw [← hne] at eG
  exact eF.symm.trans (hfirst.trans eG)

/-- In the positive narrow band the existing original upper mark transfers on
these actual absolute windows. The entire locality contract is applied, so the
carried lower copy, displacement, case, and hatted mark agree in the common
southwest frame. -/
theorem narrow_band_mark_transfer {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {A B Y : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hSchur : cellSchur ω.E = cellSchur Y)
    (hE : ∃ u, ω.E = SkewGluing.translate u (η.compose A))
    (hY : ∃ u, Y = SkewGluing.translate u (η.compose B))
    (hw₀ : 1 ≤ ω.width) (hw₁ : ω.widthZ < η.period) :
    let α := ω.translate (-(sw ω.E))
    let β : MarkedInner := ⟨SkewGluing.normalize Y, α.W, ω.v, ω.case⟩
    let γ := β.translate (sw Y)
    MarkWindows (SkewGluing.normalize ω.E) (SkewGluing.normalize Y) 0
      (SkewGluing.span ω.E) ω.width ∧
    γ.IsLegal ∧ γ.E = Y ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
      γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  let α := ω.translate (-(sw ω.E))
  let β : MarkedInner := ⟨SkewGluing.normalize Y, α.W, ω.v, ω.case⟩
  let γ := β.translate (sw Y)
  change MarkWindows (SkewGluing.normalize ω.E) (SkewGluing.normalize Y) 0
      (SkewGluing.span ω.E) ω.width ∧
    γ.IsLegal ∧ γ.E = Y ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
      γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W
  obtain ⟨u, hu⟩ := hE
  obtain ⟨v, hv⟩ := hY
  have hF := hη.isConnectedSkew_compose hA
  have hG := hη.isConnectedSkew_compose hB
  have hYc : IsConnectedSkew Y := hv ▸ isConnectedSkew_translate v hG
  have hs : cellSchur (η.compose A) = cellSchur (η.compose B) := by
    rwa [hu, hv, cellSchur_translate, cellSchur_translate] at hSchur
  have hE' : SkewGluing.normalize ω.E = SkewGluing.normalize (η.compose A) := by
    rw [hu, normalize_translate hF.2.1]
  have hY' : SkewGluing.normalize Y = SkewGluing.normalize (η.compose B) := by
    rw [hv, normalize_translate hG.2.1]
  have hN : SkewGluing.span (SkewGluing.normalize (η.compose A)) = SkewGluing.span ω.E := by
    rw [← hE', span_normalize]
  have hNY : SkewGluing.span Y = SkewGluing.span ω.E :=
    span_eq_of_cellSchur_eq hYc hω.1.1 hSchur.symm
  have hSep : 2 * ω.width < SkewGluing.span ω.E := by
    have hs := hω.1.span_eq
    have hw := hω.2.2.1.2
    exact_mod_cast (by omega : 2 * (ω.width : ℤ) < SkewGluing.span ω.E)
  obtain ⟨hfirst, hlast⟩ := normalized_coequal_end_windows hη hA hB hs
  have M : MarkWindows (SkewGluing.normalize ω.E) (SkewGluing.normalize Y) 0
      (SkewGluing.span ω.E) ω.width := by
    refine ⟨isConnectedSkew_normalize hω.1.1, isConnectedSkew_normalize hYc,
      sw_normalize_eq hω.1.1, sw_normalize_eq hYc, span_normalize _,
      (span_normalize _).trans hNY, hw₀, hSep, ?_, ?_, by simp [content]⟩
    · intro x _ hx
      rw [hE', hY']
      exact hfirst x (by change content x ≤ ω.widthZ at hx; omega)
    · intro x hx _
      rw [hE', hY', SkewGluing.translate_zero]
      exact (hlast x (by rw [hN]; change (ω.width : ℤ) < η.period at hw₁; omega)).symm
  have hα : α.IsLegal := isLegal_translate _ hω
  have hwα : SkewGluing.span α.W = ω.width := width_translate _ _
  have L : LocalMark (SkewGluing.normalize ω.E) (SkewGluing.span ω.E) ω.width α.W ω.v :=
    localMark_of_legal M.conn M.sw_eq M.span_eq hwα hw₀ hα
  have hβ : β.IsLegal := by
    simpa only [add_zero] using (mark_locality M L ω.case).mp hα
  have hhat : β.hatMark β.W = α.hatMark α.W := by
    have h := M.hatMark_eq L (cs := ω.case)
    rw [add_zero] at h
    change (MarkedInner.mk (SkewGluing.normalize Y) α.W ω.v ω.case).hatMark α.W =
      (MarkedInner.mk (SkewGluing.normalize ω.E) α.W ω.v ω.case).hatMark α.W
    exact h
  refine ⟨M, isLegal_translate _ hβ, ?_, rfl, ?_, rfl, rfl, hhat⟩
  · change SkewGluing.translate (sw Y) (SkewGluing.normalize Y) = Y
    unfold SkewGluing.normalize
    rw [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]
  · exact (width_translate _ β).trans hwα

/-- At width zero, coequality fixes the displacement of the actual horizontal
edge mark. There are no carried cells or hatted cells. -/
theorem zero_width_mark_transfer {ω : MarkedInner} (hω : ω.IsLegal) {Y : Diagram}
    (hY : IsConnectedSkew Y) (hSchur : cellSchur ω.E = cellSchur Y) (hw : ω.width = 0) :
    let α := ω.translate (-(sw ω.E))
    let β : MarkedInner := ⟨SkewGluing.normalize Y, α.W, ω.v, ω.case⟩
    let γ := β.translate (sw Y)
    γ.IsLegal ∧ γ.E = Y ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
      γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  let α := ω.translate (-(sw ω.E))
  let β : MarkedInner := ⟨SkewGluing.normalize Y, α.W, ω.v, ω.case⟩
  let γ := β.translate (sw Y)
  change γ.IsLegal ∧ γ.E = Y ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
    γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W
  have hwα : SkewGluing.span α.W = ω.width := width_translate _ _
  obtain ⟨hW, hv, hc⟩ := (legal_width_zero_iff hω.1.1 hw).mp hω
  have hWα : α.W = ∅ := width_zero_iff.mp (hwα.trans hw)
  have hne := coequal_normalized_ne hω.1.1 hY hSchur
  change ne (SkewGluing.translate (-sw ω.E) ω.E) =
    ne (SkewGluing.translate (-sw Y) Y) at hne
  rw [ne_translate hω.1.1.2.1, ne_translate hY.2.1] at hne
  have hvY : ω.v = vH (SkewGluing.normalize Y) := by
    rw [hv, vH, vH, sw_normalize_eq hY]
    change ne ω.E - sw ω.E + (0, 1) =
      ne (SkewGluing.translate (-sw Y) Y) - (0 : ℤ × ℤ) + (0, 1)
    rw [sub_zero, ne_translate hY.2.1, sub_eq_add_neg, hne]
  have hβ : β.IsLegal := by
    change (MarkedInner.mk (SkewGluing.normalize Y) α.W ω.v ω.case).IsLegal
    rw [hWα, hvY, hc]
    exact isLegal_emptyMark (isConnectedSkew_normalize hY)
  refine ⟨isLegal_translate _ hβ, ?_, rfl, (width_translate _ β).trans hwα, rfl, rfl, ?_⟩
  · change SkewGluing.translate (sw Y) (SkewGluing.normalize Y) = Y
    unfold SkewGluing.normalize
    rw [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]
  · change β.hatMark α.W = α.hatMark α.W
    rw [hWα]
    simp [MarkedInner.hatMark]

/-- `a25refine:coequal-fiber-mark-transfer` for the specified original upper
mark in the narrow band, including width zero, ordinary marks, and mixed
supplements. -/
theorem coequal_fiber_narrow_mark_transfer {ω η : MarkedInner} (hω : ω.IsLegal)
    (hη : η.IsLegal) {A B Y : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hAB : cellSchur A = cellSchur B)
    (hE : ∃ u, ω.E = SkewGluing.translate u (η.compose A))
    (hY : ∃ u, Y = SkewGluing.translate u (η.compose B))
    (hw : ω.widthZ < η.period) :
    let α := ω.translate (-(sw ω.E))
    let β : MarkedInner := ⟨SkewGluing.normalize Y, α.W, ω.v, ω.case⟩
    let γ := β.translate (sw Y)
    γ.IsLegal ∧ γ.E = Y ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
      γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  have hSchur : cellSchur ω.E = cellSchur Y := by
    obtain ⟨u, hu⟩ := hE
    obtain ⟨v, hv⟩ := hY
    rw [hu, hv, cellSchur_translate, cellSchur_translate]
    exact cellSchur_compose_eq hη hA hB hAB
  by_cases hw₀ : ω.width = 0
  · obtain ⟨v, hv⟩ := hY
    have hYc : IsConnectedSkew Y := hv ▸ isConnectedSkew_translate v (hη.isConnectedSkew_compose hB)
    exact zero_width_mark_transfer hω hYc hSchur hw₀
  · exact (narrow_band_mark_transfer hω hη hA hB hSchur hE hY (by omega) hw).2

/-- The actual coequal child in `a25refine:mixed-mark-transfer` admits the
original width, frame, period and hatted mark whenever the width is below
the period of the actual common lower mark. -/
theorem NondividingInnerRefinement.narrow_band_mark_admission {F Y : Diagram} {χ : Chart}
    (C : NondividingInnerRefinement χ Y) (hχ : χ.IsSourceMinimal F)
    (hw : χ.ω.width < C.source.period.toNat) :
    ∃ Z : Diagram, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧
      let α := χ.ω.translate (-(sw χ.ω.E))
      let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩
      let γ := β.translate (sw Z)
      γ.IsLegal ∧ γ.E = Z ∧ γ.period = χ.ω.period ∧ γ.width = χ.ω.width ∧
        γ.case = χ.ω.case ∧ γ.v = χ.ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  have hψ := C.source_minimal.1
  have hwZ : (χ.ω.width : ℤ) < (C.source.period.toNat : ℤ) := by exact_mod_cast hw
  rw [hψ.period_toNat] at hwZ
  obtain ⟨Z, hrot, hZ⟩ : ∃ Z, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧ C.mate.IsChartOf Z := by
    rcases C.mate_chart with ht | ht
    · exact ⟨Y, Or.inl rfl, ht⟩
    · exact ⟨SkewGluing.rotate Y, Or.inr rfl, ht⟩
  have hQ : ∃ v, Z = SkewGluing.translate v (C.source.ω.compose C.mate.D) := by
    unfold Chart.IsChartOf Chart.parent at hZ
    rwa [C.same_mark] at hZ
  exact ⟨Z, hrot, coequal_fiber_narrow_mark_transfer hχ.1.2.2.2 hψ.2.2.2 hψ.1
    C.mate_proper.1 C.outer_schur_eq C.source_minimal.2.1 hQ hwZ⟩

/-- The boundary of the narrow band is unavailable to a mixed lower mark, even
on a translated actual composite (`a25refine:mixed-mark-transfer`). -/
theorem mixed_lower_excludes_boundary_mark {ω η : MarkedInner} (hω : ω.IsLegal)
    (hη : η.IsLegalNonempty) (hmix : η.case.IsMixed)
    {A : Diagram} (hA : IsConnectedSkew A)
    (hE : ∃ u, ω.E = SkewGluing.translate u (η.compose A)) :
    ω.widthZ ≠ η.period := by
  intro hwidth
  obtain ⟨u, hu⟩ := hE
  have he : (MarkedInner.mk ω.E ω.W ω.v ω.case).IsLegal := hω
  rw [hu] at he
  exact hη.no_mark_of_width_period hmix hA u hwidth he

end SkewRestorationBash
