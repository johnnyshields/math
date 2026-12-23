/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsZeroWords
import SkewClassInflation.InflateLegalPhases

/-!
# The carried mark has the source's case, lower-copy words and phases

For a positive width the original mark carried to the child has the original case, displacement
and width, the same closed lower-copy words on `[0, w]`, and the same middle phases.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

theorem ne_empty_of_width_pos {ω : MarkedInner} (hω : ω.IsLegal) (h : 1 ≤ ω.width) :
    ω.W ≠ ∅ := by
  intro he
  have h0 : (ω.width : ℤ) = 0 := (show ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
  omega

theorem words_translate_all {D : Diagram} (hD : IsConnectedSkew D) (u : ℤ × ℤ) {x : ℤ}
    (h0 : 0 ≤ x) (h1 : x ≤ span D) :
    Xw (SkewGluing.translate u D) x = Xw D x ∧ Yw (SkewGluing.translate u D) x = Yw D x := by
  by_cases hx : x = 0
  · subst hx
    simp [Xw_zero, Yw_zero]
  exact ⟨SkewRibbonRecognition.Comparison.Xw_translate hD u (by omega) h1,
    SkewRibbonRecognition.Comparison.Yw_translate hD u (by omega) h1⟩

theorem carried_native_data {n : ℕ}
    (hJ : SkewAreaInduction.JointPackage n) {F Y : Diagram}
    {χ : Chart} (hχ : χ.IsSourceMinimal F) (hF : F.card = n + 1)
    (hY : IsConnectedSkew Y) (hSchur : cellSchur χ.ω.E = cellSchur Y)
    (hw : 1 ≤ χ.ω.width) :
    ∃ Z : Diagram, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧ ∃ γ : MarkedInner,
      γ.IsLegalNonempty ∧ γ.E = Z ∧ γ.case = χ.ω.case ∧ γ.v = χ.ω.v ∧ γ.width = χ.ω.width ∧
      (∀ s t, γ.IsPhases s t ↔ χ.ω.IsPhases s t) ∧
      (∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.width →
        Xw γ.W x = Xw χ.ω.W x ∧ Yw γ.W x = Yw χ.ω.W x) := by
  obtain ⟨Z, hr, hM, hLeg, hE, hper, hwid, hcase, hv, hhat⟩ :=
    uniform_original_mark_admission_windows hJ hχ hF hY hSchur
  have M := hM hw
  have hω := hχ.1.2.2.2
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (ne_empty_of_width_pos hω hw)⟩
  let α := χ.ω.translate (-(sw χ.ω.E))
  let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩
  have hα : α.IsLegal := isLegal_translate _ hω
  have hwα : α.width = χ.ω.width := width_translate _ _
  have hαn : α.IsLegalNonempty :=
    ⟨hα, Finset.nonempty_iff_ne_empty.mpr (ne_empty_of_width_pos hα (by rw [hwα]; exact hw))⟩
  refine ⟨Z, hr, β.translate (sw Z), ?_⟩
  have hβ : β.IsLegal := by
    have h := isLegal_translate (-(sw Z)) hLeg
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
  refine ⟨hγn, hE, hcase, hv, hwid, fun s t => ?_, fun x h0 h1 => ?_⟩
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

end SkewRestorationBash
