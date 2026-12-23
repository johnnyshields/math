-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/DominoProbeProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/DominoProbeProof.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/DominoProbeProof.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.ProbeMatch
import SkewRibbonRecognition.Reduction.ProbeFinish
import SkewRibbonPeriod.Aligned.EqualWidthRibbon

/-!
# Proof of the domino probe, outer with at least three cells

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`): the first clause, for an original ribbon outer of at least three cells.

The two original charts read the same probe function; the probe of the first chart is a strict
subset of its parent, so the lower full-fiber lemma applies to it; same-parent equal-period
comparison identifies the marks, and the recovered outer function gives the prescribed fiber.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod MvPolynomial

theorem ribbon_interior_empty {D : Diagram} (hD : IsRibbon D) :
    (D.filter fun x => x + eCell ∈ D) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro x hx hx'
  have := ribbon_unique_content hD hx hx' (by simp [content, eCell])
  have h2 := congrArg Prod.fst this
  simp [eCell] at h2

theorem isRibbon_of_interior_empty {D : Diagram} (hD : IsConnectedSkew D)
    (h : (D.filter fun x => x + eCell ∈ D) = ∅) : IsRibbon D := by
  refine ⟨hD, ?_⟩
  have hsh := isConnectedSkew_iff_diagonal.mp hD
  have hinj : Set.InjOn content (D : Set (ℤ × ℤ)) := by
    have key : ∀ x ∈ D, ∀ y ∈ D, content x = content y → x.1 ≤ y.1 → x = y := by
      intro x hx y hy hc hle
      by_contra hne
      have hlt : x.1 < y.1 := by
        rcases lt_or_eq_of_le hle with h1 | h1
        · exact h1
        · exfalso; apply hne
          ext
          · exact h1
          · simp only [content] at hc; omega
      have hmem := hsh.2.2.1 x hx y hy hc (x.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have : x + eCell ∈ D := by
        have e : (x.1 + 1, x.1 + 1 + content x) = x + eCell := by
          ext
          · simp [eCell]
          · simp [eCell, content]; omega
        rwa [e] at hmem
      have hmem2 : x ∈ D.filter fun x => x + eCell ∈ D := Finset.mem_filter.mpr ⟨hx, this⟩
      rw [h] at hmem2
      simp at hmem2
    intro x hx y hy hc
    rcases le_total x.1 y.1 with hle | hle
    · exact key x hx y hy hc hle
    · exact (key y hy x hx hc.symm hle).symm
  have := Finset.card_image_of_injOn hinj
  unfold span contents
  exact this.symm

theorem ordinary_adjusted_eq {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hoχ : χ.ω.IsOrdinary) (hoψ : ψ.ω.IsOrdinary) (hp : χ.period = ψ.period)
    (hP : cellSchur χ.parent = cellSchur ψ.parent) : adjustedOuter χ = adjustedOuter ψ := by
  have hχo : χ.IsProperOrdinary := ⟨properReadoutLegal_of_properLegal hχ, hoχ⟩
  have hψo : ψ.IsProperOrdinary := ⟨properReadoutLegal_of_properLegal hψ, hoψ⟩
  have hp' : χ.period.toNat = ψ.period.toNat := by rw [hp]
  have rχ := factor_recovery hχo
  have rψ := factor_recovery hψo
  rw [← hP, ← hp'] at rψ
  rw [← rχ.2.2.2.1, ← rψ.2.2.2.1]

theorem case_of_marks {χ : Chart} {ω' : MarkedInner} (hω' : ω' = χ.ω ∨ ω' = χ.ω.rotate) :
    (ω'.case = .a ↔ χ.ω.case = .a) ∧ (ω'.case = .b ↔ χ.ω.case = .b) := by
  rcases hω' with rfl | rfl
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · constructor <;> cases hc : χ.ω.case <;> simp [MarkedInner.rotate, hc, AttachCase.rotate]

/-- **`rt:domino-probe`, first clause.** -/
theorem dominoProbeLarge : DominoProbeLarge := by
  intro n F H χ ψ h hp h3
  have hχ := h.properF
  have hψ := h.properH
  have cF := h.minF.2.1
  have cH := h.minH.2.1
  have hP : cellSchur χ.parent = cellSchur ψ.parent := by
    obtain ⟨t, ht⟩ := cF
    obtain ⟨t', ht'⟩ := cH
    have := h.schur
    rw [ht, ht', cellSchur_translate, cellSchur_translate] at this
    exact this
  have hcat := same_category hχ hψ cF cH h.schur hp
  have hψrib : IsRibbon ψ.D := by
    have := equal_width_ribbon hχ hψ cF cH h.schur hp (ribbon_interior_empty h.ribbon)
    exact isRibbon_of_interior_empty hψ.1 this.2.2
  by_cases hm : χ.ω.case.IsMixed
  · have hmψ := hcat.mp hm
    obtain ⟨DH, hDH, hmatch⟩ := mixed_probe_match hχ hψ hm hmψ hp hP h.ribbon hψrib h3
    obtain ⟨ω', δ, hω', hE, hr⟩ := probe_marks h hp h3 hDH.connected hDH.card hmatch
    obtain ⟨-, hDs⟩ := mixed_readout hχ hψ hm hmψ h.ribbon hψrib hp hP
    refine mainFiber_of_marks hψ cH hω' hE hr (fun _ => hDs.symm) (fun hn => ?_)
    exfalso
    rcases hr.resolve_left hn with ⟨-, ⟨ha, -⟩ | ⟨ha, -⟩⟩
    · simp [AttachCase.IsMixed, ha] at hmψ
    · simp [AttachCase.IsMixed, ha] at hmψ
  · have hoψ : ψ.ω.IsOrdinary := fun hh => hm (hcat.mpr hh)
    have hoχ : χ.ω.IsOrdinary := hm
    obtain ⟨DH, hDH, hmatch⟩ := ordinary_probe_match hχ hψ hoχ hoψ hp hP h.ribbon h3
    obtain ⟨ω', δ, hω', hE, hr⟩ := probe_marks h hp h3 hDH.connected hDH.card hmatch
    have hQ := ordinary_adjusted_eq hχ hψ hoχ hoψ hp hP
    obtain ⟨ha1, hb1⟩ := case_of_marks hω'
    unfold adjustedOuter at hQ
    refine mainFiber_of_marks hψ cH hω' hE hr (fun hA => ?_) (fun hn => ?_)
    · have hcase : ψ.ω.case = χ.ω.case := by
        rw [hA] at ha1 hb1
        have h1 : (ψ.ω.translate δ).case = ψ.ω.case := rfl
        rw [h1] at ha1 hb1
        cases hc : χ.ω.case <;> cases hc' : ψ.ω.case <;> simp_all [AttachCase.IsMixed]
      rw [hcase] at hQ
      split_ifs at hQ
      · exact (schurInvolution_involutive.injective hQ).symm
      · exact hQ.symm
    · obtain ⟨-, ⟨ha, hb, -⟩ | ⟨ha, hb, -⟩⟩ := hr.resolve_left hn
      · have hχb : χ.ω.case = .b := hb1.mp hb
        have hψb : ψ.ω.case ≠ .b := by rw [ha]; simp
        rw [if_pos hχb, if_neg hψb] at hQ
        rw [← hQ]
      · have hχa : χ.ω.case = .a := ha1.mp hb
        have hχb : χ.ω.case ≠ .b := by rw [hχa]; simp
        rw [if_neg hχb, if_pos ha] at hQ
        rw [hQ, schurInvolution_involutive]

end SkewRibbonRecognition
