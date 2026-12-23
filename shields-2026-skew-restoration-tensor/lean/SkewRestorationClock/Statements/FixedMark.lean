/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Statements/FixedMark.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Statements.Setting
import SkewRibbonPeriod.Faithful.Faithful

/-!
# The fixed-mark comparison

Formalizes `shields-2026-skew-restoration-clock.tex`, «The prescribed marked fiber»
(`sec:fiber`, `lem:fixed-mark`).

Let `F = D ∘_ω E` and `H = C ∘_η K` be proper legal charts of the same pitch with `s_F = s_H`,
where `K` is a translate of `E` or of `E*`.  Then `H ∈ 𝓕(ω, s_D)`.

* `legal_fixedInner_cases`: two legal marks of one period on one inner diagram are
  equal, or are the ordinary double (cases (a) and (b), displacements differing by `e`), and a
  mixed mark is never in a double.  This is the fixed-inner mark atlas.
* `FaithfulComposition`: fixed-mark faithfulness (in the ribbon-period
  development), which the proof consumes: two connected outers composed through one legal marked
  inner have equal Schur functions whenever the two composites do.  `faithfulComposition` is the
  copied `SkewRibbonPeriod.faithful`.
* `LemFixedMark`: the statement of `lem:fixed-mark`; `lemFixedMark_of_faithful` and `lemFixedMark`:
  its proof.

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing

/-- **Fixed-mark faithfulness** (in the ribbon-period development, cited by
`lem:fixed-mark`): two connected outers composed through the same legal marked inner have equal
skew Schur functions whenever the two composites do. -/
def FaithfulComposition : Prop :=
  ∀ ω : MarkedInner, ω.IsLegal → ∀ D D' : Diagram, IsConnectedSkew D → IsConnectedSkew D' →
    cellSchur (ω.compose D) = cellSchur (ω.compose D') → cellSchur D = cellSchur D'

/-- Fixed-mark faithfulness, the copied `SkewRibbonPeriod.faithful`. -/
theorem faithfulComposition : FaithfulComposition :=
  fun _ hω _ _ hD hD' e => SkewRibbonPeriod.faithful hω hD hD' e

/-- **The fixed-inner mark atlas.**  Two legal marks of the same period on one inner diagram are
equal, or the width is positive and they are the ordinary double: cases (a) and (b), the
displacement of the case-(a) mark larger by `e`.  A mixed mark is never in a double. -/
theorem legal_fixedInner_cases {ω ω' : MarkedInner} (h : ω.IsLegal) (h' : ω'.IsLegal)
    (hE : ω'.E = ω.E) (hq : ω'.period = ω.period) :
    ω' = ω ∨
      (0 < ω.width ∧
        ((ω.case = .a ∧ ω'.case = .b ∧ ω.v = ω'.v + eCell) ∨
          (ω.case = .b ∧ ω'.case = .a ∧ ω'.v = ω.v + eCell))) := by
  have hw : ω'.width = ω.width := by
    have h1 := h.1.span_eq
    have h2 := h'.1.span_eq
    rw [hE, hq] at h2
    have : (ω'.width : ℤ) = ω.width := by omega
    exact_mod_cast this
  by_cases hW : ω.W = ∅
  · left
    have hw0 : ω.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW
    have hW' : ω'.W = ∅ := by
      by_contra hne
      have := h'.width_pos_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne)
      omega
    obtain ⟨-, hv1, hc1⟩ := MarkedInner.IsLegalEmpty.isEmptyMark ⟨h, hW⟩
    obtain ⟨-, hv2, hc2⟩ := MarkedInner.IsLegalEmpty.isEmptyMark ⟨h', hW'⟩
    obtain ⟨E, W, v, cs⟩ := ω
    obtain ⟨E', W', v', cs'⟩ := ω'
    simp only at hE hW hW' hv1 hv2 hc1 hc2
    subst hE hW hW' hc1 hc2 hv1 hv2
    rfl
  · have hWn : ω.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
    have hW' : ω'.W.Nonempty := by
      by_contra hne
      have hemp : ω'.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have := MarkedInner.width_eq_zero_of_eq_empty hemp
      have := h.width_pos_of_nonempty hWn
      omega
    rcases h.displacement_adjacent h' hWn hW' hE hw with a | a | a
    · left
      exact h.eq_of_displacement h' hWn hW' hE a
    · right
      obtain ⟨c1, c2⟩ := h.double_cases h' hWn hW' hE hw a
      exact ⟨h.width_pos_of_nonempty hWn, Or.inr ⟨c1, c2, a⟩⟩
    · right
      obtain ⟨c1, c2⟩ := h'.double_cases h hW' hWn hE.symm hw.symm a
      exact ⟨h.width_pos_of_nonempty hWn, Or.inl ⟨c2, c1, a⟩⟩

/-- **`lem:fixed-mark`.**  Let `F = D ∘_ω E` and `H = C ∘_η K` be proper legal charts of the same
pitch with `s_F = s_H`.  If `K` is a translate of `E` or of the half-turn `E*`, then
`H ∈ 𝓕(ω, s_D)`.  The diagrams `F`, `H` are read up to translation. -/
def LemFixedMark : Prop :=
  ∀ (χ χ' : Chart) (p : ℕ) (F H : Diagram), IsProperLegalOfPitch χ p →
    IsProperLegalOfPitch χ' p → χ.IsChartOf F → χ'.IsChartOf H → cellSchur H = cellSchur F →
    (∃ t, χ'.ω.E = translate t χ.ω.E ∨ χ'.ω.E = translate t (rotate χ.ω.E)) →
    H ∈ markedFiber χ.ω (cellSchur χ.D)

/-- The prescribed marked fiber is closed under translation. -/
theorem markedFiber_translate {ω : MarkedInner} {Q : Lambda} {X : Diagram}
    (h : X ∈ markedFiber ω Q) (b : ℤ × ℤ) : translate b X ∈ markedFiber ω Q := by
  obtain ⟨B, hB, hc, hQ, ⟨t, rfl⟩ | ⟨t, rfl⟩⟩ := h
  · exact ⟨B, hB, hc, hQ, Or.inl ⟨b + t, by rw [translate_translate]⟩⟩
  · exact ⟨B, hB, hc, hQ, Or.inr ⟨b + t, by rw [translate_translate]⟩⟩

/-- The prescribed marked fiber is closed under the half-turn. -/
theorem markedFiber_rotate {ω : MarkedInner} {Q : Lambda} {X : Diagram}
    (h : X ∈ markedFiber ω Q) : rotate X ∈ markedFiber ω Q := by
  obtain ⟨B, hB, hc, hQ, ⟨t, rfl⟩ | ⟨t, rfl⟩⟩ := h
  · refine ⟨rotate B, isConnectedSkew_rotate hB, by rw [Chart.card_rotate]; exact hc,
      by rw [cellSchur_rotate, hQ], Or.inr ⟨-t, ?_⟩⟩
    rw [rotate_translate_eq, MarkedInner.rotate_compose hB.2.1]
  · refine ⟨rotate B, isConnectedSkew_rotate hB, by rw [Chart.card_rotate]; exact hc,
      by rw [cellSchur_rotate, hQ], Or.inl ⟨-t, ?_⟩⟩
    rw [rotate_translate_eq, ← MarkedInner.rotate_compose hB.2.1 ω.rotate,
      MarkedInner.rotate_rotate]

/-- The case `K = E + t` of `lem:fixed-mark`: the parent of `χ'` lies in the fiber of `χ`. -/
theorem fixedMark_translate (hF : FaithfulComposition) {χ χ' : Chart}
    (h : χ.IsProperLegal) (h' : χ'.IsProperLegal) (hq : χ'.ω.period = χ.ω.period) {t : ℤ × ℤ}
    (hE : χ'.ω.E = translate t χ.ω.E)
    (hs : cellSchur χ'.parent = cellSchur χ.parent) :
    χ'.parent ∈ markedFiber χ.ω (cellSchur χ.D) := by
  obtain ⟨hD, hDc, -, hω⟩ := h
  obtain ⟨hC, hCc, -, hη⟩ := h'
  have hω1 : (χ.ω.translate t).IsLegal := MarkedInner.isLegal_translate t hω
  have hCne : χ'.D.Nonempty := hC.2.1
  have hcomp : ∀ A : Diagram, (χ.ω.translate t).compose A = translate t (χ.ω.compose A) :=
    fun A => MarkedInner.compose_translate t A χ.ω
  have key : ∀ B : Diagram, IsConnectedSkew B → 2 ≤ B.card →
      χ'.parent = translate t (χ.ω.compose B) → χ'.parent ∈ markedFiber χ.ω (cellSchur χ.D) := by
    intro B hB hBc hpar
    have hBs : cellSchur (χ.ω.compose B) = cellSchur (χ.ω.compose χ.D) := by
      have : cellSchur χ'.parent = cellSchur (χ.ω.compose B) := by
        rw [hpar, cellSchur_translate]
      rw [← this]
      exact hs
    exact ⟨B, hB, hBc, hF χ.ω hω B χ.D hB hD hBs, Or.inl ⟨t, hpar⟩⟩
  have hAT : IsConnectedSkew (antitranspose χ'.D) ∧ 2 ≤ (antitranspose χ'.D).card :=
    ⟨isConnectedSkew_antitranspose hC, by rw [card_antitranspose]; exact hCc⟩
  rcases legal_fixedInner_cases hω1 hη hE hq with hη1 | ⟨-, ⟨ha, hb, hv⟩ | ⟨ha, hb, hv⟩⟩
  · -- the marks agree
    refine key χ'.D hC hCc ?_
    change χ'.ω.compose χ'.D = _
    rw [hη1, hcomp]
  · -- the ordinary double, `ω + t` of case (a) and `η` of case (b)
    have hg := MarkedInner.compose_antitranspose_gauge (D := antitranspose χ'.D)
      (hCne.image _) (ωa := χ.ω.translate t) (ωb := χ'.ω) hE.symm ha hb hv
    rw [antitranspose_antitranspose, hcomp] at hg
    exact key _ hAT.1 hAT.2 hg.symm
  · -- the ordinary double, `η` of case (a) and `ω + t` of case (b)
    have hg := MarkedInner.compose_antitranspose_gauge (D := χ'.D)
      hCne (ωa := χ'.ω) (ωb := χ.ω.translate t) hE hb ha hv
    rw [hcomp] at hg
    exact key _ hAT.1 hAT.2 hg

/-- **`lem:fixed-mark`**, from fixed-mark faithfulness. -/
theorem lemFixedMark_of_faithful (hF : FaithfulComposition) : LemFixedMark := by
  intro χ χ' p F H hχ hχ' hcF hcH hs ⟨t, ht⟩
  obtain ⟨a, ha⟩ := hcF
  obtain ⟨b, hb⟩ := hcH
  have hs' : cellSchur χ'.parent = cellSchur χ.parent := by
    rw [hb, ha, cellSchur_translate, cellSchur_translate] at hs
    exact hs
  have hq : χ'.ω.period = χ.ω.period := (hχ'.2).trans hχ.2.symm
  rw [hb]
  refine markedFiber_translate ?_ b
  rcases ht with ht | ht
  · exact fixedMark_translate hF hχ.1 hχ'.1 hq ht hs'
  · -- turn the second presentation
    have hr : χ'.rotate.parent = rotate χ'.parent := Chart.parent_rotate hχ'.1
    have hE : χ'.rotate.ω.E = translate (-t) χ.ω.E := by
      change SkewGluing.rotate χ'.ω.E = _
      rw [ht, rotate_translate_eq, SkewGluing.rotate_rotate]
    have hs'' : cellSchur χ'.rotate.parent = cellSchur χ.parent := by
      rw [hr, cellSchur_rotate]
      exact hs'
    have := fixedMark_translate hF hχ.1 hχ'.1.rotate hq hE hs''
    rw [hr] at this
    simpa [SkewGluing.rotate_rotate] using markedFiber_rotate this

/-- **`lem:fixed-mark`.** -/
theorem lemFixedMark : LemFixedMark := lemFixedMark_of_faithful faithfulComposition

end SkewRestorationClock
