-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveResidueCompose.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveResidueCompose.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveResidueCompose.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.InductionStatement
import SkewRibbonPeriod.Aligned.LiftSection.ResidueCore
import SkewGluing.Decoder.Ports

/-!
# The residue class of a positive composite at the phase of its mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`, `eq:coding`, `eq:caps`): for a
legal ordinary-(a) mark `ω` of positive width with coincident phases `s = t = τ`, the entries of the
lists of the literal composite `J ∘_ω U` congruent to `τ` modulo the period are exactly `q` times
the lists of `J`, plus `τ`.

The two variable slots of block `j` of the composite read the outer words `X_J(j)`, `Y_J(j)`
(`MarkedInner.IsLegal.compose_ports`); the residue class `τ` meets the span `m q + w` of the
composite only at the slots `j q + τ`, `0 ≤ j ≤ m`, because `0 < τ < w < q`; and the caps
`X_J(0) = 0`, `Y_J(0) = 1`, `X_J(m) = 1`, `Y_J(m) = 0` give the selected endpoints.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- Membership in the upper list of a connected diagram, read on the closed word. -/
theorem mem_betaX_iff_Xw {P : Diagram} (hP : IsConnectedSkew P) (x : ℤ) :
    x ∈ betaX P ↔ 1 ≤ x ∧ x ≤ (span P : ℤ) ∧ Xw P x = 1 := by
  have hsp := span_pos hP
  rw [betaX_iff_word hP]
  constructor
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨hsp, le_rfl, Xw_span hsp⟩
    · exact ⟨h1, h2.le, by rw [Xw_of_mem h1 h2]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩
    rcases lt_or_eq_of_le h2 with h | h
    · exact Or.inr ⟨h1, h, by rw [← Xw_of_mem h1 h]; exact h3⟩
    · exact Or.inl h

/-- Membership in the lower list of a connected diagram, read on the closed word. -/
theorem mem_betaY_iff_Yw {P : Diagram} (hP : IsConnectedSkew P) (y : ℤ) :
    y ∈ betaY P ↔ 0 ≤ y ∧ y < (span P : ℤ) ∧ Yw P y = 1 := by
  have hsp := span_pos hP
  rw [betaY_iff_word hP]
  constructor
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨le_rfl, by omega, Yw_zero P⟩
    · exact ⟨by omega, h2, by rw [Yw_of_mem h1 h2]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩
    rcases eq_or_lt_of_le h1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨by omega, h2, by rw [← Yw_of_mem (by omega) h2]; exact h3⟩

variable {ω : MarkedInner} {A : Diagram}

/-- **The upper residue class of a positive ordinary-(a) composite at the phase `τ`.** -/
theorem residue_betaX_compose_positive (h : ω.IsLegalNonempty) (hA : IsConnectedSkew A)
    (hca : ω.case = .a) {τ : ℤ} (hph : ω.IsPhases τ τ) (x : ℤ) :
    (x ∈ betaX (ω.compose A) ∧ ω.period ∣ x - τ) ↔ ∃ x' ∈ betaX A, x = ω.period * x' + τ := by
  have hC : IsConnectedSkew (ω.compose A) := h.1.isConnectedSkew_compose hA
  have hN := span_compose_Z h.1 hA
  have hq := h.width_lt_period
  have hw := h.width_pos
  obtain ⟨hs1, hs2, -, -, -, -⟩ := id hph
  have hm := span_pos hA
  rw [mem_betaX_iff_Xw hC]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, j, hj⟩
    have hx : x = ω.period * j + τ := by linarith
    have hj0 : 0 ≤ j := by
      by_contra hneg
      replace hneg := not_le.1 hneg
      nlinarith
    have hjm : j ≤ (span A : ℤ) := by
      by_contra hneg
      replace hneg := not_le.1 hneg
      nlinarith
    have hp := h.1.compose_ports (s := τ) (t := τ) (Or.inr ⟨h.2, hph⟩) hA j hj0 hjm
    rw [hca] at hp
    have hX : Xw (ω.compose A) (j * ω.period + τ) = Xw A j := congrArg Prod.fst hp
    refine ⟨j, (mem_betaX_iff_Xw hA j).2 ⟨?_, hjm, ?_⟩, hx⟩
    · rcases eq_or_lt_of_le hj0 with h0 | h0
      · exfalso
        subst h0
        rw [hx] at h3
        have : Xw (ω.compose A) (0 * ω.period + τ) = 1 := by
          simpa using h3
        rw [hX, Xw_zero] at this
        omega
      · omega
    · rw [← hX, ← h3, hx]; congr 1; ring
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hj1, hj2, hj3⟩ := (mem_betaX_iff_Xw hA j).1 hj
    have hp := h.1.compose_ports (s := τ) (t := τ) (Or.inr ⟨h.2, hph⟩) hA j (by omega) hj2
    rw [hca] at hp
    have hX : Xw (ω.compose A) (j * ω.period + τ) = Xw A j := congrArg Prod.fst hp
    refine ⟨⟨?_, ?_, ?_⟩, j, by ring⟩
    · nlinarith
    · rw [hN]; nlinarith
    · rw [show ω.period * j + τ = j * ω.period + τ by ring, hX]; exact hj3

/-- **The lower residue class of a positive ordinary-(a) composite at the phase `τ`.** -/
theorem residue_betaY_compose_positive (h : ω.IsLegalNonempty) (hA : IsConnectedSkew A)
    (hca : ω.case = .a) {τ : ℤ} (hph : ω.IsPhases τ τ) (y : ℤ) :
    (y ∈ betaY (ω.compose A) ∧ ω.period ∣ y - τ) ↔ ∃ y' ∈ betaY A, y = ω.period * y' + τ := by
  have hC : IsConnectedSkew (ω.compose A) := h.1.isConnectedSkew_compose hA
  have hN := span_compose_Z h.1 hA
  have hq := h.width_lt_period
  have hw := h.width_pos
  obtain ⟨hs1, hs2, -, -, -, -⟩ := id hph
  have hm := span_pos hA
  rw [mem_betaY_iff_Yw hC]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, j, hj⟩
    have hx : y = ω.period * j + τ := by linarith
    have hj0 : 0 ≤ j := by
      by_contra hneg
      replace hneg := not_le.1 hneg
      nlinarith
    have hjm : j ≤ (span A : ℤ) := by
      by_contra hneg
      replace hneg := not_le.1 hneg
      nlinarith
    have hp := h.1.compose_ports (s := τ) (t := τ) (Or.inr ⟨h.2, hph⟩) hA j hj0 hjm
    rw [hca] at hp
    have hY : Yw (ω.compose A) (j * ω.period + τ) = Yw A j := congrArg Prod.snd hp
    have hY1 : Yw A j = 1 := by
      rw [← hY, ← h3, hx]; congr 1; ring
    refine ⟨j, (mem_betaY_iff_Yw hA j).2 ⟨hj0, ?_, hY1⟩, hx⟩
    rcases lt_or_eq_of_le hjm with h0 | h0
    · exact h0
    · exfalso
      rw [h0, Yw_span hm] at hY1
      omega
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hj1, hj2, hj3⟩ := (mem_betaY_iff_Yw hA j).1 hj
    have hp := h.1.compose_ports (s := τ) (t := τ) (Or.inr ⟨h.2, hph⟩) hA j hj1 hj2.le
    rw [hca] at hp
    have hY : Yw (ω.compose A) (j * ω.period + τ) = Yw A j := congrArg Prod.snd hp
    refine ⟨⟨?_, ?_, ?_⟩, j, by ring⟩
    · nlinarith
    · rw [hN]; nlinarith
    · rw [show ω.period * j + τ = j * ω.period + τ by ring, hY]; exact hj3

/-- **The residue quotient of a positive ordinary-(a) composite** (`eq:capped-core-quotient`,
`eq:coding`, `eq:caps`): `X ∩ (τ + qℤ) = q X_J + τ` and `Y ∩ (τ + qℤ) = q Y_J + τ`. -/
theorem residueQuotient_compose_positive (h : ω.IsLegalNonempty) (hA : IsConnectedSkew A)
    (hca : ω.case = .a) {τ : ℤ} (hph : ω.IsPhases τ τ) :
    ResidueQuotient (ω.compose A) ω.period τ A :=
  ⟨residue_betaX_compose_positive h hA hca hph, residue_betaY_compose_positive h hA hca hph⟩

/-- The same for a translate of the composite. -/
theorem residueQuotient_translate_compose_positive (h : ω.IsLegalNonempty)
    (hA : IsConnectedSkew A) (hca : ω.case = .a) {τ : ℤ} (hph : ω.IsPhases τ τ) (v : ℤ × ℤ) :
    ResidueQuotient (translate v (ω.compose A)) ω.period τ A := by
  have hC : IsConnectedSkew (ω.compose A) := h.1.isConnectedSkew_compose hA
  exact ⟨fun x => by
      rw [mem_betaX_translate hC]; exact residue_betaX_compose_positive h hA hca hph x,
    fun y => by
      rw [mem_betaY_translate hC]; exact residue_betaY_compose_positive h hA hca hph y⟩

end SkewRibbonPeriod
