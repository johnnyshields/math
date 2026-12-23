/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.WholeAntitranspose
import SkewGluing.OrdinaryFold.Empty

/-!
# Whole-mark transports, as one declaration

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Whole-mark transports" (`app:boundary`,
`rt:transports`, `eq:rt:empty-transports`).

`RtTransports` states the lemma in one place.  Antitransposition `AT` carries a legal positive mark
to a legal positive mark of the interchanged case (a) with (b), (c) with (d), keeping period and
width, the upper copy, the middle and the periodic union (hence both hatted clauses and every
translate of them), and carries every composite with a connected outer to the antitransposed
composite with the same coarse outer.  The two empty identities hold, and the whole chart
`atChart χ` of a proper legal chart is proper legal with the same area, period, width and score.

`rtTransports_proved` proves it unconditionally from the antitransposition of marks and charts.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- **`rt:transports`.** -/
def RtTransports : Prop :=
  -- positive marks
  (∀ ω : MarkedInner, ω.IsLegal → ω.W.Nonempty →
    ω.anti.IsLegal ∧
    (ω.case = .b → ω.anti.case = .a) ∧ (ω.case = .a → ω.anti.case = .b) ∧
    (ω.case = .c → ω.anti.case = .d) ∧ (ω.case = .d → ω.anti.case = .c) ∧
    ω.anti.period = ω.period ∧ ω.anti.width = ω.width ∧
    ω.anti.E = antitranspose ω.E ∧ ω.anti.upper = antitranspose ω.upper ∧
    ω.anti.middle = antitranspose ω.middle ∧
    (∀ x, x ∈ ω.anti.periodicUnion ↔ atVec x ∈ ω.periodicUnion) ∧
    ω.anti.NoHatAdjacency ∧
    (∀ D : Diagram, IsConnectedSkew D → ω.anti.compose D = antitranspose (ω.compose D))) ∧
  -- the two empty identities
  (∀ (E V : Diagram), IsConnectedSkew E → V.Nonempty →
    (emptyMarkV E).compose V = (emptyMarkH E).compose (antitranspose V) ∧
    antitranspose ((emptyMarkH E).compose V) =
      (emptyMarkH (antitranspose E)).compose (antitranspose V)) ∧
  -- whole charts
  (∀ χ : Chart, χ.IsProperLegal →
    (atChart χ).IsProperLegal ∧ (atChart χ).parent = antitranspose χ.parent ∧
    (atChart χ).parent.card = χ.parent.card ∧
    (atChart χ).ω.period = χ.ω.period ∧ (atChart χ).ω.width = χ.ω.width ∧
    (atChart χ).score = χ.score)

theorem rtTransports_proved : RtTransports := by
  refine ⟨fun ω hω hW => ?_, fun E V hE hV => ?_, fun χ hχ => ?_⟩
  · refine ⟨MarkedInner.isLegal_anti hω hW, ?_, ?_, ?_, ?_, MarkedInner.period_anti ω,
      MarkedInner.width_anti ω, rfl, MarkedInner.upper_anti ω, MarkedInner.middle_anti ω,
      fun x => MarkedInner.mem_periodicUnion_anti,
      MarkedInner.noHatAdjacency_anti hω.2.2.2.2, fun D hD => ?_⟩
    · intro h; simp [MarkedInner.anti_case, h, AttachCase.anti]
    · intro h; simp [MarkedInner.anti_case, h, AttachCase.anti]
    · intro h; simp [MarkedInner.anti_case, h, AttachCase.anti]
    · intro h; simp [MarkedInner.anti_case, h, AttachCase.anti]
    · exact (MarkedInner.antitranspose_compose_of_isLegal hω hD).symm
  · have hV' : (antitranspose V).Nonempty := antitranspose_nonempty_iff.mpr hV
    have h1 := compose_emptyMarks_antitranspose hV' E
    rw [antitranspose_antitranspose] at h1
    refine ⟨h1.symm, ?_⟩
    rw [compose_emptyMarks_antitranspose hV E,
      MarkedInner.antitranspose_compose (by simp [emptyMarkV, AttachCase.IsMixed]) hV',
      emptyMarkV_anti hE]
  · refine ⟨atChart_isProperLegal hχ, atChart_parent hχ, ?_, ?_, atChart_width χ,
      score_atChart χ⟩
    · rw [atChart_parent hχ, card_antitranspose]
    · by_cases h : χ.ω.W = ∅
      · rw [atChart_of_empty h]
        have hω := hχ.2.2.2
        have hem := (MarkedInner.IsLegalEmpty.isEmptyMark ⟨hω, h⟩)
        have hω' : χ.ω = emptyMarkH χ.ω.E := MarkedInner.eq_emptyMarkH hem
        have hE := hω.1.1
        change (emptyMarkH (antitranspose χ.ω.E)).period = χ.ω.period
        rw [OrdinaryFold.emptyMarkH_period (isConnectedSkew_antitranspose hE),
          span_antitranspose, hω']
        exact (OrdinaryFold.emptyMarkH_period hE).symm.trans (by rw [← hω'])
      · rw [atChart_of_nonempty (Finset.nonempty_iff_ne_empty.mpr h)]
        exact MarkedInner.period_anti _

end SkewRibbonRecognition
