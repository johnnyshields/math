/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ChartDescent.lean (cited tensor)
import SkewRestorationTensor.ChartWordBounds
import SkewRestorationTensor.DivisorDescent
import Mathlib.Data.Nat.Prime.Basic

/-!
# Divisor descent on actual charts

The finite descent of `thm:divisor` on southwest-normalized diagrams, with its transfer input
supplied by the word form of `lem:divisor-test`. Only the one-step common divisor production in
`sec:starts` is left as an input.
-/

namespace SkewRestorationTensor

open SkewGluing

/-- A connected diagram in its southwest-normalized position. -/
abbrev NormalDiagram := {B : Diagram // IsConnectedSkew B ∧ sw B = 0}

/-- A proper chart of prescribed pitch and normalized literal inner. -/
def NormalChart (B : NormalDiagram) (p : ℕ) (E : NormalDiagram) : Prop :=
  ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B.val ∧ χ.period = p ∧ normalize χ.ω.E = E.val

/-- Half-turn followed by southwest normalization. -/
def normalTurn (B : NormalDiagram) : NormalDiagram := by
  have h := isConnectedSkew_rotate B.2.1
  refine ⟨normalize (rotate B.val), isConnectedSkew_translate _ h, ?_⟩
  rw [SkewGluing.normalize, sw_translate h.2.1, add_neg_cancel]

private theorem translate_chart (χ : Chart) {B : Diagram} (h : χ.IsChartOf B) (u : ℤ × ℤ) :
    χ.IsChartOf (translate u B) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨u + t, by rw [ht, translate_translate]⟩

private theorem chart_of_normalize {χ : Chart} {B : Diagram} (h : χ.IsChartOf (normalize B)) :
    χ.IsChartOf B := by
  have he : translate (sw B) (normalize B) = B := by
    rw [SkewGluing.normalize, translate_translate, add_neg_cancel, translate_zero]
  exact he ▸ translate_chart χ h (sw B)

/-- The actual rotated chart supplies the half-turn action on normalized charts. -/
theorem NormalChart.turn {B E : NormalDiagram} {p : ℕ} (h : NormalChart B p E) :
    NormalChart (normalTurn B) p (normalTurn E) := by
  obtain ⟨χ, hχ, hB, hp, hE⟩ := h
  have hr := TwoRoots.chart_rotate hχ hB
  refine ⟨χ.rotate, hχ.rotate, translate_chart χ.rotate hr _, ?_, ?_⟩
  · change χ.ω.rotate.period = p
    rw [MarkedInner.period_rotate]
    exact hp
  · change normalize (rotate χ.ω.E) = normalize (rotate E.val)
    have he : rotate (normalize χ.ω.E) = translate (sw χ.ω.E) (rotate χ.ω.E) := by
      rw [SkewGluing.normalize, rotate_translate_eq, neg_neg]
    rw [← hE, he]
    exact (normalize_translate (isConnectedSkew_rotate hχ.2.2.2.1.1).2.1 _).symm

/-- The word divisor test transports every smaller dividing chart with its normalized inner,
not just the existence of some chart of that pitch. -/
theorem normalChart_divisorTransfer : DivisorTransfer NormalChart := by
  intro B E p h g hdiv hg hgp T
  obtain ⟨χ, hχ, hB, hp, hE⟩ := h
  obtain ⟨_, hExists, hInner⟩ := divisor_test_words B.2.1 hχ hB hp hg hgp hdiv
  constructor
  · rintro ⟨ψ, hψ, hψB, hψg, hψT⟩
    obtain ⟨ξ, hξ, hξE, hξg⟩ := hExists.mp ⟨ψ, hψ, hψB, hψg⟩
    obtain ⟨v, hv⟩ := hInner ψ ξ hψ hψB hψg hξ hξE hξg
    refine ⟨ξ, hξ, hE ▸ translate_chart ξ hξE _, hξg, ?_⟩
    rw [hv, normalize_translate hψ.2.2.2.1.1.2.1, hψT]
  · rintro ⟨ξ, hξ, hξE, hξg, hξT⟩
    have hξE' := chart_of_normalize (χ := ξ) (hE.symm ▸ hξE)
    obtain ⟨ψ, hψ, hψB, hψg⟩ := hExists.mpr ⟨ξ, hξ, hξE', hξg⟩
    obtain ⟨v, hv⟩ := hInner ψ ξ hψ hψB hψg hξ hξE' hξg
    refine ⟨ψ, hψ, hψB, hψg, ?_⟩
    rwa [hv, normalize_translate hψ.2.2.2.1.1.2.1] at hξT

/-- The actual divisor alternative follows from a single-step common divisor producer, using
proved transfer, rotation, and finite descent rather than taking them as new hypotheses. -/
theorem normal_common_divisor_free_inner_of_step {B H E K : NormalDiagram} {p : ℕ}
    (step : ∀ ⦃B' H' E' K' d⦄, NormalChart B' d E' → NormalChart H' d K' →
      cellSchur B'.val = cellSchur H'.val → K' ≠ E' → K' ≠ normalTurn E' →
      ∃ g T U, g ∣ d ∧ 1 < g ∧ g < d ∧ NormalChart B' g T ∧ NormalChart H' g U)
    (hB : NormalChart B p E) (hH : NormalChart H p K)
    (hSchur : cellSchur B.val = cellSchur H.val) (hne : K ≠ E) (hnt : K ≠ normalTurn E) :
    ∃ g T, g ∣ p ∧ 1 < g ∧ g < p ∧ DivisorFree NormalChart T g ∧
      ∀ X ∈ [B, H, E, K], NormalChart X g T ∨ NormalChart X g (normalTurn T) :=
  exists_common_divisor_free_inner (chart := NormalChart) (turn := normalTurn)
    normalChart_divisorTransfer (fun ⦃_ _ _⦄ h => NormalChart.turn h) step
    hSchur hB hH hne hnt

/-- A chart at a prime pitch has no nontrivial proper divisor pitch, for any parent diagram. -/
theorem no_proper_divisor_pitch_of_prime {B : Diagram} {p g : ℕ}
    (hp : p.Prime) (hdiv : g ∣ p) (hg : 1 < g) (hgp : g < p) : ¬ HasProperPitch B g := by
  rcases (Nat.dvd_prime hp).mp hdiv with he | he <;> omega

/-- A score-minimal proper pitch has no smaller proper dividing pitch on its inner (`cor:fiber`). -/
theorem inner_divisor_free_of_score_minimal {B : Diagram} {χ : Chart} {p g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hp : χ.period = p)
    (minimal : ∀ d, HasProperPitch B d → score (span B) p ≤ score (span B) d)
    (hdiv : g ∣ p) (hg : 1 < g) (hgp : g < p) : ¬ HasProperPitch χ.ω.E g := by
  intro he
  have hB' := (properPitch_parent_iff_inner hB hχ hch hp hg hgp hdiv).mpr he
  exact (not_le.mpr (score_lt_of_dvd hdiv hgp)) (minimal g hB')

end SkewRestorationTensor
