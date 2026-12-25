/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/DivisorDescent.lean (cited tensor)
import Mathlib.Data.Nat.Find

/-!
# Finite descent on dividing pitches

Formalizes `shields-2026-skew-restoration-tensor.tex`, «The possible starts of a copy and the common
divisor» (`sec:starts`, `thm:divisor`) and «The prescribed marked fiber» (`sec:fiber`, `cor:fiber`).
The descent uses the smaller-pitch transfer of `lem:divisor-test` and the area induction's
one-step alternative. It does not assume restoration on an uncharted mate.
-/

namespace SkewRestorationTensor

variable {Diagram : Type*}

/-- A pitch is present if some proper chart of that pitch exists. -/
def HasPitch (chart : Diagram → ℕ → Diagram → Prop) (B : Diagram) (p : ℕ) : Prop :=
  ∃ E, chart B p E

/-- There is no proper chart at a strictly smaller nontrivial divisor of the given pitch. -/
def DivisorFree (chart : Diagram → ℕ → Diagram → Prop) (E : Diagram) (p : ℕ) : Prop :=
  ∀ d, d ∣ p → 1 < d → d < p → ¬ HasPitch chart E d

/-- A chart and its inner have the same charts at strictly smaller nontrivial dividing pitches,
in the sense that each such pair of charts has the same literal inner (`lem:divisor-test`). -/
def DivisorTransfer (chart : Diagram → ℕ → Diagram → Prop) : Prop :=
  ∀ ⦃B E p⦄, chart B p E → ∀ ⦃d⦄, d ∣ p → 1 < d → d < p →
    ∀ T, chart B d T ↔ chart E d T

/-- Minimizing among the proper dividing pitches leaves a divisor-free inner, keeping the given
inner if the pitch stays unchanged. At a smaller pitch the same literal inner occurs on both
original objects (`cor:fiber`). -/
theorem exists_divisor_free_chart {chart : Diagram → ℕ → Diagram → Prop}
    (transfer : DivisorTransfer chart) {B E : Diagram} {p : ℕ}
    (hp : 1 < p) (hBE : chart B p E) :
    ∃ g T, g ∣ p ∧ 1 < g ∧ g ≤ p ∧ chart B g T ∧ DivisorFree chart T g ∧
      (g = p → T = E) ∧ (g < p → chart E g T) := by
  classical
  let P (q : ℕ) := q ∣ p ∧ 1 < q ∧ HasPitch chart B q
  have hex : ∃ q, P q := ⟨p, Nat.dvd_refl p, hp, E, hBE⟩
  obtain ⟨hdvd, hg, T, hBT⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ p := Nat.find_min' hex ⟨Nat.dvd_refl p, hp, E, hBE⟩
  have free {U : Diagram} (hBU : chart B (Nat.find hex) U) :
      DivisorFree chart U (Nat.find hex) := by
    rintro d hd hd1 hlt ⟨V, hUV⟩
    exact (Nat.not_le_of_lt hlt) (Nat.find_min' hex
      ⟨Nat.dvd_trans hd hdvd, hd1, V, (transfer hBU hd hd1 hlt V).mpr hUV⟩)
  by_cases heq : Nat.find hex = p
  · have hBE' : chart B (Nat.find hex) E := heq.symm ▸ hBE
    exact ⟨_, E, hdvd, hg, hle, hBE', free hBE', fun _ => rfl,
      fun hlt => (Nat.ne_of_lt hlt heq).elim⟩
  · refine ⟨_, T, hdvd, hg, hle, hBT, free hBT, fun h => (heq h).elim, ?_⟩
    intro hlt
    exact (transfer hBE hdvd hg hlt T).mp hBT

/-- At the smallest common dividing pitch the inners agree up to turn and are divisor-free.
The one-step alternative is applied only to charts of the original parents (`thm:divisor`). -/
theorem exists_common_divisor_free_inner {chart : Diagram → ℕ → Diagram → Prop}
    {mate : Diagram → Diagram → Prop} {turn : Diagram → Diagram}
    (transfer : DivisorTransfer chart)
    (turnChart : ∀ ⦃B E p⦄, chart B p E → chart (turn B) p (turn E))
    (step : ∀ ⦃B H E K p⦄, chart B p E → chart H p K → mate B H → K ≠ E → K ≠ turn E →
      ∃ d E' K', d ∣ p ∧ 1 < d ∧ d < p ∧ chart B d E' ∧ chart H d K')
    {B H : Diagram} {p : ℕ} (hMate : mate B H) {E K : Diagram}
    (hBE : chart B p E) (hHK : chart H p K) (hne : K ≠ E) (hnt : K ≠ turn E) :
    ∃ g T, g ∣ p ∧ 1 < g ∧ g < p ∧ DivisorFree chart T g ∧
      ∀ X ∈ [B, H, E, K], chart X g T ∨ chart X g (turn T) := by
  classical
  let P (d : ℕ) := d ∣ p ∧ 1 < d ∧ d < p ∧ HasPitch chart B d ∧ HasPitch chart H d
  have existsP : ∃ d, P d := by
    obtain ⟨d, T, U, hd, hd1, hdp, hBT, hHU⟩ := step hBE hHK hMate hne hnt
    exact ⟨d, hd, hd1, hdp, ⟨T, hBT⟩, ⟨U, hHU⟩⟩
  let g := Nat.find existsP
  obtain ⟨hgp, hg1, hlt, ⟨T, hBT⟩, ⟨U, hHU⟩⟩ := Nat.find_spec existsP
  have ltNotP (d : ℕ) (hd : d < g) : ¬ P d := fun h =>
    (Nat.not_le_of_lt hd) (Nat.find_min' existsP h)
  have aligned : U = T ∨ U = turn T := by
    by_contra e
    obtain ⟨d, V, W, hd, hd1, hdg, hBV, hHW⟩ :=
      step hBT hHU hMate (fun h => e (Or.inl h)) (fun h => e (Or.inr h))
    exact ltNotP d hdg ⟨Nat.dvd_trans hd hgp, hd1, Nat.lt_trans hdg hlt, ⟨V, hBV⟩, ⟨W, hHW⟩⟩
  have free : DivisorFree chart T g := by
    rintro d hd hd1 hdg ⟨V, hTV⟩
    have hU : HasPitch chart U d := by
      rcases aligned with rfl | rfl
      · exact ⟨V, hTV⟩
      · exact ⟨turn V, turnChart hTV⟩
    obtain ⟨W, hUW⟩ := hU
    exact ltNotP d hdg ⟨Nat.dvd_trans hd hgp, hd1, Nat.lt_trans hdg hlt,
      ⟨V, (transfer hBT hd hd1 hdg V).mpr hTV⟩,
      ⟨W, (transfer hHU hd hd1 hdg W).mpr hUW⟩⟩
  have hET := (transfer hBE hgp hg1 hlt T).mp hBT
  have hKU := (transfer hHK hgp hg1 hlt U).mp hHU
  refine ⟨g, T, hgp, hg1, hlt, free, ?_⟩
  intro X hX
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
  rcases hX with rfl | rfl | rfl | rfl
  · exact Or.inl hBT
  · exact aligned.elim (fun h => Or.inl (h ▸ hHU)) (fun h => Or.inr (h ▸ hHU))
  · exact Or.inl hET
  · exact aligned.elim (fun h => Or.inl (h ▸ hKU)) (fun h => Or.inr (h ▸ hKU))

end SkewRestorationTensor
