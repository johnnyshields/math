-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RibbonPhases.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RibbonPhases.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RibbonPhases.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RibbonNatives

/-!
# Positive coincidence is impossible on a ribbon

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:coprime-exit`): "positive coincidence is impossible on a ribbon: its two
middle phases are the extreme phases".

A connected skew diagram with empty interior has one cell on each diagonal
(`diag_singleton_of_ribbon`).  For an ordinary legal nonempty mark on a ribbon the offsets
`dLo`, `dHi` agree on the marked residues, which forces the phases `(s, t) = (w, 0)`
(`phases_of_ribbon`); hence the mark is not coincident (`markKind_ne_coincident_of_ribbon`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem diag_singleton_of_ribbon {E : Diagram} (hE : IsConnectedSkew E) (hI : interior E = ∅)
    {k : ℤ} (hk : k ∈ contents E) : diagLo E k = diagHi E k := by
  have hsh := isConnectedSkew_iff_diagonal.mp hE
  by_contra hne
  have hlt : diagLo E k < diagHi E k := lt_of_le_of_ne (diagLo_le_diagHi hk) hne
  have h1 : (diagLo E k, diagLo E k + k) ∈ E := by
    have := diagLo_mem hk; exact this
  have h2 : (diagHi E k, diagHi E k + k) ∈ E := diagHi_mem hk
  have h3 := hsh.2.2.1 _ h1 _ h2 (by simp [content]) (diagLo E k + 1)
    (Finset.mem_Icc.mpr ⟨by simp, by simp; omega⟩)
  have : (diagLo E k, diagLo E k + k) ∈ interior E := by
    unfold interior
    simp only [Finset.mem_filter]
    refine ⟨h1, ?_⟩
    have e : (diagLo E k, diagLo E k + k) + eCell = (diagLo E k + 1, diagLo E k + 1 + k) := by
      ext <;> simp [eCell] <;> ring
    rw [e]
    simpa [content] using h3
  rw [hI] at this
  simp at this

theorem phases_of_ribbon {ω : MarkedInner} (h : ω.IsLegalNonempty) (hord : ¬ ω.case.IsMixed)
    (hI : interior ω.E = ∅) {s t : ℤ} (hph : ω.IsPhases s t) : s = ω.widthZ ∧ t = 0 := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hE := h.1.1.1
  have hcE := h.1.1.contents_eq
  have sing : ∀ a : ℤ, 0 ≤ a → a ≤ ω.period + ω.widthZ - 1 → ω.lo a = ω.hi a := by
    intro a h0 h1
    have : minContent ω.E + a ∈ contents ω.E := by
      rw [hcE, Finset.mem_Icc]
      have : (ω.width : ℤ) = ω.widthZ := rfl
      omega
    exact diag_singleton_of_ribbon hE hI this
  have hoff : ∀ b : ℤ, 0 ≤ b → b ≤ ω.widthZ - 1 → ω.dLo b = ω.dHi b := by
    intro b h0 h1
    unfold dLo dHi
    rw [sing b h0 (by omega), sing (b + ω.period) (by omega) (by omega)]
  have hz := ordT_cases hord
  have key : ∀ b : ℤ, 0 ≤ b → b ≤ ω.widthZ - 1 →
      ((b < t) ↔ (s ≤ b)) := by
    intro b h0 h1
    have o := ord_offsets h hord hph h0 h1
    have e := hoff b h0 h1
    rcases hz with hz | hz
    · obtain ⟨a1, a2, a3, a4⟩ := o.1 hz
      by_cases hb : b < t <;> by_cases hc : s ≤ b
      · exact ⟨fun _ => hc, fun _ => hb⟩
      · have := a1 hb; have := a4 (by omega); omega
      · have := a3 hc; have := a2 (by omega); omega
      · exact ⟨fun x => absurd x hb, fun x => absurd x hc⟩
    · obtain ⟨a1, a2, a3, a4⟩ := o.2 hz
      by_cases hb : b < t <;> by_cases hc : s ≤ b
      · exact ⟨fun _ => hc, fun _ => hb⟩
      · have := a1 hb; have := a4 (by omega); omega
      · have := a3 hc; have := a2 (by omega); omega
      · exact ⟨fun x => absurd x hb, fun x => absurd x hc⟩
  have t0 : t = 0 := by
    have := key 0 le_rfl (by omega)
    by_contra hne
    have : 0 < t := by omega
    have := this
    have := (key 0 le_rfl (by omega)).1 this
    omega
  refine ⟨?_, t0⟩
  by_contra hne
  have hlt : s < ω.widthZ := by omega
  have := (key s (by omega) (by omega)).2 le_rfl
  omega

/-- **`prop:coprime-exit`, positive coincidence on a ribbon.**  A nonempty ordinary mark on a
ribbon is not coincident: `s = w ≥ 1` while `t = 0`. -/
theorem markKind_ne_coincident_of_ribbon {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hord : ¬ ω.case.IsMixed) (hI : interior ω.E = ∅) : markKind ω ≠ .coincident := by
  obtain ⟨s, t, hph⟩ := h.exists_phases
  obtain ⟨hs, ht⟩ := phases_of_ribbon h hord hI hph
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hmid := h.contents_middle hph
  have hne : (contents ω.middle).Nonempty := by
    rw [hmid]; exact ⟨minContent ω.E + s, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hS : minContent ω.middle = minContent ω.E + s := by
    apply minContent_eq_of
    · rw [hmid]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    · intro j hj; rw [hmid, Finset.mem_Icc] at hj; exact hj.1
  have hT : maxContent ω.middle = minContent ω.E + ω.period + t - 1 := by
    apply maxContent_eq_of
    · rw [hmid]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · intro j hj; rw [hmid, Finset.mem_Icc] at hj; exact hj.2
  intro hcoin
  unfold markKind at hcoin
  have hwne : ω.width ≠ 0 := by
    have : (ω.width : ℤ) = ω.widthZ := rfl
    omega
  rw [if_neg hwne] at hcoin
  by_cases hst : phaseS ω = phaseT ω
  · unfold phaseS phaseT at hst
    rw [hS, hT] at hst
    omega
  · rw [if_neg hst] at hcoin
    cases hcoin

end SkewRibbonPeriod
