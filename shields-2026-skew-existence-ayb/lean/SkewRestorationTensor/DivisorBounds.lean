/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/DivisorBounds.lean (cited tensor)
import SkewRestorationTensor.BoundaryWords

/-!
# Divisor-pitch seat bounds

The repeated upper and lower labeled-seat bounds in `lem:divisor-test` force at most two
varying residues.  A span of at least two periods then gives a proper chart.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

/-- Repeated bounds with only two excess upper seats allow at most two varying residues. -/
theorem varying_residues_le_two_of_bounds {B : Diagram} {g : ℕ}
    (hB : IsConnectedSkew B) (hg : 0 < g) (hspan : g ≤ span B + 1)
    (upper lower : Finset (Label × ℕ))
    (hupper : upper.card = g + 1) (hlower : lower.card = g - 1)
    (hlower_range : ∀ a ∈ lower, a.2 < g)
    (hlo : ∀ l r, (l, r) ∈ lower → ∀ k, k ≤ span B → k % g = r →
      support (wordX B) (wordY B) l k = 1)
    (hhi : ∀ l k, k ≤ span B → support (wordX B) (wordY B) l k = 1 →
      (l, k % g) ∈ upper) :
    (diagramVariesSet B g).card ≤ 2 := by
  classical
  have hsub : lower ⊆ upper := by
    intro a ha
    obtain ⟨l, r⟩ := a
    have hr : r < g := hlower_range _ ha
    have hrB : r ≤ span B := by omega
    have hmod : r % g = r := Nat.mod_eq_of_lt hr
    have hs := hlo l r ha r hrB hmod
    simpa [hmod] using hhi l r hrB hs
  have hvar : diagramVariesSet B g ⊆ upper \ lower := by
    intro a ha
    obtain ⟨l, r⟩ := a
    have hv := (mem_variesSet.mp ha).2
    obtain ⟨i, hi, j, hj, hir, hjr, hne⟩ := varies_iff_support.mp hv
    have hiB : i ≤ span B := by have := Finset.mem_range.mp hi; omega
    have hjB : j ≤ span B := by have := Finset.mem_range.mp hj; omega
    change support (wordX B) (wordY B) l i ≠ support (wordX B) (wordY B) l j at hne
    have hi01 := support_binary (closedWord_wordX_wordY hB) l hiB
    have hj01 := support_binary (closedWord_wordX_wordY hB) l hjB
    apply Finset.mem_sdiff.mpr
    constructor
    · rcases hi01 with hi0 | hi1
      · have hj1 : support (wordX B) (wordY B) l j = 1 := by omega
        simpa [hjr] using hhi l j hjB hj1
      · simpa [hir] using hhi l i hiB hi1
    · intro hl
      have h1 := hlo l r hl i hiB hir
      have h2 := hlo l r hl j hjB hjr
      exact hne (h1.trans h2.symm)
  have hc := Finset.card_le_card hvar
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hupper, hlower] at hc
  omega

/-- A proper divisor pitch occurs at least twice in one original period. -/
theorem two_periods_of_proper_divisor {g p : ℕ}
    (_hg : 0 < g) (hgp : g < p) (hdvd : g ∣ p) : 2 * g ≤ p := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 2 ≤ k := by
    by_contra h
    have hk' : k < 2 := by omega
    interval_cases k <;> simp_all
  have := Nat.mul_le_mul_left g hk
  nlinarith

/-- Seat bounds and a span of two periods produce a proper chart at that pitch. -/
theorem chart_of_divisor_bounds {B : Diagram} {g : ℕ}
    (hB : IsConnectedSkew B) (hg : 2 ≤ g) (hspan : 2 * g ≤ span B)
    (upper lower : Finset (Label × ℕ))
    (hupper : upper.card = g + 1) (hlower : lower.card = g - 1)
    (hlower_range : ∀ a ∈ lower, a.2 < g)
    (hlo : ∀ l r, (l, r) ∈ lower → ∀ k, k ≤ span B → k % g = r →
      support (wordX B) (wordY B) l k = 1)
    (hhi : ∀ l k, k ≤ span B → support (wordX B) (wordY B) l k = 1 →
      (l, k % g) ∈ upper) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = g ∧
      χ.ω.width = span B % g ∧ span χ.D = span B / g ∧
      span χ.ω.E = g + span B % g ∧ χ.D.card < B.card ∧ χ.ω.E.card < B.card := by
  have hV := varying_residues_le_two_of_bounds hB (by omega) (by omega)
    upper lower hupper hlower hlower_range hlo hhi
  have hM : 2 ≤ span B / g := (Nat.le_div_iff_mul_le (by omega)).2 hspan
  have hw : span B % g < g := Nat.mod_lt _ (by omega)
  have hN : span B = (span B / g) * g + span B % g := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod (span B) g).symm
  obtain ⟨χ, hlegal, hchart, hp, hw', hD, hE, -, -, hDA, hEA, -⟩ :=
    two_slots_chart_exit hB hg hM hw hN hV
  exact ⟨χ, hlegal, hchart, hp, hw', hD, hE, hDA, hEA⟩

/-- The same span condition holds for the one-copy inner of span `p + w`. -/
theorem one_copy_two_periods {g p w : ℕ}
    (hg : 0 < g) (hgp : g < p) (hdvd : g ∣ p) : 2 * g ≤ p + w := by
  have := two_periods_of_proper_divisor hg hgp hdvd
  omega

/-- The divisor test also produces a chart on an inner of span `p + w`. -/
theorem one_copy_chart_of_divisor_bounds {B : Diagram} {g p w : ℕ}
    (hB : IsConnectedSkew B) (hg : 2 ≤ g) (hgp : g < p) (hdvd : g ∣ p)
    (hspan : span B = p + w) (upper lower : Finset (Label × ℕ))
    (hupper : upper.card = g + 1) (hlower : lower.card = g - 1)
    (hlower_range : ∀ a ∈ lower, a.2 < g)
    (hlo : ∀ l r, (l, r) ∈ lower → ∀ k, k ≤ span B → k % g = r →
      support (wordX B) (wordY B) l k = 1)
    (hhi : ∀ l k, k ≤ span B → support (wordX B) (wordY B) l k = 1 →
      (l, k % g) ∈ upper) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = g ∧
      χ.ω.width = span B % g ∧ span χ.D = span B / g ∧
      span χ.ω.E = g + span B % g ∧ χ.D.card < B.card ∧ χ.ω.E.card < B.card := by
  apply chart_of_divisor_bounds hB hg _ upper lower hupper hlower hlower_range hlo hhi
  rw [hspan]
  exact one_copy_two_periods (by omega) hgp hdvd

end SkewRestorationTensor
