-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Fold/FoldChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Fold/FoldChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Fold/FoldChart.lean (dependency closure of the cell admission)
import SkewGluing.FoldSupplied.HypOrdinary
import SkewGluing.FoldSupplied.HypMixed
import SkewRibbonPeriod.Fold.LineOuter
import SkewRibbonPeriod.Fold.ChartWords
import SkewRibbonPeriod.ChartScore
import SkewRibbonPeriod.Fold.Cycles
import SkewGluing.NecessityReduction.Statements

/-!
# One-chart reconstruction

Formalizes `shields-2026-skew-ribbon-period.tex`, "A fold from one original line chart"
(`sec:fold`, `thm:fold`).

`FoldData F g A c L` collects the numerical and word hypotheses of `thm:fold` on a diagram `F`
of span `L g + c`, `0 < c < g`, `2 ≤ A`, `2 A ≤ L`: both boundary words are `g`-periodic on the
interior `c < k < L g`.

`fold_chart` is `thm:fold`: if `F` has a proper legal chart `χ` with nonempty mark of period
`A g` (any of the four attachment cases) on an outer of at least two diagonals, then `F` has a
proper legal chart with a nonempty mark of period `g` and width exactly `c`, whose inner has span
`g + c` and whose outer is the line of `L` cells.  `fold_chart_score` records the score
`(c, g + c)` of the new chart.

**Differs from the paper's route.**  The paper reads the generic bits of the synchronized words,
defines the retained marked copies cell by cell and verifies conditions I--IV directly.  Here the
generic bits of the words of `F` give the class hypotheses of the residue folds of the supplied
inner (`SkewGluing.FoldSupplied.ordinary_fold_lift`, `SkewGluing.FoldSupplied.mixed_fold_lift`),
which build the legal mark and lift it to `F` by aligned composition; the antitransposed and the
rotated comparisons give cases (b) and (c).  The theorem needs neither the singleton pins of the
original chart (they follow from legality) nor the line shape of the original outer, which is only
used through its span.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.FoldSupplied SkewGluing.OrdinaryFold SkewGluing.OrdinaryDrift

/-- The hypotheses of `thm:fold` on a diagram `F`: span `L g + c`, `0 < c < g`, `2 ≤ A`,
`2 A ≤ L`, and both boundary words `g`-periodic on the interior `c < k < L g`. -/
structure FoldData (F : Diagram) (g A c L : ℕ) : Prop where
  A_ge : 2 ≤ A
  g_pos : 0 < g
  c_pos : 0 < c
  c_lt : c < g
  L_ge : 2 * A ≤ L
  span_eq : span F = L * g + c
  perA : GPeriodicOn (fun k => wordA F (k : ℤ)) g c L
  perB : GPeriodicOn (fun k => wordB F (k : ℤ)) g c L

/-- Residue classes of a set whose window members follow a function of the residue are full or
empty, off an excluded set of residues. -/
theorem fullOrEmpty_of_residues {S : Finset ℕ} {g p : ℕ} {Ex : ℕ → Prop} (hg : 0 < g)
    (hgr : g ∣ p) (V : ℕ → ℤ)
    (hS : ∀ k, 1 ≤ k → k < p → ¬ Ex (k % g) → (k ∈ S ↔ V (k % g) = 1))
    (h0 : ¬ Ex 0 → (0 ∈ S ↔ V 0 = 1)) :
    ∀ ρ, ρ < g → ¬ Ex ρ →
      (∀ j, j < p / g → j * g + ρ ∈ S) ∨ (∀ j, j < p / g → j * g + ρ ∉ S) := by
  intro ρ hρ hne
  have key : ∀ j, j < p / g → (j * g + ρ ∈ S ↔ V ρ = 1) := by
    intro j hj
    obtain ⟨R, hR⟩ := hgr
    have hjR : j < R := by
      rw [hR, Nat.mul_div_cancel_left _ hg] at hj
      exact hj
    have hjp : j * g + ρ < p := by
      rw [hR]
      have : (j + 1) * g ≤ R * g := Nat.mul_le_mul_right g hjR
      nlinarith
    have hmod : (j * g + ρ) % g = ρ := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hρ]
    by_cases h00 : j = 0 ∧ ρ = 0
    · obtain ⟨rfl, rfl⟩ := h00
      simpa using h0 hne
    · have h1 : 1 ≤ j * g + ρ := by
        by_contra hcon
        apply h00
        have e1 : j * g = 0 := by omega
        have e2 : ρ = 0 := by omega
        refine ⟨?_, e2⟩
        rcases Nat.mul_eq_zero.mp e1 with h | h
        · exact h
        · omega
      have := hS (j * g + ρ) h1 hjp (by rw [hmod]; exact hne)
      rwa [hmod] at this
  by_cases hV : V ρ = 1
  · exact Or.inl fun j hj => (key j hj).mpr hV
  · exact Or.inr fun j hj hm => hV ((key j hj).mp hm)

variable {F : Diagram} {χ : Chart} {g A c L : ℕ}

/-- The generic words of `F`, for a chart `χ` of `F` with a nonempty mark of period `A g`. -/
theorem FoldData.generic (hd : FoldData F g A c L) (hχ : χ.IsProperLegal) (hW : χ.ω.W.Nonempty)
    (hF : χ.IsChartOf F) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hper : χ.ω.period = ((A * g : ℕ) : ℤ)) :
    ∃ VA VB : ℕ → ℤ,
      (∀ x : ℕ, 1 ≤ x → x < span F → ¬ (((x % (A * g) : ℕ) : ℤ) ∈ holesA χ.ω.case s t) →
        wordA F (x : ℤ) = VA (x % g)) ∧
      (∀ x : ℕ, 1 ≤ x → x < span F → ¬ (((x % (A * g) : ℕ) : ℤ) ∈ holesB χ.ω.case s t) →
        wordB F (x : ℤ) = VB (x % g)) :=
  exists_generic_words hχ hW hF hph hper hd.A_ge hd.g_pos hd.c_lt (by have := hd.L_ge; omega)
    hd.span_eq hd.perA hd.perB

/-- **Case (a).**  A proper legal chart of `F` with a nonempty case-(a) mark of period `A g` folds
to an ordinary proper legal chart of `F` of period `g`. -/
theorem fold_a (hd : FoldData F g A c L) (hχ : χ.IsProperLegal) (hW : χ.ω.W.Nonempty)
    (hF : χ.IsChartOf F) (hca : χ.ω.case = .a) (hper : χ.ω.period = ((A * g : ℕ) : ℤ))
    (hwid : χ.ω.width % g = c) :
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf F ∧ χ'.ω.period = (g : ℤ) ∧
      ¬ χ'.ω.case.IsMixed := by
  have hl : MarkedInner.IsLegalNonempty χ.ω := ⟨hχ.2.2.2, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  obtain ⟨VA, VB, hVA, hVB⟩ := hd.generic hχ hW hF hph hper
  have hD := hχ.1
  have hD2 := two_le_span_of_two_le_card hD hχ.2.1
  have hpt : χ.ω.period.toNat = A * g := by rw [hper]; exact Int.toNat_natCast _
  have hspF := span_parent_eq_of_chartOf hF
  have hg := hd.g_pos
  have hg2 : 2 ≤ g := by have := hd.c_pos; have := hd.c_lt; omega
  have hgr : g ∣ χ.ω.period.toNat := by rw [hpt]; exact Dvd.intro_left A rfl
  have hglt : g < χ.ω.period.toNat := by
    rw [hpt]; have := hd.A_ge; nlinarith
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hC := fullOrEmptyOff_col hl hD hD2 hca hph hg hgr (A0 := VA) (fun x h1 h2 h3 => by
    have h2' : x < span F := by rw [hspF]; exact h2
    have hne : ¬ (((x % (A * g) : ℕ) : ℤ) ∈ holesA χ.ω.case s t) := by
      rw [hca]; simp only [holesA, Finset.mem_singleton]
      rw [hpt] at h3
      intro hh; apply h3; omega
    exact (wordA_of_chartOf hχ hF h1 h2).symm.trans (hVA x h1 h2' hne))
  have hB := fullOrEmptyOff_row hl hD hD2 hca hph hg hgr (B0 := VB) (fun x h1 h2 h3 => by
    have h2' : x < span F := by rw [hspF]; exact h2
    have hne : ¬ (((x % (A * g) : ℕ) : ℤ) ∈ holesB χ.ω.case s t) := by
      rw [hca]; simp only [holesB, Finset.mem_singleton]
      rw [hpt] at h3
      intro hh; apply h3; omega
    exact (wordB_of_chartOf hχ hF h1 h2).symm.trans (hVB x h1 h2' hne))
  obtain ⟨ψ, hψ, hψE, hψper, -, hψpos⟩ := ordinary_fold hχ.2.2.2 hW hca hph hg2 hgr hglt hB hC
  have hdvd : ψ.period ∣ χ.period := by
    rw [hψper]
    have h := Int.natCast_dvd_natCast.mpr hgr
    rw [hl.1.period_toNat_cast] at h
    exact h
  obtain ⟨χ', μ, γ, u, h1, h2, h3, h4, -⟩ := exists_lifted_chart hχ hψ hF hψE hdvd
  refine ⟨χ', h1, h2, ?_, ?_⟩
  · rw [h3]; exact hψper
  · rw [h3]
    -- the case of the fold is ordinary
    have hw0 : 0 < χ.ω.width % g := by rw [hwid]; exact hd.c_pos
    obtain ⟨-, -, hc1, hc2⟩ := hψpos hw0
    have hcase : ψ.ω.case = .a ∨ ψ.ω.case = .b := by
      by_cases hwg : χ.ω.width < g
      · exact Or.inl (hc1 (Or.inl hwg))
      · by_cases hts : t.toNat % g ≤ s.toNat % g
        · exact Or.inl (hc1 (Or.inr hts))
        · exact Or.inr (hc2 (by omega) (by omega))
    change ¬ ψ.ω.case.IsMixed
    rcases hcase with h | h <;> simp [h, AttachCase.IsMixed]

/-- **Case (d).**  A proper legal chart of `F` with a nonempty case-(d) mark of period `A g` folds
to a proper legal chart of `F` of period `g`. -/
theorem fold_d (hd : FoldData F g A c L) (hχ : χ.IsProperLegal) (hW : χ.ω.W.Nonempty)
    (hF : χ.IsChartOf F) (hcd : χ.ω.case = .d) (hper : χ.ω.period = ((A * g : ℕ) : ℤ)) :
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf F ∧ χ'.ω.period = (g : ℤ) := by
  have hl : MarkedInner.IsLegalNonempty χ.ω := ⟨hχ.2.2.2, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  obtain ⟨VA, VB, hVA, hVB⟩ := hd.generic hχ hW hF hph hper
  have hD := hχ.1
  have hD2 := two_le_span_of_two_le_card hD hχ.2.1
  have hpt : χ.ω.period.toNat = A * g := by rw [hper]; exact Int.toNat_natCast _
  have hspF := span_parent_eq_of_chartOf hF
  have hg := hd.g_pos
  have hg2 : 2 ≤ g := by have := hd.c_pos; have := hd.c_lt; omega
  have hgr : g ∣ χ.ω.period.toNat := by rw [hpt]; exact Dvd.intro_left A rfl
  have hglt : g < χ.ω.period.toNat := by
    rw [hpt]; have := hd.A_ge; nlinarith
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hlt := hl.phases_lt (Or.inr hcd) hph
  have hcp := hl.caps_d hD hcd hph
  have hspan : span (χ.ω.compose χ.D) = span F := hspF.symm
  have hpspan := period_le_span_compose hl hD hD2
  rw [hpt] at hpspan
  have hp1 : 1 ≤ A * g := by have := hd.A_ge; nlinarith
  have hAg : (A * g) % g = 0 := by simp
  -- the row list
  have hVB0 : VB 0 = 0 := by
    have h1 := hcp.2.2.2.2.2
    rw [hper] at h1
    have h2 := hVB (A * g) hp1 (by rw [← hspan]; exact hpspan) (by
      rw [hcd]; simp [holesB])
    have h3 : wordB F ((A * g : ℕ) : ℤ) = wordB (χ.ω.compose χ.D) ((A * g : ℕ) : ℤ) :=
      wordB_of_chartOf hχ hF hp1 (by rw [Chart.parent]; exact hpspan)
    rw [hAg] at h2
    rw [← h2, h3]
    exact_mod_cast h1
  have hB : FullOrEmptyAll (mixRowSet χ.ω.E χ.ω.period.toNat) g χ.ω.period.toNat := by
    intro ρ hρ
    have := fullOrEmpty_of_residues (S := mixRowSet χ.ω.E χ.ω.period.toNat) (g := g)
      (p := χ.ω.period.toNat) (Ex := fun _ => False) hg hgr VB (fun k h1 h2 _ => by
        have hk : k < span F := by rw [← hspan]; omega
        have hne : ¬ (((k % (A * g) : ℕ) : ℤ) ∈ holesB χ.ω.case s t) := by
          rw [hcd]; simp [holesB]
        have e := hVB k h1 hk hne
        have e2 := wordB_E_eq_compose hl hD h1 h2
        have e3 : wordB F (k : ℤ) = wordB (χ.ω.compose χ.D) (k : ℤ) :=
          wordB_of_chartOf hχ hF h1 (by rw [Chart.parent]; omega)
        unfold mixRowSet
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨-, -, h⟩
          rw [← e, e3, ← e2]; exact_mod_cast h
        · intro h
          refine ⟨h2, h1, ?_⟩
          rw [e2, ← e3, e]; exact_mod_cast h)
      (fun _ => by
        simp only [mixRowSet, Finset.mem_filter, Finset.mem_range, hVB0]
        omega) ρ hρ (by simp)
    exact this
  have hVA0 : 1 ≤ t → VA 0 = 1 := by
    intro ht
    have h1 := hl.wordA_period_d hD hD2 hcd hph ht
    have h2 := hVA (A * g) hp1 (by rw [← hspan]; exact hpspan) (by
      rw [hcd]; simp only [holesA, Finset.mem_insert, Finset.mem_singleton, Nat.mod_self]
      push_cast; omega)
    have h3 : wordA F ((A * g : ℕ) : ℤ) = wordA (χ.ω.compose χ.D) ((A * g : ℕ) : ℤ) :=
      wordA_of_chartOf hχ hF hp1 (by rw [Chart.parent]; exact hpspan)
    rw [hAg] at h2
    rw [← h2, h3, ← hper]
    exact h1
  have hC : FullOrEmptyOff2 (mixColSet χ.ω.E χ.ω.period.toNat t.toNat) g χ.ω.period.toNat
      t.toNat s.toNat := by
    intro ρ hρ hρt hρs
    refine fullOrEmpty_of_residues (S := mixColSet χ.ω.E χ.ω.period.toNat t.toNat) (g := g)
      (p := χ.ω.period.toNat) (Ex := fun r => r = t.toNat % g ∨ r = s.toNat % g) hg hgr VA
      (fun k h1 h2 hex => ?_) (fun hex => ?_) ρ hρ (by omega)
    · have hk : k < span F := by rw [← hspan]; omega
      have hkt : k ≠ t.toNat := fun e => hex (Or.inl (by rw [e]))
      have hks : k ≠ s.toNat := fun e => hex (Or.inr (by rw [e]))
      have hne : ¬ (((k % (A * g) : ℕ) : ℤ) ∈ holesA χ.ω.case s t) := by
        rw [hcd]
        simp only [holesA, Finset.mem_insert, Finset.mem_singleton]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have e := hVA k h1 hk hne
      have e2 := wordA_E_eq_compose hl hD h1 h2
      have e3 : wordA F (k : ℤ) = wordA (χ.ω.compose χ.D) (k : ℤ) :=
        wordA_of_chartOf hχ hF h1 (by rw [Chart.parent]; omega)
      have hk0 : k ≠ 0 := by omega
      unfold mixColSet nativeColSet
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_filter, Finset.mem_range, hkt,
        hk0, false_or, ne_eq, not_false_eq_true, true_and]
      constructor
      · rintro ⟨-, -, h⟩
        rw [← e, e3, ← e2]; exact_mod_cast h
      · intro h
        refine ⟨h2, h1, ?_⟩
        rw [e2, ← e3, e]; exact_mod_cast h
    · have ht0 : t.toNat ≠ 0 := fun e => hex (Or.inl (by rw [e]; simp))
      have ht1' : 1 ≤ t := by omega
      have h00 : (0 : ℕ) ≠ t.toNat := fun e => ht0 e.symm
      simp only [mixColSet, nativeColSet, Finset.mem_erase, Finset.mem_insert, h00.symm,
        true_or, and_true, ne_eq, not_false_eq_true, hVA0 ht1', iff_true]
      exact fun h => h00 h
  obtain ⟨χ', ψ, μ, γ, u, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩ :=
    mixed_fold_lift hχ hF hcd hW hph hg2 hgr hglt hB hC
  exact ⟨χ', k6, k7, by have := k9; unfold Chart.period at this k3; rw [this]⟩

/-- The span law of a proper legal chart of period `g` determines the width and the outer span. -/
theorem width_of_period (hd : FoldData F g A c L) (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F)
    (hper : χ.ω.period = (g : ℤ)) : χ.ω.width = c ∧ span χ.D = L := by
  have hspF := span_parent_eq_of_chartOf hF
  have h1 := MarkedInner.span_compose hχ.1 hχ.2.2.2
  have hnar := hχ.2.2.2.2.2.1
  have hsp : span χ.parent = L * g + c := hspF.symm.trans hd.span_eq
  have h2 : (span χ.parent : ℤ) = (span χ.D : ℤ) * g + χ.ω.width := by
    change (span (χ.ω.compose χ.D) : ℤ) = _
    rw [h1, hper]
  have hg := hd.g_pos
  have hc := hd.c_lt
  have hnar' : (χ.ω.width : ℤ) < χ.ω.period := hnar.2
  rw [hper] at hnar'
  have h3 : (L * g + c : ℤ) = (span χ.D : ℤ) * g + χ.ω.width := by
    rw [← h2]; exact_mod_cast hsp.symm
  have hw : (χ.ω.width : ℤ) < g := hnar'
  have hD : (span χ.D : ℤ) = L := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (span χ.D : ℤ) + 1 ≤ L := hlt
      nlinarith
    · have : (L : ℤ) + 1 ≤ span χ.D := hgt
      nlinarith [(Int.natCast_nonneg χ.ω.width), Int.natCast_nonneg c]
  have hDn : span χ.D = L := by exact_mod_cast hD
  refine ⟨?_, hDn⟩
  rw [hD] at h3
  have : (χ.ω.width : ℤ) = c := by linarith
  exact_mod_cast this

/-- **Case (b).** -/
theorem fold_b (hd : FoldData F g A c L) (hχ : χ.IsProperLegal) (hW : χ.ω.W.Nonempty)
    (hF : χ.IsChartOf F) (hcb : χ.ω.case = .b) (hper : χ.ω.period = ((A * g : ℕ) : ℤ))
    (hwid : χ.ω.width % g = c) :
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf F ∧ χ'.ω.period = (g : ℤ) := by
  have hFc : IsConnectedSkew F := by
    obtain ⟨t0, ht0⟩ := hF
    rw [ht0]
    exact isConnectedSkew_translate t0 (hχ.2.2.2.isConnectedSkew_compose hχ.1)
  have hord : ¬ χ.ω.case.IsMixed := by simp [hcb, AttachCase.IsMixed]
  have hdAT : FoldData (antitranspose F) g A c L := by
    refine ⟨hd.A_ge, hd.g_pos, hd.c_pos, hd.c_lt, hd.L_ge, ?_, ?_, ?_⟩
    · rw [span_antitranspose]; exact hd.span_eq
    · intro k hk1 hk2
      have hkk : k + g < span F := by rw [hd.span_eq]; omega
      have e1 := ordFold_wordA_antitranspose hFc (k := ((k + g : ℕ) : ℤ)) (by omega)
        (by exact_mod_cast hkk)
      have e2 := ordFold_wordA_antitranspose hFc (k := (k : ℤ)) (by omega)
        (by exact_mod_cast (by omega : k < span F))
      have e3 := hd.perB k hk1 hk2
      simp only at e3
      show wordA (antitranspose F) ((k + g : ℕ) : ℤ) = wordA (antitranspose F) (k : ℤ)
      rw [e1, e2, e3]
    · intro k hk1 hk2
      have hkk : k + g < span F := by rw [hd.span_eq]; omega
      have e1 := ordFold_wordB_antitranspose hFc (k := ((k + g : ℕ) : ℤ)) (by omega)
        (by exact_mod_cast hkk)
      have e2 := ordFold_wordB_antitranspose hFc (k := (k : ℤ)) (by omega)
        (by exact_mod_cast (by omega : k < span F))
      have e3 := hd.perA k hk1 hk2
      simp only at e3
      show wordB (antitranspose F) ((k + g : ℕ) : ℤ) = wordB (antitranspose F) (k : ℤ)
      rw [e1, e2, e3]
  have hχAT : χ.at.IsProperLegal := hχ.at hW
  have hFAT : χ.at.IsChartOf (antitranspose F) := Chart.IsChartOf.at hχ hord hF
  have hcaa : χ.at.ω.case = .a := by
    change χ.ω.case.anti = .a
    rw [hcb]; rfl
  have hWAT : χ.at.ω.W.Nonempty := antitranspose_nonempty_iff.mpr hW
  have hperAT : χ.at.ω.period = ((A * g : ℕ) : ℤ) := by
    change χ.ω.anti.period = _
    rw [MarkedInner.period_anti]; exact hper
  have hwidAT : χ.at.ω.width % g = c := by
    change χ.ω.anti.width % g = c
    rw [MarkedInner.width_anti]; exact hwid
  obtain ⟨χ'', h1, h2, h3, h4⟩ := fold_a hdAT hχAT hWAT hFAT hcaa hperAT hwidAT
  obtain ⟨χ', hχ'', hF', hp'⟩ : ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf F ∧
      χ'.ω.period = (g : ℤ) := by
    have hW'' : χ''.ω.W.Nonempty := by
      by_contra hcon
      have hemp := Finset.not_nonempty_iff_eq_empty.mp hcon
      have hw0 := MarkedInner.width_eq_zero_of_eq_empty hemp
      have := (width_of_period hdAT h1 h2 h3).1
      have := hd.c_pos
      omega
    refine ⟨χ''.at, h1.at hW'', ?_, ?_⟩
    · have := Chart.IsChartOf.at h1 h4 h2
      rwa [antitranspose_antitranspose] at this
    · change χ''.ω.anti.period = _
      rw [MarkedInner.period_anti]; exact h3
  exact ⟨χ', hχ'', hF', hp'⟩

/-- **Case (c).**  Rotation reverses the words and turns a case-(c) chart into one of case (d). -/
theorem fold_c (hd : FoldData F g A c L) (hχ : χ.IsProperLegal) (hW : χ.ω.W.Nonempty)
    (hF : χ.IsChartOf F) (hcc : χ.ω.case = .c) (hper : χ.ω.period = ((A * g : ℕ) : ℤ)) :
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf F ∧ χ'.ω.period = (g : ℤ) := by
  have hFc : IsConnectedSkew F := by
    obtain ⟨t0, ht0⟩ := hF
    rw [ht0]
    exact isConnectedSkew_translate t0 (hχ.2.2.2.isConnectedSkew_compose hχ.1)
  have hdR : FoldData (rotate F) g A c L := by
    refine ⟨hd.A_ge, hd.g_pos, hd.c_pos, hd.c_lt, hd.L_ge, ?_, ?_, ?_⟩
    · rw [span_rotate]; exact hd.span_eq
    · intro k hk1 hk2
      have e1 := wordA_rotate hFc ((k + g : ℕ) : ℤ)
      have e2 := wordA_rotate hFc (k : ℤ)
      have e3 := hd.perB (L * g + c - k - g) (by omega) (by omega)
      show wordA (rotate F) ((k + g : ℕ) : ℤ) = wordA (rotate F) (k : ℤ)
      rw [e1, e2]
      have hN : (span F : ℤ) = ((L * g + c : ℕ) : ℤ) := by rw [hd.span_eq]
      have a1 : (span F : ℤ) - ((k + g : ℕ) : ℤ) = ((L * g + c - k - g : ℕ) : ℤ) := by
        rw [hN]; push_cast; omega
      have a2 : (span F : ℤ) - (k : ℤ) = ((L * g + c - k - g + g : ℕ) : ℤ) := by
        rw [hN]; push_cast; omega
      rw [a1, a2]
      exact e3.symm
    · intro k hk1 hk2
      have e1 := wordB_rotate hFc ((k + g : ℕ) : ℤ)
      have e2 := wordB_rotate hFc (k : ℤ)
      have e3 := hd.perA (L * g + c - k - g) (by omega) (by omega)
      show wordB (rotate F) ((k + g : ℕ) : ℤ) = wordB (rotate F) (k : ℤ)
      rw [e1, e2]
      have hN : (span F : ℤ) = ((L * g + c : ℕ) : ℤ) := by rw [hd.span_eq]
      have a1 : (span F : ℤ) - ((k + g : ℕ) : ℤ) = ((L * g + c - k - g : ℕ) : ℤ) := by
        rw [hN]; push_cast; omega
      have a2 : (span F : ℤ) - (k : ℤ) = ((L * g + c - k - g + g : ℕ) : ℤ) := by
        rw [hN]; push_cast; omega
      rw [a1, a2]
      exact e3.symm
  have hχR : χ.rotate.IsProperLegal := hχ.rotate
  have hFR : χ.rotate.IsChartOf (rotate F) := by
    obtain ⟨t, ht⟩ := hF
    refine ⟨-t, ?_⟩
    rw [ht, rotate_translate_eq, Chart.parent_rotate hχ]
  have hWR : χ.rotate.ω.W.Nonempty := by
    have hl : MarkedInner.IsLegalNonempty χ.ω := ⟨hχ.2.2.2, hW⟩
    have := MarkedInner.IsLegalNonempty.width_pos hl
    by_contra hcon
    have hemp := Finset.not_nonempty_iff_eq_empty.mp hcon
    have hw0 := MarkedInner.width_eq_zero_of_eq_empty hemp
    have hw1 : χ.ω.rotate.width = 0 := hw0
    rw [MarkedInner.width_rotate] at hw1
    unfold MarkedInner.widthZ at this
    omega
  have hcd : χ.rotate.ω.case = .d := by
    change χ.ω.case.rotate = .d
    rw [hcc]; rfl
  obtain ⟨χ'', h1, h2, h3⟩ := fold_d hdR hχR hWR hFR hcd (by
    change χ.ω.rotate.period = _
    rw [MarkedInner.period_rotate]; exact hper)
  refine ⟨χ''.rotate, h1.rotate, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := h2
    refine ⟨-t, ?_⟩
    have := congrArg rotate ht
    rw [rotate_rotate, rotate_translate_eq, ← Chart.parent_rotate h1] at this
    exact this
  · change χ''.ω.rotate.period = _
    rw [MarkedInner.period_rotate]; exact h3

/-- The folded chart improves the source-minimality score: `(c, g + c) < (b g + c, (A + b) g + c)`
for `A ≥ 2`, `0 < g`.  If `b > 0` the width improves; if `b = 0` the inner span does, as `g < A g`. -/
theorem fold_score_lt {g A b c : ℕ} (hg : 0 < g) (hA : 2 ≤ A) :
    score g c < score (A * g) (b * g + c) := by
  rw [score_lt_iff]
  have : g < A * g := by nlinarith
  by_cases hb : b = 0
  · subst hb
    exact Or.inr ⟨by simp, this⟩
  · left
    have : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
    nlinarith

/-- **`thm:fold`, one-chart reconstruction.**  Let `χ` be a proper legal chart with nonempty mark
of any of the four attachment cases, period `p = A g`, width `w = b g + c` with `A ≥ 2`,
`0 < c < g`, on an outer of span `M ≥ 2`, presenting `F`; put `L = M A + b`.  If both boundary
words of `F` are `g`-periodic on `c < k < L g`, then `F` has a proper legal chart with a nonempty
mark of period `g` and width `c`, whose marked inner has span `g + c` and whose outer is the line
of `L` cells.  Its score `(c, g + c)` is below the score `(b g + c, (A + b) g + c)` of `χ`. -/
theorem fold_chart {b M : ℕ} (hχ : χ.IsProperLegal) (hW : χ.ω.W.Nonempty) (hF : χ.IsChartOf F)
    (hper : χ.ω.period = ((A * g : ℕ) : ℤ)) (hwid : χ.ω.width = b * g + c)
    (hA : 2 ≤ A) (hc : 0 < c) (hcg : c < g) (hM : span χ.D = M) (hM2 : 2 ≤ M)
    (hL : L = M * A + b)
    (hperA : GPeriodicOn (fun k => wordA F (k : ℤ)) g c L)
    (hperB : GPeriodicOn (fun k => wordB F (k : ℤ)) g c L) :
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf F ∧ χ'.ω.W.Nonempty ∧
      χ'.ω.period = (g : ℤ) ∧ χ'.ω.width = c ∧ span χ'.ω.E = g + c ∧ IsLineOuter χ'.D L ∧
      score g c < score (A * g) (b * g + c) := by
  have hg : 0 < g := by omega
  have hL2 : 2 * A ≤ L := by rw [hL]; nlinarith
  have hl : MarkedInner.IsLegalNonempty χ.ω := ⟨hχ.2.2.2, hW⟩
  have hspan : span F = L * g + c := by
    have hspF := span_parent_eq_of_chartOf hF
    have h1 := hl.span_compose_nat hχ.1
    have hpt : χ.ω.period.toNat = A * g := by rw [hper]; exact Int.toNat_natCast _
    rw [hspF, Chart.parent, h1, hM, hpt, hwid, hL]
    ring
  have hd : FoldData F g A c L := ⟨hA, hg, hc, hcg, hL2, hspan, hperA, hperB⟩
  have hwmod : χ.ω.width % g = c := by
    rw [hwid, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcg]
  obtain ⟨χ', h1, h2, h3⟩ : ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.IsChartOf F ∧
      χ'.ω.period = (g : ℤ) := by
    cases hca : χ.ω.case
    · obtain ⟨χ', a1, a2, a3, -⟩ := fold_a hd hχ hW hF hca hper hwmod
      exact ⟨χ', a1, a2, a3⟩
    · exact fold_b hd hχ hW hF hca hper hwmod
    · exact fold_c hd hχ hW hF hca hper
    · exact fold_d hd hχ hW hF hca hper
  obtain ⟨hw', hD'⟩ := width_of_period hd h1 h2 h3
  have hW' : χ'.ω.W.Nonempty := by
    by_contra hcon
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hcon)
    omega
  have hl' : MarkedInner.IsLegalNonempty χ'.ω := ⟨h1.2.2.2, hW'⟩
  refine ⟨χ', h1, h2, hW', h3, hw', ?_, ?_, fold_score_lt hg hA⟩
  · have := hl'.span_eq
    rw [h3] at this
    have hwz : χ'.ω.widthZ = (c : ℤ) := by unfold MarkedInner.widthZ; rw [hw']
    rw [hwz] at this
    omega
  · exact isLineOuter_of_ports h1 hW' h2 h3 hw' hcg (by omega) hD' hperA hperB

/-- The score of a chart of period `g` and width `c` against one of period `A g` and width
`b g + c`, in the form of `SkewGluing.Chart.score`. -/
theorem chart_score_lt {χ' : Chart} {g A b c : ℕ} (hg : 0 < g) (hA : 2 ≤ A)
    (hw' : χ'.ω.width = c) (hs' : span χ'.ω.E = g + c) :
    χ'.score < toLex (b * g + c, A * g + (b * g + c)) := by
  unfold Chart.score
  rw [hw', hs', Prod.Lex.toLex_lt_toLex]
  have : g < A * g := by nlinarith
  by_cases hb : b = 0
  · subst hb
    right
    exact ⟨by simp, by simp; omega⟩
  · left
    have : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
    nlinarith

/-- **Completion of period rigidity** (`sec:fold`, proof of `thm:main`, the contradiction step).
Let `χ` be a source-minimal chart of `F` of period `p = A g`, width `b g + c` with `0 < c < g`, on
an outer of span `M ≥ 2`, and `q < p` with `gcd (p, q) = g`.  Put `L = M A + b`.  Suppose both
boundary words of `F` are `p`-periodic on the interior `c < k < L g` (`lem:phase-confinement`) and
monotone under the `q`-shift there, in one direction for each word (`thm:scalar-synchronization`).
Then `lem:cycles` makes both words `g`-periodic, `thm:fold` builds a proper legal chart of `F` of
strictly smaller score, and this contradicts source-minimality. -/
theorem source_minimal_period_contradiction {b M q : ℕ} (hmin : χ.IsSourceMinimal F)
    (hper : χ.ω.period = ((A * g : ℕ) : ℤ)) (hwid : χ.ω.width = b * g + c)
    (hc : 0 < c) (hcg : c < g) (hM : span χ.D = M) (hM2 : 2 ≤ M) (hL : L = M * A + b)
    (hq : q < A * g) (hgcd : Nat.gcd (A * g) q = g) (hA : 2 ≤ A)
    (hpA : ∀ k, c < k → k + A * g < L * g →
      wordA F ((k + A * g : ℕ) : ℤ) = wordA F (k : ℤ))
    (hpB : ∀ k, c < k → k + A * g < L * g →
      wordB F ((k + A * g : ℕ) : ℤ) = wordB F (k : ℤ))
    (hmA : (∀ k, c < k → k + q < L * g → wordA F ((k + q : ℕ) : ℤ) ≤ wordA F (k : ℤ)) ∨
      (∀ k, c < k → k + q < L * g → wordA F (k : ℤ) ≤ wordA F ((k + q : ℕ) : ℤ)))
    (hmB : (∀ k, c < k → k + q < L * g → wordB F ((k + q : ℕ) : ℤ) ≤ wordB F (k : ℤ)) ∨
      (∀ k, c < k → k + q < L * g → wordB F (k : ℤ) ≤ wordB F ((k + q : ℕ) : ℤ))) :
    False := by
  obtain ⟨hχ, hF, hleast⟩ := hmin
  have hg : 0 < g := by omega
  have hl : MarkedInner.IsLegalNonempty χ.ω := by
    refine ⟨hχ.2.2.2, ?_⟩
    by_contra hcon
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hcon)
    omega
  have hL2 : 2 * A ≤ L := by rw [hL]; nlinarith
  have hpq : A * g ≥ q + g := by
    have hg1 : g ∣ A * g := Dvd.intro_left A rfl
    have hg2 : g ∣ q := hgcd ▸ Nat.gcd_dvd_right (A * g) q
    obtain ⟨u, hu⟩ := hg2
    obtain ⟨v, hv⟩ := hg1
    have : u < A := by
      have h5 : g * u < g * A := by rw [← hu]; linarith [mul_comm A g]
      exact Nat.lt_of_mul_lt_mul_left h5
    rw [hu]
    nlinarith
  have hgA := gPeriodicOn_of_cycles (W := fun k => wordA F (k : ℤ)) hL2 (by omega) hpq
    (by omega) hgcd hpA hmA
  have hgB := gPeriodicOn_of_cycles (W := fun k => wordB F (k : ℤ)) hL2 (by omega) hpq
    (by omega) hgcd hpB hmB
  obtain ⟨χ', h1, h2, hW', h3, hw', hsp', -, -⟩ := fold_chart hχ hl.2 hF hper hwid hA hc hcg hM hM2 hL
    hgA hgB
  have hlt := chart_score_lt (b := b) hg hA hw' hsp'
  have := hleast χ' h1 h2
  have hs : χ.score = toLex (b * g + c, A * g + (b * g + c)) := by
    unfold Chart.score
    have h4 := hl.span_eq
    rw [hper] at h4
    have hwz : χ.ω.widthZ = ((b * g + c : ℕ) : ℤ) := by unfold MarkedInner.widthZ; rw [hwid]
    rw [hwz] at h4
    have : span χ.ω.E = A * g + (b * g + c) := by exact_mod_cast h4
    rw [hwid, this]
  rw [hs] at this
  exact absurd hlt (not_lt.mpr this)

end SkewRibbonPeriod
