/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceFunction.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceHeadLast

/-!
# `hfn`: the source component at `p` has the Schur function of the mate cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`: "The diagram `K` of `lem:windows` has span `S = p + w` and `s_K = s_E`").

In the cell setting of the mate (every positive component of span at least `p` is a translate of
`K`: `hcells`, `hKwin`), a positive component `[p, B₁]` of the source of span at least `p`:

* its Schur function `g` divides the proper minor of the mate (Schur equality of the profiles), so by
  `exists_comp_of_dvd` it is the Schur function of a positive component of the mate of the same span
  (`compSchur_eq_of_associated`, `compSchur_span`);
* that component has span at least `p`, so it is a cell of the mate, of span `p + w`
  (`hcells`), with the flags of `K` (`hKwin`);
* two cells of the mate with the flags of `K` have the same Schur function
  (`comp_schur_eq_of_Kwin`).

`hfn_of_cells` is the hypothesis `hfn` of `guard_of_function`, `guard_of_complete` and
`hFreeP_of_border_data'`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Grid SkewRestorationClock.Strip Matrix PowerSeries

theorem mem_compSet_iff' (S : Finset ℕ) {a b : ℕ} (hab : a ≤ b) (x : ℕ) : x ∈ compSet S a b ↔ a + x ∈ S ∧ x ≤ b - a := by
  unfold compSet
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, h1, h2⟩, rfl⟩
    exact ⟨by rwa [show a + (z - a) = z by omega], by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨a + x, ⟨h1, by omega, by omega⟩, by omega⟩

/-- **The Schur function of a positive component is the minor of its relative flags.** -/
theorem compProfile_schur_compSet {Pr Pc : Finset ℕ} {a b : ℕ} (h : IsPosComp (Pr, Pc) a b) :
    (compProfile h).schur = bd toep (compSet Pr a b) (compSet Pc a b) := by
  rw [compProfile_schur h, ← compSet_shift (a := a) (b := b) Pr,
    ← compSet_shift (a := a) (b := b) Pc]
  exact Grid.bd_toep_shift _ _ (comp_card h).symm a

/-- **Two cells of the mate with the flags of `K` have the same Schur function.** -/
theorem comp_schur_eq_of_Kwin {n kK p w : ℕ} {P : Profile n} (K : Profile kK)
    (hKwin : ∀ g, IsPosComp (profRows P, profCols P) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P ↔ x ∈ profRows K)))
    {g₁ g₂ : ℕ} (h₁ : IsPosComp (profRows P, profCols P) g₁ (g₁ + (p + w)))
    (h₂ : IsPosComp (profRows P, profCols P) g₂ (g₂ + (p + w))) :
    (compProfile h₁).schur = (compProfile h₂).schur := by
  rw [compProfile_schur_compSet h₁, compProfile_schur_compSet h₂]
  have key : ∀ {g : ℕ} (h : IsPosComp (profRows P, profCols P) g (g + (p + w))) (x : ℕ),
      (x ∈ compSet (profRows P) g (g + (p + w)) ↔ ((x < p + w ∧ x ∈ profRows K) ∨ x = p + w)) ∧
      (x ∈ compSet (profCols P) g (g + (p + w)) ↔
        (x = 0 ∨ (1 ≤ x ∧ x ≤ p + w ∧ x ∈ profCols K))) := by
    intro g h x
    obtain ⟨hKc, hKr⟩ := hKwin g h
    have hb := (posComp_b h).1
    have ha := (posComp_a h).1
    rw [mem_compSet_iff' _ (by omega), mem_compSet_iff' _ (by omega)]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge x (p + w) with hlt | hge
      · exact Or.inl ⟨hlt, (hKr x hlt).1 h1⟩
      · exact Or.inr (by omega)
    · rintro (⟨hlt, hx⟩ | rfl)
      · exact ⟨(hKr x hlt).2 hx, by omega⟩
      · exact ⟨hb, by omega⟩
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_zero_or_pos x with rfl | hx0
      · exact Or.inl rfl
      · exact Or.inr ⟨hx0, by omega, (hKc x hx0 (by omega)).1 h1⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨by simpa using ha, by omega⟩
      · exact ⟨(hKc x h1 h2).2 h3, by omega⟩
  have eR : compSet (profRows P) g₁ (g₁ + (p + w)) = compSet (profRows P) g₂ (g₂ + (p + w)) := by
    ext x; rw [(key h₁ x).1, (key h₂ x).1]
  have eC : compSet (profCols P) g₁ (g₁ + (p + w)) = compSet (profCols P) g₂ (g₂ + (p + w)) := by
    ext x; rw [(key h₁ x).2, (key h₂ x).2]
  rw [eR, eC]

/-- **`hfn` in the cell setting of the mate.**  `hpc` is a large component of the mate (a cell); a
positive component `[p, B₁]` of the source of span at least `p` has the span and the Schur function
of the cell. -/
theorem hfn_of_cells {r kK p w : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    {A B : ℕ} (hpc : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A)
    {A₁ B₁ : ℕ} (h1 : IsPosComp (profRows P₁, profCols P₁) A₁ B₁) (hl1 : p ≤ B₁ - A₁) :
    B₁ - A₁ = B - A ∧ bd toep (window (profRows P₁) A₁ (B₁ + 1)) (window (profCols P₁) A₁ (B₁ + 1)) =
      (compProfile hpc).schur := by
  have hP := Cell.properDet_eq_of_schur_eq hS (by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega)
  have hfir := compSchur_irreducible h1
  have hdvd1 := compProfile_schur_dvd P₁ h1
  have hdvd2 : (compProfile h1).schur ∣ bd toep (profRows P₂) (profCols P₂) := by
    rw [bd_profile_proper, hP, ← bd_profile_proper] at hdvd1
    exact hdvd1
  obtain ⟨A'', B'', h2, hd2⟩ := exists_comp_of_dvd hfir.prime _ _ _ rfl (validFlags_profile P₂) hdvd2
  rw [← compProfile_schur h2] at hd2
  have hass := hfir.associated_of_dvd (compSchur_irreducible h2) hd2
  have heq := compSchur_eq_of_associated h1 h2 hass
  have hsp : B₁ - A₁ = B'' - A'' := by
    have e1 := compSchur_span h1
    have e2 := compSchur_span h2
    rw [heq] at e1
    omega
  have hB'' := hcells A'' B'' h2 (by omega)
  have hBB := hcells A B hpc hlarge
  have h2' : IsPosComp (profRows P₂, profCols P₂) A'' (A'' + (p + w)) := by rw [← hB'']; exact h2
  have hpc' : IsPosComp (profRows P₂, profCols P₂) A (A + (p + w)) := by rw [← hBB]; exact hpc
  refine ⟨by omega, ?_⟩
  rw [← compProfile_schur h1, heq]
  have := comp_schur_eq_of_Kwin K hKwin h2' hpc'
  have e3 : (compProfile h2).schur = (compProfile h2').schur := by subst hB''; rfl
  have e4 : (compProfile hpc).schur = (compProfile hpc').schur := by subst hBB; rfl
  rw [e3, e4, this]

/-- **`hFreeP` in the cell setting from `H_D(M' - 1) = 1` alone** (`hfn` discharged by
`hfn_of_cells`). -/
theorem hFreeP_of_border_data_cells {r kK p w M' : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hh : heightB χ.D (M' - 1) = 1) :
    ((¬ ∃ l, LargeComp P₂ p w 1 l) ∧ ∃ a l, LargeComp P₂ p w a l ∧ a + l = (M' + 1) - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x :=
  hFreeP_of_border_data' K hS hχ hch hper hwid hM hsK hini hterm hcells hKwin hh
    (fun {A B} hpc hlg B₁ hB₁ h2 => by
      obtain ⟨e1, e2⟩ := hfn_of_cells K hS hcells hKwin hpc hlg hB₁ (by omega)
      exact ⟨by omega, e2⟩)

/-- **When `H_D(M' - 1) >= 2` the last source occurrence of the prime of a mate cell is the cell
ending at `M' p + w`**, in the cell setting of the mate: `∃ S` with complete source occurrences and
`O₁.a r = M' p + w - (p + w) = (M' - 1) p`. -/
theorem last_source_occ_of_cells {r kK p w M' : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hH : 2 ≤ heightB χ.D (M' - 1))
    {A B : ℕ} (hpc : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A) :
    ∃ S : Setting p w (B - A) (compProfile hpc).schur P₁ P₂,
      ∃ i, i + 1 = S.O₁.r ∧ S.O₁.a (i + 1) = M' * p + w - (B - A) := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hsp : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  obtain ⟨A', hA', hA'p⟩ := source_comp_at_last hχ hch hper hwid hM hM1 hH
  obtain ⟨e1, e2⟩ := hfn_of_cells K hS hcells hKwin hpc hlarge hA' (by omega)
  obtain ⟨u, hu⟩ := hch
  have hP := Cell.properDet_eq_of_schur_eq hS (by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega)
  obtain ⟨S, -, -, hO₁⟩ := setting_of_component_of_chart_src ⟨hχ, hper⟩ hu hwid hS hP hpc hlarge
  have hA'e : A' = M' * p + w - (B - A) := by have := hA'.1; omega
  obtain ⟨i, hi1, hi2⟩ := last_occ_of_function S hsp (by omega) hO₁ (A' := A') hA' (by omega) e2
  exact ⟨S, i, hi1, by rw [hi2, hA'e]⟩

end SkewRestorationClock.Cell
