/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceHeadLast.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceHeadCover
import SkewRestorationClock.Cell.FreeFirstOneStart
import SkewRestorationClock.Cell.SourceHeadSumsEnd
import SkewRestorationClock.Grid.HeadHeights

/-!
# The last stretch of the outer, and `hFreeP` with the guard

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

* `source_comp_at_last`: `H_D(M' - 1) >= 2` gives a positive component `[A', M' p + w]` of the flags
  of the source of span at least `p` (the half-turn of `source_comp_at_head1`).
* `last_occ_of_function`: if its Schur function and span are those of the mate cell (`hfn'`), it is
  the last occurrence `S.O₁.a r` of the prime in the `Setting` with complete source occurrences.
* `guard_of_complete`: the guard `O₁.a 1 != O₂.a 1` for any `Setting` with complete source
  occurrences, under `hfn`.
* `hFreeP_of_border_data'`: the form `hFreeP` of `prop_admission_cell_free` in the cell setting from
  `H_D(M' - 1) = 1` and `hfn`, with no `SourceHeadSums` hypothesis.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Grid SkewRestorationClock.Compensation
  Matrix PowerSeries

private theorem xi_zero_eq_schur {r : ℕ} {Q R : Profile (r + 1)} (h : Q.schur = R.schur) :
    Q.xi 0 = R.xi 0 := by
  have h1 := span_eq_of_cellSchur_eq Q.isConnectedSkew_cells R.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact h)
  rw [Prof.span_cells (P := Q), Prof.span_cells (P := R)] at h1
  have a1 := Q.xi_pos 0
  have a2 := R.xi_pos 0
  have : (Q.xi 0).toNat = (R.xi 0).toNat := h1
  omega

/-- **`H_D(M' - 1) >= 2` gives a positive component of the source ending at `M' p + w`, of span at
least `p`.** -/
theorem source_comp_at_last {r p w M' : ℕ} {P₁ : Profile (r + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hH : 2 ≤ heightB χ.D (M' - 1)) :
    ∃ A', IsPosComp (profRows P₁, profCols P₁) A' (M' * p + w) ∧ A' + p ≤ M' * p + w := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hsp : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hD : IsConnectedSkew χ.D := hχ.1
  have hch' : χ.rotate.IsChartOf P₁.rotate.cells := by
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    exact ⟨(((r + 1 : ℕ) : ℤ), P₁.xi 0 + ((r + 1 : ℕ) : ℤ) - 1) + t, by
      rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
  have hspD : span (SkewGluing.rotate χ.D) = M' + 1 := by rw [span_rotate]; exact hM
  have hH' : 2 ≤ heightB (χ.rotate).D 1 := by
    show 2 ≤ heightB (SkewGluing.rotate χ.D) 1
    rw [heightB_rotate_eq hD (by omega), hM, show M' + 1 - 1 - 1 = M' - 1 by omega]
    exact hH
  obtain ⟨B, hB, hB2⟩ := source_comp_at_head1 (P₁ := P₁.rotate) (χ := χ.rotate) hχ.rotate hch'
    hper ((MarkedInner.width_rotate χ.ω).trans hwid) hspD hH'
  have hr := isPosComp_reflect P₁.rotate hB
  rw [Profile.rotate_rotate, Domino.span_rotate_eq] at hr
  have hBs : B < Prof.span P₁.rotate := rows_lt_span P₁.rotate (posComp_b hB).1
  rw [Domino.span_rotate_eq] at hBs
  have hMp : (M' + 1) * p = M' * p + p := by ring
  refine ⟨Prof.span P₁ - B, ?_, by omega⟩
  have e : Prof.span P₁ - p = M' * p + w := by
    have : (M' + 1) * p = M' * p + p := by ring
    omega
  rw [e] at hr
  exact hr

/-- **The last occurrence of the prime in the source.**  `S` has complete source occurrences
(`hO₁`).  If the source component ending at `M' p + w` (`source_comp_at_last`) has span `B - A` and
the Schur function of the mate cell, it is the last occurrence: `a r = M' p + w - (B - A)`. -/
theorem last_occ_of_function {r p w M' : ℕ} {P₁ P₂ : Profile (r + 1)} {f : Lambda} {s : ℕ}
    (S : Setting p w s f P₁ P₂) (hsp : Prof.span P₁ = (M' + 1) * p + w) (hps : p ≤ s)
    (hO₁ : ∀ A', IsPosComp (profRows P₁, profCols P₁) A' (A' + s) →
      bd toep (window (profRows P₁) A' (A' + s + 1)) (window (profCols P₁) A' (A' + s + 1)) = f →
      ∃ i, i < S.O₁.r ∧ S.O₁.a (i + 1) = A')
    {A' : ℕ} (hA' : IsPosComp (profRows P₁, profCols P₁) A' (M' * p + w))
    (hs : M' * p + w - A' = s)
    (hbd : bd toep (window (profRows P₁) A' (M' * p + w + 1))
      (window (profCols P₁) A' (M' * p + w + 1)) = f) :
    ∃ i, i + 1 = S.O₁.r ∧ S.O₁.a (i + 1) = A' := by
  have hAB := hA'.1
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hB' : A' + s = M' * p + w := by omega
  rw [← hB'] at hA' hbd
  obtain ⟨i, hi, hia⟩ := hO₁ A' hA' (by rw [add_assoc] at hbd ⊢; exact hbd)
  refine ⟨i, ?_, hia⟩
  by_contra hne
  have hlt : i + 1 < S.O₁.r := by omega
  have hc0 := S.O₁.flags.comp i hi
  have hc1 := S.O₁.flags.comp (i + 1) hlt
  have he0 : S.O₁.e i = S.O₁.a (i + 1) + s := S.O₁.e_eq i hi
  have he1 : S.O₁.e (i + 1) = S.O₁.a (i + 1 + 1) + s := S.O₁.e_eq (i + 1) hlt
  have hlt2 : S.O₁.a (i + 1) < S.O₁.a (i + 1 + 1) := S.O₁.flags.a_lt (by omega) (by omega)
  have hgt : S.O₁.e i < S.O₁.a (i + 1 + 1) := by
    by_contra hle
    have hpos := hc0.2.2.1 (S.O₁.a (i + 1 + 1) - 1) (by omega) (by omega)
    have h0 := hc1.2.1
    rw [show S.O₁.a (i + 1 + 1) - 1 + 1 = S.O₁.a (i + 1 + 1) by omega] at hpos
    omega
  have hbs := rows_lt_span P₁ (posComp_b hc1).1
  omega

/-- **The guard `O₁.a 1 != O₂.a 1` for a `Setting` with complete source occurrences**, from `hfn`. -/
theorem guard_of_complete {r p w M' : ℕ} {P₁ P₂ : Profile (r + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1)
    (hH : 2 ≤ heightB χ.D 1) (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hfree : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l)
    {A B : ℕ} (hpc : IsPosComp (profRows P₂, profCols P₂) A B) (hlarge : p ≤ B - A)
    (S : Setting p w (B - A) (compProfile hpc).schur P₁ P₂)
    (hA : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A)
    (hO₁ : ∀ A', IsPosComp (profRows P₁, profCols P₁) A' (A' + (B - A)) →
      bd toep (window (profRows P₁) A' (A' + (B - A) + 1))
        (window (profCols P₁) A' (A' + (B - A) + 1)) = (compProfile hpc).schur →
      ∃ i, i < S.O₁.r ∧ S.O₁.a (i + 1) = A')
    (hfn : ∀ B₁, IsPosComp (profRows P₁, profCols P₁) p B₁ → 2 * p ≤ B₁ →
      B₁ - p = B - A ∧ bd toep (window (profRows P₁) p (B₁ + 1)) (window (profCols P₁) p (B₁ + 1)) =
        (compProfile hpc).schur) :
    S.O₁.a 1 ≠ S.O₂.a 1 := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  obtain ⟨u, hu⟩ := hch
  obtain ⟨B₁, hB₁, hB₁2⟩ := source_comp_at_head1 hχ ⟨u, hu⟩ hper hwid hM hH
  obtain ⟨hsp, hbd⟩ := hfn B₁ hB₁ hB₁2
  have hB₁e : B₁ = p + (B - A) := by omega
  subst hB₁e
  obtain ⟨i, hi, hia⟩ := hO₁ p hB₁ hbd
  have hr : 0 < S.O₂.r := S.O₂.r_pos
  have hr1 : 0 < S.O₁.r := S.O₁.r_pos
  have h1p : S.O₁.a 1 ≤ p := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa using hia.le
    · have := S.O₁.flags.a_lt (i := 1) (j := i + 1) (by omega) (by omega)
      omega
  obtain ⟨c, hc⟩ := hsw_of_chart (χ := χ) ⟨hχ, hper⟩ hu hP hpc hlarge hwid
  obtain ⟨t, ht1, hst⟩ : ∃ t, 1 ≤ t ∧ B - A = t * p + w := by
    have h1 : (p : ℤ) ≤ ((B - A : ℕ) : ℤ) := by exact_mod_cast hlarge
    have hc1 : 1 ≤ c := by
      by_contra hlt
      have : c ≤ 0 := by omega
      have h2 : (0 : ℤ) ≤ p := by positivity
      have : (w : ℤ) < p := by exact_mod_cast hwp
      nlinarith
    refine ⟨c.toNat, by omega, ?_⟩
    have hct : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
    have : ((B - A : ℕ) : ℤ) = ((c.toNat * p + w : ℕ) : ℤ) := by
      push_cast; rw [hct]; linarith
    exact_mod_cast this
  obtain ⟨j, hj⟩ := S.opens_on_grid S.matchingC (k := 1) (by omega)
  have hcomp := S.O₂.flags.comp 0 hr
  have he : S.O₂.e 0 = S.O₂.a 1 + (B - A) := S.O₂.e_eq 0 hr
  have hlc : LargeComp P₂ p w j t := by
    refine ⟨S.O₂.a 1, S.O₂.e 0, hcomp, by omega, hj, ?_⟩
    rw [he, hj]; rw [hst]; ring
  have h2 := largeComp_opening_ge_two rfl hfree hlc
  intro heq
  have : 2 * p ≤ S.O₂.a 1 := by rw [hj]; exact Nat.mul_le_mul_right p h2
  omega

/-- **`hFreeP` in the cell setting from `H_D(M' - 1) = 1` and `hfn`, with no `SourceHeadSums`
hypothesis.**  The `Setting` of the cell of the mate ending at `M' p` has complete source occurrences
(`setting_of_component_of_chart_src`); the guard of `sourceHeadSums_of_chart_source_weak` is
`guard_of_complete` (if `H_D(1) >= 2`, `hfn` places a source occurrence of the prime at `p`), and the
last shape uses `H_D(M' - 1) = 1`. -/
theorem hFreeP_of_border_data' {r kK p w M' : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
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
    (hh : heightB χ.D (M' - 1) = 1)
    (hfn : ∀ {A B : ℕ} (hpc : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ B₁, IsPosComp (profRows P₁, profCols P₁) p B₁ → 2 * p ≤ B₁ →
        B₁ - p = B - A ∧ bd toep (window (profRows P₁) p (B₁ + 1))
          (window (profCols P₁) p (B₁ + 1)) = (compProfile hpc).schur) :
    ((¬ ∃ l, LargeComp P₂ p w 1 l) ∧ ∃ a l, LargeComp P₂ p w a l ∧ a + l = (M' + 1) - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  rintro ⟨hn1, a, l, hl, hal⟩
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM] at hM2
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  have hM1 : 1 ≤ M' := by omega
  have hch0 := hch
  obtain ⟨u, hu⟩ := hch
  obtain ⟨-, hpc⟩ := largeComp_cell hp0 hcells hl
  have hP := Cell.properDet_eq_of_schur_eq hS (xi_zero_eq_schur hS)
  have hlg : p ≤ a * p + (p + w) - a * p := by omega
  obtain ⟨S, hA, -, hO₁⟩ := setting_of_component_of_chart_src ⟨hχ, hper⟩ hu hwid hS hP hpc hlg
  have hnc : ¬ CoverHead P₂ p w 1 := by
    rintro ⟨a', l', hl', h1, h2⟩
    have := hl'.pos
    exact hn1 ⟨l', by obtain rfl : a' = 1 := by omega
                      exact hl'⟩
  have hfree : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l := fun ⟨a', l', hl', h1, h2⟩ =>
    hnc ⟨a', l', hl', h1, by omega⟩
  have cF2 := (freeHeadCuts_of_cells K hS hχ hch0 hper hwid hM hsK hini hterm hcells hKwin 1
    (by omega) hnc).2
  rw [one_mul] at cF2
  have hguard : S.O₁.a 1 = S.O₂.a 1 → heightB χ.D 1 = 1 := by
    intro heq
    by_contra hne
    have hD : IsConnectedSkew χ.D := hχ.1
    have hpos : 0 < heightB χ.D 1 := (closedWord_wordX_wordY hD).height_pos 1 (by rw [hM]; omega)
    exact guard_of_complete hχ hch0 hper hwid hM (by omega) hP hfree hpc hlg S hA hO₁
      (hfn hpc hlg) heq
  exact freeFirst_of_border_data hS hχ hch0 hper hwid hM hM1 hwp S (by omega) hfree cF2
    (sourceHeadSums_of_chart_source_weak hS hχ hch0 hper hwid hM hM1 hwp hh S (by omega) hguard)

end SkewRestorationClock.Cell
