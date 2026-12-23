/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ChartLayout.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.CalibrationBounds
import SkewRestorationClock.Grid.CalibrationComposites
import SkewRestorationClock.Grid.ComponentLocalization
import SkewRestorationClock.Grid.PairLayout20
import SkewRestorationClock.Grid.PosCompReflect
import SkewRestorationClock.Grid.MinorProduct
import SkewRestorationClock.Windows.BordersWinPhase

/-!
# The layout inputs of the calibration from the clauses of `lem:windows`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid» and «Whole
components and the two end windows» (`lem:windows`): the large intervals of the mate open on the
grid and close at phase `w`.

`LargeComp P p w a l` is a positive component `[a p, (a + l) p + w]` of the proper flags of `P` of
span at least `p`.  The layout inputs of `lem_calibration_final''` that concern the large intervals
follow from the positive components alone: `hposP` (`LargeComp.pos`), the end cuts `hcutH`
(`hcutH_of_largeComp`, the weak height vanishes at the two ends: `isCut_of_hAt`), and, from the
first clause of `lem:windows` for the occurrences of a prime of a `Setting`, `hmax`
(`hmax_of_clause`), `t p ≤ s` and `s ≤ span P₂`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip PowerSeries

/-- A positive component of span at least `p` of the proper flags of `P`, opening at `a p` and
closing at `(a + l) p + w`. -/
def LargeComp {n : ℕ} (P : Profile n) (p w a l : ℕ) : Prop :=
  ∃ A B : ℕ, IsPosComp (profRows P, profCols P) A B ∧ p ≤ B - A ∧ A = a * p ∧
    B = (a + l) * p + w

theorem LargeComp.pos {n : ℕ} {P : Profile n} {p w a l : ℕ} (h : LargeComp P p w a l) : 0 < a := by
  obtain ⟨A, B, hc, -, hA, -⟩ := h
  have := isPosComp_start_pos P hc
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp at hA; omega
  · exact ha

/-- **`hcutH`**: the board of the mate has a cut at the opening and one past the closing of every
large positive component. -/
theorem hcutH_of_largeComp {n : ℕ} (P : Profile n) (p w : ℕ) :
    ∀ a l, LargeComp P p w a l → IsCut (Prof.properPaddedInverse P) (a * p) ∧
      IsCut (Prof.properPaddedInverse P) (a * p + (l * p + w + 1)) := by
  rintro a l ⟨A, B, hc, -, hA, hB⟩
  obtain ⟨-, h0, -, h1⟩ := hc
  refine ⟨hA ▸ isCut_of_hAt P h0, ?_⟩
  have e : a * p + (l * p + w + 1) = B + 1 := by rw [hB]; ring
  rw [e]
  exact isCut_of_hAt P h1

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **The openings of the occurrences are on the grid** (first clause of `lem:windows`). -/
theorem occ_a_grid (S : Setting p w s f P₁ P₂) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ S.O₂.r)
    (h1 : OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell k)) : ∃ j, S.O₂.a k = j * p := by
  obtain ⟨j, t', hmin, -⟩ := h1
  have e1 : minContent (S.placedCell k) = minContent (S.cellOf k) + content (0, (S.O₂.a k : ℤ)) :=
    minContent_translate (S.nonempty_cellOf k hk) _
  rw [S.minContent_cellOf k hk] at e1
  rw [Prof.minContent_cells] at hmin
  refine ⟨j, ?_⟩
  have : (S.O₂.a k : ℤ) = ((j * p : ℕ) : ℤ) := by
    have h3 : content ((0 : ℤ), (S.O₂.a k : ℤ)) = (S.O₂.a k : ℤ) := by simp [content]
    rw [h3] at e1
    omega
  exact_mod_cast this

/-- **`hmax`, `t p ≤ s` and `s ≤ span P₂` from the first clause.** -/
theorem hmax_of_clause (S : Setting p w s f P₁ P₂) (hps : p ≤ s) (hw : w < p) {t : ℕ}
    (hs : s = t * p + w)
    (h1 : OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell 1)) :
    ∃ a, a * p = S.O₂.a 1 ∧ LargeComp P₂ p w a t := by
  have hr : 0 < S.O₂.r := S.O₂.r_pos
  obtain ⟨j, hj⟩ := occ_a_grid S (k := 1) le_rfl hr h1
  refine ⟨j, hj.symm, S.O₂.a 1, S.O₂.e 0, S.O₂.flags.comp 0 hr, ?_, hj, ?_⟩
  · have := S.O₂.e_eq 0 hr
    simp only [zero_add] at this
    omega
  · have := S.O₂.e_eq 0 hr
    simp only [zero_add] at this
    rw [this, hj]
    rw [hs]
    ring

theorem s_le_span (S : Setting p w s f P₁ P₂) : s ≤ Prof.span P₂ := by
  have hr : 0 < S.O₂.r := S.O₂.r_pos
  have h := S.O₂.e_eq 0 hr
  simp only [zero_add] at h
  have hlt := rows_lt_span P₂ (isPosComp_mem (S.O₂.flags.comp 0 hr)).2
  omega


/-- The span of a large `Setting` is `t p + w`. -/
theorem exists_t_of_setting (S : Setting p w s f P₁ P₂) (hps : p ≤ s) (hw : w < p) :
    ∃ t, s = t * p + w := by
  have h := S.hsw
  obtain ⟨c, hc⟩ := h
  have hc' : (s : ℤ) = p * c + w := by linarith
  have hc0 : 0 ≤ c := by
    by_contra hneg
    push_neg at hneg
    have : (p : ℤ) * c ≤ -(p : ℤ) := by nlinarith
    omega
  refine ⟨c.toNat, ?_⟩
  have : (s : ℤ) = ((c.toNat * p + w : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg hc0]; linarith
  exact_mod_cast this

/-- **`lem:calibration` for a composite source, with the layout of the large intervals derived from
the positive components of the mate and the first clause of `lem:windows`.**  The mate is not
assumed to be a composite.  The residual layout inputs are `hfree` (the cuts at the free heads),
`hextp`, `hextm` (`ExtendsThrough` for the intervals `LargeComp`), and `hlowT`. -/
theorem lem_calibration_of_chart_source {t : ℕ} {ω : MarkedInner} (S : Setting p w s f P₁ P₂)
    (hps : p ≤ s) (hwp : w < p) (hst : s = t * p + w)
    (h1 : OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell 1))
    (hω : ω.IsLegal) (hper : ω.period = p) (hf2 : 2 ≤ p) {R T AF : Diagram} {N MT MF : ℕ}
    {vF : ℤ × ℤ} (hR : IsConnectedSkew R) (hT : IsConnectedSkew T) (hAF : IsConnectedSkew AF)
    (hspR : span R = N) (hspT : span T = MT) (hspF : span AF = MF)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hTN : MT < N) (hFN : MF < N)
    (hnT : t * p ≤ MT * p) (hnF : t * p ≤ MF * p)
    (hcellsF : P₁.cells = translate vF (ω.compose AF))
    (hocc₁ : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (ω.compose D))
    (hocc₂ : ∀ k (hk : k < S.O₂.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ t * p ≤ MD * p ∧
      (compProfile (S.O₂.flags.comp k hk)).cells = translate u (ω.compose D))
    {kY : ℕ} (hkY : kY < S.O₂.r)
    (hextp : ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ω.compose T)))
    (hextm : ExtendsThrough p w (LargeComp P₂.rotate p w) (ratioM P₂ (ω.compose T)))
    {M : ℕ} (hM : M = Prof.span P₂ / p)
    (hfree : FreeHeadCuts (Prof.properPaddedInverse P₂) p w M
      (fun i => ∃ a l, LargeComp P₂ p w a l ∧ a ≤ i ∧ i ≤ a + l))
    {lT : LambdaField⟦X⟧} (hlT : coeff 0 lT = 1)
    (sT : ∀ k, k < t * p → coeff k (diagU (ω.compose T)) =
      coeff k (diagU (ω.compose R) * gridExpand p lT))
    (hlowT : ∀ m, m < t * p → (∀ a l, LargeComp P₂ p w a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
      LowCoeffs s.toPNat' m (diagU (ω.compose R) * gridExpand p lT)) :
    GriddedBelow p (t * p + 1) (ratioP P₂ (ω.compose T)) ∧
      GriddedBelow p (t * p + 1) (ratioM P₂ (ω.compose T)) := by
  have hp0 : 0 < p := by omega
  obtain ⟨a₁, ha₁, hl₁⟩ := hmax_of_clause S hps hwp hst h1
  have hts : t * p ≤ s := by omega
  have hspan := s_le_span S
  have hMt : t ≤ M := by
    rw [hM]; exact (Nat.le_div_iff_mul_le hp0).2 (by omega)
  exact lem_calibration_of_composites S hω hper hf2 hR hT hAF hspR hspT hspF hRrow hTN hFN hnT
    hnF hcellsF hocc₁ hocc₂ hkY (largeP := LargeComp P₂ p w) (largeM := LargeComp P₂.rotate p w)
    (fun a l h => h.pos) (fun a l h => h.pos) hextp hextm hts hspan ⟨a₁, ha₁, hl₁⟩ hMt
    (hcutH_of_largeComp P₂ p w) hfree hlT sT hlowT

end SkewRestorationClock.Grid
