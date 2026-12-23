/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/StartCutChart.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.CalibrationFull
import SkewRestorationClock.Grid.StripSource
import SkewRestorationClock.Grid.FreeCutsInputs
import SkewRestorationClock.Grid.HsmallLayout
import SkewRestorationClock.Grid.SortedPairings
import SkewRestorationClock.Grid.LargePrimeOccurrences
import SkewRestorationClock.Operators.ChiValue

/-!
# The start cut of a head that no large interval strictly covers

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`lem:paired`: "More generally, fix a boundary and `d > 0` ... then no component of span
less than `d` crosses the boundary on the mate") and «The whole cell and the first internal head»
(`lem:cell-blocks`: "Free heads have their two actual cuts").

For a chart source `F = ωE ∘ D` and any Schur mate `H` whose large components lie on the pitch grid,
a head `i ≤ M` that no large interval of the forward read contains (`a ≤ i ≤ a + l`) and that no
large interval of the turned read strictly covers (`a < i ≤ a + l`, the boundary `i p` being the
start of the interval when `a = i`) has the cut `IsCut (properPaddedInverse P₂) (i p)`.  The crossing
entries of reach at least `p` at `i p` then lie in no large interval of either reading
(`hsmall_start_strict`), and the crossing entries of reach below `p` have vanishing paired sum
because the source has none at a head start (`sourceCrossZero_headStart`, `paired_sum_vanishes`), so
`isCut_of_free_head` applies.  Nothing is assumed of the layout of the source against that of the
mate.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino PowerSeries

/-- **`hsmall` at the start `i p` of a head that no interval strictly covers.** -/
theorem hsmall_start_strict {m : ℕ} {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {large : ℕ → ℕ → Prop} {p w : ℕ} (hp : 0 < p) (hw : w < p)
    (hlay : LargeExtremes Q large p w) {i : ℕ}
    (hfree : ¬ ∃ a l, large a l ∧ a < i ∧ i ≤ a + l) :
    ∀ a b : Fin (m + 1), (a : ℕ) < i * p → i * p ≤ (b : ℕ) → Q a b ≠ 0 →
      (b : ℕ) - (a : ℕ) < p := by
  intro a b ha hb hne
  by_contra hno
  obtain ⟨a', l, hl, h1, h2⟩ := hlay a b hne (not_lt.1 hno)
  apply hfree
  refine ⟨a', l, hl, ?_, ?_⟩
  · by_contra h
    have : i * p ≤ a' * p := Nat.mul_le_mul_right p (by omega)
    omega
  · by_contra h
    have : (a' + l + 1) * p ≤ i * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul] at this
    omega

/-- **The start cut at the board level.** -/
theorem isCut_start_of_layouts {m : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (eH : CH ≃ IH)
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding)
    (heH' : ∀ c d : IH.map Fin.revPerm.toEmbedding, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH' c : Fin (m + 1)) : ℕ) < ((eH' d : Fin (m + 1)) : ℕ))
    {p w : ℕ} (hp : 0 < p) (hw : w < p) (large large' : ℕ → ℕ → Prop)
    (hlayP : LargeExtremes (projOp m LH jtSeries) large p w)
    (hlayM : LargeExtremes (projOp m (antiT LH) jtSeries) large' p w) {i : ℕ}
    (hn₁ : ¬ ∃ a l, large a l ∧ a < i ∧ i ≤ a + l)
    (hn₂ : ¬ ∃ a l, large' a l ∧ a < i ∧ i ≤ a + l)
    (hsrc : SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries) (i * p) p) :
    IsCut LH (i * p) :=
  isCut_of_free_head hF hH h0F h0H hlastF hlastH hχ eH heH eH' heH' (i * p) p
    (hsmall_start_strict hp hw hlayP hn₁) (hsmall_start_strict hp hw hlayM hn₂) hsrc

/-- **The source board of a chart on the index set of the mate.**  A padded inverse of the source on
the index set `m = span P₂` with the vanishing of the crossing entries of reach below `p` at every
head start, and the terminal coefficient of the mate. -/
theorem source_start_facts {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)} (hS : P₁.schur = P₂.schur)
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M) (m : ℕ) (hm₁ : Prof.span P₁ = m)
    (hm₂ : Prof.span P₂ = m) (hm0 : 0 < m) :
    ∃ (LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (CF IF : Finset (Fin (m + 1))),
      IsPaddedInverse (mulMat m jtSeries) LF CF IF ∧ 0 ∉ CF ∧ Fin.last m ∉ IF ∧
      coeff m (valueV m LF jtSeries) =
        coeff m (valueV m (hm₂ ▸ Prof.properPaddedInverse P₂) jtSeries) ∧
      ∀ i ≤ M, SourceCrossZero (projOp m LF jtSeries) (projOp m (antiT LF) jtSeries) (i * p) p := by
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hD' : IsConnectedSkew χ.D := hχ.1
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD] at hM2
  obtain ⟨u, hu⟩ := hch
  have hcellsF : P₁.cells = translate u (χ.ω.compose χ.D) := hu
  have hcp : cellProfile (χ.ω.compose χ.D) = ⟨r + 1, P₁⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm hcellsF)
  -- the strip data of the source against a long row
  have hR := rowOuter_connected (M + 1) (by omega)
  have hspR := span_rowOuter (M + 1) (by omega)
  have hRrow : ∀ i, 1 ≤ i → i ≤ M + 1 → wordY (rowOuter (M + 1) (by omega)) i = 0 :=
    fun i hi _ => wordY_rowOuter (M + 1) (by omega) i hi
  obtain ⟨l, l', -, hl, hl', sF, sF', -⟩ := lem_strip hω hωp hp2 hD' hR hspD hspR (by omega) hRrow
  have hz : ∀ i ≤ M, SourceCrossZero
      (projOp (Prof.span (cellProfile (χ.ω.compose χ.D)).2) (bdL (χ.ω.compose χ.D)) jtSeries)
      (projOp (Prof.span (cellProfile (χ.ω.compose χ.D)).2) (antiT (bdL (χ.ω.compose χ.D)))
        jtSeries) (i * p) p := fun i hi =>
    sourceCrossZero_headStart hω hωp hp2 hD' hR hspD hspR (by omega) hRrow hl hl' sF sF' hi
  have hcast : ∀ c : (Σ n, Profile n), c = ⟨r + 1, P₁⟩ → ∀ i,
      SourceCrossZero (projOp (Prof.span c.2) (Prof.properPaddedInverse c.2) jtSeries)
        (projOp (Prof.span c.2) (antiT (Prof.properPaddedInverse c.2)) jtSeries) (i * p) p →
      SourceCrossZero (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries)
        (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) (i * p) p := by
    intro c hc i h
    subst hc
    exact h
  have hz1 : ∀ i ≤ M, SourceCrossZero
      (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries)
      (projOp (Prof.span P₁) (antiT (Prof.properPaddedInverse P₁)) jtSeries) (i * p) p :=
    fun i hi => hcast _ hcp i (hz i hi)
  subst hm₁
  refine ⟨Prof.properPaddedInverse P₁, _, _,
    Prof.isPaddedInverse_properPaddedInverse (P := P₁), Prof.properPadded_zero_notMem (P := P₁),
    Prof.properPadded_last_notMem (P := P₁), ?_, hz1⟩
  exact chi_eq_of_schur_eq P₁ P₂ rfl hm₂ hS hm0

/-- **The start cut of a head not strictly covered, for a chart source and any Schur mate.** -/
theorem start_cut_of_chart {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)} (hS : P₁.schur = P₂.schur)
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hgrid : LargeOnGrid P₂ p w) {i : ℕ}
    (hi : i ≤ M) (hn₁ : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a < i ∧ i ≤ a + l)
    (hn₂ : ¬ ∃ a l, LargeComp P₂.rotate p w a l ∧ a < i ∧ i ≤ a + l) :
    IsCut (Prof.properPaddedInverse P₂) (i * p) := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hp0 : 0 < p := by omega
  have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  have hm0 : 0 < Prof.span P₂ := by
    have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  obtain ⟨LF, CF, IF, hF, h0F, hlastF, hχ', hsrc⟩ :=
    source_start_facts hS hχ hch hper hwid hspD (Prof.span P₂) (hspP₁.trans hspP₂.symm) rfl hm0
  obtain ⟨⟨eH, heH⟩, ⟨eH', heH'⟩⟩ := exists_sorted_pairings P₂
  have hlayP : LargeExtremes (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      (LargeComp P₂ p w) p w := by
    intro a₀ b₀ hne hreach
    have hab : (a₀ : ℕ) < b₀ := by omega
    obtain ⟨A, B, hAB, h1, h2⟩ := posComp_of_projOp_ne_zero P₂ a₀ b₀ hab hne
    obtain ⟨a, l, rfl, rfl⟩ := hgrid A B hAB (by omega)
    exact ⟨a, l, ⟨a * p, (a + l) * p + w, hAB, by omega, rfl, rfl⟩, h1, h2⟩
  have hlayM : LargeExtremes
      (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
      (compLarge P₂.rotate p w) p w :=
    largeExtremes_projOp_antiT_of_onGrid P₂ hp0 hspP₂ hgrid
  have hn₂' : ¬ ∃ a l, compLarge P₂.rotate p w a l ∧ a < i ∧ i ≤ a + l := by
    rintro ⟨a, l, hc, h1, h2⟩
    apply hn₂
    refine ⟨a, l, ⟨a * p, (a + l) * p + w, hc, ?_, rfl, rfl⟩, h1, h2⟩
    have : p ≤ l * p := Nat.le_mul_of_pos_left p (by omega)
    have e : (a + l) * p = a * p + l * p := Nat.add_mul _ _ _
    omega
  exact isCut_start_of_layouts hF (Prof.isPaddedInverse_properPaddedInverse (P := P₂)) h0F
    (Prof.properPadded_zero_notMem P₂) hlastF (Prof.properPadded_last_notMem P₂) hχ' eH heH eH'
    heH' hp0 (by omega) (LargeComp P₂ p w) (compLarge P₂.rotate p w) hlayP hlayM hn₁ hn₂'
    (hsrc i hi)

end SkewRestorationClock.Grid
