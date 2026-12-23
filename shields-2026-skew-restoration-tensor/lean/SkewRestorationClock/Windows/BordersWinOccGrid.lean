/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinOccGrid.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Windows.BordersWinProperRestriction
import SkewRestorationClock.Strip.WordsLargeBridge

/-!
# Occurrences of a composite on the grid: no position hypothesis

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): every cell component of a composite is a composite of the same marked inner over
a restriction of the outer.

`exists_composite_occ`: let `P.cells` be a translate of `ω ∘ A`, with `LargeHeights (ω ∘ A) p w`
(the stretches of height at least `2` and length at least `p` start at multiples of `p` and end at
residue `w`).  For an occurrence `O` of a prime `f` of span `s = t p + w`, `1 ≤ t`
(`Strip.occOnGrid_of_largeHeights_len`) the component `k` starts at `c p` with `1 ≤ c`,
`c + t < span A`, and is a translate of `ω ∘ D` for a connected skew `D` of span `t`
(`exists_composite_comp`).  `exists_proper_composite_occ` adds the proper legal chart of pitch `p`
for `2 ≤ t`.  `exists_composite_occ_cell` and the seven composites of `Strip.WordsPairsNew`
(`p4w1_src_composite_occ`, …): `t = 1` and `D` is a single cell.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip

variable {n : ℕ} {ω : MarkedInner} {p : ℕ}

/-- The span of a profile whose cells are a translate of a composite. -/
theorem prof_span_of_composite {P : Profile n} (hω : ω.IsLegal) (hp : ω.period = p)
    {A : Diagram} (hA : IsConnectedSkew A) {v : ℤ × ℤ}
    (hcells : P.cells = translate v (ω.compose A)) :
    Prof.span P = span A * p + ω.width := by
  have hspA := span_compose_nat hω hp hA
  rw [← hspA, ← SkewGluing.span_translate (D := ω.compose A) v, ← hcells]
  exact (Prof.span_cells (P := P)).symm

/-- **The components of an occurrence of a composite are composites of a restriction.** -/
theorem exists_composite_occ (P : Profile n) {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} {v : ℤ × ℤ} {t : ℕ}
    (hA : IsConnectedSkew A) (hcells : P.cells = translate v (ω.compose A))
    (hLH : LargeHeights (ω.compose A) p ω.width (Prof.span P)) (ht : 1 ≤ t)
    (hs : s = t * p + ω.width) {k : ℕ} (hk : k < O.r) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = t ∧
      ∃ u, (compProfile (O.flags.comp k hk)).cells = translate u (ω.compose D) := by
  have hv : ∃ v, ω.compose A = translate v P.cells := ⟨-v, eq_translate_symm hcells⟩
  have hsp := prof_span_of_composite hω hp hA hcells
  obtain ⟨c, hc, hc1, hc2⟩ := occOnGrid_of_largeHeights_len hv hsp hLH ht hs O (k + 1)
    (by omega) (by omega)
  have he := O.e_eq k hk
  have he' : O.e k = (c + t) * p + ω.width := by
    have h2 : (c + t) * p = c * p + t * p := by ring
    omega
  exact exists_composite_comp P hω hp hf hA hcells hc1 (by omega) hc2 (O.flags.comp k hk) hc he'

/-- **The same with a proper legal chart of pitch `p`, for `2 ≤ t`.** -/
theorem exists_proper_composite_occ (P : Profile n) {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} {v : ℤ × ℤ} {t : ℕ}
    (hA : IsConnectedSkew A) (hχ : (Chart.mk A ω).IsProperLegal)
    (hcells : P.cells = translate v (ω.compose A))
    (hLH : LargeHeights (ω.compose A) p ω.width (Prof.span P)) (ht : 2 ≤ t)
    (hs : s = t * p + ω.width) {k : ℕ} (hk : k < O.r) :
    ∃ D : Diagram, ∃ u, IsProperLegalOfPitch (Chart.mk D ω) p ∧
      (compProfile (O.flags.comp k hk)).cells = translate u (Chart.mk D ω).parent := by
  have hv : ∃ v, ω.compose A = translate v P.cells := ⟨-v, eq_translate_symm hcells⟩
  have hsp := prof_span_of_composite hω hp hA hcells
  obtain ⟨c, hc, hc1, hc2⟩ := occOnGrid_of_largeHeights_len hv hsp hLH (by omega) hs O (k + 1)
    (by omega) (by omega)
  have he := O.e_eq k hk
  have he' : O.e k = (c + t) * p + ω.width := by
    have h2 : (c + t) * p = c * p + t * p := by ring
    omega
  exact exists_proper_composite_comp P hω hp hf hA hχ hcells hc1 ht hc2 (O.flags.comp k hk) hc he'

/-- **The cell profile of a composite with `LargeHeights`**: every component of every occurrence of
a prime of span `t p + width` is a translate of `ω ∘ D`, `D` connected skew of span `t`. -/
theorem exists_composite_occ_cell {A : Diagram} {N t : ℕ} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) (hA : IsConnectedSkew A) (hN : span (ω.compose A) = N)
    (hLH : LargeHeights (ω.compose A) p ω.width N) (ht : 1 ≤ t) {f : Lambda} {s : ℕ}
    (hs : s = t * p + ω.width) (O : ProfileOcc (cellProfile (ω.compose A)).2 f s) {k : ℕ}
    (hk : k < O.r) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = t ∧
      ∃ u, (compProfile (O.flags.comp k hk)).cells = translate u (ω.compose D) := by
  have hC := hω.isConnectedSkew_compose hA
  obtain ⟨v, hv⟩ := hC.exists_translate_cells
  have hsp := span_cells_of_translate ⟨v, hv⟩
  refine exists_composite_occ _ O hω hp hf hA (eq_translate_symm hv) ?_ ht hs hk
  rw [← hsp, hN]; exact hLH

/-- The pair `markP4W1 ∘ srcP4`: every component of every occurrence of a prime of span `5` is a
translate of `markP4W1 ∘ D` with `D` a single cell. -/
theorem p4w1_src_composite_occ {f : Lambda}
    (O : ProfileOcc (cellProfile (markP4W1.compose srcP4)).2 f 5) {k : ℕ} (hk : k < O.r) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = 1 ∧
      ∃ u, (compProfile (O.flags.comp k hk)).cells = translate u (markP4W1.compose D) :=
  exists_composite_occ_cell markP4W1_legal markP4W1_period (by norm_num) outers_connected.1
    p4w1_src_words.1 (by rw [markP4W1_width]; exact p4w1_src_largeHeights) le_rfl
    (by simp [markP4W1_width]) O hk

theorem p4w1_mat_composite_occ {f : Lambda}
    (O : ProfileOcc (cellProfile (markP4W1.compose matP4)).2 f 5) {k : ℕ} (hk : k < O.r) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = 1 ∧
      ∃ u, (compProfile (O.flags.comp k hk)).cells = translate u (markP4W1.compose D) :=
  exists_composite_occ_cell markP4W1_legal markP4W1_period (by norm_num) outers_connected.2.1
    p4w1_mat_words.1 (by rw [markP4W1_width]; exact p4w1_mat_largeHeights) le_rfl
    (by simp [markP4W1_width]) O hk

theorem p4w2_src_composite_occ {f : Lambda}
    (O : ProfileOcc (cellProfile (markP4W2.compose srcP4)).2 f 6) {k : ℕ} (hk : k < O.r) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = 1 ∧
      ∃ u, (compProfile (O.flags.comp k hk)).cells = translate u (markP4W2.compose D) :=
  exists_composite_occ_cell markP4W2_legal markP4W2_period (by norm_num) outers_connected.1
    p4w2_src_words.1 (by rw [markP4W2_width]; exact p4w2_src_largeHeights) le_rfl
    (by simp [markP4W2_width]) O hk

theorem p4w2_mat_composite_occ {f : Lambda}
    (O : ProfileOcc (cellProfile (markP4W2.compose matP4)).2 f 6) {k : ℕ} (hk : k < O.r) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = 1 ∧
      ∃ u, (compProfile (O.flags.comp k hk)).cells = translate u (markP4W2.compose D) :=
  exists_composite_occ_cell markP4W2_legal markP4W2_period (by norm_num) outers_connected.2.1
    p4w2_mat_words.1 (by rw [markP4W2_width]; exact p4w2_mat_largeHeights) le_rfl
    (by simp [markP4W2_width]) O hk

theorem p3w1_src_composite_occ {f : Lambda}
    (O : ProfileOcc (cellProfile (markP3W1.compose srcP3)).2 f 4) {k : ℕ} (hk : k < O.r) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = 1 ∧
      ∃ u, (compProfile (O.flags.comp k hk)).cells = translate u (markP3W1.compose D) :=
  exists_composite_occ_cell markP3W1_legal markP3W1_period (by norm_num) outers_connected.2.2.1
    p3w1_src_words.1 (by rw [markP3W1_width]; exact p3w1_src_largeHeights) le_rfl
    (by simp [markP3W1_width]) O hk

theorem p3w1_matA_composite_occ {f : Lambda}
    (O : ProfileOcc (cellProfile (markP3W1.compose matP3A)).2 f 4) {k : ℕ} (hk : k < O.r) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = 1 ∧
      ∃ u, (compProfile (O.flags.comp k hk)).cells = translate u (markP3W1.compose D) :=
  exists_composite_occ_cell markP3W1_legal markP3W1_period (by norm_num)
    outers_connected.2.2.2.1 p3w1_matA_words.1
    (by rw [markP3W1_width]; exact p3w1_matA_largeHeights) le_rfl (by simp [markP3W1_width]) O hk

theorem p3w1_matB_composite_occ {f : Lambda}
    (O : ProfileOcc (cellProfile (markP3W1.compose matP3B)).2 f 4) {k : ℕ} (hk : k < O.r) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = 1 ∧
      ∃ u, (compProfile (O.flags.comp k hk)).cells = translate u (markP3W1.compose D) :=
  exists_composite_occ_cell markP3W1_legal markP3W1_period (by norm_num)
    outers_connected.2.2.2.2 p3w1_matB_words.1
    (by rw [markP3W1_width]; exact p3w1_matB_largeHeights) le_rfl (by simp [markP3W1_width]) O hk

end SkewRestorationClock.Windows
