/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CellAdmissionPairs.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.UpperPairs
import SkewRestorationClock.Grid.NonribbonPrivateInduction
import SkewRestorationClock.Probes.N6Setting
import SkewRestorationClock.Probes.Q4Setting
import SkewRestorationClock.Strip.WordsPrivP3Layout
import SkewRestorationClock.Strip.WordsPrivM6Layout
import SkewRestorationClock.Windows.BordersWinOccGrid

/-!
# `prop:admission` for the cells of a mate that is a composite over the mark

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`: "When all large components are cell components, their common inner `K` admits a legal
mark of pitch `p`") at a mate `ω ∘ A` with `LargeHeights`.

`cells_admit_of_composite`: every occurrence cell of a large component of span `p + w` of such a mate is a
translate of `ω ∘ D` with `D` a single cell, hence of the inner `ω.E`, so `ω` is the legal mark.
Instances: `p3`, `m6`, `n6`, `q4` (every large component has span `p + w`: `*_all_cells`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell

/-- **The occurrence cells of span `p + w` of a composite mate admit the mark of the composite.** -/
theorem cells_admit_of_composite {r p w : ℕ} {P₁ P₂ : Profile (r + 1)} {ω : MarkedInner}
    {A : Diagram} {v : ℤ × ℤ} (hω : ω.IsLegal) (hp : ω.period = p) (hww : ω.width = w) (hf : 2 ≤ p)
    (hwp : w < p) (hA : IsConnectedSkew A) (hcells : P₂.cells = translate v (ω.compose A))
    (hLH : LargeHeights (ω.compose A) p w (Prof.span P₂)) :
    ∀ (A' B' : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A' B'), p ≤ B' - A' →
      B' - A' = p + w →
      ∀ (S : Setting p w (B' - A') (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k → k ≤ S.O₂.r →
        AdmitsLegalMark p w (S.cellOf k) := by
  intro A' B' h0 hl hspan S k hk1 hk2
  obtain ⟨t, ht⟩ := exists_t_of_setting S hl hwp
  have ht1 : t = 1 := by
    have : t * p = 1 * p := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  subst ht1
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ P₂ S.O₂ hω hp hf hA hcells
    (by rw [hww]; exact hLH) (t := 1) le_rfl (by rw [hww]; omega) hi
  have hcell : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
    simp only [Setting.cellOf, hi, dite_true]
  have hcard : D.card ≤ 1 := card_le_one_of_span_le_one hD hsD.le
  obtain ⟨d, rfl⟩ : ∃ d, D = {d} := by
    have := hD.2.1.card_pos
    exact Finset.card_eq_one.1 (by omega)
  rw [MarkedInner.compose_singleton'] at hu
  have h : S.cellOf (i + 1) = translate (u + ω.origin {d} d) ω.E := by
    rw [hcell, hu, translate_translate_eq]
  exact ⟨ω, hω, hp, hww, _, eq_translate_symm h⟩

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

theorem p3_all_cells : ∀ (A B : ℕ) (_ : IsPosComp (profRows p3Mate, profCols p3Mate) A B),
    3 ≤ B - A → B - A = 3 + 1 := by
  intro A B h0 hl
  obtain ⟨i, hi, hA, hB⟩ := p3_kids A B h0 hl
  simp only at hB
  omega

theorem p3_cells_admit : ∀ (A B : ℕ) (h0 : IsPosComp (profRows p3Mate, profCols p3Mate) A B),
    3 ≤ B - A → B - A = 3 + 1 →
    ∀ (S : Setting 3 1 (B - A) (compProfile h0).schur p3Src p3Mate) (k : ℕ), 1 ≤ k → k ≤ S.O₂.r →
      AdmitsLegalMark 3 1 (S.cellOf k) := by
  obtain ⟨v, hv⟩ := p3Mate_hv
  exact cells_admit_of_composite (r := 17) (P₁ := p3Src) (P₂ := p3Mate) markP3W1_legal
    markP3W1_period markP3W1_width (by norm_num) (by norm_num) outers_connected.2.2.2.1
    (eq_translate_symm hv) (by rw [p3Mate_span]; exact p3w1_matA_largeHeights)

theorem m6_all_cells : ∀ (A B : ℕ) (_ : IsPosComp (profRows m6Mate, profCols m6Mate) A B),
    4 ≤ B - A → B - A = 4 + 1 := by
  intro A B h0 hl
  obtain ⟨i, hi, hA, hB⟩ := m6_kids A B h0 hl
  simp only at hB
  omega

theorem m6_cells_admit : ∀ (A B : ℕ) (h0 : IsPosComp (profRows m6Mate, profCols m6Mate) A B),
    4 ≤ B - A → B - A = 4 + 1 →
    ∀ (S : Setting 4 1 (B - A) (compProfile h0).schur m6Src m6Mate) (k : ℕ), 1 ≤ k → k ≤ S.O₂.r →
      AdmitsLegalMark 4 1 (S.cellOf k) := by
  obtain ⟨v, hv⟩ := m6Mate_hv
  exact cells_admit_of_composite (r := 15) (P₁ := m6Src) (P₂ := m6Mate) markP4W1_legal
    markP4W1_period markP4W1_width (by norm_num) (by norm_num) m6_outers.2.1
    (eq_translate_symm hv) (by rw [m6Mate_span]; exact m6_largeHeights_mate)

theorem n6_all_cells : ∀ (A B : ℕ) (_ : IsPosComp (profRows n6Mate, profCols n6Mate) A B),
    4 ≤ B - A → B - A = 4 + 2 := by
  intro A B h0 hl
  rcases n6_classify h0 hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem n6_cells_admit : ∀ (A B : ℕ) (h0 : IsPosComp (profRows n6Mate, profCols n6Mate) A B),
    4 ≤ B - A → B - A = 4 + 2 →
    ∀ (S : Setting 4 2 (B - A) (compProfile h0).schur n6Src n6Mate) (k : ℕ), 1 ≤ k → k ≤ S.O₂.r →
      AdmitsLegalMark 4 2 (S.cellOf k) := by
  obtain ⟨v, hv⟩ := n6Mate_hv
  exact cells_admit_of_composite (r := 15) (P₁ := n6Src) (P₂ := n6Mate) markP4W2_legal
    markP4W2_period markP4W2_width (by norm_num) (by norm_num) m6_outers.2.1
    (eq_translate_symm hv) (by rw [n6Mate_span]; exact n6_largeHeights_mate)

theorem q4_all_cells : ∀ (A B : ℕ) (_ : IsPosComp (profRows q4Mate, profCols q4Mate) A B),
    4 ≤ B - A → B - A = 4 + 2 := by
  intro A B h0 hl
  obtain ⟨rfl, rfl⟩ := q4_classify h0 hl
  rfl

theorem q4_cells_admit : ∀ (A B : ℕ) (h0 : IsPosComp (profRows q4Mate, profCols q4Mate) A B),
    4 ≤ B - A → B - A = 4 + 2 →
    ∀ (S : Setting 4 2 (B - A) (compProfile h0).schur q4Src q4Mate) (k : ℕ), 1 ≤ k → k ≤ S.O₂.r →
      AdmitsLegalMark 4 2 (S.cellOf k) := by
  obtain ⟨v, hv⟩ := q4Mate_hv
  exact cells_admit_of_composite (r := 10) (P₁ := q4Src) (P₂ := q4Mate) markP4W2_legal
    markP4W2_period markP4W2_width (by norm_num) (by norm_num) outers_connected.2.1
    (eq_translate_symm hv) (by rw [q4Mate_span]; exact p4w2_mat_largeHeights)

end SkewRestorationClock.Grid
