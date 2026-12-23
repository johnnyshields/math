-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockData.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockData.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockData.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveBlockCount
import SkewRibbonPeriod.Aligned.LiftSection.PositiveBlockIndex

/-!
# The upper block of the Jacobi-Trudi matrix of a row probe

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`).

At a legal ordinary-(a) mark of period `q` with coincident phases `(τ, τ)`, write `c` for the number
of entries at least `q` of the lower list of the one-copy probe `Row_1 ∘_η E`.  For every `j ≥ 1`,
the first `c + 1` entries of the upper list of `Row_j ∘_η E` are exactly those at least `j q`, the
first `c` entries of its lower list are those at least `j q`, and they equal the first `c + 1`
(respectively `c`) entries of the lists of `Row_1 ∘_η E`, shifted by `(j - 1) q`
(`positive_block_data`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

variable {η : MarkedInner}

/-- **The top block of two profiles related by a shift.** -/
theorem block_profiles {m₁ mj c : ℕ} (P₁ : Profile m₁) (Pj : Profile mj) {A t : ℤ}
    (hcX : TopCorr P₁.xi Pj.xi A t) (hcY : TopCorr P₁.zeta Pj.zeta A t)
    (hX : ((Finset.univ.image P₁.xi).filter (fun u => A ≤ u)).card = c + 1)
    (hY : ((Finset.univ.image P₁.zeta).filter (fun u => A ≤ u)).card = c) :
    c ≤ mj ∧ (∀ i : Fin (mj + 1), i.val < c + 1 ↔ A + t ≤ Pj.xi i) ∧
      (∀ k : Fin (mj + 1), k.val < c ↔ A + t ≤ Pj.zeta k) ∧
      (∀ (i : Fin (mj + 1)) (i' : Fin (m₁ + 1)), i.val = i'.val → i.val < c + 1 →
        Pj.xi i = P₁.xi i' + t) ∧
      (∀ (k : Fin (mj + 1)) (k' : Fin (m₁ + 1)), k.val = k'.val → k.val < c →
        Pj.zeta k = P₁.zeta k' + t) := by
  obtain ⟨nX, bX, vX⟩ := top_block P₁.xi_strictAnti Pj.xi_strictAnti hcX hX
  obtain ⟨nY, bY, vY⟩ := top_block P₁.zeta_strictAnti Pj.zeta_strictAnti hcY hY
  refine ⟨?_, bX, bY, vX, vY⟩
  have := card_le_card (filter_subset (fun u => A + t ≤ u) (Finset.univ.image Pj.xi))
  rw [nX, card_image_of_injective _ Pj.xi_strictAnti.injective] at this
  simp only [card_univ, Fintype.card_fin] at this
  omega

/-- **The upper block of the lists of a row probe.** -/
theorem positive_block_data (h : η.IsLegalNonempty) (hc : η.case = .a) {τ : ℕ} (hph : η.IsPhases τ τ)
    {c : ℕ} (hcdef : ((betaY (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).filter
      (fun y => η.period ≤ y)).card = c) {j : ℕ} (hj : 1 ≤ j) :
    c ≤ (cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 ∧
    (∀ i : Fin ((cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 + 1), i.val < c + 1 ↔
      (j : ℤ) * η.period ≤ (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi i) ∧
    (∀ k : Fin ((cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 + 1), k.val < c ↔
      (j : ℤ) * η.period ≤ (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.zeta k) ∧
    (∀ (i : Fin ((cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 + 1))
      (i' : Fin ((cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).1 + 1)),
      i.val = i'.val → i.val < c + 1 →
      (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi i =
        (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2.xi i' +
          ((j : ℤ) - 1) * η.period) ∧
    (∀ (k : Fin ((cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 + 1))
      (k' : Fin ((cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).1 + 1)),
      k.val = k'.val → k.val < c →
      (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.zeta k =
        (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2.zeta k' +
          ((j : ℤ) - 1) * η.period) := by
  have hw := h.width_pos
  have hwq := h.width_lt_period
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hq0 : 0 < η.period := by omega
  have shj := positive_listShape_rowProbe h hc hph hj
  have sh1 := positive_listShape_rowProbe h hc hph (j := 1) le_rfl
  have hcard := upper_card h hc hph
  rw [hcdef] at hcard
  have cX : TopCorr (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2.xi
      (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi η.period
      (((j : ℤ) - 1) * η.period) := by
    intro x
    have := topCorr_X shj sh1 hq0 (by omega) hj x
    unfold betaX at this
    exact this
  have cY : TopCorr (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2.zeta
      (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.zeta η.period
      (((j : ℤ) - 1) * η.period) := by
    intro x
    have := topCorr_Y shj sh1 hq0 (by omega) hj x
    unfold betaY at this
    exact this
  have hcard' : ((Finset.univ.image
      (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2.xi).filter
      (fun u => η.period ≤ u)).card = c + 1 := by
    unfold betaX at hcard; exact hcard
  have hcdef' : ((Finset.univ.image
      (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2.zeta).filter
      (fun u => η.period ≤ u)).card = c := by
    unfold betaY at hcdef; exact hcdef
  have hAj : η.period + ((j : ℤ) - 1) * η.period = (j : ℤ) * η.period := by ring
  have := block_profiles _ _ cX cY hcard' hcdef'
  rw [hAj] at this
  exact this

end SkewRibbonPeriod
