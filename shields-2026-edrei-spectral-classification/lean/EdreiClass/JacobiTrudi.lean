/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Combinatorics.Young.JacobiTrudi
import EdreiClass.SuperSchur
import EdreiClass.Packing

/-!
# Toeplitz minors and skew Jacobi--Trudi

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix B
«Rational endpoint-order combinatorics» (`app:rational-combinatorics`,
`eq:app-IJ`, `eq:app-DeltaC`, `eq:app-lambda-mu`, `eq:app-skew-Schur`,
`lem:app-skew-hook`).

`EdreiClass.SuperSchur` proves `eq:app-skew-hook-criterion` on the shapes of
`eq:app-lambda-mu` and reduces the `hblock` hypothesis of
`Packing.endpoint_order_of_block_condition` to a single remaining input: that
the Toeplitz minor `Δ_C` of `eq:app-DeltaC` is the skew Schur function of
those shapes.  This module states the minor, splits that input into the part
that is index bookkeeping and the part that is a theorem about shapes, and
proves the first part.

* **The minor.**  `toeplitzMinor d k m I J` is `eq:app-DeltaC`, the determinant
  of `d_{k + j_v - i_u}` with the rows `i_u` and columns `j_v` in increasing
  order.  The increasing enumeration is `Nat.nth (· ∈ I)`, which is total: no
  `I.card = m` side condition rides along in the definition.

* **The index dictionary.**  `betaDiagram I L` of `EdreiClass.SuperSchur` is
  the shape of `eq:app-lambda-mu` written as a below-count filter, and
  `rowLen_betaDiagram` reads its row lengths back as `λ_u = L - i_u + u`.  The
  bridge is `lt_belowCount_iff`: `v < belowCount I y ↔ i_v < y` for `v` below
  `I.card`, which is `Nat.count`/`Nat.nth` adjunction.

* **The two halves of `eq:app-skew-Schur`.**
  `toeplitzMinor_eq_jacobiTrudiDet` proves that the Jacobi--Trudi matrix of the
  pair `betaDiagram I L`, `betaDiagram (tailSet n k I) Lk` *is* the Toeplitz
  matrix of `eq:app-DeltaC`, entry for entry:
  `λ_u - μ_v - u + v = k + j_v - i_u`.  What remains is `SkewJacobiTrudi`, the
  identity `det [h_{λ_u - μ_v - u + v}] = s_{λ/μ}(ρ_D)` for an arbitrary pair of
  shapes, with no index sets in it.

* **The remaining identity, at one row.**  `superSkewSchur_rect_row` evaluates
  the branching sum on a one-row skew shape: it is `∑_{p+q=m} h_p(β) e_q(α)`,
  which is `superHom`, the coefficient `d_m` of the specialization `ρ_D` in `b`
  even and `a` odd variables.  That identifies the alphabet the general
  statement is about, and
  `jacobiTrudiDet_eq_superSkewSchur_of_le_one` closes `eq:app-skew-Schur` at one
  row, where the determinant is its single entry.  On the appendix's own shapes
  this is `toeplitzMinor_eq_superSkewSchur_of_card_le_one`: `eq:app-skew-Schur`
  holds unconditionally at `m_C ≤ 1`.

`Δ_C > 0` is therefore equivalent to `eq:app-block-condition`, and the endpoint
order of `prop:app-endpoint-orders` follows, *given* `SkewJacobiTrudi`:
`endpoint_order_of_skewJacobiTrudi`.  That hypothesis sits in the type of the
theorem, not in a `sorry`.

Sorry-free.

The content of this module now lives in `Shields.Combinatorics.Young.JacobiTrudi`, shared across the
papers in this repository.  Nothing was dropped in the move and no statement changed; what remains
here is the re-export, together with the one theorem that consumes `EdreiClass.Packing` and is
therefore paper-specific.
-/

namespace EdreiClass

export Shields (nthElem toFinset_setOf_mem nthElem_mem nthElem_lt
  belowCount_eq_count lt_belowCount_iff rowLen_betaDiagram rowLen_betaDiagram_of_card_le
  rowLen_betaDiagram_add shiftedCoeff toeplitzMinor jtCoeff jacobiTrudiDet
  jtCoeff_eq_shiftedCoeff toeplitzMinor_eq_jacobiTrudiDet SkewJacobiTrudi
  toeplitzMinor_eq_superSkewSchur toeplitzMinor_pos_iff mem_skewCells_of_row
  mem_skewCells_of_col mem_skewCells_sub translateFwd translateBwd translateEquiv
  skewSchur_translate rowLen_rect_of_lt rowLen_rect_of_le transpose_rect rect_mono_right
  colLen_bot rowLen_mono eq_bot_of_rowLen rect_zero_right rect_zero_left eq_rect_one
  eq_rect_one_of_le completeHom elemHom superHom
  completeHom_zero elemHom_zero superHom_zero completeHom_one_var elemHom_full
  elemHom_eq_zero_of_lt skewSchur_rect_row skewSchur_rect_col superSkewSchur_rect_row
  jacobiTrudiDet_zero jacobiTrudiDet_one superSkewSchur_bot_bot
  jacobiTrudiDet_eq_superSkewSchur_of_le_one toeplitzMinor_eq_superSkewSchur_of_card_le_one
  toeplitzMinor_one nthElem_singleton toeplitzMinor_singleton)

/-- **`prop:app-endpoint-orders` from `eq:app-skew-Schur`.**  The minimal size of
a row set whose Toeplitz minor `eq:app-DeltaC` is positive is the raw endpoint
order `eq:app-order-raw`.

The single hypothesis carried is `SkewJacobiTrudi`; `lem:app-skew-hook`,
`lem:app-block-condition` and `lem:app-packing` are all discharged. -/
theorem endpoint_order_of_skewJacobiTrudi {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hJT : SkewJacobiTrudi d b a β α) {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n)
    (hnL : n ≤ Lk) (hba : b < a) (hbk : b < k) (hka : k ≤ a) (hβ : ∀ i, i < b → 0 < β i)
    (hα : ∀ i, i < a → 0 < α i) :
    IsLeast {c : ℕ | ∃ I : Finset ℕ,
      (I ⊆ Finset.range n ∧ (∀ j, j < k → j ∈ I) ∧
        0 < toeplitzMinor d k I.card I (tailSet n k I)) ∧ I.card = c}
      (Packing.rawOrder n k a b) := by
  refine Packing.endpoint_order_of_block_condition n k a b hba hbk hka hkn _ fun I => ?_
  constructor
  · rintro ⟨hIn, hkI, hpos⟩
    exact ⟨hIn, hkI, (toeplitzMinor_pos_iff hJT hL hkn hnL hba hka hβ hα hIn hkI).mp hpos⟩
  · rintro ⟨hIn, hkI, hblock⟩
    exact ⟨hIn, hkI, (toeplitzMinor_pos_iff hJT hL hkn hnL hba hka hβ hα hIn hkI).mpr hblock⟩

end EdreiClass
