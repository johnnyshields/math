/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/TwoStartsLow.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.LowField
import SkewRestorationClock.Cell.LowFree
import SkewRestorationClock.Cell.CaseInputs

/-!
# `lem:two-starts` over the low field

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`): "Use the derivative denoted by a dot with log input `z^p u`,
`u ∈ R_0` over the low field.  It fixes `χ`, the initial and terminal caps, and `ρ`."

`lem_two_starts_low`: if a `StartVariation` exists for every driver `u ∈ R_0` with entries in a
subfield `F` containing the coefficients of `ρ`, then `π Δ_+|_{R_0} = 0`.

`twoStartsLow_of_cell` produces those variations for `F = lowFree p m`: the derivation is the one of
`exists_variation_free` (it kills every quotient of polynomials free of `h_p, …, h_m`), and the
fixedness fields are the membership of the caps `A_σ`, `T_σ`, the coefficients of `ρ` and the Gram
matrix in `lowFree p m`, and `D χ = 0` for the monic.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewGluing
  SkewRestorationClock.Words

section TwoStarts

variable {w : ℕ} {W : LambdaField⟦X⟧}

/-- **`lem:two-starts` over a subfield.** -/
theorem lem_two_starts_low (F : Subfield LambdaField) (hW : constantCoeff W ≠ 0)
    (hρF : ∀ j, rhoRow w W j ∈ F) (E : EndHeads LambdaField w W)
    (hvar : ∀ u, LowVec F u → rhoRow w W ⬝ᵥ u = 0 → Nonempty (StartVariation E u)) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (E.Δ 1 *ᵥ x) := by
  refine two_starts_core_low F hW hρF (E.Δ 1) (E.Δ (-1)) (E.adj_Δ hW) E.paired
    fun u hF hu hq => ?_
  obtain ⟨V⟩ := hvar u hF hu
  exact two_starts_jet hW E V.D V.χ_ne V.fix_χ V.b hu V.fix_u V.fix_A V.fix_T V.fix_ρ V.fix_G
    V.dot_b V.sum_AQ V.const hq

/-- **The variations of `lem:two-starts` for every driver over the low field.**  The derivation is
that of `exists_variation_free`.  Inputs: the cell data `CellBlocksEq` (`Ba`, `Ba1`), the membership
in `lowFree p m` of the entries of the caps `A_σ`, `T_σ`, of the coefficients of `ρ` and of the Gram
matrix, and `D χ = 0` for the monic `χ` along every such variation; the identity `eq:cell-dot`
(`hdot`) for every variation with log input `z^p u`; and the constancy inputs `hopp`, `hcommon`,
`hS` of `startVariation_of_blocks`. -/
theorem twoStartsLow_of_cell {m p : ℕ} (hp : 1 ≤ p)
    (E : EndHeads LambdaField w W)
    (Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    {ℓ : Fin (w + 1) → LambdaField} {b : ℤˣ → Fin (w + 1) → LambdaField}
    (hcell : CellBlocksEq E Ba Ba1 ℓ b) {χ : LambdaField} (hχ : χ ≠ 0)
    (hDχ : ∀ (u : Fin (w + 1) → LambdaField) (D : DerOn LambdaField), rhoRow w W ⬝ᵥ u = 0 →
      IsVariation D (m + 1) jtSeries (X ^ p * ofVec w u) → (∀ x ∈ lowFree p m, D x = 0) →
      D χ = 0)
    (hAF : ∀ σ i j, E.A σ i j ∈ lowFree p m)
    (hTF : ∀ σ i j, E.T σ i j ∈ lowFree p m) (hρF : ∀ j, rhoRow w W j ∈ lowFree p m)
    (hGF : ∀ i j, gram w W i j ∈ lowFree p m)
    (hdot : ∀ (u : Fin (w + 1) → LambdaField) (D : DerOn LambdaField),
      IsVariation D (m + 1) jtSeries (X ^ p * ofVec w u) → (∀ x ∈ lowFree p m, D x = 0) →
      ∀ σ, dv D (b σ) = χ⁻¹ • (E.Δ σ *ᵥ u + (readRow (gram w W) ℓ b σ ⬝ᵥ u) • e0 w))
    (hopp : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (Ba1 1 - E.A 1) i j + (Ba1 (-1) - E.A (-1)) i j = 0)
    (S : (Fin (w + 1) → LambdaField) → (Fin (w + 1) → LambdaField) → Fin (w + 1) → LambdaField)
    (hcommon : ∀ u x, edV (Ba1 1) (Ba 1) (Ba 1) u x + edV (Ba1 (-1)) (Ba (-1)) (Ba (-1)) u x =
      S u x)
    (hS : ∀ D : DerOn LambdaField, (∀ x ∈ lowFree p m, D x = 0) → ∀ u, LowVec (lowFree p m) u →
      ∀ x, FixedV D x → InKe w (dv D (S u x))) :
    ∀ u, LowVec (lowFree p m) u → rhoRow w W ⬝ᵥ u = 0 → Nonempty (StartVariation E u) := by
  intro u hF hu
  obtain ⟨D, hvar, hD⟩ := exists_variation_free (m + 1) p (X ^ p * ofVec w u) (fun k hk => by
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]) hp
  simp only [Nat.add_sub_cancel] at hD
  exact ⟨startVariation_of_blocks E Ba Ba1 hcell D hu hχ (hDχ u D hu hvar hD) (fun i => hD _ (hF i))
    (fun σ i j => hD _ (hAF σ i j)) (fun σ i j => hD _ (hTF σ i j))
    (fun i => hD _ (hρF i)) (fun i j => hD _ (hGF i j)) (hdot u D hvar hD) hopp (S u)
    (hcommon u) (hS D hD u hF)⟩

end TwoStarts

section Assembly

/-- **`prop:admission` in the two-starts case over the low field.**  As `admission_of_cases`, with
`TwoStartsCase E` replaced by the variations for the drivers over a subfield `F` containing the
coefficients of `ρ` (`twoStartsLow_of_cell` produces them for `F = lowFree p m`). -/
theorem admission_of_low {r : ℕ} (Q : Profile (r + 1)) {p w : ℕ} (hp : 2 ≤ p) (hw : w < p)
    (hconn : IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (hHw : heightB Q.cells w = 1) (hHp : heightB Q.cells (p - 1) = 1)
    (E : EndHeads LambdaField w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries))
    (hA : E.A 1 = headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries)
    (hT : E.T 1 = headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries)
    (F : Subfield LambdaField)
    (hρF : ∀ j, rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) j ∈ F)
    (hvar : ∀ u, LowVec F u →
      rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ⬝ᵥ u = 0 →
        Nonempty (StartVariation E u)) :
    AdmitsLegalMark p w Q.cells := by
  have hW : constantCoeff (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ≠ 0 := by
    have hL := Prof.isPaddedInverse_properPaddedInverse Q
    obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hL (Prof.properPadded_zero_notMem Q)
      (Prof.properPadded_last_notMem Q)
    have hH : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
      rw [constantCoeff_jtSeries]; exact one_ne_zero
    refine constantCoeff_wOf hH ?_ ?_
    · rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 (Prof.properPadded_zero_notMem Q))]
      exact one_ne_zero
    · rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  refine admitsLegalMark_of_heights Q hp hw hconn hspan hHw hHp ?_
  intro x hx
  have := lem_two_starts_low F hW hρF E hvar x hx
  rwa [EndHeads.Δ, hA, hT] at this

end Assembly

end SkewRestorationClock.Cell
