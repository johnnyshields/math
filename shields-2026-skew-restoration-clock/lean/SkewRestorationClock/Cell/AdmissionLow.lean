/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TwoStartsLow
import SkewRestorationClock.Cell.LowHeads

/-!
# `prop:admission`, two-starts case, with the low-field memberships discharged

`admission_of_cell` is `admission_of_low` for `F = lowFree p m`, with the variations produced by
`twoStartsLow_of_cell` and the memberships of the heads, `ρ` and the Gram matrix proved
(`lowFree_endHeads`).  What remains is the cell data (`CellBlocksEq`), `eq:cell-dot` for the
variations (`hdot`), the identification of the monic with the terminal value (`hχdef`; then
`D χ = ρ(u) = 0` is `deriv_chi_board`) and the constancy inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewGluing
  SkewRestorationClock.Words

theorem admission_of_cell {r : ℕ} (Q : Profile (r + 1)) {p w : ℕ} (hp : 2 ≤ p) (hw : w < p)
    (hconn : IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (hHw : heightB Q.cells w = 1) (hHp : heightB Q.cells (p - 1) = 1)
    (E : EndHeads LambdaField w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries))
    (hA : E.A 1 = headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries)
    (hT : E.T 1 = headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries)
    (Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    {ℓ : Fin (w + 1) → LambdaField} {b : ℤˣ → Fin (w + 1) → LambdaField}
    (hcell : CellBlocksEq E Ba Ba1 ℓ b) {χ : LambdaField} (hχ : χ ≠ 0)
    (hχdef : χ = coeff (Prof.span Q) (valueV (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries))
    (hdot : ∀ (u : Fin (w + 1) → LambdaField) (D : DerOn LambdaField),
      IsVariation D (Prof.span Q + 1) jtSeries (X ^ p * ofVec w u) →
      (∀ x ∈ lowFree p (Prof.span Q), D x = 0) →
      ∀ σ, dv D (b σ) = χ⁻¹ • (E.Δ σ *ᵥ u + (readRow (gram w
        (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries)) ℓ b σ ⬝ᵥ u) • e0 w))
    (hopp : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      (Ba1 1 - E.A 1) i j + (Ba1 (-1) - E.A (-1)) i j = 0)
    (S : (Fin (w + 1) → LambdaField) → (Fin (w + 1) → LambdaField) → Fin (w + 1) → LambdaField)
    (hcommon : ∀ u x, edV (Ba1 1) (Ba 1) (Ba 1) u x + edV (Ba1 (-1)) (Ba (-1)) (Ba (-1)) u x =
      S u x)
    (hS : ∀ D : DerOn LambdaField, (∀ x ∈ lowFree p (Prof.span Q), D x = 0) → ∀ u,
      LowVec (lowFree p (Prof.span Q)) u → ∀ x, FixedV D x → InKe w (dv D (S u x))) :
    AdmitsLegalMark p w Q.cells := by
  obtain ⟨hAF, hTF, hρF, hGF⟩ := lowFree_endHeads Q (by omega) hw hspan hHw hHp E hA hT
  exact admission_of_low Q hp hw hconn hspan hHw hHp E hA hT (lowFree p (Prof.span Q)) hρF
    (twoStartsLow_of_cell (m := Prof.span Q) (by omega) E Ba Ba1 hcell hχ
      (fun u D hu hvar _ => by
        rw [hχdef, deriv_chi_board hspan (Prof.isPaddedInverse_properPaddedInverse Q) D u hvar]
        exact hu)
      hAF hTF hρF hGF hdot
      hopp S hcommon hS)

end SkewRestorationClock.Cell
