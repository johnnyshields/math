/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstAssembly.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CopyGlue
import SkewRestorationClock.Cell.CopyWire
import SkewRestorationClock.Cell.CopyInputs
import SkewRestorationClock.Cell.AdmitBoard

/-!
# `eq:free-first` for the first head of the mate: the assembly

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, `eq:free-first`): "In any read with first internal head free,
`B_1^σ|_{R_0} = T_σ|_{R_0}`."

* `FreeFirstBorderData`, `freeFirstEq_of_border_family`: `FreeFirstEq E B1` from the border data
  of every read `σ` and every basis vector `b_j = e_j - ρ_j/ρ_w e_w` of `R_0`: the vector
  identity of `freeFirst_vec_of_border_data` for each `(σ, j)` and `freeFirstEq_of_basis`.  The
  border data (the source border `B₁` and the mate border `B₂` of the read, the regularity
  `RegSer` and the smallness `SmallTo` of `G`, the variation with log input `z^p b_j` whose
  derivation moves `f` only by a small amount, the head-sum identities `hmate`, `hsrc`, and the
  letter-freeness of `B_1^σ`, `T_τ`, `b_j` through `w < S`) are the named inputs; `hsrc` comes from
  `hsrc_of_profiles` and `hneut_of_caps` (initial caps and the common sum), `hmate` is the head
  sum of the mate border.
* `hfree_of_freeFirstEq`: for the end heads `E` of the mate identified with the principal blocks
  of the mate's projection at the windows `a` (initial) and `b` (terminal), and `B_1^+` the block
  at the first internal head `p`, `FreeFirstEq` is the hypothesis `hfree` of the tied case and of
  `FirstHeadBetween`.

What remains of `eq:free-first`: the identification `E.T σ = blk (projOp ..) b b (w + 1)` (the
terminal heads of `E` with the terminal window of the mate: the window identification, with the
gauge issue of `hsrc_of_profiles` settled by the cut at `g + p` of the cell), the caps
(`InitialCap`) for `hneut_of_caps`, the border data and the variation.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Grid SkewRestorationClock.Ribbon Matrix
  PowerSeries

/-- **The border data of `eq:free-first` for one read `σ`**, for every basis vector `b_j` of
`R_0`: the hypotheses of `freeFirst_vec_of_border_data` other than the prime and the lift, for the
driver `c b_j` with a nonzero scalar `c` (so that the driver has entries in `Λ` and the derivation
of `Λ` exists). -/
def FreeFirstBorderDataAt {w : ℕ} {W : LambdaField⟦X⟧} (f : Lambda) (S : ℕ+) (m p : ℕ)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (σ : ℤˣ) : Prop :=
  ∀ j : Fin (w + 1), ∃ c : LambdaField, c ≠ 0 ∧
    ∃ (n₁ n₂ t₁ t₂ s₁ s₂ d : ℕ) (_ : NeZero n₁) (_ : NeZero n₂)
      (B₁ : BorderHeads jtSeries m n₁ t₁ s₁) (B₂ : BorderHeads jtSeries m n₂ t₂ s₂)
      (hpt₁ : p + w ≤ t₁) (hps₁ : p + w ≤ s₁) (hpt₂ : p + w ≤ t₂) (hps₂ : p + w ≤ s₂),
      p + w ≤ d ∧ d ≤ m ∧ RegSer f d (gOf m jtSeries B₁.Z) ∧ RegSer f d (gOf m jtSeries B₂.Z) ∧
      SmallTo f d (gOf m jtSeries B₁.Z - gOf m jtSeries B₂.Z) ∧
      (∃ D₀ : DerOn LambdaField, LocDer f D₀ ∧ FSmall f (D₀ (algebraMap Lambda LambdaField f)) ∧
        IsVariation D₀ m jtSeries (PowerSeries.X ^ p * ofVec w (c • r0Basis w W j))) ∧
      B₂.headSum p w hpt₂ hps₂ *ᵥ (c • r0Basis w W j) =
        B1 σ *ᵥ (c • r0Basis w W j) + E.T (-σ) *ᵥ (c • r0Basis w W j) ∧
      B₁.headSum p w hpt₁ hps₁ *ᵥ (c • r0Basis w W j) =
        (E.T 1 + E.T (-1)) *ᵥ (c • r0Basis w W j) ∧
      (∀ i k, LetterFree S (B1 σ i k)) ∧ (∀ τ i k, LetterFree S (E.T τ i k)) ∧
      (∀ i, LetterFree S ((c • r0Basis w W j) i))

/-- **The border data of `eq:free-first`** for every read. -/
def FreeFirstBorderData {w : ℕ} {W : LambdaField⟦X⟧} (f : Lambda) (S : ℕ+) (m p : ℕ)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) :
    Prop :=
  ∀ σ : ℤˣ, FreeFirstBorderDataAt f S m p E B1 σ

/-- **`eq:free-first` for one read from its border data.** -/
theorem freeFirst_at_of_border_data {f : Lambda} (hf : Prime f) {S : ℕ+} {w m p : ℕ}
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (hlift : ∀ x : LambdaField, LetterFree S x → FSmall f x → x = 0)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (σ : ℤˣ) (hdata : FreeFirstBorderDataAt f S m p E B1 σ) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B1 σ *ᵥ x = E.T σ *ᵥ x := by
  intro x hx
  rw [eq_sum_r0Basis hW hx]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, hc, n₁, n₂, t₁, t₂, s₁, s₂, d, h1, h2, B₁, B₂, hpt₁, hps₁, hpt₂, hps₂, hd, hdm, hr1,
    hr2, hG, ⟨D₀, hloc, hD, hvar⟩, hmate, hsrc, hB, hT, hb⟩ := hdata j
  have hv := freeFirst_vec_of_border_data hf B₁ B₂ hpt₁ hps₁ hpt₂ hps₂ hd hdm hr1
    hr2 hG E B1 σ (c • r0Basis w W j) D₀ hloc hD hvar hmate hsrc hlift hB hT hb
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul] at hv
  rw [smul_right_injective _ hc hv]

/-- **`FreeFirstEq` from the border data of every read and every basis vector.** -/
theorem freeFirstEq_of_border_family {f : Lambda} (hf : Prime f) {S : ℕ+} {w m p : ℕ}
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (hlift : ∀ x : LambdaField, LetterFree S x → FSmall f x → x = 0)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hdata : FreeFirstBorderData f S m p E B1) : FreeFirstEq E B1 := by
  intro σ x hx
  exact freeFirst_at_of_border_data hf hW hlift E B1 σ (hdata σ) x hx

/-- The constant coefficient of the series `W` of a board with absent column `0` and last row. -/
theorem constantCoeff_boardW_ne_zero {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) : constantCoeff (boardW m L jtSeries) ≠ 0 := by
  obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hL h0 hlast
  have hH : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  refine constantCoeff_wOf hH ?_ ?_
  · rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  · rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero

/-- **`FreeFirstEq` is the hypothesis `hfree` of the tied case.**  The end heads `E` of the mate are
identified with the principal blocks of the mate's projection `P` at the first internal head `p` (as
`B_1^+`) and at the terminal window `b` (as `T_+`). -/
theorem hfree_of_freeFirstEq {w p b m : ℕ} {W : LambdaField⟦X⟧}
    {P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (E : EndHeads LambdaField w W)
    (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (hFF : FreeFirstEq E B1)
    (hB1 : B1 1 = Operators.blk P p p (w + 1)) (hT1 : E.T 1 = Operators.blk P b b (w + 1)) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      Operators.blk P p p (w + 1) *ᵥ x = Operators.blk P b b (w + 1) *ᵥ x := by
  intro x hx
  have := hFF 1 x hx
  rwa [hB1, hT1] at this

end SkewRestorationClock.Cell
