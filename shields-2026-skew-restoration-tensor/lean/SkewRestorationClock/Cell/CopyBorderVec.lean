/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyBorderVec.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyBorder
import SkewRestorationClock.Cell.CopyLogG

/-!
# The head vector congruence of `eq:free-first`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`, `eq:free-first`): "Differentiate this congruence logarithmically
with the positive driver `z^p u` ... on the shifted head the source gives the negative sum of its
two terminal actions."

`BorderHeads` bundles the data of one side (mate or source) of a matched border: the border board
`Z` of span `m`, the mate board `L` with its cut and selection, the child board `Y` with the
selection of the prefix of the turn.  `border_vec_congr`: for two sides with equal span, borders
whose `G` agree modulo `f` through degree `d ≥ p + w`, regular `G` and a tangent driver `D₀` with
`D 𝓗 = 𝓗 φ` for `φ = z^p u` (`IsVariation`), the vectors `(B_L + B_Y) u` of the two sides are
congruent modulo `f` coordinatewise: this is `eq:free-first` before the identification of
`B_Y u` with the terminal action and of the source side with `(T_+ + T_-) u`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon
  SkewRestorationClock.Domino SkewRestorationClock.Compensation Matrix PowerSeries

/-- One side of a matched border: border board, mate board, child board. -/
structure BorderHeads (H : LambdaField⟦X⟧) (m n t s : ℕ) [NeZero n] where
  Z : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField
  CZ : Finset (Fin (m + 1))
  IZ : Finset (Fin (m + 1))
  hZ : IsPaddedInverse (toep (m + 1) H) Z CZ IZ
  h0Z : (0 : Fin (m + 1)) ∉ CZ
  hlZ : Fin.last m ∉ IZ
  L : Matrix (Fin n) (Fin n) LambdaField
  C : Finset (Fin n)
  I : Finset (Fin n)
  hL : IsPaddedInverse (toep n H) L C I
  h0 : (0 : Fin n) ∉ C
  ht : t < m + 1
  htn : t < n
  hcutZ : ∀ x z : Fin (m + 1), (x : ℕ) ≤ t → t < (z : ℕ) → Z x z = 0
  hcutL : ∀ x z : Fin n, (x : ℕ) ≤ t → t < (z : ℕ) → L x z = 0
  hC : ∀ x : Fin (t + 1), Fin.castLE (by omega : t + 1 ≤ m + 1) x ∈ CZ ↔
    Fin.castLE (by omega : t + 1 ≤ n) x ∈ C
  hI : ∀ x : Fin (t + 1), Fin.castLE (by omega : t + 1 ≤ m + 1) x ∈ IZ ↔
    Fin.castLE (by omega : t + 1 ≤ n) x ∈ I
  Y : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField
  CY : Finset (Fin (s + 1))
  IY : Finset (Fin (s + 1))
  hY : IsPaddedInverse (toep (s + 1) H) Y CY IY
  h0Y : (0 : Fin (s + 1)) ∉ CY
  hs : s < m + 1
  hcutT : ∀ x z : Fin (m + 1), (x : ℕ) ≤ s → s < (z : ℕ) → antiT Z x z = 0
  hCY : ∀ x : Fin (s + 1), Fin.castLE (by omega : s + 1 ≤ m + 1) x ∈
    IZ.map Fin.revPerm.toEmbedding ↔ x ∈ CY
  hIY : ∀ x : Fin (s + 1), Fin.castLE (by omega : s + 1 ≤ m + 1) x ∈
    CZ.map Fin.revPerm.toEmbedding ↔ x ∈ IY

namespace BorderHeads

variable {H : LambdaField⟦X⟧} {m n t s : ℕ} [NeZero n]

/-- The sum of the head blocks of the mate and of the child at `p`. -/
noncomputable def headSum (B : BorderHeads H m n t s) (p w : ℕ) (hpt : p + w ≤ t)
    (hps : p + w ≤ s) : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
  blk (w := w) (bigP H B.L) p (by have := B.htn; omega) +
    blk (w := w) (bigP H B.Y) p (by omega)

theorem action (B : BorderHeads H m n t s) {p w : ℕ} (hpt : p + w ≤ t) (hps : p + w ≤ s)
    (u : Fin (w + 1) → LambdaField) (i : Fin (w + 1)) :
    coeff (p + i) (projSeries m B.Z H (X ^ p * ofVec w u) +
        projSeries m (antiT B.Z) H (X ^ p * ofVec w u)) = (B.headSum p w hpt hps *ᵥ u) i :=
  border_head_sum B.hZ B.h0Z B.hlZ B.hL B.h0 B.ht B.htn B.hcutZ B.hcutL B.hC B.hI B.hY B.h0Y
    B.hs B.hcutT B.hCY B.hIY hpt hps u i

end BorderHeads

/-- **The head vector congruence.** -/
theorem border_vec_congr {f : Lambda} (hf : Prime f) {m n₁ n₂ t₁ t₂ s₁ s₂ p w d : ℕ}
    [NeZero n₁] [NeZero n₂]
    (B₁ : BorderHeads jtSeries m n₁ t₁ s₁) (B₂ : BorderHeads jtSeries m n₂ t₂ s₂)
    (hpt₁ : p + w ≤ t₁) (hps₁ : p + w ≤ s₁) (hpt₂ : p + w ≤ t₂) (hps₂ : p + w ≤ s₂)
    (hd : p + w ≤ d) (hdm : d ≤ m)
    (hreg₁ : RegSer f d (gOf m jtSeries B₁.Z)) (hreg₂ : RegSer f d (gOf m jtSeries B₂.Z))
    (hG : SmallTo f d (gOf m jtSeries B₁.Z - gOf m jtSeries B₂.Z))
    (D₀ : DerOn LambdaField) (hloc : LocDer f D₀)
    (hD : FSmall f (D₀ (algebraMap Lambda LambdaField f)))
    (u : Fin (w + 1) → LambdaField)
    (hvar : IsVariation D₀ m jtSeries (PowerSeries.X ^ p * ofVec w u)) (i : Fin (w + 1)) :
    FSmall f (((B₁.headSum p w hpt₁ hps₁ - B₂.headSum p w hpt₂ hps₂) *ᵥ u) i) := by
  have hi := i.2
  have h1 : ∀ {n t s : ℕ} [NeZero n] (B : BorderHeads jtSeries m n t s),
      IsPaddedInverse (mulMat m jtSeries) B.Z B.CZ B.IZ := fun B => by
    have := B.hZ; rwa [toep_eq_mulMat_gen] at this
  have key := log_G_small hf (h1 B₁) (h1 B₂) B₁.h0Z B₂.h0Z B₁.hlZ B₂.hlZ hreg₁ hreg₂ hdm hG D₀ hloc
    hD hvar (p + i) (by omega)
  rw [map_sub, B₁.action hpt₁ hps₁ u i, B₂.action hpt₂ hps₂ u i] at key
  rwa [Matrix.sub_mulVec, Pi.sub_apply]

end SkewRestorationClock.Cell
