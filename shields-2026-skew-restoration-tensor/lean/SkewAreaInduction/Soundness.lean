-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/Soundness.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/Soundness.lean (dependency closure of the cell admission)
import SkewGluing.OlsonHarris
import SkewAreaInduction.Moves

/-!
# Soundness of the elementary equivalence

Formalizes direction (A) «Soundness» and obligations G2–G5 of `problem-statement.txt`: every
elementary move preserves connectedness and the skew Schur function, so `D ≈ E` gives
`s_D = s_E`.

* G2 `MvWEquiv.isConnectedSkew_iff`: `≈` preserves being a connected skew diagram, and the
  composite of a legal marked inner with a connected outer is connected skew
  (`isConnectedSkew_compose`).
* G3 `cellSchur_compose_of_cellSchur_eq`: composition with a legal marked inner preserves
  Schur equality of connected outers (Olson–Harris, Thm. 5.3.9, proved as
  `SkewGluing.olsonHarrisComposition`).
* G4 `cellSchur_reverse`, `cellSchur_reverse_of_cellSchur_eq`: reversal of the inner factor
  preserves the Schur function (Olson–Harris, Thm. 5.3.10).
* G5 `cellSchur_rotate_invariant`, `cellSchur_translate_invariant`: rotation and translation
  invariance.
* (A) `MvWEquiv.cellSchur_eq`: `D ≈ E → s_D = s_E`, unconditionally.

Sorry-free.
-/

namespace SkewAreaInduction

open SkewGluing

/-! ### G2: connectivity -/

/-- **G1/G2 for composition.**  The composite of a legal marked inner with a connected outer is a
connected skew diagram. -/
theorem isConnectedSkew_compose {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) : IsConnectedSkew (ω.compose D) :=
  hω.isConnectedSkew_compose hD

/-- **G2 (Connectivity preservation).**  Elementary equivalence preserves being a connected skew
diagram. -/
theorem MvWEquiv.isConnectedSkew_iff {F G : Diagram} (h : MvWEquiv F G) :
    IsConnectedSkew F ↔ IsConnectedSkew G := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | translate t F => exact (isConnectedSkew_translate_iff t).symm
  | rotate F => exact isConnectedSkew_rotate_iff.symm
  | compose hω hD hD' _ _ =>
    exact iff_of_true (isConnectedSkew_compose hω hD) (isConnectedSkew_compose hω hD')
  | reverse hω hD =>
    exact iff_of_true (isConnectedSkew_compose hω hD)
      (isConnectedSkew_compose (MarkedInner.isLegal_rotate hω) hD)

/-! ### G3–G5: the Schur function -/

/-- **G3 (Composition soundness).**  For a legal marked inner `ω` and connected outers `D`, `D'`
with `s_D = s_{D'}`, the composites have the same Schur function: `s_{D ∘_ω E} = s_{D' ∘_ω E}`
(Olson–Harris, Thm. 5.3.9). -/
theorem cellSchur_compose_of_cellSchur_eq {ω : MarkedInner} (hω : ω.IsLegal) {D D' : Diagram}
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') (h : cellSchur D = cellSchur D') :
    cellSchur (ω.compose D) = cellSchur (ω.compose D') :=
  cellSchur_compose_eq hω hD hD' h

/-- **G4 (Reversal soundness), with a change of outer.**  For a legal marked inner `ω` and
connected outers `D`, `D'` with `s_D = s_{D'}`, `s_{D ∘_ω E} = s_{D' ∘_{ω*} E*}` (Olson–Harris,
Thm. 5.3.10). -/
theorem cellSchur_reverse_of_cellSchur_eq {ω : MarkedInner} (hω : ω.IsLegal) {D D' : Diagram}
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') (h : cellSchur D = cellSchur D') :
    cellSchur (ω.compose D) = cellSchur (ω.rotate.compose D') :=
  cellSchur_compose_eq_rotate_compose hω hD hD' h

/-- **G4 (Reversal soundness).**  Reversing the inner factor of a legal composition, with the
mark transported, preserves the Schur function: `s_{D ∘_ω E} = s_{D ∘_{ω*} E*}`. -/
theorem cellSchur_reverse {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) : cellSchur (ω.compose D) = cellSchur (ω.rotate.compose D) :=
  cellSchur_reverse_of_cellSchur_eq hω hD hD rfl

/-- **G5 (Rotation invariance).**  `s_{F*} = s_F`. -/
theorem cellSchur_rotate_invariant (F : Diagram) : cellSchur (SkewGluing.rotate F) = cellSchur F :=
  SkewGluing.cellSchur_rotate F

/-- **Translation invariance.**  `s_{F + t} = s_F`. -/
theorem cellSchur_translate_invariant (t : ℤ × ℤ) (F : Diagram) :
    cellSchur (SkewGluing.translate t F) = cellSchur F :=
  SkewGluing.cellSchur_translate t F

/-! ### (A) Soundness -/

/-- **(A) Soundness.**  Elementarily equivalent diagrams have the same skew Schur function:
`D ≈ E → s_D = s_E`.  No hypothesis on `D`, `E`: the composition moves carry the
connectedness of their outers themselves. -/
theorem MvWEquiv.cellSchur_eq {F G : Diagram} (h : MvWEquiv F G) : cellSchur F = cellSchur G := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | translate t F => exact (cellSchur_translate_invariant t F).symm
  | rotate F => exact (cellSchur_rotate_invariant F).symm
  | compose hω hD hD' _ ih => exact cellSchur_compose_of_cellSchur_eq hω hD hD' ih
  | reverse hω hD => exact cellSchur_reverse hω hD

end SkewAreaInduction
