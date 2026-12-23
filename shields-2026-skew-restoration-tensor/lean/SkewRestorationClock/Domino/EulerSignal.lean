/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/EulerSignal.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.EulerPadded

/-!
# Weight of the strip signals

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): the coordinates of the strip signals are homogeneous of the
weight of their position, shifted by the weight of the seat.

For a derivation `D` with `D M = N M - M N` (`N = diag d`) and a padded inverse `L` of `M`, the
input-seat signal `û = e_s - L M e_s` and the output-seat signal `û = L e_r` satisfy
`D û = N û - d_s û` and `D û = N û - d_r û` coordinatewise.  At position `0` with `d_0 = 0`:
`D û_0 = -d_s û_0` (`weight_in`, `weight_out`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators Finset Matrix

variable {p : ℕ}

theorem vecD_single (D : SkewRestorationClock.Ribbon.DerOn LambdaField) (s : Fin p) :
    (fun i => D ((Pi.single s (1 : LambdaField) : Fin p → LambdaField) i)) = 0 := by
  funext i
  by_cases h : i = s
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem diagonal_mulVec_single (d : Fin p → LambdaField) (s : Fin p) :
    diagonal d *ᵥ (Pi.single s (1 : LambdaField) : Fin p → LambdaField) = d s • Pi.single s 1 := by
  funext i
  by_cases h : i = s
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem vecD_inSignal (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    {M L : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (h : IsPaddedInverse M L C I) (d : Fin p → LambdaField)
    (hM : matD D M = diagonal d * M - M * diagonal d) (s : Fin p) :
    (fun i => D ((Pi.single s 1 - L *ᵥ (M *ᵥ Pi.single s 1) : Fin p → LambdaField) i)) =
      diagonal d *ᵥ (Pi.single s 1 - L *ᵥ (M *ᵥ Pi.single s 1)) -
        d s • (Pi.single s 1 - L *ᵥ (M *ᵥ Pi.single s 1)) := by
  have hL := matD_paddedInverse_diag D h d hM
  have h1 := matD_mulVec D M (Pi.single s (1 : LambdaField))
  have h2 := matD_mulVec D L (M *ᵥ Pi.single s (1 : LambdaField))
  rw [vecD_single, hM] at h1
  rw [h1, hL] at h2
  have e1 : (fun i => D ((Pi.single s 1 - L *ᵥ (M *ᵥ Pi.single s 1) : Fin p → LambdaField) i)) =
      (fun i => D ((Pi.single s (1 : LambdaField) : Fin p → LambdaField) i)) -
        fun i => D ((L *ᵥ (M *ᵥ Pi.single s 1)) i) := by
    funext i; simp only [Pi.sub_apply, map_sub]
  rw [e1, vecD_single, h2]
  have A1 : (diagonal d * L - L * diagonal d) *ᵥ (M *ᵥ Pi.single s (1 : LambdaField)) +
      L *ᵥ ((diagonal d * M - M * diagonal d) *ᵥ Pi.single s (1 : LambdaField) + M *ᵥ 0) =
      (diagonal d * (L * M) - L * M * diagonal d) *ᵥ Pi.single s (1 : LambdaField) := by
    rw [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.add_mulVec]
    congr 1
    noncomm_ring
  have b1 : (diagonal d * (L * M)) *ᵥ (Pi.single s (1 : LambdaField) : Fin p → LambdaField) =
      diagonal d *ᵥ (L *ᵥ (M *ᵥ Pi.single s (1 : LambdaField))) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have b2 : (L * M * diagonal d) *ᵥ (Pi.single s (1 : LambdaField) : Fin p → LambdaField) =
      d s • (L *ᵥ (M *ᵥ Pi.single s (1 : LambdaField))) := by
    rw [← Matrix.mulVec_mulVec, diagonal_mulVec_single, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec]
  rw [A1, Matrix.sub_mulVec, b1, b2, Matrix.mulVec_sub, diagonal_mulVec_single, smul_sub]
  abel

theorem vecD_outSignal (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    {M L : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (h : IsPaddedInverse M L C I) (d : Fin p → LambdaField)
    (hM : matD D M = diagonal d * M - M * diagonal d) (r : Fin p) :
    (fun i => D ((L *ᵥ Pi.single r 1 : Fin p → LambdaField) i)) =
      diagonal d *ᵥ (L *ᵥ Pi.single r 1) - d r • (L *ᵥ Pi.single r 1) := by
  have hL := matD_paddedInverse_diag D h d hM
  have h1 := matD_mulVec D L (Pi.single r (1 : LambdaField))
  rw [vecD_single, hL, Matrix.mulVec_zero, add_zero] at h1
  rw [h1, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [← Matrix.mulVec_mulVec, diagonal_mulVec_single, Matrix.mulVec_smul]

theorem diagonal_mulVec_apply (d : Fin p → LambdaField) (y : Fin p → LambdaField) (i : Fin p) :
    (diagonal d *ᵥ y) i = d i * y i := by
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

/-- **Weight of the input-seat signal at position `0`.** -/
theorem weight_in (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    {M L : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (h : IsPaddedInverse M L C I) (d : Fin p → LambdaField)
    (hM : matD D M = diagonal d * M - M * diagonal d) (s j₀ : Fin p) (hd : d j₀ = 0) :
    D ((Pi.single s 1 - L *ᵥ (M *ᵥ Pi.single s 1) : Fin p → LambdaField) j₀) =
      -(d s * (Pi.single s 1 - L *ᵥ (M *ᵥ Pi.single s 1) : Fin p → LambdaField) j₀) := by
  have := congrFun (vecD_inSignal D h d hM s) j₀
  rw [this, Pi.sub_apply, diagonal_mulVec_apply, hd, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Weight of the output-seat signal at position `0`.** -/
theorem weight_out (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    {M L : Matrix (Fin p) (Fin p) LambdaField} {C I : Finset (Fin p)}
    (h : IsPaddedInverse M L C I) (d : Fin p → LambdaField)
    (hM : matD D M = diagonal d * M - M * diagonal d) (r j₀ : Fin p) (hd : d j₀ = 0) :
    D ((L *ᵥ Pi.single r 1 : Fin p → LambdaField) j₀) =
      -(d r * (L *ᵥ Pi.single r 1 : Fin p → LambdaField) j₀) := by
  have := congrFun (vecD_outSignal D h d hM r) j₀
  rw [this, Pi.sub_apply, diagonal_mulVec_apply, hd, Pi.smul_apply, smul_eq_mul]
  ring

end SkewRestorationClock.Domino
