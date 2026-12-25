/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PairedShifts.lean (cited tensor)
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Paired shift polarization

Formalizes the algebraic passage from the paired compensated motions to `eq:mixed` in
`shields-2026-skew-restoration-tensor.tex`, «Paired derivatives of a two-copy diagram»
(`sec:domino`, `lem:paired-shifts`). This step uses the common pair sum and the common
paired response, before taking coefficients or selecting the physical horizon.
-/

namespace SkewRestorationTensor

variable {K A : Type*} [CommSemiring K] [CommRing A] [Algebra K A]

/-- The compensated motion on input `f`, applied at the column `g`. -/
def compensatedResponse (C turn : A →ₗ[K] A) (f g : A) : A :=
  C f * C g + C (g * turn f) - C (f * C g)

/-- The polarized difference between two paired responses is the mixed tensor identity. -/
theorem mixed_shift_of_paired_response {C C' D D' : A →ₗ[K] A} (f g : A)
    (hSum : C + C' = D + D')
    (hResponse : compensatedResponse C C' f g + compensatedResponse C' C f g =
      compensatedResponse D D' f g + compensatedResponse D' D f g) :
    let Z := C - D
    let B := C - D'
    Z f * B g + Z g * B f = Z (f * B g + g * B f) + B (f * Z g + g * Z f) := by
  let S := C + C'
  have hC' : C' = S - C := (add_sub_cancel_left C C').symm
  have hD' : D' = S - D := by
    rw [show S = D + D' from hSum, add_sub_cancel_left]
  rw [hC', hD'] at hResponse
  rw [hD']
  simp only [compensatedResponse, LinearMap.sub_apply, mul_sub, sub_mul, map_sub, map_add]
    at hResponse ⊢
  linear_combination hResponse

section Midpoint

variable {R : Type*} [Ring R]

/-- The compensated operator motion at a pulse with fixed multiplication operator `T`.
`pulse` maps an operator to multiplication by its response to the pulse. -/
def compensatedMotion (pulse : R →+ R) (T C turn : R) : R :=
  pulse C * C + C * pulse turn - C * T * C

/-- Average the two orders of the common paired motion to obtain `eq:midpoint`. -/
theorem midpoint_motion_of_paired_motion (pulse : R →+ R) (T C C' D D' S : R)
    (hS : C + C' = S + S) (hSum : D + D' = S + S)
    (hMotion : compensatedMotion pulse T C C' + compensatedMotion pulse T C' C =
      compensatedMotion pulse T D D' + compensatedMotion pulse T D' D)
    (hTwo : Function.Injective fun x : R => x + x) :
    let Z := C - D
    compensatedMotion pulse T C C' - compensatedMotion pulse T D D' =
      pulse Z * S + pulse S * Z + Z * pulse S - S * pulse Z - Z * T * S - S * T * Z := by
  apply hTwo
  have hb : compensatedMotion pulse T C C' - compensatedMotion pulse T D D' =
      compensatedMotion pulse T D' D - compensatedMotion pulse T C' C := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm] using hMotion
  dsimp only
  nth_rewrite 2 [hb]
  have hc : C' = S + S - C := by rw [← hS, add_sub_cancel_left]
  have hd : D' = S + S - D := by rw [← hSum, add_sub_cancel_left]
  rw [hc, hd]
  simp only [compensatedMotion, map_add, map_sub]
  noncomm_ring

end Midpoint

end SkewRestorationTensor
