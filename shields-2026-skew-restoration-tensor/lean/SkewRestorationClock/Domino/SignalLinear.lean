/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignalLinear.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.StripSquare

/-!
# Heat inversion carries the signal of one padded inverse to the signal of the complementary one

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "restoring both initial units and using the unique proper solve
gives, through `p - 1`, `ũ(𝓗) = v(𝓗⁻¹)`", at `t = 0`.

Let `L₀` be a padded inverse of `M₀` on `(C, I)` and `L₁` one on `(Iᶜ, Cᶜ)`, and let `ι` be a ring
endomorphism with `M₀ · ι(M₀) = 1`.  For an input-seat signal `w = e_s - L₀ M₀ e_s` (`s ∉ C`), the
vector `ι(M₀ w)` is the output-seat signal `L₁ e_s` (`signal_in_out`).  For an output-seat signal
`w = L₀ e_r` (`r ∈ I`), `ι(M₀ w)` is the input-seat signal `e_r - L₁ M₀ e_r` (`signal_out_in`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix Finset

variable {p : ℕ} {K : Type*} [Field K]

theorem mulVec_M_L {M L : Matrix (Fin p) (Fin p) K} {C I : Finset (Fin p)}
    (h : IsPaddedInverse M L C I) (y : Fin p → K) {i : Fin p} (hi : i ∈ I) :
    (M *ᵥ (L *ᵥ y)) i = y i := by
  classical
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · rw [h.mul_apply_right, h.right i hi i hi, if_pos rfl, one_mul]
  · intro i' _ hi'
    by_cases hI : i' ∈ I
    · rw [h.mul_apply_right, h.right i hi i' hI, if_neg (Ne.symm hi'), zero_mul]
    · rw [h.mul_apply_right,
        Finset.sum_eq_zero fun c _ => by rw [h.col_eq_zero c i' hI, mul_zero], zero_mul]
  · simp

theorem mulVec_L_apply_of_notMem {M L : Matrix (Fin p) (Fin p) K} {C I : Finset (Fin p)}
    (h : IsPaddedInverse M L C I) (y : Fin p → K) {i : Fin p} (hi : i ∉ C) :
    (L *ᵥ y) i = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun j _ => by rw [h.row_eq_zero i hi j, zero_mul]

theorem mulVec_L_congr {M L : Matrix (Fin p) (Fin p) K} {C I : Finset (Fin p)}
    (h : IsPaddedInverse M L C I) {x y : Fin p → K} (hxy : ∀ i ∈ I, x i = y i) :
    L *ᵥ x = L *ᵥ y := by
  funext c
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · rw [hxy i hi]
  · rw [h.col_eq_zero c i hi, zero_mul, zero_mul]

theorem map_mulVec_eq {M : Matrix (Fin p) (Fin p) K} (ι : K →+* K) (hι : M * M.map ι = 1)
    (w : Fin p → K) :
    M *ᵥ (fun i => ι ((M *ᵥ w) i)) = fun i => ι (w i) := by
  have h1 : (fun i => ι ((M *ᵥ w) i)) = M.map ι *ᵥ (fun i => ι (w i)) := by
    funext i; exact RingHom.map_mulVec ι M w i
  rw [h1, Matrix.mulVec_mulVec, hι, Matrix.one_mulVec]

theorem signal_in_out {M0 L0 L1 : Matrix (Fin p) (Fin p) K} {C I C' I' : Finset (Fin p)}
    (ι : K →+* K) (h0 : IsPaddedInverse M0 L0 C I) (h1 : IsPaddedInverse M0 L1 C' I')
    (hC : ∀ x, x ∈ C' ↔ x ∉ I) (hI : ∀ x, x ∈ I' ↔ x ∉ C) (hι : M0 * M0.map ι = 1)
    {s : Fin p} (hs : s ∉ C) :
    (fun i => ι ((M0 *ᵥ (Pi.single s 1 - L0 *ᵥ (M0 *ᵥ Pi.single s 1))) i)) =
      L1 *ᵥ Pi.single s 1 := by
  classical
  set w : Fin p → K := Pi.single s 1 - L0 *ᵥ (M0 *ᵥ Pi.single s 1) with hw
  set z : Fin p → K := fun i => ι ((M0 *ᵥ w) i) with hz
  have hv : ∀ i ∈ I, (M0 *ᵥ w) i = 0 := fun i hi => by
    rw [hw, Matrix.mulVec_sub, Pi.sub_apply, mulVec_M_L h0 _ hi, sub_self]
  have hzC : ∀ c, c ∉ C' → z c = 0 := fun c hc => by
    have : c ∈ I := by_contra fun h => hc ((hC c).mpr h)
    simp [hz, hv c this]
  have hLM := LM_mulVec h1 hzC
  rw [map_mulVec_eq ι hι w] at hLM
  rw [← hLM]
  refine mulVec_L_congr h1 fun i hi => ?_
  have hiC : i ∉ C := (hI i).mp hi
  rw [hw, Pi.sub_apply, mulVec_L_apply_of_notMem h0 _ hiC, sub_zero]
  by_cases his : i = s
  · subst his; simp
  · simp [Pi.single_eq_of_ne his]

theorem signal_out_in {M0 L0 L1 : Matrix (Fin p) (Fin p) K} {C I C' I' : Finset (Fin p)}
    (ι : K →+* K) (h0 : IsPaddedInverse M0 L0 C I) (h1 : IsPaddedInverse M0 L1 C' I')
    (hC : ∀ x, x ∈ C' ↔ x ∉ I) (hI : ∀ x, x ∈ I' ↔ x ∉ C) (hι : M0 * M0.map ι = 1)
    {r : Fin p} (hr : r ∈ I) :
    (fun i => ι ((M0 *ᵥ (L0 *ᵥ Pi.single r 1)) i)) =
      Pi.single r 1 - L1 *ᵥ (M0 *ᵥ Pi.single r 1) := by
  classical
  set w : Fin p → K := L0 *ᵥ Pi.single r 1 with hw
  set z : Fin p → K := fun i => ι ((M0 *ᵥ w) i) with hz
  have hzI : ∀ i ∈ I, z i = (Pi.single r 1 : Fin p → K) i := fun i hi => by
    rw [hz]; simp only
    rw [hw, mulVec_M_L h0 _ hi]
    by_cases hir : i = r
    · subst hir; simp
    · simp [Pi.single_eq_of_ne hir]
  set y : Fin p → K := z - Pi.single r 1 with hy
  have hyC : ∀ c, c ∉ C' → y c = 0 := fun c hc => by
    have : c ∈ I := by_contra fun h => hc ((hC c).mpr h)
    rw [hy, Pi.sub_apply, hzI c this, sub_self]
  have hLM := LM_mulVec h1 hyC
  have hMy : M0 *ᵥ y = (fun i => ι (w i)) - M0 *ᵥ Pi.single r 1 := by
    rw [hy, Matrix.mulVec_sub, hz, map_mulVec_eq ι hι w]
  rw [hMy] at hLM
  have hcongr : L1 *ᵥ ((fun i => ι (w i)) - M0 *ᵥ Pi.single r 1) =
      L1 *ᵥ (-(M0 *ᵥ Pi.single r 1)) := by
    refine mulVec_L_congr h1 fun i hi => ?_
    have hiC : i ∉ C := (hI i).mp hi
    have h3 : w i = 0 := mulVec_L_apply_of_notMem h0 _ hiC
    simp [h3]
  rw [hcongr, Matrix.mulVec_neg] at hLM
  have : z = Pi.single r 1 + y := by rw [hy]; abel
  rw [this, ← hLM]; abel

end SkewRestorationClock.Domino
