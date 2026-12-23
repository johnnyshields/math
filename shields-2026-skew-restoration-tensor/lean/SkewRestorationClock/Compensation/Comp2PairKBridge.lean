/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairKBridge.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2SpanningCorner
import SkewRestorationClock.Compensation.Comp2NativePairTensor

/-!
# `lem:native-pair`: the residue in the normalization with both exterior gauges

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "The paired sum of the two-sided matrices on the free pair agrees with
the corresponding native sum off \((0,w)\)."

The two-sided matrix of `Comp2HeadTwoSided` carries the gauge `U^σ` of its own reading on both
sides, `twoSided w U L = M_{1/U} L M_U`.  The matrix of the paper is `K^σ = P^σ M_{1/W} =
M_{1/U^σ} L^σ M_{1/U^{-σ}}` with `W = H U^+ U^-`, hence

  `K^σ = twoSided^σ * M_{1/G}`,   `G = U^+ U^-`,

with the one `G` common to both readings.  A right factor `M_c` carries the residue tensor
`coframeTensor w u v` to `coframeTensor w u (v c)` (`coframeTensor_mul_toeplitz`), so the residue of
`twoSided` at a pole is `coframeTensor w u (v_K ρ(G))` when that of `K` is `coframeTensor w u v_K`.
The native residue `e e_w^t` (`coframeTensor w 1 1`) is a statement about `K`: for a head whose pole
value `ρ(G)` is not one, the residue of `twoSided` is not `e e_w^t`, although that of `K` is.

* `coframeTensor_mul_toeplitz`: `coframeTensor w u v * M_c = coframeTensor w u (v c)`.
* `hasClearedLiveMatrix_mul_right`: a right factor that is the image of a polynomial matrix carries
  a cleared residue to the cleared residue times the specialization of that matrix.
* `map_powerSeriesToeplitz`: a ring homomorphism of coefficients maps `M_c` to `M_{map c}`.
* `cleared_tensor_mul_right`: the case of a residue tensor and a series factor `c` over the
  polynomial ring: the residue of `Q * M_c` is `coframeTensor w u (v ρ(c))`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction

section Tensor

variable {R : Type*} [CommRing R] {w : ℕ}

/-- **A right Toeplitz factor multiplies the row series of a residue tensor.** -/
theorem coframeTensor_mul_toeplitz (u v c : PowerSeries R) :
    coframeTensor w u v * powerSeriesToeplitz w c = coframeTensor w u (v * c) := by
  have h := power_series_toeplitz_mul_coframe_tensor w 1 u v c
  rwa [map_one, Matrix.one_mul, one_mul] at h

end Tensor

section Cleared

variable {L K : Type*} [Field L] [Field K] {w : ℕ}

/-- **A right factor from a polynomial matrix.** -/
theorem hasClearedLiveMatrix_mul_right (e : L[X] →+* K) (α : L)
    {Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {V : Matrix (Fin (w + 1)) (Fin (w + 1)) L}
    (h : HasClearedLiveMatrix e α Q V) (P : Matrix (Fin (w + 1)) (Fin (w + 1)) L[X]) :
    HasClearedLiveMatrix e α (Q * P.map e) (V * P.map (evalRingHom α)) := by
  obtain ⟨N, d, hd, he, hρ⟩ := h
  refine ⟨N * P, d, hd, ?_, ?_⟩
  · rw [Matrix.map_mul, he, Matrix.smul_mul, Matrix.smul_mul]
  · rw [Matrix.map_mul, hρ, Matrix.smul_mul]

theorem map_powerSeriesToeplitz {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (c : PowerSeries A) :
    (powerSeriesToeplitz w c).map f = powerSeriesToeplitz w (PowerSeries.map f c) := by
  ext i j
  by_cases h : (j : ℕ) ≤ i
  · change f (Shields.toeplitzLower (fun n => PowerSeries.coeff n c) (w + 1) i j) =
      Shields.toeplitzLower (fun n => PowerSeries.coeff n (PowerSeries.map f c)) (w + 1) i j
    simp [Shields.toeplitzLower_apply, h]
  · change f (Shields.toeplitzLower (fun n => PowerSeries.coeff n c) (w + 1) i j) =
      Shields.toeplitzLower (fun n => PowerSeries.coeff n (PowerSeries.map f c)) (w + 1) i j
    simp [Shields.toeplitzLower_apply, h]

/-- **The residue tensor under a series factor on the right.**  `c` is a series over the polynomial
ring; its image in `K` is the matrix factor, its value at the pole the new row factor. -/
theorem cleared_tensor_mul_right (e : L[X] →+* K) (α : L)
    {Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {u v : PowerSeries L}
    (h : HasClearedLiveMatrix e α Q (-coframeTensor w u v)) (c : PowerSeries L[X]) :
    HasClearedLiveMatrix e α (Q * (powerSeriesToeplitz w c).map e)
      (-coframeTensor w u (v * PowerSeries.map (evalRingHom α) c)) := by
  have := hasClearedLiveMatrix_mul_right e α h (powerSeriesToeplitz w c)
  rwa [map_powerSeriesToeplitz (evalRingHom α), Matrix.neg_mul, coframeTensor_mul_toeplitz] at this

end Cleared

end SkewRestorationClock.Compensation
