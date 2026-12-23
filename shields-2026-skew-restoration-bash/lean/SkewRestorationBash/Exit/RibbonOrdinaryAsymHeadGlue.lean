/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymHeadResidues
import SkewRestorationBash.LiveCapAssembly

/-!
# The head product from the dichotomy and the export

The cleared residue of a head is unique, so the dichotomy's factors and the export's factors
`(gres⁻¹ * Rs, q)` describe the same tensor, and the export's product identity gives
`trunc (u * v) = trunc S`.
-/

open scoped Polynomial

namespace SkewRestorationBash

variable {L K : Type*} [Field L] [Field K] [CharZero L] {w : ℕ}

/-- The constant coefficient of `g⁻¹ * Rs` is one when those of `g` and `Rs` are. -/
theorem constantCoeff_inv_mul {g : (PowerSeries L)ˣ} {Rs : PowerSeries L}
    (hg : PowerSeries.constantCoeff (g : PowerSeries L) = 1)
    (hR : PowerSeries.constantCoeff Rs = 1) :
    PowerSeries.constantCoeff ((↑g⁻¹ : PowerSeries L) * Rs) = 1 := by
  have h : PowerSeries.constantCoeff (↑g⁻¹ : PowerSeries L) = 1 := by
    have := congrArg PowerSeries.constantCoeff (Units.inv_mul g)
    rw [map_mul, hg, mul_one, map_one] at this
    exact this
  rw [map_mul, h, hR, one_mul]

/-- The head's product through degree `w` is `S`, from the dichotomy and the export. -/
theorem hprod_of_cleared (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (Q : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (g : (PowerSeries L)ˣ) (Rs q u v S : PowerSeries L)
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1)
    (hRg : PowerSeries.constantCoeff ((↑g⁻¹ : PowerSeries L) * Rs) = 1)
    (hq : PowerSeries.constantCoeff q = 1)
    (hV : HasClearedLiveMatrix e α Q (-coframeTensor w u v))
    (hX : HasClearedLiveMatrix e α Q (-coframeTensor w ((↑g⁻¹ : PowerSeries L) * Rs) q))
    (hS : PowerSeries.trunc (w + 1) (Rs * (q * (↑g⁻¹ : PowerSeries L))) =
      PowerSeries.trunc (w + 1) S) :
    PowerSeries.trunc (w + 1) (u * v) = PowerSeries.trunc (w + 1) S :=
  hprod_of_export g Rs q u v S hu hv hRg hq
    (neg_injective (cleared_live_matrix_unique e he α hV hX)) hS

end SkewRestorationBash
