/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEdgeTd
import SkewRestorationBash.Exit.CellsSameIndexZero

/-!
# The same-index equation of a run on the tangent

The same-index paired Riccati equation at a grid of a run, taken at the raws `d` and `w`, combines to the
tangent `t_d`.  At a native reference grid the source window difference is `D_0`, so the connection is
`Ω_0 = M_{D_0 t_d}` exactly and the equation is `R(X, X) = 0` with no decaying term.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem same_comb_algebra {w : ℕ} (X Db Ms Td Tw : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField) (d : ℕ) (hd : d < w + 1)
    (hEd : Db * Td * X + X * Td * Db + (2 : ℕ) • (X * Td * X) +
      (X * connMat (fun j => Ms j ⟨d, hd⟩) - connMat (fun j => Ms j ⟨d, hd⟩) * X) = 0)
    (hEw : Db * Tw * X + X * Tw * Db + (2 : ℕ) • (X * Tw * X) +
      (X * connMat (fun j => Ms j (Fin.last w)) - connMat (fun j => Ms j (Fin.last w)) * X) = 0) :
    Db * (Td - ρ ⟨d, hd⟩ • Tw) * X + X * (Td - ρ ⟨d, hd⟩ • Tw) * Db +
      (2 : ℕ) • (X * (Td - ρ ⟨d, hd⟩ • Tw) * X) +
      (X * connMat (Ms *ᵥ tdVec w d hd ρ) - connMat (Ms *ᵥ tdVec w d hd ρ) * X) = 0 := by
  have hcol (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
      M *ᵥ tdVec w d hd ρ = (fun j => M j ⟨d, hd⟩) - ρ ⟨d, hd⟩ • (fun j => M j (Fin.last w)) := by
    funext j
    simp only [tdVec, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      Matrix.mulVec_single_one, smul_eq_mul]
    rfl
  rw [hcol Ms, connMat_sub, connMat_smul]
  have h := congrArg₂ (fun a b => a - ρ ⟨d, hd⟩ • b) hEd hEw
  simp only [smul_zero, sub_zero] at h
  rw [← h]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add,
    nsmul_eq_mul, smul_comm (ρ ⟨d, hd⟩) ((2 : ℕ) : CohField)]
  abel

/-- **The same-index equation of a run.**  At a grid `g` of a run, with the source windows at `g` and at
a native reference grid `s` equal to the zero models, the paired equation `R(X, X) = 0` holds exactly,
`X = headWin H g - headWin F g`, with `Ω_0 = M_{D_0 t_d}` and `T = T_d - ρ_d T_w`. -/
theorem cells_same_exact {F H : Diagram} {n p w g s : ℕ} (hn : 0 < n)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hs : 0 * p + 0 + (w + 1) ≤ n + 1) (hg : g * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate F) c)
    (hL0 : headWin hHT p w 0 = headWin hFT p w 0)
    (hR0 : headWin hHrT p w 0 = headWin hFrT p w 0)
    (hnc : NativeContactAt hFT hFrT p w s)
    (d : ℕ) (hd : d < w + 1) (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField)
    (hFs : headWin hFT p w s = N.zeroModel) (hFrs : headWin hFrT p w s = O.zeroModel)
    (hFg : headWin hFT p w g = N.zeroModel) (hFrg : headWin hFrT p w g = O.zeroModel) :
    let T' := ordinaryStrideShift CohField (w + 1) d -
      ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w
    let D0 := N.zeroModel - O.zeroModel
    pairedRiccati (T' * D0 + connMat (D0 *ᵥ tdVec w d hd ρ))
      (D0 * T' - connMat (D0 *ᵥ tdVec w d hd ρ)) T'
      (headWin hHT p w g - headWin hFT p w g) (headWin hHT p w g - headWin hFT p w g) = 0 := by
  intro T' D0
  have h3 (a : Fin (w + 1)) := cells_same_index_native hn hF hH hwhole hFT hFrT hHT hHrT a hs hg
    cH cHr cF cFr hL0 hR0 hnc
  have hEd := h3 ⟨d, hd⟩
  have hEw := h3 (Fin.last w)
  dsimp only at hEd hEw
  rw [hFg, hFrg, hFs, hFrs] at hEd hEw
  have hcomb := same_comb_algebra (headWin hHT p w g - N.zeroModel) (N.zeroModel - O.zeroModel)
    (N.zeroModel - O.zeroModel) (ordinaryStrideShift CohField (w + 1) d)
    (ordinaryStrideShift CohField (w + 1) w) ρ d hd hEd hEw
  rw [hFg]
  unfold pairedRiccati
  refine Eq.trans ?_ hcomb
  simp only [T', D0, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

end SkewRestorationBash
