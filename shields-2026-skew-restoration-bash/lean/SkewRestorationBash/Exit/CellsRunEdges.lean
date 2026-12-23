/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEdgeTd
import SkewRestorationBash.Exit.CellsSameExact
import SkewRestorationBash.Exit.CellsRunAssembly

/-!
# The interior-edge and same-index equations along a run

For the nodes `X_j = headWin H (ℓ + j) - headWin F (ℓ + j)` of a run whose source windows are the
native zero models, `cells_edge_exact` at the grid `t = ℓ + j` is the adjacent equation between
`X_j` and `X_{j+1}`, and `cells_same_exact` at the grid `ℓ + j` is the same-index equation at `X_j`.
These are the `hint` and `hsame` inputs of `run_upper_zero_of_ingredients`, one tangent at a time.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The interior adjacent equation of a run.** -/
theorem run_edge_riccati {F H : Diagram} {n p w ℓ S : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (hs : 1 * p + 0 + (w + 1) ≤ n + 1)
    (d : ℕ) (hd : d < w + 1) (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField)
    (hρd : ρ ⟨d, hd⟩ ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N.zeroModel - O.zeroModel) i j ∈ centralOtherRaws S)
    (hcal : ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd ρ) i) < 1)
    (hΔ : ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ tdVec w d hd ρ) i) < 1)
    (j : ℕ)
    (htw : (ℓ + j) * p + 0 + (w + 1) ≤ n + 1) (hm : (ℓ + (j + 1)) * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({1 * p, (ℓ + j) * p, (1 + (ℓ + j)) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({1 * p, (ℓ + j) * p, (1 + (ℓ + j)) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({1 * p, (ℓ + j) * p, (1 + (ℓ + j)) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({1 * p, (ℓ + j) * p, (1 + (ℓ + j)) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore (rotate F) c)
    (hXm : ∀ a b, (headWin hHT p w (ℓ + (j + 1)) - headWin hFT p w (ℓ + (j + 1))) a b ∈
      centralOtherRaws S)
    (hXt : ∀ a b, (headWin hHT p w (ℓ + j) - headWin hFT p w (ℓ + j)) a b ∈ centralOtherRaws S)
    (hFt : headWin hFT p w (ℓ + j) = N.zeroModel) (hFrt : headWin hFrT p w (ℓ + j) = O.zeroModel)
    (hFm : headWin hFT p w (ℓ + (j + 1)) = N.zeroModel)
    (hFrm : headWin hFrT p w (ℓ + (j + 1)) = O.zeroModel) :
    pairedRiccati
      ((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N.zeroModel - O.zeroModel) +
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ))
      ((N.zeroModel - O.zeroModel) *
          (ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) -
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ))
      (ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w)
      (headWin hHT p w (ℓ + (j + 1)) - headWin hFT p w (ℓ + (j + 1)))
      (headWin hHT p w (ℓ + j) - headWin hFT p w (ℓ + j)) = 0 := by
  have e : 1 + (ℓ + j) = ℓ + (j + 1) := by omega
  have := cells_edge_exact (t := ℓ + j) hF hH hwhole hFT hFrT hHT hHrT hp hs htw
    (by rw [e]; exact hm) cH cHr cF cFr d hd N O ρ hρd (by rw [e]; exact hXm) hXt hD0K hFt hFrt
    (by rw [e]; exact hFm) (by rw [e]; exact hFrm) hcal hΔ
  simp only at this
  rw [e] at this
  exact this

/-- **The same-index equation at a node of a run.** -/
theorem run_same_riccati {F H : Diagram} {n p w g s : ℕ} (hn : 0 < n)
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
    pairedRiccati
      ((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N.zeroModel - O.zeroModel) +
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ))
      ((N.zeroModel - O.zeroModel) *
          (ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) -
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ))
      (ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w)
      (headWin hHT p w g - headWin hFT p w g) (headWin hHT p w g - headWin hFT p w g) = 0 :=
  cells_same_exact hn hF hH hwhole hFT hFrT hHT hHrT hs hg cH cHr cF cFr hL0 hR0 hnc d hd N O ρ
    hFs hFrs hFg hFrg

end SkewRestorationBash
