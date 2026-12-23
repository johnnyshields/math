/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralActualDiagonals

/-!
# Same-index R4 on the four original central boards

The four local gauges are the actual restrictions of their respective
whole coframes. The comparison keeps the same fixed unit at offset zero.
-/

open scoped Matrix

namespace SkewRestorationClock

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- The series gauge of an original central board is its own whole gauge,
restricted to this window. The centralized board does not create it. -/
theorem CentralReadingBoard.diagonal_series_gauge {D : Diagram} {n a d : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hw : a + (d + 1) ≤ n + 1)
    (B : CentralReadingBoard hTop hw) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 hTop
    C.normalized.submatrix (strideWindow hw) (strideWindow hw) =
      normalizedInverse (capSeriesGauge d (gridCoframeUnit C)) B.board.physicalInverse := by
  let C := wholePhysicalCoframeCap (cellProfile D).2 hTop
  have hG : (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).IsLowerTriangular := by
    intro i j hij
    change Shields.toeplitzLower C.coefficients (n + 1) i j = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt (show i.val < j.val from hij))]
  have he : C.normalized.submatrix (strideWindow hw) (strideWindow hw) =
      normalizedInverse (regularWindowGauge hw C.gauge hG) B.board.physicalInverse :=
    B.diagonal
  rw [grid_window_gauge] at he
  exact he

/-- The original same-index sum identifies the two self traces. Each local
inverse is the actual entire retained flag square, not a padded rank proxy. -/
theorem original_four_read_central_self_trace {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H) {n a d : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : a + (d + 1) ≤ n + 1)
    (F₀ : CentralReadingBoard hFT hw) (F₁ : CentralReadingBoard hFrT hw)
    (H₀ : CentralReadingBoard hHT hw) (H₁ : CentralReadingBoard hHrT hw) (q : Fin (d + 1)) :
    let win (C : PhysicalCoframeCap n) :=
      C.normalized.submatrix (strideWindow hw) (strideWindow hw)
    let T := ordinaryStrideShift CohField (d + 1) q.val
    let f₀ := win (wholePhysicalCoframeCap (cellProfile F).2 hFT)
    let f₁ := win (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT)
    let h₀ := win (wholePhysicalCoframeCap (cellProfile H).2 hHT)
    let h₁ := win (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT)
    tracePair T T h₀ h₀ + tracePair T T h₁ h₁ = tracePair T T f₀ f₀ + tracePair T T f₁ f₁ := by
  let f₀ := gridCoframeUnit (wholePhysicalCoframeCap (cellProfile F).2 hFT)
  let f₁ := gridCoframeUnit (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT)
  let h₀ := gridCoframeUnit (wholePhysicalCoframeCap (cellProfile H).2 hHT)
  let h₁ := gridCoframeUnit (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT)
  have hp := original_head_diagonal_pair hF hH hwhole hw hFT hFrT hHT hHrT
  have hf₀ := CentralReadingBoard.diagonal_series_gauge hFT hw F₀
  have hf₁ := CentralReadingBoard.diagonal_series_gauge hFrT hw F₁
  have hh₀ := CentralReadingBoard.diagonal_series_gauge hHT hw H₀
  have hh₁ := CentralReadingBoard.diagonal_series_gauge hHrT hw H₁
  dsimp only at hp hf₀ hf₁ hh₀ hh₁ ⊢
  rw [hf₀, hf₁, hh₀, hh₁] at hp ⊢
  exact central_actual_self_trace H₀.board H₁.board F₀.board F₁.board h₀ h₁ f₀ f₁ q hp

end SkewRestorationClock
