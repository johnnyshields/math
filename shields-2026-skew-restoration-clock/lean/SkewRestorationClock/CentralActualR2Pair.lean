/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralAdjacentR2

/-!
# Paired R2 in the four actual directed diagrams

The original whole equality is differentiated before restricting the
adjacent window. Only the established regular matrices enter the residue.
-/

open scoped Matrix

namespace SkewRestorationClock

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- The original paired whole identity on four actual directed diagrams,
not on a separate chosen beta representative of either reflected diagram. -/
theorem original_four_read_normalized_sum {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H) {n : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized +
        (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized =
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized +
        (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized := by
  let h : 0 + (n + 1) ≤ n + 1 := by simp
  have hEq := original_head_diagonal_pair hF hH hwhole h hFT hFrT hHT hHrT
  have hid : strideWindow h = (id : Fin (n + 1) → Fin (n + 1)) := by
    funext i
    apply Fin.ext
    exact Nat.zero_add i.val
  dsimp only at hEq
  simpa only [hid, Matrix.submatrix_id_id] using hEq

/-- The four original differentiated windows retain their pairing when
passing to the regular constant coefficient. Regularity is proved for each
matrix before this identity is used; no singular pole is set to zero. -/
theorem original_four_read_r2_constants {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H) {n a b d S : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (ha : a + d ≤ n + 1) (hb : b + d ≤ n + 1) (t : {i : Fin (n + 1) // i ≠ 0}) :
    let v := centralInfinity S
    let ρ := IsLocalRing.residue v.valuationSubring
    let Δ (C : PhysicalCoframeCap n) :=
      (matrixDerivative (rawLetterDerivation t.val.val) C.normalized).submatrix
        (strideWindow hb) (strideWindow ha)
    let F₀ := Δ (wholePhysicalCoframeCap (cellProfile F).2 hFT)
    let F₁ := Δ (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT)
    let H₀ := Δ (wholePhysicalCoframeCap (cellProfile H).2 hHT)
    let H₁ := Δ (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT)
    ∀ (rF₀ : ∀ i j, v (F₀ i j) ≤ 1) (rF₁ : ∀ i j, v (F₁ i j) ≤ 1)
      (rH₀ : ∀ i j, v (H₀ i j) ≤ 1) (rH₁ : ∀ i j, v (H₁ i j) ≤ 1),
      (regularMatrix v H₀ rH₀).map ρ + (regularMatrix v H₁ rH₁).map ρ =
        (regularMatrix v F₀ rF₀).map ρ + (regularMatrix v F₁ rF₁).map ρ := by
  intro v ρ Δ F₀ F₁ H₀ H₁ rF₀ rF₁ rH₀ rH₁
  have he := original_four_read_normalized_sum hF hH hwhole hFT hFrT hHT hHrT
  have hd := congrArg (matrixDerivativeAdd t.val.val) he
  simp only [map_add, matrix_derivative_add_apply] at hd
  have hp : H₀ + H₁ = F₀ + F₁ := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField =>
      A (strideWindow hb i) (strideWindow ha j)) hd
  exact central_regular_constant_preserves_pair v H₀ H₁ F₀ F₁ rH₀ rH₁ rF₀ rF₁ hp

end SkewRestorationClock
