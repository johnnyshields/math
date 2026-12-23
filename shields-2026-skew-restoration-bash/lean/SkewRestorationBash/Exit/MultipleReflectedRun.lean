/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleHalfTurnReading
import SkewRestorationBash.MaximalPacketProjection

/-!
# The reflection hypothesis of a run from the node equation and the half-turn

`rs:regular-end-seed`: "By \cref{rs:native-pockets} every interior pair has the exact low identity
\(R_j=R_0-X_j\), where \(R_j\) is the actual reflected normalized block."  With `A₁ i` the forward
normalized block at node `i`, `A₂ i` the reflected one and `F₁`, `F₂` the references, this identity is
the node equation `A₁ i + A₂ i = F₁ + F₂` (`X_j = A₁ - F₁`, `R_j = A₂`, `R_0 = F₂`).

The reflected normalized window block of a board is the reversed transpose of the forward window
block at the mirrored window, conjugated by the window gauge of the reflected series
(`normalized_window_halfTurn`).  With the node equation at the first node and the references
palindromic, `hrefl` of `gap_run_returns_reflected` follows.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix

section Window

variable {N : ℕ} {K : Type*} [Field K]

/-- **The reflected normalized window block.**  Let `P` have cuts at `a` and `a + d`.  The reversed
transpose of `P` has cuts at the reflected positions, and its normalized window block at the
mirrored window, in any lower triangular gauge `Gr`, is the reversed transpose of the window block
of `P` conjugated by the window gauge `Cw` of `Gr`. -/
theorem normalized_window_halfTurn {a d : ℕ} (hw : a + d ≤ N + 1)
    (P : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
    (hA : HasPhysicalInverseCut P a) (hB : HasPhysicalInverseCut P (a + d))
    (Gr : (Matrix (Fin (N + 1)) (Fin (N + 1)) K)ˣ) (hGr : (↑Gr : Matrix (Fin (N + 1)) (Fin (N + 1)) K).IsLowerTriangular)
    (hw' : (N + 1 - (a + d)) + d ≤ N + 1) :
    (normalizedInverse Gr (P.transpose.submatrix Fin.rev Fin.rev)).submatrix (strideWindow hw')
        (strideWindow hw') =
      (↑(regularWindowGauge hw' Gr hGr)⁻¹ : Matrix (Fin d) (Fin d) K) *
        revConj (P.submatrix (strideWindow hw) (strideWindow hw)) *
        (↑(regularWindowGauge hw' Gr hGr) : Matrix (Fin d) (Fin d) K) := by
  have hcB := hasPhysicalInverseCut_halfTurn P (a + d) hw hB
  have hcA := hasPhysicalInverseCut_halfTurn P a (by omega) hA
  have e : N + 1 - (a + d) + d = N + 1 - a := by omega
  rw [← e] at hcA
  rw [normalized_regular_window hw' Gr _ hGr hcB hcA]
  unfold normalizedInverse
  congr 2
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, revConj_apply, strideWindow,
    Fin.val_rev]
  congr 2 <;> apply Fin.ext <;> simp only [Fin.val_rev] <;> have := i.isLt <;> have := j.isLt <;>
    omega

end Window

section Run

variable {d : ℕ} {K : Type*} [Field K]

/-- **`hrefl` from the node equation and the half-turn.**  Let the forward normalized window blocks
of a run be `G⁻¹ Pb i G`, the reflected ones `C⁻¹ (Pb (L - i))^* C`, the references
`G⁻¹ P G` and `C⁻¹ P^* C`, with `G`, `C` invertible and fixed by `revConj` (lower Toeplitz caps).
Then the node equation at the first node gives
`Ψ_{GC}(A₁ (s+L) − F₁) = −(A₁ s − F₁)`. -/
theorem hrefl_of_node (G C : Matrix (Fin d) (Fin d) K) (hG : IsUnit G.det) (hC : IsUnit C.det)
    (hGr : revConj G = G) (P : Matrix (Fin d) (Fin d) K) (Pb : ℕ → Matrix (Fin d) (Fin d) K)
    (A₁ A₂ : ℕ → Matrix (Fin d) (Fin d) K) (F₁ F₂ : Matrix (Fin d) (Fin d) K) (s L : ℕ)
    (hA₁ : ∀ i ≤ L, A₁ (s + i) = G⁻¹ * Pb i * G)
    (hA₂ : ∀ i ≤ L, A₂ (s + i) = C⁻¹ * revConj (Pb (L - i)) * C)
    (hF₁ : F₁ = G⁻¹ * P * G) (hF₂ : F₂ = C⁻¹ * revConj P * C)
    (hNode : A₁ s + A₂ s = F₁ + F₂) :
    refl (G * C) (A₁ (s + L) - F₁) = -(A₁ s - F₁) := by
  have h0 : A₁ s = G⁻¹ * Pb 0 * G := by simpa using hA₁ 0 (Nat.zero_le L)
  have hL : A₁ (s + L) = G⁻¹ * Pb L * G := hA₁ L le_rfl
  have h2 : A₂ s = C⁻¹ * revConj (Pb L) * C := by simpa using hA₂ 0 (Nat.zero_le L)
  have hR : C⁻¹ * revConj (Pb L) * C = C⁻¹ * revConj P * C - G⁻¹ * (Pb 0 - P) * G := by
    have := hNode
    rw [h0, h2, hF₁, hF₂] at this
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have e : G⁻¹ * Pb 0 * G + C⁻¹ * revConj (Pb L) * C =
        G⁻¹ * P * G + C⁻¹ * revConj P * C := this
    have : C⁻¹ * revConj (Pb L) * C = G⁻¹ * P * G + C⁻¹ * revConj P * C - G⁻¹ * Pb 0 * G := by
      rw [← e]; abel
    rw [this]; abel
  have hdiff : A₁ (s + L) - F₁ = G⁻¹ * (Pb L - P) * G := by
    rw [hL, hF₁, Matrix.mul_sub, Matrix.sub_mul]
  have hdiff0 : A₁ s - F₁ = G⁻¹ * (Pb 0 - P) * G := by
    rw [h0, hF₁, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff, hdiff0, refl_conj G C hG hC hGr, revConj_sub, Matrix.mul_sub, Matrix.sub_mul, hR]
  abel

end Run

section Closed

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
  (c : SelectedCoordinate X hX) {d : ℕ}

/-- **The run returns its band, the right end from the half-turn of the windows.**  The forward
blocks are `G⁻¹ Pb i G`, the reflected ones `C⁻¹ (Pb (L - i))^* C`, the references `G⁻¹ P G` and
`C⁻¹ P^* C`, with the caps `G`, `C` invertible and `revConj`-fixed.  The node equation at the first
node is then the only input for the right zero value. -/
theorem gap_run_returns_halfTurn
    (A₁ A₂ : ℕ → Matrix (Fin d) (Fin d) (OtherField c.top))
    (F₁ F₂ : Matrix (Fin d) (Fin d) (OtherField c.top)) (s L : ℕ)
    (τ : ℕ → ℕ → OtherField c.top)
    (hτ0 : ∀ q < d, ∀ r < q, τ q r = 0) (hτq : ∀ q < d, τ q q = 1)
    (W₁ W₂ V₁ V₂ : ℕ → Matrix (Fin d) (Fin d) (OtherField c.top))
    (hW₁ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (W₁ q))
    (hW₂ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (W₂ q))
    (hV₁ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (V₁ q))
    (hV₂ : ∀ q < d, Commute (Shields.toeplitzLower (τ q) d) (V₂ q))
    (hNode : ∀ i ≤ L, A₁ (s + i) + A₂ (s + i) = F₁ + F₂)
    (hEdge : ∀ q < d, ∀ i < L,
      pathEdge (Shields.toeplitzLower (τ q) d) (W₁ q) (A₁ (s + i)) (A₁ (s + i + 1)) +
        pathEdge (Shields.toeplitzLower (τ q) d) (W₂ q) (A₂ (s + i)) (A₂ (s + i + 1)) =
      pathEdge (Shields.toeplitzLower (τ q) d) (V₁ q) F₁ F₁ +
        pathEdge (Shields.toeplitzLower (τ q) d) (V₂ q) F₂ F₂)
    (hSelf : ∀ q < d, ∀ i ≤ L,
      tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d)
          (A₁ (s + i)) (A₁ (s + i)) +
        tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d)
          (A₂ (s + i)) (A₂ (s + i)) =
      tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d) F₁ F₁ +
        tracePair (Shields.toeplitzLower (τ q) d) (Shields.toeplitzLower (τ q) d) F₂ F₂)
    (h₀ : A₁ s = F₁)
    (G C P : Matrix (Fin d) (Fin d) (OtherField c.top)) (Pb : ℕ → Matrix (Fin d) (Fin d) (OtherField c.top))
    (hG : IsUnit G.det) (hC : IsUnit C.det) (hGr : revConj G = G)
    (hA₁ : ∀ i ≤ L, A₁ (s + i) = G⁻¹ * Pb i * G)
    (hA₂ : ∀ i ≤ L, A₂ (s + i) = C⁻¹ * revConj (Pb (L - i)) * C)
    (hF₁ : F₁ = G⁻¹ * P * G) (hF₂ : F₂ = C⁻¹ * revConj P * C) :
    ∀ i ≤ L, ∀ a b : Fin d, a.val ≤ b.val → (A₁ (s + i) - F₁) a b = 0 :=
  gap_run_returns_reflected c A₁ A₂ F₁ F₂ s L τ hτ0 hτq W₁ W₂ V₁ V₂ hW₁ hW₂ hV₁ hV₂ hNode hEdge
    hSelf h₀ (G * C) (by rw [Matrix.det_mul]; exact hG.mul hC)
    (hrefl_of_node G C hG hC hGr P Pb A₁ A₂ F₁ F₂ s L hA₁ hA₂ hF₁ hF₂ (hNode 0 (Nat.zero_le L)))

end Closed

end SkewRestorationBash
