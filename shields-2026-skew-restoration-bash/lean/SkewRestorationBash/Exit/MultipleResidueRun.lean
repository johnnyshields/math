/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleResidueEdge
import SkewRestorationBash.Exit.MultipleRunEnergy
import SkewRestorationBash.Exit.MultiplePackedIdentity

/-!
# The paired edge and self equations of a run, from the paired matrix identity

If the paired sum of the two actual readings equals the paired sum of the two reference readings
on the entries of two adjacent windows (the packed probe identity restricted to those entries),
then differentiating that equality along a tested derivation and projecting each of the four
derivatives to the windows (`residue_adjacent_edge`) gives the paired edge equation of the run
with a common shift and the four connections.  With the windows equal (`ell = 0`) and a low
derivation it gives the paired same-index equation, whose trace is the paired self term.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Shields

section Pair

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K]

/-- One reading of a pair, as the data of `residue_adjacent_edge`. -/
structure ReadingData (R K : Type*) [CommSemiring R] [CommRing K] [Algebra R K]
    (δ : Derivation R K K) (h : ℕ → K) (N a m ell : ℕ) (ha : a + m ≤ N)
    (hb : a + ell + m ≤ N) where
  g : ℕ → K
  g0 : g 0 = 1
  P : Matrix (Fin N) (Fin N) K
  riccati : matrixDerivative δ P = P * matrixDerivative δ (toeplitzLower h N) * P
  left : ∀ (k : Fin N) (j : Fin m), k.val < a →
    normalizedInverse (toeplitzGaugeUnit N g0) P k (strideWindow ha j) = 0
  right : ∀ (i : Fin m) (k : Fin N), a + ell + m ≤ k.val →
    normalizedInverse (toeplitzGaugeUnit N g0) P (strideWindow hb i) k = 0
  prefix_zero : ∀ r < ell, convCoeff (recipCoeff g) (fun k => δ (g k)) r = 0

namespace ReadingData

variable {δ : Derivation R K K} {h : ℕ → K} {N a m ell : ℕ} {ha : a + m ≤ N}
  {hb : a + ell + m ≤ N}

/-- The normalized inverse of a reading. -/
noncomputable def Q (D : ReadingData R K δ h N a m ell ha hb) : Matrix (Fin N) (Fin N) K :=
  normalizedInverse (toeplitzGaugeUnit N D.g0) D.P

/-- The connection block of a reading at lags `ell + r`. -/
noncomputable def conn (D : ReadingData R K δ h N a m ell ha hb) : Matrix (Fin m) (Fin m) K :=
  toeplitzLower (fun r => convCoeff (recipCoeff D.g) (fun k => δ (D.g k)) (ell + r)) m

/-- The projected derivative of a reading is its path edge. -/
theorem derivative_block (D : ReadingData R K δ h N a m ell ha hb)
    (hs0 : ∀ r < ell, δ (h r) = 0) :
    (matrixDerivative δ D.Q).submatrix (strideWindow hb) (strideWindow ha) =
      pathEdge (toeplitzLower (fun r => δ (h (ell + r))) m) D.conn
        (D.Q.submatrix (strideWindow ha) (strideWindow ha))
        (D.Q.submatrix (strideWindow hb) (strideWindow hb)) :=
  residue_adjacent_edge δ D.g D.g0 h D.P D.riccati ha hb D.left D.right hs0 D.prefix_zero

end ReadingData

/-- **The paired edge equation.**  If the paired sums of two actual and two reference readings agree
on the entries of the two windows, the paired path edges agree, with one shift `T`. -/
theorem residue_pair_edge {δ : Derivation R K K} {h : ℕ → K} {N N' a a' m ell : ℕ}
    {ha : a + m ≤ N} {hb : a + ell + m ≤ N} {ha' : a' + m ≤ N'} {hb' : a' + ell + m ≤ N'}
    (D₁ D₂ : ReadingData R K δ h N a m ell ha hb)
    (E₁ E₂ : ReadingData R K δ h N' a' m ell ha' hb')
    (hs0 : ∀ r < ell, δ (h r) = 0)
    (hpair : ∀ i j : Fin m,
      (D₁.Q + D₂.Q) (strideWindow hb i) (strideWindow ha j) =
        (E₁.Q + E₂.Q) (strideWindow hb' i) (strideWindow ha' j)) :
    pathEdge (toeplitzLower (fun r => δ (h (ell + r))) m) D₁.conn
        (D₁.Q.submatrix (strideWindow ha) (strideWindow ha))
        (D₁.Q.submatrix (strideWindow hb) (strideWindow hb)) +
      pathEdge (toeplitzLower (fun r => δ (h (ell + r))) m) D₂.conn
        (D₂.Q.submatrix (strideWindow ha) (strideWindow ha))
        (D₂.Q.submatrix (strideWindow hb) (strideWindow hb)) =
    pathEdge (toeplitzLower (fun r => δ (h (ell + r))) m) E₁.conn
        (E₁.Q.submatrix (strideWindow ha') (strideWindow ha'))
        (E₁.Q.submatrix (strideWindow hb') (strideWindow hb')) +
      pathEdge (toeplitzLower (fun r => δ (h (ell + r))) m) E₂.conn
        (E₂.Q.submatrix (strideWindow ha') (strideWindow ha'))
        (E₂.Q.submatrix (strideWindow hb') (strideWindow hb')) := by
  rw [← D₁.derivative_block hs0, ← D₂.derivative_block hs0, ← E₁.derivative_block hs0,
    ← E₂.derivative_block hs0]
  apply Matrix.ext
  intro i j
  have := congrArg δ (hpair i j)
  simpa only [Matrix.submatrix_apply, Matrix.add_apply, matrixDerivative, Matrix.map_apply,
    map_add, Matrix.add_apply] using this

/-- The trace of a same-window path edge is the self term. -/
theorem trace_pathEdge_self {m : ℕ} (T W A : Matrix (Fin m) (Fin m) K) (hTW : Commute T W) :
    Matrix.trace (T * pathEdge T W A A) = tracePair T T A A := by
  rw [trace_pathEdge T T W A A hTW]
  simp

/-- **The paired self equation.**  With the windows equal and a low derivation, the paired self
terms of the actual and reference readings agree. -/
theorem residue_pair_self {δ : Derivation R K K} {h : ℕ → K} {N N' a a' m : ℕ}
    {ha : a + m ≤ N} {ha' : a' + m ≤ N'}
    (D₁ D₂ : ReadingData R K δ h N a m 0 ha ha)
    (E₁ E₂ : ReadingData R K δ h N' a' m 0 ha' ha')
    (hdiag : ∀ i j : Fin m,
      (D₁.Q + D₂.Q) (strideWindow ha i) (strideWindow ha j) =
        (E₁.Q + E₂.Q) (strideWindow ha' i) (strideWindow ha' j)) :
    let T : Matrix (Fin m) (Fin m) K := toeplitzLower (fun r => δ (h (0 + r))) m
    tracePair T T (D₁.Q.submatrix (strideWindow ha) (strideWindow ha))
        (D₁.Q.submatrix (strideWindow ha) (strideWindow ha)) +
      tracePair T T (D₂.Q.submatrix (strideWindow ha) (strideWindow ha))
        (D₂.Q.submatrix (strideWindow ha) (strideWindow ha)) =
    tracePair T T (E₁.Q.submatrix (strideWindow ha') (strideWindow ha'))
        (E₁.Q.submatrix (strideWindow ha') (strideWindow ha')) +
      tracePair T T (E₂.Q.submatrix (strideWindow ha') (strideWindow ha'))
        (E₂.Q.submatrix (strideWindow ha') (strideWindow ha')) := by
  intro T
  have hedge := residue_pair_edge D₁ D₂ E₁ E₂ (fun r hr => absurd hr (Nat.not_lt_zero r)) hdiag
  have htr := congrArg (fun M => Matrix.trace (T * M)) hedge
  simp only [Matrix.mul_add, Matrix.trace_add] at htr
  have hc : ∀ {N₀ a₀ : ℕ} {ha₀ : a₀ + m ≤ N₀} (D : ReadingData R K δ h N₀ a₀ m 0 ha₀ ha₀),
      Commute T D.conn := fun D => toeplitzLower_commute _ _ _
  rwa [trace_pathEdge_self T _ _ (hc D₁), trace_pathEdge_self T _ _ (hc D₂),
    trace_pathEdge_self T _ _ (hc E₁), trace_pathEdge_self T _ _ (hc E₂)] at htr

end Pair

section Energy

variable {K : Type*} [CommRing K] {m : ℕ}

local notation "Mat" => Matrix (Fin m) (Fin m) K

/-- A product of a strictly lower and a lower triangular matrix has zero trace. -/
theorem trace_mul_of_strict_lower (A B : Mat) (hA : ∀ i j, i ≤ j → A i j = 0)
    (hB : ∀ i j, i < j → B i j = 0) : Matrix.trace (A * B) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : i ≤ k
  · rw [hA i k hik, zero_mul]
  · rw [hB k i (not_le.mp hik), mul_zero]

theorem tracePair_zero_of_strict_lower (T X Y : Mat) (hX : ∀ i j, i ≤ j → (T * X) i j = 0)
    (hY : ∀ i j, i < j → (T * Y) i j = 0) : tracePair T T X Y = 0 := by
  have : tracePair T T X Y = Matrix.trace ((T * X) * (T * Y)) := by
    simp only [tracePair, Matrix.mul_assoc]
  rw [this]
  exact trace_mul_of_strict_lower _ _ hX hY

/-- **Run energy in the residue.**  The per-edge paired equations, the per-node paired self
equations and node equalities, the strict support of the shifted source increments, and zero
boundary values give zero total energy. -/
theorem residue_run_energy (T W₁ W₂ V₁ V₂ : Mat) (A₁ A₂ F₁ F₂ : ℕ → Mat) (s L : ℕ)
    (hW₁ : Commute T W₁) (hW₂ : Commute T W₂) (hV₁ : Commute T V₁) (hV₂ : Commute T V₂)
    (hTwo : Function.Injective fun x : K => 2 * x)
    (hNode : ∀ i ≤ L, A₁ (s + i) + A₂ (s + i) = F₁ (s + i) + F₂ (s + i))
    (hEdge : ∀ i < L,
      pathEdge T W₁ (A₁ (s + i)) (A₁ (s + i + 1)) + pathEdge T W₂ (A₂ (s + i)) (A₂ (s + i + 1)) =
        pathEdge T V₁ (F₁ (s + i)) (F₁ (s + i + 1)) + pathEdge T V₂ (F₂ (s + i)) (F₂ (s + i + 1)))
    (hSelf : ∀ i ≤ L,
      tracePair T T (A₁ (s + i)) (A₁ (s + i)) + tracePair T T (A₂ (s + i)) (A₂ (s + i)) =
        tracePair T T (F₁ (s + i)) (F₁ (s + i)) + tracePair T T (F₂ (s + i)) (F₂ (s + i)))
    (hFinc : ∀ i < L, ∀ a b : Fin m, a ≤ b →
      (T * ((F₁ (s + i + 1) - F₁ (s + i)) - (F₂ (s + i + 1) - F₂ (s + i)))) a b = 0)
    (hYinc : ∀ i < L, ∀ a b : Fin m, a < b →
      (T * ((A₁ (s + i + 1) - F₁ (s + i + 1)) - (A₁ (s + i) - F₁ (s + i)))) a b = 0)
    (hF₁L : ∀ a b : Fin m, a ≤ b → (T * (F₁ (s + L) - F₁ s)) a b = 0)
    (hF₂L : ∀ a b : Fin m, a ≤ b → (T * (F₂ (s + L) - F₂ s)) a b = 0)
    (hWV₁ : ∀ a b : Fin m, a < b → (W₁ - V₁) a b = 0)
    (hWV₂ : ∀ a b : Fin m, a < b → (W₂ - V₂) a b = 0)
    (h₀ : A₁ s = F₁ s) (h₁ : A₁ (s + L) = F₁ (s + L)) :
    (∑ i ∈ Finset.range L, tracePair T T
        ((A₁ (s + i + 1) - F₁ (s + i + 1)) - (A₁ (s + i) - F₁ (s + i)))
        ((A₁ (s + i + 1) - F₁ (s + i + 1)) - (A₁ (s + i) - F₁ (s + i)))) = 0 := by
  refine run_paired_path_energy T W₁ W₂ V₁ V₂ A₁ A₂ F₁ F₂ s L hW₁ hW₂ hV₁ hV₂ hTwo hNode ?_ ?_ ?_
    ?_ h₀ h₁
  · unfold pathEdgeTrace
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Matrix.trace_add, ← Matrix.trace_add, ← Matrix.mul_add, ← Matrix.mul_add]
    exact congrArg (fun M => Matrix.trace (T * M)) (hEdge i (Finset.mem_range.mp hi))
  · unfold pathSelfTrace
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 := hSelf i (Finset.mem_range.mp hi).le
    have h2 := hSelf (i + 1) (Finset.mem_range.mp hi)
    linear_combination h1 + h2
  · refine Finset.sum_eq_zero fun i hi => ?_
    exact tracePair_zero_of_strict_lower T _ _ (hFinc i (Finset.mem_range.mp hi))
      (hYinc i (Finset.mem_range.mp hi))
  · rw [trace_mul_of_strict_lower _ _ (hF₁L) hWV₁, trace_mul_of_strict_lower _ _ (hF₂L) hWV₂,
      add_zero]

end Energy


end SkewRestorationBash
