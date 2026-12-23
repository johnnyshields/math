/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedPairRank
import SkewRestorationBash.Exit.StraightHeadBoardDet

/-!
# Paired raw weights of the mixed (c) mate

`subsec:two-mixed-tails-e51`: "the determinants' paired raw weights give \(t'+w-s'=t+w-s\)".  The
weight of a board is \(\sum\text{rows}-\sum\text{cols}\).  Writing \(\Delta=\operatorname{diag}(0,1,\dots,w)\),
the weighted raw matrix \(D=[\Delta,\mathsf H]\) is the lower Toeplitz matrix of \((n\,h_n)_n\), which
commutes with every cap gauge, and for a board with negative inverse \(P\) one has
\(-\operatorname{tr}(PD)=\sum\text{rows}-\sum\text{cols}\).  The trace is linear, so the paired
normalized sums that give the same paired ranks give the same paired weights.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Generic

variable {K : Type*} [Field K] {w : ℕ}

/-- The weighted raw matrix is the commutator with the diagonal of positions. -/
theorem toeplitz_weight_eq (a : ℕ → K) (w : ℕ) :
    Shields.toeplitzLower (fun n => (n : K) * a n) (w + 1) =
      Matrix.diagonal (fun i : Fin (w + 1) => (i.val : K)) * Shields.toeplitzLower a (w + 1) -
        Shields.toeplitzLower a (w + 1) * Matrix.diagonal (fun i : Fin (w + 1) => (i.val : K)) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Shields.toeplitzLower_apply]
  by_cases h : j.val ≤ i.val
  · rw [if_pos h, if_pos h, Nat.cast_sub h]; ring
  · rw [if_neg h, if_neg h]; ring

/-- Two lower Toeplitz matrices commute. -/
theorem toeplitz_pair_commute (a b : ℕ → K) (n : ℕ) :
    Commute (Shields.toeplitzLower a (n + 1)) (Shields.toeplitzLower b (n + 1)) := by
  have h (f : ℕ → K) : powerSeriesToeplitz n (PowerSeries.mk f) =
      Shields.toeplitzLower f (n + 1) := by
    change Shields.toeplitzLower (fun i => PowerSeries.coeff i (PowerSeries.mk f)) (n + 1) = _
    simp only [PowerSeries.coeff_mk]
  change Shields.toeplitzLower a (n + 1) * Shields.toeplitzLower b (n + 1) = _
  rw [← h a, ← h b, ← map_mul, ← map_mul, mul_comm]

/-- The weight of a board in the field of its raw matrix. -/
noncomputable def OrdinaryGapBoard.weightK {H : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (B : OrdinaryGapBoard H) : K := (∑ i ∈ B.rows, (i.val : K)) - ∑ i ∈ B.cols, (i.val : K)

/-- **The trace of a board's inverse against the weighted raw matrix is minus its weight.** -/
theorem OrdinaryGapBoard.neg_trace_weight {H D : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hD : D = Matrix.diagonal (fun i : Fin (w + 1) => (i.val : K)) * H -
      H * Matrix.diagonal (fun i : Fin (w + 1) => (i.val : K)))
    (B : OrdinaryGapBoard H) (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ)
    (hGD : Commute (G : Matrix (Fin (w + 1)) (Fin (w + 1)) K) D) :
    -Matrix.trace (normalizedInverse G B.physicalInverse * D) = B.weightK := by
  classical
  rw [trace_normalized_inverse_mul G _ D hGD]
  have h : B.physicalInverse = embeddedNegativeInverse (Function.Embedding.subtype (· ∈ B.rows))
      (Function.Embedding.subtype (· ∈ B.cols)) B.inverse := rfl
  rw [h, trace_embeddedNegativeInverse_mul, neg_neg]
  have hsub : D.submatrix (Function.Embedding.subtype (· ∈ B.rows))
      (Function.Embedding.subtype (· ∈ B.cols)) =
      Matrix.diagonal (fun a : B.rows => ((a : Fin (w + 1)).val : K)) * B.square -
        B.square * Matrix.diagonal (fun b : B.cols => ((b : Fin (w + 1)).val : K)) := by
    ext a b
    simp [hD, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, OrdinaryGapBoard.square]
  rw [hsub, Matrix.mul_sub, Matrix.trace_sub]
  have e1 : Matrix.trace (B.inverse * (Matrix.diagonal (fun a : B.rows =>
        ((a : Fin (w + 1)).val : K)) * B.square)) =
      ∑ a : B.rows, ((a : Fin (w + 1)).val : K) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, B.square_mul_inverse,
      Matrix.one_mul, Matrix.trace_diagonal]
  have e2 : Matrix.trace (B.inverse * (B.square * Matrix.diagonal (fun b : B.cols =>
        ((b : Fin (w + 1)).val : K)))) =
      ∑ b : B.cols, ((b : Fin (w + 1)).val : K) := by
    rw [← Matrix.mul_assoc, B.inverse_mul_square, Matrix.one_mul, Matrix.trace_diagonal]
  rw [e1, e2, OrdinaryGapBoard.weightK, Finset.sum_coe_sort B.rows (fun i => (i.val : K)),
    Finset.sum_coe_sort B.cols (fun i => (i.val : K))]

/-- **Paired normalized sums, each term in its own gauge, give the same paired weights.** -/
theorem OrdinaryGapBoard.pair_weight_sum {H D : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hD : D = Matrix.diagonal (fun i : Fin (w + 1) => (i.val : K)) * H -
      H * Matrix.diagonal (fun i : Fin (w + 1) => (i.val : K)))
    (A₁ A₂ B₁ B₂ : OrdinaryGapBoard H) (G₁ G₂ G₃ G₄ : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ)
    (h₁ : Commute (G₁ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) D)
    (h₂ : Commute (G₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) D)
    (h₃ : Commute (G₃ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) D)
    (h₄ : Commute (G₄ : Matrix (Fin (w + 1)) (Fin (w + 1)) K) D)
    (hPair : normalizedInverse G₁ A₁.physicalInverse + normalizedInverse G₂ A₂.physicalInverse =
      normalizedInverse G₃ B₁.physicalInverse + normalizedInverse G₄ B₂.physicalInverse) :
    A₁.weightK + A₂.weightK = B₁.weightK + B₂.weightK := by
  have h := congrArg (fun X => Matrix.trace (X * D)) hPair
  simp only [Matrix.add_mul, Matrix.trace_add] at h
  have e₁ := A₁.neg_trace_weight hD G₁ h₁
  have e₂ := A₂.neg_trace_weight hD G₂ h₂
  have e₃ := B₁.neg_trace_weight hD G₃ h₃
  have e₄ := B₂.neg_trace_weight hD G₄ h₄
  linear_combination -e₁ - e₂ + e₃ + e₄ - h

end Generic

/-- **The mate's two caps have the same paired raw weight as the source's.** -/
theorem actual_cap_weight_sum_eq {F H : Diagram} {N w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    {M p : ℕ} (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (f : OrdinaryRibbonGridCuts F M p w) (f' : OrdinaryRibbonGridCuts (rotate F) M p w)
    (h : OrdinaryRibbonGridCuts H M p w) (h' : OrdinaryRibbonGridCuts (rotate H) M p w)
    (F₁ : OneTailActualCap F w) (F₂ : OneTailActualCap (rotate F) w)
    (H₁ : OneTailActualCap H w) (H₂ : OneTailActualCap (rotate H) w) :
    ((∑ i ∈ H₁.rows, (i.val : ℤ)) - ∑ i ∈ H₁.cols, (i.val : ℤ)) +
        ((∑ i ∈ H₂.rows, (i.val : ℤ)) - ∑ i ∈ H₂.cols, (i.val : ℤ)) =
      ((∑ i ∈ F₁.rows, (i.val : ℤ)) - ∑ i ∈ F₁.cols, (i.val : ℤ)) +
        ((∑ i ∈ F₂.rows, (i.val : ℤ)) - ∑ i ∈ F₂.cols, (i.val : ℤ)) := by
  classical
  have hm := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hp hM f f' h h'
    F₁ F₂ H₁ H₂
  let Dm : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField :=
    Shields.toeplitzLower (fun n => (n : PhysicalCoframeField) * physicalCoframeLetters n) (w + 1)
  have hD : Dm = Matrix.diagonal (fun i : Fin (w + 1) => (i.val : PhysicalCoframeField)) *
      rawBeforePole w - rawBeforePole w *
        Matrix.diagonal (fun i : Fin (w + 1) => (i.val : PhysicalCoframeField)) :=
    toeplitz_weight_eq physicalCoframeLetters w
  have key : ∀ {E : Diagram} (A : OneTailActualCap E w),
      ∃ G : (Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)ˣ,
        Commute (G : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) Dm ∧
        liveCapNormalized A.physicalBoard.inverse A.no_zero =
          normalizedInverse G A.physicalBoard.physicalInverse := by
    intro E A
    have hz : 0 ∉ Set.range (capFlag A.cols) := by
      rintro ⟨j, hj⟩
      exact A.no_zero (hj ▸ j.property)
    refine ⟨physicalCapGauge (rawBeforePole w) (capFlag A.rows) (capFlag A.cols)
      A.physicalBoard.inverse hz, ?_, rfl⟩
    change Commute (Shields.toeplitzLower _ (w + 1)) Dm
    exact toeplitz_pair_commute _ _ w
  obtain ⟨G₁, c₁, e₁⟩ := key H₁
  obtain ⟨G₂, c₂, e₂⟩ := key H₂
  obtain ⟨G₃, c₃, e₃⟩ := key F₁
  obtain ⟨G₄, c₄, e₄⟩ := key F₂
  have hPair : normalizedInverse G₁ H₁.physicalBoard.physicalInverse +
      normalizedInverse G₂ H₂.physicalBoard.physicalInverse =
      normalizedInverse G₃ F₁.physicalBoard.physicalInverse +
        normalizedInverse G₄ F₂.physicalBoard.physicalInverse := by
    rw [← e₁, ← e₂, ← e₃, ← e₄]; exact hm
  have hw := OrdinaryGapBoard.pair_weight_sum hD H₁.physicalBoard H₂.physicalBoard
    F₁.physicalBoard F₂.physicalBoard G₁ G₂ G₃ G₄ c₁ c₂ c₃ c₄ hPair
  have hw' : ((∑ i ∈ H₁.rows, (i.val : PhysicalCoframeField)) -
        ∑ i ∈ H₁.cols, (i.val : PhysicalCoframeField)) +
      ((∑ i ∈ H₂.rows, (i.val : PhysicalCoframeField)) -
        ∑ i ∈ H₂.cols, (i.val : PhysicalCoframeField)) =
      ((∑ i ∈ F₁.rows, (i.val : PhysicalCoframeField)) -
        ∑ i ∈ F₁.cols, (i.val : PhysicalCoframeField)) +
      ((∑ i ∈ F₂.rows, (i.val : PhysicalCoframeField)) -
        ∑ i ∈ F₂.cols, (i.val : PhysicalCoframeField)) := hw
  have hz : ((((∑ i ∈ H₁.rows, (i.val : ℤ)) - ∑ i ∈ H₁.cols, (i.val : ℤ)) +
        ((∑ i ∈ H₂.rows, (i.val : ℤ)) - ∑ i ∈ H₂.cols, (i.val : ℤ)) : ℤ) : PhysicalCoframeField) =
      ((((∑ i ∈ F₁.rows, (i.val : ℤ)) - ∑ i ∈ F₁.cols, (i.val : ℤ)) +
        ((∑ i ∈ F₂.rows, (i.val : ℤ)) - ∑ i ∈ F₂.cols, (i.val : ℤ)) : ℤ) : PhysicalCoframeField) := by
    push_cast
    linear_combination hw'
  exact_mod_cast hz

/-- **Paired physical boards: ranks and weights.**  Four boards of the physical raw matrix whose
paired normalized inverses agree, each in its own cap gauge, have the same paired ranks and the
same paired weights. -/
theorem board_pair_rank_weight_sum {w : ℕ}
    (A₁ A₂ B₁ B₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (g₁ g₂ g₃ g₄ : (PowerSeries CohField)ˣ)
    (hPair : normalizedInverse (capSeriesGauge w g₁) A₁.physicalInverse +
        normalizedInverse (capSeriesGauge w g₂) A₂.physicalInverse =
      normalizedInverse (capSeriesGauge w g₃) B₁.physicalInverse +
        normalizedInverse (capSeriesGauge w g₄) B₂.physicalInverse) :
    A₁.rows.card + A₂.rows.card = B₁.rows.card + B₂.rows.card ∧
      ((∑ i ∈ A₁.rows, (i.val : ℤ)) - ∑ i ∈ A₁.cols, (i.val : ℤ)) +
          ((∑ i ∈ A₂.rows, (i.val : ℤ)) - ∑ i ∈ A₂.cols, (i.val : ℤ)) =
        ((∑ i ∈ B₁.rows, (i.val : ℤ)) - ∑ i ∈ B₁.cols, (i.val : ℤ)) +
          ((∑ i ∈ B₂.rows, (i.val : ℤ)) - ∑ i ∈ B₂.cols, (i.val : ℤ)) := by
  classical
  refine ⟨?_, ?_⟩
  · have h := congrArg (fun X => Matrix.trace (X * physicalRawMatrix (w + 1))) hPair
    simp only [Matrix.add_mul, Matrix.trace_add, trace_normalizedInverse_raw] at h
    rw [Matrix.trace_mul_comm A₁.physicalInverse, Matrix.trace_mul_comm A₂.physicalInverse,
      Matrix.trace_mul_comm B₁.physicalInverse, Matrix.trace_mul_comm B₂.physicalInverse,
      trace_raw_mul_physicalInverse, trace_raw_mul_physicalInverse, trace_raw_mul_physicalInverse,
      trace_raw_mul_physicalInverse] at h
    have h2 : ((A₁.rows.card + A₂.rows.card : ℕ) : CohField) =
        ((B₁.rows.card + B₂.rows.card : ℕ) : CohField) := by
      push_cast
      linear_combination -h
    exact_mod_cast h2
  · let Dm : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
      Shields.toeplitzLower (fun n => (n : CohField) * physicalLetters n) (w + 1)
    have hD : Dm = Matrix.diagonal (fun i : Fin (w + 1) => (i.val : CohField)) *
        physicalRawMatrix (w + 1) - physicalRawMatrix (w + 1) *
          Matrix.diagonal (fun i : Fin (w + 1) => (i.val : CohField)) :=
      toeplitz_weight_eq physicalLetters w
    have hc : ∀ g : (PowerSeries CohField)ˣ,
        Commute (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) Dm := by
      intro g
      change Commute (Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : PowerSeries CohField))
        (w + 1)) Dm
      exact toeplitz_pair_commute _ _ w
    have hw := OrdinaryGapBoard.pair_weight_sum hD A₁ A₂ B₁ B₂ _ _ _ _ (hc g₁) (hc g₂) (hc g₃)
      (hc g₄) hPair
    simp only [OrdinaryGapBoard.weightK] at hw
    have hz : ((((∑ i ∈ A₁.rows, (i.val : ℤ)) - ∑ i ∈ A₁.cols, (i.val : ℤ)) +
          ((∑ i ∈ A₂.rows, (i.val : ℤ)) - ∑ i ∈ A₂.cols, (i.val : ℤ)) : ℤ) : CohField) =
        ((((∑ i ∈ B₁.rows, (i.val : ℤ)) - ∑ i ∈ B₁.cols, (i.val : ℤ)) +
          ((∑ i ∈ B₂.rows, (i.val : ℤ)) - ∑ i ∈ B₂.cols, (i.val : ℤ)) : ℤ) : CohField) := by
      push_cast
      linear_combination hw
    exact_mod_cast hz

end SkewRestorationBash
