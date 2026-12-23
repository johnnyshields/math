/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsSubfieldInverse
import SkewRestorationBash.Exit.CellsBoardTurn
import SkewRestorationBash.CentralLaurentEnergy
import SkewRestorationBash.Exit.CellsPairGaps

/-!
# Board entries over a subfield

A board of a raw matrix whose entries lie in a subfield has physical inverse entries in that
subfield.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

theorem board_physicalInverse_mem {w : ℕ} (F : Subfield CohField)
    (H : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (hH : ∀ i j, H i j ∈ F)
    (B : OrdinaryGapBoard H) (i j : Fin (w + 1)) : B.physicalInverse i j ∈ F := by
  by_cases hi : i ∈ B.cols
  · by_cases hj : j ∈ B.rows
    · change embeddedNegativeInverse (Function.Embedding.subtype (· ∈ B.rows))
        (Function.Embedding.subtype (· ∈ B.cols)) B.inverse i j ∈ F
      have := embedded_entry_at_flags (Function.Embedding.subtype (· ∈ B.rows))
        (Function.Embedding.subtype (· ∈ B.cols)) B.inverse ⟨i, hi⟩ ⟨j, hj⟩
      change embeddedNegativeInverse _ _ B.inverse i j = _ at this
      rw [this]
      exact F.neg_mem (inverse_entries_mem_subfield_rect F
        (H.submatrix (Function.Embedding.subtype (· ∈ B.rows))
          (Function.Embedding.subtype (· ∈ B.cols))) B.inverse (fun a b => hH _ _)
        B.raw_mul_inverse B.inverse_mul_raw ⟨i, hi⟩ ⟨j, hj⟩)
    · rw [B.input_absent hj]; exact F.zero_mem
  · rw [B.output_absent hi]; exact F.zero_mem

theorem physical_raw_mem_other {S w : ℕ} (hw : w < S) (i j : Fin (w + 1)) :
    physicalRawMatrix (w + 1) i j ∈ centralOtherRaws S := by
  unfold physicalRawMatrix
  rw [Shields.toeplitzLower_apply]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h]
    unfold physicalLetters
    by_cases h0 : i.val - j.val = 0
    · rw [if_pos h0]; exact (centralOtherRaws S).one_mem
    · rw [if_neg h0]
      exact Subfield.subset_closure ⟨i.val - j.val, by
        have := i.isLt; simp only [Set.mem_setOf_eq]; omega, rfl⟩
  · rw [ite_eq_right h]; exact (centralOtherRaws S).zero_mem

theorem normalizedInverse_mem {w : ℕ} (F : Subfield CohField)
    (g : (PowerSeries CohField)ˣ)
    (hg : ∀ k ≤ w, PowerSeries.coeff k (g : PowerSeries CohField) ∈ F)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (hP : ∀ i j, P i j ∈ F) (i j : Fin (w + 1)) :
    normalizedInverse (capSeriesGauge w g) P i j ∈ F := by
  have hG : ∀ a b, (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) a b ∈ F := by
    intro a b
    change Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : PowerSeries CohField)) (w + 1) a b
      ∈ F
    rw [Shields.toeplitzLower_apply]
    by_cases h : b.val ≤ a.val
    · rw [ite_eq_left h]; exact hg _ (by have := a.isLt; omega)
    · rw [ite_eq_right h]; exact F.zero_mem
  have hGi : ∀ a b, (↑((capSeriesGauge w g)⁻¹) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) a b
      ∈ F := fun a b => inverse_entries_mem_subfield F _ _ hG (Units.mul_inv _) a b
  unfold normalizedInverse
  simp only [Matrix.mul_apply]
  exact F.sum_mem fun c _ => F.mul_mem (F.sum_mem fun d _ => F.mul_mem (hGi _ _) (hP _ _)) (hG _ _)

/-- Both native tables of a read lie in the low field when the gauge prefix does. -/
theorem zeroModel_mem_other {S w : ℕ} (hw : w < S) (N : H8NativeRead w)
    (hg : ∀ k ≤ w, PowerSeries.coeff k (N.gauge : PowerSeries CohField) ∈ centralOtherRaws S)
    (i j : Fin (w + 1)) : N.zeroModel i j ∈ centralOtherRaws S :=
  normalizedInverse_mem _ _ hg _ (board_physicalInverse_mem _ _ (physical_raw_mem_other hw) N.zero)
    i j

theorem oneModel_mem_other {S w : ℕ} (hw : w < S) (N : H8NativeRead w)
    (hg : ∀ k ≤ w, PowerSeries.coeff k (N.gauge : PowerSeries CohField) ∈ centralOtherRaws S)
    (i j : Fin (w + 1)) : N.oneModel i j ∈ centralOtherRaws S :=
  normalizedInverse_mem _ _ hg _ (board_physicalInverse_mem _ _ (physical_raw_mem_other hw) N.one)
    i j

theorem product_coeff_mem {F : Subfield CohField} {w : ℕ} (g h : PowerSeries CohField)
    (hg : ∀ k ≤ w, PowerSeries.coeff k g ∈ F) (hh : ∀ k ≤ w, PowerSeries.coeff k h ∈ F)
    {k : ℕ} (hk : k ≤ w) : PowerSeries.coeff k (g * h) ∈ F := by
  rw [PowerSeries.coeff_mul]
  refine F.sum_mem fun p hp => F.mul_mem (hg _ ?_) (hh _ ?_) <;>
    · have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      omega

theorem vecMul_toeplitz_mem {F : Subfield CohField} {w : ℕ} (T : PowerSeries CohField)
    (hT : ∀ k ≤ w, PowerSeries.coeff k T ∈ F) (v : Fin (w + 1) → CohField) (hv : ∀ i, v i ∈ F)
    (j : Fin (w + 1)) : (v ᵥ* powerSeriesToeplitz w T) j ∈ F := by
  simp only [Matrix.vecMul, dotProduct]
  refine F.sum_mem fun i _ => F.mul_mem (hv i) ?_
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n T) (w + 1) i j ∈ F
  rw [Shields.toeplitzLower_apply]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h]; exact hT _ (by have := i.isLt; omega)
  · rw [ite_eq_right h]; exact F.zero_mem

theorem commonGap_mem_other {S w : ℕ} (T : PowerSeries CohField)
    (hT : ∀ k ≤ w, PowerSeries.coeff k T ∈ centralOtherRaws S) (i j : Fin (w + 1)) :
    h8CommonGap w T i j ∈ centralOtherRaws S := by
  rw [common_gap_eq_tensor]
  unfold coframeTensor
  rw [Matrix.vecMulVec_apply]
  refine (centralOtherRaws S).mul_mem ?_ ?_
  · unfold coframeColumn
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact (centralOtherRaws S).one_mem
    · exact (centralOtherRaws S).zero_mem
  · unfold coframeRow coframeColumn
    exact hT _ (by have := j.rev.isLt; simp only [Fin.val_rev]; omega)

theorem gauge_prefix_mem_of_cap {S w : ℕ} (hw : w < S)
    (cap : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (g : (PowerSeries CohField)ˣ)
    (h : (capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1 =
      creationColumn cap.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1)) :
    ∀ k ≤ w, PowerSeries.coeff k (g : PowerSeries CohField) ∈ centralOtherRaws S := by
  intro k hk
  have hk' : k < w + 1 := Nat.lt_succ_of_le hk
  have he := congrFun h ⟨k, hk'⟩
  have hL : ((capSeriesGauge w g : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1)
      ⟨k, hk'⟩ = PowerSeries.coeff k (g : PowerSeries CohField) := by
    change (Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : PowerSeries CohField)) (w + 1)
      *ᵥ Pi.single 0 1) ⟨k, hk'⟩ = _
    rw [toeplitz_lower_mulVec_first]
  rw [← hL, he]
  have hH := physical_raw_mem_other (S := S) hw
  have hP := board_physicalInverse_mem (centralOtherRaws S) _ hH cap
  have h1 : ∀ i : Fin (w + 1), (Pi.single 0 1 : Fin (w + 1) → CohField) i ∈ centralOtherRaws S := by
    intro i
    by_cases hi : i = 0
    · subst hi; simpa using (centralOtherRaws S).one_mem
    · simp [Pi.single_apply, hi]
  simp only [creationColumn, Pi.add_apply, Matrix.mulVec, dotProduct]
  refine (centralOtherRaws S).add_mem (h1 _) ((centralOtherRaws S).sum_mem fun j _ =>
    (centralOtherRaws S).mul_mem (hP _ _) ((centralOtherRaws S).sum_mem fun l _ =>
      (centralOtherRaws S).mul_mem (hH _ _) (h1 _)))

end SkewRestorationBash
