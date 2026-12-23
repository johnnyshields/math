/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedProductPhysicalBridge
import SkewCornerDescent.Matrix.OriginalHessenbergTops

/-!
# Monic recurrence for consecutive physical coframe births

After the actual complete proper solve is removed, each retained row has its own monic
pole on the diagonal.  At the first coefficient of a given order only the immediately
preceding placed occurrence survives after clearing and taking residue.  This argument
uses the original retained crossings, including arbitrary regular intervening blocks.
-/

open scoped BigOperators Matrix MonomialOrder

namespace SkewRestorationBash

private theorem birth_recurrence_scale {A F : Type*} [CommRing A] [CommRing F]
    (lift : A →+* F) (u : A) (M : ℕ → ℕ → A) (x : ℕ → F) (w : ℕ → A) (k : ℕ)
    (hw : ∀ j ≤ k, lift (w j) = lift u ^ j * x j) :
    lift (∑ j ∈ Finset.range (k + 1), u ^ (k - j) * M (k + 1) j * w j) =
      lift u ^ k * (∑ j ∈ Finset.range (k + 1), lift (M (k + 1) j) * x j) := by
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_mul, map_mul, map_pow, hw j hjk]
  calc
    _ = lift u ^ ((k - j) + j) * (lift (M (k + 1) j) * x j) := by
      rw [pow_add]
      ring
    _ = _ := by rw [Nat.sub_add_cancel hjk]

/-- Exact regular clearing at each consecutive occurrence of the same monic pole.
The residue has signed product of the literal preceding links, with column zero
supplying the empty product.  The complete forward equation may contain every
previous retained column; the older terms vanish only after the actual clearing. -/
theorem mixed_birth_cleared_recurrence {A F K : Type*} [CommRing A] [CommRing F] [CommRing K]
    (face : A →+* K) (lift : A →+* F) (u : A) (hu : face u = 0)
    (M : ℕ → ℕ → A) (x : ℕ → F) (m : ℕ) (h0 : x 0 = 1)
    (hstep : ∀ j < m, lift u * x (j + 1) =
      -(∑ i ∈ Finset.range (j + 1), lift (M (j + 1) i) * x i)) :
    ∀ j ≤ m, ∃ w : A, lift w = lift u ^ j * x j ∧
      face w = ∏ i ∈ Finset.range j, -face (M (i + 1) i) := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => exact ⟨1, by simp [h0], by simp⟩
    | succ k =>
      have hex (i : ℕ) (hi : i ≤ k) := ih i (Nat.lt_succ_of_le hi) (by omega)
      let w (i : ℕ) : A := if hi : i ≤ k then Classical.choose (hex i hi) else 0
      have hw (i : ℕ) (hi : i ≤ k) : lift (w i) = lift u ^ i * x i ∧
          face (w i) = ∏ j ∈ Finset.range i, -face (M (j + 1) j) := by
        rw [show w i = Classical.choose (hex i hi) from dite_eq_left hi]
        exact Classical.choose_spec (hex i hi)
      refine ⟨-(∑ i ∈ Finset.range (k + 1), u ^ (k - i) * M (k + 1) i * w i), ?_, ?_⟩
      · rw [map_neg, birth_recurrence_scale lift u M x w k (fun i hi => (hw i hi).1),
          ← mul_neg, ← hstep k (by omega), pow_succ, mul_assoc]
      · rw [map_neg, map_sum, Finset.sum_range_succ]
        have hz : (∑ i ∈ Finset.range k,
            face (u ^ (k - i) * M (k + 1) i * w i)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hne : k - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
          simp only [map_mul, map_pow, hu, zero_pow hne, zero_mul]
        rw [hz, zero_add, Nat.sub_self, pow_zero, one_mul, map_mul,
          (hw k le_rfl).2, Finset.prod_range_succ]
        ring


section OriginalSelected

open CornerGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
attribute [local instance] Classical.propDecidable

private def birthReverseIndex (m j : ℕ) : Fin (m + 1) :=
  if hj : j ≤ m then (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1)).rev else 0

private theorem birthReverseIndex_val {m j : ℕ} (hj : j ≤ m) :
    (birthReverseIndex m j).val = m - j := by
  rw [birthReverseIndex, dite_eq_left hj]
  simp [Fin.rev]

variable {D : Diagram} {hD : IsConnectedSkew D} (c : SelectedCoordinate D hD)

private def selectedBirthMonicDenominator : c.selectedIdeal.primeCompl :=
  ⟨c.coefficient, by
    change c.coefficient ∉ c.selectedIdeal
    exact fun hp => c.not_dvd_coefficient ((c.mem_selectedIdeal _).mp hp)⟩

/-- At the selected prime, normalize by its genuine top cofactor, which is a
unit in the actual local ring. This is the monic pole shared by both readers. -/
noncomputable def selectedBirthMonic : c.RegularRing :=
  IsLocalization.mk' c.RegularRing (cellSchur D hD.1) (selectedBirthMonicDenominator c)

@[simp] theorem selected_birth_monic_embedding :
    c.regularEmbedding (selectedBirthMonic c) =
      originalMap (cellSchur D hD.1) / originalMap c.coefficient :=
  c.regularEmbedding_fraction _ (selectedBirthMonicDenominator c)

@[simp] theorem selected_birth_monic_residue :
    c.regularResidue (selectedBirthMonic c) = 0 := by
  rw [selectedBirthMonic, c.regularResidue_fraction,
    (c.residueMap_eq_zero_iff _).mpr dvd_rfl, zero_div]

/-- The retained input is the actual column zero followed by the selected least
columns in increasing physical order. The rightmost source index is read first. -/
noncomputable def selectedBirthOutputs {n : ℕ} (P : Profile n) (g : Fin (n + 1) → actualField)
    (j : ℕ) : actualField :=
  g (originalColSplitEquiv (hD := hD) P (.inl
    (originalHessenbergCols (hD := hD) P
      (birthReverseIndex (originalSelectedCount (hD := hD) P) j))))

/-- Actual ordered entries of the transported proper solve. At `(j+1,j)` this is
the crossing between consecutive physical occurrences (or from column zero). -/
noncomputable def selectedBirthLinks {n : ℕ} (P : Profile n) (i j : ℕ) : c.RegularRing :=
  c.originalHessenbergResponse P
    (birthReverseIndex (originalSelectedCount (hD := hD) P) (i - 1))
    (birthReverseIndex (originalSelectedCount (hD := hD) P) j)

/-- The entire original physical equation yields the chronological monic recurrence.
No off-diagonal coefficients are discarded before clearing. -/
theorem selected_birth_original_forward {n : ℕ} (P : Profile n)
    (g : Fin (n + 1) → actualField)
    (hsolve : ∀ i : Fin n, (((jtMatrix P.xi P.zeta).map originalMap) *ᵥ g) i.succ = 0)
    (k : ℕ) (hk : k < originalSelectedCount (hD := hD) P) :
    c.regularEmbedding (selectedBirthMonic c) * selectedBirthOutputs (hD := hD) P g (k + 1) =
      -(∑ j ∈ Finset.range (k + 1),
        c.regularEmbedding (selectedBirthLinks c P (k + 1) j) *
          selectedBirthOutputs (hD := hD) P g j) := by
  classical
  let m := originalSelectedCount (hD := hD) P
  let a : Fin m := ⟨m - (k + 1), by omega⟩
  have hra : birthReverseIndex m k = a.succ := by
    apply Fin.ext
    rw [birthReverseIndex_val hk.le]
    change m - k = m - (k + 1) + 1
    omega
  have hca : birthReverseIndex m (k + 1) = a.castSucc :=
    Fin.ext (birthReverseIndex_val (Nat.succ_le_of_lt hk))
  have hk' : k + 1 - 1 = k := by omega
  let term (j : ℕ) := c.regularEmbedding (selectedBirthLinks c P (k + 1) j) *
    selectedBirthOutputs (hD := hD) P g j
  have hz : (∑ j ∈ Finset.range (m + 1), term j) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range term]
    let s : Fin (m + 1) → actualField := fun j =>
      c.regularEmbedding (c.originalHessenbergResponse P a.succ j) *
        g (originalColSplitEquiv (hD := hD) P (.inl (originalHessenbergCols P j)))
    calc
      _ = ∑ j : Fin (m + 1), s (Fin.revPerm j) := by
        apply Finset.sum_congr rfl
        intro j _
        have hle : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
        dsimp only [term, selectedBirthLinks, selectedBirthOutputs, hk', s, Fin.revPerm_apply]
        change c.regularEmbedding (c.originalHessenbergResponse P (birthReverseIndex m k)
          (birthReverseIndex m j.val)) * _ = _
        have hrev : birthReverseIndex m j.val = Fin.revPerm j := by
          rw [birthReverseIndex, dite_eq_left hle]
          rfl
        rw [hra, hrev]
      _ = ∑ j : Fin (m + 1), s j := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (m + 1))) s
      _ = 0 := by
        let b := originalSelectedEnumeration (hD := hD) P a
        have he := selected_birth_original_retained_solve c P g hsolve b
        rw [Matrix.mulVec, dotProduct] at he
        rw [← (originalHessenbergCols (hD := hD) P).sum_comp] at he
        simpa only [s, originalHessenbergResponse, Matrix.submatrix_apply,
          originalHessenbergRows_succ, Matrix.map_apply, b] using he
  have hvanish (j : ℕ) (hj : j ≤ m) (hk' : k + 1 < j) : term j = 0 := by
    have hdist : (birthReverseIndex m j).val + 1 < a.succ.val := by
      rw [birthReverseIndex_val hj]
      change m - j + 1 < m - (k + 1) + 1
      omega
    dsimp only [term, selectedBirthLinks, hk']
    change c.regularEmbedding (c.originalHessenbergResponse P (birthReverseIndex m k)
      (birthReverseIndex m j)) * _ = _
    rw [hra]
    have hzero : c.originalHessenbergResponse P a.succ (birthReverseIndex m j) = 0 :=
      c.originalHessenbergResponse_isUpperHessenberg P _ _ hdist
    rw [hzero, map_zero, zero_mul]
  have hcut : ∑ j ∈ Finset.range (k + 2), term j = ∑ j ∈ Finset.range (m + 1), term j := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hj'
    have hle : k + 2 ≤ j := Nat.le_of_not_gt (fun h => hj' (Finset.mem_range.mpr h))
    exact hvanish j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (by omega)
  have he : term (k + 1) = c.regularEmbedding (selectedBirthMonic c) *
      selectedBirthOutputs (hD := hD) P g (k + 1) := by
    dsimp only [term, selectedBirthLinks, hk']
    change c.regularEmbedding (c.originalHessenbergResponse P (birthReverseIndex m k)
      (birthReverseIndex m (k + 1))) * _ = _
    rw [hra, hca, c.originalHessenbergResponse_subdiagonal P a,
      selected_birth_monic_embedding]
  have hfinal := hcut.trans hz
  rw [show k + 2 = (k + 1) + 1 by rfl, Finset.sum_range_succ, he] at hfinal
  exact eq_neg_of_add_eq_zero_right hfinal

/-- Consecutive actual retained links (including the first link from the true
constant) have negative gains of the required leading phase. -/
theorem selected_birth_original_link_sign {n : ℕ} (P : Profile n)
    {k : ℕ} (hk : k < originalSelectedCount (hD := hD) P) :
    BirthLeadingPositive MonomialOrder.lex (birthPhysicalAlphabet c.top)
      (c.regularResidue (selectedBirthLinks c P (k + 1) k)) := by
  let m := originalSelectedCount (hD := hD) P
  let i := birthReverseIndex m k
  have hB : 0 < m := by omega
  let q := c.originalHessenbergTop P hB i i le_rfl
  have hq : c.top < q := by
    have hx := c.originalHessenbergDistance_gt_top P hB i i le_rfl
    rw [← c.originalHessenbergTop_coe P hB i i le_rfl] at hx
    exact_mod_cast hx
  have hdist := (c.originalHessenbergTop_coe P hB i i le_rfl).symm
  exact selected_birth_original_link_negative_leading c P (originalHessenbergRows P i)
    (originalHessenbergCols P i) q hq hdist

end OriginalSelected
end SkewRestorationBash
