/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsLastColumnCut
import SkewRestorationBash.Exit.CellsBoardCut
import SkewRestorationBash.Exit.TerminalBlockSolveUnique

/-!
# The last column of a weak board decides its cut

The board form of `sorted_last_column_cut`: for a weak board `Z` on the physical raw matrix whose
row list contains the terminal row `w`, if the physical inverse vanishes in the column of the input
`w` at every output below `s` and is nonzero at the output `s`, the numbers of retained rows and of
retained columns below `s` are equal.  The flags are sorted by `Finset.orderIsoOfFin`, and the
inverse of the sorted board is the sorted inverse.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

/-- The physical inverse at retained flags is minus the inverse of the board. -/
theorem gap_physInv_apply {w : ℕ} (Z : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (c : Z.cols) (r : Z.rows) : Z.physicalInverse (c : Fin (w + 1)) (r : Fin (w + 1)) = -Z.inverse c r := by
  unfold OrdinaryGapBoard.physicalInverse
  rw [embedded_apply_sum, neg_inj, Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single r]
    · change (if (c : Fin (w + 1)) = (c : Fin (w + 1)) then (1 : CohField) else 0) * Z.inverse c r *
        (if (r : Fin (w + 1)) = (r : Fin (w + 1)) then (1 : CohField) else 0) = Z.inverse c r
      simp
    · intro r' _ hr'
      change (if (c : Fin (w + 1)) = (c : Fin (w + 1)) then (1 : CohField) else 0) * Z.inverse c r' *
        (if (r' : Fin (w + 1)) = (r : Fin (w + 1)) then (1 : CohField) else 0) = 0
      have : (r' : Fin (w + 1)) ≠ r := fun e => hr' (Subtype.ext e)
      simp [this]
    · simp
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun r' _ => ?_
    change (if (c' : Fin (w + 1)) = (c : Fin (w + 1)) then (1 : CohField) else 0) * Z.inverse c' r' *
        (if (r' : Fin (w + 1)) = (r : Fin (w + 1)) then (1 : CohField) else 0) = 0
    have : (c' : Fin (w + 1)) ≠ c := fun e => hc' (Subtype.ext e)
    simp [this]
  · simp

/-- The cardinality of a filter of a finset, counted along its sorted enumeration. -/
theorem card_filter_sorted {w k : ℕ} (S : Finset (Fin (w + 1))) (hS : S.card = k) (p : ℕ → Prop)
    [DecidablePred p] (c : ℕ) (hc : c ≤ k)
    (h : ∀ i : Fin k, p ((S.orderEmbOfFin hS i : Fin (w + 1)) : ℕ) ↔ i.val < c) :
    (S.filter (fun x : Fin (w + 1) => p (x : ℕ))).card = c := by
  classical
  have hmap := Finset.map_orderEmbOfFin_univ S hS
  have hf : S.filter (fun x : Fin (w + 1) => p (x : ℕ)) =
      (Finset.univ.filter (fun i : Fin k => p ((S.orderEmbOfFin hS i : Fin (w + 1)) : ℕ))).map
        (S.orderEmbOfFin hS).toEmbedding := by
    conv_lhs => rw [← hmap]
    rw [Finset.filter_map]
    rfl
  rw [hf, Finset.card_map]
  have : (Finset.univ.filter (fun i : Fin k => p ((S.orderEmbOfFin hS i : Fin (w + 1)) : ℕ))) =
      Finset.univ.filter (fun i : Fin k => i.val < c) := by
    ext i; simp [h i]
  rw [this]
  have : (Finset.univ.filter (fun i : Fin k => i.val < c)).image Fin.val = Finset.range c := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]

/-- **The last column of a weak board decides its cut, and excludes every later one.** -/
theorem gapBoard_last_column_cuts {w s : ℕ} (Z : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hw : Fin.last w ∈ Z.rows)
    (hzero : ∀ b : Fin (w + 1), b.val < s → Z.physicalInverse b (Fin.last w) = 0)
    (b0 : Fin (w + 1)) (hb0 : b0.val = s) (hne : Z.physicalInverse b0 (Fin.last w) ≠ 0) :
    (Z.rows.filter (fun i => i.val < s)).card = (Z.cols.filter (fun i => i.val < s)).card ∧
    ∀ c : ℕ, s < c → c ≤ w →
      (Z.rows.filter (fun i => i.val < c)).card ≠ (Z.cols.filter (fun i => i.val < c)).card := by
  classical
  have hcard := gapBoard_card_eq Z
  obtain ⟨n, hn⟩ : ∃ n, Z.rows.card = n + 1 :=
    ⟨Z.rows.card - 1, by have := Finset.card_pos.mpr ⟨_, hw⟩; omega⟩
  have hnC : Z.cols.card = n + 1 := hcard ▸ hn
  let eR' := Z.rows.orderIsoOfFin hn
  let eC' := Z.cols.orderIsoOfFin hnC
  let eR : Fin (n + 1) ≃ Z.rows := eR'.toEquiv
  let eC : Fin (n + 1) ≃ Z.cols := eC'.toEquiv
  let ρ : Fin (n + 1) → ℕ := fun i => ((eR i : Z.rows) : Fin (w + 1)).val
  let σ : Fin (n + 1) → ℕ := fun i => ((eC i : Z.cols) : Fin (w + 1)).val
  have hρ : StrictMono ρ := fun i j h => by
    have := eR'.strictMono h
    exact this
  have hσ : StrictMono σ := fun i j h => by
    have := eC'.strictMono h
    exact this
  -- the sorted board
  have hWB : (physToeplitz.submatrix ρ σ) * (Z.inverse.submatrix eC eR) = 1 := by
    have h1 : ((physicalRawMatrix (w + 1)).submatrix (Function.Embedding.subtype (fun x => x ∈ Z.rows))
        (Function.Embedding.subtype (fun x => x ∈ Z.cols))) * Z.inverse = 1 := Z.raw_mul_inverse
    have e : physToeplitz.submatrix ρ σ =
        ((physicalRawMatrix (w + 1)).submatrix (Function.Embedding.subtype (fun x => x ∈ Z.rows))
          (Function.Embedding.subtype (fun x => x ∈ Z.cols))).submatrix eR eC := by
      ext i j
      simp only [Matrix.submatrix_apply, ρ, σ]
      rw [physToeplitz_apply]
      rfl
    rw [e, Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]
  have hinv : (physToeplitz.submatrix ρ σ)⁻¹ = Z.inverse.submatrix eC eR :=
    Matrix.inv_eq_right_inv hWB
  have hdet : (physToeplitz.submatrix ρ σ).det ≠ 0 :=
    (isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse hWB))
  -- the terminal row is the last sorted row
  have hmax : eR (Fin.last n) = ⟨Fin.last w, hw⟩ := by
    apply Subtype.ext
    have h1 := Finset.orderEmbOfFin_last hn (by omega)
    have h2 : Z.rows.max' ⟨_, hw⟩ = Fin.last w :=
      le_antisymm (Finset.max'_le _ _ _ fun y _ => Fin.le_last y) (Finset.le_max' _ _ hw)
    have h3 : ((eR (Fin.last n) : Z.rows) : Fin (w + 1)) = Z.rows.orderEmbOfFin hn ⟨n + 1 - 1, by omega⟩ := by
      rw [show ((eR (Fin.last n) : Z.rows) : Fin (w + 1)) = ((eR' (Fin.last n) : Z.rows) : Fin (w + 1)) from rfl, Finset.coe_orderIsoOfFin_apply]; rfl
    rw [h3, h1]
    exact h2
  have hzero' : ∀ i, σ i < s → (physToeplitz.submatrix ρ σ)⁻¹ i (Fin.last n) = 0 := by
    intro i hi
    rw [hinv]
    simp only [Matrix.submatrix_apply, hmax]
    have := hzero (eC i : Fin (w + 1)) hi
    rw [gap_physInv_apply Z (eC i) ⟨Fin.last w, hw⟩, neg_eq_zero] at this
    exact this
  have hb0C : b0 ∈ Z.cols := by
    by_contra hb
    exact hne (Z.output_absent hb)
  obtain ⟨i0, hi0⟩ : ∃ i0, eC i0 = ⟨b0, hb0C⟩ := ⟨eC.symm ⟨b0, hb0C⟩, by simp⟩
  have hσi0 : σ i0 = s := by simp only [σ, hi0]; exact hb0
  have hne' : (physToeplitz.submatrix ρ σ)⁻¹ i0 (Fin.last n) ≠ 0 := by
    rw [hinv]
    simp only [Matrix.submatrix_apply, hmax, hi0]
    intro h0
    apply hne
    have := gap_physInv_apply Z ⟨b0, hb0C⟩ ⟨Fin.last w, hw⟩
    simp only at this
    rw [this, h0, neg_zero]
  obtain ⟨c, hc1, hc2⟩ := sorted_last_column_cut ρ σ hρ hσ hdet s hzero' i0 hσi0 hne'
  set c0 := min c (n + 1) with hc0
  have eρ : ∀ i : Fin (n + 1), ((Z.rows.orderEmbOfFin hn i : Fin (w + 1)) : ℕ) = ρ i := fun i => by
    simp only [ρ]
    exact (congrArg Fin.val (Finset.coe_orderIsoOfFin_apply Z.rows hn i)).symm
  have eσ : ∀ i : Fin (n + 1), ((Z.cols.orderEmbOfFin hnC i : Fin (w + 1)) : ℕ) = σ i := fun i => by
    simp only [σ]
    exact (congrArg Fin.val (Finset.coe_orderIsoOfFin_apply Z.cols hnC i)).symm
  have hρc : ∀ i : Fin (n + 1), ((Z.rows.orderEmbOfFin hn i : Fin (w + 1)) : ℕ) < s ↔ i.val < c0 := by
    intro i
    have hi := i.isLt
    rw [eρ i, hc2 i]
    constructor <;> intro h <;> omega
  have hσc : ∀ i : Fin (n + 1), ((Z.cols.orderEmbOfFin hnC i : Fin (w + 1)) : ℕ) < s ↔ i.val < c0 := by
    intro i
    have hi := i.isLt
    rw [eσ i, hc1 i]
    constructor <;> intro h <;> omega
  have h1 := card_filter_sorted Z.rows hn (fun m => m < s) c0 (by omega) hρc
  have h2 := card_filter_sorted Z.cols hnC (fun m => m < s) c0 (by omega) hσc
  refine ⟨h1.trans h2.symm, fun c' hsc hcw hcount => ?_⟩
  obtain ⟨cσ, hcσle, hcσ⟩ := exists_cut_index σ hσ c'
  obtain ⟨cρ, hcρle, hcρ⟩ := exists_cut_index ρ hρ c'
  have hρ' : ∀ i : Fin (n + 1),
      ((Z.rows.orderEmbOfFin hn i : Fin (w + 1)) : ℕ) < c' ↔ i.val < cρ := fun i => by
    rw [eρ i]; exact hcρ i
  have hσ' : ∀ i : Fin (n + 1),
      ((Z.cols.orderEmbOfFin hnC i : Fin (w + 1)) : ℕ) < c' ↔ i.val < cσ := fun i => by
    rw [eσ i]; exact hcσ i
  have k1 := card_filter_sorted Z.rows hn (fun m => m < c') cρ (by omega) hρ'
  have k2 := card_filter_sorted Z.cols hnC (fun m => m < c') cσ (by omega) hσ'
  have hk : cρ = cσ := k1.symm.trans (hcount.trans k2)
  have hnlast : ρ (Fin.last n) = w := by
    simp only [ρ, hmax]
    rfl
  have hkn : cσ ≤ n := by
    by_contra h
    have := (hcρ (Fin.last n)).mpr (by simp only [Fin.val_last]; omega)
    rw [hnlast] at this
    omega
  exact sorted_no_inner_cut ρ σ hρ hσ hdet i0 s hσi0 hne' c' hsc cσ hkn hcσ (hk ▸ hcρ)

/-- **The last column of a weak board decides its cut.** -/
theorem gapBoard_cut_of_last_column {w s : ℕ} (Z : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hw : Fin.last w ∈ Z.rows)
    (hzero : ∀ b : Fin (w + 1), b.val < s → Z.physicalInverse b (Fin.last w) = 0)
    (b0 : Fin (w + 1)) (hb0 : b0.val = s) (hne : Z.physicalInverse b0 (Fin.last w) ≠ 0) :
    (Z.rows.filter (fun i => i.val < s)).card = (Z.cols.filter (fun i => i.val < s)).card :=
  (gapBoard_last_column_cuts Z hw hzero b0 hb0 hne).1

end SkewRestorationBash
