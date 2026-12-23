/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitLeading
import SkewRestorationBash.LiveCapAssembly

/-!
# The leading block of a cap as a board over the lower field

A physical gap board with no column `0`, cut at a balanced position `m + 1`, has a leading block
whose raw entries use only the letters below `m`.  Its negative inverse is therefore the image of
the inverse of a square matrix over the lower field `markedCapLowerField m`, which is the form of
the live-pole consumers (`live_cap_assembly`) at width `m`.

The paper (`rs:equal-end-middle`): "On the true leading cap interval \([1,B]\), all variables in its
own proper matrix have index \(<B\), so the entire true gauge through \(B\) is regular at the
physical \(\pi\)-pole."

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The fixed-unit inclusion identifies each positive physical letter with its coherent raw. -/
theorem posRaw_physicalCoframeLetters (k : ℕ) :
    positiveRawEmbedding (physicalCoframeLetters k) = physicalLetters k := by
  by_cases hk : k = 0
  · subst k
    rw [physicalCoframeLetters_zero, map_one]
    rfl
  let j : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk⟩
  have hj : hPos k = MvPolynomial.X j := hPos_pnat j
  rw [physicalCoframeLetters, hj]
  unfold positiveRawEmbedding
  rw [IsFractionRing.lift_algebraMap]
  change algebraMap SkewCoframeRigidity.Coframe.CohRing CohField
    (SkewCoframeRigidity.Coframe.physInclude (MvPolynomial.X j)) = physicalLetters k
  rw [show SkewCoframeRigidity.Coframe.physInclude (MvPolynomial.X j) = MvPolynomial.X (j : ℕ)
      from MvPolynomial.rename_X _ _, physicalLetters, ite_eq_right hk]
  rfl

/-- The raw before the pole maps to the physical raw matrix of the coherent field. -/
theorem rawBeforePole_map_posRaw (m : ℕ) :
    (rawBeforePole m).map positiveRawEmbedding = physicalRawMatrix (m + 1) := by
  ext i j
  simp only [Matrix.map_apply, rawBeforePole, physicalRawMatrix, Shields.toeplitzLower_apply]
  split_ifs
  · exact posRaw_physicalCoframeLetters _
  · exact map_zero _

/-- **The leading block of a cap without column zero is the image of its lower-field block.** -/
theorem lowerRaw_block_map (m : ℕ) {rows cols : Finset (Fin (m + 1))} (hz : 0 ∉ cols) :
    ((Shields.toeplitzLower (livePhysicalLowerLetters m) (m + 1)).submatrix
        (capFlag rows) (capFlag cols)).map
      (positiveRawEmbedding.comp (algebraMap (markedCapLowerField m) PhysicalCoframeField)) =
      (physicalRawMatrix (m + 1)).submatrix (capFlag rows) (capFlag cols) := by
  have h1 := live_cap_lower_raw_map (w := m) (rows := rows) (cols := cols) hz
  rw [← rawBeforePole_map_posRaw, Matrix.submatrix_map, h1, Matrix.map_map]
  rfl

/-- **A square block with inverses on both sides over a field has its inverse in the image of any
subfield containing the block.**  The block and its inverse are indexed by two finite types of
the same size. -/
theorem inverse_in_image {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    {L K : Type*} [Field L] [Field K] (φ : L →+* K)
    (BL : Matrix R C L) (S : Matrix R C K) (hS : BL.map φ = S) (Inv : Matrix C R K)
    (h1 : S * Inv = 1) (h2 : Inv * S = 1) :
    ∃ Bm : Matrix C R L, BL * Bm = 1 ∧ Bm * BL = 1 ∧ Bm.map φ = Inv := by
  classical
  have hcard : Fintype.card R = Fintype.card C := by
    have a1 := Matrix.rank_mul_le_left S Inv
    have a2 := Matrix.rank_mul_le_left Inv S
    rw [h1, Matrix.rank_one] at a1
    rw [h2, Matrix.rank_one] at a2
    have b1 := Matrix.rank_le_card_width S
    have b2 := Matrix.rank_le_card_width Inv
    omega
  let e : R ≃ C := Fintype.equivOfCardEq hcard
  let M : Matrix R R L := BL.submatrix id e
  have hM : M.map φ = S.submatrix id e := by
    ext i j; simp [M, ← hS]
  have hdetS : IsUnit (S.submatrix id e).det := by
    refine Matrix.isUnit_det_of_right_inverse (B := Inv.submatrix e id) ?_
    ext i j
    have := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply] at this
    rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, id]
    rw [← this]
    exact Fintype.sum_equiv e _ _ (fun r => rfl)
  have hdet : IsUnit M.det := by
    have h : φ M.det = (M.map φ).det := RingHom.map_det φ M
    rw [hM] at h
    rw [← h] at hdetS
    rw [isUnit_iff_ne_zero] at hdetS ⊢
    intro h0
    apply hdetS
    rw [h0, map_zero]
  -- the inverse of the square block, transported to the two index types
  let Bm : Matrix C R L := fun c r => (M⁻¹) (e.symm c) r
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hMM' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hBLc : ∀ i c, BL i c = M i (e.symm c) := fun i c => by simp [M]
  have hBL : BL * Bm = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have := congrFun (congrFun hMM i) j
    rw [Matrix.mul_apply] at this
    rw [← this]
    refine Fintype.sum_equiv e.symm _ _ (fun c => ?_)
    simp only [Bm, hBLc]
  have hBL' : Bm * BL = 1 := by
    ext c c'
    rw [Matrix.mul_apply]
    have := congrFun (congrFun hMM' (e.symm c)) (e.symm c')
    rw [Matrix.mul_apply] at this
    simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [Bm, hBLc]
  have hmapS : Bm.map φ * S = 1 := by
    rw [← hS, ← Matrix.map_mul, hBL', Matrix.map_one φ (map_zero φ) (map_one φ)]
  refine ⟨Bm, hBL, hBL', ?_⟩
  calc Bm.map φ = Bm.map φ * (S * Inv) := by rw [h1, Matrix.mul_one]
    _ = (Bm.map φ * S) * Inv := by rw [Matrix.mul_assoc]
    _ = Inv := by rw [hmapS, Matrix.one_mul]

/-- **The leading block of a cap board at a balanced cut is a board over the lower field.**  If the
physical gap board `Bd` has no column `0` and balances from position `m + 1`, its negative inverse
restricted below `m + 1` is the image of the inverse of the lower-field block on the same flags. -/
theorem split_leading_lowerBoard {w m : ℕ} (hm : m ≤ w)
    (Bd : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (hz : (0 : Fin (w + 1)) ∉ Bd.cols)
    (hbal : LastComponent.bal (Bd.rows.map Fin.valEmbedding) (Bd.cols.map Fin.valEmbedding)
      (m + 1) = 0) :
    ∃ rows cols : Finset (Fin (m + 1)),
      (∀ x, x ∈ rows ↔ Fin.castLE (by omega : m + 1 ≤ w + 1) x ∈ Bd.rows) ∧
      (∀ x, x ∈ cols ↔ Fin.castLE (by omega : m + 1 ≤ w + 1) x ∈ Bd.cols) ∧
      (0 : Fin (m + 1)) ∉ cols ∧
      ∃ Bm : Matrix ↥cols ↥rows (markedCapLowerField m),
        (Shields.toeplitzLower (livePhysicalLowerLetters m) (m + 1)).submatrix
          (capFlag rows) (capFlag cols) * Bm = 1 ∧
        Bm * (Shields.toeplitzLower (livePhysicalLowerLetters m) (m + 1)).submatrix
          (capFlag rows) (capFlag cols) = 1 ∧
        ∀ (a : ↥cols) (r : ↥rows), positiveRawEmbedding (algebraMap _ PhysicalCoframeField
          (Bm a r)) = -Bd.physicalInverse (Fin.castLE (by omega : m + 1 ≤ w + 1) a.1)
            (Fin.castLE (by omega : m + 1 ≤ w + 1) r.1) := by
  classical
  have hc : m + 1 ≤ w + 1 := by omega
  have FS := gapBoard_leading_flagSolution Bd (m + 1) hc hbal
  set P' : Matrix (Fin (m + 1)) (Fin (m + 1)) CohField :=
    Bd.physicalInverse.submatrix (Fin.castLE hc) (Fin.castLE hc) with hP'
  set rows : Finset (Fin (m + 1)) := Finset.univ.filter (fun x => Fin.castLE hc x ∈ Bd.rows)
    with hrows
  set cols : Finset (Fin (m + 1)) := Finset.univ.filter (fun x => Fin.castLE hc x ∈ Bd.cols)
    with hcols
  have hr : ∀ x, x ∈ rows ↔ Fin.castLE hc x ∈ Bd.rows := fun x => by simp [hrows]
  have hcc : ∀ x, x ∈ cols ↔ Fin.castLE hc x ∈ Bd.cols := fun x => by simp [hcols]
  have hz' : (0 : Fin (m + 1)) ∉ cols := by
    rw [hcc]
    intro h
    apply hz
    have : Fin.castLE hc (0 : Fin (m + 1)) = (0 : Fin (w + 1)) := Fin.ext rfl
    rwa [this] at h
  let Sq : Matrix ↥rows ↥cols CohField := (physicalRawMatrix (m + 1)).submatrix (capFlag rows)
    (capFlag cols)
  let Inv : Matrix ↥cols ↥rows CohField := fun a r => -P' a.1 r.1
  have hsupp : ∀ i j, P' i j ≠ 0 → i ∈ cols ∧ j ∈ rows := fun i j h => by
    obtain ⟨h1, h2⟩ := FS.support i j h
    exact ⟨(hcc i).mpr h1, (hr j).mpr h2⟩
  have h1 : Sq * Inv = 1 := by
    ext r r'
    have h := FS.rows r.1 ((hr r.1).mp r.2) r'.1
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply]
    have e : ∑ a : Fin (m + 1), physicalRawMatrix (m + 1) r.1 a * P' a r'.1 =
        ∑ a ∈ cols, physicalRawMatrix (m + 1) r.1 a * P' a r'.1 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => ?_)
      by_contra hne
      exact ha ((hsupp a r'.1 (fun h0 => hne (by rw [h0, mul_zero]))).1)
    rw [e] at h
    have e2 : ∑ a ∈ cols, physicalRawMatrix (m + 1) r.1 a * P' a r'.1 =
        ∑ a : ↥cols, physicalRawMatrix (m + 1) r.1 a.1 * P' a.1 r'.1 :=
      (Finset.sum_coe_sort cols (fun a => physicalRawMatrix (m + 1) r.1 a * P' a r'.1)).symm
    rw [e2] at h
    simp only [Sq, Inv, Matrix.submatrix_apply, capFlag, Function.Embedding.coeFn_mk, mul_neg,
      Finset.sum_neg_distrib]
    rw [h, neg_neg, Matrix.one_apply, Matrix.one_apply]
    by_cases hx : r = r'
    · subst hx; simp
    · have : (r : Fin (m + 1)) ≠ r' := fun h' => hx (Subtype.ext h')
      simp [hx, this]
  have h2 : Inv * Sq = 1 := by
    ext a a'
    have h := FS.cols a'.1 ((hcc a'.1).mp a'.2) a.1
    rw [Matrix.mul_apply] at h
    rw [Matrix.mul_apply]
    have e : ∑ r : Fin (m + 1), P' a.1 r * physicalRawMatrix (m + 1) r a'.1 =
        ∑ r ∈ rows, P' a.1 r * physicalRawMatrix (m + 1) r a'.1 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun r _ hr' => ?_)
      by_contra hne
      exact hr' ((hsupp a.1 r (fun h0 => hne (by rw [h0, zero_mul]))).2)
    rw [e] at h
    have e2 : ∑ r ∈ rows, P' a.1 r * physicalRawMatrix (m + 1) r a'.1 =
        ∑ r : ↥rows, P' a.1 r.1 * physicalRawMatrix (m + 1) r.1 a'.1 :=
      (Finset.sum_coe_sort rows (fun r => P' a.1 r * physicalRawMatrix (m + 1) r a'.1)).symm
    rw [e2] at h
    simp only [Sq, Inv, Matrix.submatrix_apply, capFlag, Function.Embedding.coeFn_mk, neg_mul,
      Finset.sum_neg_distrib]
    rw [h, neg_neg, Matrix.one_apply, Matrix.one_apply]
    by_cases hx : a = a'
    · subst hx; simp
    · have : (a : Fin (m + 1)) ≠ a' := fun h' => hx (Subtype.ext h')
      simp [hx, this]
  have hS := lowerRaw_block_map m (rows := rows) hz'
  obtain ⟨Bm, hAB, hBA, hmap⟩ := inverse_in_image
    (positiveRawEmbedding.comp (algebraMap (markedCapLowerField m) PhysicalCoframeField))
    ((Shields.toeplitzLower (livePhysicalLowerLetters m) (m + 1)).submatrix (capFlag rows)
      (capFlag cols)) Sq hS Inv h1 h2
  refine ⟨rows, cols, hr, hcc, hz', Bm, hAB, hBA, fun a r => ?_⟩
  have := congrFun (congrFun hmap a) r
  simpa [Matrix.map_apply, Inv, hP', Matrix.submatrix_apply] using this

end SkewRestorationBash
