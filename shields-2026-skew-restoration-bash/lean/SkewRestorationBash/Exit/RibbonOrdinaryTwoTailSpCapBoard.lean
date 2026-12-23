/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CentralGapBoardWindow
import SkewRestorationBash.Exit.CellsMateDerivative
import SkewRestorationBash.Exit.RibbonLiveWindowNative
import SkewRestorationBash.Exit.RibbonOrdinaryAsymZeroPencil

/-!
# The first window of an original read is a literal cap board

The first window of the whole inverse of a diagram with the ordinary grid cuts is the physical
inverse of a literal board over `physicalRawMatrix (w + 1)`, and the Toeplitz multiplier of the
whole creation coefficients, the cap gauge, is the creation column of that board.  This is the
actual cap against which the live and zero boards of every later window are compared.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The whole proper rows and columns have square cuts wherever the diagram has a physical one. -/
theorem tts_square_cut_embeddings (D : Diagram) {n : ℕ}
    (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {x : ℕ}
    (hc : HasPhysicalSquareCutBefore D x) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hD i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hD i).val) x := by
  intro i
  obtain ⟨hr, hc'⟩ := link'_embedding_positions D hD i
  change (wholeProperRows (cellProfile D).2 hD i).val < x ↔
    (wholeProperCols (cellProfile D).2 hD i).val < x
  rw [hr, hc']
  exact hc i

theorem tts_gridLabel_zero_iff {p w : ℕ} (hp : 0 < p) (hw : w < p) (z : ℕ) :
    gridLabel p w z = 0 ↔ z < w + 1 := by
  unfold gridLabel
  by_cases hzw : z < w + 1
  · have hzp : z < p := by omega
    have h0 : z / p = 0 := Nat.div_eq_of_lt hzp
    have hm : z % p = z := Nat.mod_eq_of_lt hzp
    simp only [h0, hm]
    constructor
    · intro _; exact hzw
    · intro _; split_ifs <;> omega
  · refine ⟨fun h => ?_, fun h => absurd h hzw⟩
    exfalso
    by_cases hd : z / p = 0
    · have hzp : z < p := (Nat.div_eq_zero_iff.mp hd).resolve_left (by omega)
      have hm : z % p = z := Nat.mod_eq_of_lt hzp
      simp only [hd, hm] at h
      split_ifs at h <;> omega
    · split_ifs at h <;> omega

/-- **The cap board.** -/
theorem tts_cap_board {H : Diagram} {N M p w : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (hM : 0 < M) (cH : OrdinaryRibbonGridCuts H M p w) :
    ∃ (hg : wholeCreationCoefficients (cellProfile H).2 hT 0 = 1)
      (C : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
      (h0 : 0 + (w + 1) ≤ N + 1),
      (∀ x : Fin (w + 1), (x ∈ C.rows ↔ strideWindow h0 x ∈
          Set.range (wholeProperRows (cellProfile H).2 hT)) ∧
        (x ∈ C.cols ↔ strideWindow h0 x ∈ Set.range (wholeProperCols (cellProfile H).2 hT))) ∧
      (emptyRibbonPhysicalQ H hT).submatrix (strideWindow h0) (strideWindow h0) =
        normalizedInverse (toeplitzGaugeUnit (w + 1) hg) C.physicalInverse ∧
      (toeplitzGaugeUnit (w + 1) hg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
          Pi.single 0 1 =
        creationColumn C.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1) := by
  have hp : 0 < p := by omega
  have h0 : 0 + (w + 1) ≤ N + 1 := by
    have : 1 * p ≤ M * p := Nat.mul_le_mul_right p hM
    omega
  obtain ⟨hg, S, r, c, V, iAB, iBA, hR, hC, hQ, -, -⟩ :=
    link_window_data' H hT (t := 0) (d := w + 1) h0 (fun i => by simp)
      (by simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 hM)
  obtain ⟨hAB, hBA⟩ := whole_proper_inverse_laws (cellProfile H).2 hT
  have hcut0 : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile H).2 hT i).val)
      (fun i => (wholeProperCols (cellProfile H).2 hT i).val) 0 := fun i => by simp
  have hcut1 : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile H).2 hT i).val)
      (fun i => (wholeProperCols (cellProfile H).2 hT i).val) (0 + (w + 1)) :=
    tts_square_cut_embeddings H hT (by simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 hM)
  obtain ⟨C, hCinv, hCr, hCc⟩ := central_gap_board_of_physical_cuts (a := 0) (d := w) h0
    (wholeProperRows (cellProfile H).2 hT) (wholeProperCols (cellProfile H).2 hT)
    (wholeProperInverse (cellProfile H).2) hAB hBA hcut0 hcut1
  let D := gapBoardOfEmb2 (physicalRawMatrix (w + 1)) r c V iAB iBA
  have hDflags : D.rows = C.rows ∧ D.cols = C.cols := by
    constructor
    · ext x
      change x ∈ Finset.univ.image r ↔ _
      rw [hCr x, ← hR x]
      simp
    · ext x
      change x ∈ Finset.univ.image c ↔ _
      rw [hCc x, ← hC x]
      simp
  have hDC : D.physicalInverse = C.physicalInverse := by
    have h1 := normalized_inverse_eq_of_board_flags D C (1 : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) hDflags.1 hDflags.2
    simpa [normalizedInverse] using h1
  refine ⟨hg, C, h0, fun x => ⟨hCr x, hCc x⟩, ?_, ?_⟩
  · rw [hQ, ← hDC, gapBoardOfEmb2_physicalInverse]
  · funext k
    have hk := k.isLt
    have hkn : k.val < N + 1 := by omega
    have hb := cells_mate_coframe_block0 hT hN hw cH k.val (by omega) hkn
    have hgk : (toeplitzGaugeUnit (w + 1) hg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
        Pi.single 0 1 = fun k : Fin (w + 1) => wholeCreationCoefficients (cellProfile H).2 hT k.val := by
      rw [Matrix.mulVec_single_one]
      funext i
      change Shields.toeplitzLower (wholeCreationCoefficients (cellProfile H).2 hT) (w + 1) i 0 = _
      rw [Shields.toeplitzLower_apply]
      simp
    rw [hgk]
    have hpw : ∀ z : Fin (w + 1), (physicalRawMatrix (w + 1) *ᵥ (Pi.single 0 1 : Fin (w + 1) → CohField)) z =
        physicalRawMatrix (N + 1) (strideWindow h0 z) 0 := by
      intro z
      rw [Matrix.mulVec_single_one]
      change physicalRawMatrix (w + 1) z 0 = _
      rw [physical_raw_matrix_apply, physical_raw_matrix_apply]
      simp [strideWindow]
    have hsum : ∑ z : Fin (w + 1), C.physicalInverse k z *
          (physicalRawMatrix (w + 1) *ᵥ (Pi.single 0 1 : Fin (w + 1) → CohField)) z =
        ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => gridLabel p w z.val = 0),
          embeddedNegativeInverse (wholeProperRows (cellProfile H).2 hT)
            (wholeProperCols (cellProfile H).2 hT) (wholeProperInverse (cellProfile H).2)
            ⟨k.val, hkn⟩ z * physicalRawMatrix (N + 1) z 0 := by
      have hfilter : Finset.univ.filter (fun z : Fin (N + 1) => gridLabel p w z.val = 0) =
          Finset.univ.image (strideWindow h0) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        rw [tts_gridLabel_zero_iff hp hw]
        constructor
        · intro hy
          exact ⟨⟨y.val, hy⟩, Fin.ext (by simp [strideWindow])⟩
        · rintro ⟨z, rfl⟩
          have := z.isLt
          change 0 + z.val < w + 1
          omega
      have hinj : Function.Injective (strideWindow h0) := by
        intro a b hab
        apply Fin.ext
        have := congrArg Fin.val hab
        change 0 + a.val = 0 + b.val at this
        omega
      rw [hfilter, Finset.sum_image (fun a _ b _ hab => hinj hab)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hk0 : strideWindow h0 k = ⟨k.val, hkn⟩ := Fin.ext (by simp [strideWindow])
      rw [hpw z, hCinv, Matrix.submatrix_apply, hk0]
    unfold creationColumn
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, hsum]
    show wholeCreationCoefficients (cellProfile H).2 hT k.val = _
    rw [hb]
    simp only [Pi.single_apply]
    congr 1
    by_cases h : k.val = 0
    · have hk : k = 0 := Fin.ext h
      rw [if_pos h, if_pos hk]
    · have hk : k ≠ 0 := fun hk => h (by rw [hk]; rfl)
      rw [if_neg h, if_neg hk]

end SkewRestorationBash
