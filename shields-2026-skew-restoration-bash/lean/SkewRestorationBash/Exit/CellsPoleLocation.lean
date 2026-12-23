/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsBitOneFlags
import SkewRestorationBash.Exit.CellsTableBoards
import SkewRestorationBash.Exit.CellsRotateWords
import SkewRestorationBash.LivePoleInventory
import SkewRestorationBash.OrdinaryNoTailsPanelAffine

/-!
# The pole location of the one table's corner

`rs:terminal-high-blocks` (via `a19initial:corner-pole`): "entry \((0,w)\) is either zero or
\(-1/(h_w-\alpha)\) over \(K=\mathbb Q(h_1,\ldots,h_{w-1})\), according as the complete board is not
or is a single connected full-span component."  The complete board of the one table of a native
read carries both endpoint flags and its minor (last row and column zero removed) is a board, so
it is a single connected component of full span, and its corner is the negative reciprocal of an
affine monic with a root in the lower field.

* `pole_corner_of_minor_board`: for a board of the physical raw matrix with both endpoint flags
  whose minor is a board, the physical inverse corner is `-(noTailTopEval w (X - C α))⁻¹` with
  `α` in the lower field.
* `pole_location_of_one_table`: the hypothesis `hχ` of `bit_one_flags`, for the pair data of a
  frame.
* `bit_one_flags_of_frame`: `bit_one_flags` with that hypothesis discharged.
-/

open scoped Matrix BigOperators Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

/-- Two matrices that are mutually inverse have square index types of equal cardinality. -/
private theorem pole_card_eq_of_mul_eq_one {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n K) (B : Matrix n m K)
    (h1 : A * B = 1) (h2 : B * A = 1) : Fintype.card m = Fintype.card n := by
  have e : (n → K) ≃ₗ[K] (m → K) := LinearEquiv.ofLinearMap A.mulVecLin B.mulVecLin
    (by apply LinearMap.ext; intro v; simp [Matrix.mulVec_mulVec, h1])
    (by apply LinearMap.ext; intro v; simp [Matrix.mulVec_mulVec, h2])
  have h := e.finrank_eq
  simpa [Module.finrank_fintype_fun_eq_card] using h.symm

/-- The embedding of a finite set listed in order, followed by one extra point outside it. -/
private def poleAnchored {ι : Type*} [DecidableEq ι] {n : ℕ} (S : Finset ι) (a : ι) (ha : a ∉ S)
    (e : Fin n ≃ S) : Fin n ⊕ Unit ↪ ι :=
  ⟨Sum.elim (fun i => (e i : ι)) (fun _ => a), by
    rintro (i | ⟨⟩) (j | ⟨⟩) h
    · exact congrArg Sum.inl (e.injective (Subtype.ext h))
    · have h' : (e i : ι) = a := h
      exact absurd (h' ▸ (e i).2) ha
    · have h' : (e j : ι) = a := h.symm
      exact absurd (h' ▸ (e j).2) ha
    · rfl⟩

private theorem pole_anchored_range {ι : Type*} [DecidableEq ι] {n : ℕ} (S : Finset ι)
    (a : ι) (ha : a ∉ S) (e : Fin n ≃ S) :
    Set.range (poleAnchored S a ha e) = ↑(insert a S) := by
  ext x
  constructor
  · rintro ⟨(i | ⟨⟩), rfl⟩
    · exact Finset.mem_insert_of_mem (e i).2
    · exact Finset.mem_insert_self _ _
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨Sum.inr (), rfl⟩
    · exact ⟨Sum.inl (e.symm ⟨x, hx⟩), by
        change ((e (e.symm ⟨x, hx⟩) : S) : ι) = x
        rw [Equiv.apply_symm_apply]⟩

private theorem pole_top_affine_is_constant {w : ℕ} (i j : Fin (w + 1))
    (h : i.val < w ∨ 0 < j.val) :
    affineHeadRaw w (livePhysicalLowerLetters w) i j =
      Polynomial.C (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1) i j) := by
  by_cases hji : j.val ≤ i.val
  · have hi := i.isLt
    have hd : i.val - j.val ≠ w := by rcases h with h | h <;> omega
    simp [affineHeadRaw, hji, hd]
  · simp [affineHeadRaw, hji]

private theorem pole_physical_entry {w : ℕ} (i j : Fin (w + 1)) (h : i.val < w ∨ 0 < j.val) :
    physicalRawMatrix (w + 1) i j = noTailTopEval w (Polynomial.C
      (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1) i j)) := by
  have he := congrFun (congrFun (no_tail_full_eval w) i) j
  rw [← he, Matrix.map_apply, pole_top_affine_is_constant i j h]

private theorem pole_bordered_eq {w n : ℕ} (r c : Fin n ⊕ Unit ↪ Fin (w + 1)) :
    ((affineHeadRaw w (livePhysicalLowerLetters w)).submatrix r c).map (noTailTopEval w) =
      (physicalRawMatrix (w + 1)).submatrix r c := by
  rw [← Matrix.submatrix_map, no_tail_full_eval]

private theorem pole_range_gap {w : ℕ} (S : Finset (Fin (w + 1))) :
    Set.range (Function.Embedding.subtype (fun x => x ∈ S)) = ↑S := by
  ext x
  simp

/-- **The corner of a board with both endpoint flags and a minor board.**  Let `W` be a board of the
physical raw matrix carrying the last row and the column at position zero, such that the minor
removing them is a board.  Then the physical corner entry `(0, w)` of `W` is the negative
reciprocal of an affine monic `h_w - α` with `α` in the lower field `ℚ(h_1, …, h_{w-1})`.

This is `a19initial:corner-pole` for a single connected full-span component: the minor being a
board is its connectedness. -/
theorem pole_corner_of_minor_board {w : ℕ} (hw : 0 < w)
    (W P : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hrow : Fin.last w ∈ W.rows) (hcol : (0 : Fin (w + 1)) ∈ W.cols)
    (hprr : P.rows = W.rows.erase (Fin.last w)) (hprc : P.cols = W.cols.erase 0) :
    ∃ α : markedCapLowerField w,
      W.physicalInverse 0 (Fin.last w) =
        -(noTailTopEval w (Polynomial.X - Polynomial.C α))⁻¹ := by
  classical
  have hlast : Fin.last w ∉ P.rows := by
    rw [hprr]; exact Finset.notMem_erase _ _
  have hzero : (0 : Fin (w + 1)) ∉ P.cols := by
    rw [hprc]; exact Finset.notMem_erase _ _
  have hcard : P.cols.card = P.rows.card := by
    have h := pole_card_eq_of_mul_eq_one _ P.inverse P.raw_mul_inverse P.inverse_mul_raw
    simpa using h.symm
  let n := P.rows.card
  let eR : Fin n ≃ P.rows := (P.rows.orderIsoOfFin rfl).toEquiv
  let eC : Fin n ≃ P.cols := (P.cols.orderIsoOfFin hcard).toEquiv
  let rows' : Fin n ⊕ Unit ↪ Fin (w + 1) := poleAnchored P.rows (Fin.last w) hlast eR
  let cols' : Fin n ⊕ Unit ↪ Fin (w + 1) := poleAnchored P.cols 0 hzero eC
  have hr' : rows' (Sum.inr ()) = Fin.last w := rfl
  have hc' : cols' (Sum.inr ()) = 0 := rfl
  let e := noTailTopEval w
  have he : Function.Injective e :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  let f : markedCapLowerField w →+* CohField := e.comp Polynomial.C
  let A : Matrix (Fin n) (Fin n) (markedCapLowerField w) :=
    (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (rows' ∘ Sum.inl) (cols' ∘ Sum.inl)
  have hphys := no_tail_full_eval w
  -- the proper block of the lower Toeplitz matrix is the physical minor
  have hAmap : A.map f = (physicalRawMatrix (w + 1)).submatrix
      (fun i => (eR i : Fin (w + 1))) (fun j => (eC j : Fin (w + 1))) := by
    apply Matrix.ext
    intro i j
    have hi : (eR i : Fin (w + 1)).val < w := by
      have hne : (eR i : Fin (w + 1)) ≠ Fin.last w := fun h => hlast (h ▸ (eR i).2)
      have h3 := (eR i : Fin (w + 1)).isLt
      have : (eR i : Fin (w + 1)).val ≠ w := fun h => hne (Fin.ext (by simpa using h))
      omega
    rw [Matrix.map_apply, Matrix.submatrix_apply]
    exact (pole_physical_entry _ _ (Or.inl hi)).symm
  -- its determinant is nonzero
  have hdetM : ((physicalRawMatrix (w + 1)).submatrix
      (fun i => (eR i : Fin (w + 1))) (fun j => (eC j : Fin (w + 1)))).det ≠ 0 := by
    have hraw : (physicalRawMatrix (w + 1)).submatrix
        (Function.Embedding.subtype (fun x => x ∈ P.rows))
        (Function.Embedding.subtype (fun x => x ∈ P.cols)) * P.inverse = 1 :=
      P.raw_mul_inverse
    have h2 := Matrix.submatrix_mul_equiv ((physicalRawMatrix (w + 1)).submatrix
        (Function.Embedding.subtype (fun x => x ∈ P.rows))
        (Function.Embedding.subtype (fun x => x ∈ P.cols))) P.inverse eR eC eR
    rw [hraw, Matrix.submatrix_one_equiv] at h2
    exact Matrix.det_ne_zero_of_right_inverse h2
  have hdetA : A.det ≠ 0 := by
    intro h0
    apply hdetM
    rw [← hAmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have hV : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdetA)
  -- the corner of the bordered inverse
  have hcorner := spanning_live_corner e he 1 (by simp) (livePhysicalLowerLetters w)
    rows' cols' hr' hc' A⁻¹ hV
  rw [normalized_live_corner e 1 (by simp)] at hcorner
  -- the bordered matrix is invertible at the physical top raw
  have hJunit : IsUnit (((affineHeadRaw w (livePhysicalLowerLetters w)).submatrix rows'
      cols').map e).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
    intro hz
    have hm := (affine_head_det_map_eq_zero_iff e (livePhysicalLowerLetters w) rows' cols'
      hr' hc' A⁻¹ hV).mp hz
    have h0 := he (hm.trans (map_zero e).symm)
    have h1 := congrArg (fun Q : (markedCapLowerField w)[X] => Q.coeff 1) h0
    simp at h1
  have hAB' : (physicalRawMatrix (w + 1)).submatrix rows' cols' *
      (((affineHeadRaw w (livePhysicalLowerLetters w)).submatrix rows' cols').map e)⁻¹ = 1 := by
    rw [← pole_bordered_eq rows' cols']
    exact Matrix.mul_nonsing_inv _ hJunit
  have hWr : insert (Fin.last w) P.rows = W.rows := by
    rw [hprr]; exact Finset.insert_erase hrow
  have hWc : insert (0 : Fin (w + 1)) P.cols = W.cols := by
    rw [hprc]; exact Finset.insert_erase hcol
  have hrng : Set.range (Function.Embedding.subtype (fun x => x ∈ W.rows)) = Set.range rows' := by
    rw [pole_range_gap, pole_anchored_range, hWr]
  have hcng : Set.range (Function.Embedding.subtype (fun x => x ∈ W.cols)) = Set.range cols' := by
    rw [pole_range_gap, pole_anchored_range, hWc]
  have hlink : W.physicalInverse = embeddedNegativeInverse rows' cols'
      (((affineHeadRaw w (livePhysicalLowerLetters w)).submatrix rows' cols').map e)⁻¹ :=
    embedded_inverse_eq_of_flag_ranges (Function.Embedding.subtype _)
      (Function.Embedding.subtype _) rows' cols' (physicalRawMatrix (w + 1)) W.inverse _
      W.inverse_mul_raw hAB' hrng hcng
  exact ⟨liveSchurRoot (livePhysicalLowerLetters w) rows' cols' A⁻¹, by rw [hlink]; exact hcorner⟩

/-- **The pole location of the one table.**  The corner entry of the one table of a native read is
the negative reciprocal of an affine monic \(h_w - \alpha\) with \(\alpha\) in the lower field,
so \(\chi = -(\text{corner})^{-1}\) of the pair data of a frame is that monic.  The one table
carries the last row and the column at position zero (`one_table_extremes`), and the minor
removing them is a board (`exists_minor_board`), so the one table is a single connected component
of full span. -/
theorem pole_location_of_one_table {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hw1 : 1 ≤ η.width) {C H : Diagram}
    (D : CellsFrameNativeCore2 η s t C H) :
    ∃ α : markedCapLowerField η.width,
      noTailTopEval η.width (Polynomial.X - Polynomial.C α) = D.pd.χ := by
  classical
  have hne := phases_ne_of_mixed hη hph
  obtain ⟨P, hP⟩ := exists_minor_board hη hph hne (w := η.width) rfl
  obtain ⟨hc0, hrw⟩ := one_table_extremes hη hph
  have hrow : Fin.last η.width ∈ D.N.one.rows := by
    refine (D.tableO (Fin.last η.width)).1.mpr ?_
    have h2 : nativeGridRowWord η s t (η.width : ℤ) 1 1 = 1 := hrw
    simpa using h2
  have hcol : (0 : Fin (η.width + 1)) ∈ D.N.one.cols := by
    refine (D.tableO 0).2.mpr ?_
    simpa using hc0
  obtain ⟨α, hα⟩ := pole_corner_of_minor_board (by omega) D.N.one P hrow hcol
    (by
      ext i
      rw [Finset.mem_erase, (hP i).1, (D.tableO i).1]
      have : (i = Fin.last η.width) ↔ ((i.val : ℤ) = (η.width : ℤ)) := by
        rw [Fin.ext_iff]; simp
      simp only [ne_eq, this])
    (by
      ext i
      rw [Finset.mem_erase, (hP i).2, (D.tableO i).2]
      have : (i = 0) ↔ ((i.val : ℤ) = 0) := by rw [Fin.ext_iff]; simp
      simp only [ne_eq, this])
  refine ⟨α, ?_⟩
  have h := hα.symm.trans D.pd.hl
  exact inv_injective (neg_injective h)

/-- **`bit_one_flags` with the pole location discharged.**  The head flags at a grid with a source
bit one, from the data of a frame alone. -/
theorem bit_one_flags_of_frame {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) (hw1 : 1 ≤ η.width) {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (D : CellsFrameNativeCore2 η s t C H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) :
    ∀ {n g : ℕ} (_hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (_hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)), 1 ≤ g → g < span C →
      FreeAt (η.compose C) η.period.toNat η.width g →
      FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
      FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
      Xw C (g : ℤ) = 1 ∨ Xw (rotate C) (g : ℤ) = 1 → HeadFlagsAt H D.N g η.period.toNat :=
  bit_one_flags hη hph hq hw1 hC hH D (pole_location_of_one_table hη hph hw1 D) hwhole

end

end SkewRestorationBash

