-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/FirstGradeBoards.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/FirstGradeBoards.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/FirstGradeBoards.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.FirstGradeStatement
import SkewCofactorIndependence.CornerMinors
import SkewCoframeRigidity.UnitRestoration.UnitCore

/-!
# The replaced boards of a zero-free core are feasible

Formalizes `shields-2026-skew-ribbon-recognition.tex`, the nonvanishing of the two cofactors in the
second case of the proof of `ph:first-grade`: replacing an actual boundary of the zero-free core
`B` of a connected diagram `D` by a unit value `z` of `D` gives a feasible weak Jacobi-Trudi board,
whose determinant is nonzero.

* `xBoard_det_ne_zero`: a board `det (x_{u_i - v_j})` in letters with no zero index is nonzero as
  soon as the counting condition `#{v ≥ t} ≤ #{u > t}` holds for every `t`; the lists need not be
  sorted.
* `count_col_le_row`, `mem_unit_of_count_eq`: in a connected diagram `#{Y ≥ t} ≤ #{X > t}`, with
  equality at `t > 0` and `#{X > t} ≥ 1` only at a unit value `t`.
* `colReplaced_det_ne_zero`, `rowReplaced_det_ne_zero`: the core with its column `0` replaced by
  `z`, or with its row `M` replaced by `z`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewCofactorIndependence SkewCoframeRigidity.UnitRestoration Finset Matrix

/-! ### Zero-free boards -/

/-- The letter `x_ℓ` for `ℓ > 0`, and zero otherwise. -/
noncomputable def xLetter (ℓ : ℤ) : CoordRing :=
  if h : 0 < ℓ then MvPolynomial.X (some ⟨ℓ.toNat, by omega⟩) else 0

/-- The embedding `h_k ↦ x_k` of the complete ring into the coordinate ring. -/
noncomputable def embX : CompleteRing →ₐ[ℚ] CoordRing := MvPolynomial.rename some

theorem embX_injective : Function.Injective embX :=
  MvPolynomial.rename_injective _ (Option.some_injective _)

theorem embX_complete {ℓ : ℤ} (h : ℓ ≠ 0) : embX (complete ℓ) = xLetter ℓ := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [complete_of_neg h, map_zero, xLetter, dif_neg (by omega)]
  · rw [complete_of_pos h, xLetter, dif_pos h, embX]
    exact MvPolynomial.rename_X _ _

/-- The board `(x_{u_i - v_j})`. -/
noncomputable def xBoard {k : ℕ} (u v : Fin k → ℤ) : Matrix (Fin k) (Fin k) CoordRing :=
  Matrix.of fun i j => xLetter (u i - v j)

theorem exists_sort_strictAnti {k : ℕ} (w : Fin k → ℤ) (hw : Function.Injective w) :
    ∃ σ : Equiv.Perm (Fin k), StrictAnti (w ∘ σ) := by
  refine ⟨Tuple.sort (fun i => -w i), fun a b hab => ?_⟩
  have h1 := Tuple.monotone_sort (fun i => -w i) hab.le
  have h2 : Tuple.sort (fun i => -w i) a ≠ Tuple.sort (fun i => -w i) b :=
    fun h => hab.ne ((Tuple.sort _).injective h)
  have h3 := hw.ne h2
  simp only [Function.comp] at h1 ⊢
  have := neg_le_neg_iff.mp h1
  exact lt_of_le_of_ne this (Ne.symm h3)

theorem card_filter_image {k : ℕ} {w : Fin k → ℤ} (hw : Function.Injective w) (p : ℤ → Prop)
    [DecidablePred p] : (univ.filter fun j => p (w j)).card = ((univ.image w).filter p).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ hw]

/-- The counting criterion for a sorted pair of lists. -/
theorem lt_of_count {k : ℕ} {u w : Fin k → ℤ} (hu : StrictAnti u) (hw : StrictAnti w)
    (h : ∀ t, (univ.filter fun j => t ≤ w j).card ≤ (univ.filter fun i => t < u i).card)
    (i : Fin k) : w i < u i := by
  by_contra hle
  push Not at hle
  have h1 : Iic i ⊆ univ.filter fun j => w i ≤ w j := fun j hj => by
    rw [mem_Iic] at hj; simp [hw.antitone hj]
  have h2 : (univ.filter fun l => w i < u l) ⊆ Iio i := fun l hl => by
    simp only [mem_filter, mem_univ, true_and] at hl
    rw [mem_Iio]
    by_contra hli
    push Not at hli
    have := hu.antitone hli
    omega
  have c1 := card_le_card h1
  have c2 := card_le_card h2
  have := h (w i)
  rw [Fin.card_Iic] at c1
  rw [Fin.card_Iio] at c2
  omega

/-- **Feasible zero-free boards are nonzero.** -/
theorem xBoard_det_ne_zero {k : ℕ} (u v : Fin k → ℤ) (hu : Function.Injective u)
    (hv : Function.Injective v) (hne : ∀ i j, u i ≠ v j)
    (hcount : ∀ t, ((univ.image v).filter (t ≤ ·)).card ≤ ((univ.image u).filter (t < ·)).card) :
    (xBoard u v).det ≠ 0 := by
  obtain ⟨σ, hσ⟩ := exists_sort_strictAnti u hu
  obtain ⟨τ, hτ⟩ := exists_sort_strictAnti v hv
  have hb : xBoard u v = (betaBoard u v).map embX := by
    ext i j
    simp [xBoard, betaBoard, embX_complete (sub_ne_zero.mpr (hne i j))]
  have himσ : univ.image (u ∘ σ) = univ.image u := by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  have himτ : univ.image (v ∘ τ) = univ.image v := by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  have hsorted : (betaBoard (u ∘ σ) (v ∘ τ)).det ≠ 0 := by
    refine betaBoard_det_ne_zero _ _ hσ hτ fun i => (lt_of_count hσ hτ (fun t => ?_) i).le
    rw [card_filter_image hτ.injective (t ≤ ·), card_filter_image hσ.injective (t < ·), himσ, himτ]
    exact hcount t
  have hperm : betaBoard (u ∘ σ) (v ∘ τ) = ((betaBoard u v).submatrix σ id).submatrix id τ := by
    ext; rfl
  rw [hperm, det_permute', det_permute] at hsorted
  rw [hb, show (betaBoard u v).map embX = (embX : CompleteRing →+* CoordRing).mapMatrix
    (betaBoard u v) from rfl, ← RingHom.map_det]
  intro h0
  apply hsorted
  rw [show (betaBoard u v).det = 0 from embX_injective (by rw [map_zero]; exact h0)]
  ring

/-! ### Counting in a connected diagram -/

section Counting

variable {N : ℕ} (D : BetaDiagram N)

/-- The row values, the column values, and the unit values. -/
noncomputable def rowVals : Finset ℤ := univ.image D.row
noncomputable def colVals : Finset ℤ := univ.image D.col
noncomputable def unitVals' : Finset ℤ := rowVals D ∩ colVals D

theorem count_col_le_row (t : ℤ) :
    ((colVals D).filter (t ≤ ·)).card ≤ ((rowVals D).filter (t < ·)).card := by
  unfold colVals rowVals
  rw [← card_filter_image D.col_strictAnti.injective,
    ← card_filter_image D.row_strictAnti.injective]
  refine card_le_card fun j hj => ?_
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact lt_of_le_of_lt hj (D.row_nonempty j)

end Counting

theorem mem_unit_of_count_eq {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.Connected)
    (hn : D.col (Fin.last n) = 0) {t : ℤ} (ht : 0 < t)
    (heq : ((colVals D).filter (t ≤ ·)).card = ((rowVals D).filter (t < ·)).card)
    (hpos : 1 ≤ ((rowVals D).filter (t < ·)).card) : t ∈ unitVals' D := by
  unfold colVals rowVals at *
  rw [← card_filter_image D.col_strictAnti.injective,
    ← card_filter_image D.row_strictAnti.injective] at heq
  rw [← card_filter_image D.row_strictAnti.injective] at hpos
  set S := univ.filter fun i => t < D.row i with hS
  have hsub : (univ.filter fun j => t ≤ D.col j) ⊆ S := fun j hj => by
    simp only [mem_filter, mem_univ, true_and] at hj
    rw [hS, mem_filter]
    exact ⟨mem_univ _, lt_of_le_of_lt hj (D.row_nonempty j)⟩
  have hSeq : (univ.filter fun j => t ≤ D.col j) = S := eq_of_subset_of_card_le hsub heq.ge
  have hne : S.Nonempty := card_pos.mp hpos
  set i := S.max' hne with hi
  have hiS : i ∈ S := S.max'_mem hne
  have hlast : i ≠ Fin.last n := by
    intro h
    rw [← hSeq, h] at hiS
    simp only [mem_filter, mem_univ, true_and, hn] at hiS
    omega
  have hlt : i.val + 1 < n + 1 := by
    have := Fin.val_lt_last hlast
    omega
  set i' : Fin (n + 1) := ⟨i.val + 1, hlt⟩
  have hi'S : i' ∉ S := by
    intro h
    have := S.le_max' i' h
    rw [← hi] at this
    exact absurd this (by rw [not_le, Fin.lt_def]; simp [i'])
  have hcol : t ≤ D.col i := by
    rw [← hSeq] at hiS
    simpa using hiS
  have hrow : D.row i' ≤ t := by
    simp only [hS, mem_filter, mem_univ, true_and, not_lt] at hi'S
    exact hi'S
  have hconn := hD.2 i hlt
  have he1 : D.col i = t := by
    have : D.row ⟨i.val + 1, hlt⟩ = D.row i' := rfl
    omega
  have he2 : D.row i' = t := by
    have : D.row ⟨i.val + 1, hlt⟩ = D.row i' := rfl
    omega
  unfold unitVals' rowVals colVals
  exact mem_inter.mpr ⟨mem_image.mpr ⟨i', mem_univ _, he2⟩, mem_image.mpr ⟨i, mem_univ _, he1⟩⟩

/-! ### The core values -/

section Core

variable {N : ℕ} (D : BetaDiagram N)

theorem mem_unitRows_iff (i : Fin N) : i ∈ unitRows D.row D.col ↔ D.row i ∈ colVals D := by
  simp [unitRows, colVals, eq_comm]

theorem mem_unitCols_iff (j : Fin N) : j ∈ unitCols D.row D.col ↔ D.col j ∈ rowVals D := by
  simp [unitCols, rowVals]

theorem image_core_row :
    univ.image (coreDiagram D).row = rowVals D \ unitVals' D := by
  ext y
  simp only [mem_image, mem_univ, true_and, coreDiagram_row, mem_sdiff, unitVals', mem_inter,
    rowVals, not_and]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨⟨_, rfl⟩, fun _ => ?_⟩
    have := coreRowEmb_mem D a
    rwa [mem_unitRows_iff, colVals] at this
  · rintro ⟨⟨i, rfl⟩, h⟩
    have hi : i ∉ unitRows D.row D.col := by
      rw [mem_unitRows_iff, colVals]; exact h ⟨i, rfl⟩
    obtain ⟨a, rfl⟩ := exists_coreRowEmb D hi
    exact ⟨a, rfl⟩

theorem image_core_col :
    univ.image (coreDiagram D).col = colVals D \ unitVals' D := by
  ext y
  simp only [mem_image, mem_univ, true_and, coreDiagram_col, mem_sdiff, unitVals', mem_inter,
    colVals, rowVals]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨⟨_, rfl⟩, fun ⟨h, _⟩ => ?_⟩
    have := coreColEmb_mem D a
    rw [mem_unitCols_iff, rowVals] at this
    exact this (by simpa using h)
  · rintro ⟨⟨j, rfl⟩, h⟩
    have hj : j ∉ unitCols D.row D.col := by
      rw [mem_unitCols_iff, rowVals]
      intro hh; exact h ⟨by simpa using hh, ⟨j, rfl⟩⟩
    obtain ⟨a, rfl⟩ := exists_coreColEmb D hj
    exact ⟨a, rfl⟩

theorem card_filter_sdiff (S U : Finset ℤ) (hU : U ⊆ S) (p : ℤ → Prop) [DecidablePred p] :
    ((S \ U).filter p).card + (U.filter p).card = (S.filter p).card := by
  rw [show (S \ U).filter p = S.filter p \ U.filter p by
      ext; simp only [mem_filter, mem_sdiff]; tauto,
    card_sdiff_of_subset (filter_subset_filter _ hU)]
  have := card_le_card (filter_subset_filter p hU)
  omega

end Core

/-! ### The two replaced boards -/

section Replaced

variable {n : ℕ} (D : BetaDiagram (n + 1))

theorem rowVals_pos (hn : D.col (Fin.last n) = 0) {y : ℤ} (hy : y ∈ rowVals D) : 0 < y := by
  obtain ⟨i, -, rfl⟩ := mem_image.mp hy
  have h1 := D.row_nonempty i
  have h2 : D.col (Fin.last n) ≤ D.col i := D.col_strictAnti.antitone (Fin.le_last i)
  omega

theorem colVals_lt {y : ℤ} (hy : y ∈ colVals D) : y < D.row 0 := by
  obtain ⟨j, -, rfl⟩ := mem_image.mp hy
  have h1 := D.row_nonempty j
  have h2 : D.row j ≤ D.row 0 := D.row_strictAnti.antitone (Fin.zero_le j)
  omega

theorem unit_filter_le (t : ℤ) :
    ((unitVals' D).filter (t < ·)).card ≤ ((unitVals' D).filter (t ≤ ·)).card :=
  card_le_card fun y hy => by
    simp only [mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.le⟩

theorem unit_filter_succ {t : ℤ} (ht : t ∈ unitVals' D) :
    ((unitVals' D).filter (t < ·)).card + 1 ≤ ((unitVals' D).filter (t ≤ ·)).card := by
  have : (unitVals' D).filter (t < ·) ⊂ (unitVals' D).filter (t ≤ ·) := by
    refine ssubset_iff_of_subset (fun y hy => ?_) |>.mpr ⟨t, by simp [ht], by simp⟩
    simp only [mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.le⟩
  exact card_lt_card this

theorem unit_filter_eq {t : ℤ} (ht : t ∉ unitVals' D) :
    ((unitVals' D).filter (t ≤ ·)).card = ((unitVals' D).filter (t < ·)).card := by
  congr 1
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, lt_of_le_of_ne h2 ?_⟩
    rintro rfl; exact ht h1
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.le⟩

/-- **The core with its column `0` replaced by a unit value `z` is feasible.** -/
theorem colReplaced_det_ne_zero (hD : D.Connected) (hn : D.col (Fin.last n) = 0) {z : ℤ}
    (hz : z ∈ unitVals' D) (c0 : Fin (coreCount D))
    (hc0 : (coreDiagram D).col c0 = 0) :
    (xBoard (coreDiagram D).row
      (fun b => if b = c0 then z else (coreDiagram D).col b)).det ≠ 0 := by
  set B := coreDiagram D with hB
  have hzX : z ∈ rowVals D := (mem_inter.mp hz).1
  have hzY : z ∈ colVals D := (mem_inter.mp hz).2
  have hz0 : 0 < z := rowVals_pos D hn hzX
  have hBr : ∀ a, B.row a ∈ rowVals D \ unitVals' D := fun a => by
    rw [← image_core_row]; exact mem_image_of_mem _ (mem_univ a)
  have hBc : ∀ b, B.col b ∈ colVals D \ unitVals' D := fun b => by
    rw [← image_core_col]; exact mem_image_of_mem _ (mem_univ b)
  have hzBc : ∀ b, B.col b ≠ z := fun b h => (mem_sdiff.mp (hBc b)).2 (h ▸ hz)
  have hzBr : ∀ a, B.row a ≠ z := fun a h => (mem_sdiff.mp (hBr a)).2 (h ▸ hz)
  have hrc : ∀ a b, B.row a ≠ B.col b := fun a b h => by
    have h1 := hBr a
    have h2 := (mem_sdiff.mp (hBc b)).1
    rw [h] at h1
    exact (mem_sdiff.mp h1).2 (mem_inter.mpr ⟨(mem_sdiff.mp h1).1, h2⟩)
  set v : Fin (coreCount D) → ℤ := fun b => if b = c0 then z else B.col b with hv
  have hvinj : Function.Injective v := by
    intro b b' h
    simp only [hv] at h
    split_ifs at h with h1 h2 h2
    · exact h1.trans h2.symm
    · exact absurd h.symm (hzBc b')
    · exact absurd h (hzBc b)
    · exact B.col_strictAnti.injective h
  refine xBoard_det_ne_zero _ v B.row_strictAnti.injective hvinj (fun a b => ?_) (fun t => ?_)
  · simp only [hv]; split_ifs
    · exact hzBr a
    · exact hrc a b
  -- the image of `v`
  have himv : univ.image v = insert z ((univ.image B.col).erase 0) := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_erase, hv]
    constructor
    · rintro ⟨b, rfl⟩
      split_ifs with h
      · exact Or.inl rfl
      · refine Or.inr ⟨fun h0 => h (B.col_strictAnti.injective (h0.trans hc0.symm)), b, rfl⟩
    · rintro (rfl | ⟨hy0, b, rfl⟩)
      · exact ⟨c0, by simp⟩
      · refine ⟨b, ?_⟩
        rw [if_neg]; rintro rfl; exact hy0 hc0
  have hzn : z ∉ (univ.image B.col).erase 0 := fun h => by
    obtain ⟨b, -, hb⟩ := mem_image.mp (mem_erase.mp h).2; exact hzBc b hb
  rw [himv, filter_insert, image_core_row]
  by_cases ht : t ≤ 0
  · -- every row exceeds `t`
    have hall : (rowVals D \ unitVals' D).filter (t < ·) = rowVals D \ unitVals' D :=
      filter_true_of_mem fun y hy => lt_of_le_of_lt ht (rowVals_pos D hn (mem_sdiff.mp hy).1)
    rw [hall, ← image_core_row, card_image_of_injective _ B.row_strictAnti.injective, card_univ,
      Fintype.card_fin]
    calc _ ≤ (insert z ((univ.image B.col).erase 0)).card := by
            split_ifs
            · exact card_le_card (insert_subset_insert _ (filter_subset _ _))
            · exact card_le_card ((filter_subset _ _).trans (subset_insert _ _))
      _ = (univ.image v).card := by rw [himv]
      _ ≤ _ := by rw [card_image_of_injective _ hvinj, card_univ, Fintype.card_fin]
  push Not at ht
  have herase : ((univ.image B.col).erase 0).filter (t ≤ ·) =
      (colVals D \ unitVals' D).filter (t ≤ ·) := by
    rw [image_core_col]
    ext y; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨by omega, h⟩, h'⟩
  have hsY := card_filter_sdiff (colVals D) (unitVals' D) inter_subset_right (t ≤ ·)
  have hsX := card_filter_sdiff (rowVals D) (unitVals' D) inter_subset_left (t < ·)
  have hF1 := count_col_le_row D t
  have hU := unit_filter_le D t
  split_ifs with htz
  · rw [card_insert_of_notMem (fun h => hzn (mem_filter.mp h).1), herase]
    by_cases htu : t ∈ unitVals' D
    · have := unit_filter_succ D htu
      omega
    · have hUe := unit_filter_eq D htu
      -- equality of the two counts would make `t` a unit value
      have hstrict : ((colVals D).filter (t ≤ ·)).card < ((rowVals D).filter (t < ·)).card := by
        refine lt_of_le_of_ne hF1 fun heq => htu (mem_unit_of_count_eq D hD hn ht heq ?_)
        refine le_trans ?_ hF1
        exact card_pos.mpr ⟨z, mem_filter.mpr ⟨hzY, htz⟩⟩
      omega
  · rw [herase]
    omega

/-- **The core with its row `M` replaced by a unit value `z` is feasible.** -/
theorem rowReplaced_det_ne_zero (hD : D.Connected) (hn : D.col (Fin.last n) = 0) {z : ℤ}
    (hz : z ∈ unitVals' D) (r0 : Fin (coreCount D))
    (hr0 : (coreDiagram D).row r0 = D.row 0) :
    (xBoard (fun a => if a = r0 then z else (coreDiagram D).row a)
      (coreDiagram D).col).det ≠ 0 := by
  set B := coreDiagram D with hB
  have hzX : z ∈ rowVals D := (mem_inter.mp hz).1
  have hzY : z ∈ colVals D := (mem_inter.mp hz).2
  have hzM : z < D.row 0 := colVals_lt D hzY
  have hBr : ∀ a, B.row a ∈ rowVals D \ unitVals' D := fun a => by
    rw [← image_core_row]; exact mem_image_of_mem _ (mem_univ a)
  have hBc : ∀ b, B.col b ∈ colVals D \ unitVals' D := fun b => by
    rw [← image_core_col]; exact mem_image_of_mem _ (mem_univ b)
  have hzBc : ∀ b, B.col b ≠ z := fun b h => (mem_sdiff.mp (hBc b)).2 (h ▸ hz)
  have hzBr : ∀ a, B.row a ≠ z := fun a h => (mem_sdiff.mp (hBr a)).2 (h ▸ hz)
  have hrc : ∀ a b, B.row a ≠ B.col b := fun a b h => by
    have h1 := hBr a
    have h2 := (mem_sdiff.mp (hBc b)).1
    rw [h] at h1
    exact (mem_sdiff.mp h1).2 (mem_inter.mpr ⟨(mem_sdiff.mp h1).1, h2⟩)
  set u : Fin (coreCount D) → ℤ := fun a => if a = r0 then z else B.row a with hu
  have huinj : Function.Injective u := by
    intro a a' h
    simp only [hu] at h
    split_ifs at h with h1 h2 h2
    · exact h1.trans h2.symm
    · exact absurd h.symm (hzBr a')
    · exact absurd h (hzBr a)
    · exact B.row_strictAnti.injective h
  refine xBoard_det_ne_zero u _ huinj B.col_strictAnti.injective (fun a b => ?_) (fun t => ?_)
  · simp only [hu]; split_ifs
    · exact (hzBc b).symm
    · exact hrc a b
  have himu : univ.image u = insert z ((univ.image B.row).erase (D.row 0)) := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_erase, hu]
    constructor
    · rintro ⟨a, rfl⟩
      split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr ⟨fun h0 => h (B.row_strictAnti.injective (h0.trans hr0.symm)), a, rfl⟩
    · rintro (rfl | ⟨hy0, a, rfl⟩)
      · exact ⟨r0, by simp⟩
      · refine ⟨a, ?_⟩
        rw [if_neg]; rintro rfl; exact hy0 hr0
  have hzn : z ∉ (univ.image B.row).erase (D.row 0) := fun h => by
    obtain ⟨a, -, ha⟩ := mem_image.mp (mem_erase.mp h).2; exact hzBr a ha
  rw [himu, filter_insert, image_core_col]
  by_cases ht : D.row 0 ≤ t
  · have hempty : (colVals D \ unitVals' D).filter (t ≤ ·) = ∅ :=
      filter_false_of_mem fun y hy => by
        have := colVals_lt D (mem_sdiff.mp hy).1; omega
    rw [hempty, card_empty]; exact Nat.zero_le _
  push Not at ht
  have hM : D.row 0 ∈ rowVals D \ unitVals' D := by
    rw [← hr0]; exact hBr r0
  have herase : ((univ.image B.row).erase (D.row 0)).filter (t < ·) =
      ((rowVals D \ unitVals' D).filter (t < ·)).erase (D.row 0) := by
    rw [image_core_row, filter_erase]
  have hcardE : (((rowVals D \ unitVals' D).filter (t < ·)).erase (D.row 0)).card + 1 =
      ((rowVals D \ unitVals' D).filter (t < ·)).card :=
    card_erase_add_one (mem_filter.mpr ⟨hM, ht⟩)
  have hsY := card_filter_sdiff (colVals D) (unitVals' D) inter_subset_right (t ≤ ·)
  have hsX := card_filter_sdiff (rowVals D) (unitVals' D) inter_subset_left (t < ·)
  have hF1 := count_col_le_row D t
  have hU := unit_filter_le D t
  split_ifs with htz
  · rw [card_insert_of_notMem (fun h => hzn (mem_filter.mp h).1), herase]
    omega
  · rw [herase]
    push Not at htz
    have hz0 : 0 < z := rowVals_pos D hn hzX
    by_cases htu : t ∈ unitVals' D
    · have := unit_filter_succ D htu
      omega
    · have hUe := unit_filter_eq D htu
      have hpos : 1 ≤ ((rowVals D).filter (t < ·)).card :=
        card_pos.mpr ⟨D.row 0, mem_filter.mpr ⟨(mem_sdiff.mp hM).1, ht⟩⟩
      have hstrict : ((colVals D).filter (t ≤ ·)).card < ((rowVals D).filter (t < ·)).card :=
        lt_of_le_of_ne hF1 fun heq => htu (mem_unit_of_count_eq D hD hn (by omega) heq hpos)
      omega

end Replaced

end SkewRibbonRecognition.Endpoints
