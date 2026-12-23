/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBlockCut
import SkewRestorationBash.Exit.StraightHeadReflection

/-!
# A window block is the sorted board determinant of its flags

Let `r`, `c : Fin m → ℕ` be strictly decreasing and let a window `a ≤ r i < b` contain exactly the
indices whose column position also lies in `[a, b)`.  Then the block of the Toeplitz matrix
`(h_{r i - c j})` on the window is the determinant of the Toeplitz board whose rows and columns are
the sorted flag sets of the window (`a27geometry:combined-det`).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (letterOf)

section Window

open scoped Classical

variable {K : Type*} [CommRing K] {m : ℕ} (r c : Fin m → ℕ)

/-- The window of indices whose row position lies in `[a, b)`. -/
noncomputable def windowSet (a b : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => a ≤ r i ∧ r i < b

/-- The window enumerated in decreasing position order as `Fin k`. -/
noncomputable def windowEquiv (a b : ℕ) :
    Fin (windowSet r a b).card ≃ {i : Fin m // a ≤ r i ∧ r i < b} :=
  (Fin.revPerm.trans ((windowSet r a b).orderIsoOfFin rfl).toEquiv).trans
    (Equiv.subtypeEquivRight (fun i => by simp [windowSet]))

theorem windowEquiv_apply (a b : ℕ) (s : Fin (windowSet r a b).card) :
    ((windowEquiv r a b s : {i : Fin m // a ≤ r i ∧ r i < b}) : Fin m) =
      (((windowSet r a b).orderIsoOfFin rfl (Fin.rev s) : windowSet r a b) : Fin m) := rfl

theorem windowEquiv_pos_strictMono {α : Type*} [Preorder α] (g : Fin m → α) (hg : StrictAnti g)
    (a b : ℕ) :
    StrictMono fun s : Fin (windowSet r a b).card => g (windowEquiv r a b s).1 := by
  intro s t hst
  show g (windowEquiv r a b s).1 < g (windowEquiv r a b t).1
  rw [windowEquiv_apply, windowEquiv_apply]
  have h1 : Fin.rev t < Fin.rev s := Fin.rev_lt_rev.mpr hst
  have h2 := ((windowSet r a b).orderIsoOfFin rfl).strictMono h1
  exact hg (by exact_mod_cast h2)

/-- The block of a Toeplitz matrix on a window, in the window's own enumeration. -/
theorem blockDet_window (h : ℕ → K) (a b : ℕ) :
    blockDet (Matrix.of fun i j : Fin m => letterOf h ((r i : ℤ) - (c j : ℤ)))
        (fun i => a ≤ r i ∧ r i < b) =
      (Matrix.of fun s t : Fin (windowSet r a b).card =>
        letterOf h ((r (windowEquiv r a b s).1 : ℤ) - (c (windowEquiv r a b t).1 : ℤ))).det := by
  unfold blockDet
  rw [← Matrix.det_submatrix_equiv_self (windowEquiv r a b)]
  rfl

end Window


section Physical

open scoped Classical
open SkewCoframeRigidity.Coframe (CohField)

variable {n m : ℕ} (rows cols : Fin m → Fin n)

/-- A window block of the physical Toeplitz matrix is the determinant of the gap square on the
sorted flag sets of the window. -/
theorem blockDet_window_setDetK (hr : StrictAnti fun i => (rows i).val)
    (hc : StrictAnti fun i => (cols i).val) (a b : ℕ)
    (hcw : ∀ i, (a ≤ (rows i).val ∧ (rows i).val < b) ↔ (a ≤ (cols i).val ∧ (cols i).val < b))
    (hR : ((windowSet (fun i => (rows i).val) a b).image rows).card =
      (windowSet (fun i => (rows i).val) a b).card)
    (hC : ((windowSet (fun i => (rows i).val) a b).image cols).card =
      (windowSet (fun i => (rows i).val) a b).card) :
    blockDet (Matrix.of fun i j : Fin m =>
        letterOf physicalLetters (((rows i).val : ℤ) - ((cols j).val : ℤ)))
      (fun i => a ≤ (rows i).val ∧ (rows i).val < b) =
    setDetK ((windowSet (fun i => (rows i).val) a b).image rows)
      ((windowSet (fun i => (rows i).val) a b).image cols)
      (windowSet (fun i => (rows i).val) a b).card hR hC := by
  set S := windowSet (fun i => (rows i).val) a b with hS
  rw [blockDet_window (fun i => (rows i).val) (fun i => (cols i).val) physicalLetters a b]
  unfold setDetK
  have hsmR : StrictMono fun s : Fin S.card => rows (windowEquiv (fun i => (rows i).val) a b s).1 :=
    windowEquiv_pos_strictMono (r := fun i => (rows i).val) rows hr a b
  have hsmC : StrictMono fun s : Fin S.card => cols (windowEquiv (fun i => (rows i).val) a b s).1 :=
    windowEquiv_pos_strictMono (r := fun i => (rows i).val) cols hc a b
  have hmR : ∀ s : Fin S.card,
      rows (windowEquiv (fun i => (rows i).val) a b s).1 ∈ S.image rows := fun s => by
    refine Finset.mem_image.mpr ⟨(windowEquiv (fun i => (rows i).val) a b s).1, ?_, rfl⟩
    simp only [hS, windowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (windowEquiv (fun i => (rows i).val) a b s).2
  have hmC : ∀ s : Fin S.card,
      cols (windowEquiv (fun i => (rows i).val) a b s).1 ∈ S.image cols := fun s => by
    refine Finset.mem_image.mpr ⟨(windowEquiv (fun i => (rows i).val) a b s).1, ?_, rfl⟩
    simp only [hS, windowSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (windowEquiv (fun i => (rows i).val) a b s).2
  have eR := Finset.orderEmbOfFin_unique hR hmR hsmR
  have eC := Finset.orderEmbOfFin_unique hC hmC hsmC
  congr 1
  ext s t
  simp only [Matrix.of_apply, Matrix.submatrix_apply]
  rw [← congrFun eR s, ← congrFun eC t, physical_raw_matrix_apply]

/-- The block on all indices is the whole determinant. -/
theorem blockDet_true {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K]
    (M : Matrix ι ι K) : blockDet M (fun _ => True) = M.det := by
  unfold blockDet
  exact Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (p := fun _ : ι => True)
    (fun _ => trivial)) M

/-- The physical square on rows `rows` and columns `cols` has determinant equal to the product of
its window determinants over a nested family of square cuts. -/
theorem det_physical_square_windows (a : ℕ → ℕ) (ha : Monotone a)
    (hcut : ∀ t i, (rows i).val < a t ↔ (cols i).val < a t) (N : ℕ) (h0 : a 0 = 0)
    (hN : ∀ i, (rows i).val < a N) :
    ((physicalRawMatrix n).submatrix rows cols).det =
      ∏ t ∈ Finset.range N, blockDet (Matrix.of fun i j : Fin m =>
          letterOf physicalLetters (((rows i).val : ℤ) - ((cols j).val : ℤ)))
        (fun i => a t ≤ (rows i).val ∧ (rows i).val < a (t + 1)) := by
  have hM : (physicalRawMatrix n).submatrix rows cols =
      Matrix.of fun i j : Fin m =>
        letterOf physicalLetters (((rows i).val : ℤ) - ((cols j).val : ℤ)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, physical_raw_matrix_apply]
  rw [hM, ← blockDet_toeplitz_windows physicalLetters (fun i => (rows i).val)
    (fun i => (cols i).val) a ha hcut N, ← blockDet_true]
  apply blockDet_congr
  intro i
  simp only [h0, Nat.zero_le, true_and]
  exact ⟨fun _ => hN i, fun _ => trivial⟩

end Physical

section Rank

open scoped Classical

variable {m : ℕ} (r : Fin m → ℕ)

/-- The windows of a nested family of cuts partition the indices: their sizes add up. -/
theorem card_windowSet_sum (a : ℕ → ℕ) (ha : Monotone a) (N : ℕ) :
    (windowSet r (a 0) (a N)).card = ∑ t ∈ Finset.range N, (windowSet r (a t) (a (t + 1))).card := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Finset.card_eq_zero]
    ext i
    simp [windowSet]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, ← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [windowSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have h1 := ha (show N ≤ N + 1 by omega)
      have h2 := ha (show 0 ≤ N by omega)
      omega
    · rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [windowSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega

end Rank

end SkewRestorationBash
