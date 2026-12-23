/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCapBoard

/-!
# The proper corner of the top cap is regular at the selected prime

The proper corner of the cap board is the submatrix of the parent's proper matrix on the row flags
`0, ..., f - 1` and `f + 1, ..., l` and the column flags `0, ..., l - 1`.  It is block triangular for
the interior blocks; its blocks are the complete regular blocks above the occurrence and the
selected proper minor of the occurrence.  Hence it is not divisible by the selected prime.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix
open SkewCofactorIndependence (BetaDiagram)

/-- The row flag of the `i`-th row of the cap's proper corner. -/
def capRowFlag (m f l : ℕ) (hl : l < m) (i : Fin l) : Fin m :=
  ⟨if i.val + 1 ≤ f then i.val else i.val + 1, by split_ifs <;> omega⟩

/-- The column flag of the `j`-th column of the cap's proper corner. -/
def capColFlag (m l : ℕ) (hl : l < m) (j : Fin l) : Fin m := ⟨j.val, by omega⟩

section Det

variable {m : ℕ}

/-- The proper corner of the top cap, as a submatrix of the parent's proper matrix. -/
noncomputable def capProperMatrix (Pc : CornerGluing.Profile m) (f l : ℕ) (hl : l < m) :
    Matrix (Fin l) (Fin l) CornerGluing.Lambda :=
  (CornerGluing.jtMatrix (fun i : Fin m => Pc.xi i.succ) (fun j : Fin m => Pc.zeta j.castSucc)).submatrix
    (capRowFlag m f l hl) (capColFlag m l hl)

theorem cap_proper_matrix_eq (P : SkewGluing.Profile m) {f l : ℕ} (h : CapHyps P f l) :
    CornerGluing.jtMatrix (fun i : Fin l => (capBoard P h).row i.succ)
        (fun j : Fin l => (capBoard P h).col j.castSucc) =
      capProperMatrix (SkewRibbonPeriod.toCornerProfile P) f l h.hl := by
  refine Matrix.ext fun i j => ?_
  simp only [CornerGluing.jtMatrix, Matrix.of_apply, capProperMatrix, Matrix.submatrix_apply]
  congr 1
  change (P.xi ⟨capRowIndex f (i.val + 1), _⟩ - _) - (P.zeta ⟨j.val, _⟩ - _) =
    P.xi (capRowFlag m f l h.hl i).succ - P.zeta (capColFlag m l h.hl j).castSucc
  have e1 : (capRowFlag m f l h.hl i).succ = ⟨capRowIndex f (i.val + 1), by
      unfold capRowIndex; split_ifs <;> have := h.hl <;> have := i.isLt <;> omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_succ, capRowFlag, capRowIndex]
    split_ifs <;> omega
  have e2 : (capColFlag m l h.hl j).castSucc = ⟨j.val, by have := h.hl; have := j.isLt; omega⟩ :=
    Fin.ext rfl
  rw [e1, e2]
  ring

theorem capColFlag_le_rowFlag {f l : ℕ} (hl : l < m) (j : Fin l) :
    capColFlag m l hl j ≤ capRowFlag m f l hl j := by
  unfold capColFlag capRowFlag
  simp only [Fin.mk_le_mk]
  split_ifs <;> omega

theorem capProperMatrix_blockTriangular (Pc : CornerGluing.Profile m) (f l : ℕ) (hl : l < m) :
    (capProperMatrix Pc f l hl).BlockTriangular
      (fun i => interiorBlock Pc (capRowFlag m f l hl i)) := by
  intro i j hij
  have hM := interior_polynomial_blockTriangular Pc
  have hle : interiorBlock Pc (capColFlag m l hl j) ≤ interiorBlock Pc (capRowFlag m f l hl j) :=
    interiorBlock_mono Pc (capColFlag_le_rowFlag hl j)
  exact hM (lt_of_le_of_lt hle hij)

theorem capProperMatrix_det (Pc : CornerGluing.Profile m) (f l : ℕ) (hl : l < m) :
    (capProperMatrix Pc f l hl).det =
      ∏ ℓ ∈ Finset.univ.image (fun i => interiorBlock Pc (capRowFlag m f l hl i)),
        ((capProperMatrix Pc f l hl).toSquareBlock
          (fun i => interiorBlock Pc (capRowFlag m f l hl i)) ℓ).det :=
  (capProperMatrix_blockTriangular Pc f l hl).det

end Det

section Blocks

variable {m : ℕ}

/-- The occurrence's label block of the cap's proper corner is its selected minor. -/
theorem capProper_blockE_det (Pc : CornerGluing.Profile m) (ic : Fin m) (f l : ℕ) (hl : l < m)
    (hfd : (interiorBlockFirst Pc ic).val = f) (hld : (interiorBlockLast Pc ic).val = l) :
    ((capProperMatrix Pc f l hl).toSquareBlock
        (fun i => interiorBlock Pc (capRowFlag m f l hl i)) (interiorBlock Pc ic)).det =
      (originalSelectedMinor Pc ic).det := by
  classical
  have hfl : f ≤ l := by rw [← hfd, ← hld]; exact Fin.le_def.mp (interiorBlockFirst_le_last Pc ic)
  have hlen : interiorBlockLength Pc ic = l - f := by unfold interiorBlockLength; omega
  let b : Fin l → ℕ := fun i => interiorBlock Pc (capRowFlag m f l hl i)
  have hmem (j : Fin m) : interiorBlock Pc j = interiorBlock Pc ic ↔ f ≤ j.val ∧ j.val ≤ l := by
    rw [← mem_interiorBlockFiber Pc ic j, mem_interiorBlockFiber_iff, ← hfd, ← hld]
    exact Iff.rfl
  let φ : Fin (interiorBlockLength Pc ic) → {i : Fin l // b i = interiorBlock Pc ic} :=
    fun k => ⟨⟨f + k.val, by have := k.isLt; omega⟩, by
      have := k.isLt
      simp only [b, capRowFlag]
      rw [hmem]
      have h1 : ¬ (f + k.val + 1 ≤ f) := by omega
      simp only [h1, ↓reduceIte]
      change f ≤ f + k.val + 1 ∧ f + k.val + 1 ≤ l
      omega⟩
  have hφinj : Function.Injective φ := by
    intro k k' hkk
    have := congrArg (fun x => x.1.val) hkk
    apply Fin.ext
    simp only [φ] at this
    omega
  have hφsurj : Function.Surjective φ := by
    intro x
    obtain ⟨i, hi⟩ := x
    have hi' : f ≤ (capRowFlag m f l hl i).val ∧ (capRowFlag m f l hl i).val ≤ l := (hmem _).mp hi
    simp only [capRowFlag] at hi'
    have hil := i.isLt
    by_cases h1 : i.val + 1 ≤ f
    · simp only [h1, ↓reduceIte] at hi'
      omega
    · simp only [h1, ↓reduceIte] at hi'
      refine ⟨⟨i.val - f, by omega⟩, ?_⟩
      apply Subtype.ext
      apply Fin.ext
      simp only [φ]
      omega
  have heq : ((capProperMatrix Pc f l hl).toSquareBlock b (interiorBlock Pc ic)).submatrix φ φ =
      originalSelectedMinor Pc ic := by
    refine Matrix.ext fun k k' => ?_
    have hk := k.isLt
    have hk' := k'.isLt
    have e1 : capRowFlag m f l hl ⟨f + k.val, by omega⟩ =
        interiorSliceIndex (interiorBlockFirst Pc ic).val (interiorBlockLength Pc ic)
          (interiorBlock_interval_bound Pc ic) k.succ := by
      apply Fin.ext
      have h1 : ¬ (f + k.val + 1 ≤ f) := by omega
      simp only [capRowFlag, interiorSliceIndex, Fin.val_succ, h1, ↓reduceIte]
      omega
    have e2 : capColFlag m l hl ⟨f + k'.val, by omega⟩ =
        interiorSliceIndex (interiorBlockFirst Pc ic).val (interiorBlockLength Pc ic)
          (interiorBlock_interval_bound Pc ic) k'.castSucc := by
      apply Fin.ext
      simp only [capColFlag, interiorSliceIndex, Fin.val_castSucc]
      omega
    change CornerGluing.hh (Pc.xi (capRowFlag m f l hl ⟨f + k.val, _⟩).succ -
        Pc.zeta (capColFlag m l hl ⟨f + k'.val, _⟩).castSucc) = _
    rw [e1, e2]
    rfl
  have hdet := Matrix.det_submatrix_equiv_self (Equiv.ofBijective φ ⟨hφinj, hφsurj⟩)
    ((capProperMatrix Pc f l hl).toSquareBlock b (interiorBlock Pc ic))
  rw [← heq]
  exact hdet.symm

/-- A label block above the occurrence is the parent's own diagonal block. -/
theorem capProper_blockM_det (Pc : CornerGluing.Profile m) (ic : Fin m) (f l : ℕ) (hl : l < m)
    (hfd : (interiorBlockFirst Pc ic).val = f) (hld : (interiorBlockLast Pc ic).val = l)
    (ℓ : ℕ) (i0 : Fin l) (hi0 : interiorBlock Pc (capRowFlag m f l hl i0) = ℓ)
    (hE : ℓ ≠ interiorBlock Pc ic) :
    ((capProperMatrix Pc f l hl).toSquareBlock
        (fun i => interiorBlock Pc (capRowFlag m f l hl i)) ℓ).det =
      ((CornerGluing.jtMatrix (fun i : Fin m => Pc.xi i.succ)
          (fun j : Fin m => Pc.zeta j.castSucc)).toSquareBlock (interiorBlock Pc) ℓ).det := by
  classical
  have hfl : f ≤ l := by rw [← hfd, ← hld]; exact Fin.le_def.mp (interiorBlockFirst_le_last Pc ic)
  let b : Fin l → ℕ := fun i => interiorBlock Pc (capRowFlag m f l hl i)
  have hmem (j : Fin m) : interiorBlock Pc j = interiorBlock Pc ic ↔ f ≤ j.val ∧ j.val ≤ l := by
    rw [← mem_interiorBlockFiber Pc ic j, mem_interiorBlockFiber_iff, ← hfd, ← hld]
    exact Iff.rfl
  have hi0' : (capRowFlag m f l hl i0).val < f := by
    have hA' : ¬ (f ≤ (capRowFlag m f l hl i0).val ∧ (capRowFlag m f l hl i0).val ≤ l) := by
      rw [← hmem]; intro h; exact hE (hi0.symm.trans h)
    have := i0.isLt
    simp only [capRowFlag] at hA' ⊢
    split_ifs at hA' ⊢ <;> omega
  have hbelow (j : Fin m) (hj : interiorBlock Pc j = ℓ) : j.val < f := by
    by_contra hge
    have h1 : interiorBlock Pc (capRowFlag m f l hl i0) ≤ interiorBlock Pc ⟨f, by omega⟩ :=
      interiorBlock_mono Pc (Fin.mk_le_mk.mpr hi0'.le)
    have h2 : interiorBlock Pc ⟨f, by omega⟩ ≤ interiorBlock Pc j :=
      interiorBlock_mono Pc (Fin.mk_le_mk.mpr (not_lt.mp hge))
    have hfm : interiorBlock Pc ⟨f, by omega⟩ = interiorBlock Pc ic :=
      (hmem ⟨f, by omega⟩).mpr ⟨le_rfl, hfl⟩
    apply hE
    rw [← hi0] at hj ⊢
    omega
  let ψ : {i : Fin l // b i = ℓ} → {j : Fin m // interiorBlock Pc j = ℓ} :=
    fun x => ⟨capRowFlag m f l hl x.1, x.2⟩
  have hψinj : Function.Injective ψ := by
    intro x y hxy
    have := congrArg (fun z => z.1.val) hxy
    apply Subtype.ext
    apply Fin.ext
    simp only [ψ, capRowFlag] at this
    have hx := hbelow _ x.2
    have hy := hbelow _ y.2
    simp only [capRowFlag] at hx hy
    split_ifs at this hx hy <;> omega
  have hψsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨j, hj⟩ := y
    have hbj := hbelow j hj
    refine ⟨⟨⟨j.val, by omega⟩, ?_⟩, ?_⟩
    · have h1 : j.val + 1 ≤ f := by omega
      simp only [b, capRowFlag, h1, ↓reduceIte]
      exact hj
    · apply Subtype.ext
      apply Fin.ext
      have h1 : j.val + 1 ≤ f := by omega
      simp only [ψ, capRowFlag, h1, ↓reduceIte]
  have heq : ((capProperMatrix Pc f l hl).toSquareBlock b ℓ) =
      ((CornerGluing.jtMatrix (fun i : Fin m => Pc.xi i.succ)
          (fun j : Fin m => Pc.zeta j.castSucc)).toSquareBlock (interiorBlock Pc) ℓ).submatrix ψ ψ := by
    refine Matrix.ext fun x y => ?_
    have hby := hbelow _ y.2
    have hcol : capColFlag m l hl y.1 = capRowFlag m f l hl y.1 := by
      apply Fin.ext
      simp only [capColFlag, capRowFlag] at hby ⊢
      split_ifs at hby ⊢ <;> omega
    change CornerGluing.hh (Pc.xi (capRowFlag m f l hl x.1).succ -
        Pc.zeta (capColFlag m l hl y.1).castSucc) =
      CornerGluing.hh (Pc.xi (capRowFlag m f l hl x.1).succ -
        Pc.zeta (capRowFlag m f l hl y.1).castSucc)
    rw [hcol]
  have hdet := Matrix.det_submatrix_equiv_self (Equiv.ofBijective ψ ⟨hψinj, hψsurj⟩)
    ((CornerGluing.jtMatrix (fun i : Fin m => Pc.xi i.succ)
          (fun j : Fin m => Pc.zeta j.castSucc)).toSquareBlock (interiorBlock Pc) ℓ)
  rw [heq]
  exact hdet

end Blocks

section Assembly

open SkewCornerDescent.Matrix.SelectedCoordinate

variable {m : ℕ}

/-- **The proper corner of the top cap is regular at the selected prime.** -/
theorem cap_proper_det_regular {X : Diagram} {hX : IsConnectedSkew X}
    (Pc : CornerGluing.Profile m) (ic : Fin m) (f l : ℕ) (hl : l < m)
    (hfd : (interiorBlockFirst Pc ic).val = f) (hld : (interiorBlockLast Pc ic).val = l)
    (hgenE : Pc.zeta ic.castSucc < Pc.xi ic.succ)
    (hselE : CornerGluing.cellSchur X hX.1 = CornerGluing.cellSchur (interiorBlockCells Pc ic)
      (interiorBlockCells_connected Pc ic hgenE).1)
    (hmid : ∀ (j : Fin m) (hg : Pc.zeta j.castSucc < Pc.xi j.succ), j.val < f →
      CornerGluing.cellSchur X hX.1 ≠ CornerGluing.cellSchur (interiorBlockCells Pc j)
        (interiorBlockCells_connected Pc j hg).1) :
    ¬ CornerGluing.cellSchur X hX.1 ∣ (capProperMatrix Pc f l hl).det := by
  classical
  intro hdvd
  have hprime : Prime (CornerGluing.cellSchur X hX.1) := (CornerGluing.irreducible_cellSchur hX).prime
  have hfl : f ≤ l := by rw [← hfd, ← hld]; exact Fin.le_def.mp (interiorBlockFirst_le_last Pc ic)
  rw [capProperMatrix_det] at hdvd
  obtain ⟨ℓ, hℓ, hd⟩ := (Prime.dvd_finset_prod_iff hprime _).mp hdvd
  obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp hℓ
  by_cases hE : interiorBlock Pc (capRowFlag m f l hl i0) = interiorBlock Pc ic
  · rw [hE, capProper_blockE_det Pc ic f l hl hfd hld] at hd
    exact SelectedCoordinate.not_dvd_originalSelectedMinor (D := X) (hD := hX) Pc ic hgenE hselE hd
  rw [capProper_blockM_det Pc ic f l hl hfd hld _ i0 rfl hE] at hd
  set j0 := capRowFlag m f l hl i0 with hj0
  have hmemE : interiorBlock Pc j0 = interiorBlock Pc ic ↔ f ≤ j0.val ∧ j0.val ≤ l := by
    rw [← mem_interiorBlockFiber Pc ic j0, mem_interiorBlockFiber_iff, ← hfd, ← hld]
    exact Iff.rfl
  have hbelow : j0.val < f := by
    have hA' : ¬ (f ≤ j0.val ∧ j0.val ≤ l) := fun h => hE (hmemE.mpr h)
    have := i0.isLt
    simp only [hj0, capRowFlag] at hA' ⊢
    split_ifs at hA' ⊢ <;> omega
  by_cases hg : Pc.zeta j0.castSucc < Pc.xi j0.succ
  · exact SelectedCoordinate.not_dvd_originalBlock (D := X) (hD := hX) Pc j0 hg (hmid j0 hg hbelow) hd
  · have hle := Pc.zeta_le_xi_succ j0
    have heqx : Pc.xi j0.succ = Pc.zeta j0.castSucc := by omega
    have : Unique {j : Fin m // interiorBlock Pc j = interiorBlock Pc j0} :=
      { default := ⟨j0, rfl⟩
        uniq := fun y => Subtype.ext (interior_empty_row_isolated Pc j0 heqx y.1 y.2) }
    rw [Matrix.det_unique] at hd
    have h1 : (CornerGluing.jtMatrix (fun i : Fin m => Pc.xi i.succ)
        (fun j : Fin m => Pc.zeta j.castSucc)).toSquareBlock (interiorBlock Pc)
        (interiorBlock Pc j0) default default = 1 := by
      simp only [Matrix.toSquareBlock_def, CornerGluing.jtMatrix, Matrix.of_apply]
      have hd0 : ((default : {j : Fin m // interiorBlock Pc j = interiorBlock Pc j0}) : Fin m) =
          j0 := congrArg Subtype.val (Subsingleton.elim
            (default : {j : Fin m // interiorBlock Pc j = interiorBlock Pc j0}) ⟨j0, rfl⟩)
      rw [hd0, heqx, sub_self]
      exact CornerGluing.hh_zero
    rw [h1] at hd
    exact hprime.not_isUnit (isUnit_of_dvd_one hd)

/-- The residue of the top cap's proper cofactor is nonzero. -/
theorem cap_residue_cofactor_regular {X : Diagram} {hX : IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (P : SkewGluing.Profile m) {f l : ℕ} (h : CapHyps P f l)
    (ic : Fin m)
    (hfd : (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ic).val = f)
    (hld : (interiorBlockLast (SkewRibbonPeriod.toCornerProfile P) ic).val = l)
    (hgenE : (SkewRibbonPeriod.toCornerProfile P).zeta ic.castSucc <
      (SkewRibbonPeriod.toCornerProfile P).xi ic.succ)
    (hselE : CornerGluing.cellSchur X hX.1 = CornerGluing.cellSchur
      (interiorBlockCells (SkewRibbonPeriod.toCornerProfile P) ic)
      (interiorBlockCells_connected (SkewRibbonPeriod.toCornerProfile P) ic hgenE).1)
    (hmid : ∀ (j : Fin m) (hg : (SkewRibbonPeriod.toCornerProfile P).zeta j.castSucc <
        (SkewRibbonPeriod.toCornerProfile P).xi j.succ), j.val < f →
      CornerGluing.cellSchur X hX.1 ≠ CornerGluing.cellSchur
        (interiorBlockCells (SkewRibbonPeriod.toCornerProfile P) j)
        (interiorBlockCells_connected (SkewRibbonPeriod.toCornerProfile P) j hg).1)
    (Q : SkewGluing.Profile l) (hQx : Q.xi = (capBoard P h).row) (hQz : Q.zeta = (capBoard P h).col) :
    c.residueMap (MvPolynomial.pderiv (SkewRibbonPeriod.toCornerProfile Q).topVar
      (SkewRibbonPeriod.toCornerProfile Q).schur) ≠ 0 := by
  have hreg := cap_proper_det_regular (X := X) (hX := hX) (SkewRibbonPeriod.toCornerProfile P) ic f l
    h.hl hfd hld hgenE hselE hmid
  have hmat : CornerGluing.jtMatrix (fun i : Fin l => (SkewRibbonPeriod.toCornerProfile Q).xi i.succ)
      (fun j : Fin l => (SkewRibbonPeriod.toCornerProfile Q).zeta j.castSucc) =
      capProperMatrix (SkewRibbonPeriod.toCornerProfile P) f l h.hl := by
    have e1 : (fun i : Fin l => (SkewRibbonPeriod.toCornerProfile Q).xi i.succ) =
        fun i : Fin l => (capBoard P h).row i.succ := by
      funext i; exact congrFun hQx i.succ
    have e2 : (fun j : Fin l => (SkewRibbonPeriod.toCornerProfile Q).zeta j.castSucc) =
        fun j : Fin l => (capBoard P h).col j.castSucc := by
      funext j; exact congrFun hQz j.castSucc
    rw [e1, e2]
    exact cap_proper_matrix_eq P h
  intro h0
  rw [(SkewRibbonPeriod.toCornerProfile Q).pderiv_schur_top, map_mul, map_pow, map_neg,
    map_one] at h0
  rcases mul_eq_zero.mp h0 with h2 | h2
  · exact absurd h2 (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · have h3 : c.residueMap (capProperMatrix (SkewRibbonPeriod.toCornerProfile P) f l h.hl).det = 0 := by
      rw [← hmat]; exact h2
    exact hreg ((c.residueMap_eq_zero_iff _).mp h3)

end Assembly

end SkewRestorationBash
