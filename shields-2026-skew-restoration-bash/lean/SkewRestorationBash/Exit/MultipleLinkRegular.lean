/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkBoard
import SkewCornerDescent.Matrix.OriginalBlockRegularity
import SkewCornerDescent.Matrix.SelectedBlockRegularity

/-!
# The proper corner of a link is a submatrix of the proper matrix of the parent

The Jacobi-Trudi matrix of the proper corner of the link board of `exists_link_profile` is the
submatrix of the parent's proper matrix on the row flags `F + 1, ..., L` without `u` and the column
flags `F, ..., L - 1` without `v`.  This is the reindexing step before factoring its determinant
over the interior blocks of the parent.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

/-- The row flag of the `i`-th row of the proper corner of the link: flags `F + 1, ..., L`
without `u`. -/
def linkRowFlag (m F u n' : ℕ) (hL : F + n' + 2 ≤ m) (i : Fin n') : Fin m :=
  ⟨if F + i.val + 1 < u then F + i.val + 1 else F + i.val + 2, by split_ifs <;> omega⟩

/-- The column flag of the `j`-th column of the proper corner of the link: flags
`F, ..., L - 1` without `v`. -/
def linkColFlag (m F v n' : ℕ) (hL : F + n' + 2 ≤ m) (j : Fin n') : Fin m :=
  ⟨if F + j.val < v then F + j.val else F + j.val + 1, by split_ifs <;> omega⟩

theorem link_proper_matrix_eq {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}
    (h : LinkHyps P F v u n') :
    CornerGluing.jtMatrix
        (fun i : Fin n' => (sublistBoard (profileBetaDiagram P) (linkRho m F u n' h.hL)
          (linkKappa m F v n' h.hL) (linkRho_strictMono m F u n' h.hL)
          (linkKappa_strictMono m F v n' h.hL) (link_hne P h)).row i.succ)
        (fun j : Fin n' => (sublistBoard (profileBetaDiagram P) (linkRho m F u n' h.hL)
          (linkKappa m F v n' h.hL) (linkRho_strictMono m F u n' h.hL)
          (linkKappa_strictMono m F v n' h.hL) (link_hne P h)).col j.castSucc) =
      (CornerGluing.jtMatrix (fun i : Fin m => (SkewRibbonPeriod.toCornerProfile P).xi i.succ)
        (fun j : Fin m => (SkewRibbonPeriod.toCornerProfile P).zeta j.castSucc)).submatrix
        (linkRowFlag m F u n' h.hL) (linkColFlag m F v n' h.hL) := by
  refine Matrix.ext fun i j => ?_
  simp only [CornerGluing.jtMatrix, Matrix.of_apply, Matrix.submatrix_apply]
  congr 1
  change (P.xi ⟨linkRowIndex F u (i.val + 1), _⟩ - _) - (P.zeta ⟨linkColIndex F v j.val, _⟩ - _) =
    P.xi (linkRowFlag m F u n' h.hL i).succ - P.zeta (linkColFlag m F v n' h.hL j).castSucc
  have e1 : (linkRowFlag m F u n' h.hL i).succ = ⟨linkRowIndex F u (i.val + 1), by
      unfold linkRowIndex; split_ifs <;> have := h.hL <;> have := i.isLt <;> omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_succ, linkRowFlag, linkRowIndex]
    split_ifs <;> omega
  have e2 : (linkColFlag m F v n' h.hL j).castSucc = ⟨linkColIndex F v j.val, by
      unfold linkColIndex; split_ifs <;> have := h.hL <;> have := j.isLt <;> omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_castSucc, linkColFlag, linkColIndex]
  rw [e1, e2]
  ring

/-- The link board of a profile satisfying `LinkHyps`. -/
noncomputable def linkBoard {m : ℕ} (P : SkewGluing.Profile m) {F v u n' : ℕ}
    (h : LinkHyps P F v u n') : BetaDiagram (n' + 1) :=
  sublistBoard (profileBetaDiagram P) (linkRho m F u n' h.hL) (linkKappa m F v n' h.hL)
    (linkRho_strictMono m F u n' h.hL) (linkKappa_strictMono m F v n' h.hL) (link_hne P h)

section Det

open SkewCornerDescent.Matrix

variable {m : ℕ}

/-- The proper corner of the link, as a submatrix of the parent's proper matrix. -/
noncomputable def linkProperMatrix (Pc : CornerGluing.Profile m) (F v u n' : ℕ)
    (hL : F + n' + 2 ≤ m) : Matrix (Fin n') (Fin n') CornerGluing.Lambda :=
  (CornerGluing.jtMatrix (fun i : Fin m => Pc.xi i.succ) (fun j : Fin m => Pc.zeta j.castSucc)).submatrix
    (linkRowFlag m F u n' hL) (linkColFlag m F v n' hL)

theorem linkColFlag_le_rowFlag {F v u n' : ℕ} (hL : F + n' + 2 ≤ m) (j : Fin n') :
    linkColFlag m F v n' hL j ≤ linkRowFlag m F u n' hL j := by
  unfold linkColFlag linkRowFlag
  simp only [Fin.mk_le_mk]
  split_ifs <;> omega

/-- The proper corner of the link is block triangular for the label of its row flag. -/
theorem linkProperMatrix_blockTriangular (Pc : CornerGluing.Profile m) (F v u n' : ℕ)
    (hL : F + n' + 2 ≤ m) :
    (linkProperMatrix Pc F v u n' hL).BlockTriangular
      (fun i => interiorBlock Pc (linkRowFlag m F u n' hL i)) := by
  intro i j hij
  have hM := interior_polynomial_blockTriangular Pc
  have hle : interiorBlock Pc (linkColFlag m F v n' hL j) ≤
      interiorBlock Pc (linkRowFlag m F u n' hL j) :=
    interiorBlock_mono Pc (linkColFlag_le_rowFlag hL j)
  exact hM (lt_of_le_of_lt hle hij)

/-- The determinant of the link's proper corner is the product of its label blocks. -/
theorem linkProperMatrix_det (Pc : CornerGluing.Profile m) (F v u n' : ℕ)
    (hL : F + n' + 2 ≤ m) :
    (linkProperMatrix Pc F v u n' hL).det =
      ∏ ℓ ∈ Finset.univ.image (fun i => interiorBlock Pc (linkRowFlag m F u n' hL i)),
        ((linkProperMatrix Pc F v u n' hL).toSquareBlock
          (fun i => interiorBlock Pc (linkRowFlag m F u n' hL i)) ℓ).det :=
  (linkProperMatrix_blockTriangular Pc F v u n' hL).det

end Det

section GroupA

open SkewCornerDescent.Matrix

variable {m : ℕ}

/-- The earlier occurrence's label block of the link's proper corner is its selected minor. -/
theorem linkProper_blockA_det (Pc : CornerGluing.Profile m) (ia : Fin m) (u n' : ℕ)
    (hL : (interiorBlockFirst Pc ia).val + n' + 2 ≤ m)
    (hvu : (interiorBlockLast Pc ia).val < u) (hun : u ≤ (interiorBlockFirst Pc ia).val + n' + 1) :
    ((linkProperMatrix Pc (interiorBlockFirst Pc ia).val (interiorBlockLast Pc ia).val u n' hL).toSquareBlock
        (fun i => interiorBlock Pc (linkRowFlag m (interiorBlockFirst Pc ia).val u n' hL i))
        (interiorBlock Pc ia)).det = (originalSelectedMinor Pc ia).det := by
  classical
  set F := (interiorBlockFirst Pc ia).val with hF
  set v := (interiorBlockLast Pc ia).val with hv
  have hFv : F ≤ v := Fin.le_def.mp (interiorBlockFirst_le_last Pc ia)
  have hlen : interiorBlockLength Pc ia = v - F := rfl
  let b : Fin n' → ℕ := fun i => interiorBlock Pc (linkRowFlag m F u n' hL i)
  have hmem (j : Fin m) : interiorBlock Pc j = interiorBlock Pc ia ↔ F ≤ j.val ∧ j.val ≤ v := by
    rw [← mem_interiorBlockFiber Pc ia j, mem_interiorBlockFiber_iff]
    exact Iff.rfl
  let φ : Fin (interiorBlockLength Pc ia) → {i : Fin n' // b i = interiorBlock Pc ia} :=
    fun k => ⟨⟨k.val, by have := k.isLt; omega⟩, by
      have := k.isLt
      simp only [b, linkRowFlag]
      rw [hmem]
      have h1 : F + k.val + 1 < u := by omega
      simp only [h1, ↓reduceIte]
      change F ≤ F + k.val + 1 ∧ F + k.val + 1 ≤ v
      omega⟩
  have hφinj : Function.Injective φ := by
    intro k l hkl
    have := congrArg (fun x => x.1.val) hkl
    exact Fin.ext this
  have hφsurj : Function.Surjective φ := by
    intro x
    obtain ⟨i, hi⟩ := x
    have hi' : F ≤ (linkRowFlag m F u n' hL i).val ∧ (linkRowFlag m F u n' hL i).val ≤ v :=
      (hmem _).mp hi
    simp only [linkRowFlag] at hi'
    by_cases h1 : F + i.val + 1 < u
    · simp only [h1, ↓reduceIte] at hi'
      refine ⟨⟨i.val, by omega⟩, ?_⟩
      exact Subtype.ext (Fin.ext rfl)
    · simp only [h1, ↓reduceIte] at hi'
      omega
  have heq : ((linkProperMatrix Pc F v u n' hL).toSquareBlock b (interiorBlock Pc ia)).submatrix φ φ =
      originalSelectedMinor Pc ia := by
    refine Matrix.ext fun k l => ?_
    have hk := k.isLt
    have hl := l.isLt
    have e1 : linkRowFlag m F u n' hL ⟨k.val, by omega⟩ =
        interiorSliceIndex (interiorBlockFirst Pc ia).val (interiorBlockLength Pc ia)
          (interiorBlock_interval_bound Pc ia) k.succ := by
      apply Fin.ext
      have h1 : F + k.val + 1 < u := by omega
      simp only [linkRowFlag, interiorSliceIndex, Fin.val_succ, h1, ↓reduceIte]
      omega
    have e2 : linkColFlag m F v n' hL ⟨l.val, by omega⟩ =
        interiorSliceIndex (interiorBlockFirst Pc ia).val (interiorBlockLength Pc ia)
          (interiorBlock_interval_bound Pc ia) l.castSucc := by
      apply Fin.ext
      have h1 : F + l.val < v := by omega
      simp only [linkColFlag, interiorSliceIndex, Fin.val_castSucc, h1, ↓reduceIte]
      omega
    change CornerGluing.hh (Pc.xi (linkRowFlag m F u n' hL ⟨k.val, _⟩).succ -
        Pc.zeta (linkColFlag m F v n' hL ⟨l.val, _⟩).castSucc) = _
    rw [e1, e2]
    rfl
  have hdet := Matrix.det_submatrix_equiv_self (Equiv.ofBijective φ ⟨hφinj, hφsurj⟩)
    ((linkProperMatrix Pc F v u n' hL).toSquareBlock b (interiorBlock Pc ia))
  rw [← heq]
  exact hdet.symm

end GroupA

section GroupB

open SkewCornerDescent.Matrix

variable {m : ℕ}

/-- The later occurrence's label block of the link's proper corner is its selected minor. -/
theorem linkProper_blockB_det (Pc : CornerGluing.Profile m) (ib : Fin m) (F v n' : ℕ)
    (hL : F + n' + 2 ≤ m) (hFv : F ≤ v) (hvu : v < (interiorBlockFirst Pc ib).val)
    (hn : (interiorBlockLast Pc ib).val = F + n' + 1) :
    ((linkProperMatrix Pc F v (interiorBlockFirst Pc ib).val n' hL).toSquareBlock
        (fun i => interiorBlock Pc
          (linkRowFlag m F (interiorBlockFirst Pc ib).val n' hL i))
        (interiorBlock Pc ib)).det = (originalSelectedMinor Pc ib).det := by
  classical
  set u := (interiorBlockFirst Pc ib).val with hu
  set L := (interiorBlockLast Pc ib).val with hLdef
  have huL : u ≤ L := Fin.le_def.mp (interiorBlockFirst_le_last Pc ib)
  have hlen : interiorBlockLength Pc ib = L - u := rfl
  let b : Fin n' → ℕ := fun i => interiorBlock Pc (linkRowFlag m F u n' hL i)
  have hmem (j : Fin m) : interiorBlock Pc j = interiorBlock Pc ib ↔ u ≤ j.val ∧ j.val ≤ L := by
    rw [← mem_interiorBlockFiber Pc ib j, mem_interiorBlockFiber_iff]
    exact Iff.rfl
  let φ : Fin (interiorBlockLength Pc ib) → {i : Fin n' // b i = interiorBlock Pc ib} :=
    fun k => ⟨⟨u - F - 1 + k.val, by have := k.isLt; omega⟩, by
      have := k.isLt
      simp only [b, linkRowFlag]
      rw [hmem]
      have h1 : ¬ (F + (u - F - 1 + k.val) + 1 < u) := by omega
      simp only [h1, ↓reduceIte]
      change u ≤ F + (u - F - 1 + k.val) + 2 ∧ F + (u - F - 1 + k.val) + 2 ≤ L
      omega⟩
  have hφinj : Function.Injective φ := by
    intro k l hkl
    have := congrArg (fun x => x.1.val) hkl
    apply Fin.ext
    simp only [φ] at this
    omega
  have hφsurj : Function.Surjective φ := by
    intro x
    obtain ⟨i, hi⟩ := x
    have hi' : u ≤ (linkRowFlag m F u n' hL i).val ∧ (linkRowFlag m F u n' hL i).val ≤ L :=
      (hmem _).mp hi
    simp only [linkRowFlag] at hi'
    by_cases h1 : F + i.val + 1 < u
    · simp only [h1, ↓reduceIte] at hi'
      omega
    · simp only [h1, ↓reduceIte] at hi'
      have hk : i.val - (u - F - 1) < interiorBlockLength Pc ib := by omega
      refine ⟨⟨i.val - (u - F - 1), hk⟩, ?_⟩
      apply Subtype.ext
      apply Fin.ext
      simp only [φ]
      omega
  have heq : ((linkProperMatrix Pc F v u n' hL).toSquareBlock b (interiorBlock Pc ib)).submatrix φ φ =
      originalSelectedMinor Pc ib := by
    refine Matrix.ext fun k l => ?_
    have hk := k.isLt
    have hl := l.isLt
    have e1 : linkRowFlag m F u n' hL ⟨u - F - 1 + k.val, by omega⟩ =
        interiorSliceIndex (interiorBlockFirst Pc ib).val (interiorBlockLength Pc ib)
          (interiorBlock_interval_bound Pc ib) k.succ := by
      apply Fin.ext
      have h1 : ¬ (F + (u - F - 1 + k.val) + 1 < u) := by omega
      simp only [linkRowFlag, interiorSliceIndex, Fin.val_succ, h1, ↓reduceIte]
      omega
    have e2 : linkColFlag m F v n' hL ⟨u - F - 1 + l.val, by omega⟩ =
        interiorSliceIndex (interiorBlockFirst Pc ib).val (interiorBlockLength Pc ib)
          (interiorBlock_interval_bound Pc ib) l.castSucc := by
      apply Fin.ext
      have h1 : ¬ (F + (u - F - 1 + l.val) < v) := by omega
      simp only [linkColFlag, interiorSliceIndex, Fin.val_castSucc, h1, ↓reduceIte]
      omega
    change CornerGluing.hh (Pc.xi (linkRowFlag m F u n' hL ⟨u - F - 1 + k.val, _⟩).succ -
        Pc.zeta (linkColFlag m F v n' hL ⟨u - F - 1 + l.val, _⟩).castSucc) = _
    rw [e1, e2]
    rfl
  have hdet := Matrix.det_submatrix_equiv_self (Equiv.ofBijective φ ⟨hφinj, hφsurj⟩)
    ((linkProperMatrix Pc F v u n' hL).toSquareBlock b (interiorBlock Pc ib))
  rw [← heq]
  exact hdet.symm

end GroupB

section GroupM

open SkewCornerDescent.Matrix

variable {m : ℕ}

/-- A label block strictly between the two occurrences is the parent's own diagonal block. -/
theorem linkProper_blockM_det (Pc : CornerGluing.Profile m) (ia ib : Fin m) (n' : ℕ)
    (hL : (interiorBlockFirst Pc ia).val + n' + 2 ≤ m)
    (hvu : (interiorBlockLast Pc ia).val < (interiorBlockFirst Pc ib).val)
    (hn : (interiorBlockLast Pc ib).val = (interiorBlockFirst Pc ia).val + n' + 1)
    (ℓ : ℕ) (i0 : Fin n')
    (hi0 : interiorBlock Pc (linkRowFlag m (interiorBlockFirst Pc ia).val
      (interiorBlockFirst Pc ib).val n' hL i0) = ℓ)
    (hA : ℓ ≠ interiorBlock Pc ia) (hB : ℓ ≠ interiorBlock Pc ib) :
    ((linkProperMatrix Pc (interiorBlockFirst Pc ia).val (interiorBlockLast Pc ia).val
        (interiorBlockFirst Pc ib).val n' hL).toSquareBlock
        (fun i => interiorBlock Pc (linkRowFlag m (interiorBlockFirst Pc ia).val
          (interiorBlockFirst Pc ib).val n' hL i)) ℓ).det =
      ((CornerGluing.jtMatrix (fun i : Fin m => Pc.xi i.succ)
          (fun j : Fin m => Pc.zeta j.castSucc)).toSquareBlock (interiorBlock Pc) ℓ).det := by
  classical
  set F := (interiorBlockFirst Pc ia).val with hF
  set v := (interiorBlockLast Pc ia).val with hv
  set u := (interiorBlockFirst Pc ib).val with hu
  set L := (interiorBlockLast Pc ib).val with hLdef
  have hFv : F ≤ v := Fin.le_def.mp (interiorBlockFirst_le_last Pc ia)
  have huL : u ≤ L := Fin.le_def.mp (interiorBlockFirst_le_last Pc ib)
  let b : Fin n' → ℕ := fun i => interiorBlock Pc (linkRowFlag m F u n' hL i)
  -- the fibers of the two occurrences
  have hmemA (j : Fin m) : interiorBlock Pc j = interiorBlock Pc ia ↔ F ≤ j.val ∧ j.val ≤ v := by
    rw [← mem_interiorBlockFiber Pc ia j, mem_interiorBlockFiber_iff]
    exact Iff.rfl
  have hmemB (j : Fin m) : interiorBlock Pc j = interiorBlock Pc ib ↔ u ≤ j.val ∧ j.val ≤ L := by
    rw [← mem_interiorBlockFiber Pc ib j, mem_interiorBlockFiber_iff]
    exact Iff.rfl
  -- the flag of row i0 lies strictly between the occurrences
  have hi0' : v < (linkRowFlag m F u n' hL i0).val ∧ (linkRowFlag m F u n' hL i0).val < u := by
    have hA' : ¬ (F ≤ (linkRowFlag m F u n' hL i0).val ∧ (linkRowFlag m F u n' hL i0).val ≤ v) := by
      rw [← hmemA]; intro h; exact hA (hi0.symm.trans h)
    have hB' : ¬ (u ≤ (linkRowFlag m F u n' hL i0).val ∧ (linkRowFlag m F u n' hL i0).val ≤ L) := by
      rw [← hmemB]; intro h; exact hB (hi0.symm.trans h)
    have := i0.isLt
    simp only [linkRowFlag] at hA' hB' ⊢
    split_ifs at hA' hB' ⊢ <;> omega
  -- every flag with label ℓ lies strictly between them
  have hbetween (j : Fin m) (hj : interiorBlock Pc j = ℓ) : v < j.val ∧ j.val < u := by
    have hj0 : interiorBlock Pc (linkRowFlag m F u n' hL i0) = interiorBlock Pc j := hi0.trans hj.symm
    have hfib := (mem_interiorBlockFiber_iff Pc j (linkRowFlag m F u n' hL i0)).mp
      ((mem_interiorBlockFiber Pc j _).mpr hj0)
    have hfj := (mem_interiorBlockFiber_iff Pc j j).mp (by simp)
    -- if the block of j reached v or u, it would contain the flag of ia or ib
    have hvA : interiorBlock Pc ⟨v, by omega⟩ = interiorBlock Pc ia :=
      (hmemA ⟨v, by omega⟩).mpr ⟨hFv, le_rfl⟩
    have huB : interiorBlock Pc ⟨u, by omega⟩ = interiorBlock Pc ib :=
      (hmemB ⟨u, by omega⟩).mpr ⟨le_rfl, huL⟩
    have hfirst := Fin.le_def.mp hfj.1
    have hlast := Fin.le_def.mp hfj.2
    have hf1 := Fin.le_def.mp hfib.1
    have hf2 := Fin.le_def.mp hfib.2
    constructor
    · by_contra hcon
      have hmem : interiorBlock Pc ⟨v, by omega⟩ = interiorBlock Pc j := by
        rw [← mem_interiorBlockFiber, mem_interiorBlockFiber_iff]
        refine ⟨Fin.le_def.mpr ?_, Fin.le_def.mpr ?_⟩ <;> simp only <;> omega
      exact hA (hj.symm.trans (hmem.symm.trans hvA))
    · by_contra hcon
      have hmem : interiorBlock Pc ⟨u, by omega⟩ = interiorBlock Pc j := by
        rw [← mem_interiorBlockFiber, mem_interiorBlockFiber_iff]
        refine ⟨Fin.le_def.mpr ?_, Fin.le_def.mpr ?_⟩ <;> simp only <;> omega
      exact hB (hj.symm.trans (hmem.symm.trans huB))
  let ψ : {i : Fin n' // b i = ℓ} → {j : Fin m // interiorBlock Pc j = ℓ} :=
    fun x => ⟨linkRowFlag m F u n' hL x.1, x.2⟩
  have hψinj : Function.Injective ψ := by
    intro x y hxy
    have := congrArg (fun z => z.1.val) hxy
    apply Subtype.ext
    apply Fin.ext
    simp only [ψ, linkRowFlag] at this
    have hx := x.1.isLt
    have hy := y.1.isLt
    have hbx := hbetween _ x.2
    have hby := hbetween _ y.2
    simp only [linkRowFlag] at hbx hby
    split_ifs at this hbx hby <;> omega
  have hψsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨j, hj⟩ := y
    have hbj := hbetween j hj
    refine ⟨⟨⟨j.val - F - 1, by omega⟩, ?_⟩, ?_⟩
    · have h1 : F + (j.val - F - 1) + 1 < u := by omega
      simp only [b, linkRowFlag, h1, ↓reduceIte]
      have : (⟨F + (j.val - F - 1) + 1, by omega⟩ : Fin m) = j := Fin.ext (by simp only; omega)
      rw [this]; exact hj
    · apply Subtype.ext
      apply Fin.ext
      have h1 : F + (j.val - F - 1) + 1 < u := by omega
      simp only [ψ, linkRowFlag, h1, ↓reduceIte]
      omega
  have heq : ((linkProperMatrix Pc F v u n' hL).toSquareBlock b ℓ) =
      ((CornerGluing.jtMatrix (fun i : Fin m => Pc.xi i.succ)
          (fun j : Fin m => Pc.zeta j.castSucc)).toSquareBlock (interiorBlock Pc) ℓ).submatrix ψ ψ := by
    refine Matrix.ext fun x y => ?_
    have hbx := hbetween _ x.2
    have hby := hbetween _ y.2
    have hcol : linkColFlag m F v n' hL y.1 = linkRowFlag m F u n' hL y.1 := by
      apply Fin.ext
      simp only [linkColFlag, linkRowFlag, linkRowFlag] at hby ⊢
      have := y.1.isLt
      split_ifs at hby ⊢ <;> omega
    change CornerGluing.hh (Pc.xi (linkRowFlag m F u n' hL x.1).succ -
        Pc.zeta (linkColFlag m F v n' hL y.1).castSucc) =
      CornerGluing.hh (Pc.xi (linkRowFlag m F u n' hL x.1).succ -
        Pc.zeta (linkRowFlag m F u n' hL y.1).castSucc)
    rw [hcol]
  have hdet := Matrix.det_submatrix_equiv_self (Equiv.ofBijective ψ ⟨hψinj, hψsurj⟩)
    ((CornerGluing.jtMatrix (fun i : Fin m => Pc.xi i.succ)
          (fun j : Fin m => Pc.zeta j.castSucc)).toSquareBlock (interiorBlock Pc) ℓ)
  rw [heq]
  exact hdet

end GroupM

section Assembly

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

variable {m : ℕ}

/-- **The proper corner of the link is regular at the selected prime.**  Two occurrences of the
selected prime as interior blocks `ia`, `ib` of the parent, with every genuine block strictly
between them distinct from the selected prime, give a link whose proper corner is not divisible
by it. -/
theorem link_proper_det_regular {X : Diagram} {hX : IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (Pc : CornerGluing.Profile m) (ia ib : Fin m) (n' : ℕ)
    (hL : (interiorBlockFirst Pc ia).val + n' + 2 ≤ m)
    (hvu : (interiorBlockLast Pc ia).val < (interiorBlockFirst Pc ib).val)
    (hn : (interiorBlockLast Pc ib).val = (interiorBlockFirst Pc ia).val + n' + 1)
    (hgenA : Pc.zeta ia.castSucc < Pc.xi ia.succ)
    (hgenB : Pc.zeta ib.castSucc < Pc.xi ib.succ)
    (hselA : CornerGluing.cellSchur X hX.1 = CornerGluing.cellSchur (interiorBlockCells Pc ia)
      (interiorBlockCells_connected Pc ia hgenA).1)
    (hselB : CornerGluing.cellSchur X hX.1 = CornerGluing.cellSchur (interiorBlockCells Pc ib)
      (interiorBlockCells_connected Pc ib hgenB).1)
    (hmid : ∀ (j : Fin m) (hg : Pc.zeta j.castSucc < Pc.xi j.succ),
      (interiorBlockLast Pc ia).val < j.val → j.val < (interiorBlockFirst Pc ib).val →
      CornerGluing.cellSchur X hX.1 ≠ CornerGluing.cellSchur (interiorBlockCells Pc j)
        (interiorBlockCells_connected Pc j hg).1) :
    ¬ CornerGluing.cellSchur X hX.1 ∣ (linkProperMatrix Pc (interiorBlockFirst Pc ia).val
      (interiorBlockLast Pc ia).val (interiorBlockFirst Pc ib).val n' hL).det := by
  classical
  intro hdvd
  have hprime : Prime (CornerGluing.cellSchur X hX.1) := (CornerGluing.irreducible_cellSchur hX).prime
  rw [linkProperMatrix_det] at hdvd
  obtain ⟨ℓ, hℓ, hd⟩ := (Prime.dvd_finset_prod_iff hprime _).mp hdvd
  obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp hℓ
  by_cases hA : interiorBlock Pc (linkRowFlag m (interiorBlockFirst Pc ia).val
      (interiorBlockFirst Pc ib).val n' hL i0) = interiorBlock Pc ia
  · rw [hA, linkProper_blockA_det Pc ia (interiorBlockFirst Pc ib).val n' hL hvu
      (by have := Fin.le_def.mp (interiorBlockFirst_le_last Pc ib); omega)] at hd
    exact SelectedCoordinate.not_dvd_originalSelectedMinor (D := X) (hD := hX) Pc ia hgenA hselA hd
  by_cases hB : interiorBlock Pc (linkRowFlag m (interiorBlockFirst Pc ia).val
      (interiorBlockFirst Pc ib).val n' hL i0) = interiorBlock Pc ib
  · rw [hB, linkProper_blockB_det Pc ib (interiorBlockFirst Pc ia).val
      (interiorBlockLast Pc ia).val n' hL (Fin.le_def.mp (interiorBlockFirst_le_last Pc ia)) hvu hn]
      at hd
    exact SelectedCoordinate.not_dvd_originalSelectedMinor (D := X) (hD := hX) Pc ib hgenB hselB hd
  rw [linkProper_blockM_det Pc ia ib n' hL hvu hn _ i0 rfl hA hB] at hd
  -- the diagonal block of the parent at this label
  set j0 := linkRowFlag m (interiorBlockFirst Pc ia).val (interiorBlockFirst Pc ib).val n' hL i0
    with hj0
  have hbtw : (interiorBlockLast Pc ia).val < j0.val ∧ j0.val < (interiorBlockFirst Pc ib).val := by
    have hmemA : interiorBlock Pc j0 = interiorBlock Pc ia ↔
        (interiorBlockFirst Pc ia).val ≤ j0.val ∧ j0.val ≤ (interiorBlockLast Pc ia).val := by
      rw [← mem_interiorBlockFiber Pc ia j0, mem_interiorBlockFiber_iff]; exact Iff.rfl
    have hmemB : interiorBlock Pc j0 = interiorBlock Pc ib ↔
        (interiorBlockFirst Pc ib).val ≤ j0.val ∧ j0.val ≤ (interiorBlockLast Pc ib).val := by
      rw [← mem_interiorBlockFiber Pc ib j0, mem_interiorBlockFiber_iff]; exact Iff.rfl
    have hA' : ¬ ((interiorBlockFirst Pc ia).val ≤ j0.val ∧ j0.val ≤ (interiorBlockLast Pc ia).val) :=
      fun h => hA (hmemA.mpr h)
    have hB' : ¬ ((interiorBlockFirst Pc ib).val ≤ j0.val ∧ j0.val ≤ (interiorBlockLast Pc ib).val) :=
      fun h => hB (hmemB.mpr h)
    have := i0.isLt
    simp only [hj0, linkRowFlag] at hA' hB' ⊢
    have hFv := Fin.le_def.mp (interiorBlockFirst_le_last Pc ia)
    have huL := Fin.le_def.mp (interiorBlockFirst_le_last Pc ib)
    split_ifs at hA' hB' ⊢ <;> omega
  by_cases hg : Pc.zeta j0.castSucc < Pc.xi j0.succ
  · have hne := hmid j0 hg hbtw.1 hbtw.2
    exact SelectedCoordinate.not_dvd_originalBlock (D := X) (hD := hX) Pc j0 hg hne hd
  · -- an empty row is a unit block
    have hle := Pc.zeta_le_xi_succ j0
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

end Assembly

section Final

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

variable {m : ℕ}

/-- **The residue of the link's proper cofactor is nonzero.**  For the link profile `Q` of two
occurrences of the selected prime (`exists_link_profile`), `c.residueMap (pderiv Q.topVar Q.schur)`
does not vanish. -/
theorem link_residue_cofactor_regular {X : Diagram} {hX : IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (P : SkewGluing.Profile m) (ia ib : Fin m) (n' : ℕ)
    (h : LinkHyps P (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ia).val
      (interiorBlockLast (SkewRibbonPeriod.toCornerProfile P) ia).val
      (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ib).val n')
    (hn : (interiorBlockLast (SkewRibbonPeriod.toCornerProfile P) ib).val =
      (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ia).val + n' + 1)
    (hgenA : (SkewRibbonPeriod.toCornerProfile P).zeta ia.castSucc <
      (SkewRibbonPeriod.toCornerProfile P).xi ia.succ)
    (hgenB : (SkewRibbonPeriod.toCornerProfile P).zeta ib.castSucc <
      (SkewRibbonPeriod.toCornerProfile P).xi ib.succ)
    (hselA : CornerGluing.cellSchur X hX.1 =
      CornerGluing.cellSchur (interiorBlockCells (SkewRibbonPeriod.toCornerProfile P) ia)
        (interiorBlockCells_connected (SkewRibbonPeriod.toCornerProfile P) ia hgenA).1)
    (hselB : CornerGluing.cellSchur X hX.1 =
      CornerGluing.cellSchur (interiorBlockCells (SkewRibbonPeriod.toCornerProfile P) ib)
        (interiorBlockCells_connected (SkewRibbonPeriod.toCornerProfile P) ib hgenB).1)
    (hmid : ∀ (j : Fin m) (hg : (SkewRibbonPeriod.toCornerProfile P).zeta j.castSucc <
        (SkewRibbonPeriod.toCornerProfile P).xi j.succ),
      (interiorBlockLast (SkewRibbonPeriod.toCornerProfile P) ia).val < j.val →
      j.val < (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ib).val →
      CornerGluing.cellSchur X hX.1 ≠ CornerGluing.cellSchur
        (interiorBlockCells (SkewRibbonPeriod.toCornerProfile P) j)
        (interiorBlockCells_connected (SkewRibbonPeriod.toCornerProfile P) j hg).1)
    (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard P h).row) (hQz : Q.zeta = (linkBoard P h).col) :
    c.residueMap (MvPolynomial.pderiv (SkewRibbonPeriod.toCornerProfile Q).topVar
      (SkewRibbonPeriod.toCornerProfile Q).schur) ≠ 0 := by
  have hreg := link_proper_det_regular c (SkewRibbonPeriod.toCornerProfile P) ia ib n' h.hL
    (by have := h.hvu; exact this) hn hgenA hgenB hselA hselB hmid
  have hmat : CornerGluing.jtMatrix (fun i : Fin n' => (SkewRibbonPeriod.toCornerProfile Q).xi i.succ)
      (fun j : Fin n' => (SkewRibbonPeriod.toCornerProfile Q).zeta j.castSucc) =
      linkProperMatrix (SkewRibbonPeriod.toCornerProfile P)
        (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ia).val
        (interiorBlockLast (SkewRibbonPeriod.toCornerProfile P) ia).val
        (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ib).val n' h.hL := by
    have e1 : (fun i : Fin n' => (SkewRibbonPeriod.toCornerProfile Q).xi i.succ) =
        fun i : Fin n' => (linkBoard P h).row i.succ := by
      funext i; exact congrFun hQx i.succ
    have e2 : (fun j : Fin n' => (SkewRibbonPeriod.toCornerProfile Q).zeta j.castSucc) =
        fun j : Fin n' => (linkBoard P h).col j.castSucc := by
      funext j; exact congrFun hQz j.castSucc
    rw [e1, e2]
    exact link_proper_matrix_eq P h
  intro h0
  rw [(SkewRibbonPeriod.toCornerProfile Q).pderiv_schur_top, map_mul, map_pow, map_neg,
    map_one] at h0
  rcases mul_eq_zero.mp h0 with h2 | h2
  · exact absurd h2 (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · have h3 : c.residueMap (linkProperMatrix (SkewRibbonPeriod.toCornerProfile P)
        (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ia).val
        (interiorBlockLast (SkewRibbonPeriod.toCornerProfile P) ia).val
        (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ib).val n' h.hL).det = 0 := by
      rw [← hmat]; exact h2
    exact hreg ((c.residueMap_eq_zero_iff _).mp h3)

end Final

end SkewRestorationBash
