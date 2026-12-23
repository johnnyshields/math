/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCapRegular

/-!
# The cap link at the bottom of the parent

The first link of the Hessenberg chain keeps the original last column `ζ_m = 0` in place of the least
column of the lowest occurrence: with the occurrence's flags `f, ..., l`, the rows of the cap are
`ξ_{f+1}, ..., ξ_m` and its columns `ζ_f, ..., ζ_{l-1}, ζ_{l+1}, ..., ζ_m`.  Its proper corner is the
selected proper minor of the occurrence followed by the complete regular blocks below it, so it is
not divisible by the selected prime.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix
open SkewCofactorIndependence (BetaDiagram)

/-- Column indices of the bottom cap: `ζ_f, ..., ζ_{l-1}` and `ζ_{l+1}, ..., ζ_m`. -/
def botColIndex (f l i : ℕ) : ℕ := if f + i < l then f + i else f + i + 1

theorem botColIndex_strictMono (f l : ℕ) : StrictMono (botColIndex f l) := by
  intro i j hij
  unfold botColIndex
  split_ifs <;> omega

/-- The hypotheses of the bottom cap: the lowest occurrence has flags `f, ..., l ≤ m - 1`
(`m = f + n' + 1`), genuine flags before the last, and no cut between consecutive flags. -/
structure BotCapHyps {m : ℕ} (P : SkewGluing.Profile m) (f l n' : ℕ) : Prop where
  hm : f + n' + 1 = m
  hfl : f ≤ l
  hl : l < m
  hA : ∀ (j : ℕ) (hj : j + 1 < m + 1), f ≤ j → j < l →
    P.zeta ⟨j, by omega⟩ < P.xi ⟨j + 1, hj⟩
  hcut : ∀ (j : ℕ) (hj : j + 2 < m + 1), f ≤ j → j + 1 ≤ l →
    P.zeta ⟨j, by omega⟩ ≤ P.xi ⟨j + 2, hj⟩

section BotCap

variable {m : ℕ} (P : SkewGluing.Profile m) {f l n' : ℕ}

/-- The row index list of the bottom cap. -/
def botRho (m f n' : ℕ) (hm : f + n' + 1 = m) : Fin (n' + 1) → Fin (m + 1) :=
  fun i => ⟨f + 1 + i.val, by have := i.isLt; omega⟩

/-- The column index list of the bottom cap. -/
def botKappa (m f l n' : ℕ) (hm : f + n' + 1 = m) (hl : l < m) : Fin (n' + 1) → Fin (m + 1) :=
  fun i => ⟨botColIndex f l i.val, by
    have := i.isLt; unfold botColIndex; split_ifs <;> omega⟩

theorem botRho_strictMono (m f n' : ℕ) (hm : f + n' + 1 = m) : StrictMono (botRho m f n' hm) :=
  fun i j hij => by
    have : i.val < j.val := hij
    show f + 1 + i.val < f + 1 + j.val
    omega

theorem botKappa_strictMono (m f l n' : ℕ) (hm : f + n' + 1 = m) (hl : l < m) :
    StrictMono (botKappa m f l n' hm hl) :=
  fun i j hij => botColIndex_strictMono f l (show i.val < j.val from hij)

theorem bot_hne (h : BotCapHyps P f l n') (i : Fin (n' + 1)) :
    (profileBetaDiagram P).col (botKappa m f l n' h.hm h.hl i) <
      (profileBetaDiagram P).row (botRho m f n' h.hm i) := by
  change P.zeta ⟨botColIndex f l i.val, _⟩ < P.xi ⟨f + 1 + i.val, _⟩
  unfold botColIndex
  have hm := h.hm
  have hl := h.hl
  have hfl := h.hfl
  have hi := i.isLt
  by_cases h1 : f + i.val < l
  · simp only [h1, ↓reduceIte]
    have := h.hA (f + i.val) (by omega) (by omega) h1
    have e : (⟨f + i.val + 1, by omega⟩ : Fin (m + 1)) = ⟨f + 1 + i.val, by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [← e]; exact this
  · simp only [h1, ↓reduceIte]
    have := P.xi_sub_zeta ⟨f + i.val + 1, by omega⟩
    have hr : (0 : ℤ) < P.r ⟨f + i.val + 1, by omega⟩ := by exact_mod_cast P.r_pos _
    have e : (⟨f + 1 + i.val, by omega⟩ : Fin (m + 1)) = ⟨f + i.val + 1, by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [e]; omega

theorem bot_hconn (h : BotCapHyps P f l n') (i : Fin (n' + 1)) (hi : i.val + 1 < n' + 1) :
    (profileBetaDiagram P).col (botKappa m f l n' h.hm h.hl i) ≤
      (profileBetaDiagram P).row (botRho m f n' h.hm ⟨i.val + 1, hi⟩) := by
  change P.zeta ⟨botColIndex f l i.val, _⟩ ≤ P.xi ⟨f + 1 + (i.val + 1), _⟩
  unfold botColIndex
  have hm := h.hm
  have hl := h.hl
  have hfl := h.hfl
  have hi' := i.isLt
  by_cases h1 : f + i.val < l
  · simp only [h1, ↓reduceIte]
    have := h.hcut (f + i.val) (by omega) (by omega) (by omega)
    have e : (⟨f + i.val + 2, by omega⟩ : Fin (m + 1)) = ⟨f + 1 + (i.val + 1), by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [← e]; exact this
  · simp only [h1, ↓reduceIte]
    have := P.zeta_le_xi_succ ⟨f + i.val + 1, by omega⟩
    have e : (⟨f + 1 + (i.val + 1), by omega⟩ : Fin (m + 1)) = ⟨f + i.val + 1 + 1, by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [e]; exact this

/-- The bottom cap board. -/
noncomputable def botBoard (h : BotCapHyps P f l n') : BetaDiagram (n' + 1) :=
  sublistBoard (profileBetaDiagram P) (botRho m f n' h.hm) (botKappa m f l n' h.hm h.hl)
    (botRho_strictMono m f n' h.hm) (botKappa_strictMono m f l n' h.hm h.hl) (bot_hne P h)

/-- **The bottom cap is the beta diagram of a profile.** -/
theorem exists_bot_profile (h : BotCapHyps P f l n') :
    ∃ Q : SkewGluing.Profile n', Q.xi = (botBoard P h).row ∧ Q.zeta = (botBoard P h).col :=
  exists_profile_of_sublist_board _ _ _ _ _ _ (bot_hconn P h)

end BotCap

section BotDet

variable {m : ℕ}

/-- The row flag of the `i`-th row of the bottom cap's proper corner. -/
def botRowFlag (m f n' : ℕ) (hm : f + n' + 1 = m) (i : Fin n') : Fin m :=
  ⟨f + 1 + i.val, by have := i.isLt; omega⟩

/-- The column flag of the `i`-th column of the bottom cap's proper corner. -/
def botColFlag (m f l n' : ℕ) (hm : f + n' + 1 = m) (i : Fin n') : Fin m :=
  ⟨botColIndex f l i.val, by have := i.isLt; unfold botColIndex; split_ifs <;> omega⟩

/-- The proper corner of the bottom cap, as a submatrix of the parent's proper matrix. -/
noncomputable def botProperMatrix (Pc : CornerGluing.Profile m) (f l n' : ℕ) (hm : f + n' + 1 = m) :
    Matrix (Fin n') (Fin n') CornerGluing.Lambda :=
  (CornerGluing.jtMatrix (fun i : Fin m => Pc.xi i.succ)
    (fun j : Fin m => Pc.zeta j.castSucc)).submatrix (botRowFlag m f n' hm) (botColFlag m f l n' hm)

theorem bot_proper_matrix_eq (P : SkewGluing.Profile m) {f l n' : ℕ} (h : BotCapHyps P f l n') :
    CornerGluing.jtMatrix (fun i : Fin n' => (botBoard P h).row i.succ)
        (fun j : Fin n' => (botBoard P h).col j.castSucc) =
      botProperMatrix (SkewRibbonPeriod.toCornerProfile P) f l n' h.hm := by
  refine Matrix.ext fun i j => ?_
  simp only [CornerGluing.jtMatrix, Matrix.of_apply, botProperMatrix, Matrix.submatrix_apply]
  congr 1
  have hm := h.hm
  have hi := i.isLt
  have hj := j.isLt
  change (P.xi ⟨f + 1 + (i.val + 1), _⟩ - _) - (P.zeta ⟨botColIndex f l j.val, _⟩ - _) =
    P.xi (botRowFlag m f n' h.hm i).succ - P.zeta (botColFlag m f l n' h.hm j).castSucc
  have e1 : (botRowFlag m f n' h.hm i).succ = ⟨f + 1 + (i.val + 1), by omega⟩ :=
    Fin.ext (by simp only [Fin.val_succ, botRowFlag]; omega)
  have e2 : (botColFlag m f l n' h.hm j).castSucc = ⟨botColIndex f l j.val, by
      unfold botColIndex; split_ifs <;> omega⟩ := Fin.ext rfl
  rw [e1, e2]
  ring

theorem botColFlag_le_rowFlag {f l n' : ℕ} (hm : f + n' + 1 = m) (j : Fin n') :
    botColFlag m f l n' hm j ≤ botRowFlag m f n' hm j := by
  apply Fin.le_def.mpr
  change botColIndex f l j.val ≤ f + 1 + j.val
  unfold botColIndex
  split_ifs <;> omega

theorem botProperMatrix_blockTriangular (Pc : CornerGluing.Profile m) (f l n' : ℕ)
    (hm : f + n' + 1 = m) :
    (botProperMatrix Pc f l n' hm).BlockTriangular
      (fun i => interiorBlock Pc (botRowFlag m f n' hm i)) := by
  intro i j hij
  have hM := interior_polynomial_blockTriangular Pc
  have hle : interiorBlock Pc (botColFlag m f l n' hm j) ≤
      interiorBlock Pc (botRowFlag m f n' hm j) :=
    interiorBlock_mono Pc (botColFlag_le_rowFlag hm j)
  exact hM (lt_of_le_of_lt hle hij)

theorem botProperMatrix_det (Pc : CornerGluing.Profile m) (f l n' : ℕ) (hm : f + n' + 1 = m) :
    (botProperMatrix Pc f l n' hm).det =
      ∏ ℓ ∈ Finset.univ.image (fun i => interiorBlock Pc (botRowFlag m f n' hm i)),
        ((botProperMatrix Pc f l n' hm).toSquareBlock
          (fun i => interiorBlock Pc (botRowFlag m f n' hm i)) ℓ).det :=
  (botProperMatrix_blockTriangular Pc f l n' hm).det

end BotDet

section BotBlocks

variable {m : ℕ}

/-- The occurrence's label block of the bottom cap's proper corner is its selected minor. -/
theorem botProper_blockE_det (Pc : CornerGluing.Profile m) (ic : Fin m) (f l n' : ℕ)
    (hm : f + n' + 1 = m) (hl : l < m)
    (hfd : (interiorBlockFirst Pc ic).val = f) (hld : (interiorBlockLast Pc ic).val = l) :
    ((botProperMatrix Pc f l n' hm).toSquareBlock
        (fun i => interiorBlock Pc (botRowFlag m f n' hm i)) (interiorBlock Pc ic)).det =
      (originalSelectedMinor Pc ic).det := by
  classical
  have hfl : f ≤ l := by rw [← hfd, ← hld]; exact Fin.le_def.mp (interiorBlockFirst_le_last Pc ic)
  have hlen : interiorBlockLength Pc ic = l - f := by unfold interiorBlockLength; omega
  let b : Fin n' → ℕ := fun i => interiorBlock Pc (botRowFlag m f n' hm i)
  have hmem (j : Fin m) : interiorBlock Pc j = interiorBlock Pc ic ↔ f ≤ j.val ∧ j.val ≤ l := by
    rw [← mem_interiorBlockFiber Pc ic j, mem_interiorBlockFiber_iff, ← hfd, ← hld]
    exact Iff.rfl
  let φ : Fin (interiorBlockLength Pc ic) → {i : Fin n' // b i = interiorBlock Pc ic} :=
    fun k => ⟨⟨k.val, by have := k.isLt; omega⟩, by
      have := k.isLt
      simp only [b, botRowFlag]
      rw [hmem]
      change f ≤ f + 1 + k.val ∧ f + 1 + k.val ≤ l
      omega⟩
  have hφinj : Function.Injective φ := by
    intro k k' hkk
    have := congrArg (fun x => x.1.val) hkk
    exact Fin.ext this
  have hφsurj : Function.Surjective φ := by
    intro x
    obtain ⟨i, hi⟩ := x
    have hi' : f ≤ (botRowFlag m f n' hm i).val ∧ (botRowFlag m f n' hm i).val ≤ l :=
      (hmem _).mp hi
    simp only [botRowFlag] at hi'
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    exact Subtype.ext (Fin.ext rfl)
  have heq : ((botProperMatrix Pc f l n' hm).toSquareBlock b (interiorBlock Pc ic)).submatrix φ φ =
      originalSelectedMinor Pc ic := by
    refine Matrix.ext fun k k' => ?_
    have hk := k.isLt
    have hk' := k'.isLt
    have e1 : botRowFlag m f n' hm ⟨k.val, by omega⟩ =
        interiorSliceIndex (interiorBlockFirst Pc ic).val (interiorBlockLength Pc ic)
          (interiorBlock_interval_bound Pc ic) k.succ := by
      apply Fin.ext
      simp only [botRowFlag, interiorSliceIndex, Fin.val_succ]
      omega
    have e2 : botColFlag m f l n' hm ⟨k'.val, by omega⟩ =
        interiorSliceIndex (interiorBlockFirst Pc ic).val (interiorBlockLength Pc ic)
          (interiorBlock_interval_bound Pc ic) k'.castSucc := by
      apply Fin.ext
      have h1 : f + k'.val < l := by omega
      simp only [botColFlag, botColIndex, interiorSliceIndex, Fin.val_castSucc, h1, ↓reduceIte]
      omega
    change CornerGluing.hh (Pc.xi (botRowFlag m f n' hm ⟨k.val, _⟩).succ -
        Pc.zeta (botColFlag m f l n' hm ⟨k'.val, _⟩).castSucc) = _
    rw [e1, e2]
    rfl
  have hdet := Matrix.det_submatrix_equiv_self (Equiv.ofBijective φ ⟨hφinj, hφsurj⟩)
    ((botProperMatrix Pc f l n' hm).toSquareBlock b (interiorBlock Pc ic))
  rw [← heq]
  exact hdet.symm

/-- A label block below the occurrence is the parent's own diagonal block. -/
theorem botProper_blockM_det (Pc : CornerGluing.Profile m) (ic : Fin m) (f l n' : ℕ)
    (hm : f + n' + 1 = m) (hl : l < m)
    (hfd : (interiorBlockFirst Pc ic).val = f) (hld : (interiorBlockLast Pc ic).val = l)
    (ℓ : ℕ) (i0 : Fin n') (hi0 : interiorBlock Pc (botRowFlag m f n' hm i0) = ℓ)
    (hE : ℓ ≠ interiorBlock Pc ic) :
    ((botProperMatrix Pc f l n' hm).toSquareBlock
        (fun i => interiorBlock Pc (botRowFlag m f n' hm i)) ℓ).det =
      ((CornerGluing.jtMatrix (fun i : Fin m => Pc.xi i.succ)
          (fun j : Fin m => Pc.zeta j.castSucc)).toSquareBlock (interiorBlock Pc) ℓ).det := by
  classical
  have hfl : f ≤ l := by rw [← hfd, ← hld]; exact Fin.le_def.mp (interiorBlockFirst_le_last Pc ic)
  let b : Fin n' → ℕ := fun i => interiorBlock Pc (botRowFlag m f n' hm i)
  have hmem (j : Fin m) : interiorBlock Pc j = interiorBlock Pc ic ↔ f ≤ j.val ∧ j.val ≤ l := by
    rw [← mem_interiorBlockFiber Pc ic j, mem_interiorBlockFiber_iff, ← hfd, ← hld]
    exact Iff.rfl
  have hi0' : l < (botRowFlag m f n' hm i0).val := by
    have hA' : ¬ (f ≤ (botRowFlag m f n' hm i0).val ∧ (botRowFlag m f n' hm i0).val ≤ l) := by
      rw [← hmem]; intro h; exact hE (hi0.symm.trans h)
    simp only [botRowFlag] at hA' ⊢
    omega
  have habove (j : Fin m) (hj : interiorBlock Pc j = ℓ) : l < j.val := by
    by_contra hge
    have h1 : interiorBlock Pc j ≤ interiorBlock Pc ⟨l, hl⟩ :=
      interiorBlock_mono Pc (Fin.mk_le_mk.mpr (not_lt.mp hge))
    have h2 : interiorBlock Pc ⟨l, hl⟩ ≤ interiorBlock Pc (botRowFlag m f n' hm i0) :=
      interiorBlock_mono Pc (Fin.mk_le_mk.mpr hi0'.le)
    have hlm : interiorBlock Pc ⟨l, hl⟩ = interiorBlock Pc ic :=
      (hmem ⟨l, hl⟩).mpr ⟨hfl, le_rfl⟩
    apply hE
    rw [← hi0] at hj ⊢
    omega
  let ψ : {i : Fin n' // b i = ℓ} → {j : Fin m // interiorBlock Pc j = ℓ} :=
    fun x => ⟨botRowFlag m f n' hm x.1, x.2⟩
  have hψinj : Function.Injective ψ := by
    intro x y hxy
    have := congrArg (fun z => z.1.val) hxy
    apply Subtype.ext
    apply Fin.ext
    simp only [ψ, botRowFlag] at this
    omega
  have hψsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨j, hj⟩ := y
    have hbj := habove j hj
    have hjm := j.isLt
    refine ⟨⟨⟨j.val - f - 1, by omega⟩, ?_⟩, ?_⟩
    · have e : botRowFlag m f n' hm ⟨j.val - f - 1, by omega⟩ = j :=
        Fin.ext (by simp only [botRowFlag]; omega)
      simp only [b]
      rw [e]; exact hj
    · apply Subtype.ext
      apply Fin.ext
      simp only [ψ, botRowFlag]
      omega
  have heq : ((botProperMatrix Pc f l n' hm).toSquareBlock b ℓ) =
      ((CornerGluing.jtMatrix (fun i : Fin m => Pc.xi i.succ)
          (fun j : Fin m => Pc.zeta j.castSucc)).toSquareBlock (interiorBlock Pc) ℓ).submatrix ψ ψ := by
    refine Matrix.ext fun x y => ?_
    have hby := habove _ y.2
    have hcol : botColFlag m f l n' hm y.1 = botRowFlag m f n' hm y.1 := by
      apply Fin.ext
      simp only [botColFlag, botRowFlag, botColIndex] at hby ⊢
      split_ifs at hby ⊢ <;> omega
    change CornerGluing.hh (Pc.xi (botRowFlag m f n' hm x.1).succ -
        Pc.zeta (botColFlag m f l n' hm y.1).castSucc) =
      CornerGluing.hh (Pc.xi (botRowFlag m f n' hm x.1).succ -
        Pc.zeta (botRowFlag m f n' hm y.1).castSucc)
    rw [hcol]
  have hdet := Matrix.det_submatrix_equiv_self (Equiv.ofBijective ψ ⟨hψinj, hψsurj⟩)
    ((CornerGluing.jtMatrix (fun i : Fin m => Pc.xi i.succ)
          (fun j : Fin m => Pc.zeta j.castSucc)).toSquareBlock (interiorBlock Pc) ℓ)
  rw [heq]
  exact hdet

end BotBlocks

section BotAssembly

open SkewCornerDescent.Matrix.SelectedCoordinate

variable {m : ℕ}

/-- **The proper corner of the bottom cap is regular at the selected prime.** -/
theorem bot_proper_det_regular {X : Diagram} {hX : IsConnectedSkew X}
    (Pc : CornerGluing.Profile m) (ic : Fin m) (f l n' : ℕ) (hm : f + n' + 1 = m) (hl : l < m)
    (hfd : (interiorBlockFirst Pc ic).val = f) (hld : (interiorBlockLast Pc ic).val = l)
    (hgenE : Pc.zeta ic.castSucc < Pc.xi ic.succ)
    (hselE : CornerGluing.cellSchur X hX.1 = CornerGluing.cellSchur (interiorBlockCells Pc ic)
      (interiorBlockCells_connected Pc ic hgenE).1)
    (hmid : ∀ (j : Fin m) (hg : Pc.zeta j.castSucc < Pc.xi j.succ), l < j.val →
      CornerGluing.cellSchur X hX.1 ≠ CornerGluing.cellSchur (interiorBlockCells Pc j)
        (interiorBlockCells_connected Pc j hg).1) :
    ¬ CornerGluing.cellSchur X hX.1 ∣ (botProperMatrix Pc f l n' hm).det := by
  classical
  intro hdvd
  have hprime : Prime (CornerGluing.cellSchur X hX.1) :=
    (CornerGluing.irreducible_cellSchur hX).prime
  have hfl : f ≤ l := by rw [← hfd, ← hld]; exact Fin.le_def.mp (interiorBlockFirst_le_last Pc ic)
  rw [botProperMatrix_det] at hdvd
  obtain ⟨ℓ, hℓ, hd⟩ := (Prime.dvd_finset_prod_iff hprime _).mp hdvd
  obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp hℓ
  by_cases hE : interiorBlock Pc (botRowFlag m f n' hm i0) = interiorBlock Pc ic
  · rw [hE, botProper_blockE_det Pc ic f l n' hm hl hfd hld] at hd
    exact SelectedCoordinate.not_dvd_originalSelectedMinor (D := X) (hD := hX) Pc ic hgenE hselE hd
  rw [botProper_blockM_det Pc ic f l n' hm hl hfd hld _ i0 rfl hE] at hd
  set j0 := botRowFlag m f n' hm i0 with hj0
  have hmemE : interiorBlock Pc j0 = interiorBlock Pc ic ↔ f ≤ j0.val ∧ j0.val ≤ l := by
    rw [← mem_interiorBlockFiber Pc ic j0, mem_interiorBlockFiber_iff, ← hfd, ← hld]
    exact Iff.rfl
  have hbelow : l < j0.val := by
    have hA' : ¬ (f ≤ j0.val ∧ j0.val ≤ l) := fun h => hE (hmemE.mpr h)
    simp only [hj0, botRowFlag] at hA' ⊢
    omega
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

/-- The residue of the bottom cap's proper cofactor is nonzero. -/
theorem bot_residue_cofactor_regular {X : Diagram} {hX : IsConnectedSkew X}
    (c : SelectedCoordinate X hX) (P : SkewGluing.Profile m) {f l n' : ℕ} (h : BotCapHyps P f l n')
    (ic : Fin m)
    (hfd : (interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ic).val = f)
    (hld : (interiorBlockLast (SkewRibbonPeriod.toCornerProfile P) ic).val = l)
    (hgenE : (SkewRibbonPeriod.toCornerProfile P).zeta ic.castSucc <
      (SkewRibbonPeriod.toCornerProfile P).xi ic.succ)
    (hselE : CornerGluing.cellSchur X hX.1 = CornerGluing.cellSchur
      (interiorBlockCells (SkewRibbonPeriod.toCornerProfile P) ic)
      (interiorBlockCells_connected (SkewRibbonPeriod.toCornerProfile P) ic hgenE).1)
    (hmid : ∀ (j : Fin m) (hg : (SkewRibbonPeriod.toCornerProfile P).zeta j.castSucc <
        (SkewRibbonPeriod.toCornerProfile P).xi j.succ), l < j.val →
      CornerGluing.cellSchur X hX.1 ≠ CornerGluing.cellSchur
        (interiorBlockCells (SkewRibbonPeriod.toCornerProfile P) j)
        (interiorBlockCells_connected (SkewRibbonPeriod.toCornerProfile P) j hg).1)
    (Q : SkewGluing.Profile n') (hQx : Q.xi = (botBoard P h).row) (hQz : Q.zeta = (botBoard P h).col) :
    c.residueMap (MvPolynomial.pderiv (SkewRibbonPeriod.toCornerProfile Q).topVar
      (SkewRibbonPeriod.toCornerProfile Q).schur) ≠ 0 := by
  have hreg := bot_proper_det_regular (X := X) (hX := hX) (SkewRibbonPeriod.toCornerProfile P) ic f l n'
    h.hm h.hl hfd hld hgenE hselE hmid
  have hmat : CornerGluing.jtMatrix (fun i : Fin n' => (SkewRibbonPeriod.toCornerProfile Q).xi i.succ)
      (fun j : Fin n' => (SkewRibbonPeriod.toCornerProfile Q).zeta j.castSucc) =
      botProperMatrix (SkewRibbonPeriod.toCornerProfile P) f l n' h.hm := by
    have e1 : (fun i : Fin n' => (SkewRibbonPeriod.toCornerProfile Q).xi i.succ) =
        fun i : Fin n' => (botBoard P h).row i.succ := by
      funext i; exact congrFun hQx i.succ
    have e2 : (fun j : Fin n' => (SkewRibbonPeriod.toCornerProfile Q).zeta j.castSucc) =
        fun j : Fin n' => (botBoard P h).col j.castSucc := by
      funext j; exact congrFun hQz j.castSucc
    rw [e1, e2]
    exact bot_proper_matrix_eq P h
  intro h0
  rw [(SkewRibbonPeriod.toCornerProfile Q).pderiv_schur_top, map_mul, map_pow, map_neg,
    map_one] at h0
  rcases mul_eq_zero.mp h0 with h2 | h2
  · exact absurd h2 (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · have h3 : c.residueMap (botProperMatrix (SkewRibbonPeriod.toCornerProfile P) f l n' h.hm).det = 0 := by
      rw [← hmat]; exact h2
    exact hreg ((c.residueMap_eq_zero_iff _).mp h3)

end BotAssembly

end SkewRestorationBash
