-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs4Source.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs4Source.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs4Source.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs4Main
import SkewRibbonRecognition.Completion.ActivationProofs3Blocks
import SkewRibbonRecognition.Cofaces.TwoCopyActual
import SkewRibbonRecognition.Comparison.CurrentDegree
import SkewRibbonRecognition.Completion.ActivationProofs4Reindex

/-!
# The actual ordinary source as value data

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` (`app:physical`).
For an ordinary case-(a) finer `μ` of period `r`, width `w` and phases `(s, t)`, the lists
`B₊, C₊, B₋, C₋` of `TwoCopyOrdinary`, listed decreasingly (`srcB`, `srcC`, `srcB'`, `srcC'`),
satisfy `OrdVals` (`srcOrdVals`).

Sorry-free.
-/

namespace SkewRibbonRecognition

set_option linter.unusedSectionVars false

open SkewGluing SkewRibbonRecognition.Comparison

variable {μ : MarkedInner} {s t : ℤ}

/-- The mark rows `B₊`, decreasing. -/
noncomputable def srcB (μ : MarkedInner) : Fin (ordBp μ).card → ℤ :=
  decList (ordBp μ) (ordBp μ).card

/-- The mark columns `C₊`, decreasing. -/
noncomputable def srcC (μ : MarkedInner) (t : ℤ) : Fin (ordBp μ).card → ℤ :=
  decList (ordCp μ t) (ordBp μ).card

/-- The private rows `B₋`, decreasing. -/
noncomputable def srcB' (μ : MarkedInner) : Fin (ordBm μ).card → ℤ :=
  decList (ordBm μ) (ordBm μ).card

/-- The private columns `C₋`, decreasing. -/
noncomputable def srcC' (μ : MarkedInner) : Fin (ordBm μ).card → ℤ :=
  decList (ordCm μ) (ordBm μ).card

open SkewRibbonRecognition.Comparison in
/-- The derivation `∂_{h_k}` over `ℤ`. -/
noncomputable def dhZ (k : ℕ+) : Derivation ℤ Lambda Lambda := (dh k).restrictScalars ℤ

open SkewRibbonRecognition.Comparison in
theorem dhZ_hh (k : ℕ+) (m : ℤ) : dhZ k (hh m) = if m = (k : ℤ) then 1 else 0 := by
  unfold dhZ; rw [Derivation.restrictScalars_apply]; exact dh_hh k m

section Source

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

theorem srcOrdVals : OrdVals (srcB μ) (srcC μ t) (srcB' μ) (srcC' μ) μ.period μ.width s t := by
  have hCp := card_ordCp hμ hW hca hph
  have hCm := card_ordCm hμ hW hca hph
  obtain ⟨hp, hm, hcp, hcm⟩ := ordLists_bounds hμ hW hca hph
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  have sb := decList_strictAnti (ordBp μ) (rfl : (ordBp μ).card = _)
  have sc := decList_strictAnti (ordCp μ t) hCp
  have sb' := decList_strictAnti (ordBm μ) (rfl : (ordBm μ).card = _)
  have sc' := decList_strictAnti (ordCm μ) hCm
  exact ⟨sb.injective, sc.injective, sb'.injective, sc'.injective,
    fun i => ⟨(hp i).1, (hp i).2.1⟩, fun i => (hp i).2.2,
    fun j => ⟨(hcp j).1, (hcp j).2.1⟩, fun j => (hcp j).2.2,
    fun m => ⟨(hm m).1, (hm m).2⟩, fun n => ⟨(hcm n).1, (hcm n).2⟩,
    ⟨hs1, hsv⟩, ⟨ht0, htv.le⟩, hvr,
    fun i i' => by
      change decList (ordBp μ) _ i < decList (ordBp μ) _ i' ↔
        decList (ordCp μ t) _ i < decList (ordCp μ t) _ i'
      rw [sb.lt_iff_gt, sc.lt_iff_gt],
    fun m m' => by
      change decList (ordBm μ) _ m < decList (ordBm μ) _ m' ↔
        decList (ordCm μ) _ m < decList (ordCm μ) _ m'
      rw [sb'.lt_iff_gt, sc'.lt_iff_gt]⟩

end Source

/-- The reindexing of the two-copy index set of `OrdVals` to the two-copy order of
`TwoCopyActual`: `(τ, μ, λ ; τ, μ ; τ₀) ↦ (second B₊, first B₋, first B₊ ; final, second B₋ ; port)`. -/
def zTc (ι κ : Type*) : ZIx ι κ ≃ TwoIdx ι κ ι where
  toFun := Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inr (Sum.inl i))))
      fun m => Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))) fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
      (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun m => Sum.inl (Sum.inl (Sum.inr (Sum.inr m)))))
    fun _ => Sum.inr ()
  invFun := Sum.elim (Sum.elim (Sum.elim
      (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inr i))) fun m => Sum.inl (Sum.inl (Sum.inl (Sum.inr m))))
      (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) fun m => Sum.inl (Sum.inr (Sum.inr m))))
      fun i => Sum.inl (Sum.inr (Sum.inl i))) fun _ => Sum.inr ()
  left_inv := by
    rintro ((((i | m) | i) | (i | m)) | ⟨⟩) <;> rfl
  right_inv := by
    rintro (((((i | m) | (i | m)) | i)) | ⟨⟩) <;> rfl

section Source

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

theorem zRowVal_eq (x : ZIx (Fin (ordBp μ).card) (Fin (ordBm μ).card)) :
    zRowVal (srcB μ) (srcB' μ) μ.period s x = tcRow μ s (zTc _ _ x) := by
  rcases x with (((i | m) | i) | (i | m)) | ⟨⟩ <;>
    simp [zRowVal, rowVal, tcRow, zTc, srcB, srcB'] <;> ring

theorem zColVal_eq (x : ZIx (Fin (ordBp μ).card) (Fin (ordBm μ).card)) :
    zColVal (srcC μ t) (srcC' μ) μ.period t x = tcCol μ t (zTc _ _ x) := by
  rcases x with (((i | m) | i) | (i | m)) | ⟨⟩ <;>
    simp [zColVal, colVal, tcCol, zTc, srcC, srcC'] <;> ring

theorem zRow_range (k : ℤ) :
    (∃ x, zRowVal (srcB μ) (srcB' μ) μ.period s x = k) ↔ k ∈ betaX (twoCopy μ) := by
  rw [← tcRow_range hμ hW hca hph k]
  constructor
  · rintro ⟨x, hx⟩; exact ⟨zTc _ _ x, by rw [← zRowVal_eq hμ hW hca hph]; exact hx⟩
  · rintro ⟨y, hy⟩
    exact ⟨(zTc _ _).symm y, by rw [zRowVal_eq hμ hW hca hph, Equiv.apply_symm_apply]; exact hy⟩

theorem zCol_range (k : ℤ) :
    (∃ x, zColVal (srcC μ t) (srcC' μ) μ.period t x = k) ↔ k ∈ betaY (twoCopy μ) := by
  rw [← tcCol_range hμ hW hca hph k]
  constructor
  · rintro ⟨x, hx⟩; exact ⟨zTc _ _ x, by rw [← zColVal_eq hμ hW hca hph]; exact hx⟩
  · rintro ⟨y, hy⟩
    exact ⟨(zTc _ _).symm y, by rw [zColVal_eq hμ hW hca hph, Equiv.apply_symm_apply]; exact hy⟩

/-- The reindexing of the block order `(τ, μ, λ ; τ₀)` of `ActivationProofs4Values` to the order
`(τ₀, τ, μ, λ)` of `ActivationProofs3Blocks`. -/
def rowToSrc (ι κ : Type*) : Ix ι κ ≃ ((Unit ⊕ ι) ⊕ κ) ⊕ ι where
  toFun := Sum.elim (Sum.elim (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inr i)))
      fun m => Sum.inl (Sum.inr m)) fun i => Sum.inr i) fun _ => Sum.inl (Sum.inl (Sum.inl ()))
  invFun := Sum.elim (Sum.elim (Sum.elim (fun _ => Sum.inr ())
      fun i => Sum.inl (Sum.inl (Sum.inl i))) fun m => Sum.inl (Sum.inl (Sum.inr m)))
      fun i => Sum.inl (Sum.inr i)
  left_inv := by rintro (((i | m) | i) | ⟨⟩) <;> rfl
  right_inv := by rintro (((⟨⟩ | i) | m) | i) <;> rfl

theorem rowVal_eq (x : Ix (Fin (ordBp μ).card) (Fin (ordBm μ).card)) :
    rowVal (srcB μ) (srcB' μ) μ.period s x = srcRow μ s (rowToSrc _ _ x) := by
  rcases x with (((i | m) | i)) | ⟨⟩ <;> rfl

theorem colVal_eq (x : Ix (Fin (ordBp μ).card) (Fin (ordBm μ).card)) :
    colVal (srcC μ t) (srcC' μ) μ.period t x = srcCol μ t x := by
  rcases x with (((i | m) | i)) | ⟨⟩ <;> rfl

theorem exists_rs : ∃ rs : Fin (ordBp μ).card ⊕ Unit,
    Sum.elim (srcB μ) (fun _ => s) rs = μ.width := by
  obtain ⟨hs1, hsv, -⟩ := ordWords hμ hW hca hph
  by_cases hsw : s < μ.width
  · have hm : (μ.width : ℤ) ∈ ordBp μ := by
      rw [mem_ordBp, ordXw_width hμ hW hca hph, if_pos hsw]
      exact ⟨⟨by omega, le_rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := exists_decList _ rfl hm
    exact ⟨Sum.inl i, hi⟩
  · exact ⟨Sum.inr (), by simp only [Sum.elim_inr]; omega⟩

theorem exists_cs : ∃ cs : Fin (ordBp μ).card ⊕ Unit,
    Sum.elim (srcC μ t) (fun _ => t) cs = 0 := by
  have hCp := card_ordCp hμ hW hca hph
  obtain ⟨hs1, hsv, ht0, htv, -⟩ := ordWords hμ hW hca hph
  by_cases ht : t = 0
  · exact ⟨Sum.inr (), by simp only [Sum.elim_inr]; omega⟩
  · have hm : (0 : ℤ) ∈ ordCp μ t := by
      rw [mem_ordCp]
      exact ⟨⟨le_rfl, by omega⟩, Yw_zero _, fun h => ht h.symm⟩
    obtain ⟨j, hj⟩ := exists_decList _ hCp hm
    exact ⟨Sum.inl j, hj⟩

/-- **`ph:ordinary-activation`, positive width, ordinary case-(a) mark.**  With `Q = N_E - w`,
`B = (-1)^{α+β} det JT(B₊, C₊)`, `A` the signed mark determinant and `𝒲 = B ∂A - A ∂B`,
`∂ = ∂_{h_w}`: `B 𝒢_Q = 𝒲 s_{Row₂ ∘_ω E} + (∂ B) s_E²`. -/
theorem ordinaryActivation_proved :
    contactB hh (srcB μ) (srcC μ t) s t *
        diagramGlobalScalar μ.E ((span μ.E : ℤ) - μ.width) =
      wronskian (dhZ ⟨μ.width, by have := (ordWords hμ hW hca hph).2.2.2.2.1; omega⟩)
          (contactB hh (srcB μ) (srcC μ t) s t) (markA hh (srcB μ) (srcC μ t) s t) *
        cellSchur (twoCopy μ) +
      dhZ ⟨μ.width, by have := (ordWords hμ hW hca hph).2.2.2.2.1; omega⟩
          (contactB hh (srcB μ) (srcC μ t) s t) * (cellSchur μ.E) ^ 2 := by
  classical
  have hCp := card_ordCp hμ hW hca hph
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hμ hW hca hph
  have hOV := srcOrdVals hμ hW hca hph
  set wp : ℕ+ := ⟨μ.width, by omega⟩ with hwp
  have hD : ∀ k, dhZ wp (hh k) = if k = (μ.width : ℤ) then 1 else 0 := fun k => dhZ_hh wp k
  set φ := algebraMap Lambda (FractionRing Lambda) with hφdef
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hl : ∀ k, SkewCoframeRigidity.Coframe.letterOf Endpoints.fracLetters k = φ (hh k) := fun k => by
    simp only [SkewCoframeRigidity.Coframe.letterOf, Endpoints.fracLetters,
      Comparison.lambdaLetters, SkewGluing.hh, hφdef]
    split_ifs <;> simp
  obtain ⟨uA, uB, -⟩ := ordBlocks_isUnit hμ hW hca hph
  have hH : φ (Matrix.of fun i j => hh (srcB μ i - srcC μ t j)).det ≠ 0 := by
    have e : φ.mapMatrix (Matrix.of fun i j => hh (srcB μ i - srcC μ t j)) =
        valA Endpoints.fracLetters (tcRow μ s) (tcCol μ t) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← hl]
      rfl
    rw [RingHom.map_det, e]
    exact uA.ne_zero
  have hP : φ (Matrix.of fun m n => hh (srcB' μ m - srcC' μ n)).det ≠ 0 := by
    have e : φ.mapMatrix (Matrix.of fun m n => hh (srcB' μ m - srcC' μ n)) =
        valB Endpoints.fracLetters (tcRow μ s) (tcCol μ t) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← hl]
      rfl
    rw [RingHom.map_det, e]
    exact uB.ne_zero
  obtain ⟨rs, hrs⟩ := exists_rs hμ hW hca hph
  obtain ⟨cs, hcs⟩ := exists_cs hμ hW hca hph
  -- the two-copy diagram
  have hZc := isConnectedSkew_twoCopy hμ
  obtain ⟨erZ, herZ⟩ := exists_equiv_of_values (zRowVal (srcB μ) (srcB' μ) μ.period s)
    (cellProfile (twoCopy μ)).2.xi hOV.zRow_inj (cellProfile (twoCopy μ)).2.xi_strictAnti.injective
    fun v => by rw [zRow_range hμ hW hca hph, Endpoints.mem_betaX_iff]
  obtain ⟨ecZ, hecZ⟩ := exists_equiv_of_values (zColVal (srcC μ t) (srcC' μ) μ.period t)
    (cellProfile (twoCopy μ)).2.zeta hOV.zCol_inj
    (cellProfile (twoCopy μ)).2.zeta_strictAnti.injective
    fun v => by rw [zCol_range hμ hW hca hph, Endpoints.mem_betaY_iff]
  have key := ordinary_activation_values hOV hh (fun k hk => hh_of_neg hk) (dhZ wp) hD φ hφ hH hP
    rs cs hrs hcs _ _ (cellProfile (twoCopy μ)).2.xi_strictAnti
    (cellProfile (twoCopy μ)).2.zeta_strictAnti erZ ecZ herZ hecZ
  -- the whole parent
  have hsZ : (Matrix.of fun i j => hh ((cellProfile (twoCopy μ)).2.xi i -
      (cellProfile (twoCopy μ)).2.zeta j)).det = cellSchur (twoCopy μ) := by
    have e : (Matrix.of fun i j => hh ((cellProfile (twoCopy μ)).2.xi i -
        (cellProfile (twoCopy μ)).2.zeta j)) =
        Comparison.jtMatrix (cellProfile (twoCopy μ)).2 0 := by
      ext i j
      simp [Comparison.jtMatrix]
    rw [e, Comparison.det_jtMatrix_zero, cellSchur_of_isConnectedSkew hZc]
  rw [hsZ] at key
  -- the source
  have hE : IsConnectedSkew μ.E := (show μ.IsLegalNonempty from ⟨hμ, hW⟩).isConnectedSkew_E
  obtain ⟨erS, ecS, herS, hecS, -⟩ := ordinary_source_blocks hμ hW hca hph (fun _ => (0 : ℤ))
  set P := (cellProfile μ.E).2 with hPdef
  set er' : Ix (Fin (ordBp μ).card) (Fin (ordBm μ).card) ≃ Fin ((cellProfile μ.E).1 + 1) :=
    (rowToSrc _ _).trans erS with her'
  have hQ : (span μ.E : ℤ) - μ.width = μ.period := by omega
  have hAmat : (Comparison.jtMatrix P 0).submatrix er' ecS =
      srcMat hh (srcB μ) (srcC μ t) (srcB' μ) (srcC' μ) μ.period s t := by
    ext x y
    simp only [Matrix.submatrix_apply, Comparison.jtMatrix, Matrix.of_apply, srcMat, zero_add,
      her', Equiv.trans_apply]
    rw [herS, hecS, ← rowVal_eq hμ hW hca hph, ← colVal_eq hμ hW hca hph]
  have hKmat : (Comparison.jtMatrix P μ.period).submatrix er' ecS =
      srcRaised hh (srcB μ) (srcC μ t) (srcB' μ) (srcC' μ) μ.period s t := by
    ext x y
    simp only [Matrix.submatrix_apply, Comparison.jtMatrix, Matrix.of_apply, srcRaised,
      her', Equiv.trans_apply]
    rw [herS, hecS, ← rowVal_eq hμ hW hca hph, ← colVal_eq hμ hW hca hph]
  have hlast : ecS (colEmb cs) = Fin.last _ := by
    apply P.zeta_strictAnti.injective
    rw [hecS, P.zeta_last]
    rw [← colVal_eq hμ hW hca hph]
    rcases cs with j | ⟨⟩
    · exact hcs
    · exact hcs
  have hzero : er' (rowEmb rs) = 0 := by
    apply P.xi_strictAnti.injective
    simp only [her', Equiv.trans_apply]
    rw [herS, ← rowVal_eq hμ hW hca hph, ← span_eq_xi_zero hE, hsp]
    rcases rs with i | ⟨⟩
    · have : srcB μ i = μ.width := hrs
      simp only [rowVal, rowEmb, Sum.elim_inl]
      omega
    · have : s = μ.width := hrs
      simp only [rowVal, rowEmb, Sum.elim_inr]
      omega
  have hR := adjugate_mul_mul_adjugate_submatrix (Comparison.jtMatrix P 0)
    (Comparison.jtMatrix P μ.period) er' ecS (colEmb cs) (rowEmb rs)
  rw [hAmat, hKmat, hlast, hzero] at hR
  have hdet := det_submatrix_sq (Comparison.jtMatrix P 0) er' ecS
  rw [hAmat, Comparison.det_jtMatrix_zero, ← cellSchur_of_isConnectedSkew hE] at hdet
  rw [hR, hdet] at key
  rw [hQ]
  exact key



end Source

end SkewRibbonRecognition
