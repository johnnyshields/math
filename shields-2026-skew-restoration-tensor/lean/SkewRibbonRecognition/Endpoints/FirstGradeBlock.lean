-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/FirstGradeBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/FirstGradeBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/FirstGradeBlock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.FirstGradeBoards
import SkewRibbonRecognition.Endpoints.FirstGradeAtlas
import SkewRibbonRecognition.Endpoints.FirstGradeDiagonals
import SkewRibbonRecognition.Endpoints.AdjugateGradeQ
import SkewCoframeRigidity.UnitRestoration.AdjugateOrder
import SkewCoframeRigidity.RowDegreeFractionField

/-!
# The coherent matrix in native core/unit order

Formalizes `shields-2026-skew-ribbon-recognition.tex`, the block form in the proof of
`ph:first-grade`: after removing the common row and column flags `I` of a profile, with matched
row and column flags given the same unit index, the coherent matrix is
`ε [[M_B, U], [V, T]] + ρ [[0, 0], [0, I_m]]` (`submatrix_coherentMatrix`), where `B` is the
zero-free core of rank `q`.  Hence, with one sorting sign `τ_I = ±1`:

* `gradeAdj_lt`: every adjugate entry vanishes below grade `q - 1`;
* `gradeAdj_core`: at grade `q - 1` the adjugate is `τ_I ρ^m adj M_B`, embedded on the core flags
  and zero elsewhere, written through the keyed adjugate `keyAdj B` of the core;
* `gradeAdj_unit_left`, `gradeAdj_unit_right`: at grade `q` the entries at a unit flag `z` and the
  boundary flags `0`, `M` are nonzero; they are `-τ_I ρ^{m-1}` times the core determinant with its
  column `0` or its row `M` replaced by `z`, a feasible board.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.UnitRestoration SkewRibbonRecognition.Comparison Polynomial Finset Matrix
open scoped Classical

/-! ### The coordinate isomorphism -/

/-- The renaming `ϑ ↦ ρ`, `H_ℓ ↦ x_ℓ` of the generic coherent ring onto the coordinate ring. -/
noncomputable def cohToCoord : CohRing →ₐ[ℚ] CoordRing := MvPolynomial.rename letterEquiv

theorem cohToCoord_injective : Function.Injective cohToCoord :=
  MvPolynomial.rename_injective _ letterEquiv.injective

theorem cohToCoord_letterOf {d : ℤ} (hd : d ≠ 0) :
    cohToCoord (letterOf (MvPolynomial.X : ℕ → CohRing) d) = xLetter d := by
  unfold letterOf xLetter
  by_cases hneg : d < 0
  · rw [if_pos hneg, map_zero, dif_neg (by omega)]
  · rw [if_neg hneg, dif_pos (by omega), cohToCoord, MvPolynomial.rename_X]
    have h0 : d.toNat ≠ 0 := by omega
    simp [letterEquiv, h0]

theorem coherentLetter_of_ne {d : ℤ} (hd : d ≠ 0) : coherentLetter d = X * C (xLetter d) := by
  unfold coherentLetter xLetter
  by_cases hneg : d < 0
  · rw [dif_pos hneg, dif_neg (by omega)]; simp
  · rw [dif_neg hneg, dif_neg hd, dif_pos (by omega)]

/-! ### The native order -/

section Native

variable {N : ℕ} (D : BetaDiagram N)

/-- The number of unit rows. -/
noncomputable def unitCount : ℕ := Fintype.card {i // i ∈ unitRows D.row D.col}

/-- An enumeration of the unit rows. -/
noncomputable def unitEnum : Fin (unitCount D) ≃ {i // i ∈ unitRows D.row D.col} :=
  (Fintype.equivFin _).symm

/-- The rows in native order: core rows, then unit rows. -/
noncomputable def rowEquiv : Fin (coreCount D) ⊕ Fin (unitCount D) ≃ Fin N :=
  (Equiv.sumCongr (coreRowEquiv D) (unitEnum D)).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl fun i => i ∈ unitRows D.row D.col))

/-- The columns in native order: core columns, then the column matched to each unit row. -/
noncomputable def colEquiv : Fin (coreCount D) ⊕ Fin (unitCount D) ≃ Fin N :=
  (Equiv.sumCongr (coreColEquiv D) ((unitEnum D).trans (unitPairing D))).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl fun j => j ∈ unitCols D.row D.col))

@[simp] theorem rowEquiv_inl (a : Fin (coreCount D)) : rowEquiv D (Sum.inl a) = coreRowEmb D a :=
  rfl

@[simp] theorem rowEquiv_inr (z : Fin (unitCount D)) :
    rowEquiv D (Sum.inr z) = (unitEnum D z).1 := rfl

@[simp] theorem colEquiv_inl (a : Fin (coreCount D)) : colEquiv D (Sum.inl a) = coreColEmb D a :=
  rfl

@[simp] theorem colEquiv_inr (z : Fin (unitCount D)) :
    colEquiv D (Sum.inr z) = (unitPairing D (unitEnum D z)).1 := rfl

theorem row_inr_eq_col_inr (z : Fin (unitCount D)) :
    D.row (rowEquiv D (Sum.inr z)) = D.col (colEquiv D (Sum.inr z)) :=
  unitPairing_spec D _

/-- The difference of a row and a column flag vanishes only at a matched unit pair. -/
theorem row_sub_col_ne (a b : Fin (coreCount D) ⊕ Fin (unitCount D)) (hab : a ≠ b ∨
    ∀ z, a ≠ Sum.inr z) : D.row (rowEquiv D a) - D.col (colEquiv D b) ≠ 0 := by
  intro h0
  have h : D.row (rowEquiv D a) = D.col (colEquiv D b) := by omega
  rcases a with a | z <;> rcases b with b | w
  · exact coreRowEmb_mem D a ⟨_, h⟩
  · exact coreRowEmb_mem D a ⟨_, h⟩
  · exact coreColEmb_mem D b ⟨_, h⟩
  · rcases hab with hab | hab
    · rw [← row_inr_eq_col_inr] at h
      apply hab
      congr 1
      exact (unitEnum D).injective (Subtype.ext (D.row_strictAnti.injective h))
    · exact hab z rfl

/-- The `ε`-part of the native block matrix. -/
noncomputable def blockX : Matrix (Fin (coreCount D) ⊕ Fin (unitCount D))
    (Fin (coreCount D) ⊕ Fin (unitCount D)) CoordRing :=
  Matrix.of fun a b => xLetter (D.row (rowEquiv D a) - D.col (colEquiv D b))

/-- The sorting sign `τ_I`. -/
noncomputable def sortSign : ℤ := ((Equiv.Perm.sign ((colEquiv D).trans (rowEquiv D).symm) : ℤˣ) : ℤ)

theorem sortSign_sq : sortSign D * sortSign D = 1 := by
  unfold sortSign
  rcases Int.units_eq_one_or (Equiv.Perm.sign ((colEquiv D).trans (rowEquiv D).symm)) with h | h <;>
    simp [h]

theorem sortSign_ne_zero : sortSign D ≠ 0 := by
  intro h; have := sortSign_sq D; rw [h] at this; simp at this

/-- The core block is the Jacobi-Trudi matrix of the core in the letters `x_ℓ`. -/
theorem blockX_toBlocks₁₁ :
    (blockX D).toBlocks₁₁ = (cohToCoord : CohRing →+* CoordRing).mapMatrix
      (fullMatrixOf (MvPolynomial.X : ℕ → CohRing) (coreDiagram D)) := by
  refine Matrix.ext fun a b => ?_
  have h := cohToCoord_letterOf (row_sub_col_ne D (Sum.inl a) (Sum.inl b)
    (Or.inr fun z h => by cases h))
  simp only [rowEquiv_inl, colEquiv_inl] at h
  simp only [toBlocks₁₁, blockX, of_apply, RingHom.mapMatrix_apply, map_apply, fullMatrixOf,
    coreDiagram_row, coreDiagram_col, rowEquiv_inl, colEquiv_inl]
  exact h.symm

end Native

/-! ### Profiles -/

section Profile

variable {n : ℕ} (P : Profile n)

/-- The common flag count `m`. -/
noncomputable abbrev mU : ℕ := unitCount (betaDiagramOf P)

/-- The core rank `q`. -/
noncomputable abbrev qC : ℕ := coreCount (betaDiagramOf P)

/-- **The coherent matrix in native order is the `ε`-block matrix.** -/
theorem submatrix_coherentMatrix :
    (coherentMatrix P).submatrix (rowEquiv (betaDiagramOf P)) (colEquiv (betaDiagramOf P)) =
      epsBlock (blockX (betaDiagramOf P)) (MvPolynomial.X none) := by
  refine Matrix.ext fun a b => ?_
  simp only [submatrix_apply, coherentMatrix, of_apply, epsBlock, Matrix.add_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, unitDiag, blockX]
  change coherentLetter ((betaDiagramOf P).row (rowEquiv (betaDiagramOf P) a) -
    (betaDiagramOf P).col (colEquiv (betaDiagramOf P) b)) = _
  by_cases hab : ∃ z, a = Sum.inr z ∧ b = Sum.inr z
  · obtain ⟨z, rfl, rfl⟩ := hab
    rw [row_inr_eq_col_inr, sub_self]
    simp [coherentLetter, xLetter]
  · have hne : (betaDiagramOf P).row (rowEquiv (betaDiagramOf P) a) - (betaDiagramOf P).col (colEquiv (betaDiagramOf P) b) ≠ 0 := by
      apply row_sub_col_ne
      by_contra hc
      push Not at hc
      obtain ⟨hab', z, rfl⟩ := hc
      exact hab ⟨z, rfl, hab'.symm⟩
    rw [coherentLetter_of_ne hne]
    have hU : (fromBlocks 0 0 0 1 : Matrix (Fin (coreCount (betaDiagramOf P)) ⊕ Fin (unitCount (betaDiagramOf P)))
        (Fin (coreCount (betaDiagramOf P)) ⊕ Fin (unitCount (betaDiagramOf P))) GradedRing) a b = 0 := by
      rcases a with a | z <;> rcases b with b | w <;> simp
      rw [Matrix.one_apply_ne]
      rintro rfl; exact hab ⟨z, rfl, rfl⟩
    rw [hU, mul_zero, add_zero]

/-- The native block matrix of a profile. -/
noncomputable abbrev nb : Matrix (Fin (qC P) ⊕ Fin (mU P)) (Fin (qC P) ⊕ Fin (mU P)) GradedRing :=
  epsBlock (blockX (betaDiagramOf P)) (MvPolynomial.X none)

/-- The sorting sign of a profile. -/
noncomputable abbrev τI : ℤ := sortSign (betaDiagramOf P)

/-- The adjugate entry at native indices. -/
theorem adjugate_native (c r : Fin (n + 1)) :
    adjugate (coherentMatrix P) c r = (τI P : GradedRing) *
      adjugate (nb P) ((colEquiv (betaDiagramOf P)).symm c) ((rowEquiv (betaDiagramOf P)).symm r) := by
  have h := adjugate_submatrix_perm (coherentMatrix P) (rowEquiv (betaDiagramOf P))
    (colEquiv (betaDiagramOf P)) r c
  rw [submatrix_coherentMatrix] at h
  have e : τI P * ((Equiv.Perm.sign ((colEquiv (betaDiagramOf P)).trans
      (rowEquiv (betaDiagramOf P)).symm) : ℤˣ) : ℤ) = 1 := sortSign_sq _
  rw [h, zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul, e, Int.cast_one, one_mul]

theorem gradeAdj_flags (μ : ℕ) (r c : Fin (n + 1)) :
    gradeAdj μ P (P.xi r) (P.zeta c) = (τI P : CoordRing) *
      (adjugate (nb P) ((colEquiv (betaDiagramOf P)).symm c)
        ((rowEquiv (betaDiagramOf P)).symm r)).coeff μ := by
  unfold gradeAdj
  rw [absAdj_flags, adjugate_native, show (τI P : GradedRing) = C (τI P : CoordRing) by simp,
    coeff_C_mul]

/-- The adjugate grade at native indices, keyed by the beta values. -/
theorem gradeAdj_native (μ : ℕ) (a b : Fin (qC P) ⊕ Fin (mU P)) :
    gradeAdj μ P ((betaDiagramOf P).row (rowEquiv (betaDiagramOf P) a))
        ((betaDiagramOf P).col (colEquiv (betaDiagramOf P) b)) =
      (τI P : CoordRing) * (adjugate (nb P) b a).coeff μ := by
  have := gradeAdj_flags P μ (rowEquiv (betaDiagramOf P) a) (colEquiv (betaDiagramOf P) b)
  simp only [Equiv.symm_apply_apply] at this
  exact this

theorem gradeAdj_vanish (μ : ℕ) (j k : ℤ) (h : (∀ r, P.xi r ≠ j) ∨ (∀ c, P.zeta c ≠ k)) :
    gradeAdj μ P j k = 0 := by
  unfold gradeAdj; rw [absAdj_vanish P j k h, coeff_zero]

theorem gradeAdj_vanish' (μ : ℕ) (j k : ℤ) (h : ¬ ((∃ r, P.xi r = j) ∧ ∃ c, P.zeta c = k)) :
    gradeAdj μ P j k = 0 := by
  apply gradeAdj_vanish
  by_cases hr : ∃ r, P.xi r = j
  · right; intro c hc; exact h ⟨hr, c, hc⟩
  · left; intro r hr'; exact hr ⟨r, hr'⟩

/-- **No grade below `q - 1`.** -/
theorem gradeAdj_lt {μ : ℕ} (hμ : μ + 1 < qC P) (j k : ℤ) : gradeAdj μ P j k = 0 := by
  by_cases h : (∃ r, P.xi r = j) ∧ ∃ c, P.zeta c = k
  · obtain ⟨⟨r, rfl⟩, c, rfl⟩ := h
    rw [gradeAdj_flags, coeff_adjugate_epsBlock_lt _ _ _ _ hμ, mul_zero]
  · exact gradeAdj_vanish' P μ j k h

theorem qC_pos : 0 < qC P := coreCount_pos_of_pos _ (Nat.succ_pos n)

theorem qC_add_mU : qC P + mU P = n + 1 := by
  have := Fintype.card_congr (rowEquiv (betaDiagramOf P))
  simpa using this

/-- The core block in the letters `x_ℓ` is the image of the core's Jacobi-Trudi matrix. -/
theorem blockX_toBlocks₁₁_embX :
    (blockX (betaDiagramOf P)).toBlocks₁₁ =
      (embX : CompleteRing →+* CoordRing).mapMatrix (coreDiagram (betaDiagramOf P)).matrix := by
  refine Matrix.ext fun a b => ?_
  have hne := row_sub_col_ne (betaDiagramOf P) (Sum.inl a) (Sum.inl b)
    (Or.inr fun z h => by cases h)
  simp only [rowEquiv_inl, colEquiv_inl] at hne
  simp only [toBlocks₁₁, blockX, of_apply, RingHom.mapMatrix_apply, map_apply,
    BetaDiagram.matrix, coreDiagram_row, coreDiagram_col, rowEquiv_inl, colEquiv_inl]
  exact (embX_complete hne).symm

theorem det_blockX_core :
    (blockX (betaDiagramOf P)).toBlocks₁₁.det = embX (coreDiagram (betaDiagramOf P)).schur := by
  rw [blockX_toBlocks₁₁_embX, ← RingHom.map_det]; rfl

/-- The determinant in native order. -/
theorem det_coherentMatrix_native :
    (coherentMatrix P).det = (τI P : GradedRing) * (nb P).det := by
  have h := det_submatrix_perm (rowEquiv (betaDiagramOf P)) (colEquiv (betaDiagramOf P))
    (coherentMatrix P)
  rw [submatrix_coherentMatrix, zsmul_eq_mul] at h
  have e : τI P * ((Equiv.Perm.sign ((colEquiv (betaDiagramOf P)).trans
      (rowEquiv (betaDiagramOf P)).symm) : ℤˣ) : ℤ) = 1 := sortSign_sq _
  rw [h, ← mul_assoc, ← Int.cast_mul, e, Int.cast_one, one_mul]

theorem coeff_det_coherent_lt {k : ℕ} (hk : k < qC P) : (coherentMatrix P).det.coeff k = 0 := by
  rw [det_coherentMatrix_native, show (τI P : GradedRing) = C (τI P : CoordRing) by simp,
    coeff_C_mul, coeff_det_epsBlock_lt _ _ hk, mul_zero]

theorem coeff_det_coherent_q : (coherentMatrix P).det.coeff (qC P) = (τI P : CoordRing) *
    (MvPolynomial.X none ^ mU P * embX (coreDiagram (betaDiagramOf P)).schur) := by
  rw [det_coherentMatrix_native, show (τI P : GradedRing) = C (τI P : CoordRing) by simp,
    coeff_C_mul, coeff_det_epsBlock_q, det_blockX_core]

theorem embX_schur_ne_zero : embX (coreDiagram (betaDiagramOf P)).schur ≠ 0 :=
  fun h => BetaDiagram.schur_ne_zero _ (embX_injective (by rw [h, map_zero]))

theorem coeff_det_coherent_q_ne_zero : (coherentMatrix P).det.coeff (qC P) ≠ 0 := by
  rw [coeff_det_coherent_q]
  refine mul_ne_zero (by exact_mod_cast sortSign_ne_zero _) (mul_ne_zero
    (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) (embX_schur_ne_zero P))

/-- The row index of a native row. -/
theorem xi_rowEquiv (a : Fin (qC P) ⊕ Fin (mU P)) :
    P.xi (rowEquiv (betaDiagramOf P) a) = (betaDiagramOf P).row (rowEquiv (betaDiagramOf P) a) :=
  rfl

/-- **Grade `q - 1`: the core adjugate.**  At grade `q - 1` the adjugate of a profile is
`τ_I ρ^m` times the keyed adjugate of its core, mapped to the letters `x_ℓ`. -/
theorem gradeAdj_core (j k : ℤ) :
    gradeAdj (qC P - 1) P j k = (τI P : CoordRing) * (MvPolynomial.X none ^ mU P *
      cohToCoord (keyAdj (coreDiagram (betaDiagramOf P)) j k)) := by
  have hq := qC_pos P
  set D := betaDiagramOf P with hD
  set B := coreDiagram D with hB
  by_cases h : (∃ r, P.xi r = j) ∧ ∃ c, P.zeta c = k
  · obtain ⟨⟨r, rfl⟩, c, rfl⟩ := h
    obtain ⟨a, rfl⟩ := (rowEquiv D).surjective r
    obtain ⟨b, rfl⟩ := (colEquiv D).surjective c
    have hr := gradeAdj_native P (qC P - 1) a b
    change gradeAdj _ P (D.row (rowEquiv D a)) (D.col (colEquiv D b)) = _
    rw [hr]
    congr 1
    rcases b with b | w
    · rw [coeff_adjugate_epsBlock_core (blockX D) _ hq b a]
      rcases a with a | z
      · change _ = _ * cohToCoord (keyAdj B (B.row a) (B.col b))
        rw [keyAdj_apply, blockX_toBlocks₁₁, ← RingHom.map_adjugate]
        rfl
      · simp only [mul_zero]
        rw [keyAdj_of_row B (j := P.xi (rowEquiv D (Sum.inr z))) (fun a' h => ?_), map_zero,
          mul_zero]
        have h1 : D.row (coreRowEmb D a') = D.row (rowEquiv D (Sum.inr z)) := h
        have h2 := congrArg (rowEquiv D).symm (D.row_strictAnti.injective h1)
        rw [← rowEquiv_inl, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h2
        cases h2
    · rw [coeff_adjugate_epsBlock_unit (blockX D) _ hq w a]
      rw [keyAdj_of_col B _ (k := P.zeta (colEquiv D (Sum.inr w))) (fun b' h => ?_), map_zero,
        mul_zero]
      have h1 : D.col (coreColEmb D b') = D.col (colEquiv D (Sum.inr w)) := h
      have h2 := congrArg (colEquiv D).symm (D.col_strictAnti.injective h1)
      rw [← colEquiv_inl, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h2
      cases h2
  · rw [gradeAdj_vanish' P _ j k h]
    by_cases hr : ∃ r, P.xi r = j
    · have hc : ∀ b, B.col b ≠ k := fun b hb => h ⟨hr, coreColEmb D b, hb⟩
      rw [keyAdj_of_col B j hc, map_zero, mul_zero, mul_zero]
    · rw [keyAdj_of_row B (fun a ha => hr ⟨coreRowEmb D a, ha⟩) k, map_zero, mul_zero, mul_zero]

/-- A row whose value is also a column value is a native unit row. -/
theorem exists_unit_row {r : Fin (n + 1)}
    (hr : (betaDiagramOf P).row r ∈ colVals (betaDiagramOf P)) :
    ∃ u, rowEquiv (betaDiagramOf P) (Sum.inr u) = r := by
  rcases h : (rowEquiv (betaDiagramOf P)).symm r with a | u
  · exfalso
    have e : coreRowEmb _ a = r := by rw [← rowEquiv_inl, ← h, Equiv.apply_symm_apply]
    have := coreRowEmb_mem (betaDiagramOf P) a
    rw [e, mem_unitRows_iff] at this
    exact this hr
  · exact ⟨u, by rw [← h, Equiv.apply_symm_apply]⟩

/-- A row whose value is not a column value is a native core row. -/
theorem exists_core_row {r : Fin (n + 1)}
    (hr : (betaDiagramOf P).row r ∉ colVals (betaDiagramOf P)) :
    ∃ a, rowEquiv (betaDiagramOf P) (Sum.inl a) = r := by
  rcases h : (rowEquiv (betaDiagramOf P)).symm r with a | u
  · exact ⟨a, by rw [← h, Equiv.apply_symm_apply]⟩
  · exfalso
    have e : (unitEnum _ u).1 = r := by rw [← rowEquiv_inr, ← h, Equiv.apply_symm_apply]
    have := (unitEnum (betaDiagramOf P) u).2
    rw [e, mem_unitRows_iff] at this
    exact hr this

/-- A column whose value is also a row value is a native unit column. -/
theorem exists_unit_col {c : Fin (n + 1)}
    (hc : (betaDiagramOf P).col c ∈ rowVals (betaDiagramOf P)) :
    ∃ w, colEquiv (betaDiagramOf P) (Sum.inr w) = c := by
  rcases h : (colEquiv (betaDiagramOf P)).symm c with b | w
  · exfalso
    have e : coreColEmb _ b = c := by rw [← colEquiv_inl, ← h, Equiv.apply_symm_apply]
    have := coreColEmb_mem (betaDiagramOf P) b
    rw [e, mem_unitCols_iff] at this
    exact this hc
  · exact ⟨w, by rw [← h, Equiv.apply_symm_apply]⟩

/-- A column whose value is not a row value is a native core column. -/
theorem exists_core_col {c : Fin (n + 1)}
    (hc : (betaDiagramOf P).col c ∉ rowVals (betaDiagramOf P)) :
    ∃ b, colEquiv (betaDiagramOf P) (Sum.inl b) = c := by
  rcases h : (colEquiv (betaDiagramOf P)).symm c with b | w
  · exact ⟨b, by rw [← h, Equiv.apply_symm_apply]⟩
  · exfalso
    have e : ((unitEnum _).trans (unitPairing _) w).1 = c := by
      have := congrArg (colEquiv (betaDiagramOf P)) h
      rw [Equiv.apply_symm_apply] at this
      rw [this]; rfl
    have := ((unitEnum (betaDiagramOf P)).trans (unitPairing (betaDiagramOf P)) w).2
    rw [e, mem_unitCols_iff] at this
    exact hc this

theorem zero_notMem_rowVals : (0 : ℤ) ∉ rowVals (betaDiagramOf P) := fun h =>
  absurd (rowVals_pos (betaDiagramOf P) P.zeta_last h) (lt_irrefl 0)

theorem top_notMem_colVals : P.xi 0 ∉ colVals (betaDiagramOf P) := fun h =>
  absurd (colVals_lt (betaDiagramOf P) h) (lt_irrefl _)

/-- **Grade `q` at a unit row and the column `0`.** -/
theorem gradeAdj_unit_col_ne_zero {z : ℤ} (hz : z ∈ unitVals' (betaDiagramOf P)) :
    gradeAdj (qC P) P z 0 ≠ 0 := by
  set D := betaDiagramOf P with hD
  set B := coreDiagram D with hB
  obtain ⟨r, -, rfl⟩ := mem_image.mp (mem_inter.mp hz).1
  obtain ⟨u, rfl⟩ := exists_unit_row P (mem_inter.mp hz).2
  have hc0 : D.col (Fin.last n) = 0 := P.zeta_last
  obtain ⟨b0, hb0⟩ := exists_core_col P (c := Fin.last n) (by rw [hc0]; exact zero_notMem_rowVals P)
  have hBc0 : B.col b0 = 0 := by
    change D.col (coreColEmb D b0) = 0
    rw [← colEquiv_inl, hb0, hc0]
  have h := gradeAdj_native P (qC P) (Sum.inr u) (Sum.inl b0)
  rw [hb0, hc0] at h
  rw [h, coeff_adjugate_epsBlock_core_unit, ← Matrix.cramer_eq_adjugate_mulVec,
    Matrix.cramer_apply]
  have hboard : (blockX D).toBlocks₁₁.updateCol b0 (fun b => blockX D (Sum.inl b) (Sum.inr u)) =
      xBoard B.row (fun b => if b = b0 then D.row (rowEquiv D (Sum.inr u)) else B.col b) := by
    refine Matrix.ext fun a b => ?_
    simp only [updateCol_apply, toBlocks₁₁, of_apply, blockX, xBoard, rowEquiv_inl, colEquiv_inl]
    split_ifs
    · rw [← row_inr_eq_col_inr]; rfl
    · rfl
  rw [hboard]
  refine mul_ne_zero (by exact_mod_cast sortSign_ne_zero _) (neg_ne_zero.mpr (mul_ne_zero
    (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) ?_))
  exact colReplaced_det_ne_zero D (betaDiagramOf_connected P) hc0 hz b0 hBc0

/-- **Grade `q` at the row `M` and a unit column.** -/
theorem gradeAdj_unit_row_ne_zero {z : ℤ} (hz : z ∈ unitVals' (betaDiagramOf P)) :
    gradeAdj (qC P) P (P.xi 0) z ≠ 0 := by
  set D := betaDiagramOf P with hD
  set B := coreDiagram D with hB
  obtain ⟨c, -, rfl⟩ := mem_image.mp (mem_inter.mp hz).2
  obtain ⟨w, rfl⟩ := exists_unit_col P (mem_inter.mp hz).1
  obtain ⟨a0, ha0⟩ := exists_core_row P (r := 0) (top_notMem_colVals P)
  have hBr0 : B.row a0 = D.row 0 := by
    change D.row (coreRowEmb D a0) = _
    rw [← rowEquiv_inl, ha0]
  have h := gradeAdj_native P (qC P) (Sum.inl a0) (Sum.inr w)
  rw [ha0] at h
  change gradeAdj _ P (D.row 0) _ ≠ 0
  rw [h, coeff_adjugate_epsBlock_unit_core, Matrix.adjugate_transpose,
    ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, ← det_transpose,
    ← updateRow_transpose, Matrix.transpose_transpose]
  have hboard : (blockX D).toBlocks₁₁.updateRow a0 (fun b => blockX D (Sum.inr w) (Sum.inl b)) =
      xBoard (fun a => if a = a0 then D.col (colEquiv D (Sum.inr w)) else B.row a) B.col := by
    refine Matrix.ext fun a b => ?_
    simp only [updateRow_apply, toBlocks₁₁, of_apply, blockX, xBoard, rowEquiv_inl, colEquiv_inl]
    split_ifs
    · rw [row_inr_eq_col_inr]; rfl
    · rfl
  rw [hboard]
  refine mul_ne_zero (by exact_mod_cast sortSign_ne_zero _) (neg_ne_zero.mpr (mul_ne_zero
    (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) ?_))
  exact rowReplaced_det_ne_zero D (betaDiagramOf_connected P) P.zeta_last hz a0 hBr0

end Profile

end SkewRibbonRecognition.Endpoints
