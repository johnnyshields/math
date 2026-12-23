-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs10Compound.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs10Compound.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs10Compound.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs10Z

/-!
# The compound identity of a mixed source over `Λ`, with its sorting signs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-compound` (`app:physical`).  The
block form `mixedCompound_proved` over the fraction field of `Λ` is descended to `Λ`, with the three
sorting signs written as integers `permSign σ` of the permutations that sort the rows and columns
of the block matrix `M`, of the two-copy block matrix `Z`, and of the low block `G_t`:

`k_t T_Q(D) - s_D A = - (ε_M ε_G ε_Z) · det H · s_{D_2}`,

with `k_t = det (core M)`, `A = tr (adj (core M) · core K)` and `D_2` the two-copy diagram
(`mixed_compound_lambda`).  The signs depend only on the order patterns of the row and column
values, which is what lets two sources with the same windows be compared.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

open SkewGluing Matrix SkewCoframeRigidity.Coframe Endpoints

/-! ### Permutation signs -/

section Signs

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The sign of a permutation, as the determinant of its permutation matrix over `ℤ`. -/
def permSign (σ : m ≃ m) : ℤ := ((1 : Matrix m m ℤ).submatrix id σ).det

theorem permSign_sq (σ : m ≃ m) : permSign σ ^ 2 = 1 := det_permMat_sq σ

theorem permSign_cast (R : Type*) [CommRing R] (σ : m ≃ m) :
    ((1 : Matrix m m R).submatrix id σ).det = (permSign σ : R) := by
  unfold permSign
  have := RingHom.map_det (Int.castRingHom R) ((1 : Matrix m m ℤ).submatrix id σ)
  rw [← eq_intCast (Int.castRingHom R), this]
  congr 1
  ext i j
  simp [Matrix.one_apply, RingHom.mapMatrix_apply]

theorem det_submatrix_perm {R : Type*} [CommRing R] (A : Matrix n n R) (er ec : m ≃ n) :
    (A.submatrix er ec).det = (permSign (ec.trans er.symm) : R) * A.det := by
  set σ : m ≃ m := ec.trans er.symm with hσ
  have hM : A.submatrix er ec = (A.submatrix er er) * (1 : Matrix m m R).submatrix id σ := by
    ext x y
    simp [Matrix.mul_apply, Matrix.one_apply, hσ]
  rw [hM, det_mul, det_submatrix_equiv_self, permSign_cast, mul_comm]

theorem trace_adjugate_submatrix_perm {R : Type*} [CommRing R] (A K : Matrix n n R) (er ec : m ≃ n) :
    trace (adjugate (A.submatrix er ec) * K.submatrix er ec) =
      (permSign (ec.trans er.symm) : R) * trace (adjugate A * K) := by
  rw [trace_adjugate_submatrix, permSign_cast]

end Signs

/-! ### The matrices over `Λ` -/

section Lam

variable {γ κ β : Type*} [Fintype γ] [Fintype κ] [Fintype β] [DecidableEq γ] [DecidableEq κ]
  [DecidableEq β]

/-- The block matrix of a source over `Λ`. -/
noncomputable def lamM (ρ c : MxI γ κ β → ℤ) : Matrix (MxI γ κ β) (MxI γ κ β) Lambda :=
  Matrix.of fun x y => hh (ρ x - c y)

/-- Its raised matrix over `Λ`. -/
noncomputable def lamK (Q : ℤ) (ρ c : MxI γ κ β → ℤ) : Matrix (MxI γ κ β) (MxI γ κ β) Lambda :=
  Matrix.of fun x y => hh (Q + ρ x - c y)

/-- The core of a matrix indexed by `MxI`. -/
def lamCore (X : Matrix (MxI γ κ β) (MxI γ κ β) Lambda) :
    Matrix (MxJ γ κ β) (MxJ γ κ β) Lambda :=
  Matrix.of fun x y => X (Sum.inl x) (Sum.inl y)

/-- The mark block `H` of the source over `Λ`. -/
noncomputable def lamH (ρ c : MxI γ κ β → ℤ) : Matrix γ γ Lambda :=
  Matrix.of fun i j => hh (ρ (Sum.inl (Sum.inl (Sum.inl i))) - c (Sum.inl (Sum.inl (Sum.inl j))))

/-- `k_t`, the determinant of the core. -/
noncomputable def lamKt (ρ c : MxI γ κ β → ℤ) : Lambda := (lamCore (lamM ρ c)).det

/-- `T(K_t)`, the raised trace of the core. -/
noncomputable def lamAt (Q : ℤ) (ρ c : MxI γ κ β → ℤ) : Lambda :=
  trace (adjugate (lamCore (lamM ρ c)) * lamCore (lamK Q ρ c))

theorem trace_ringHom_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : Type*}
    [Fintype n] [DecidableEq n] (X : Matrix n n R) : trace (f.mapMatrix X) = f (trace X) := by
  simp [Matrix.trace, map_sum]

theorem lamM_map (ρ c : MxI γ κ β → ℤ) :
    mxValMat (letterOf fracLetters) ρ c =
      (algebraMap Lambda (FractionRing Lambda)).mapMatrix (lamM ρ c) := by
  ext x y
  simp only [mxValMat, lamM, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact letterOf_frac _

theorem lamK_map (Q : ℤ) (ρ c : MxI γ κ β → ℤ) :
    mxValRaised (letterOf fracLetters) Q ρ c =
      (algebraMap Lambda (FractionRing Lambda)).mapMatrix (lamK Q ρ c) := by
  ext x y
  simp only [mxValRaised, lamK, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact letterOf_frac _

end Lam

/-! ### The compound identity over `Λ` -/

section Compound

variable {γ κ β : Type*} [Fintype γ] [Fintype κ] [Fintype β] [DecidableEq γ] [DecidableEq κ]
  [DecidableEq β]

omit [DecidableEq γ] [DecidableEq κ] [DecidableEq β] in
/-- The determinant of a value matrix with sorted flags, with its sorting sign. -/
theorem valMat_det_perm {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Diagram}
    (hD : IsConnectedSkew D) (ρ c : ι → ℤ)
    (er ec : ι ≃ Fin ((cellProfile D).1 + 1))
    (her : ∀ x, (cellProfile D).2.xi (er x) = ρ x)
    (hec : ∀ y, (cellProfile D).2.zeta (ec y) = c y) :
    (Matrix.of fun x y : ι => hh (ρ x - c y)).det =
      (permSign (ec.trans er.symm) : Lambda) * cellSchur D := by
  have hM : (Matrix.of fun x y : ι => hh (ρ x - c y)) =
      (jtMatrix (cellProfile D).2 0).submatrix er ec := by
    ext x y
    simp only [Matrix.of_apply, Matrix.submatrix_apply, jtMatrix, zero_add, her, hec]
  rw [hM, det_submatrix_perm, Comparison.det_jtMatrix_zero, ← cellSchur_of_isConnectedSkew hD]

omit [DecidableEq γ] [DecidableEq κ] [DecidableEq β] in
theorem valMat_trace_perm {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Diagram} (Q : ℤ)
    (ρ c : ι → ℤ)
    (er ec : ι ≃ Fin ((cellProfile D).1 + 1))
    (her : ∀ x, (cellProfile D).2.xi (er x) = ρ x)
    (hec : ∀ y, (cellProfile D).2.zeta (ec y) = c y) :
    trace (adjugate (Matrix.of fun x y : ι => hh (ρ x - c y)) *
        (Matrix.of fun x y : ι => hh (Q + ρ x - c y))) =
      (permSign (ec.trans er.symm) : Lambda) * raisedTrace (cellProfile D).2 Q := by
  have hM : (Matrix.of fun x y : ι => hh (ρ x - c y)) =
      (jtMatrix (cellProfile D).2 0).submatrix er ec := by
    ext x y
    simp only [Matrix.of_apply, Matrix.submatrix_apply, jtMatrix, zero_add, her, hec]
  have hK : (Matrix.of fun x y : ι => hh (Q + ρ x - c y)) =
      (jtMatrix (cellProfile D).2 Q).submatrix er ec := by
    ext x y
    simp only [Matrix.of_apply, Matrix.submatrix_apply, jtMatrix, her, hec]
  rw [hM, hK, trace_adjugate_submatrix_perm]
  rfl

open Matrix in
/-- **`ph:mixed-compound` over `Λ`, with the sorting signs.**  `D` is the source diagram and `D₂` its
two-copy diagram; the rows and columns of the block matrix `M` and of the two-copy block matrix `Z`
are sorted into the Jacobi--Trudi matrices by `er`, `ec` and `erZ`, `ecZ`. -/
theorem mixed_compound_lambda {up : β ≃ γ ⊕ Unit} {cm : γ ⊕ Unit ≃ β} {Q : ℤ}
    {ρ c : MxI γ κ β → ℤ} (hV : MxVals (letterOf fracLetters) up cm Q ρ c)
    (hY : ∀ x, (∀ b, mxRow up b ≠ x) → ρ x < Q + c (Sum.inl (Sum.inr (cm (Sum.inr ())))))
    (hZ : ∀ x (a : MxA γ κ), a ≠ Sum.inr () → ρ x < Q + c (mxCol cm a))
    (detH : (mxHp (mxValMat (letterOf fracLetters) ρ c)).det ≠ 0)
    (detN : (mxNn (mxValMat (letterOf fracLetters) ρ c)).det ≠ 0)
    (detG : (mxGt (mxValMat (letterOf fracLetters) ρ c)).det ≠ 0)
    {D D₂ : Diagram} (hD : IsConnectedSkew D) (hD₂ : IsConnectedSkew D₂)
    (er ec : MxI γ κ β ≃ Fin ((cellProfile D).1 + 1))
    (erZ ecZ : (MxI γ κ β ⊕ MxA γ κ) ≃ Fin ((cellProfile D₂).1 + 1))
    (her : ∀ x, (cellProfile D).2.xi (er x) = ρ x)
    (hec : ∀ y, (cellProfile D).2.zeta (ec y) = c y)
    (herZ : ∀ x, (cellProfile D₂).2.xi (erZ x) = zRho Q ρ x)
    (hecZ : ∀ y, (cellProfile D₂).2.zeta (ecZ y) = zCol Q cm c y) :
    lamKt ρ c * raisedTrace (cellProfile D).2 Q - cellSchur D * lamAt Q ρ c =
      ((-(permSign (ec.trans er.symm) * permSign (cm.trans up) *
          permSign (ecZ.trans erZ.symm)) : ℤ) : Lambda) *
        (lamH ρ c).det * cellSchur D₂ := by
  classical
  set φ := algebraMap Lambda (FractionRing Lambda) with hφ
  have hinj : Function.Injective φ := IsFractionRing.injective Lambda (FractionRing Lambda)
  have e1 := valMat_det_perm hD ρ c er ec her hec
  have e2 := valMat_trace_perm (D := D) Q ρ c er ec her hec
  have e3 : (Matrix.of fun x y : MxI γ κ β ⊕ MxA γ κ => hh (zRho Q ρ x - zCol Q cm c y)).det =
      (permSign (ecZ.trans erZ.symm) : Lambda) * cellSchur D₂ :=
    valMat_det_perm hD₂ _ _ erZ ecZ herZ hecZ
  have hs2 : cellSchur D ≠ 0 := Plan.cellSchur_ne_zero_of_connected hD
  have hsq : ∀ σ : MxI γ κ β ≃ MxI γ κ β, ((permSign σ : ℤ) : Lambda) ≠ 0 := fun σ h => by
    have := permSign_sq σ
    have h0 : permSign σ = 0 := by exact_mod_cast h
    rw [h0] at this; norm_num at this
  have hdetM : (mxValMat (letterOf fracLetters) ρ c).det ≠ 0 := by
    rw [lamM_map, ← RingHom.map_det]
    intro h0
    have := hinj (h0.trans (map_zero φ).symm)
    unfold lamM at this
    rw [e1] at this
    exact mul_ne_zero (hsq _) hs2 this
  have hB := hV.blocks detH detN detG hdetM
  have key := mixed_compound_alg hB
  have eZ := mxZ_eq hV hY hZ
  rw [eZ] at key
  -- push everything to Λ
  have hMm := lamM_map ρ c
  have hKm := lamK_map Q ρ c
  have hcore : mxCore (mxValMat (letterOf fracLetters) ρ c) =
      φ.mapMatrix (lamCore (lamM ρ c)) := by
    rw [hMm]; ext x y; rfl
  have hcoreK : mxCoreK (mxValRaised (letterOf fracLetters) Q ρ c) =
      φ.mapMatrix (lamCore (lamK Q ρ c)) := by
    rw [hKm]; ext x y; rfl
  have hH : mxHp (mxValMat (letterOf fracLetters) ρ c) = φ.mapMatrix (lamH ρ c) := by
    rw [hMm]; ext x y; rfl
  have hkt : (mxCore (mxValMat (letterOf fracLetters) ρ c)).det = φ (lamKt ρ c) := by
    rw [hcore, ← RingHom.map_det]; rfl
  have hT : trace (adjugate (mxValMat (letterOf fracLetters) ρ c) *
      mxValRaised (letterOf fracLetters) Q ρ c) = φ ((permSign (ec.trans er.symm) : Lambda) *
        raisedTrace (cellProfile D).2 Q) := by
    rw [← e2, hMm, hKm, ← RingHom.map_adjugate, ← map_mul, trace_ringHom_map]
    rfl
  have hdM : (mxValMat (letterOf fracLetters) ρ c).det =
      φ ((permSign (ec.trans er.symm) : Lambda) * cellSchur D) := by
    rw [← e1, hMm, ← RingHom.map_det]
    rfl
  have hA : trace (adjugate (mxCore (mxValMat (letterOf fracLetters) ρ c)) *
      mxCoreK (mxValRaised (letterOf fracLetters) Q ρ c)) = φ (lamAt Q ρ c) := by
    rw [hcore, hcoreK, ← RingHom.map_adjugate, ← map_mul, trace_ringHom_map]
    rfl
  have hdZ : (Matrix.of fun x y : MxI γ κ β ⊕ MxA γ κ =>
      letterOf fracLetters (zRho Q ρ x - zCol Q cm c y)).det =
      φ ((permSign (ecZ.trans erZ.symm) : Lambda) * cellSchur D₂) := by
    rw [← e3, RingHom.map_det]
    congr 1
    ext x y
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact letterOf_frac _
  have hG := det_submatrix_perm (mxGt (mxValMat (letterOf fracLetters) ρ c)) up.symm cm
  rw [Equiv.symm_symm] at hG
  rw [hG, hkt, hT, hdM, hA, hH, ← RingHom.map_det, hdZ] at key
  set g := (mxGt (mxValMat (letterOf fracLetters) ρ c)).det with hg
  have hg0 : g ≠ 0 := detG
  have sM := congrArg (fun z : ℤ => (z : FractionRing Lambda)) (permSign_sq (ec.trans er.symm))
  have sG := congrArg (fun z : ℤ => (z : FractionRing Lambda)) (permSign_sq (cm.trans up))
  simp only [Int.cast_pow, Int.cast_one] at sM sG
  apply hinj
  apply mul_left_cancel₀ hg0
  simp only [map_sub, map_mul, map_neg, map_intCast] at key ⊢
  push_cast
  linear_combination
    ((permSign (ec.trans er.symm) : FractionRing Lambda) * (permSign (cm.trans up) : FractionRing Lambda)) * key
    - (((φ (lamKt ρ c) * φ (raisedTrace (cellProfile D).2 Q) - φ (cellSchur D) * φ (lamAt Q ρ c)) * g *
        (permSign (cm.trans up) : FractionRing Lambda) ^ 2) * sM)
    - ((φ (lamKt ρ c) * φ (raisedTrace (cellProfile D).2 Q) - φ (cellSchur D) * φ (lamAt Q ρ c)) * g) * sG

end Compound

end SkewRibbonRecognition.Comparison
