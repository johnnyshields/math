/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/OrdSchur.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.RowDegree
import SkewCoframeRigidity.Coframe.Defs
import SkewCoframeRigidity.Periods.Ordinary

/-!
# The ordinary Schur polynomial in `ℚ[h₁, …, h_M]`

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`): the ordinary function `s` of a connected diagram of span `M`,
read in `ℚ[h₁, …, h_M]`, is irreducible, has degree one in the top letter `h_M` and weighted
homogeneous of weight the occupied weight `∑ X - ∑ Y`.

The comparison with the polynomial ring `ℚ[h₁, h₂, …]` of `D.schur` goes through the truncation
(letters above `M` vanish) and the inclusion; for a diagram of span `M` the two maps
are mutually inverse on `s`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe MvPolynomial

/-- The truncation `ℚ[h₁, h₂, …] → ℚ[h₁, …, h_M]`: letters above `M` vanish. -/
noncomputable def truncOrd (M : ℕ) : CompleteRing →ₐ[ℚ] OrdRing M :=
  MvPolynomial.aeval fun k : ℕ+ => ordLetters M k

/-- The inclusion `ℚ[h₁, …, h_M] → ℚ[h₁, h₂, …]`. -/
noncomputable def inclOrd (M : ℕ) : OrdRing M →ₐ[ℚ] CompleteRing :=
  MvPolynomial.aeval fun i : Fin M => X ⟨i.val + 1, by omega⟩

theorem truncOrd_X (M : ℕ) (k : ℕ+) : truncOrd M (X k) = ordLetters M k := by
  simp only [truncOrd, MvPolynomial.aeval_X]

theorem inclOrd_X (M : ℕ) (i : Fin M) :
    inclOrd M (X i) = X (⟨i.val + 1, by omega⟩ : ℕ+) := by
  simp only [inclOrd, MvPolynomial.aeval_X]
  rfl

theorem truncOrd_inclOrd (M : ℕ) (p : OrdRing M) : truncOrd M (inclOrd M p) = p := by
  have : (truncOrd M).comp (inclOrd M) = AlgHom.id ℚ (OrdRing M) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, inclOrd_X, AlgHom.id_apply]
    refine (truncOrd_X M ⟨i.val + 1, by omega⟩).trans ?_
    rw [PNat.mk_coe, ordLetters_of_le (by omega) (by omega)]
    simp
  exact congrArg (fun f => f p) this

theorem truncOrd_complete (M : ℕ) (e : ℤ) :
    truncOrd M (complete e) = letterOf (ordLetters M) e := by
  by_cases he : e < 0
  · rw [complete_of_neg he, map_zero, letterOf_of_neg _ he]
  · rcases (show 0 = e ∨ 0 < e by omega) with h0 | hpos
    · subst h0; simp [letterOf, ordLetters_zero]
    · rw [complete_of_pos hpos]
      refine (truncOrd_X M ⟨e.toNat, by omega⟩).trans ?_
      simp [letterOf, he]

theorem inclOrd_letterOf {M : ℕ} {e : ℤ} (he : e ≤ M) :
    inclOrd M (letterOf (ordLetters M) e) = complete e := by
  by_cases hn : e < 0
  · rw [letterOf_of_neg _ hn, map_zero, complete_of_neg hn]
  · rcases (show 0 = e ∨ 0 < e by omega) with h0 | hpos
    · subst h0; simp [letterOf, ordLetters_zero]
    · rw [complete_of_pos hpos]
      simp only [letterOf, hn, ite_false]
      rw [ordLetters_of_le (by omega) (by omega), inclOrd_X]
      congr 1
      apply PNat.eq
      simp; omega

section Schur

variable {n : ℕ}

theorem truncOrd_schur (M : ℕ) (D : BetaDiagram n) :
    truncOrd M D.schur = schurOf (ordLetters M) D := by
  unfold BetaDiagram.schur schurOf
  rw [show truncOrd M D.matrix.det = (truncOrd M : CompleteRing →+* OrdRing M) D.matrix.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [BetaDiagram.matrix, fullMatrixOf, truncOrd_complete]

theorem row_sub_col_le_largestLabel (D : BetaDiagram (n + 1)) (i j : Fin (n + 1)) :
    D.row i - D.col j ≤ D.largestLabel := by
  have h1 : D.row i ≤ D.row 0 := D.row_strictAnti.antitone (Fin.zero_le i)
  have h2 : D.col (Fin.last n) ≤ D.col j := D.col_strictAnti.antitone (Fin.le_last j)
  unfold BetaDiagram.largestLabel
  omega

theorem inclOrd_schurOf {M : ℕ} (D : BetaDiagram (n + 1)) (hM : D.largestLabel ≤ M) :
    inclOrd M (schurOf (ordLetters M) D) = D.schur := by
  unfold BetaDiagram.schur schurOf
  rw [show inclOrd M (fullMatrixOf (ordLetters M) D).det =
    (inclOrd M : OrdRing M →+* CompleteRing) (fullMatrixOf (ordLetters M) D).det from rfl,
    RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [BetaDiagram.matrix, fullMatrixOf, Matrix.of_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  exact inclOrd_letterOf ((row_sub_col_le_largestLabel D i j).trans hM)

/-- The ordinary Schur polynomial of a connected diagram of span `M` is irreducible in
`ℚ[h₁, …, h_M]`. -/
theorem schurOf_ordLetters_irreducible {D : BetaDiagram (n + 1)} (hD : D.Connected) {M : ℕ}
    (hM : D.largestLabel ≤ M) : Irreducible (schurOf (ordLetters M) D) := by
  have hirr : Irreducible (inclOrd M (schurOf (ordLetters M) D)) := by
    rw [inclOrd_schurOf D hM]; exact D.schur_irreducible hD
  refine ⟨fun hu => hirr.not_isUnit (hu.map _), fun a b hab => ?_⟩
  have := hirr.isUnit_or_isUnit (show inclOrd M (schurOf (ordLetters M) D) =
    inclOrd M a * inclOrd M b by rw [hab, map_mul])
  rcases this with h | h
  · left
    have := h.map (truncOrd M)
    rwa [truncOrd_inclOrd] at this
  · right
    have := h.map (truncOrd M)
    rwa [truncOrd_inclOrd] at this

/-- The ordinary Schur polynomial of a connected diagram has degree one in its largest letter. -/
theorem degreeOf_schur_largest {D : BetaDiagram (n + 1)} (hD : D.Connected) :
    degreeOf (⟨D.largestLabel.toNat, by have := D.largestLabel_pos; omega⟩ : ℕ+) D.schur = 1 := by
  have hk : D.cornerCoefficient ≠ 0 := (BetaDiagram.largestGenerator D hD).2.2.2
  have hder := D.pderiv_schur_largest
  have hsplit := D.schur_corner_split
  have hnc := D.largest_not_mem_corner
  have hnr := D.largest_not_mem_residual
  generalize (⟨D.largestLabel.toNat, by have := D.largestLabel_pos; omega⟩ : ℕ+) = v at *
  have hge : degreeOf v D.schur ≠ 0 := by
    intro h0
    have : v ∉ D.schur.vars := fun hmem => (mem_vars_iff_degreeOf_ne_zero.1 hmem) h0
    have := pderiv_eq_zero_of_notMem_vars (i := v) this
    rw [hder] at this
    exact hk this
  have hc : degreeOf v D.cornerCoefficient = 0 := by
    by_contra hne
    have hmem := mem_vars_iff_degreeOf_ne_zero.2 hne
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hmem) with h | h
    · have hn := MvPolynomial.vars_pow (-1 : CompleteRing) n h
      simp only [MvPolynomial.vars_neg, MvPolynomial.vars_one] at hn
      exact absurd hn (Finset.notMem_empty _)
    · exact hnc h
  have hr : degreeOf v D.cornerResidual = 0 := by
    by_contra hne
    exact hnr (mem_vars_iff_degreeOf_ne_zero.2 hne)
  have hle : degreeOf v D.schur ≤ 1 := by
    rw [hsplit]
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ (by omega))
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [hc, degreeOf_X, ite_eq_left_iff.2 (fun h => absurd rfl h)]
  omega

/-- The top variable `h_M` of `ℚ[h₁, …, h_M]`. -/
def topVar (M : ℕ) (hM : 0 < M) : Fin M := ⟨M - 1, by omega⟩

theorem inclOrd_eq_rename (M : ℕ) (p : OrdRing M) :
    inclOrd M p = rename (fun i : Fin M => (⟨i.val + 1, by omega⟩ : ℕ+)) p := by
  have : (inclOrd M) = rename (fun i : Fin M => (⟨i.val + 1, by omega⟩ : ℕ+)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [inclOrd_X]
    exact (MvPolynomial.rename_X (R := ℚ) (fun i : Fin M => (⟨i.val + 1, by omega⟩ : ℕ+)) i).symm
  exact congrArg (fun f => f p) this

/-- The ordinary Schur polynomial has degree one in `h_M`. -/
theorem degreeOf_top_schurOf {D : BetaDiagram (n + 1)} (hD : D.Connected) {M : ℕ}
    (hM : D.largestLabel = M) (hpos : 0 < M) :
    degreeOf (topVar M hpos) (schurOf (ordLetters M) D) = 1 := by
  have h1 := degreeOf_rename_of_injective (R := ℚ) (p := schurOf (ordLetters M) D)
    (f := fun i : Fin M => (⟨i.val + 1, by omega⟩ : ℕ+))
    (fun a b hab => Fin.ext (by simpa using congrArg PNat.val hab)) (topVar M hpos)
  rw [← inclOrd_eq_rename, inclOrd_schurOf D hM.le] at h1
  have hv : (⟨(topVar M hpos).val + 1, by omega⟩ : ℕ+) =
      (⟨D.largestLabel.toNat, by have := D.largestLabel_pos; omega⟩ : ℕ+) :=
    PNat.eq (by simp [topVar, hM]; omega)
  have key : degreeOf (⟨(topVar M hpos).val + 1, by omega⟩ : ℕ+) D.schur = 1 := by
    rw [hv]; exact degreeOf_schur_largest hD
  exact h1.symm.trans key

end Schur

end SkewCoframeRigidity.Periods
