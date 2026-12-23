-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/SeamJT.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/SeamJT.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/SeamJT.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.SeamEntries
import SkewRibbonPeriod.Empty.SeamTop
import SkewRibbonPeriod.CellCut.DetDerivation

/-!
# Jacobi–Trudi blocks over an arbitrary index type

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"): the diagonal blocks of
`eq:marked-floor` are Jacobi–Trudi matrices of sub-lists of the beta lists, indexed by the rows
of the whole matrix that fall in one band, and "Its actual signed inverse ratio is
`q_i = (M(B_i)^{-1})_{0,u} = ∂_{h_u} s_{B_i} / s_{B_i}`."

For labels `rr`, `cc : T → ℤ` on a finite type, `jtMat rr cc` is `(h_{rr i - cc j})`.

* `det_reindex`: a determinant read through two bijections from `Fin k` changes at most by sign.
* `jtMat_det_ne_zero`: injective labels with the row labels dominated by the column labels give
  a nonzero determinant (`boardDet_ne_zero_of_count`).
* `pderiv_jtMat_det`: when `rr j₀ - cc k₀ = u` at one entry only and no difference exceeds `u`,
  `∂_{h_u} det = cof (j₀, k₀)`; `jtMat_port`: the inverse entry `(k₀, j₀)` of the image in a
  field is `∂_{h_u} det / det`.
* `seamSum_congr`: the seam sum reads the ports on the open interval only.

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial Matrix SkewJacobiNegative Finset

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The Jacobi–Trudi matrix of row labels `rr` and column labels `cc`. -/
noncomputable def jtMat (rr cc : T → ℤ) : Matrix T T CompleteRing :=
  Matrix.of fun i j => complete (rr i - cc j)

/-- **Reindexing through two bijections changes the determinant at most by sign.** -/
theorem det_reindex {R : Type*} [CommRing R] {k : ℕ} (N : Matrix T T R)
    (f f' : Fin k ≃ T) : (N.submatrix f f').det = N.det ∨ (N.submatrix f f').det = -N.det := by
  set π : Equiv.Perm T := f.symm.trans f'
  have e : N.submatrix f f' = (N.submatrix id π).submatrix f f := by
    ext s t; simp [π]
  rw [e, det_submatrix_equiv_self, det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

/-- **Domination gives a nonzero Jacobi–Trudi block.** -/
theorem jtMat_det_ne_zero {rr cc : T → ℤ} (hr : Function.Injective rr)
    (hc : Function.Injective cc)
    (hdom : ∀ t, (univ.filter fun i => rr i ≤ t).card ≤ (univ.filter fun j => cc j ≤ t).card) :
    (jtMat rr cc).det ≠ 0 := by
  set f := (Fintype.equivFin T).symm
  have h := boardDet_ne_zero_of_count (rr ∘ f) (cc ∘ f) (hr.comp f.injective)
    (hc.comp f.injective) (fun t => by
      have e : ∀ p : T → ℤ, (univ.filter fun i => (p ∘ f) i ≤ t).card =
          (univ.filter fun i => p i ≤ t).card := fun p =>
        Finset.card_bij (fun i _ => f i) (by simp) (fun a _ b _ h => f.injective h)
          (fun j hj => ⟨f.symm j, by simpa using hj, by simp⟩)
      rw [e, e]; exact hdom t)
  intro h0
  apply h
  have : boardMat (rr ∘ f) (cc ∘ f) = (jtMat rr cc).submatrix f f := by
    ext s t; simp [boardMat, jtMat]
  unfold boardDet
  rw [this, det_submatrix_equiv_self, h0]

/-- The `h_u`-derivative of a complete generator. -/
theorem pderiv_complete_nat {u : ℕ} (hu : 0 < u) (d : ℤ) :
    pderiv (Nat.toPNat' u) (complete d) = if d = u then 1 else 0 := by
  rw [pderiv_complete, Nat.toPNat'_coe, if_pos hu]

/-- **`∂_{h_u}` of a block with one port.** -/
theorem pderiv_jtMat_det {rr cc : T → ℤ} {u : ℕ} (hu : 0 < u) {j0 k0 : T}
    (hport : ∀ i j, rr i - cc j = u ↔ i = j0 ∧ j = k0) :
    pderiv (Nat.toPNat' u) (jtMat rr cc).det = cof (jtMat rr cc) j0 k0 := by
  rw [derivation_det]
  rw [Finset.sum_eq_single j0, Finset.sum_eq_single k0]
  · simp only [jtMat, of_apply, pderiv_complete_nat hu, (hport j0 k0).mpr ⟨rfl, rfl⟩, if_true,
      one_mul]
  · intro j _ hj
    simp only [jtMat, of_apply, pderiv_complete_nat hu]
    rw [if_neg (fun h => hj ((hport j0 j).mp h).2), zero_mul]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [jtMat, of_apply, pderiv_complete_nat hu]
    rw [if_neg (fun h => hi ((hport i j).mp h).1), zero_mul]
  · simp

/-- **The port ratio of a block in a field.** -/
theorem jtMat_port {F : Type*} [Field F] (φ : CompleteRing →+* F) {rr cc : T → ℤ} {u : ℕ}
    (hu : 0 < u) {j0 k0 : T} (hport : ∀ i j, rr i - cc j = u ↔ i = j0 ∧ j = k0)
    (hne : φ (jtMat rr cc).det ≠ 0) :
    φ (jtMat rr cc).det * ((jtMat rr cc).map φ)⁻¹ k0 j0 =
      φ (pderiv (Nat.toPNat' u) (jtMat rr cc).det) := by
  rw [pderiv_jtMat_det hu hport, cof_eq_updateRow, ← adjugate_apply, Matrix.inv_def]
  have h1 : ((jtMat rr cc).map φ).det = φ (jtMat rr cc).det := (φ.map_det _).symm
  have h2 : ((jtMat rr cc).map φ).adjugate k0 j0 = φ ((jtMat rr cc).adjugate k0 j0) := by
    have := congrFun (congrFun (φ.map_adjugate (jtMat rr cc)) k0) j0
    simpa using this.symm
  rw [Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, h1, h2]
  field_simp

/-- The seam sum reads the ports on `(p, L)` only. -/
theorem seamSum_congr {A : Type*} [CommRing A] (x : ℕ → A) {q q' : ℕ → A} {p L : ℕ}
    (h : ∀ i, p < i → i < L → q i = q' i) : seamSum x q p L = seamSum x q' p L := by
  unfold seamSum
  refine Finset.sum_congr rfl fun S hS => ?_
  congr 2
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_Ioo.mp (Finset.mem_powerset.mp hS hi)
  exact h i this.1 this.2

end SkewRibbonPeriod
