/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Terminal
import SkewExistenceAyb.Boundary.Items

/-!
# Installation determinants

The determinant `D_f(L)` of `subsec:insertion`, with `L = H - 1`: rows `B ⊔ S`, columns
`A ⊔ S`, the equations `(L u)_B = 0` and `u_i + f_i (L u)_i = 0` on the neutral positions.

* `det_installMatrix`: for a Boolean installation, expansion on the unit rows gives the minor on
  `B ∪ S₁` and `A ∪ S₁`, `S₁ = {f = 1}`.
* `det_installMatrix_eq_cellSchur`: when that minor is read on a connected diagram, `D_f` is its
  skew Schur function up to the sorting sign.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing

variable {R : Type*} [CommRing R] {α β σ : Type*} [Fintype α] [Fintype β] [Fintype σ]
  [DecidableEq α] [DecidableEq β] [DecidableEq σ]

/-- The matrix of `D_f`: `T` is the heat matrix, `rB`, `cA`, `p` place the falls, the rises and
the neutral positions, and `f` marks the neutrals installed as ones. -/
def installMatrix {ι : Type*} [DecidableEq ι] (T : Matrix ι ι R) (rB : β → ι) (cA : α → ι)
    (p : σ → ι) (f : σ → Bool) : Matrix (β ⊕ σ) (α ⊕ σ) R :=
  Matrix.of fun r c =>
    match r with
    | Sum.inl b => (T - 1) (rB b) (Sum.elim cA p c)
    | Sum.inr s => (1 : Matrix ι ι R) (p s) (Sum.elim cA p c)
        + (if f s then 1 else 0) * (T - 1) (p s) (Sum.elim cA p c)

/-- **Expansion on the unit rows.**  `e` numbers the columns by the rows; the determinant of the
installation is that of the minor on the falls and ones against the rises and ones. -/
theorem det_installMatrix {ι : Type*} [DecidableEq ι] (T : Matrix ι ι R) (rB : β → ι)
    (cA : α → ι) (p : σ → ι) (f : σ → Bool) (e : β ≃ α) (hp : Function.Injective p)
    (hBA : ∀ b a, rB b ≠ cA a) (hBS : ∀ b s, rB b ≠ p s) (hSA : ∀ s a, p s ≠ cA a) :
    ((installMatrix T rB cA p f).submatrix id (Equiv.sumCongr e (Equiv.refl σ))).det
      = (Matrix.of fun (r c : β ⊕ {s : σ // f s}) =>
          T (Sum.elim rB (fun s => p s.1) r)
            (Sum.elim (cA ∘ e) (fun s => p s.1) c)).det := by
  set M := (installMatrix T rB cA p f).submatrix id (Equiv.sumCongr e (Equiv.refl σ)) with hM
  -- split the neutrals into ones and zeros
  set φ : (β ⊕ {s : σ // f s}) ⊕ {s : σ // ¬f s} ≃ β ⊕ σ :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl β) (Equiv.sumCompl fun s => f s))
    with hφ
  have hblocks : M.submatrix φ φ = fromBlocks
      (Matrix.of fun (r c : β ⊕ {s : σ // f s}) =>
        T (Sum.elim rB (fun s => p s.1) r) (Sum.elim (cA ∘ e) (fun s => p s.1) c))
      (Matrix.of fun (r : β ⊕ {s : σ // f s}) (c : {s : σ // ¬f s}) =>
        T (Sum.elim rB (fun s => p s.1) r) (p c.1))
      0 1 := by
    have one : ∀ (x y : ι), x ≠ y → (1 : Matrix ι ι R) x y = 0 := fun x y h => one_apply_ne h
    ext r c
    rcases r with (b | s) | s <;> rcases c with (b' | s') | s' <;>
      simp only [hM, hφ, installMatrix, submatrix_apply, id, Equiv.trans_apply,
        Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
        Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Sum.elim_inl,
        Sum.elim_inr, Function.comp_apply, Matrix.sub_apply, Matrix.zero_apply]
    · exact (congrArg _ (one _ _ (hBA _ _))).trans (sub_zero _)
    · exact (congrArg _ (one _ _ (hBS _ _))).trans (sub_zero _)
    · exact (congrArg _ (one _ _ (hBS _ _))).trans (sub_zero _)
    · rw [ite_eq_left s.2, one_mul, add_sub_cancel]
    · rw [ite_eq_left s.2, one_mul, add_sub_cancel]
    · rw [ite_eq_left s.2, one_mul, add_sub_cancel]
    · rw [ite_eq_right s.2, zero_mul, add_zero]
      exact one _ _ (hSA _ _)
    · rw [ite_eq_right s.2, zero_mul, add_zero]
      exact one _ _ fun c => s.2 (hp c ▸ s'.2)
    · rw [ite_eq_right s.2, zero_mul, add_zero]
      by_cases h : s = s'
      · rw [h]
        exact (one_apply_eq _).trans (one_apply_eq _).symm
      · exact (one _ _ fun c => h (Subtype.ext (hp c))).trans (one_apply_ne h).symm
  rw [← det_submatrix_equiv_self φ M, hblocks, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- **`D_f` is the installed skew Schur function up to sign.**  `T` is the heat matrix on
`[0, N]` and `C` a connected diagram whose two supports are listed by the falls and the ones,
respectively the rises and the ones. -/
theorem det_installMatrix_eq_cellSchur {N : ℕ} {a : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
    (rB cA : Fin a → Fin (N + 1)) (p : σ → Fin (N + 1)) (f : σ → Bool)
    (hp : Function.Injective p) (hBA : ∀ b c, rB b ≠ cA c) (hBS : ∀ b s, rB b ≠ p s)
    (hSA : ∀ s c, p s ≠ cA c) {C : Diagram} (hC : IsConnectedSkew C) {m : ℕ}
    (x y : Fin m → ℕ) (hx : StrictMono x) (hy : StrictMono y)
    (ix : univ.image x = boundaryX C) (iy : univ.image y = boundaryY C)
    (ex ey : Fin m ≃ Fin a ⊕ {s : σ // f s})
    (hxe : ∀ i, x i = (Sum.elim rB (fun s => p s.1) (ex i) : Fin (N + 1)).val)
    (hye : ∀ i, y i = (Sum.elim cA (fun s => p s.1) (ey i) : Fin (N + 1)).val) :
    ∃ ε : HField, (ε = 1 ∨ ε = -1) ∧
      ((installMatrix (toep N hS) rB cA p f)).det
        = ε * algebraMap Lambda HField (cellSchur C) := by
  have h1 := det_installMatrix (toep N hS) rB cA p f (Equiv.refl _) hp hBA hBS hSA
  have h2 : (Equiv.sumCongr (Equiv.refl (Fin a)) (Equiv.refl σ)) = Equiv.refl _ :=
    Equiv.sumCongr_refl
  rw [h2, Equiv.coe_refl, submatrix_id_id] at h1
  set K : Matrix (Fin a ⊕ {s : σ // f s}) (Fin a ⊕ {s : σ // f s}) HField :=
    Matrix.of fun r c => toep N hS (Sum.elim rB (fun s => p s.1) r)
      (Sum.elim cA (fun s => p s.1) c) with hKdef
  have h3 : (K.submatrix ex ey).det
      = algebraMap Lambda HField (cellSchur C) := by
    rw [Induction.cellSchur_eq_jtDet_of_image hC hx hy ix iy]
    unfold jtDet
    rw [RingHom.map_det]
    congr 1
    ext i j
    rw [submatrix_apply, hKdef, of_apply, toep_hS_apply, ← hxe, ← hye]
    rfl
  have h4 : K.submatrix ex ey = (K.submatrix ex ex).submatrix id (ex.symm ∘ ey) := by
    ext i j
    simp
  have h5 : ((K.submatrix ex ex).submatrix id (ey.trans ex.symm)).det
      = Equiv.Perm.sign (ey.trans ex.symm) * K.det := by
    rw [det_permute', det_submatrix_equiv_self]
  have h6 : (ex.symm ∘ ey : Fin m → Fin m) = ey.trans ex.symm := rfl
  rw [h4, h6, h5] at h3
  refine ⟨Equiv.Perm.sign (ey.trans ex.symm), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (ey.trans ex.symm)) with h | h <;> simp [h]
  · rw [h1, ← h3, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
    rfl

end SkewExistenceAyb
