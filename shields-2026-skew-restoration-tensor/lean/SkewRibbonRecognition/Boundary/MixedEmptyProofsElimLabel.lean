-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimLabel.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimLabel.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimLabel.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimCore

/-!
# The virtual source matrix and its split index sets

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the passage from the letters `h_j` to the causal
symbols `L_{bc}(u) = ∑_m h_{r m + b - c} u^m`.

* `Lser`, `Lmat`, `toep_Lmat`: the truncation of a matrix of causal symbols is the matrix of
  letters at the labels `r (copy - delay) + phase`.
* `label_eq_big`: the virtual source matrix, with every fixed row and column present at all
  `M + 1` copies, is the block matrix of `det_elim_core`.
* `det_kept_removed`: a matrix on a split index set in which no kept row meets a removed column
  has the determinant of the kept block times that of the removed block, up to a sign.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset

section Label

variable {K : Type*} [Field K]

/-- The causal symbol `L_{bc}(u) = ∑_m h_{r m + b - c} u^m`. -/
noncomputable def Lser (h : ℤ → K) (r : ℤ) (b c : ℤ) : K⟦X⟧ :=
  PowerSeries.mk fun m => h (r * m + b - c)

/-- A matrix of causal symbols with the row delays `dd`. -/
noncomputable def Lmat {p w : ℕ} (h : ℤ → K) (r : ℤ) (rp : Fin p → ℤ) (dd : Fin p → ℕ)
    (cp : Fin w → ℤ) : Matrix (Fin p) (Fin w) K⟦X⟧ :=
  Matrix.of fun i j => X ^ dd i * Lser h r (rp i) (cp j)

theorem coeff_Lmat {p w : ℕ} (h : ℤ → K) (r : ℤ) (rp : Fin p → ℤ) (dd : Fin p → ℕ)
    (cp : Fin w → ℤ) (i : Fin p) (j : Fin w) (m : ℕ) :
    coeff m (Lmat h r rp dd cp i j) =
      if dd i ≤ m then h (r * ((m - dd i : ℕ) : ℤ) + rp i - cp j) else 0 := by
  simp only [Lmat, Matrix.of_apply, Lser, coeff_X_pow_mul', coeff_mk]

/-- The truncation of a matrix of causal symbols is the matrix of letters at the labels
`r (copy - delay) + phase`. -/
theorem toep_Lmat {p w : ℕ} (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0) {r : ℤ} (hr : 0 < r)
    (rp : Fin p → ℤ) (dd : Fin p → ℕ) (cp : Fin w → ℤ) (hrp : ∀ i, rp i < r)
    (hcp : ∀ j, 0 ≤ cp j) (k : ℕ) (i : Fin p) (a : Fin k) (j : Fin w) (b : Fin k) :
    toep k (Lmat h r rp dd cp) (i, a) (j, b) =
      h (r * (((a : ℕ) : ℤ) - dd i) + rp i - (r * ((b : ℕ) : ℤ) + cp j)) := by
  rw [toep_apply, coeff_Lmat]
  by_cases hba : b ≤ a
  · have hba' : (b : ℕ) ≤ a := hba
    by_cases hd : dd i ≤ (a : ℕ) - b
    · simp only [hba, hd, ↓reduceIte]
      congr 1
      have : (((a : ℕ) - b - dd i : ℕ) : ℤ) = (a : ℤ) - b - dd i := by omega
      rw [this]; ring
    · simp only [hba, hd, ↓reduceIte]
      symm; apply hneg
      have h1 : ((a : ℕ) : ℤ) - dd i - b ≤ -1 := by omega
      have h2 := hrp i
      have h3 := hcp j
      nlinarith
  · simp only [hba, ↓reduceIte]
    symm; apply hneg
    have h1 : ((a : ℕ) : ℤ) - dd i - b ≤ -1 := by
      have : ¬ (b : ℕ) ≤ a := hba
      omega
    have h2 := hrp i
    have h3 := hcp j
    nlinarith

end Label

section LabelDet

variable {K : Type*} [Field K] {M n q : ℕ}

/-- The labels of the rows of the virtual source matrix: the fixed rows `r j + b`, the carrier
rows `r k + v`, and the replaced row. -/
def rowLab (r : ℤ) (bph : Fin q → ℤ) (v : ℤ) (a : ℤ) :
    ((Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit)) → ℤ :=
  Sum.elim (fun p => r * ((p.2 : ℕ) : ℤ) + bph p.1)
    (Sum.elim (fun k => r * ((k : ℕ) : ℤ) + v) (fun _ => a))

/-- The labels of the columns of the virtual source matrix: the fixed columns `r j + c`, the
returned columns `r y + t_0`, and the missing copies `r j + s_0`. -/
def colLab (r : ℤ) (cph : Fin q → ℤ) (t0 s0 : ℤ) (xlow : Fin n → Fin M)
    (ycol : Fin (n + 1) → Fin M) :
    ((Fin q × Fin (M + 1)) ⊕ (Fin (n + 1) ⊕ LSet xlow)) → ℤ :=
  Sum.elim (fun p => r * ((p.2 : ℕ) : ℤ) + cph p.1)
    (Sum.elim (fun i => r * ((ycol i : ℕ) : ℤ) + t0) (fun l => r * ((l.1 : ℕ) : ℤ) + s0))

/-- The data of the fixed-block elimination in terms of the letters `h`. -/
noncomputable def elimBlocks (h : ℤ → K) (r : ℤ) (bph cph : Fin q → ℤ) (v t0 s0 β : ℤ) (d : ℕ) :
    Matrix (Fin q) (Fin q) K⟦X⟧ × Matrix (Fin q) (Fin 2) K⟦X⟧ × Matrix (Fin 2) (Fin q) K⟦X⟧ ×
      Matrix (Fin 2) (Fin 2) K⟦X⟧ :=
  (Lmat h r bph 0 cph, Lmat h r bph 0 ![t0, s0], Lmat h r ![v, β] ![0, d] cph,
    Lmat h r ![v, β] ![0, d] ![t0, s0])

theorem rowLab_ord (r : ℤ) (bph : Fin q → ℤ) (v β : ℤ) (d : ℕ) (o : Fin M ⊕ Unit) :
    rowLab (M := M) r bph v (r * ((M : ℤ) - d) + β) (Sum.inr o) =
      r * ((((erow M o).2 : ℕ) : ℤ) - (![0, d] : Fin 2 → ℕ) (erow M o).1) +
        (![v, β] : Fin 2 → ℤ) (erow M o).1 := by
  rcases o with k | _
  · simp [rowLab, erow]
  · simp [rowLab, erow]

theorem colLab_ord (r : ℤ) (cph : Fin q → ℤ) (t0 s0 : ℤ) (xlow : Fin n → Fin M)
    (ycol : Fin (n + 1) → Fin M) (x : Fin (n + 1) ⊕ LSet xlow) :
    colLab r cph t0 s0 xlow ycol (Sum.inr x) =
      r * (((fcol xlow ycol x).2 : ℕ) : ℤ) + (![t0, s0] : Fin 2 → ℤ) (fcol xlow ycol x).1 := by
  rcases x with i | l <;> simp [colLab, fcol]

/-- **The virtual source matrix is the block matrix of the elimination.** -/
theorem label_eq_big (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0) {r : ℤ} (hr : 0 < r)
    (bph cph : Fin q → ℤ) (v t0 s0 β : ℤ) (d : ℕ) (xlow : Fin n → Fin M)
    (ycol : Fin (n + 1) → Fin M) (σ : (Fin M ⊕ Unit) ≃ (Fin (n + 1) ⊕ LSet xlow))
    (hb : ∀ i, bph i < r) (hc : ∀ i, 0 ≤ cph i) (hv : v < r) (hβ : β < r) (ht : 0 ≤ t0)
    (hs : 0 ≤ s0) :
    (Matrix.of fun i j => h (rowLab (M := M) r bph v (r * ((M : ℤ) - d) + β) i -
        colLab r cph t0 s0 xlow ycol (Sum.map id σ j))
      : Matrix ((Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit)) ((Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit)) K) =
    Matrix.fromBlocks (toep (M + 1) (elimBlocks h r bph cph v t0 s0 β d).1)
      ((toep (M + 1) (elimBlocks h r bph cph v t0 s0 β d).2.1).submatrix id (fcol xlow ycol ∘ σ))
      ((toep (M + 1) (elimBlocks h r bph cph v t0 s0 β d).2.2.1).submatrix (erow M) id)
      ((toep (M + 1) (elimBlocks h r bph cph v t0 s0 β d).2.2.2).submatrix (erow M)
        (fcol xlow ycol ∘ σ)) := by
  have hts : ∀ j : Fin 2, 0 ≤ (![t0, s0] : Fin 2 → ℤ) j := by intro j; fin_cases j <;> simpa
  have hvb : ∀ j : Fin 2, (![v, β] : Fin 2 → ℤ) j < r := by intro j; fin_cases j <;> simpa
  ext i j
  rcases i with ⟨b, a⟩ | o <;> rcases j with ⟨c, a'⟩ | o'
  · simp only [Matrix.of_apply, rowLab, colLab, Sum.map_inl, Sum.elim_inl, Matrix.fromBlocks_apply₁₁,
      elimBlocks, toep_Lmat h hneg hr bph 0 cph hb hc]
    simp
  · simp only [Matrix.of_apply, Sum.map_inr, Matrix.fromBlocks_apply₁₂, Matrix.submatrix_apply,
      Function.comp_apply, id_eq, elimBlocks]
    rw [colLab_ord]
    obtain ⟨w, a2⟩ := fcol xlow ycol (σ o')
    rw [toep_Lmat h hneg hr bph 0 ![t0, s0] hb hts]
    simp [rowLab]
  · simp only [Matrix.of_apply, Sum.map_inl, Matrix.fromBlocks_apply₂₁, Matrix.submatrix_apply,
      id_eq, elimBlocks]
    rw [rowLab_ord]
    obtain ⟨w, a2⟩ := erow M o
    rw [toep_Lmat h hneg hr ![v, β] ![0, d] cph hvb hc]
    simp [colLab]
  · simp only [Matrix.of_apply, Sum.map_inr, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply,
      Function.comp_apply, elimBlocks]
    rw [rowLab_ord, colLab_ord]
    obtain ⟨w, a2⟩ := erow M o
    obtain ⟨w', a3⟩ := fcol xlow ycol (σ o')
    rw [toep_Lmat h hneg hr ![v, β] ![0, d] ![t0, s0] hvb hts]

end LabelDet

section KeptRemoved

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]

/-- **A block triangular matrix on a split index set.**  If no kept row meets a removed column,
the determinant is, up to a sign depending on the index data alone, the product of the
determinants of the kept and removed diagonal blocks. -/
theorem det_kept_removed (p q : I → Prop) [DecidablePred p] [DecidablePred q]
    (αk : {i // p i} ≃ {i // q i}) (αr : {i // ¬ p i} ≃ {i // ¬ q i}) :
    ∃ ε : ℤˣ, ∀ A : Matrix I I K, (∀ i j, p i → ¬ q j → A i j = 0) →
      A.det = (ε : K) *
        (A.submatrix (fun i : {i // p i} => (i : I)) (fun i => (αk i : I))).det *
        (A.submatrix (fun i : {i // ¬ p i} => (i : I)) (fun i => (αr i : I))).det := by
  classical
  let Φ : {i // p i} ⊕ {i // ¬ p i} ≃ I := Equiv.sumCompl p
  let Ψ : {i // p i} ⊕ {i // ¬ p i} ≃ I :=
    (Equiv.sumCongr αk αr).trans (Equiv.sumCompl q)
  refine ⟨Equiv.Perm.sign (Ψ.trans Φ.symm), fun A h0 => ?_⟩
  have h1 : A.submatrix Φ Ψ = Matrix.fromBlocks
      (A.submatrix (fun i : {i // p i} => (i : I)) (fun i => (αk i : I))) 0
      (A.submatrix (fun i : {i // ¬ p i} => (i : I)) (fun i => (αk i : I)))
      (A.submatrix (fun i : {i // ¬ p i} => (i : I)) (fun i => (αr i : I))) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [Φ, Ψ, Matrix.submatrix_apply]
    · simp only [Φ, Ψ, Matrix.submatrix_apply, Equiv.sumCompl_apply_inl, Equiv.trans_apply,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      exact h0 _ _ i.2 (αr j).2
    · simp [Φ, Ψ, Matrix.submatrix_apply]
    · simp [Φ, Ψ, Matrix.submatrix_apply]
  have h2 : A.submatrix Φ Ψ = (A.submatrix Φ Φ).submatrix id (Ψ.trans Φ.symm) := by
    ext i j; simp
  have h3 : (A.submatrix Φ Ψ).det = (Equiv.Perm.sign (Ψ.trans Φ.symm) : K) * A.det := by
    rw [h2, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  rw [h1, Matrix.det_fromBlocks_zero₁₂] at h3
  set ε : ℤˣ := Equiv.Perm.sign (Ψ.trans Φ.symm)
  have hs : ((ε : ℤˣ) : K) * ((ε : ℤˣ) : K) = 1 := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  calc A.det = ((ε : ℤˣ) : K) * (((ε : ℤˣ) : K) * A.det) := by rw [← mul_assoc, hs, one_mul]
    _ = _ := by rw [← h3]; ring

end KeptRemoved

end SkewRibbonRecognition
