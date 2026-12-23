-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimActual.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimActual.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimActual.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimLabel

/-!
# The determinant of the actual source `E = V ∘_μ J` after fixed-block elimination

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the paragraph "Complete fixed-block elimination" and
the formulas `rt:mixed-source-normalization` and `rt:mixed-terminal-reader`, over letters
`h : ℤ → K` on a field with `h_m = 0` for `m < 0`.

The fixed rows `r j + b` and columns `r j + c` are indexed by phases `bph`, `cph : Fin q → ℤ`; the
carrier rows are `r k + v`, the returned columns `r y + t_0` and the missing copies `r j + s_0`.
The virtual source matrix carries every fixed row and column at all `M + 1` copies; the actual
source omits the fixed rows and columns of phase above `v` at the last copy.

* `det_virtual`: the determinant of the virtual matrix, with a replaced row of label
  `r (M - d) + β`, is `ε (det D_0)^{M+1} G_0^M τ^n` times the Jacobi--Trudi determinant of `V` in
  `T` with its top row replaced by the residual row.
* `det_split_const`: the constant block `D_0` has the determinant of the cap block times that of
  the high block, since no low row meets a high column.
* `det_actual`: the determinant of the actual source, with the same replaced row, is
  `ε K_J G_0^M τ^n` times the same Jacobi--Trudi determinant, `K_J = (det D_0)^M det D_cap`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset

section Split

variable {M q : ℕ}

/-- The rows of the virtual matrix that are present in the actual source: all but the fixed rows
at the last copy whose phase exceeds `v`. -/
def KeptRow (v : ℤ) (bph : Fin q → ℤ) : ((Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit)) → Prop :=
  fun i => ∀ b, v < bph b → i ≠ Sum.inl (b, Fin.last M)

/-- The high phases at the last copy as a subtype of the virtual index set. -/
noncomputable def remEquiv (v : ℤ) (bph : Fin q → ℤ) :
    {b : Fin q // ¬ bph b ≤ v} ≃
      {i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit) // ¬ KeptRow v bph i} :=
  Equiv.ofBijective (fun b => ⟨Sum.inl (b.1, Fin.last M), fun hk => hk b.1 (not_le.1 b.2) rfl⟩)
    ⟨fun b b' hbb => by
      have := congrArg (fun x => x.1) hbb
      simp only [Sum.inl.injEq, Prod.mk.injEq, and_true] at this
      exact Subtype.ext this,
     fun ⟨i, hi⟩ => by
      simp only [KeptRow, not_forall, not_not] at hi
      obtain ⟨b, hb, hbi⟩ := hi
      exact ⟨⟨b, not_le.2 hb⟩, Subtype.ext hbi.symm⟩⟩

theorem remEquiv_val (v : ℤ) (bph : Fin q → ℤ) (b : {b : Fin q // ¬ bph b ≤ v}) :
    ((remEquiv (M := M) v bph b : {i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit) // ¬ KeptRow v bph i}) :
      (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit)) = Sum.inl (b.1, Fin.last M) := rfl

end Split
section Virtual

variable {K : Type*} [Field K] {M n q : ℕ}

/-- The series Schur complement of the fixed block of the virtual source matrix. -/
noncomputable def elimSchur (h : ℤ → K) (r : ℤ) (bph cph : Fin q → ℤ) (v t0 s0 β : ℤ) (d : ℕ) :
    Matrix (Fin 2) (Fin 2) K⟦X⟧ :=
  schurOf (elimBlocks h r bph cph v t0 s0 β d).1 (elimBlocks h r bph cph v t0 s0 β d).2.1
    (elimBlocks h r bph cph v t0 s0 β d).2.2.1 (elimBlocks h r bph cph v t0 s0 β d).2.2.2

/-- The constant block `D_0 = (h_{b - c})` of the fixed symbols. -/
noncomputable def constBlock (h : ℤ → K) (bph cph : Fin q → ℤ) : Matrix (Fin q) (Fin q) K :=
  Matrix.of fun i j => h (bph i - cph j)

theorem constMat_elim (h : ℤ → K) (r : ℤ) (bph cph : Fin q → ℤ) (v t0 s0 β : ℤ) (d : ℕ) :
    constMat (elimBlocks h r bph cph v t0 s0 β d).1 = constBlock h bph cph := by
  ext i j
  simp [constMat, elimBlocks, Lmat, Lser, constBlock, coeff_zero_eq_constantCoeff]

/-- **The determinant of the virtual source matrix.** -/
theorem det_virtual (xlow : Fin n → Fin M) (hx : Function.Injective xlow)
    (ycol : Fin (n + 1) → Fin M) (σ : (Fin M ⊕ Unit) ≃ (Fin (n + 1) ⊕ LSet xlow)) :
    ∃ ε : ℤˣ, ∀ (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0) {r : ℤ} (hr : 0 < r)
      (bph cph : Fin q → ℤ) (v t0 s0 β : ℤ) (d : ℕ)
      (hb : ∀ i, bph i < r) (hc : ∀ i, 0 ≤ cph i) (hv : v < r) (hβ : β < r) (ht : 0 ≤ t0)
      (hs : 0 ≤ s0) (hD : (constBlock h bph cph).det ≠ 0)
      (hG : coeff 0 (elimSchur h r bph cph v t0 s0 β d 0 1) ≠ 0)
      (hA : coeff 0 (elimSchur h r bph cph v t0 s0 β d 0 0) ≠ 0),
      (Matrix.of fun i j => h (rowLab (M := M) r bph v (r * ((M : ℤ) - d) + β) i -
          colLab r cph t0 s0 xlow ycol (Sum.map id σ j))
        : Matrix ((Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit)) ((Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit)) K).det =
      (ε : K) * (constBlock h bph cph).det ^ (M + 1) *
        (coeff 0 (elimSchur h r bph cph v t0 s0 β d 0 1)) ^ M *
        (tauOf (elimSchur h r bph cph v t0 s0 β d)) ^ n *
        (Matrix.updateRow (jmat (tOf (elimSchur h r bph cph v t0 s0 β d)) (xiV M xlow)
            (fun j => (ycol j : ℤ))) 0
          (fun i => coeff (M - (ycol i : ℕ))
            (elimSchur h r bph cph v t0 s0 β d 1 0 -
              C (tauOf (elimSchur h r bph cph v t0 s0 β d)) *
                (elimSchur h r bph cph v t0 s0 β d 1 1 *
                  tOf (elimSchur h r bph cph v t0 s0 β d)) +
              C (tauOf (elimSchur h r bph cph v t0 s0 β d) *
                coeff 0 (elimSchur h r bph cph v t0 s0 β d 1 1)) *
                tOf (elimSchur h r bph cph v t0 s0 β d)))).det := by
  classical
  obtain ⟨ε, hε⟩ := det_elim_core (K := K) (q := q) xlow hx ycol σ
  refine ⟨ε, fun h hneg r hr bph cph v t0 s0 β d hb hc hv hβ ht hs hD hG hA => ?_⟩
  have hu : IsUnit (constMat (elimBlocks h r bph cph v t0 s0 β d).1).det := by
    rw [constMat_elim]; exact IsUnit.mk0 _ hD
  rw [label_eq_big h hneg hr bph cph v t0 s0 β d xlow ycol σ hb hc hv hβ ht hs,
    hε _ hu _ _ _ hG hA, constMat_elim]
  rfl

end Virtual

section Actual

variable {K : Type*} [Field K] {M n q : ℕ}

/-- The labeled matrix of the virtual source with replaced-row label `a`. -/
def labMat (h : ℤ → K) (r : ℤ) (bph cph : Fin q → ℤ) (v t0 s0 a : ℤ) (xlow : Fin n → Fin M)
    (ycol : Fin (n + 1) → Fin M) (σ : (Fin M ⊕ Unit) ≃ (Fin (n + 1) ⊕ LSet xlow)) :
    Matrix ((Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit)) ((Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit)) K :=
  Matrix.of fun i j => h (rowLab (M := M) r bph v a i -
    colLab r cph t0 s0 xlow ycol (Sum.map id σ j))

/-- No kept row meets a removed column. -/
theorem labMat_zero (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0) {r : ℤ} (hr : 0 < r)
    (bph cph : Fin q → ℤ) (v t0 s0 a : ℤ) (xlow : Fin n → Fin M) (ycol : Fin (n + 1) → Fin M)
    (σ : (Fin M ⊕ Unit) ≃ (Fin (n + 1) ⊕ LSet xlow))
    (hb : ∀ i, bph i < r) (hc : ∀ i, 0 ≤ cph i) (hv : v < r)
    (ha : ∀ c, v < cph c → a < r * (M : ℤ) + cph c)
    (i j : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit)) (hi : KeptRow v bph i)
    (hj : ¬ KeptRow v cph j) : labMat h r bph cph v t0 s0 a xlow ycol σ i j = 0 := by
  simp only [KeptRow, not_forall, not_not] at hj
  obtain ⟨c, hcv, rfl⟩ := hj
  apply hneg
  simp only [labMat, Matrix.of_apply, Sum.map_inl, colLab, Sum.elim_inl, Fin.val_last, id_eq]
  rcases i with ⟨b, k⟩ | o
  · simp only [rowLab, Sum.elim_inl]
    have hk : (k : ℕ) ≤ M := by omega
    rcases lt_or_eq_of_le hk with hk | hk
    · have h1 : ((k : ℕ) : ℤ) + 1 ≤ M := by exact_mod_cast hk
      have h2 := mul_le_mul_of_nonneg_left h1 hr.le
      have := hb b; have := hc c
      linarith
    · have hkM : (k : ℕ) = M := hk
      rw [hkM]
      have hbc : bph b ≤ v := by
        by_contra hbv'
        exact hi b (not_le.1 hbv') (by rw [show k = Fin.last M from Fin.ext hkM])
      linarith
  · rcases o with k | _
    · simp only [rowLab, Sum.elim_inr, Sum.elim_inl]
      have h1 : ((k : ℕ) : ℤ) + 1 ≤ M := by exact_mod_cast k.isLt
      have h2 := mul_le_mul_of_nonneg_left h1 hr.le
      have := hc c
      linarith
    · simp only [rowLab, Sum.elim_inr]
      have := ha c hcv
      linarith

theorem nonempty_equiv_of_compl {I : Type*} [Fintype I] (p q : I → Prop) [DecidablePred p]
    [DecidablePred q] (e : {i // ¬ p i} ≃ {i // ¬ q i}) : Nonempty ({i // p i} ≃ {i // q i}) := by
  classical
  have h1 := Fintype.card_congr (Equiv.sumCompl p).symm
  have h2 := Fintype.card_congr (Equiv.sumCompl q).symm
  rw [Fintype.card_sum] at h1 h2
  have h3 := Fintype.card_congr e
  exact Fintype.card_eq.mp (by omega)

/-- The removed rows and columns correspond through the high phases. -/
noncomputable def remHat (v : ℤ) (bph cph : Fin q → ℤ) (αrD : {i // ¬ bph i ≤ v} ≃ {j // ¬ cph j ≤ v}) :
    {i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit) // ¬ KeptRow v bph i} ≃
      {i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit) // ¬ KeptRow v cph i} :=
  (remEquiv v bph).symm.trans (αrD.trans (remEquiv v cph))

open scoped Classical in
/-- The kept rows and columns correspond. -/
noncomputable def keptHat (v : ℤ) (bph cph : Fin q → ℤ) (αrD : {i // ¬ bph i ≤ v} ≃ {j // ¬ cph j ≤ v}) :
    {i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit) // KeptRow v bph i} ≃
      {i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit) // KeptRow v cph i} :=
  Classical.choice (nonempty_equiv_of_compl _ _ (remHat v bph cph αrD))

/-- The cap block of `D_0`: the low rows and the low columns. -/
noncomputable def capBlock (h : ℤ → K) (v : ℤ) (bph cph : Fin q → ℤ)
    (αkD : {i // bph i ≤ v} ≃ {j // cph j ≤ v}) : Matrix {i // bph i ≤ v} {i // bph i ≤ v} K :=
  (constBlock h bph cph).submatrix (fun i => (i : Fin q)) (fun i => (αkD i : Fin q))

/-- The high block of `D_0`: the high rows and the high columns. -/
noncomputable def highBlock (h : ℤ → K) (v : ℤ) (bph cph : Fin q → ℤ)
    (αrD : {i // ¬ bph i ≤ v} ≃ {j // ¬ cph j ≤ v}) :
    Matrix {i // ¬ bph i ≤ v} {i // ¬ bph i ≤ v} K :=
  (constBlock h bph cph).submatrix (fun i => (i : Fin q)) (fun i => (αrD i : Fin q))

/-- **The constant block splits.**  The low rows do not meet the high columns. -/
theorem det_split_const (v : ℤ) (bph cph : Fin q → ℤ) (αkD : {i // bph i ≤ v} ≃ {j // cph j ≤ v})
    (αrD : {i // ¬ bph i ≤ v} ≃ {j // ¬ cph j ≤ v}) :
    ∃ ε : ℤˣ, ∀ (h : ℤ → K) (_ : ∀ m, m < 0 → h m = 0), (constBlock h bph cph).det =
      (ε : K) * (capBlock h v bph cph αkD).det * (highBlock h v bph cph αrD).det := by
  classical
  obtain ⟨ε, hε⟩ := det_kept_removed (K := K) (fun i : Fin q => bph i ≤ v)
    (fun j : Fin q => cph j ≤ v) αkD αrD
  refine ⟨ε, fun h hneg => hε (constBlock h bph cph) fun i j hi hj => ?_⟩
  have := not_le.1 hj
  have hi' : bph i ≤ v := hi
  show h (bph i - cph j) = 0
  exact hneg _ (by omega)

open scoped Classical in
/-- **The determinant of the actual source with a replaced row.** -/
theorem det_actual (xlow : Fin n → Fin M) (hx : Function.Injective xlow)
    (ycol : Fin (n + 1) → Fin M) (σ : (Fin M ⊕ Unit) ≃ (Fin (n + 1) ⊕ LSet xlow)) (v : ℤ)
    (bph cph : Fin q → ℤ) (αkD : {i // bph i ≤ v} ≃ {j // cph j ≤ v})
    (αrD : {i // ¬ bph i ≤ v} ≃ {j // ¬ cph j ≤ v}) :
    ∃ ε : ℤˣ, ∀ (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0) {r : ℤ} (hr : 0 < r)
      (t0 s0 β : ℤ) (d : ℕ) (hb : ∀ i, bph i < r) (hc : ∀ i, 0 ≤ cph i) (hv : v < r)
      (hβ : β < r) (ht : 0 ≤ t0) (hs : 0 ≤ s0) (hdβ : d = 0 → β ≤ v)
      (hD : (constBlock h bph cph).det ≠ 0)
      (hG : coeff 0 (elimSchur h r bph cph v t0 s0 β d 0 1) ≠ 0)
      (hA : coeff 0 (elimSchur h r bph cph v t0 s0 β d 0 0) ≠ 0),
      ((labMat h r bph cph v t0 s0 (r * ((M : ℤ) - d) + β) xlow ycol σ).submatrix
        (fun i : {i // KeptRow v bph i} => (i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit)))
        (fun i => (keptHat v bph cph αrD i).1)).det =
      (ε : K) * ((constBlock h bph cph).det ^ M * (capBlock h v bph cph αkD).det) *
        (coeff 0 (elimSchur h r bph cph v t0 s0 β d 0 1)) ^ M *
        (tauOf (elimSchur h r bph cph v t0 s0 β d)) ^ n *
        (Matrix.updateRow (jmat (tOf (elimSchur h r bph cph v t0 s0 β d)) (xiV M xlow)
            (fun j => (ycol j : ℤ))) 0
          (fun i => coeff (M - (ycol i : ℕ))
            (elimSchur h r bph cph v t0 s0 β d 1 0 -
              C (tauOf (elimSchur h r bph cph v t0 s0 β d)) *
                (elimSchur h r bph cph v t0 s0 β d 1 1 *
                  tOf (elimSchur h r bph cph v t0 s0 β d)) +
              C (tauOf (elimSchur h r bph cph v t0 s0 β d) *
                coeff 0 (elimSchur h r bph cph v t0 s0 β d 1 1)) *
                tOf (elimSchur h r bph cph v t0 s0 β d)))).det := by
  classical
  obtain ⟨ε1, h1⟩ := det_kept_removed (K := K) (KeptRow (M := M) v bph) (KeptRow (M := M) v cph)
    (keptHat v bph cph αrD) (remHat v bph cph αrD)
  obtain ⟨ε2, h2⟩ := det_virtual (K := K) (q := q) xlow hx ycol σ
  obtain ⟨ε3, h3⟩ := det_split_const (K := K) v bph cph αkD αrD
  refine ⟨ε1 * ε2 * ε3, fun h hneg r hr t0 s0 β d hb hc hv hβ ht hs hdβ hD hG hA => ?_⟩
  set Lab := labMat h r bph cph v t0 s0 (r * ((M : ℤ) - d) + β) xlow ycol σ with hLab
  have hzero : ∀ i j, KeptRow v bph i → ¬ KeptRow v cph j → Lab i j = 0 := by
    intro i j hi hj
    refine labMat_zero h hneg hr bph cph v t0 s0 _ xlow ycol σ hb hc hv ?_ i j hi hj
    intro c hcv
    have := hc c
    rcases Nat.eq_zero_or_pos d with hd | hd
    · have := hdβ hd
      subst hd
      push_cast; linarith
    · have h1' : (1 : ℤ) ≤ d := by exact_mod_cast hd
      have := mul_le_mul_of_nonneg_left h1' hr.le
      nlinarith
  have hL := h1 Lab hzero
  have hW : (Lab.submatrix (fun i : {i // ¬ KeptRow v bph i} => (i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit)))
      (fun i => (remHat v bph cph αrD i).1)).det =
      (highBlock h v bph cph αrD).det := by
    rw [← Matrix.det_submatrix_equiv_self (remEquiv v bph)]
    congr 1
    ext i j
    simp only [remHat, Equiv.trans_apply, Equiv.symm_apply_apply, remEquiv_val, highBlock,
      constBlock, Matrix.submatrix_apply, Matrix.of_apply, Lab, labMat, Sum.map_inl, rowLab,
      colLab, Sum.elim_inl, Fin.val_last, id_eq]
    congr 1; ring
  have hV := h2 h hneg hr bph cph v t0 s0 β d hb hc hv hβ ht hs hD hG hA
  have hD3 := h3 h hneg
  rw [hW] at hL
  set E := (Lab.submatrix (fun i : {i // KeptRow v bph i} => (i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit)))
        (fun i => (keptHat v bph cph αrD i).1)).det with hE
  have hWne : (highBlock h v bph cph αrD).det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hD3; exact hD hD3
  have hV' : Lab.det = (ε2 : K) * (constBlock h bph cph).det ^ (M + 1) *
      (coeff 0 (elimSchur h r bph cph v t0 s0 β d 0 1)) ^ M *
      (tauOf (elimSchur h r bph cph v t0 s0 β d)) ^ n *
      (Matrix.updateRow (jmat (tOf (elimSchur h r bph cph v t0 s0 β d)) (xiV M xlow)
            (fun j => (ycol j : ℤ))) 0
          (fun i => coeff (M - (ycol i : ℕ))
            (elimSchur h r bph cph v t0 s0 β d 1 0 -
              C (tauOf (elimSchur h r bph cph v t0 s0 β d)) *
                (elimSchur h r bph cph v t0 s0 β d 1 1 *
                  tOf (elimSchur h r bph cph v t0 s0 β d)) +
              C (tauOf (elimSchur h r bph cph v t0 s0 β d) *
                coeff 0 (elimSchur h r bph cph v t0 s0 β d 1 1)) *
                tOf (elimSchur h r bph cph v t0 s0 β d)))).det := hV
  have hmain := hL.symm.trans hV'
  set Y := (coeff 0 (elimSchur h r bph cph v t0 s0 β d 0 1)) ^ M *
      (tauOf (elimSchur h r bph cph v t0 s0 β d)) ^ n *
      (Matrix.updateRow (jmat (tOf (elimSchur h r bph cph v t0 s0 β d)) (xiV M xlow)
            (fun j => (ycol j : ℤ))) 0
          (fun i => coeff (M - (ycol i : ℕ))
            (elimSchur h r bph cph v t0 s0 β d 1 0 -
              C (tauOf (elimSchur h r bph cph v t0 s0 β d)) *
                (elimSchur h r bph cph v t0 s0 β d 1 1 *
                  tOf (elimSchur h r bph cph v t0 s0 β d)) +
              C (tauOf (elimSchur h r bph cph v t0 s0 β d) *
                coeff 0 (elimSchur h r bph cph v t0 s0 β d 1 1)) *
                tOf (elimSchur h r bph cph v t0 s0 β d)))).det with hY
  have key : ((ε1 : K) * E - (ε2 : K) * (ε3 : K) * (constBlock h bph cph).det ^ M *
      (capBlock h v bph cph αkD).det * Y) * (highBlock h v bph cph αrD).det = 0 := by
    linear_combination hmain + ((ε2 : K) * (constBlock h bph cph).det ^ M * Y) * hD3
  have key2 := (mul_eq_zero.mp key).resolve_right hWne
  have hs1 : ((ε1 : ℤˣ) : K) * ((ε1 : ℤˣ) : K) = 1 := by
    rcases Int.units_eq_one_or ε1 with h | h <;> simp [h]
  have : E = (ε1 : K) * ((ε1 : K) * E) := by rw [← mul_assoc, hs1, one_mul]
  rw [this, show (ε1 : K) * E = (ε2 : K) * (ε3 : K) * (constBlock h bph cph).det ^ M *
      (capBlock h v bph cph αkD).det * Y from sub_eq_zero.mp key2]
  push_cast
  ring

end Actual

end SkewRibbonRecognition
