/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.FischerInequality

/-!
# Rank of a totally nonnegative matrix from a vanishing bordered minor

A totally nonnegative matrix whose corner minor vanishes while the two minors bordering it on
either side are positive has rank exactly one less than the order of that corner minor.  This is
the rank lemma the classical oscillation criterion consumes: it converts a single vanishing
quasi-principal minor into the vanishing of a whole block of minors, which then contradicts
positivity of a contiguous principal minor.

The argument is the classical one.  Writing the first selected row as a combination of the
remaining selected rows, the substitution identity expresses each minor on the initial selection
as a signed multiple of the corresponding minor on the terminal selection.  Applying it once with
the columns that make the initial minor positive fixes the sign of the last coefficient, and
applying it again with an extra row inserted forces the two signed nonnegative quantities to
cancel, so both vanish.

This file carries the index bookkeeping the argument needs: the merge of one index into a sorted
selection, the sign of that merge relative to appending the index at the end, and the vanishing
of a determinant that factors through a smaller inner dimension.
-/

namespace EdreiRecon

open Matrix

/-! ### Merging one index into a sorted selection -/

section Merge

variable {n q : ℕ}

/-- The selection `f` with `ℓ` inserted at position `t`. -/
def mergeAt (t : Fin (q + 1)) (f : Fin q → Fin n) (ℓ : Fin n) : Fin (q + 1) → Fin n := fun x =>
  if _ : (x : ℕ) < (t : ℕ) then f ⟨(x : ℕ), by omega⟩
  else if _ : (x : ℕ) = (t : ℕ) then ℓ
  else f ⟨(x : ℕ) - 1, by omega⟩

theorem mergeAt_of_lt (t : Fin (q + 1)) (f : Fin q → Fin n) (ℓ : Fin n) {x : Fin (q + 1)}
    (h : (x : ℕ) < (t : ℕ)) {y : Fin q} (hy : (y : ℕ) = (x : ℕ)) : mergeAt t f ℓ x = f y := by
  rw [mergeAt, dite_eq_left h]
  congr 1
  exact Fin.ext hy.symm

theorem mergeAt_of_eq (t : Fin (q + 1)) (f : Fin q → Fin n) (ℓ : Fin n) {x : Fin (q + 1)}
    (h : (x : ℕ) = (t : ℕ)) : mergeAt t f ℓ x = ℓ := by
  rw [mergeAt, dite_eq_right (by omega), dite_eq_left h]

theorem mergeAt_of_gt (t : Fin (q + 1)) (f : Fin q → Fin n) (ℓ : Fin n) {x : Fin (q + 1)}
    (h : (t : ℕ) < (x : ℕ)) {y : Fin q} (hy : (y : ℕ) + 1 = (x : ℕ)) : mergeAt t f ℓ x = f y := by
  rw [mergeAt, dite_eq_right (by omega), dite_eq_right (by omega)]
  congr 1
  refine Fin.ext ?_
  change (x : ℕ) - 1 = (y : ℕ)
  omega

/-- The merge of a strictly monotone selection with an index separating it at position `t` is
again strictly monotone. -/
theorem strictMono_mergeAt {t : Fin (q + 1)} {f : Fin q → Fin n} {ℓ : Fin n} (hf : StrictMono f)
    (hbelow : ∀ x : Fin q, (x : ℕ) < (t : ℕ) → f x < ℓ)
    (habove : ∀ x : Fin q, (t : ℕ) ≤ (x : ℕ) → ℓ < f x) : StrictMono (mergeAt t f ℓ) := by
  have key : ∀ x y : Fin (q + 1), (x : ℕ) < (y : ℕ) → mergeAt t f ℓ x < mergeAt t f ℓ y := by
    intro x y hxy
    rcases lt_trichotomy (x : ℕ) (t : ℕ) with hx | hx | hx
    · rw [mergeAt_of_lt t f ℓ hx (y := ⟨(x : ℕ), by omega⟩) rfl]
      rcases lt_trichotomy (y : ℕ) (t : ℕ) with hy | hy | hy
      · rw [mergeAt_of_lt t f ℓ hy (y := ⟨(y : ℕ), by omega⟩) rfl]
        exact hf (Fin.mk_lt_mk.mpr hxy)
      · rw [mergeAt_of_eq t f ℓ hy]
        exact hbelow _ (by simpa using hx)
      · rw [mergeAt_of_gt t f ℓ hy (y := ⟨(y : ℕ) - 1, by omega⟩) (by simp; omega)]
        refine lt_trans (hbelow _ ?_) (habove _ ?_)
        · change (x : ℕ) < (t : ℕ)
          omega
        · change (t : ℕ) ≤ (y : ℕ) - 1
          omega
    · rw [mergeAt_of_eq t f ℓ hx]
      have hy : (t : ℕ) < (y : ℕ) := by omega
      rw [mergeAt_of_gt t f ℓ hy (y := ⟨(y : ℕ) - 1, by omega⟩) (by simp; omega)]
      refine habove _ ?_
      change (t : ℕ) ≤ (y : ℕ) - 1
      omega
    · have hy : (t : ℕ) < (y : ℕ) := by omega
      rw [mergeAt_of_gt t f ℓ hx (y := ⟨(x : ℕ) - 1, by omega⟩) (by simp; omega),
        mergeAt_of_gt t f ℓ hy (y := ⟨(y : ℕ) - 1, by omega⟩) (by simp; omega)]
      exact hf (Fin.mk_lt_mk.mpr (by omega))
  intro x y hxy
  exact key x y hxy

/-- Appending an index at the end and merging it into position differ by the cycle carrying the
last position to `t`. -/
theorem snoc_eq_mergeAt_comp (t : Fin (q + 1)) (f : Fin q → Fin n) (ℓ : Fin n) :
    Fin.snoc f ℓ = mergeAt t f ℓ ∘ (Fin.cycleIcc t (Fin.last q)) := by
  funext x
  refine Fin.lastCases ?_ ?_ x
  · rw [Function.comp_apply, Fin.cycleIcc_of_last (Fin.le_last t), Fin.snoc_last,
      mergeAt_of_eq t f ℓ rfl]
  · intro i
    rw [Function.comp_apply, Fin.snoc_castSucc]
    by_cases h : (i : ℕ) < (t : ℕ)
    · rw [Fin.cycleIcc_of_lt (Fin.lt_def.mpr h), mergeAt_of_lt t f ℓ h (y := i) rfl]
    · have hlt : (i.castSucc : Fin (q + 1)) < Fin.last q := Fin.castSucc_lt_last i
      have hge : t ≤ i.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt h)
      have hval : ((i.castSucc + 1 : Fin (q + 1)) : ℕ) = (i : ℕ) + 1 :=
        Fin.val_add_one_of_lt hlt
      rw [Fin.cycleIcc_of_ge_of_lt hge hlt]
      exact (mergeAt_of_gt t f ℓ (y := i) (by omega) (by omega)).symm

end Merge

/-! ### Rectangular total nonnegativity -/

section Rect

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Total nonnegativity for a rectangular matrix: every minor on strictly monotone row and
column selections is nonnegative. -/
def TotNonnegRect {n m : ℕ} (A : Matrix (Fin n) (Fin m) R) : Prop :=
  ∀ (r : ℕ) (f : Fin r → Fin n) (g : Fin r → Fin m), StrictMono f → StrictMono g →
    0 ≤ (A.submatrix f g).det

omit [IsStrictOrderedRing R] in
theorem TotNonneg.rect {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : TotNonneg A) :
    TotNonnegRect A := hA

omit [IsStrictOrderedRing R] in
theorem TotNonnegRect.transpose {n m : ℕ} {A : Matrix (Fin n) (Fin m) R} (hA : TotNonnegRect A) :
    TotNonnegRect Aᵀ := by
  intro r f g hf hg
  have h : Aᵀ.submatrix f g = (A.submatrix g f)ᵀ := rfl
  rw [h, det_transpose]
  exact hA r g f hg hf

omit [IsStrictOrderedRing R] in
theorem TotNonnegRect.submatrix {n m n' m' : ℕ} {A : Matrix (Fin n) (Fin m) R}
    (hA : TotNonnegRect A) {u : Fin n' → Fin n} {v : Fin m' → Fin m} (hu : StrictMono u)
    (hv : StrictMono v) : TotNonnegRect (A.submatrix u v) := by
  intro r f g hf hg
  exact hA r (u ∘ f) (v ∘ g) (hu.comp hf) (hv.comp hg)

end Rect

/-! ### The sign of an appended row, and determinants factoring through a smaller dimension -/

section Ring

variable {R : Type*} [CommRing R]

/-- Appending an index at the end of a selection costs the sign of the cycle that sorts it into
place. -/
theorem det_submatrix_snoc {n m q : ℕ} (A : Matrix (Fin n) (Fin m) R) (t : Fin (q + 1))
    (f : Fin q → Fin n) (ℓ : Fin n) (k : Fin (q + 1) → Fin m) :
    (A.submatrix (Fin.snoc f ℓ) k).det
      = (-1) ^ (q - (t : ℕ)) * (A.submatrix (mergeAt t f ℓ) k).det := by
  have hcomp : A.submatrix (Fin.snoc f ℓ) k
      = (A.submatrix (mergeAt t f ℓ) k).submatrix (Fin.cycleIcc t (Fin.last q)) id := by
    rw [Matrix.submatrix_submatrix, snoc_eq_mergeAt_comp t f ℓ]
    rfl
  rw [hcomp, Matrix.det_permute]
  have hs : Equiv.Perm.sign (Fin.cycleIcc t (Fin.last q)) = (-1) ^ (q - (t : ℕ)) := by
    rw [Fin.sign_cycleIcc_of_le (Fin.le_last t)]
    congr 1
  rw [hs]
  push_cast
  ring

/-- A determinant that factors through a strictly smaller inner dimension vanishes.  The proof
pads both factors to square by a zero column and a zero row, which leaves the product unchanged
and makes the first factor singular. -/
theorem det_mul_eq_zero_of_inner_lt {q : ℕ} (M : Matrix (Fin (q + 1)) (Fin q) R)
    (N : Matrix (Fin q) (Fin (q + 1)) R) : (M * N).det = 0 := by
  classical
  set M' : Matrix (Fin (q + 1)) (Fin (q + 1)) R := Matrix.of fun i => Fin.snoc (M i) 0 with hM'
  set N' : Matrix (Fin (q + 1)) (Fin (q + 1)) R :=
    Matrix.of (Fin.snoc (fun j => N j) (0 : Fin (q + 1) → R)) with hN'
  have hprod : M' * N' = M * N := by
    ext i k
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [hM', hN']
  have hzero : M'.det = 0 := by
    refine Matrix.det_eq_zero_of_column_eq_zero (Fin.last q) ?_
    intro i
    simp [hM']
  rw [← hprod, Matrix.det_mul, hzero, zero_mul]

end Ring

section Field

variable {R : Type*} [Field R]

/-- More rows than columns forces a linear dependence among the rows. -/
theorem exists_vecMul_eq_zero_of_inner_lt {q : ℕ} (M : Matrix (Fin (q + 1)) (Fin q) R) :
    ∃ w : Fin (q + 1) → R, w ≠ 0 ∧ ∀ j : Fin q, ∑ i, w i * M i j = 0 := by
  classical
  set M' : Matrix (Fin (q + 1)) (Fin (q + 1)) R := Matrix.of fun i => Fin.snoc (M i) 0 with hM'
  have hzero : M'.det = 0 := by
    refine Matrix.det_eq_zero_of_column_eq_zero (Fin.last q) ?_
    intro i
    simp [hM']
  obtain ⟨w, hw, hwM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hzero
  refine ⟨w, hw, ?_⟩
  intro j
  have h : (w ᵥ* M') (Fin.castSucc j) = 0 := congrFun hwM _
  simpa [Matrix.vecMul, dotProduct, hM'] using h

end Field

/-! ### The substitution identity -/

section Substitution

variable {R : Type*} [CommRing R]

/-- **Substitution identity.**  If the first of `p + 2` selected rows is a combination of the
other `p + 1`, then dropping the last selected row and dropping the first differ by the sign of
a `(p + 1)`-cycle and the coefficient of the last row.  Extra rows may be carried along
untouched; they are indexed by `γ` and the selection they make is arbitrary. -/
theorem det_submatrix_of_row_dep {n m p : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (A : Matrix (Fin n) (Fin m) R) (I : Fin (p + 2) → Fin n) (c : Fin (p + 1) → R)
    (E : γ → Fin n) (k : Fin (p + 1) ⊕ γ → Fin m)
    (hdep : ∀ jdx, A (I 0) (k jdx) = ∑ s, c s * A (I s.succ) (k jdx)) :
    (A.submatrix (Sum.elim (fun x => I x.castSucc) E) k).det
      = (-1) ^ p * c (Fin.last p) *
        (A.submatrix (Sum.elim (fun x => I x.succ) E) k).det := by
  classical
  set ρ : Fin (p + 1) → Fin n :=
    fun x => if (x : ℕ) = 0 then I (Fin.last (p + 1)) else I x.castSucc with hρ
  set N : Matrix (Fin (p + 1) ⊕ γ) (Fin (p + 1) ⊕ γ) R := A.submatrix (Sum.elim ρ E) k with hN
  set d : Fin (p + 1) ⊕ γ → R :=
    Sum.elim (fun x => if (x : ℕ) = 0 then c (Fin.last p) else c ⟨(x : ℕ) - 1, by omega⟩)
      (fun _ => 0) with hd
  -- the combination of the rows of `N` that reproduces the first selected row
  have hrow : ∀ jdx : Fin (p + 1) ⊕ γ, (∑ idx, d idx • N idx) jdx = A (I 0) (k jdx) := by
    intro jdx
    rw [hdep jdx]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hN, Matrix.submatrix_apply]
    rw [Fintype.sum_sum_type]
    have hzero : ∑ g : γ, d (Sum.inr g) * A (Sum.elim ρ E (Sum.inr g)) (k jdx) = 0 := by
      simp [hd]
    rw [hzero, add_zero, Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := p)]
    have h0 : d (Sum.inl (0 : Fin (p + 1))) * A (Sum.elim ρ E (Sum.inl 0)) (k jdx)
        = c (Fin.last p) * A (I (Fin.last p).succ) (k jdx) := by
      simp [hd, hρ]
    have hstep : ∀ x : Fin p,
        d (Sum.inl x.succ) * A (Sum.elim ρ E (Sum.inl x.succ)) (k jdx)
          = c x.castSucc * A (I x.castSucc.succ) (k jdx) := by
      intro x
      have hval : ((x.succ : Fin (p + 1)) : ℕ) = (x : ℕ) + 1 := rfl
      have hne : ¬ ((x.succ : Fin (p + 1)) : ℕ) = 0 := by omega
      have hidx : (⟨((x.succ : Fin (p + 1)) : ℕ) - 1, by omega⟩ : Fin (p + 1)) = x.castSucc :=
        Fin.ext (by simp)
      have hrow' : (x.succ : Fin (p + 1)).castSucc = x.castSucc.succ := Fin.ext (by simp)
      simp only [hd, Sum.elim_inl, hρ, ite_eq_right hne, hidx, hrow', Sum.elim_inl]
    rw [h0]
    simp only [hstep]
    rw [add_comm]
  have hupd : N.updateRow (Sum.inl 0) (∑ idx, d idx • N idx)
      = A.submatrix (Sum.elim (fun x => I x.castSucc) E) k := by
    ext idx jdx
    rcases idx with x | g
    · by_cases hx : x = 0
      · subst hx
        rw [Matrix.updateRow_self]
        rw [hrow jdx]
        simp
      · rw [Matrix.updateRow_ne (by simpa using hx)]
        have hxv : ¬ ((x : ℕ) = 0) := fun h => hx (Fin.ext (by simpa using h))
        simp only [hN, Matrix.submatrix_apply, Sum.elim_inl, hρ, ite_eq_right hxv]
    · rw [Matrix.updateRow_ne (by simp)]
      simp [hN]
  have hL : (A.submatrix (Sum.elim (fun x => I x.castSucc) E) k).det = c (Fin.last p) * N.det := by
    rw [← hupd, Matrix.det_updateRow_sum N (Sum.inl 0) d]
    simp [hd]
  have hM : A.submatrix (Sum.elim (fun x => I x.succ) E) k
      = N.submatrix (Equiv.sumCongr (Fin.cycleRange (Fin.last p)) (Equiv.refl γ)) id := by
    ext idx jdx
    rcases idx with s | g
    · simp only [Matrix.submatrix_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, hN,
        id_eq]
      by_cases hs : s = Fin.last p
      · subst hs
        rw [Fin.cycleRange_of_eq rfl]
        simp [hρ]
      · have hlt : s < Fin.last p := lt_of_le_of_ne (Fin.le_last s) hs
        rw [Fin.cycleRange_of_lt hlt]
        have hval : ((s + 1 : Fin (p + 1)) : ℕ) = (s : ℕ) + 1 := Fin.val_add_one_of_lt hlt
        have hne : ¬ (((s + 1 : Fin (p + 1)) : ℕ) = 0) := by omega
        have hcast : (s + 1 : Fin (p + 1)).castSucc = s.succ := Fin.ext (by simp [hval])
        simp only [hρ, ite_eq_right hne, hcast]
    · simp [hN]
  have hMdet : (A.submatrix (Sum.elim (fun x => I x.succ) E) k).det = (-1) ^ p * N.det := by
    rw [hM, Matrix.det_permute]
    have hsign : Equiv.Perm.sign
        (Equiv.sumCongr (Fin.cycleRange (Fin.last p)) (Equiv.refl γ)) = (-1) ^ p := by
      rw [Equiv.Perm.sign_sumCongr, Fin.sign_cycleRange]
      simp
    rw [hsign]
    push_cast
    ring
  rw [hL, hMdet]
  have hsq : ((-1 : R) ^ p) * ((-1 : R) ^ p) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  calc c (Fin.last p) * N.det
      = ((-1 : R) ^ p * (-1 : R) ^ p) * (c (Fin.last p) * N.det) := by rw [hsq, one_mul]
    _ = (-1) ^ p * c (Fin.last p) * ((-1) ^ p * N.det) := by ring

end Substitution

/-! ### The substitution identity on `Fin` selections -/

section SubstitutionFin

variable {R : Type*} [CommRing R]

theorem sumElim_empty_comp {n q : ℕ} (f : Fin q → Fin n) :
    (fun x => Sum.elim f (Empty.elim : Empty → Fin n)
      ((Equiv.sumEmpty (Fin q) Empty).symm x)) = f := by
  funext x
  rfl

theorem sumElim_one_comp {n q : ℕ} (f : Fin q → Fin n) (ℓ : Fin n) :
    (fun x => Sum.elim f (fun _ : Fin 1 => ℓ) (finSumFinEquiv.symm x)) = Fin.snoc f ℓ := by
  funext x
  refine Fin.lastCases ?_ ?_ x
  · rw [finSumFinEquiv_symm_last, Fin.snoc_last, Sum.elim_inr]
  · intro i
    rw [finSumFinEquiv_symm_apply_castSucc, Fin.snoc_castSucc, Sum.elim_inl]

/-- The substitution identity with no extra rows. -/
theorem det_submatrix_of_row_dep_fin {n m p : ℕ} (A : Matrix (Fin n) (Fin m) R)
    (I : Fin (p + 2) → Fin n) (c : Fin (p + 1) → R)
    (k : Fin (p + 1) → Fin m)
    (hdep : ∀ jdx, A (I 0) (k jdx) = ∑ s, c s * A (I s.succ) (k jdx)) :
    (A.submatrix (fun x => I x.castSucc) k).det
      = (-1) ^ p * c (Fin.last p) * (A.submatrix (fun x => I x.succ) k).det := by
  classical
  have h := det_submatrix_of_row_dep A I c (γ := Empty) Empty.elim
    (k ∘ (Equiv.sumEmpty (Fin (p + 1)) Empty)) (fun jdx => hdep _)
  have key : ∀ f : Fin (p + 1) → Fin n,
      (A.submatrix (Sum.elim f (Empty.elim : Empty → Fin n))
          (k ∘ (Equiv.sumEmpty (Fin (p + 1)) Empty))).det = (A.submatrix f k).det := by
    intro f
    have hsub : A.submatrix f k
        = (A.submatrix (Sum.elim f (Empty.elim : Empty → Fin n))
            (k ∘ (Equiv.sumEmpty (Fin (p + 1)) Empty))).submatrix
              (Equiv.sumEmpty (Fin (p + 1)) Empty).symm
              (Equiv.sumEmpty (Fin (p + 1)) Empty).symm := by
      ext x y
      simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply]
      rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [key, key] at h
  exact h

/-- The substitution identity with one extra row appended at the end. -/
theorem det_submatrix_of_row_dep_snoc {n m p : ℕ} (A : Matrix (Fin n) (Fin m) R)
    (I : Fin (p + 2) → Fin n) (c : Fin (p + 1) → R)
    (ℓ : Fin n) (k : Fin (p + 2) → Fin m)
    (hdep : ∀ jdx, A (I 0) (k jdx) = ∑ s, c s * A (I s.succ) (k jdx)) :
    (A.submatrix (Fin.snoc (fun x => I x.castSucc) ℓ) k).det
      = (-1) ^ p * c (Fin.last p) *
        (A.submatrix (Fin.snoc (fun x => I x.succ) ℓ) k).det := by
  classical
  set e : Fin (p + 1) ⊕ Fin 1 ≃ Fin (p + 2) := finSumFinEquiv (m := p + 1) (n := 1) with he
  have h := det_submatrix_of_row_dep A I c (γ := Fin 1) (fun _ => ℓ) (k ∘ e)
    (fun jdx => hdep _)
  have key : ∀ f : Fin (p + 1) → Fin n,
      (A.submatrix (Sum.elim f (fun _ : Fin 1 => ℓ)) (k ∘ e)).det
        = (A.submatrix (Fin.snoc f ℓ) k).det := by
    intro f
    have hsub : A.submatrix (Fin.snoc f ℓ) k
        = (A.submatrix (Sum.elim f (fun _ : Fin 1 => ℓ)) (k ∘ e)).submatrix
            e.symm e.symm := by
      ext x y
      simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply]
      rw [he, ← sumElim_one_comp f ℓ]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [key, key] at h
  exact h

end SubstitutionFin

/-! ### Bracketing an index between consecutive members of a selection -/

section Bracket

/-- An index strictly inside a strictly monotone selection, and not on it, sits strictly between
two consecutive members. -/
theorem exists_bracket {n p : ℕ} {I : Fin (p + 2) → Fin n} {ℓ : Fin n}
    (h0 : I 0 < ℓ) (hlast : ℓ < I (Fin.last (p + 1))) (hne : ∀ x, I x ≠ ℓ) :
    ∃ u : Fin (p + 1), I u.castSucc < ℓ ∧ ℓ < I u.succ := by
  classical
  set S : Finset (Fin (p + 1)) := Finset.univ.filter (fun u => I u.castSucc < ℓ) with hS
  have h0S : (0 : Fin (p + 1)) ∈ S := by
    have h : I ((0 : Fin (p + 1)).castSucc) < ℓ := by
      have hcast : ((0 : Fin (p + 1)).castSucc : Fin (p + 2)) = 0 := rfl
      rw [hcast]
      exact h0
    simpa [hS] using h
  have hne' : S.Nonempty := ⟨0, h0S⟩
  refine ⟨S.max' hne', ?_, ?_⟩
  · have h := S.max'_mem hne'
    simpa [hS] using h
  · by_contra hcon
    have hle : I (S.max' hne').succ ≤ ℓ := not_lt.mp hcon
    have hlt : I (S.max' hne').succ < ℓ := lt_of_le_of_ne hle (hne _)
    have hup : ((S.max' hne' : Fin (p + 1)) : ℕ) < p := by
      by_contra hp
      have hmax : (S.max' hne').succ = Fin.last (p + 1) := by
        refine Fin.ext ?_
        have hb : ((S.max' hne' : Fin (p + 1)) : ℕ) < p + 1 := (S.max' hne').isLt
        simp only [Fin.val_succ, Fin.val_last]
        omega
      rw [hmax] at hlt
      exact absurd hlt (not_lt.mpr (le_of_lt hlast))
    set v : Fin (p + 1) := ⟨((S.max' hne' : Fin (p + 1)) : ℕ) + 1, by omega⟩ with hv
    have hvS : v ∈ S := by
      have hcast : (v.castSucc : Fin (p + 2)) = (S.max' hne').succ := by
        refine Fin.ext ?_
        simp [hv]
      have h : I (v.castSucc) < ℓ := by rw [hcast]; exact hlt
      simpa [hS] using h
    have hle' : v ≤ S.max' hne' := S.le_max' v hvS
    have h2 : ((v : Fin (p + 1)) : ℕ) ≤ ((S.max' hne' : Fin (p + 1)) : ℕ) := Fin.le_def.mp hle'
    have h3 : ((v : Fin (p + 1)) : ℕ) = ((S.max' hne' : Fin (p + 1)) : ℕ) + 1 := rfl
    omega

end Bracket

/-! ### Vanishing of the bordered minors -/

section Vanishing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The core of the rank lemma.  Let `A` be totally nonnegative and let `I` select `p + 2` rows
whose first row is a combination of the other `p + 1` along the columns satisfying `S`, while
those `p + 1` rows carry a positive minor on columns satisfying `S`.  Then every
`(p + 2) x (p + 2)` minor built on the first `p + 1` selected rows together with one further row
`ℓ` between the first and the last selected row, on columns satisfying `S`, vanishes. -/
theorem det_snoc_eq_zero {n m p : ℕ} {A : Matrix (Fin n) (Fin m) R} (hA : TotNonnegRect A)
    {I : Fin (p + 2) → Fin n} (hI : StrictMono I) {S : Fin m → Prop}
    {c : Fin (p + 1) → R} (hdep : ∀ j, S j → A (I 0) j = ∑ s, c s * A (I s.succ) j)
    {T : Fin (p + 1) → Fin m} (hT : StrictMono T) (hTS : ∀ x, S (T x))
    (hpos : 0 < (A.submatrix (fun x => I x.castSucc) T).det)
    {ℓ : Fin n} (hℓ0 : I 0 ≤ ℓ) (hℓ1 : ℓ ≤ I (Fin.last (p + 1)))
    {k : Fin (p + 2) → Fin m} (hk : StrictMono k) (hkS : ∀ x, S (k x)) :
    (A.submatrix (Fin.snoc (fun x => I x.castSucc) ℓ) k).det = 0 := by
  classical
  have hIm : StrictMono (fun x : Fin (p + 1) => I x.castSucc) := fun a b h =>
    hI (Fin.castSucc_lt_castSucc_iff.mpr h)
  have hIp : StrictMono (fun x : Fin (p + 1) => I x.succ) := fun a b h =>
    hI (Fin.succ_lt_succ_iff.mpr h)
  have hid := det_submatrix_of_row_dep_fin A I c T (fun jdx => hdep _ (hTS jdx))
  have hnn : 0 ≤ (A.submatrix (fun x => I x.succ) T).det := hA _ _ _ hIp hT
  have hsign : 0 < (-1 : R) ^ p * c (Fin.last p) := by
    by_contra hcon
    have hle : (-1 : R) ^ p * c (Fin.last p) ≤ 0 := not_lt.mp hcon
    have h1 : 0 ≤ (-((-1 : R) ^ p * c (Fin.last p))) * (A.submatrix (fun x => I x.succ) T).det :=
      mul_nonneg (neg_nonneg.mpr hle) hnn
    rw [neg_mul] at h1
    rw [hid] at hpos
    linarith
  by_cases hrange : ∃ x : Fin (p + 2), I x = ℓ
  · obtain ⟨x, hx⟩ := hrange
    by_cases hxlast : x = Fin.last (p + 1)
    · subst hxlast
      rw [det_submatrix_of_row_dep_snoc A I c ℓ k (fun jdx => hdep _ (hkS jdx))]
      have hzero : (A.submatrix (Fin.snoc (fun y : Fin (p + 1) => I y.succ) ℓ) k).det = 0 := by
        refine Matrix.det_zero_of_row_eq (i := (Fin.last p).castSucc) (j := Fin.last (p + 1))
          (Fin.castSucc_lt_last _).ne ?_
        have h1 : (Fin.snoc (fun y : Fin (p + 1) => I y.succ) ℓ : Fin (p + 2) → Fin n)
            ((Fin.last p).castSucc) = ℓ := by
          simp only [Fin.snoc_castSucc, Fin.succ_last, hx]
        have h2 : (Fin.snoc (fun y : Fin (p + 1) => I y.succ) ℓ : Fin (p + 2) → Fin n)
            (Fin.last (p + 1)) = ℓ :=
          Fin.snoc_last _ _
        funext jdx
        simp only [Matrix.submatrix_apply, h1, h2]
      rw [hzero, mul_zero]
    · have hxv : (x : ℕ) < p + 1 := by
        have h1 : (x : ℕ) < p + 2 := x.isLt
        have h2 : (x : ℕ) ≠ p + 1 := by
          intro h
          exact hxlast (Fin.ext (by simp [h]))
        omega
      refine Matrix.det_zero_of_row_eq (i := (⟨(x : ℕ), hxv⟩ : Fin (p + 1)).castSucc)
        (j := Fin.last (p + 1)) (Fin.castSucc_lt_last _).ne ?_
      have hix : ((⟨(x : ℕ), hxv⟩ : Fin (p + 1)).castSucc : Fin (p + 2)) = x := by
        refine Fin.ext ?_
        rfl
      have h1 : (Fin.snoc (fun y : Fin (p + 1) => I y.castSucc) ℓ : Fin (p + 2) → Fin n)
          ((⟨(x : ℕ), hxv⟩ : Fin (p + 1)).castSucc) = ℓ := by
        rw [Fin.snoc_castSucc]
        show I ((⟨(x : ℕ), hxv⟩ : Fin (p + 1)).castSucc) = ℓ
        rw [hix]
        exact hx
      have h2 : (Fin.snoc (fun y : Fin (p + 1) => I y.castSucc) ℓ : Fin (p + 2) → Fin n)
          (Fin.last (p + 1)) = ℓ :=
        Fin.snoc_last _ _
      funext jdx
      simp only [Matrix.submatrix_apply, h1, h2]
  · have hne : ∀ x, I x ≠ ℓ := fun x hxe => hrange ⟨x, hxe⟩
    have h0 : I 0 < ℓ := lt_of_le_of_ne hℓ0 (hne 0)
    have hlt : ℓ < I (Fin.last (p + 1)) :=
      lt_of_le_of_ne hℓ1 (fun h => hne (Fin.last (p + 1)) h.symm)
    obtain ⟨u, hu1, hu2⟩ := exists_bracket h0 hlt hne
    have hu_le : (u : ℕ) ≤ p := Nat.lt_succ_iff.mp u.isLt
    set tL : Fin (p + 2) := ⟨(u : ℕ) + 1, by omega⟩ with htL
    set tR : Fin (p + 2) := ⟨(u : ℕ), by omega⟩ with htR
    have htLv : (tL : ℕ) = (u : ℕ) + 1 := rfl
    have htRv : (tR : ℕ) = (u : ℕ) := rfl
    have hmL : StrictMono (mergeAt tL (fun x => I x.castSucc) ℓ) := by
      refine strictMono_mergeAt hIm ?_ ?_
      · intro y hy
        rw [htLv] at hy
        refine lt_of_le_of_lt (hI.monotone (Fin.le_def.mpr ?_)) hu1
        simp only [Fin.val_castSucc]
        omega
      · intro y hy
        rw [htLv] at hy
        refine lt_of_lt_of_le hu2 (hI.monotone (Fin.le_def.mpr ?_))
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
    have hmR : StrictMono (mergeAt tR (fun x => I x.succ) ℓ) := by
      refine strictMono_mergeAt hIp ?_ ?_
      · intro y hy
        rw [htRv] at hy
        refine lt_of_le_of_lt (hI.monotone (Fin.le_def.mpr ?_)) hu1
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      · intro y hy
        rw [htRv] at hy
        refine lt_of_lt_of_le hu2 (hI.monotone (Fin.le_def.mpr ?_))
        simp only [Fin.val_succ]
        omega
    have hDLnn : 0 ≤ (A.submatrix (mergeAt tL (fun x => I x.castSucc) ℓ) k).det := hA _ _ _ hmL hk
    have hDRnn : 0 ≤ (A.submatrix (mergeAt tR (fun x => I x.succ) ℓ) k).det := hA _ _ _ hmR hk
    have hLs := det_submatrix_snoc A tL (fun x => I x.castSucc) ℓ k
    have hRs := det_submatrix_snoc A tR (fun x => I x.succ) ℓ k
    rw [htLv] at hLs
    rw [htRv] at hRs
    have he1 : p + 1 - ((u : ℕ) + 1) = p - (u : ℕ) := by omega
    have he2 : p + 1 - (u : ℕ) = (p - (u : ℕ)) + 1 := by omega
    rw [he1] at hLs
    rw [he2, pow_succ] at hRs
    have hsub := det_submatrix_of_row_dep_snoc A I c ℓ k (fun jdx => hdep _ (hkS jdx))
    rw [hLs, hRs] at hsub
    have hsq : ((-1 : R) ^ (p - (u : ℕ))) * ((-1 : R) ^ (p - (u : ℕ))) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    have key : (A.submatrix (mergeAt tL (fun x => I x.castSucc) ℓ) k).det
        = -(((-1 : R) ^ p * c (Fin.last p))
            * (A.submatrix (mergeAt tR (fun x => I x.succ) ℓ) k).det) := by
      calc (A.submatrix (mergeAt tL (fun x => I x.castSucc) ℓ) k).det
          = (((-1 : R) ^ (p - (u : ℕ))) * ((-1 : R) ^ (p - (u : ℕ))))
              * (A.submatrix (mergeAt tL (fun x => I x.castSucc) ℓ) k).det := by
            rw [hsq, one_mul]
        _ = ((-1 : R) ^ (p - (u : ℕ)))
              * (((-1 : R) ^ (p - (u : ℕ)))
                * (A.submatrix (mergeAt tL (fun x => I x.castSucc) ℓ) k).det) := by ring
        _ = ((-1 : R) ^ (p - (u : ℕ)))
              * ((-1 : R) ^ p * c (Fin.last p)
                * (((-1 : R) ^ (p - (u : ℕ)) * (-1))
                  * (A.submatrix (mergeAt tR (fun x => I x.succ) ℓ) k).det)) := by rw [hsub]
        _ = -(((-1 : R) ^ p * c (Fin.last p))
              * (A.submatrix (mergeAt tR (fun x => I x.succ) ℓ) k).det)
              * (((-1 : R) ^ (p - (u : ℕ))) * ((-1 : R) ^ (p - (u : ℕ)))) := by ring
        _ = -(((-1 : R) ^ p * c (Fin.last p))
              * (A.submatrix (mergeAt tR (fun x => I x.succ) ℓ) k).det) := by
            rw [hsq, mul_one]
    have hDLzero : (A.submatrix (mergeAt tL (fun x => I x.castSucc) ℓ) k).det = 0 := by
      refine le_antisymm ?_ hDLnn
      rw [key]
      exact neg_nonpos.mpr (mul_nonneg (le_of_lt hsign) hDRnn)
    rw [hLs, hDLzero, mul_zero]

end Vanishing

/-! ### Splitting a monotone selection at an outside value -/

section Split

/-- Every value of a merged selection is either the inserted one or a member of the original. -/
theorem mergeAt_cases {n q : ℕ} (t : Fin (q + 1)) (f : Fin q → Fin n) (ℓ : Fin n)
    (x : Fin (q + 1)) : mergeAt t f ℓ x = ℓ ∨ ∃ y, mergeAt t f ℓ x = f y := by
  have hx := x.isLt
  have ht := t.isLt
  rcases lt_trichotomy (x : ℕ) (t : ℕ) with h | h | h
  · exact Or.inr ⟨⟨(x : ℕ), by omega⟩, mergeAt_of_lt t f ℓ h rfl⟩
  · exact Or.inl (mergeAt_of_eq t f ℓ h)
  · refine Or.inr ⟨⟨(x : ℕ) - 1, by omega⟩, mergeAt_of_gt t f ℓ h ?_⟩
    change (x : ℕ) - 1 + 1 = (x : ℕ)
    omega

/-- A value off a strictly monotone selection splits it: the members before some position are
below it and the members from that position on are above it. -/
theorem exists_split {n q : ℕ} {f : Fin q → Fin n} (hf : StrictMono f) {ℓ : Fin n}
    (hne : ∀ x, f x ≠ ℓ) :
    ∃ t : Fin (q + 1), (∀ x : Fin q, (x : ℕ) < (t : ℕ) → f x < ℓ) ∧
      (∀ x : Fin q, (t : ℕ) ≤ (x : ℕ) → ℓ < f x) := by
  classical
  set S : Finset (Fin q) := Finset.univ.filter (fun x => f x < ℓ) with hS
  have hmem : ∀ x : Fin q, x ∈ S ↔ f x < ℓ := by
    intro x
    rw [hS, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ x, h⟩⟩
  have habove : ∀ x : Fin q, x ∉ S → ℓ < f x := by
    intro x hx
    have h : ¬ f x < ℓ := fun h => hx ((hmem x).mpr h)
    exact lt_of_le_of_ne (not_lt.mp h) (fun h => hne x h.symm)
  by_cases hSe : S.Nonempty
  · set M := S.max' hSe with hM
    have hMlt : f M < ℓ := (hmem M).mp (S.max'_mem hSe)
    refine ⟨⟨(M : ℕ) + 1, Nat.succ_lt_succ M.isLt⟩, ?_, ?_⟩
    · intro x hx
      have hx' : (x : ℕ) < (M : ℕ) + 1 := hx
      exact lt_of_le_of_lt (hf.monotone (Fin.le_def.mpr (by omega))) hMlt
    · intro x hx
      have hx' : (M : ℕ) + 1 ≤ (x : ℕ) := hx
      refine habove x ?_
      intro hxS
      have h := Fin.le_def.mp (S.le_max' x hxS)
      rw [← hM] at h
      omega
  · refine ⟨0, ?_, ?_⟩
    · intro x hx
      simp only [Fin.val_zero] at hx
      omega
    · intro x _
      exact habove x (fun h => hSe ⟨x, h⟩)

end Split

/-! ### Vanishing of the bordered minors, one column appended -/

section VanishingCol

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The bordered minor on the first `p + 1` selected rows and columns, with one further row and
one further column appended, vanishes. -/
theorem det_snoc_snoc_eq_zero {n m p : ℕ} {A : Matrix (Fin n) (Fin m) R} (hA : TotNonnegRect A)
    {I : Fin (p + 2) → Fin n} (hI : StrictMono I) {S : Fin m → Prop}
    {c : Fin (p + 1) → R} (hdep : ∀ j, S j → A (I 0) j = ∑ s, c s * A (I s.succ) j)
    {T : Fin (p + 1) → Fin m} (hT : StrictMono T) (hTS : ∀ x, S (T x))
    (hpos : 0 < (A.submatrix (fun x => I x.castSucc) T).det)
    {ℓ : Fin n} (hℓ0 : I 0 ≤ ℓ) (hℓ1 : ℓ ≤ I (Fin.last (p + 1)))
    {j : Fin m} (hjS : S j) :
    (A.submatrix (Fin.snoc (fun x => I x.castSucc) ℓ) (Fin.snoc T j)).det = 0 := by
  classical
  by_cases hj : ∃ y, T y = j
  · obtain ⟨y, hy⟩ := hj
    refine Matrix.det_zero_of_column_eq (i := y.castSucc) (j := Fin.last (p + 1))
      (Fin.castSucc_lt_last _).ne ?_
    intro a
    have h1 : (Fin.snoc T j : Fin (p + 2) → Fin m) (y.castSucc) = j := by
      rw [Fin.snoc_castSucc]
      exact hy
    have h2 : (Fin.snoc T j : Fin (p + 2) → Fin m) (Fin.last (p + 1)) = j := Fin.snoc_last _ _
    simp only [Matrix.submatrix_apply, h1, h2]
  · have hjne : ∀ y, T y ≠ j := fun y hy => hj ⟨y, hy⟩
    obtain ⟨t, hbelow, habove⟩ := exists_split hT hjne
    have hmono : StrictMono (mergeAt t T j) := strictMono_mergeAt hT hbelow habove
    have hkS : ∀ x, S (mergeAt t T j x) := by
      intro x
      rcases mergeAt_cases t T j x with h | ⟨y, h⟩
      · rw [h]; exact hjS
      · rw [h]; exact hTS y
    have hzero := det_snoc_eq_zero hA hI hdep hT hTS hpos hℓ0 hℓ1 hmono hkS
    have htr : (A.submatrix (Fin.snoc (fun x => I x.castSucc) ℓ) (Fin.snoc T j)).det
        = (Aᵀ.submatrix (Fin.snoc T j) (Fin.snoc (fun x => I x.castSucc) ℓ)).det := by
      rw [← Matrix.det_transpose (A.submatrix (Fin.snoc (fun x => I x.castSucc) ℓ)
        (Fin.snoc T j)), Matrix.transpose_submatrix]
    rw [htr, det_submatrix_snoc Aᵀ t T j (Fin.snoc (fun x => I x.castSucc) ℓ)]
    have hback : (Aᵀ.submatrix (mergeAt t T j) (Fin.snoc (fun x => I x.castSucc) ℓ)).det
        = (A.submatrix (Fin.snoc (fun x => I x.castSucc) ℓ) (mergeAt t T j)).det := by
      rw [← Matrix.det_transpose (A.submatrix (Fin.snoc (fun x => I x.castSucc) ℓ)
        (mergeAt t T j)), Matrix.transpose_submatrix]
    rw [hback, hzero, mul_zero]

end VanishingCol

/-! ### The span form of the rank lemma -/

section Span

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **The rank lemma, span form.**  Under the hypotheses of the vanishing lemma, every row of `A`
lying between the first and the last selected row is, along the columns satisfying `S`, a
combination of the first `p + 1` selected rows. -/
theorem exists_span {n m p : ℕ} {A : Matrix (Fin n) (Fin m) R} (hA : TotNonnegRect A)
    {I : Fin (p + 2) → Fin n} (hI : StrictMono I) {S : Fin m → Prop}
    {c : Fin (p + 1) → R} (hdep : ∀ j, S j → A (I 0) j = ∑ s, c s * A (I s.succ) j)
    {T : Fin (p + 1) → Fin m} (hT : StrictMono T) (hTS : ∀ x, S (T x))
    (hpos : 0 < (A.submatrix (fun x => I x.castSucc) T).det) :
    ∃ C : Fin n → Fin (p + 1) → R, ∀ ℓ : Fin n, I 0 ≤ ℓ → ℓ ≤ I (Fin.last (p + 1)) →
      ∀ j : Fin m, S j → A ℓ j = ∑ s, C ℓ s * A (I s.castSucc) j := by
  classical
  set P : Matrix (Fin (p + 1)) (Fin (p + 1)) R := A.submatrix (fun x => I x.castSucc) T with hP
  have hPne : P.det ≠ 0 := ne_of_gt hpos
  letI : Invertible P := P.invertibleOfIsUnitDet (Ne.isUnit hPne)
  refine ⟨fun ℓ s => ∑ b, A ℓ (T b) * (⅟P) b s, ?_⟩
  intro ℓ hℓ0 hℓ1 j hjS
  set B : Matrix (Fin (p + 1)) (Fin 1) R := Matrix.of fun a _ => A (I a.castSucc) j with hB
  set Cm : Matrix (Fin 1) (Fin (p + 1)) R := Matrix.of fun _ b => A ℓ (T b) with hCm
  set D : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ => A ℓ j with hD
  have hblock : A.submatrix (Fin.snoc (fun x => I x.castSucc) ℓ) (Fin.snoc T j)
      = (Matrix.fromBlocks P B Cm D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext a b
    refine Fin.lastCases ?_ ?_ a <;> intros <;> refine Fin.lastCases ?_ ?_ b <;> intros <;>
      simp [hP, hB, hCm, hD]
  have hdet : (A.submatrix (Fin.snoc (fun x => I x.castSucc) ℓ) (Fin.snoc T j)).det
      = P.det * (D - Cm * ⅟P * B).det := by
    rw [hblock, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks₁₁]
  have hzero := det_snoc_snoc_eq_zero hA hI hdep hT hTS hpos hℓ0 hℓ1 hjS
  rw [hzero] at hdet
  have hsc : (D - Cm * ⅟P * B).det = 0 := by
    rcases mul_eq_zero.mp hdet.symm with h | h
    · exact absurd h hPne
    · exact h
  rw [Matrix.det_fin_one] at hsc
  have hentry : A ℓ j = (Cm * ⅟P * B) 0 0 := by
    have h := sub_eq_zero.mp hsc
    simpa [hD] using h
  rw [hentry, Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [Matrix.mul_apply]
  simp [hB, hCm, Finset.sum_mul]

end Span

/-! ### A spanned family of rows has vanishing maximal minors -/

section RankZero

variable {R : Type*} [CommRing R]

/-- If each selected row is a combination of `p + 1` fixed rows, then every `(p + 2) x (p + 2)`
minor on those rows vanishes. -/
theorem det_eq_zero_of_rows_span {n m p : ℕ} (A : Matrix (Fin n) (Fin m) R)
    (K : Fin (p + 2) → Fin n) (L : Fin (p + 2) → Fin m) (V : Fin (p + 1) → Fin n)
    (C : Fin (p + 2) → Fin (p + 1) → R)
    (h : ∀ a b, A (K a) (L b) = ∑ s, C a s * A (V s) (L b)) :
    (A.submatrix K L).det = 0 := by
  have hfac : A.submatrix K L
      = (Matrix.of fun (a : Fin (p + 2)) (s : Fin (p + 1)) => C a s)
        * (Matrix.of fun (s : Fin (p + 1)) (b : Fin (p + 2)) => A (V s) (L b)) := by
    ext a b
    rw [Matrix.mul_apply]
    simpa using h a b
  rw [hfac]
  exact det_mul_eq_zero_of_inner_lt _ _

end RankZero

/-! ### The rank lemma and the vanishing-corner criterion -/

section Rank

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Solve a vanishing linear combination for its first term. -/
theorem first_eq_sum_of_sum_eq_zero {q : ℕ} (w : Fin (q + 1) → R) (hw0 : w 0 ≠ 0)
    (x : Fin (q + 1) → R) (h : ∑ a, w a * x a = 0) :
    x 0 = ∑ s : Fin q, (-(w s.succ) / w 0) * x s.succ := by
  rw [Fin.sum_univ_succ] at h
  have hsum : ∑ s : Fin q, w s.succ * x s.succ = -(w 0 * x 0) := by linear_combination h
  have hrw : ∑ s : Fin q, (-(w s.succ) / w 0) * x s.succ
      = (∑ s : Fin q, w s.succ * x s.succ) * (-(1 / w 0)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s _ => by field_simp)
  rw [hrw, hsum]
  field_simp

/-- **Proposition 1.16.**  A totally nonnegative matrix whose selected rows have their first a
combination of the others, and whose first `p + 1` selected rows carry a positive minor, has every
`(p + 2) x (p + 2)` minor vanishing, over rows between the first and the last selected row and
columns satisfying `S`. -/
theorem det_eq_zero_of_row_dep {n m p : ℕ} {A : Matrix (Fin n) (Fin m) R} (hA : TotNonnegRect A)
    {I : Fin (p + 2) → Fin n} (hI : StrictMono I) {S : Fin m → Prop}
    {c : Fin (p + 1) → R} (hdep : ∀ j, S j → A (I 0) j = ∑ s, c s * A (I s.succ) j)
    {T : Fin (p + 1) → Fin m} (hT : StrictMono T) (hTS : ∀ x, S (T x))
    (hpos : 0 < (A.submatrix (fun x => I x.castSucc) T).det)
    (K : Fin (p + 2) → Fin n) (hK0 : ∀ a, I 0 ≤ K a) (hK1 : ∀ a, K a ≤ I (Fin.last (p + 1)))
    (L : Fin (p + 2) → Fin m) (hL : ∀ b, S (L b)) :
    (A.submatrix K L).det = 0 := by
  obtain ⟨C, hC⟩ := exists_span hA hI hdep hT hTS hpos
  exact det_eq_zero_of_rows_span A K L (fun x => I x.castSucc) (fun a s => C (K a) s)
    (fun a b => hC (K a) (hK0 a) (hK1 a) (L b) (hL b))

/-- A square matrix of vanishing determinant whose trailing minor is nonsingular has its first
column a combination of the others. -/
theorem exists_first_col_dep {p : ℕ} (M : Matrix (Fin (p + 2)) (Fin (p + 2)) R)
    (hz : M.det = 0) (hplus : (M.submatrix Fin.succ Fin.succ).det ≠ 0) :
    ∃ d : Fin (p + 1) → R, ∀ a, M a 0 = ∑ s, d s * M a s.succ := by
  classical
  obtain ⟨v, hvne, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hz
  have hsum : ∀ a, ∑ b, v b * M a b = 0 := by
    intro a
    have h : (M *ᵥ v) a = 0 := congrFun hMv a
    rw [Matrix.mulVec, dotProduct] at h
    rw [← h]
    exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
  have hv0 : v 0 ≠ 0 := by
    intro h0
    apply hvne
    have hker : (M.submatrix Fin.succ Fin.succ) *ᵥ (fun s => v s.succ) = 0 := by
      funext s
      have h := hsum s.succ
      rw [Fin.sum_univ_succ, h0, zero_mul, zero_add] at h
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [← h]
      exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
    have := Matrix.eq_zero_of_mulVec_eq_zero hplus hker
    funext a
    refine Fin.cases ?_ ?_ a
    · simpa using h0
    · intro s
      have := congrFun this s
      simpa using this
  exact ⟨fun s => -(v s.succ) / v 0, fun a => first_eq_sum_of_sum_eq_zero v hv0
    (fun b => M a b) (hsum a)⟩

/-- **Proposition 1.17.**  A totally nonnegative matrix with a vanishing minor whose two bordering
minors are positive has all its `(p + 2) x (p + 2)` minors vanishing, over rows between the first
and the last selected row and columns between the first and the last selected column. -/
theorem det_eq_zero_of_corner {n m p : ℕ} {A : Matrix (Fin n) (Fin m) R} (hA : TotNonnegRect A)
    {I : Fin (p + 2) → Fin n} (hI : StrictMono I) {K : Fin (p + 2) → Fin m} (hK : StrictMono K)
    (hz : (A.submatrix I K).det = 0)
    (hminus : 0 < (A.submatrix (fun x : Fin (p + 1) => I x.castSucc)
      (fun x : Fin (p + 1) => K x.castSucc)).det)
    (hplus : 0 < (A.submatrix (fun x : Fin (p + 1) => I x.succ)
      (fun x : Fin (p + 1) => K x.succ)).det)
    {K' : Fin (p + 2) → Fin n} (hK'0 : ∀ a, I 0 ≤ K' a) (hK'1 : ∀ a, K' a ≤ I (Fin.last (p + 1)))
    {L' : Fin (p + 2) → Fin m} (hL'0 : ∀ b, K 0 ≤ L' b)
    (hL'1 : ∀ b, L' b ≤ K (Fin.last (p + 1))) :
    (A.submatrix K' L').det = 0 := by
  classical
  have hImono : StrictMono (fun x : Fin (p + 1) => I x.castSucc) := fun a b h =>
    hI (Fin.castSucc_lt_castSucc_iff.mpr h)
  have hKmono : StrictMono (fun x : Fin (p + 1) => K x.castSucc) := fun a b h =>
    hK (Fin.castSucc_lt_castSucc_iff.mpr h)
  -- the first selected column is a combination of the others along the selected rows
  obtain ⟨d, hd⟩ := exists_first_col_dep (A.submatrix I K) hz (by
    have hsub : (A.submatrix I K).submatrix Fin.succ Fin.succ
        = A.submatrix (fun x : Fin (p + 1) => I x.succ) (fun x : Fin (p + 1) => K x.succ) := rfl
    rw [hsub]
    exact ne_of_gt hplus)
  -- every column between the first and the last selected one is, along the selected rows, a
  -- combination of the first `p + 1` selected columns
  have hdepT : ∀ i : Fin n, (∃ a, i = I a) → Aᵀ (K 0) i = ∑ s, d s * Aᵀ (K s.succ) i := by
    rintro i ⟨a, rfl⟩
    simpa using hd a
  have hTS : ∀ x : Fin (p + 1), ∃ a, I x.castSucc = I a := fun x => ⟨x.castSucc, rfl⟩
  have hposT : 0 < (Aᵀ.submatrix (fun x : Fin (p + 1) => K x.castSucc)
      (fun x : Fin (p + 1) => I x.castSucc)).det := by
    have hsub : Aᵀ.submatrix (fun x : Fin (p + 1) => K x.castSucc)
          (fun x : Fin (p + 1) => I x.castSucc)
        = (A.submatrix (fun x : Fin (p + 1) => I x.castSucc)
            (fun x : Fin (p + 1) => K x.castSucc))ᵀ := rfl
    rw [hsub, Matrix.det_transpose]
    exact hminus
  obtain ⟨C, hC⟩ := exists_span hA.transpose hK hdepT hImono hTS hposT
  -- the selected rows are dependent
  obtain ⟨w, hwne, hw⟩ := exists_vecMul_eq_zero_of_inner_lt
    (Matrix.of fun (a : Fin (p + 2)) (s : Fin (p + 1)) => A (I a) (K s.castSucc))
  have hrows : ∀ j : Fin m, K 0 ≤ j → j ≤ K (Fin.last (p + 1)) → ∑ a, w a * A (I a) j = 0 := by
    intro j hj0 hj1
    have hrew : ∀ a, A (I a) j = ∑ s, C j s * A (I a) (K s.castSucc) := by
      intro a
      simpa using hC j hj0 hj1 (I a) ⟨a, rfl⟩
    calc ∑ a, w a * A (I a) j
        = ∑ a, ∑ s, C j s * (w a * A (I a) (K s.castSucc)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [hrew a, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun s _ => by ring)
      _ = ∑ s, ∑ a, C j s * (w a * A (I a) (K s.castSucc)) := Finset.sum_comm
      _ = ∑ s, C j s * ∑ a, w a * A (I a) (K s.castSucc) := by
          exact Finset.sum_congr rfl (fun s _ => (Finset.mul_sum _ _ _).symm)
      _ = 0 := by
          refine Finset.sum_eq_zero (fun s _ => ?_)
          have hws : ∑ a, w a * A (I a) (K s.castSucc) = 0 := hw s
          rw [hws, mul_zero]
  have hw0 : w 0 ≠ 0 := by
    intro h0
    apply hwne
    have hker : (fun s : Fin (p + 1) => w s.succ) ᵥ*
        (A.submatrix (fun x : Fin (p + 1) => I x.succ)
          (fun x : Fin (p + 1) => K x.succ)) = 0 := by
      funext b
      have h := hrows (K b.succ) (hK.monotone (Fin.zero_le _)) (hK.monotone (Fin.le_last _))
      rw [Fin.sum_univ_succ, h0, zero_mul, zero_add] at h
      simp only [Pi.zero_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply]
      exact h
    have hz' := Matrix.eq_zero_of_vecMul_eq_zero (ne_of_gt hplus) hker
    funext a
    refine Fin.cases ?_ ?_ a
    · simpa using h0
    · intro s
      have := congrFun hz' s
      simpa using this
  have hdep2 : ∀ j : Fin m, (K 0 ≤ j ∧ j ≤ K (Fin.last (p + 1))) →
      A (I 0) j = ∑ s : Fin (p + 1), (-(w s.succ) / w 0) * A (I s.succ) j := by
    rintro j ⟨hj0, hj1⟩
    exact first_eq_sum_of_sum_eq_zero w hw0 (fun a => A (I a) j) (hrows j hj0 hj1)
  exact det_eq_zero_of_row_dep hA hI hdep2 hKmono
    (fun x => ⟨hK.monotone (Fin.zero_le _), hK.monotone (Fin.le_last _)⟩) hminus
    K' hK'0 hK'1 L' (fun b => ⟨hL'0 b, hL'1 b⟩)

end Rank

end EdreiRecon
