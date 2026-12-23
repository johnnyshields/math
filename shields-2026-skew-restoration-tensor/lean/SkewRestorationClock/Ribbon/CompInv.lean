/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/CompInv.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.WeakSquare
import SkewRestorationClock.Ribbon.CutsToEdge

/-!
# Components of a padded inverse and of the projection

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "All cuts are lower block triangular for these operators.
At a positive component's extreme upper entry `(a, b)` the value is `1/χ_C` for the whole `C`...;
the lower unit triangular multipliers preserve that entry.  A nonzero entry of reach `b - a > 0`
requires a single component containing `[a, b]`."

A component function `b` on the selected columns `C` of a padded inverse `L` of `M_H`, with the
pairing `e : C ≃ I` of columns with rows, satisfies the cut condition when every row of an earlier
component precedes every column of a later one.

* `L_eq_zero_of_lt`: then `L c (e c') = 0` whenever the component of `c` is earlier than that of
  `c'`.
* `L_upper_same_comp`: a nonzero entry `L x (e c')` above the diagonal has `x` and `c'` in the same
  component.
* `proj_entry_exists`: a nonzero upper entry of `P = M_{1/U} L M_V` of reach `> 0` comes from a
  nonzero entry `L x y` with `x ≤ a < b ≤ y`.
* `proj_entry_extreme`: at the extreme entry the multipliers contribute the factor one.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators

section Inverse

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- **The padded inverse is lower block triangular.** -/
theorem L_eq_zero_of_lt (hL : IsPaddedInverse (mulMat m H) L C I) (e : C ≃ I) (b : C → ℕ)
    (hcut : ∀ c c', b c < b c' → ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1))) :
    ∀ c c', b c < b c' → L c (e c') = 0 := by
  have hz : ∀ c c', b c < b c' → squareOf (mulMat m H) e c c' = 0 := by
    intro c c' hb
    have := hcut c c' hb
    simp only [squareOf, Matrix.of_apply, mulMat_apply]
    simp only [show ¬ ((c' : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ) by omega, ↓reduceIte]
  have hinv : (squareOf (mulMat m H) e)⁻¹ = squareInv L e :=
    Matrix.inv_eq_left_inv (hL.squareInv_mul e)
  have := inv_lower_blocks _ b hz (det_square_ne_zero hL e)
  intro c c' hb
  have h := this c c' hb
  rw [hinv] at h
  simpa [squareInv] using h

/-- A nonzero entry of `L` above the diagonal lies inside one component. -/
theorem L_upper_same_comp (hL : IsPaddedInverse (mulMat m H) L C I) (e : C ≃ I) (b : C → ℕ)
    (hcut : ∀ c c', b c < b c' → ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)))
    (x c' : C) (hxy : ((x : Fin (m + 1)) : ℕ) < ((e c' : Fin (m + 1)) : ℕ))
    (hne : L x (e c') ≠ 0) : b x = b c' := by
  by_contra hb
  rcases lt_or_gt_of_ne hb with h | h
  · exact hne (L_eq_zero_of_lt hL e b hcut x c' h)
  · have := hcut c' x h
    omega

end Inverse

section Projection

variable {K : Type*} [Field K] {n : ℕ}

/-- A nonzero entry of `A L B` (`A`, `B` lower triangular) above the diagonal comes from a nonzero
entry of `L` with `x ≤ a` and `b ≤ y`. -/
theorem proj_entry_exists (A L B : Matrix (Fin n) (Fin n) K)
    (hA : ∀ a x : Fin n, a < x → A a x = 0) (hB : ∀ y b : Fin n, y < b → B y b = 0)
    (a b : Fin n) (h : (A * L * B) a b ≠ 0) :
    ∃ x y : Fin n, x ≤ a ∧ b ≤ y ∧ L x y ≠ 0 := by
  by_contra hno
  push Not at hno
  apply h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ≤ a
  · by_cases hy : b ≤ y
    · rw [hno x y hx hy, mul_zero, zero_mul]
    · rw [hB y b (not_le.mp hy), mul_zero]
  · rw [hA a x (not_le.mp hx), zero_mul, zero_mul]

/-- At the extreme entry the multipliers contribute their diagonal. -/
theorem proj_entry_extreme (A L B : Matrix (Fin n) (Fin n) K)
    (hA : ∀ a x : Fin n, a < x → A a x = 0) (hB : ∀ y b : Fin n, y < b → B y b = 0)
    (a₀ b₀ : Fin n) (hext : ∀ x y : Fin n, x ≤ a₀ → b₀ ≤ y → L x y ≠ 0 → x = a₀ ∧ y = b₀) :
    (A * L * B) a₀ b₀ = A a₀ a₀ * L a₀ b₀ * B b₀ b₀ := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single b₀]
  · rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_eq_single a₀]
    · intro x _ hx
      by_cases hxa : x ≤ a₀
      · have : L x b₀ = 0 := by
          by_contra hne
          exact hx (hext x b₀ hxa le_rfl hne).1
        rw [this, mul_zero, zero_mul]
      · rw [hA a₀ x (not_le.mp hxa), zero_mul, zero_mul]
    · simp
  · intro y _ hy
    by_cases hyb : b₀ ≤ y
    · rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxa : x ≤ a₀
      · have : L x y = 0 := by
          by_contra hne
          exact hy (hext x y hxa hyb hne).2
        rw [this, mul_zero, zero_mul]
      · rw [hA a₀ x (not_le.mp hxa), zero_mul, zero_mul]
    · rw [hB y b₀ (not_le.mp hyb), mul_zero]
  · simp

end Projection

section Board

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

theorem mulMat_lower (g : K⟦X⟧) (a x : Fin (m + 1)) (h : a < x) : mulMat m g a x = 0 := by
  have : ¬ ((x : Fin (m + 1)) : ℕ) ≤ (a : ℕ) := by
    have := Fin.lt_def.mp h
    omega
  simp [mulMat_apply, this]

theorem mulMat_diag (g : K⟦X⟧) (a : Fin (m + 1)) : mulMat m g a a = constantCoeff g := by
  simp [mulMat_apply, coeff_zero_eq_constantCoeff_apply]

/-- **A nonzero upper entry of `P` of positive reach lies inside one component.**  If
`P[a, b] ≠ 0` with `a < b`, there are columns `c`, `c'` of one component with `c ≤ a` and
`b ≤ e c'`: the component contains `[a, b]`. -/
theorem proj_upper_comp (hL : IsPaddedInverse (mulMat m H) L C I) (e : C ≃ I) (b : C → ℕ)
    (hcut : ∀ c c', b c < b c' → ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)))
    (a b' : Fin (m + 1)) (hab : a < b') (h : projOp m L H a b' ≠ 0) :
    ∃ c c' : C, b c = b c' ∧ ((c : Fin (m + 1)) : ℕ) ≤ (a : ℕ) ∧
      (b' : ℕ) ≤ ((e c' : Fin (m + 1)) : ℕ) := by
  obtain ⟨x, y, hxa, hby, hne⟩ := proj_entry_exists _ _ _ (fun a x => mulMat_lower _ a x)
    (fun y b => mulMat_lower _ y b) a b' h
  have hxC : x ∈ C := by
    by_contra hx; exact hne (hL.row_eq_zero x hx y)
  have hyI : y ∈ I := by
    by_contra hy; exact hne (hL.col_eq_zero x y hy)
  refine ⟨⟨x, hxC⟩, e.symm ⟨y, hyI⟩, ?_, hxa, by simpa using hby⟩
  have hxy : ((⟨x, hxC⟩ : C) : Fin (m + 1)) < y := lt_of_le_of_lt hxa (lt_of_lt_of_le hab hby)
  refine L_upper_same_comp hL e b hcut ⟨x, hxC⟩ (e.symm ⟨y, hyI⟩) ?_ ?_
  · simpa using hxy
  · simpa using hne

/-- **The extreme entry of a component is the entry of `L`.**  Let `c₀` be the first column and
`e c₁` the last row of a component.  Then `P[c₀, e c₁] = L[c₀, e c₁]`: the lower unit triangular
multipliers `M_{1/U}`, `M_V` preserve it. -/
theorem proj_extreme_eq (hL : IsPaddedInverse (mulMat m H) L C I) (e : C ≃ I) (b : C → ℕ)
    (hcut : ∀ c c', b c < b c' → ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)))
    (h0 : 0 ∉ C) (hH0 : constantCoeff H = 1) (c₀ c₁ : C) (hk : b c₀ = b c₁)
    (hmin : ∀ c : C, b c = b c₀ → ((c₀ : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1)))
    (hmax : ∀ c : C, b c = b c₀ → ((e c : Fin (m + 1)) : ℕ) ≤ ((e c₁ : Fin (m + 1)) : ℕ))
    (hab : ((c₀ : Fin (m + 1)) : ℕ) ≤ ((e c₁ : Fin (m + 1)) : ℕ)) :
    projOp m L H c₀ (e c₁) = L c₀ (e c₁) := by
  have hU : constantCoeff (unitU m L H) = 1 := constantCoeff_unitU L H (hL.row_eq_zero 0 h0)
  rw [projOp_eq]
  refine (proj_entry_extreme (mulMat m (unitU m L H)⁻¹) L (mulMat m (valueV m L H))
    (fun a x => mulMat_lower _ a x) (fun y b => mulMat_lower _ y b) c₀ (e c₁) ?_).trans ?_
  swap
  · rw [mulMat_diag, mulMat_diag]
    simp [valueV, hU, hH0]
  · intro x y hx hy hne
    have hxC : x ∈ C := by
      by_contra hx'; exact hne (hL.row_eq_zero x hx' y)
    have hyI : y ∈ I := by
      by_contra hy'; exact hne (hL.col_eq_zero x y hy')
    set cx : C := ⟨x, hxC⟩
    set cy : C := e.symm ⟨y, hyI⟩ with hcy
    have hyv : ((e cy : Fin (m + 1)) : ℕ) = (y : ℕ) := by simp [hcy]
    have hxv : ((cx : Fin (m + 1)) : ℕ) = (x : ℕ) := rfl
    by_cases hlt : (x : ℕ) < (y : ℕ)
    · have hsame : b cx = b cy := by
        refine L_upper_same_comp hL e b hcut cx cy (by omega) ?_
        simpa [hcy] using hne
      have hkx : b cx = b c₀ := by
        by_contra hne2
        rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · have := hcut cy c₀ (by omega)
          omega
        · have := hcut c₁ cx (by omega)
          omega
      have h1 := hmin cx hkx
      have h2 := hmax cy (by rw [← hsame]; exact hkx)
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

end Board

end SkewRestorationClock.Ribbon
