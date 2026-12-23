/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/MixedIdempotents.lean (neutral strip)
import SkewRestorationClock.Domino.SkewLaw
import SkewRestorationClock.Domino.Columns

/-!
# The mixed identity on the coordinate idempotents, to order `s²`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals»): "For two coordinate idempotents as inputs the error in
`eq:mixed` is `O(s²)`, since the two inverse transforms lose at most `2p - 2` orders."

`mixErr D B x y` is the defect of the mixed identity for matrices `D`, `B` over the Laurent series
field on the vectors `x`, `y` (the coordinatewise product ring).  It is symmetric and bilinear.  If
`mixErr D B (F e_a) (F e_b)` has order at least `2p` for the evaluation vectors `F e_a` of the
monomials `z^a`, then on the idempotents `e_j`, `e_k` (whose expansions in the vectors `F e_a` have
coefficients `(F⁻¹)_{aj}` of order at least `1 - p`) the defect has order at least `2`
(`mixErr_idempotent`), and the column identity holds to order `2` (`columns_identity_ord`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix

variable {K' : Type*} [Field K'] {p : ℕ}

/-- The defect of `eq:mixed` for matrices `D`, `B` on vectors `x`, `y`. -/
def mixErr {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (D B : Matrix ι ι R) (x y : ι → R) :
    ι → R :=
  ((D *ᵥ x) * (B *ᵥ y) + (D *ᵥ y) * (B *ᵥ x)) -
    (D *ᵥ (x * (B *ᵥ y) + y * (B *ᵥ x)) + B *ᵥ (x * (D *ᵥ y) + y * (D *ᵥ x)))

section Bilinear

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (D B : Matrix ι ι R)

theorem mixErr_comm (x y : ι → R) : mixErr D B x y = mixErr D B y x := by
  unfold mixErr
  rw [add_comm (y * (B *ᵥ x)) (x * (B *ᵥ y)), add_comm (y * (D *ᵥ x)) (x * (D *ᵥ y)),
    add_comm ((D *ᵥ y) * (B *ᵥ x)) ((D *ᵥ x) * (B *ᵥ y))]

theorem mixErr_add_left (x x' y : ι → R) :
    mixErr D B (x + x') y = mixErr D B x y + mixErr D B x' y := by
  unfold mixErr
  ext i
  simp only [Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, add_mul, mul_add]
  ring

theorem mixErr_smul_left (c : R) (x y : ι → R) :
    mixErr D B (c • x) y = c • mixErr D B x y := by
  unfold mixErr
  simp only [Matrix.mulVec_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_sub]

end Bilinear

section Idempotent

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (D B : Matrix ι ι R)

omit [DecidableEq ι] in
theorem mixErr_zero_left (y : ι → R) : mixErr D B 0 y = 0 := by
  have := mixErr_smul_left D B (0 : R) 0 y
  simpa using this

omit [DecidableEq ι] in
theorem mixErr_sum_left {α : Type*} (s : Finset α) (f : α → ι → R) (y : ι → R) :
    mixErr D B (∑ a ∈ s, f a) y = ∑ a ∈ s, mixErr D B (f a) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mixErr_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mixErr_add_left, ih]

omit [DecidableEq ι] in
theorem mixErr_sum_right {α : Type*} (s : Finset α) (x : ι → R) (f : α → ι → R) :
    mixErr D B x (∑ a ∈ s, f a) = ∑ a ∈ s, mixErr D B x (f a) := by
  rw [mixErr_comm, mixErr_sum_left]
  exact Finset.sum_congr rfl fun a _ => mixErr_comm D B _ _

/-- The defect on two coordinate idempotents is the column defect. -/
theorem mixErr_single (j k i : ι) :
    mixErr D B (Pi.single j 1) (Pi.single k 1) i =
      D i j * B i k + D i k * B i j -
        (D i j * B j k + D i k * B k j + B i j * D j k + B i k * D k j) := by
  have e1 : (B *ᵥ (Pi.single k (1 : R) : ι → R)) j = B j k := by simp [mulVec_single']
  have e2 : (B *ᵥ (Pi.single j (1 : R) : ι → R)) k = B k j := by simp [mulVec_single']
  have e3 : (D *ᵥ (Pi.single k (1 : R) : ι → R)) j = D j k := by simp [mulVec_single']
  have e4 : (D *ᵥ (Pi.single j (1 : R) : ι → R)) k = D k j := by simp [mulVec_single']
  unfold mixErr
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rw [single_one_mul, single_one_mul, e1, e2, single_one_mul, single_one_mul, e3, e4]
  simp only [mulVec_add, Pi.add_apply]
  rw [mulVec_single', mulVec_single', mulVec_single', mulVec_single']
  simp only [mulVec_single']
  ring

end Idempotent

section Laurent

variable {K : Type*} [Field K] [Algebra K K']

theorem ordGe_sum {F : Type*} [Field F] {α : Type*} (s : Finset α) (f : α → LaurentSeries F)
    {n : ℤ} (h : ∀ a ∈ s, OrdGe n (f a)) : OrdGe n (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OrdGe.zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem ordGe_inv_sL_pow (a : ℕ) : OrdGe (-(a : ℤ)) (((sL K') ^ a)⁻¹) := by
  rw [inv_sL_pow]
  intro e he
  rw [HahnSeries.coeff_single_of_ne (ne_of_lt he)]

/-- The entries of the inverse Fourier matrix have order at least `1 - p`. -/
theorem ordGe_fourierInv (ζ : K') (a j : Fin p) :
    OrdGe (1 - (p : ℤ)) (fourierInv p (HahnSeries.C ζ : LaurentSeries K') (sL K') a j) := by
  have h1 := ordGe_inv_sL_pow (K' := K') a
  have h2 : OrdGe 0 (((HahnSeries.C ζ : LaurentSeries K') ^ ((j : ℕ) * a))⁻¹) := by
    rw [← map_pow, ← map_inv₀]; exact ordGe_C _
  have h3 : OrdGe 0 ((p : LaurentSeries K')⁻¹) := by
    rw [natCast_laurent, ← map_inv₀]; exact ordGe_C _
  have := (h1.mul h2).mul h3
  simp only [fourierInv, Matrix.of_apply]
  refine this.mono ?_
  have := a.2
  omega

/-- The evaluation vector of the monomial `z^a`. -/
noncomputable def evec (p : ℕ) (ζ : K') (a : Fin p) : Fin p → LaurentSeries K' :=
  fourier p (HahnSeries.C ζ : LaurentSeries K') (sL K') *ᵥ Pi.single a 1

/-- The idempotent `e_j` is a combination of the evaluation vectors of the monomials, with the
entries of the inverse Fourier matrix as coefficients. -/
theorem single_eq_sum_evec (hp : 0 < p) {ζ : K'} (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0)
    (j : Fin p) :
    (Pi.single j 1 : Fin p → LaurentSeries K') =
      ∑ a : Fin p, fourierInv p (HahnSeries.C ζ : LaurentSeries K') (sL K') a j • evec p ζ a := by
  have hF := fourier_mul_fourierInv (isPrimitiveRoot_C hζ) hp (natCast_laurent_ne_zero hpK)
    (sL_ne_zero (K' := K'))
  have h1 : (Pi.single j 1 : Fin p → LaurentSeries K') =
      fourier p (HahnSeries.C ζ : LaurentSeries K') (sL K') *ᵥ
        (fourierInv p (HahnSeries.C ζ : LaurentSeries K') (sL K') *ᵥ Pi.single j 1) := by
    rw [Matrix.mulVec_mulVec, hF, Matrix.one_mulVec]
  have hv : (fourierInv p (HahnSeries.C ζ : LaurentSeries K') (sL K')).col j =
      ∑ a : Fin p, fourierInv p (HahnSeries.C ζ : LaurentSeries K') (sL K') a j •
        (Pi.single a 1 : Fin p → LaurentSeries K') := by
    funext i
    simp [Matrix.col_apply, Finset.sum_apply, Pi.single_apply]
  rw [h1, Matrix.mulVec_single_one, hv, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, evec]

/-- **The mixed defect on two coordinate idempotents has order at least `2`**, given order at least
`2p` on every pair of monomial evaluation vectors. -/
theorem mixErr_idempotent (hp : 0 < p) {ζ : K'} (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0)
    (D B : Matrix (Fin p) (Fin p) (LaurentSeries K'))
    (hE : ∀ a b i, OrdGe (2 * (p : ℤ)) (mixErr D B (evec p ζ a) (evec p ζ b) i))
    (j k i : Fin p) :
    OrdGe 2 (mixErr D B (Pi.single j 1) (Pi.single k 1) i) := by
  rw [single_eq_sum_evec hp hζ hpK j, single_eq_sum_evec hp hζ hpK k, mixErr_sum_left]
  simp only [mixErr_sum_right, Finset.sum_apply]
  refine ordGe_sum _ _ fun a _ => ordGe_sum _ _ fun b _ => ?_
  rw [mixErr_smul_left, mixErr_comm D B (evec p ζ a), mixErr_smul_left,
    mixErr_comm D B (evec p ζ b)]
  simp only [Pi.smul_apply, smul_eq_mul]
  have := (ordGe_fourierInv ζ a j).mul ((ordGe_fourierInv ζ b k).mul (hE a b i))
  refine this.mono ?_
  omega

/-- **`eq:columns` to order `2`.** -/
theorem columns_identity_ord (hp : 0 < p) {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) (D B : Matrix (Fin p) (Fin p) (LaurentSeries K'))
    (hE : ∀ a b i, OrdGe (2 * (p : ℤ)) (mixErr D B (evec p ζ a) (evec p ζ b) i))
    (i j k : Fin p) :
    OrdGe 2 (D i j * B i k + D i k * B i j -
      (D i j * B j k + D i k * B k j + B i j * D j k + B i k * D k j)) := by
  rw [← mixErr_single]
  exact mixErr_idempotent hp hζ hpK D B hE j k i

/-- **`eq:disjoint`.**  The repeated-input column identity, with diagonal entries of order at
least `p + 1` and all entries of order at least `1 - p`, gives `d_{ij} b_{ij} = O(s²)`. -/
theorem disjoint_ord (h2 : (2 : K') ≠ 0) (D B : Matrix (Fin p) (Fin p) (LaurentSeries K'))
    (i j : Fin p) (hD : OrdGe (1 - (p : ℤ)) (D i j)) (hB : OrdGe (1 - (p : ℤ)) (B i j))
    (hDd : OrdGe ((p : ℤ) + 1) (D j j)) (hBd : OrdGe ((p : ℤ) + 1) (B j j))
    (hcol : OrdGe 2 (D i j * B i j + D i j * B i j -
      (D i j * B j j + D i j * B j j + B i j * D j j + B i j * D j j))) :
    OrdGe 2 (D i j * B i j) := by
  refine OrdGe.of_mul_C h2 ?_
  have e : (HahnSeries.C (2 : K') : LaurentSeries K') * (D i j * B i j) =
      (D i j * B i j + D i j * B i j -
        (D i j * B j j + D i j * B j j + B i j * D j j + B i j * D j j)) +
      (HahnSeries.C (2 : K') * (D i j * B j j) + HahnSeries.C (2 : K') * (B i j * D j j)) := by
    rw [show (HahnSeries.C (2 : K') : LaurentSeries K') = 2 from
      map_ofNat (HahnSeries.C (Γ := ℤ) (R := K')) 2]
    ring
  rw [e]
  have t1 : OrdGe 2 (HahnSeries.C (2 : K') * (D i j * B j j)) := by
    have := (ordGe_C (2 : K')).mul (hD.mul hBd)
    exact this.mono (by omega)
  have t2 : OrdGe 2 (HahnSeries.C (2 : K') * (B i j * D j j)) := by
    have := (ordGe_C (2 : K')).mul (hB.mul hDd)
    exact this.mono (by omega)
  exact hcol.add (t1.add t2)

end Laurent

end SkewRestorationClock.Domino
