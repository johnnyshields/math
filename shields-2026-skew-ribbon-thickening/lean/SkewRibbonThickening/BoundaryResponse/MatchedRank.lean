/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.BoundaryResponse
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import SkewRibbonThickening.BoundaryRealization

/-!
# Matched end components

The two Cramer numerators of the facing reads agree at explicit period
variable zero, before the residue at index zero is specialized.
-/

open scoped BigOperators Matrix

namespace SkewRibbonThickening.BoundaryResponse

open BoundaryBoard Matrix

variable {r s m : ℕ} {B : Period (r + 1)}

/-- The two copies of the outside head are listed in the same outside-to-inside
order.  No symmetry or connectivity is required of the intervening cuts. -/
structure FacingHeads (B : Period (r + 1)) (s m : ℕ) where
  cuts : Fin (s + 1) ⊕ (Fin m ⊕ Fin (s + 1)) ≃ Fin (r + 1)
  first : cuts (.inl 0) = 0
  last : cuts (.inr (.inr 0)) = Fin.last r
  mirror : ∀ i, B.cut (cuts (.inl i)) + B.cut (cuts (.inr (.inr i))) = B.d
  leftGap : ∀ i j, B.cut (cuts (.inl i)) + B.a < B.cut (cuts (.inr j))
  rightGap : ∀ i j, B.cut (cuts (.inr (.inl i))) + B.a < B.cut (cuts (.inr (.inr j)))

namespace FacingHeads

variable (F : FacingHeads B s m)

abbrev left (i : Fin (s + 1)) := F.cuts (.inl i)
abbrev middle (i : Fin m) := F.cuts (.inr (.inl i))
abbrev right (i : Fin (s + 1)) := F.cuts (.inr (.inr i))

section Ring

variable {R : Type*} [CommRing R]

private theorem det_split {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (M : Matrix γ γ R) (e : α ⊕ β ≃ γ) (hz : ∀ i j, M (e (.inl i)) (e (.inr j)) = 0) :
    M.det = (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det *
      (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det := by
  have he : M.submatrix e e = fromBlocks (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) 0
      (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)) (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) := by
    ext (i | i) (j | j) <;> first | rfl | exact hz _ _
  rw [← det_submatrix_equiv_self e M, he, det_fromBlocks_zero₁₂]

private theorem det_three (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (h₁ : ∀ i j, M (F.left i) (F.cuts (.inr j)) = 0)
    (h₂ : ∀ i j, M (F.middle i) (F.right j) = 0) :
    M.det = (M.submatrix F.left F.left).det *
      ((M.submatrix F.middle F.middle).det * (M.submatrix F.right F.right).det) := by
  rw [det_split M F.cuts h₁]
  exact congrArg (_ * ·) (det_split (M.submatrix (F.cuts ∘ Sum.inr) (F.cuts ∘ Sum.inr))
    (Equiv.refl _) h₂)

/-- Replacing the first column or the last row gives the same determinant if
the end diagonal blocks are transposes and the outside forcings agree there.
This is a polynomial identity, valid even for singular specializations. -/
theorem cramer_cancel (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (b c : Fin (r + 1) → R)
    (h₁ : ∀ i j, M (F.left i) (F.cuts (.inr j)) = 0)
    (h₂ : ∀ i j, M (F.middle i) (F.right j) = 0)
    (ht : ∀ i j, M (F.right i) (F.right j) = M (F.left j) (F.left i))
    (hf : ∀ i, c (F.right i) = b (F.left i)) :
    (M.updateRow (Fin.last r) c).det = (M.updateCol 0 b).det := by
  classical
  rw [← F.last, ← F.first]
  let U := M.updateRow (F.right 0) c
  let V := M.updateCol (F.left 0) b
  have hU : U.det = (M.submatrix F.left F.left).det *
      ((M.submatrix F.middle F.middle).det *
        ((M.submatrix F.right F.right).updateRow 0 (c ∘ F.right)).det) := by
    rw [F.det_three U]
    · apply congrArg₂ (· * ·)
      · apply congrArg Matrix.det
        ext i j
        simp [U, left, right, Matrix.updateRow_apply]
      · apply congrArg₂ (· * ·) <;> apply congrArg Matrix.det <;> ext i j <;>
          simp [U, middle, right, Matrix.updateRow_apply]
    · intro i j
      simpa [U, left, right, Matrix.updateRow_apply] using h₁ i j
    · intro i j
      simpa [U, middle, right, Matrix.updateRow_apply] using h₂ i j
  have hV : V.det = ((M.submatrix F.left F.left).updateCol 0 (b ∘ F.left)).det *
      ((M.submatrix F.middle F.middle).det * (M.submatrix F.right F.right).det) := by
    rw [F.det_three V]
    · apply congrArg₂ (· * ·)
      · apply congrArg Matrix.det
        ext i j
        simp [V, left, Matrix.updateCol_apply]
      · apply congrArg₂ (· * ·) <;> apply congrArg Matrix.det <;> ext i j <;>
          simp [V, left, middle, right]
    · intro i j
      simpa [V, left, Matrix.updateCol_apply] using h₁ i j
    · intro i j
      simpa [V, left, right, Matrix.updateCol_apply] using h₂ i j
  have hT : M.submatrix F.right F.right = (M.submatrix F.left F.left)ᵀ := Matrix.ext ht
  have hb : c ∘ F.right = b ∘ F.left := funext hf
  change U.det = V.det
  rw [hU, hV, hT, hb, Matrix.updateRow_transpose, det_transpose, det_transpose]
  ring

include F in
/-- The zero block pattern and the two reflected blocks hold for every signed
alphabet vanishing at negative indices, without requiring its value at zero to be one. -/
theorem raw_cramer_cancel (h : ℤ → R) (hh : ∀ j < 0, h j = 0) (n : ℤ) :
    ((G B h 0).updateRow (Fin.last r) (C B h (n + 1))).det =
      ((G B h 0).updateCol 0 (A B h n)).det := by
  apply F.cramer_cancel
  · intro i j
    apply hh
    have hg : B.cut (F.left i) + B.a < B.cut (F.cuts (.inr j)) := F.leftGap i j
    change 0 * (B.d : ℤ) + B.a + B.cut (F.left i) - B.cut (F.cuts (.inr j)) < 0
    omega
  · intro i j
    apply hh
    have hgap : B.cut (F.middle i) + B.a < B.cut (F.right j) := F.rightGap i j
    change 0 * (B.d : ℤ) + B.a + B.cut (F.middle i) - B.cut (F.right j) < 0
    omega
  · intro i j
    have hi : B.cut (F.left i) + B.cut (F.right i) = B.d := F.mirror i
    have hj : B.cut (F.left j) + B.cut (F.right j) = B.d := F.mirror j
    change h (0 * (B.d : ℤ) + B.a + B.cut (F.right i) - B.cut (F.right j)) =
      h (0 * (B.d : ℤ) + B.a + B.cut (F.left j) - B.cut (F.left i))
    congr 1; omega
  · intro i
    have hi : B.cut (F.left i) + B.cut (F.right i) = B.d := F.mirror i
    change h ((n + 1) * B.d + B.a - B.cut (F.right i)) =
      h (n * B.d + B.a + B.cut (F.left i))
    rw [add_mul, one_mul]
    congr 1; omega

end Ring

include F in
/-- The actual inverse row and column cancel in all direct terms, including
the constant and the two direct contributions to `eq:W-one`. -/
theorem direct_cancel {K : Type*} [Field K] (h : ℤ → K) (hh : ∀ j < 0, h j = 0)
    (hd : (G B h 0).det ≠ 0) (n : ℤ) :
    (C B h (n + 1) ᵥ* (G B h 0)⁻¹) (Fin.last r) = ((G B h 0)⁻¹ *ᵥ A B h n) 0 := by
  have hu := isUnit_iff_ne_zero.mpr hd
  apply mul_left_cancel₀ hd
  calc
    _ = (((G B h 0)ᵀ).cramer (C B h (n + 1))) (Fin.last r) :=
      congrFun ((G B h 0).det_smul_inv_vecMul_eq_cramer_transpose _ hu) _
    _ = ((G B h 0).cramer (A B h n)) 0 := by
      rw [Matrix.cramer_transpose_apply, Matrix.cramer_apply, F.raw_cramer_cancel h hh n]
    _ = _ := (congrFun ((G B h 0).det_smul_inv_mulVec_eq_cramer _ hu) _).symm

include F in
/-- In the native field the direct terms of the first difference cancel.
The remaining expression is the signed double inverse contraction. -/
theorem W_one (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d) :
    stream B completeFrac true false 1 - stream B completeFrac false true 1 =
      (((G B completeFrac 0)⁻¹ * G B completeFrac 1 * (G B completeFrac 0)⁻¹) *ᵥ
        A B completeFrac 0) 0 -
      (C B completeFrac 1 ᵥ* ((G B completeFrac 0)⁻¹ * G B completeFrac 1 *
        (G B completeFrac 0)⁻¹)) (Fin.last r) := by
  have hh := fun (j : ℤ) (hj : j < 0) => completeFrac_of_neg hj
  rw [W_one_exact, C_zero hb hh completeFrac_zero, A_neg_one hb hh completeFrac_zero,
    ite_eq_left he]
  rw [single_dotProduct, one_mul, single_dotProduct, one_mul]
  simp only [dotProduct_mulVec, dotProduct_single_one]
  have hx := F.direct_cancel completeFrac hh (G_zero_det_ne_zero hb) 1
  norm_num only [Int.reduceAdd] at hx
  rw [hx, sub_self, zero_add]

end FacingHeads

section Residues

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Read a residue strictly within the chosen period. In particular the index
`d` is discarded in both forcings, whereas the zero residue is not discarded. -/
def residueAt {d : ℕ} (y : Fin d → R) (i : ℤ) : R :=
  if hi : 0 ≤ i ∧ i < d then y ⟨i.toNat, by omega⟩ else 0

/-- The full repeated block in explicit period and residue coordinates. -/
def residueMatrix (B : Period (r + 1)) (z : R) (y : Fin B.d → R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R := Matrix.of fun i j =>
  let u := (B.a : ℤ) + B.cut i - B.cut j
  if u < 0 then z * residueAt y (u + B.d) else residueAt y u

/-- Reduced numerator after canceling the common degree-shifted endpoint entry. -/
noncomputable def matchedNumerator (B : Period (r + 1)) (z : R) (y : Fin B.d → R) : R :=
  let M := residueMatrix B z y
  (M.updateRow (Fin.last r) (fun j => residueAt y ((B.d : ℤ) + B.a - B.cut j))).det -
    (M.updateCol 0 (fun i => residueAt y ((B.a : ℤ) + B.cut i))).det

theorem FacingHeads.numerator_zero (F : FacingHeads B s m) (y : Fin B.d → R) :
    matchedNumerator B 0 y = 0 := by
  let h := residueAt y
  have hh (j : ℤ) (hj : j < 0) : h j = 0 := by simp [h, residueAt, not_le.mpr hj]
  have hg : residueMatrix B 0 y = G B h 0 := by
    ext i j
    simp only [residueMatrix, G, Matrix.of_apply, zero_mul, zero_add]
    split <;> rename_i hi
    · exact (hh _ hi).symm
    · rfl
  unfold matchedNumerator
  rw [hg, sub_eq_zero]
  have hx := F.raw_cramer_cancel h hh 0
  change ((G B h 0).updateRow _ (fun j => h ((0 + 1) * B.d + B.a - B.cut j))).det =
    ((G B h 0).updateCol _ (fun i => h (0 * B.d + B.a + B.cut i))).det at hx
  simpa only [zero_add, zero_mul, one_mul] using hx

private theorem map_residueAt (f : R →+* S) {d : ℕ} (y : Fin d → R) (i : ℤ) :
    f (residueAt y i) = residueAt (f ∘ y) i := by
  unfold residueAt
  split <;> simp

private theorem map_residueMatrix (f : R →+* S) (B : Period (r + 1)) (z : R) (y : Fin B.d → R) :
    f.mapMatrix (residueMatrix B z y) = residueMatrix B (f z) (f ∘ y) := by
  ext i j
  change f (if _ then _ else _) = if _ then _ else _
  split <;> simp_all only [map_mul, map_residueAt]

private theorem map_matchedNumerator (f : R →+* S) (B : Period (r + 1)) (z : R)
    (y : Fin B.d → R) : f (matchedNumerator B z y) = matchedNumerator B (f z) (f ∘ y) := by
  unfold matchedNumerator
  rw [map_sub, f.map_det, f.map_det]
  apply congrArg₂ (· - ·) <;> apply congrArg Matrix.det <;> ext i j
  · change f ((residueMatrix B z y).updateRow _ _ i j) = _
    simp only [Matrix.updateRow_apply]
    split
    · exact map_residueAt _ _ _
    exact congrFun (congrFun (map_residueMatrix f B z y) i) j
  · change f ((residueMatrix B z y).updateCol _ _ i j) = _
    simp only [Matrix.updateCol_apply]
    split
    · exact map_residueAt _ _ _
    exact congrFun (congrFun (map_residueMatrix f B z y) i) j

end Residues

section Formal

open MvPolynomial

variable (K : Type*) [Field K]

/-- `none` is the explicit period variable; `some 0` remains a separate indeterminate. -/
noncomputable def formalNumerator (B : Period (r + 1)) : MvPolynomial (Option (Fin B.d)) K :=
  matchedNumerator B (X none) (fun i => X (some i))

/-- The common denominator of the two Cramer ratios. -/
noncomputable def formalDenominator (B : Period (r + 1)) : MvPolynomial (Option (Fin B.d)) K :=
  (residueMatrix B (X none) (fun i => X (some i))).det

private theorem variable_dvd_difference {ι : Type*} [DecidableEq ι]
    (p : MvPolynomial ι K) (i : ι) :
    X i ∣ p - aeval (Function.update X i (0 : MvPolynomial ι K)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    by_cases h : j = i
    · subst j
      simp
    · rw [Function.update_of_ne h, ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

/-- The unfixed-zero-residue cancellation extracts an actual polynomial factor
of the explicit period variable from the tied numerator. -/
theorem FacingHeads.dvd_formalNumerator (F : FacingHeads B s m) :
    X none ∣ formalNumerator K B := by
  let f : MvPolynomial (Option (Fin B.d)) K →ₐ[K] MvPolynomial (Option (Fin B.d)) K :=
    aeval (Function.update X none 0)
  have hz : f (formalNumerator K B) = 0 := by
    change f.toRingHom (formalNumerator K B) = 0
    rw [formalNumerator, map_matchedNumerator]
    change matchedNumerator B (f (X none)) _ = 0
    rw [show f (X none) = 0 by simp [f]]
    exact F.numerator_zero _
  have h := variable_dvd_difference K (formalNumerator K B) none
  change X none ∣ formalNumerator K B - f (formalNumerator K B) at h
  simpa only [hz, sub_zero] using h

end Formal

section NativeSeries

open PowerSeries

variable {K : Type*} [Field K]

/-- The full tuple for polynomial substitution. The explicit variable has
constant term zero and never changes between two readings. -/
noncomputable def periodTuple (d : ℕ) (h : ℤ → K) : Option (Fin d) → K⟦X⟧
  | none => PowerSeries.X
  | some i => residueSeries d i.val (fun k => h k)

private theorem coeff_mul_fin (f g : K⟦X⟧) (n : ℕ) :
    coeff n (f * g) = ∑ i : Fin (n + 1), coeff i.val f * coeff (n - i.val) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact (Fin.sum_univ_eq_sum_range (fun k => coeff k f * coeff (n - k) g) (n + 1)).symm

private theorem coeff_residueMatrix (hb : B.Valid) (h : ℤ → K) (hh : ∀ j < 0, h j = 0)
    (n : ℕ) (i j : Fin (r + 1)) :
    coeff n (residueMatrix B X (fun t => periodTuple B.d h (some t)) i j) = G B h n i j := by
  let u : ℤ := (B.a : ℤ) + B.cut i - B.cut j
  have hi := hb.cut_bounds i
  have hj := hb.cut_bounds j
  have ha := hb.pos
  have hu : -(B.d : ℤ) < u ∧ u < B.d := by dsimp [u]; omega
  change coeff n (if u < 0 then X * residueAt _ (u + B.d) else residueAt _ u) = _
  have hoff : coeff n (offsetSeries B.d u h) = G B h n i j := by
    simp only [offsetSeries, coeff_mk, G, Matrix.of_apply]
    congr 1; dsimp [u]; ring
  rw [← hoff]
  split <;> rename_i hv
  · rw [offsetSeries_negative _ _ (by omega) h (hh _ hv)]
    simp [residueAt, show 0 ≤ u + B.d ∧ u + B.d < B.d by omega, periodTuple]
  · rw [offsetSeries_nonneg _ _ (by omega) h]
    simp [residueAt, show 0 ≤ u ∧ u < B.d by omega, periodTuple]

private theorem formalDenominator_constant (hb : B.Valid) (h : ℤ → K) (hh : ∀ j < 0, h j = 0) :
    constantCoeff (MvPolynomial.aeval (periodTuple B.d h) (formalDenominator K B)) =
      (G B h 0).det := by
  let f := (MvPolynomial.aeval (R := K) (periodTuple B.d h)).toRingHom
  change constantCoeff (f (residueMatrix B _ _).det) = _
  rw [f.map_det, map_residueMatrix, (constantCoeff (R := K)).map_det]
  apply congrArg Matrix.det
  ext i j
  change constantCoeff (residueMatrix B _ _ i j) = _
  have hx : f (MvPolynomial.X none) = X := MvPolynomial.aeval_X _ _
  have hy : f ∘ (fun i => MvPolynomial.X (some i)) = fun t => periodTuple B.d h (some t) :=
    funext fun i => MvPolynomial.aeval_X _ _
  rw [hx, hy, ← coeff_zero_eq_constantCoeff_apply]
  exact coeff_residueMatrix hb h hh 0 i j

private theorem series_inverse (hb : B.Valid) (h : ℤ → K) (hh : ∀ j < 0, h j = 0)
    (hd : (G B h 0).det ≠ 0) :
    (residueMatrix B X (fun t => periodTuple B.d h (some t)))⁻¹ =
      Matrix.of (fun i j => mk (fun n => inverseCoeff (G B h) n i j)) := by
  apply Matrix.inv_eq_right_inv
  ext i j n
  rw [Matrix.mul_apply, map_sum]
  simp_rw [coeff_mul_fin, coeff_residueMatrix hb h hh]
  rw [Finset.sum_comm]
  have he := congrFun (congrFun (inverseCoeff_convolution (G B h)
    (isUnit_iff_ne_zero.mpr hd) n) i) j
  simp only [Matrix.sum_apply, Matrix.mul_apply] at he
  simp only [Matrix.of_apply, coeff_mk]
  rw [he]
  by_cases hn : n = 0 <;> by_cases hij : i = j <;>
    simp [hn, hij, Matrix.one_apply, coeff_one]

private theorem interval_sum_fin (a : ℤ) (n : ℕ) (f : ℤ → K) :
    ∑ i ∈ Finset.Icc a (a + n), f i = ∑ i : Fin (n + 1), f (a + i.val) := by
  symm
  refine Finset.sum_nbij' (fun (i : Fin (n + 1)) => a + i.val)
    (fun j => (⟨min (j - a).toNat n, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_Icc]
    have := i.isLt
    omega
  · simp
  · intro i _
    apply Fin.ext
    have := i.isLt
    dsimp
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    dsimp
    omega
  · simp

private theorem native_W_series (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d)
    (h : ℤ → K) (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1) (hd : (G B h 0).det ≠ 0)
    (n : ℕ) :
    let M := residueMatrix B X (fun t => periodTuple B.d h (some t))
    let b := fun i => mk (fun k : ℕ => A B h k i)
    let c := fun j => mk (fun k : ℕ => C B h ((k : ℤ) + 1) j)
    stream B h true false n - stream B h false true n =
      coeff n ((c ᵥ* M⁻¹) (Fin.last r) - (M⁻¹ *ᵥ b) 0) := by
  dsimp only
  rw [P_eq_T_sub (by omega), Q_eq_T_sub (by omega), C_zero hb hh h0, A_neg_one hb hh h0,
    ite_eq_left he, series_inverse hb h hh hd, map_sub]
  rw [show (n : ℤ) + 1 = 1 + n by ring, interval_sum_fin,
    show (Finset.Icc (0 : ℤ) n) = Finset.Icc (0 : ℤ) (0 + (n : ℤ)) by simp, interval_sum_fin]
  simp only [zero_add, single_dotProduct, one_mul, Matrix.mulVec_single_one]
  have hn' (i : Fin (n + 1)) : (n : ℤ) - (1 + i.val) + 1 = ((n - i.val : ℕ) : ℤ) := by
    have := i.isLt
    omega
  have hn (i : Fin (n + 1)) : (n : ℤ) - i.val = ((n - i.val : ℕ) : ℤ) := by
    have := i.isLt
    omega
  simp_rw [hn', hn, inverseCoeffInt_natCast]
  let right (k : Fin (n + 1)) (i : Fin (r + 1)) :=
    C B h (1 + k.val) i * inverseCoeff (G B h) (n - k.val) i (Fin.last r)
  let left (k : Fin (n + 1)) (i : Fin (r + 1)) :=
    inverseCoeff (G B h) (n - k.val) 0 i * A B h k.val i
  have hright : coeff n (∑ i : Fin (r + 1),
      mk (fun k => C B h ((k : ℤ) + 1) i) *
        mk (fun k => inverseCoeff (G B h) k i (Fin.last r))) = ∑ k, ∑ i, right k i := by
    simp only [map_sum, coeff_mul_fin, coeff_mk, right, add_comm (1 : ℤ)]
    exact Finset.sum_comm
  have hleft : coeff n (∑ i : Fin (r + 1),
      mk (fun k => inverseCoeff (G B h) k 0 i) *
        mk (fun k => A B h (k : ℕ) i)) = ∑ k, ∑ i, left k i := by
    simp_rw [mul_comm (mk (fun k => inverseCoeff (G B h) k 0 _) : K⟦X⟧) _]
    simp only [map_sum, coeff_mul_fin, coeff_mk, left, mul_comm (A B h _ _) _]
    exact Finset.sum_comm
  change (_ - ∑ k, ∑ i, left k i) - (_ - ∑ k, ∑ i, right k i) = _ - _
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [hright, hleft]
  ring


private theorem offsetSeries_eq_reduced (d : ℕ) (h : ℤ → K) {u : ℤ}
    (hu : 0 ≤ u) (hd : u ≤ d) :
    offsetSeries d u h = residueAt (fun t => periodTuple d h (some t)) u +
      (if u = d then offsetSeries d d h else 0) := by
  by_cases he : u = d
  · subst u
    simp [residueAt]
  · rw [offsetSeries_nonneg d u hu, ite_eq_right he, add_zero]
    simp [residueAt, hu, lt_of_le_of_ne hd he, periodTuple]

private theorem reduced_cramer (M : Matrix (Fin (r + 1)) (Fin (r + 1)) K⟦X⟧)
    (b c : Fin (r + 1) → K⟦X⟧) (k : K⟦X⟧) (hM : constantCoeff M.det ≠ 0) :
    ((c + Pi.single 0 k) ᵥ* M⁻¹) (Fin.last r) - (M⁻¹ *ᵥ (b + Pi.single (Fin.last r) k)) 0 =
      ((M.updateRow (Fin.last r) c).det - (M.updateCol 0 b).det) * M.det⁻¹ := by
  have hu := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hM)
  have hl := congrFun (M.det_smul_inv_mulVec_eq_cramer b hu) 0
  have hr := congrFun (M.det_smul_inv_vecMul_eq_cramer_transpose c hu) (Fin.last r)
  rw [Matrix.cramer_apply] at hl
  rw [Matrix.cramer_transpose_apply] at hr
  change M.det * (M⁻¹ *ᵥ b) 0 = _ at hl
  change M.det * (c ᵥ* M⁻¹) (Fin.last r) = _ at hr
  have hrc : (Pi.single 0 k ᵥ* M⁻¹) (Fin.last r) = k * M⁻¹ 0 (Fin.last r) := single_dotProduct _ _ _
  have hlc : (M⁻¹ *ᵥ Pi.single (Fin.last r) k) 0 = M⁻¹ 0 (Fin.last r) * k := dotProduct_single _ _ _
  rw [← hl, ← hr, ← mul_sub, mul_comm M.det, mul_assoc, PowerSeries.mul_inv_cancel M.det hM, mul_one,
    Matrix.add_vecMul, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, hrc, hlc]
  ring

set_option maxHeartbeats 800000 in
/-- Substitution of the actual residue streams into the reduced Cramer
quotient gives every coefficient of the native difference `P-Q`. -/
theorem matched_quotient_coeff (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d)
    (h : ℤ → K) (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1) (hd : (G B h 0).det ≠ 0)
    (n : ℕ) :
    let E := MvPolynomial.aeval (periodTuple B.d h)
    stream B h true false n - stream B h false true n =
      coeff n (E (formalNumerator K B) * (E (formalDenominator K B))⁻¹) := by
  classical
  let y := fun t => periodTuple B.d h (some t)
  let M := residueMatrix B X y
  let b := fun i => residueAt y ((B.a : ℤ) + B.cut i)
  let c := fun i => residueAt y ((B.d : ℤ) + B.a - B.cut i)
  let k := offsetSeries B.d B.d h
  let E := (MvPolynomial.aeval (R := K) (periodTuple B.d h)).toRingHom
  have hx : E (MvPolynomial.X none) = X := MvPolynomial.aeval_X _ _
  have hy : E ∘ (fun i => MvPolynomial.X (some i)) = y := funext fun i => MvPolynomial.aeval_X _ _
  have hN : E (formalNumerator K B) = (M.updateRow (Fin.last r) c).det - (M.updateCol 0 b).det := by
    rw [formalNumerator, map_matchedNumerator]
    rw [hx, hy]
    rfl
  have hD : E (formalDenominator K B) = M.det := by
    rw [formalDenominator, E.map_det, map_residueMatrix]
    rw [hx, hy]
  have hM : constantCoeff M.det ≠ 0 := by
    rw [← hD]
    exact (formalDenominator_constant hb h hh) ▸ hd
  have hu := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hM)
  have hbforce : (fun i => mk (fun k : ℕ => A B h k i)) = b + Pi.single (Fin.last r) k := by
    funext i
    have hi := hb.cut_bounds i
    have hiff : (B.a : ℤ) + B.cut i = B.d ↔ i = Fin.last r := by
      constructor
      · intro ht
        exact hb.mono.injective (by omega)
      · rintro rfl
        omega
    have hz := offsetSeries_eq_reduced B.d h (u := (B.a : ℤ) + B.cut i) (by omega) (by omega)
    have H : mk (fun k : ℕ => A B h k i) = offsetSeries B.d ((B.a : ℤ) + B.cut i) h := by
      ext t
      simp only [A, offsetSeries, coeff_mk, add_assoc]
    rw [H, hz]
    simp only [hiff]
    by_cases hi' : i = Fin.last r <;> simp [b, k, y, hi']
  have hcforce : (fun i => mk (fun k : ℕ => C B h ((k : ℤ) + 1) i)) = c + Pi.single 0 k := by
    funext i
    have hi := hb.cut_bounds i
    have hiff : (B.d : ℤ) + B.a - B.cut i = B.d ↔ i = 0 := by
      constructor
      · intro ht
        apply hb.mono.injective
        rw [hb.first]
        omega
      · rintro rfl
        rw [hb.first]
        omega
    have hz := offsetSeries_eq_reduced B.d h (u := (B.d : ℤ) + B.a - B.cut i)
      (by omega) (by omega)
    have H : mk (fun k : ℕ => C B h ((k : ℤ) + 1) i) =
        offsetSeries B.d ((B.d : ℤ) + B.a - B.cut i) h := by
      ext t
      simp only [BoundaryBoard.C, offsetSeries, coeff_mk]
      congr 1; ring
    rw [H, hz]
    simp only [hiff]
    by_cases hi' : i = 0 <;> simp [c, k, y, hi']
  have hser := native_W_series hb he h hh h0 hd n
  dsimp only at hser
  rw [hbforce, hcforce] at hser
  change _ = coeff n (E (formalNumerator K B) * (E (formalDenominator K B))⁻¹)
  rw [hN, hD, ← reduced_cramer M b c k hM]
  exact hser

/-- The derivative of the actual degree-one quotient, evaluated on one whole
period increment. `none` denotes the fixed explicit variable, not residue zero. -/
noncomputable def matchedFirstDerivative (F : FacingHeads B s m) (x u : Option (Fin B.d) → K) : K :=
  let p := (F.dvd_formalNumerator K).choose
  let q := formalDenominator K B
  (residueDerivative x u p -
    (MvPolynomial.eval x p * (MvPolynomial.eval x q)⁻¹) * residueDerivative x u q) *
    (MvPolynomial.eval x q)⁻¹

/-- `eq:matched-jet`, as an exact finite difference under a simultaneous
change of the physical generators. No bounds on subsequent periods are needed. -/
theorem FacingHeads.delayed_W (F : FacingHeads B s m) (hb : B.Valid)
    (he : B.cut (Fin.last r) + B.a = B.d) (h h' : ℤ → K)
    (hh : ∀ j < 0, h j = 0) (hh' : ∀ j < 0, h' j = 0)
    (h0 : h 0 = 1) (h0' : h' 0 = 1) (hd : (G B h 0).det ≠ 0)
    (n : ℕ) (hn : 0 < n) (hag : AgreeThrough ((n : ℤ) * B.d - 1) h h') :
    let x := fun t => constantCoeff (periodTuple B.d h t)
    let u := fun t => coeff n (periodTuple B.d h' t) - coeff n (periodTuple B.d h t)
    (stream B h' true false (n + 1 : ℕ) - stream B h' false true (n + 1 : ℕ)) -
      (stream B h true false (n + 1 : ℕ) - stream B h false true (n + 1 : ℕ)) =
      matchedFirstDerivative F x u := by
  let f := periodTuple B.d h
  let f' := periodTuple B.d h'
  let x := fun i => constantCoeff (f i)
  let u := fun i => coeff n (f' i) - coeff n (f i)
  have hu (i) : FirstJet n (f i) (f' i) (u i) := by
    apply FirstJet.of_coeff_eq
    intro k hk
    cases i with
    | none => rfl
    | some j =>
      change coeff k (residueSeries B.d j.val (fun t => h' t)) =
        coeff k (residueSeries B.d j.val (fun t => h t))
      simp only [coeff_residueSeries, Nat.cast_add, Nat.cast_mul]
      apply hag
      have hle := Nat.mul_le_mul_right B.d (show k + 1 ≤ n by omega)
      rw [Nat.add_mul, one_mul] at hle
      have hcast : (k : ℤ) * B.d + B.d ≤ (n : ℤ) * B.d := by exact_mod_cast hle
      have := j.isLt
      omega
  let q := formalDenominator K B
  let p := (F.dvd_formalNumerator K).choose
  have hp : formalNumerator K B = MvPolynomial.X none * p := (F.dvd_formalNumerator K).choose_spec
  have hq : MvPolynomial.eval x q ≠ 0 := by
    have heval : (constantCoeff (R := K)).comp (MvPolynomial.aeval f).toRingHom =
        MvPolynomial.eval x := by
      apply MvPolynomial.ringHom_ext <;> intros <;> simp [x]
    change ((MvPolynomial.eval x) q) ≠ 0
    rw [← heval]
    change constantCoeff (MvPolynomial.aeval (periodTuple B.d h) (formalDenominator K B)) ≠ 0
    rwa [formalDenominator_constant hb h hh]
  have hG : G B h' 0 = G B h 0 := by
    ext i j
    have hi := G_period_bound hb 0 i j
    have hle : (B.d : ℤ) ≤ (n : ℤ) * B.d := by
      simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ n by omega) (show (0 : ℤ) ≤ B.d by positivity)
    have ha := hb.pos
    apply hag
    simp only [zero_mul, zero_add, one_mul] at hi ⊢
    omega
  rw [matched_quotient_coeff hb he h' hh' h0' (by rwa [hG]) (n + 1),
    matched_quotient_coeff hb he h hh h0 hd (n + 1)]
  simp only [hp, map_mul, MvPolynomial.aeval_X, periodTuple, mul_assoc]
  exact delayed_residue_quotient f f' u hn hu p q hq

/-- The same rational function whose differential occurs in `delayed_W`
evaluates to the actual first difference, over any field specialization. -/
theorem FacingHeads.first_W_quotient (F : FacingHeads B s m) (hb : B.Valid)
    (he : B.cut (Fin.last r) + B.a = B.d) (h : ℤ → K)
    (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1) (hd : (G B h 0).det ≠ 0) :
    let x := fun i => constantCoeff (periodTuple B.d h i)
    stream B h true false 1 - stream B h false true 1 =
      MvPolynomial.eval x (F.dvd_formalNumerator K).choose *
        (MvPolynomial.eval x (formalDenominator K B))⁻¹ := by
  let f := periodTuple B.d h
  let x := fun i => constantCoeff (f i)
  have hc : (constantCoeff (R := K)).comp (MvPolynomial.aeval f).toRingHom = MvPolynomial.eval x := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp [x]
  let p := (F.dvd_formalNumerator K).choose
  have hp : formalNumerator K B = MvPolynomial.X none * p := (F.dvd_formalNumerator K).choose_spec
  have hW := matched_quotient_coeff hb he h hh h0 hd 1
  change stream B h true false _ - stream B h false true _ =
    coeff 1 (MvPolynomial.aeval f (formalNumerator K B) * (MvPolynomial.aeval f (formalDenominator K B))⁻¹) at hW
  rw [hp, map_mul (MvPolynomial.aeval f) (MvPolynomial.X none) p, MvPolynomial.aeval_X] at hW
  change _ = coeff (0 + 1) ((X * MvPolynomial.aeval f p) *
    (MvPolynomial.aeval f (formalDenominator K B))⁻¹) at hW
  rw [mul_assoc, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul,
    constantCoeff_inv] at hW
  change _ = MvPolynomial.eval x p * (MvPolynomial.eval x _)⁻¹
  rw [← hc]
  exact hW

end NativeSeries

section Infinity

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The two native degree-one contractions, as a homogeneous quadratic
expression in the inverse matrix argument. -/
def inverseContraction (B : Period (r + 1)) (h : ℤ → R)
    (D : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : R :=
  ((D * G B h 1 * D) *ᵥ A B h 0) 0 -
    (C B h 1 ᵥ* (D * G B h 1 * D)) (Fin.last r)

private theorem map_inverseContraction (f : R →+* S) (B : Period (r + 1))
    (h : ℤ → R) (D : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    f (inverseContraction B h D) = inverseContraction B (f ∘ h) (f.mapMatrix D) := by
  simp [inverseContraction, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    G, C, A, RingHom.mapMatrix_apply]

private theorem inverseContraction_smul (B : Period (r + 1)) (h : ℤ → R)
    (D : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (v : R) :
    inverseContraction B h (v • D) = v ^ 2 * inverseContraction B h D := by
  simp only [inverseContraction, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mulVec,
    Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The scalar-normalized repeated matrix `t⁻¹G₀` with the reciprocal
diagonal letter treated as an independent indeterminate. -/
def atInfinityMatrix (B : Period (r + 1)) (h : ℤ → R) (v : R) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  1 + v • (G B h 0 - h B.a • 1)

private theorem map_atInfinityMatrix (f : R →+* S) (B : Period (r + 1)) (h : ℤ → R) (v : R) :
    f.mapMatrix (atInfinityMatrix B h v) = atInfinityMatrix B (f ∘ h) (f v) := by
  ext i j
  by_cases hij : i = j <;> simp [atInfinityMatrix, RingHom.mapMatrix_apply,
    hij, G]

/-- Cleared numerator of `t²W₁`; its denominator is the square of the
normalized determinant, which equals one at reciprocal parameter zero. -/
noncomputable def atInfinityNumerator (B : Period (r + 1)) (h : ℤ → R) (v : R) : R :=
  inverseContraction B h (atInfinityMatrix B h v).adjugate

private theorem map_atInfinityNumerator (f : R →+* S) (B : Period (r + 1)) (h : ℤ → R) (v : R) :
    f (atInfinityNumerator B h v) = atInfinityNumerator B (f ∘ h) (f v) := by
  unfold atInfinityNumerator
  rw [map_inverseContraction, f.map_adjugate, map_atInfinityMatrix]

/-- Exact denominator identity behind `eq:quadratic`, in the native complete
alphabet rather than a separate alphabet for every matrix entry. -/
theorem FacingHeads.W_one_cleared (F : FacingHeads B s m) (hb : B.Valid)
    (he : B.cut (Fin.last r) + B.a = B.d) :
    let t := completeFrac B.a
    let N := atInfinityMatrix B completeFrac t⁻¹
    N.det ^ 2 * t ^ 2 * (stream B completeFrac true false 1 - stream B completeFrac false true 1) =
      atInfinityNumerator B completeFrac t⁻¹ := by
  have ht : completeFrac B.a ≠ 0 := by
    let a : ℕ+ := ⟨B.a, hb.pos⟩
    change SkewCoframeRigidity.RowCap.toFrac (SkewCofactorIndependence.complete (a : ℕ)) ≠ 0
    rw [SkewCoframeRigidity.RowCap.toFrac_ne_zero, SkewCofactorIndependence.complete_nat]
    exact MvPolynomial.X_ne_zero _
  let t := completeFrac B.a
  let M := G B completeFrac 0
  have hN : atInfinityMatrix B completeFrac t⁻¹ = t⁻¹ • M := by
    simp [atInfinityMatrix, smul_sub, smul_smul, t, ht, M]
  have hW : stream B completeFrac true false 1 - stream B completeFrac false true 1 =
      inverseContraction B completeFrac M⁻¹ := F.W_one hb he
  dsimp only
  change (atInfinityMatrix B completeFrac t⁻¹).det ^ 2 * t ^ 2 * _ = _
  rw [hW, atInfinityNumerator, hN, Matrix.det_smul, Matrix.adjugate_smul, Matrix.inv_def,
    inverseContraction_smul, inverseContraction_smul]
  have hm : M.det ≠ 0 := G_zero_det_ne_zero hb
  change t ≠ 0 at ht
  simp only [Fintype.card_fin, Nat.add_sub_cancel, pow_succ, Ring.inverse_eq_inv]
  field_simp [ht, hm]

private theorem contraction_one {R : Type*} [CommRing R] [IsDomain R]
    (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d) (h : ℤ → R) :
    inverseContraction B h 1 = reflectedQuadratic (interiorCutSet B) B.a ((B.d : ℤ) - 2 * B.a) h := by
  let f := algebraMap R (FractionRing R)
  apply IsFractionRing.injective R (FractionRing R)
  change f _ = f _
  rw [map_inverseContraction, map_one]
  have hc := native_reflected_quadratic hb he (f ∘ h)
  rw [single_dotProduct, one_mul, dotProduct_mulVec, dotProduct_single_one] at hc
  simpa [inverseContraction, reflectedQuadratic, f] using hc

end Infinity

section Rank

open MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

/-- Clearing a squared denominator in a partial derivative. -/
noncomputable def quotientPartial {R : Type*} [CommRing R] (i : ℤ)
    (w q : MvPolynomial ℤ R) : MvPolynomial ℤ R :=
  q * pderiv i w - w * pderiv i q

/-- A two-column Hessian certificate for the *uncancelled*, rational first
difference. No leading coefficient of the low gradient needs to be chosen. -/
private theorem minor_of_hessian {R : Type*} [CommRing R] [IsDomain R]
    (g : ℤ → R) (J : ℤ → MvPolynomial ℤ R) (p k l : ℤ) (hp : g p ≠ 0)
    (hne : pderiv k (J k) * pderiv l (J l) - pderiv l (J k) * pderiv k (J l) ≠ 0) :
    C (g p) * J k - C (g k) * J p ≠ 0 ∨ C (g p) * J l - C (g l) * J p ≠ 0 := by
  by_contra! h
  have der (i j : ℤ) (hi : C (g p) * J i - C (g i) * J p = 0) :
      C (g p) * pderiv j (J i) = C (g i) * pderiv j (J p) := by
    simpa only [pderiv_C_mul] using congrArg (pderiv j) (sub_eq_zero.mp hi)
  have hgp : (C (g p) : MvPolynomial ℤ R) ≠ 0 := (map_ne_zero_iff _ (C_injective ℤ R)).2 hp
  apply hne
  apply mul_left_cancel₀ (pow_ne_zero 2 hgp)
  calc
    _ = (C (g p) * pderiv k (J k)) * (C (g p) * pderiv l (J l)) -
        (C (g p) * pderiv l (J k)) * (C (g p) * pderiv k (J l)) := by ring
    _ = _ := by rw [der k k h.1, der l l h.2, der k l h.1, der l k h.2]; ring

/-- Every high letter is independent but its occurrences in the board remain
tied. All low letters, including the physical unit, retain their given values. -/
noncomputable def highLetters (a L d : ℤ) (h : ℤ → K) (i : ℤ) :
    MvPolynomial ℤ (Polynomial K) :=
  if a + L < i ∧ i < d then X i else C (Polynomial.C (h i))

omit [CharZero K] in
private theorem specialize_quadratic (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d)
    (L u : ℤ) (hL : (B.a : ℤ) ≤ L) (hLu : L < u)
    (hmin : ∀ i < u, cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) i = 0)
    (h : ℤ → K) :
    let y := highLetters (B.a : ℤ) L B.d h
    let ev := MvPolynomial.map (Polynomial.evalRingHom (0 : K)) (σ := ℤ)
    ev (atInfinityNumerator B y (C Polynomial.X)) =
      MvPolynomial.map (Int.castRingHom K) (reflectedPolynomial (interiorCutSet B)
        B.a ((B.d : ℤ) - 2 * B.a)) := by
  classical
  dsimp only
  let ev := MvPolynomial.map (Polynomial.evalRingHom (0 : K)) (σ := ℤ)
  rw [map_atInfinityNumerator, MvPolynomial.map_C, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, map_zero]
  simp only [atInfinityNumerator, atInfinityMatrix, zero_smul, add_zero,
    Matrix.adjugate_one, contraction_one hb he]
  simp only [reflectedQuadratic, reflectedPolynomial, map_sum, map_mul, MvPolynomial.map_C,
    MvPolynomial.map_X]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) j = 0
  · simp [hz]
  · obtain ⟨hk, hj⟩ := reflected_quadratic_indices (interiorCutSet B) B.a
        ((B.d : ℤ) - 2 * B.a) L u j (by exact_mod_cast hb.pos) hL hLu hmin hz
    rw [show 2 * (B.a : ℤ) + ((B.d : ℤ) - 2 * B.a) = B.d by ring] at hk hj
    simp [highLetters, hk, hj, mul_assoc]

/-- A high minor of the quotient derivative of the physical double-contraction
formula is nonzero. The second column can be chosen from the two coordinates
of the first mixed monomial itself. The low gradient may depend on `1/t`. -/
theorem double_contraction_high_minor (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d)
    (L u : ℤ) (hL : (B.a : ℤ) ≤ L) (hLu : L < u)
    (hu : u ∈ Finset.Icc 0 ((B.d : ℤ) - 2 * B.a))
    (hn : cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) u ≠ 0)
    (hmin : ∀ i < u, cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) i = 0)
    (h : ℤ → K) (g : ℤ → Polynomial K) (p : ℤ) (hp : g p ≠ 0) :
    let b := (B.d : ℤ) - 2 * B.a
    let y := highLetters B.a L B.d h
    let w := atInfinityNumerator B y (C Polynomial.X)
    let q := (atInfinityMatrix B y (C Polynomial.X)).det ^ 2
    ∃ j ∈ ({3 * (B.a : ℤ) + b - u, 2 * (B.a : ℤ) + u} : Finset ℤ),
      C (g p) * quotientPartial j w q - C (g j) * quotientPartial p w q ≠ 0 := by
  classical
  let b := (B.d : ℤ) - 2 * B.a
  let y := highLetters B.a L B.d h
  let w := atInfinityNumerator B y (C Polynomial.X)
  let q := (atInfinityMatrix B y (C Polynomial.X)).det ^ 2
  let J (i : ℤ) := quotientPartial i w q
  let ev := MvPolynomial.map (Polynomial.evalRingHom (0 : K)) (σ := ℤ)
  let I := interiorCutSet B
  let k := 3 * (B.a : ℤ) + b - u
  let l := 2 * (B.a : ℤ) + u
  have hq : ev q = 1 := by
    change ev (_ ^ 2) = 1
    rw [map_pow, ev.map_det, map_atInfinityMatrix]
    simp [ev, atInfinityMatrix]
  have hw : ev w = MvPolynomial.map (Int.castRingHom K) (reflectedPolynomial I B.a b) :=
    specialize_quadratic hb he L u hL hLu hmin h
  have hH (i j : ℤ) : ev (pderiv j (J i)) = C (reflectedHessian I B.a b i j : K) := by
    change MvPolynomial.map _ (pderiv j (q * pderiv i w - w * pderiv i q)) = _
    rw [← pderiv_map]
    have hmap : ev (q * pderiv i w - w * pderiv i q) =
        ev q * pderiv i (ev w) - ev w * pderiv i (ev q) := by
      rw [map_sub, map_mul, map_mul]
      simp only [ev, pderiv_map]
    rw [hmap]
    change pderiv j (ev q * pderiv i (ev w) - ev w * pderiv i (ev q)) = _
    rw [hq, hw]
    simp only [pderiv_one, mul_zero, one_mul, sub_zero, pderiv_map,
      pderiv_pderiv_reflectedPolynomial, MvPolynomial.map_C]
    rfl
  have hh := reflected_hessian_minor I B.a b u (by exact_mod_cast hb.pos) hu hn hmin
  have hminor : reflectedHessian I B.a b k k * reflectedHessian I B.a b l l -
      reflectedHessian I B.a b k l * reflectedHessian I B.a b l k ≠ 0 := hh.1 ▸ hh.2
  have hnz : pderiv k (J k) * pderiv l (J l) - pderiv l (J k) * pderiv k (J l) ≠ 0 := by
    intro hz
    have hv := congrArg ev hz
    simp only [map_sub, map_mul, map_zero, hH] at hv
    rw [← MvPolynomial.C_mul, ← MvPolynomial.C_mul, ← MvPolynomial.C_sub] at hv
    have hc := (MvPolynomial.C_injective ℤ K) (hv.trans (map_zero _).symm)
    exact hminor (by exact_mod_cast hc)
  rcases minor_of_hessian g J p k l hp hnz with hk | hl
  · exact ⟨k, by simp [k, b], hk⟩
  · exact ⟨l, by simp [l], hl⟩

end Rank

namespace FacingHeads

open SkewCoframeRigidity.RowCap

variable (F : FacingHeads B s m)

/-- The common outside span read from the last flag of the first head. -/
def span : ℕ := B.cut (F.left (Fin.last s))

private theorem cell_mirror (i : Fin (s + 1)) :
    (B.cut (F.right i) : ℤ) = B.d - (B.cut (F.left i) : ℤ) := by
  have h : B.cut (F.left i) + B.cut (F.right i) = B.d := F.mirror i
  omega

theorem span_strict : (B.a : ℤ) + 2 * F.span < B.d := by
  have h : B.cut (F.left (Fin.last s)) + B.a < B.cut (F.right (Fin.last s)) :=
    F.leftGap _ (.inr _)
  have hm := F.cell_mirror (Fin.last s)
  unfold span
  omega

/-- The first asymmetric cut is interior to the shared-head exclusion zone's
complement; this uses literal cut positions, not a hypothesis on responses. -/
theorem first_asymmetry (hb : B.Valid)
    (hn : ∃ u, cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) u ≠ 0) :
    ∃ u ∈ Finset.Icc 0 ((B.d : ℤ) - 2 * B.a), (F.span : ℤ) < u ∧
      2 * u < (B.d : ℤ) - 2 * B.a ∧ cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) u ≠ 0 ∧
      ∀ v < u, cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) v = 0 := by
  apply exists_first_asymmetry _ _ _ _ _ hn
  · rintro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    have := hb.cut_bounds i
    omega
  · intro u hu
    change u ≤ B.cut (F.left (Fin.last s)) at hu
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      rcases F.cuts.surjective i with ⟨j, rfl⟩
      rcases j with j | j
      · apply Finset.mem_image.mpr
        refine ⟨F.right j, Finset.mem_univ _, ?_⟩
        have hm := F.cell_mirror j
        change (B.cut (F.left j) : ℤ) - B.a = u at hi
        omega
      · have hg : B.cut (F.left (Fin.last s)) + B.a < B.cut (F.cuts (.inr j)) := F.leftGap _ j
        change (B.cut (F.cuts (.inr j)) : ℤ) - B.a = u at hi
        omega
    · intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      rcases F.cuts.surjective i with ⟨j, rfl⟩
      have hm := F.cell_mirror (Fin.last s)
      rcases j with j | (j | j)
      · have hg : B.cut (F.left j) + B.a < B.cut (F.right (Fin.last s)) :=
          F.leftGap j (.inr _)
        change (B.cut (F.left j) : ℤ) - B.a = (B.d : ℤ) - 2 * B.a - u at hi
        omega
      · have hg : B.cut (F.middle j) + B.a < B.cut (F.right (Fin.last s)) :=
          F.rightGap j _
        change (B.cut (F.middle j) : ℤ) - B.a = (B.d : ℤ) - 2 * B.a - u at hi
        omega
      · apply Finset.mem_image.mpr
        refine ⟨F.left j, Finset.mem_univ _, ?_⟩
        have := F.cell_mirror j
        change (B.cut (F.right j) : ℤ) - B.a = (B.d : ℤ) - 2 * B.a - u at hi
        omega

/-- The high gradient read from the shared inverse row (`eq:matched-zero`).
The degree-`j` convolution uses every occurrence of the tied generator. -/
def highGradient {R : Type*} [CommRing R] (row : Fin (s + 1) → R) (j : ℤ) : R :=
  ∑ i, ∑ k, if (B.a : ℤ) + B.cut (F.left i) + B.cut (F.left k) = j
    then row i * row k else 0

theorem highGradient_top {R : Type*} [CommRing R] (hb : B.Valid)
    (hmono : StrictMono F.left) (row : Fin (s + 1) → R) :
    F.highGradient row ((B.a : ℤ) + 2 * F.span) = row (Fin.last s) ^ 2 := by
  let t := Fin.last s
  have hm : StrictMono (B.cut ∘ F.left) := hb.mono.comp hmono
  have htest (i k : Fin (s + 1)) :
      (B.a : ℤ) + B.cut (F.left i) + B.cut (F.left k) = B.a + 2 * F.span ↔ i = t ∧ k = t := by
    have hi : B.cut (F.left i) ≤ B.cut (F.left t) := hm.monotone (Fin.le_last i)
    have hk : B.cut (F.left k) ≤ B.cut (F.left t) := hm.monotone (Fin.le_last k)
    change _ + _ + _ = (B.a : ℤ) + 2 * B.cut (F.left t) ↔ _
    constructor
    · intro he
      exact ⟨hm.injective (by change B.cut (F.left i) = B.cut (F.left t); omega),
        hm.injective (by change B.cut (F.left k) = B.cut (F.left t); omega)⟩
    · rintro ⟨rfl, rfl⟩
      ring
  simp only [highGradient, htest, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, pow_two, t]

/-- Actual head adjugate after removing the diagonal pole. It has no high
variables: all cut differences in this submatrix are at most the common span. -/
noncomputable def clearedHead : Matrix (Fin (s + 1)) (Fin (s + 1)) (Polynomial K) :=
  ((atInfinityMatrix B (Polynomial.C ∘ completeFrac) Polynomial.X).submatrix F.left F.left).adjugate

theorem clearedHead_corner_ne (hb : B.Valid) (hmono : StrictMono F.left)
    (hc : ∀ i : Fin s, B.cut (F.left i.succ) ≤ B.cut (F.left i.castSucc) + B.a) :
    F.clearedHead 0 (Fin.last s) ≠ 0 := by
  let t := completeFrac B.a
  let a : ℕ+ := ⟨B.a, hb.pos⟩
  have ht : t ≠ 0 := by
    change toFrac (SkewCofactorIndependence.complete (a : ℕ)) ≠ 0
    rw [toFrac_ne_zero, SkewCofactorIndependence.complete_nat]
    exact MvPolynomial.X_ne_zero _
  let J := initialComponent hb F.left hmono F.first hc
  let H := componentMatrix J
  have hH : (G B completeFrac 0).submatrix F.left F.left = H := by
    ext i j
    change completeFrac (0 * B.d + B.a + B.cut (F.left i) - B.cut (F.left j)) =
      completeFrac ((B.cut (F.left i) : ℤ) - (B.cut (F.left j) - B.a))
    congr 1; ring
  have hcorner : H.adjugate 0 (Fin.last s) ≠ 0 := by
    intro hz
    apply component_corner_ne_zero J
    change H⁻¹ 0 (Fin.last s) = 0
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hz, mul_zero]
  let e := Polynomial.evalRingHom t⁻¹
  have hmap : e.mapMatrix F.clearedHead = (t⁻¹ • H).adjugate := by
    rw [clearedHead, e.map_adjugate]
    congr 1
    have heval : e ∘ Polynomial.C ∘ completeFrac = completeFrac := by
      funext j
      simp [e]
    have hg := map_atInfinityMatrix e B (Polynomial.C ∘ completeFrac) Polynomial.X
    rw [heval] at hg
    simp only [e, Polynomial.coe_evalRingHom, Polynomial.eval_X] at hg
    have hscaled : atInfinityMatrix B completeFrac t⁻¹ = t⁻¹ • G B completeFrac 0 := by
      simp [atInfinityMatrix, smul_sub, smul_smul, ht, t]
    rw [hscaled] at hg
    rw [← hH]
    exact congrArg (fun N : Matrix (Fin (r + 1)) (Fin (r + 1)) K => N.submatrix F.left F.left) hg
  intro hz
  have h := congrArg (fun M : Matrix (Fin (s + 1)) (Fin (s + 1)) K => M 0 (Fin.last s)) hmap
  change e (F.clearedHead 0 (Fin.last s)) = (t⁻¹ • H).adjugate 0 (Fin.last s) at h
  rw [hz, map_zero, Matrix.adjugate_smul, Matrix.smul_apply, smul_eq_mul] at h
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ht)) hcorner h.symm

/-- A high minor with both rows specified by the physical board. The first
row is the head convolution with its determinant cleared; the second is the
quotient derivative of the full double inverse contraction. -/
theorem high_minor (hb : B.Valid) (hmono : StrictMono F.left)
    (hc : ∀ i : Fin s, B.cut (F.left i.succ) ≤ B.cut (F.left i.castSucc) + B.a)
    (hn : ∃ u, cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) u ≠ 0) :
    let L := (F.span : ℤ)
    let p := (B.a : ℤ) + 2 * L
    let g := F.highGradient (F.clearedHead 0)
    let y := highLetters B.a L B.d completeFrac
    let w := atInfinityNumerator B y (MvPolynomial.C Polynomial.X)
    let q := (atInfinityMatrix B y (MvPolynomial.C Polynomial.X)).det ^ 2
    ∃ j, B.a + L < j ∧ j < B.d ∧ j ≠ p ∧
      MvPolynomial.C (g p) * quotientPartial j w q -
        MvPolynomial.C (g j) * quotientPartial p w q ≠ 0 := by
  obtain ⟨u, hu, hLu, _, hn', hm⟩ := F.first_asymmetry hb hn
  have he : B.cut (Fin.last r) + B.a = B.d := by
    have := F.mirror 0
    rw [F.first, F.last, hb.first] at this
    omega
  have hL : (B.a : ℤ) ≤ F.span := by exact_mod_cast (hb.cut_bounds (F.left (Fin.last s))).1
  have hp := F.highGradient_top hb hmono (F.clearedHead 0)
  obtain ⟨j, hj, hne⟩ := double_contraction_high_minor hb he F.span u hL hLu hu hn' hm
    completeFrac (F.highGradient (F.clearedHead 0)) ((B.a : ℤ) + 2 * F.span)
    (hp ▸ pow_ne_zero 2 (F.clearedHead_corner_ne hb hmono hc))
  obtain ⟨h1, h2⟩ := reflected_quadratic_indices (interiorCutSet B) B.a
    ((B.d : ℤ) - 2 * B.a) F.span u u (by exact_mod_cast hb.pos) hL hLu hm hn'
  have hj' : B.a + (F.span : ℤ) < j ∧ j < B.d := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega
  exact ⟨j, hj'.1, hj'.2, fun e => hne (by rw [e, sub_self]), hne⟩


section Interior

variable {E : Type*} [Field E]

private def putLeft (z : Fin (s + 1) → E) (j : Fin (r + 1)) : E :=
  (F.cuts.symm j).elim z (fun _ => 0)

private def putRight (z : Fin (s + 1) → E) (j : Fin (r + 1)) : E :=
  (F.cuts.symm j).elim (fun _ => 0) (Sum.elim (fun _ => 0) z)

private theorem putLeft_dot (z : Fin (s + 1) → E) (v : Fin (r + 1) → E) :
    F.putLeft z ⬝ᵥ v = ∑ i, z i * v (F.left i) := by
  unfold dotProduct
  rw [← F.cuts.sum_comp, Fintype.sum_sum_type]
  simp [putLeft, left]

private theorem dot_putRight (z : Fin (s + 1) → E) (v : Fin (r + 1) → E) :
    v ⬝ᵥ F.putRight z = ∑ i, v (F.right i) * z i := by
  unfold dotProduct
  rw [← F.cuts.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [putRight, right]

private theorem inverse_reads (h : ℤ → E) (hh : ∀ j < 0, h j = 0)
    (hdet : (G B h 0).det ≠ 0) (hhead : ((G B h 0).submatrix F.left F.left).det ≠ 0) :
    let M := G B h 0
    let row := (M.submatrix F.left F.left)⁻¹ 0
    (Pi.single 0 (1 : E)) ᵥ* M⁻¹ = F.putLeft row ∧
      M⁻¹ *ᵥ Pi.single (Fin.last r) (1 : E) = F.putRight row := by
  let M := G B h 0
  let H := M.submatrix F.left F.left
  let z := H⁻¹ 0
  have hz (j : Fin (s + 1)) : (∑ i, z i * H i j) = if j = 0 then 1 else 0 := by
    have hentry := congrArg (fun N : Matrix _ _ E => N 0 j)
      (Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hhead))
    simpa only [Matrix.mul_apply, Matrix.one_apply, eq_comm] using hentry
  have hz₁ (i) (j : Fin m ⊕ Fin (s + 1)) : M (F.left i) (F.cuts (.inr j)) = 0 := by
    apply hh
    have hg : B.cut (F.left i) + B.a < B.cut (F.cuts (.inr j)) := F.leftGap i j
    change 0 * (B.d : ℤ) + B.a + B.cut (F.left i) - B.cut (F.cuts (.inr j)) < 0
    omega
  have hz₂ (i j) : M (F.middle i) (F.right j) = 0 := by
    apply hh
    have hg : B.cut (F.middle i) + B.a < B.cut (F.right j) := F.rightGap i j
    change 0 * (B.d : ℤ) + B.a + B.cut (F.middle i) - B.cut (F.right j) < 0
    omega
  have ht (i j) : M (F.right i) (F.right j) = H j i := by
    have hi := F.cell_mirror i
    have hj := F.cell_mirror j
    change h (0 * B.d + B.a + B.cut (F.right i) - B.cut (F.right j)) =
      h (0 * B.d + B.a + B.cut (F.left j) - B.cut (F.left i))
    congr 1; omega
  have hl : F.putLeft z ᵥ* M = Pi.single 0 1 := by
    funext j
    rw [Matrix.vecMul, F.putLeft_dot, ← F.first]
    rcases F.cuts.surjective j with ⟨i | i, rfl⟩
    · change (∑ k, z k * H k i) = _
      rw [hz]
      by_cases hi : i = 0 <;> simp [hi]
    · simp [hz₁]
  have hr : M *ᵥ F.putRight z = Pi.single (Fin.last r) 1 := by
    funext j
    rw [Matrix.mulVec, F.dot_putRight, ← F.last]
    rcases F.cuts.surjective j with ⟨i | (i | i), rfl⟩
    · simp [right, hz₁]
    · change (∑ k, M (F.middle i) (F.right k) * z k) = _
      simp [hz₂]
    · change (∑ k, M (F.right i) (F.right k) * z k) = _
      simp_rw [ht, mul_comm (H _ _) _]
      rw [hz]
      by_cases hi : i = 0 <;> simp [hi]
  dsimp only
  change (Pi.single 0 1) ᵥ* M⁻¹ = _ ∧ M⁻¹ *ᵥ Pi.single (Fin.last r) 1 = _
  rw [← hl, ← hr, Matrix.vecMul_vecMul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
    Matrix.vecMul_one, Matrix.one_mulVec]
  exact ⟨rfl, rfl⟩

private theorem paired_read (z : Fin (s + 1) → E) (M : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    F.putLeft z ⬝ᵥ (M *ᵥ F.putRight z) =
      ∑ i, ∑ j, z i * z j * M (F.left i) (F.right j) := by
  rw [F.putLeft_dot]
  apply Finset.sum_congr rfl
  intro i _
  change z i * (M (F.left i) ⬝ᵥ F.putRight z) = _
  rw [F.dot_putRight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The native high-variable finite difference of `Zₙ` is exactly the same
head convolution in every positive period. -/
theorem Z_high_jet (hb : B.Valid) (hmono : StrictMono F.left)
    (h h' : ℤ → E) (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1)
    (hdet : (G B h 0).det ≠ 0) (hhead : ((G B h 0).submatrix F.left F.left).det ≠ 0)
    (n : ℤ) (hn : 0 < n) (hag : AgreeThrough (n * B.d + B.a + F.span) h h') :
    let row := ((G B h 0).submatrix F.left F.left)⁻¹ 0
    stream B h' true true n - stream B h true true n =
      ∑ i, ∑ j, row i * row j *
        (h' (n * B.d + B.a + B.cut (F.left i) + B.cut (F.left j)) -
          h (n * B.d + B.a + B.cut (F.left i) + B.cut (F.left j))) := by
  let t := Fin.last s
  let row := ((G B h 0).submatrix F.left F.left)⁻¹ 0
  have he : B.cut (Fin.last r) + B.a = B.d := by
    have q := F.mirror 0
    rw [F.first, F.last, hb.first] at q
    omega
  have reads := F.inverse_reads h hh hdet hhead
  have hL : C B h 0 ᵥ* (G B h 0)⁻¹ = F.putLeft row := by rw [C_zero hb hh h0]; exact reads.1
  have hR : (G B h 0)⁻¹ *ᵥ A B h (-1) = F.putRight row := by
    rw [A_neg_one hb hh h0, ite_eq_left he]; exact reads.2
  have hl (i) (hi : F.left t < i) : (C B h 0 ᵥ* (G B h 0)⁻¹) i = 0 := by
    rw [hL]
    rcases F.cuts.surjective i with ⟨j | j, rfl⟩
    · exact (not_lt_of_ge (hmono.monotone (Fin.le_last j)) hi).elim
    · simp [putLeft]
  have hr (i) (hi : i < F.right t) : ((G B h 0)⁻¹ *ᵥ A B h (-1)) i = 0 := by
    rw [hR]
    rcases F.cuts.surjective i with ⟨j | (j | j), rfl⟩
    · simp [putRight]
    · simp [putRight]
    · have hlt : B.cut (F.right j) < B.cut (F.right t) := hb.mono hi
      have hle : B.cut (F.left j) ≤ B.cut (F.left t) := (hb.mono.comp hmono).monotone (Fin.le_last j)
      have hj := F.cell_mirror j
      have ht := F.cell_mirror t
      omega
  have hidx : (n + 1) * (B.d : ℤ) + B.a - B.cut (F.right t) =
      n * B.d + B.a + F.span := by rw [F.cell_mirror, add_mul]; unfold span; dsimp [t]; ring
  rw [Z_high_response hb hn (F.left t) (F.right t) hl hr hag (hidx ▸ hag), hL, hR, F.paired_read]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply, G, Matrix.of_apply, F.cell_mirror]
  rw [show (n + 1) * (B.d : ℤ) + B.a + B.cut (F.left i) - (B.d - (B.cut (F.left j) : ℤ)) =
    n * B.d + B.a + B.cut (F.left i) + B.cut (F.left j) by ring]
  rfl

/-- The base interior response has the same two-sided cap and tied double
contraction (`eq:matched-zero`), now with the actual inverse head row. -/
theorem Z_zero_formula (hb : B.Valid) (h : ℤ → E) (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1)
    (hdet : (G B h 0).det ≠ 0) (hhead : ((G B h 0).submatrix F.left F.left).det ≠ 0) :
    let row := ((G B h 0).submatrix F.left F.left)⁻¹ 0
    stream B h true true 0 = h B.a - 2 * (∑ i, row i * h ((B.a : ℤ) + B.cut (F.left i))) +
      ∑ i, ∑ j, row i * row j * h ((B.a : ℤ) + B.cut (F.left i) + B.cut (F.left j)) := by
  let row := ((G B h 0).submatrix F.left F.left)⁻¹ 0
  have he : B.cut (Fin.last r) + B.a = B.d := by
    have q := F.mirror 0
    rw [F.first, F.last, hb.first] at q
    omega
  have reads := F.inverse_reads h hh hdet hhead
  have hL : C B h 0 ᵥ* (G B h 0)⁻¹ = F.putLeft row := by rw [C_zero hb hh h0]; exact reads.1
  have hR : (G B h 0)⁻¹ *ᵥ A B h (-1) = F.putRight row := by
    rw [A_neg_one hb hh h0, ite_eq_left he]; exact reads.2
  rw [Z_zero, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR,
    dotProduct_mulVec, hL, F.putLeft_dot, F.dot_putRight, dotProduct_mulVec, hL, F.paired_read]
  simp only [C, A, G, Matrix.of_apply, zero_mul, zero_add, one_mul, F.cell_mirror]
  simp_rw [show ∀ i, (B.d : ℤ) + B.a - (B.d - (B.cut (F.left i) : ℤ)) =
      B.a + (B.cut (F.left i) : ℤ) by intro i; ring,
    show ∀ i j, (B.d : ℤ) + B.a + B.cut (F.left i) - (B.d - (B.cut (F.left j) : ℤ)) =
      B.a + (B.cut (F.left i) : ℤ) + B.cut (F.left j) by intros; ring,
    mul_comm (h (_ + _)) (row _)]
  simp only [row, G, zero_mul, zero_add]
  ring


/-- One coordinate in the differentiated residue quotient, including the
denominator derivative. -/
noncomputable def wSlope (h : ℤ → E) (i : Fin B.d) : E :=
  matchedFirstDerivative F (fun t => PowerSeries.constantCoeff (periodTuple B.d h t))
    (Pi.single (some i) 1)

private theorem derivative_axis (h : ℤ → E) (i : Fin B.d) (c : E) :
    matchedFirstDerivative F (fun t => PowerSeries.constantCoeff (periodTuple B.d h t))
      (Pi.single (some i) c) = F.wSlope h i * c := by
  classical
  have hs (x : Option (Fin B.d) → E) (k : E) (p : MvPolynomial (Option (Fin B.d)) E) :
      residueDerivative x (Pi.single (some i) k) p =
        k * MvPolynomial.eval x (MvPolynomial.pderiv (some i) p) := by
    unfold residueDerivative
    rw [Fintype.sum_eq_single (some i)]
    · rw [Pi.single_eq_same]
    · intro j hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
  simp only [matchedFirstDerivative, wSlope, hs, one_mul]
  ring

/-- Increment exactly one physical complete generator. -/
private def bump (h : ℤ → E) (v : ℤ) (c : E) (j : ℤ) := h j + if j = v then c else 0

private theorem bump_agree (h : ℤ → E) (v : ℤ) (c : E) {k : ℤ} (hk : k < v) :
    AgreeThrough k h (bump h v c) := fun j hj => by simp [bump, (hj.trans_lt hk).ne]

private theorem bump_zero (h : ℤ → E) {v : ℤ} (hv : 0 < v) (c : E) :
    bump h v c 0 = h 0 := bump_agree h v c hv 0 le_rfl

private theorem bump_W (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d)
    (h : ℤ → E) (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1) (hd : (G B h 0).det ≠ 0)
    (n : ℕ) (hn : 0 < n) (i : Fin B.d) (c : E) :
    let H := bump h ((n : ℤ) * B.d + (i.val : ℤ)) c
    (stream B H true false (n + 1 : ℕ) - stream B H false true (n + 1 : ℕ)) -
      (stream B h true false (n + 1 : ℕ) - stream B h false true (n + 1 : ℕ)) = F.wSlope h i * c := by
  let v := (n : ℤ) * B.d + (i.val : ℤ)
  have hv : 0 < v := by
    have hd' : 0 < B.d := Nat.pos_of_ne_zero (fun e => by have := i.isLt; omega)
    dsimp [v]; positivity
  have ha := bump_agree h v c (show (n : ℤ) * B.d - 1 < v by dsimp [v]; omega)
  have hneg (j : ℤ) (hj : j < 0) : bump h v c j = 0 := by simp [bump, (hj.trans hv).ne, hh j hj]
  have hW := F.delayed_W hb he h (bump h v c) hh hneg h0 ((bump_zero h hv c).trans h0) hd n hn ha
  have hu : (fun t => PowerSeries.coeff n (periodTuple B.d (bump h v c) t) -
      PowerSeries.coeff n (periodTuple B.d h t)) = Pi.single (some i) c := by
    funext t
    cases t with
    | none => simp [periodTuple]
    | some j =>
      by_cases hij : j = i
      · subst j; simp [periodTuple, coeff_residueSeries, bump, v]
      · have hji : (j.val : ℤ) ≠ i.val := fun h => hij (Fin.ext (by exact_mod_cast h))
        simp [periodTuple, coeff_residueSeries, bump, v, hji, hij]
  dsimp only at hW ⊢
  rw [hu, F.derivative_axis] at hW
  exact hW

private theorem bump_Z (hb : B.Valid) (hmono : StrictMono F.left)
    (h : ℤ → E) (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1)
    (hd : (G B h 0).det ≠ 0) (hdJ : ((G B h 0).submatrix F.left F.left).det ≠ 0)
    (n : ℤ) (hn : 0 < n) (i : Fin B.d) (hi : (B.a : ℤ) + F.span < i.val) (c : E) :
    let H := bump h (n * B.d + (i.val : ℤ)) c
    stream B H true true n - stream B h true true n =
      F.highGradient (((G B h 0).submatrix F.left F.left)⁻¹ 0) i.val * c := by
  have he := F.Z_high_jet hb hmono h _ hh h0 hd hdJ n hn
    (bump_agree h (n * B.d + (i.val : ℤ)) c (by omega))
  dsimp only at he ⊢
  rw [he]
  dsimp only [highGradient]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases htest : (B.a : ℤ) + B.cut (F.left k) + B.cut (F.left j) = i.val
  · simp [bump, htest, show n * B.d + B.a + B.cut (F.left k) + B.cut (F.left j) =
      n * B.d + i.val by omega]
  · simp [bump, htest, show n * B.d + B.a + B.cut (F.left k) + B.cut (F.left j) ≠
      n * B.d + i.val by omega]

/-- In an open period, two high-coordinate increments solve both native
coefficients provided the base minor is nonzero. The simultaneous update
is supported in exactly the two indicated positions. -/
theorem solve_high_pair (hb : B.Valid) (hmono : StrictMono F.left)
    (h : ℤ → E) (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1)
    (hd : (G B h 0).det ≠ 0) (hdJ : ((G B h 0).submatrix F.left F.left).det ≠ 0)
    (n : ℕ) (hn : 0 < n) (i j : Fin B.d)
    (hi : (B.a : ℤ) + F.span < i.val) (hj : (B.a : ℤ) + F.span < j.val)
    (hm : let g := F.highGradient (((G B h 0).submatrix F.left F.left)⁻¹ 0)
      g i.val * F.wSlope h j - g j.val * F.wSlope h i ≠ 0)
    (z w : E) :
    ∃ h' : ℤ → E, (∀ k, k ≠ (n : ℤ) * B.d + i.val → k ≠ (n : ℤ) * B.d + j.val → h' k = h k) ∧
      stream B h' true true n = z ∧
      stream B h' true false (n + 1 : ℕ) - stream B h' false true (n + 1 : ℕ) = w := by
  let g := F.highGradient (((G B h 0).submatrix F.left F.left)⁻¹ 0)
  let f := F.wSlope h
  let z₀ := stream B h true true n
  let w₀ := stream B h true false (n + 1 : ℕ) - stream B h false true (n + 1 : ℕ)
  let D := g i.val * f j - g j.val * f i
  have hD : D ≠ 0 := hm
  let x := ((z - z₀) * f j - g j.val * (w - w₀)) / D
  let y := (g i.val * (w - w₀) - (z - z₀) * f i) / D
  let v := (n : ℤ) * B.d + i.val
  let u := (n : ℤ) * B.d + j.val
  let h₁ := bump h v x
  let h₂ := bump h₁ u y
  have he : B.cut (Fin.last r) + B.a = B.d := by
    have ht := F.mirror 0
    rw [F.first, F.last, hb.first] at ht
    omega
  have hle : (B.d : ℤ) ≤ (n : ℤ) * B.d := by
    simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ n by omega) (show (0 : ℤ) ≤ B.d by positivity)
  have hag : AgreeThrough (B.d : ℤ) h h₁ := bump_agree _ _ _ (by dsimp [v]; omega)
  have hG : G B h₁ 0 = G B h 0 := by
    ext k l; apply hag
    have := G_period_bound hb 0 k l
    simp only [zero_mul, zero_add, one_mul] at this ⊢
    omega
  have hbase : (fun t => PowerSeries.constantCoeff (periodTuple B.d h₁ t)) =
      (fun t => PowerSeries.constantCoeff (periodTuple B.d h t)) := by
    funext t
    cases t with
    | none => rfl
    | some t =>
      change h₁ ((0 * B.d + t.val : ℕ) : ℤ) = h ((0 * B.d + t.val : ℕ) : ℤ)
      apply hag; have := t.isLt; omega
  have hneg (k : ℤ) (hk : k < 0) : h₁ k = 0 := (hag k (by omega)).trans (hh k hk)
  have hunit : h₁ 0 = 1 := (hag 0 (by positivity)).trans h0
  have hz₁ := F.bump_Z hb hmono h hh h0 hd hdJ n (by exact_mod_cast hn) i hi x
  have hw₁ := F.bump_W hb he h hh h0 hd n hn i x
  have hz₂ := F.bump_Z hb hmono h₁ hneg hunit (by rwa [hG]) (by rwa [hG]) n
    (by exact_mod_cast hn) j hj y
  have hw₂ := F.bump_W hb he h₁ hneg hunit (by rwa [hG]) n hn j y
  rw [hG] at hz₂
  have hf₁ : F.wSlope h₁ j = f j := by unfold wSlope; rw [hbase]; rfl
  rw [hf₁] at hw₂
  refine ⟨h₂, fun k hki hkj => by simp [h₂, h₁, bump, v, u, hki, hkj], ?_, ?_⟩
  · have hsol : g i.val * x + g j.val * y = z - z₀ := by
      dsimp only [x,y]; field_simp [hD]; dsimp only [D]; ring
    change stream B h₁ true true n - z₀ = g i.val * x at hz₁
    change stream B h₂ true true n - stream B h₁ true true n = g j.val * y at hz₂
    linear_combination hz₁ + hz₂ + hsol
  · have hsol : f i * x + f j * y = w - w₀ := by
      dsimp only [x,y]; field_simp [hD]; dsimp only [D]; ring
    change (stream B h₁ true false _ - stream B h₁ false true _) - w₀ = f i * x at hw₁
    change (stream B h₂ true false _ - stream B h₂ false true _) -
      (stream B h₁ true false _ - stream B h₁ false true _) = f j * y at hw₂
    linear_combination hw₁ + hw₂ + hsol

/-- The degrees in one matched period, ordered for the two successive
linear solves. The fourth coordinate is a difference one degree later. -/
noncomputable def matchedRead (B : Period (r + 1)) (h : ℤ → E) (n : ℕ) : Fin 4 → E :=
  ![stream B h false false n, stream B h true false n, stream B h true true n,
    stream B h true false (n + 1 : ℕ) - stream B h false true (n + 1 : ℕ)]

private theorem base_data_congr (hb : B.Valid) (a b : ℤ → E) (he : AgreeThrough B.d a b) :
    G B b 0 = G B a 0 ∧ (∀ j : Fin B.d, F.wSlope b j = F.wSlope a j) := by
  constructor
  · ext i j
    apply he
    have := G_period_bound hb 0 i j
    simp only [zero_mul, zero_add, one_mul] at this ⊢
    omega
  · have hbase : (fun t => PowerSeries.constantCoeff (periodTuple B.d b t)) =
        (fun t => PowerSeries.constantCoeff (periodTuple B.d a t)) := by
      funext t
      cases t with
      | none => rfl
      | some t =>
        change b ((0 * B.d + t.val : ℕ) : ℤ) = a ((0 * B.d + t.val : ℕ) : ℤ)
        apply he
        have := t.isLt
        omega
    intro j
    unfold wSlope
    rw [hbase]

private theorem left_leading (hb : B.Valid) (hmono : StrictMono F.left) (h : ℤ → E)
    (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1) (hd : (G B h 0).det ≠ 0)
    (hdJ : ((G B h 0).submatrix F.left F.left).det ≠ 0) {k : ℤ} (hk : 0 < k)
    (h' : ℤ → E) (hag : AgreeThrough (k * B.d + B.a + F.span - 1) h h') :
    let t := k * B.d + B.a + F.span
    stream B h' true false k - stream B h true false k =
      -((G B h 0).submatrix F.left F.left)⁻¹ 0 (Fin.last s) * (h' t - h t) := by
  let z := ((G B h 0).submatrix F.left F.left)⁻¹ 0
  have hread : C B h 0 ᵥ* (G B h 0)⁻¹ = F.putLeft z := by
    rw [C_zero hb hh h0]; exact (F.inverse_reads h hh hd hdJ).1
  have hsup (i) (hi : F.left (Fin.last s) < i) : (C B h 0 ᵥ* (G B h 0)⁻¹) i = 0 := by
    rw [hread]
    rcases F.cuts.surjective i with ⟨j | j, rfl⟩
    · exact (not_lt_of_ge (hmono.monotone (Fin.le_last j)) hi).elim
    · simp [putLeft]
  have hp := P_leading_response hb hk (F.left (Fin.last s)) hsup hag
  rw [hread] at hp
  simpa [putLeft, left, span, z] using hp

private theorem read_stable (hb : B.Valid) (hmono : StrictMono F.left)
    (he : B.cut (Fin.last r) + B.a = B.d)
    (h h' : ℤ → E) (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1)
    (hd : (G B h 0).det ≠ 0) (hdJ : ((G B h 0).submatrix F.left F.left).det ≠ 0)
    (k : ℕ) (hk : 0 < k) (hag : AgreeThrough (((k : ℤ) + 1) * B.d) h h') :
    matchedRead B h' k = matchedRead B h k := by
  have hg := F.span_strict
  have hL : (B.a : ℤ) ≤ F.span := by exact_mod_cast (hb.cut_bounds (F.left (Fin.last s))).1
  have hkp : 0 < (k : ℤ) := by exact_mod_cast hk
  have hor (j : ℤ) (hj : j ≤ (k : ℤ) * B.d + B.a + 2 * F.span) : h' j = h j :=
    hag j (by rw [add_mul, one_mul]; omega)
  have hT := T_index_response hb (n := (k : ℤ)) (h := h) (h' := h') (fun j hj => hor j (by omega))
  have hP := F.left_leading hb hmono h hh h0 hd hdJ hkp h' (fun j hj => hor j (by omega))
  have hZ := F.Z_high_jet hb hmono h h' hh h0 hd hdJ k hkp (fun j hj => hor j (by omega))
  have hl (i : Fin (s + 1)) : B.cut (F.left i) ≤ F.span := (hb.mono.comp hmono).monotone (Fin.le_last i)
  have hW := F.delayed_W hb he h h' hh (fun j hj => (hor j (hj.le.trans (by positivity))).trans (hh j hj))
    h0 ((hor 0 (by positivity)).trans h0) hd k hk (fun j hj => hor j (by omega))
  have hΔ : (fun i => PowerSeries.coeff k (periodTuple B.d h' i) - PowerSeries.coeff k (periodTuple B.d h i)) = 0 := by
    funext i
    cases i with
    | none => simp [periodTuple]
    | some i =>
      simp only [periodTuple, coeff_residueSeries, Nat.cast_add, Nat.cast_mul]
      rw [hag _ (by rw [add_mul, one_mul]; have := i.isLt; omega), sub_self, Pi.zero_apply]
  dsimp only at hW hZ hP
  rw [hΔ] at hW
  simp [matchedFirstDerivative, residueDerivative] at hW
  rw [hor _ (by omega), sub_self] at hT
  rw [hor _ (by omega), sub_self, mul_zero] at hP
  have h0Z (i j : Fin (s + 1)) : h' ((k : ℤ) * B.d + B.a + B.cut (F.left i) + B.cut (F.left j)) =
      h ((k : ℤ) * B.d + B.a + B.cut (F.left i) + B.cut (F.left j)) := hor _ (by have := hl i; have := hl j; omega)
  simp only [h0Z, sub_self, mul_zero, Finset.sum_const_zero] at hZ
  funext t
  fin_cases t <;> first | exact sub_eq_zero.mp hT | exact sub_eq_zero.mp hP |
    exact sub_eq_zero.mp hZ | exact hW | exact sub_eq_zero.mp hW

/-- Once the actual base minor is known, all four coordinates in every
prescribed positive period can be set without disturbing earlier periods. -/
theorem prescribe_of_base_minor (hb : B.Valid) (hmono : StrictMono F.left)
    (h : ℤ → E) (hh : ∀ j < 0, h j = 0) (h0 : h 0 = 1)
    (hd : (G B h 0).det ≠ 0) (hdJ : ((G B h 0).submatrix F.left F.left).det ≠ 0)
    (htop : ((G B h 0).submatrix F.left F.left)⁻¹ 0 (Fin.last s) ≠ 0)
    (i j : Fin B.d) (hi : (B.a : ℤ) + F.span < i.val) (hj : (B.a : ℤ) + F.span < j.val)
    (hm : let g := F.highGradient (((G B h 0).submatrix F.left F.left)⁻¹ 0)
      g i.val * F.wSlope h j - g j.val * F.wSlope h i ≠ 0)
    (N : ℕ) (target : ℕ → Fin 4 → E) :
    ∃ b, AgreeThrough B.d h b ∧ ∀ k, 0 < k → k ≤ N → matchedRead B b k = target k := by
  have hL : (B.a : ℤ) ≤ F.span := by exact_mod_cast (hb.cut_bounds (F.left (Fin.last s))).1
  have hp := hb.pos
  have he : B.cut (Fin.last r) + B.a = B.d := by
    have ht := F.mirror 0
    rw [F.first, F.last, hb.first] at ht
    omega
  induction N with
  | zero => exact ⟨h, fun _ _ => rfl, fun k hk hle => by omega⟩
  | succ n ih =>
    obtain ⟨b, hbase, hbefore⟩ := ih
    let k := n + 1
    let t := (k : ℤ) * B.d
    let lo := t + B.a
    let mid := lo + F.span
    have hk : 0 < k := Nat.succ_pos _
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    have hle : (B.d : ℤ) ≤ t := by
      simpa [t] using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ k by omega) (show (0 : ℤ) ≤ B.d by positivity)
    have hl : t < lo := by dsimp [lo]; omega
    have hmid : lo < mid := by dsimp [mid]; omega
    let c₀ := target k 0 - stream B b false false k
    let b₁ := bump b lo c₀
    have hb₁ : AgreeThrough t b b₁ := bump_agree _ _ _ hl
    have hT := T_index_response hb (n := (k : ℤ)) hb₁
    change stream B b₁ false false k - stream B b false false k = b₁ lo - b lo at hT
    have hT₁ : stream B b₁ false false k = target k 0 := by simpa [b₁, bump, c₀] using hT
    have ha₁ : AgreeThrough B.d h b₁ := fun u hu => (hb₁ u (hu.trans hle)).trans (hbase u hu)
    have hg₁ := (F.base_data_congr hb h b₁ ha₁).1
    let th := ((G B h 0).submatrix F.left F.left)⁻¹ 0 (Fin.last s)
    let c₁ := (target k 1 - stream B b₁ true false k) / (-th)
    let b₂ := bump b₁ mid c₁
    have hP := F.left_leading hb hmono b₁ (fun u hu => (ha₁ u (by omega)).trans (hh u hu))
      ((ha₁ 0 (by positivity)).trans h0) (by rwa [hg₁]) (by rwa [hg₁]) hk' b₂
      (bump_agree _ _ _ (by change mid - 1 < mid; omega))
    have hP₂ : stream B b₂ true false k = target k 1 := by
      dsimp only at hP
      change _ = -_ * (b₂ mid - b₁ mid) at hP
      rw [hg₁] at hP
      have hstep : -th * c₁ = target k 1 - stream B b₁ true false k := by
        dsimp only [c₁]; field_simp [show th ≠ 0 from htop]
      have hx : b₂ mid - b₁ mid = c₁ := by simp [b₂, bump]
      rw [hx, hstep] at hP
      exact sub_left_inj.mp hP
    have hag₂ : AgreeThrough t b b₂ := fun u hu =>
      ((bump_agree b₁ mid c₁ (hl.trans hmid)) u hu).trans (hb₁ u hu)
    have ha₂ : AgreeThrough B.d h b₂ := fun u hu => (hag₂ u (hu.trans hle)).trans (hbase u hu)
    have ⟨hg₂, hf₂⟩ := F.base_data_congr hb h b₂ ha₂
    have hneg₂ (u : ℤ) (hu : u < 0) : b₂ u = 0 := (ha₂ u (by omega)).trans (hh u hu)
    have hunit₂ : b₂ 0 = 1 := (ha₂ 0 (by positivity)).trans h0
    obtain ⟨b₃, hs, hz, hw⟩ := F.solve_high_pair hb hmono b₂ hneg₂ hunit₂
      (by rwa [hg₂]) (by rwa [hg₂]) k hk i j hi hj (by simpa only [hg₂, hf₂] using hm)
      (target k 2) (target k 3)
    have hpre : AgreeThrough mid b₂ b₃ := fun u hu => hs u (by dsimp [mid,lo,t] at hu; omega)
      (by dsimp [mid,lo,t] at hu; omega)
    have hpre' : AgreeThrough lo b₁ b₃ := fun u hu =>
      (hpre u (hu.trans hmid.le)).trans (bump_agree _ _ _ hmid u hu)
    have hT₃ := T_index_response hb (n := (k : ℤ)) (fun u (hu : u ≤ t) => hpre' u (hu.trans hl.le))
    have hP₃ := F.left_leading hb hmono b₂ hneg₂ hunit₂ (by rwa [hg₂]) (by rwa [hg₂]) hk' b₃
      (fun u hu => hpre u (by change u ≤ mid - 1 at hu; omega))
    change _ = b₃ lo - b₁ lo at hT₃
    rw [hpre' lo le_rfl, sub_self] at hT₃
    change _ = _ * (b₃ mid - b₂ mid) at hP₃
    rw [hpre mid le_rfl, sub_self, mul_zero] at hP₃
    have hag₃ : AgreeThrough t b b₃ := fun u hu => (hpre u (hu.trans (hl.trans hmid).le)).trans (hag₂ u hu)
    refine ⟨b₃, fun u hu => (hag₃ u (hu.trans hle)).trans (hbase u hu), fun l hl' hln => ?_⟩
    rcases eq_or_lt_of_le hln with rfl | hlt
    · funext a
      fin_cases a <;> first | exact (sub_eq_zero.mp hT₃).trans hT₁ |
        exact (sub_eq_zero.mp hP₃).trans hP₂ | exact hz | exact hw
    · have hg := (F.base_data_congr hb h b hbase).1
      refine (F.read_stable hb hmono he b b₃ (fun u hu => (hbase u (by omega)).trans (hh u hu))
        ((hbase 0 (by positivity)).trans h0) (by rwa [hg]) (by rwa [hg]) _ hl'
        (fun u hu => hag₃ u (hu.trans ?_))).trans (hbefore _ hl' (by omega))
      exact mul_le_mul_of_nonneg_right (by dsimp [k]; omega) (by positivity)

private theorem map_firstNumerator {E' : Type*} [Field E'] (f : E →+* E') :
    MvPolynomial.map f (F.dvd_formalNumerator E).choose = (F.dvd_formalNumerator E').choose := by
  refine mul_left_cancel₀ (MvPolynomial.X_ne_zero (R := E') (none : Option (Fin B.d))) ?_
  rw [← (F.dvd_formalNumerator E').choose_spec]
  have H := congrArg (MvPolynomial.map (σ := Option (Fin B.d)) f) (F.dvd_formalNumerator E).choose_spec
  change MvPolynomial.map f (matchedNumerator B (MvPolynomial.X none) (fun i => MvPolynomial.X (some i))) =
    MvPolynomial.map f (MvPolynomial.X none * (F.dvd_formalNumerator E).choose) at H
  rw [map_matchedNumerator, map_mul, MvPolynomial.map_X] at H
  have hy : MvPolynomial.map (σ := Option (Fin B.d)) f ∘ (fun i => MvPolynomial.X (some i)) =
      fun i => MvPolynomial.X (some i) := funext fun _ => MvPolynomial.map_X ..
  rw [hy] at H
  exact H.symm

private theorem map_formalDen {E' : Type*} [Field E'] (f : E →+* E') :
    MvPolynomial.map f (formalDenominator E B) = formalDenominator E' B := by
  let g := MvPolynomial.map (σ := Option (Fin B.d)) f
  change g (residueMatrix B _ _).det = _
  rw [g.map_det, map_residueMatrix]
  have hy : g ∘ (fun i => MvPolynomial.X (some i)) = fun i => MvPolynomial.X (some i) :=
    funext fun _ => MvPolynomial.map_X ..
  rw [hy, show g (MvPolynomial.X none) = MvPolynomial.X none from MvPolynomial.map_X ..]
  rfl

end Interior

section Chart

open MvPolynomial
open SkewCofactorIndependence

private abbrev ChartRing := MvPolynomial ℤ (LaurentPolynomial K)
private abbrev ChartField := FractionRing ChartRing
private noncomputable abbrev inc : ChartRing →+* ChartField := algebraMap _ _
private noncomputable abbrev intoChart : MvPolynomial ℤ (Polynomial K) →+* ChartRing :=
  MvPolynomial.map Polynomial.toLaurent
private noncomputable abbrev parameter : ChartRing := MvPolynomial.C (LaurentPolynomial.T 1)
private noncomputable abbrev invParameter : ChartRing := MvPolynomial.C (LaurentPolynomial.T (-1))

private theorem parameter_mul : parameter * invParameter = 1 := by
  rw [← MvPolynomial.C_mul, ← LaurentPolynomial.T_add]
  norm_num

private noncomputable def chartRead (v : ℤ) : ChartRing :=
  if v = B.a then invParameter else intoChart (highLetters B.a F.span B.d completeFrac v)

private noncomputable def chartPoly : CompleteRing →+* ChartRing :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ChartRing) fun j : ℕ+ => F.chartRead (j : ℤ)

private theorem chartRead_complete (hb : B.Valid) (v : ℤ) : F.chartPoly (complete v) = F.chartRead v := by
  rcases lt_trichotomy v 0 with h | rfl | h
  · have ha := hb.pos
    simp [chartRead, show v ≠ (B.a : ℤ) by omega, complete_of_neg h, highLetters,
      show ¬ (B.a : ℤ) + F.span < v by omega, completeFrac_of_neg h]
  · have ha := hb.pos
    simp [chartRead, show (0 : ℤ) ≠ B.a by omega, highLetters, show ¬ (B.a : ℤ) + F.span < 0 by omega]
  · let i : ℕ+ := ⟨v.toNat, by omega⟩
    have he : (i : ℤ) = v := Int.toNat_of_nonneg h.le
    rw [← he, complete_nat, chartPoly, MvPolynomial.eval₂Hom_X']

private theorem diag_ne (hb : B.Valid) : completeFrac B.a ≠ 0 := by
  let p : ℕ+ := ⟨B.a, hb.pos⟩
  change toFrac (complete (p : ℕ)) ≠ 0
  rw [toFrac_ne_zero, complete_nat]
  exact MvPolynomial.X_ne_zero _

/-- Returning the independent reciprocal parameter to the physical inverse
letter gives a section on the raw polynomial ring. Thus no relation has been
introduced by passing to the chart. -/
private theorem chartPoly_injective (hb : B.Valid) : Function.Injective F.chartPoly := by
  let t := Units.mk0 (completeFrac B.a) (diag_ne hb)
  let coeffBack := LaurentPolynomial.eval₂ (RingHom.id K) t⁻¹
  let back : ChartRing →+* K := MvPolynomial.eval₂Hom coeffBack completeFrac
  have he (v : ℤ) : back (F.chartRead v) = completeFrac v := by
    unfold chartRead
    split
    · rename_i h
      rw [h]
      simp [back, invParameter, coeffBack, t]
    · unfold highLetters
      split <;> simp [back, intoChart, MvPolynomial.eval₂Hom_X', coeffBack]
  have hb' : back.comp F.chartPoly = toFrac := by
    apply MvPolynomial.ringHom_ext
    · intro q
      change back (F.chartPoly (MvPolynomial.C q)) = _
      rw [chartPoly, MvPolynomial.eval₂Hom_C]
      exact RingHom.congr_fun (Subsingleton.elim (back.comp (algebraMap ℚ ChartRing))
        (toFrac.comp MvPolynomial.C)) q
    · intro j
      change back (F.chartPoly (MvPolynomial.X j)) = _
      rw [chartPoly, MvPolynomial.eval₂Hom_X', he]
      change toFrac (complete (j : ℕ)) = _
      rw [complete_nat]
  exact Function.Injective.of_comp (f := back) (show Function.Injective (back ∘ F.chartPoly) from
    fun _ _ h => toFrac_injective (by change (back.comp F.chartPoly) _ = (back.comp F.chartPoly) _ at h; rwa [hb'] at h))

private noncomputable def chartMap (hb : B.Valid) : K →+* ChartField :=
  IsLocalization.lift (g := inc.comp F.chartPoly) (fun p : nonZeroDivisors CompleteRing => by
    apply isUnit_iff_ne_zero.mpr
    exact (map_ne_zero_iff (inc.comp F.chartPoly) ((IsFractionRing.injective ChartRing ChartField).comp
      (F.chartPoly_injective hb))).2 (nonZeroDivisors.ne_zero p.2))

private theorem chartMap_complete (hb : B.Valid) (v : ℤ) :
    F.chartMap hb (completeFrac v) = inc (F.chartRead v) := by
  change F.chartMap hb (algebraMap CompleteRing K (complete v)) = _
  rw [chartMap, IsLocalization.lift_eq, RingHom.comp_apply, F.chartRead_complete hb]

private theorem cleared_in_chart (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d) :
    let y := highLetters B.a F.span B.d completeFrac
    let w := atInfinityNumerator B y (MvPolynomial.C Polynomial.X)
    let q := (atInfinityMatrix B y (MvPolynomial.C Polynomial.X)).det ^ 2
    inc (intoChart q) * inc invParameter ^ 2 *
      (F.chartMap hb (stream B completeFrac true false 1) - F.chartMap hb (stream B completeFrac false true 1)) =
      inc (intoChart w) := by
  let f := F.chartMap hb
  let g := inc.comp intoChart
  let y := highLetters B.a F.span B.d completeFrac
  let a := (B.a : ℤ)
  have hdiag : f (completeFrac a) = inc invParameter := by rw [F.chartMap_complete hb, chartRead, ite_eq_left rfl]
  have hτ : f (completeFrac a)⁻¹ = g (MvPolynomial.C Polynomial.X) := by
    rw [map_inv₀, hdiag]
    simp only [g, RingHom.comp_apply, intoChart, MvPolynomial.map_C, Polynomial.toLaurent_X]
    exact inv_eq_of_mul_eq_one_left (by rw [← map_mul, parameter_mul, map_one])
  have hraw (v : ℤ) (hv : v ≠ a) : f (completeFrac v) = g (y v) := by
    rw [F.chartMap_complete hb, chartRead, ite_eq_right hv]
    rfl
  have hG : atInfinityMatrix B (f ∘ completeFrac) (g (MvPolynomial.C Polynomial.X)) =
      atInfinityMatrix B (g ∘ y) (g (MvPolynomial.C Polynomial.X)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [atInfinityMatrix, G]
    · have hn : (B.a : ℤ) + B.cut i - B.cut j ≠ a := by
        intro e
        apply hij (hb.mono.injective (by dsimp [a] at e; omega))
      simp [atInfinityMatrix, G, hij, hraw _ hn]
  have hA : A B (f ∘ completeFrac) 0 = A B (g ∘ y) 0 := by
    funext i
    apply hraw
    have hi := hb.cut_bounds i
    have hp := hb.pos
    dsimp [a]; omega
  have hC : BoundaryBoard.C B (f ∘ completeFrac) 1 = BoundaryBoard.C B (g ∘ y) 1 := by
    funext i
    apply hraw
    have hi := hb.cut_bounds i
    have hp := hb.pos
    dsimp [a]; omega
  have hG₁ : G B (f ∘ completeFrac) 1 = G B (g ∘ y) 1 := by
    ext i j
    apply hraw
    have hi := hb.cut_bounds i
    have hj := hb.cut_bounds j
    have hp := hb.pos
    dsimp [a]; omega
  have H := congrArg f (F.W_one_cleared hb he)
  dsimp only at H ⊢
  simp only [map_mul, map_pow, map_sub, f.map_det, map_atInfinityMatrix, map_atInfinityNumerator] at H
  change f (completeFrac B.a)⁻¹ = _ at hτ
  rw [hτ, hdiag, hG] at H
  change g ((atInfinityMatrix B y (MvPolynomial.C Polynomial.X)).det ^ 2) * _ ^ 2 * (_ - _) =
    g (atInfinityNumerator B y _)
  rw [map_pow, g.map_det (atInfinityMatrix B y _), map_atInfinityMatrix, map_atInfinityNumerator g B y _]
  unfold atInfinityNumerator inverseContraction at H ⊢
  rw [hG, hA, hC, hG₁] at H
  exact H


private noncomputable def basePull : MvPolynomial (Option (Fin B.d)) ℚ →+* ChartRing :=
  MvPolynomial.eval₂Hom (algebraMap ℚ ChartRing) (fun t => t.elim 0 (fun i : Fin B.d => F.chartRead i.val))

private noncomputable abbrev numeratorQ := (F.dvd_formalNumerator ℚ).choose
private noncomputable abbrev denomQ (B : Period (r + 1)) := formalDenominator ℚ B

private theorem partial_pull (i : Fin B.d) (hi : (B.a : ℤ) + F.span < i.val)
    (p : MvPolynomial (Option (Fin B.d)) ℚ) :
    pderiv (i.val : ℤ) (F.basePull p) = F.basePull (pderiv (some i) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [basePull, MvPolynomial.eval₂Hom_C, pderiv_C, map_zero]
    change pderiv (i.val : ℤ) (MvPolynomial.C _) = _
    exact pderiv_C
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    have hX : pderiv (i.val : ℤ) (F.basePull (X j)) = F.basePull (pderiv (some i) (X j)) := by
      cases j with
      | none => simp [basePull]
      | some j =>
        by_cases hji : j = i
        · subst j
          have hscope : (B.a : ℤ) + F.span < i.val ∧ (i.val : ℤ) < B.d := ⟨hi, by exact_mod_cast i.isLt⟩
          have hne : i.val ≠ B.a := by omega
          simp [basePull, chartRead, highLetters, hscope, hne, intoChart]
        · have hne : (j.val : ℤ) ≠ i.val := fun e => hji (Fin.ext (by exact_mod_cast e))
          rw [pderiv_X_of_ne (show (some j : Option (Fin B.d)) ≠ some i by simpa using hji), map_zero]
          simp only [basePull, MvPolynomial.eval₂Hom_X', Option.elim_some, chartRead]
          split
          · exact pderiv_C
          · unfold highLetters
            split
            · simpa only [intoChart, MvPolynomial.map_X] using (pderiv_X_of_ne hne :
                pderiv (i.val : ℤ) (X (j.val : ℤ) : ChartRing) = 0)
            · simp [intoChart]
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp, hX]

private noncomputable def nativePull (p : MvPolynomial (Option (Fin B.d)) ℚ) : K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun t => t.elim 0 fun i : Fin B.d => completeFrac i.val) p

private theorem chartMap_pull (hb : B.Valid) (p : MvPolynomial (Option (Fin B.d)) ℚ) :
    F.chartMap hb (nativePull p) = inc (F.basePull p) := by
  have he : (F.chartMap hb).comp (MvPolynomial.eval₂Hom (algebraMap ℚ K)
      (fun t : Option (Fin B.d) => t.elim 0 fun i => completeFrac i.val)) = inc.comp F.basePull := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [basePull, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact RingHom.congr_fun (Subsingleton.elim ((F.chartMap hb).comp (algebraMap ℚ K))
        (inc.comp (algebraMap ℚ ChartRing))) c
    · intro j
      cases j <;> simp [basePull, F.chartMap_complete hb]
  exact RingHom.congr_fun he p

private theorem vector_evalQ (p : MvPolynomial (Option (Fin B.d)) ℚ) :
    MvPolynomial.eval (fun t => PowerSeries.constantCoeff (periodTuple B.d completeFrac t))
      (MvPolynomial.map (algebraMap ℚ K) p) = nativePull p := by
  rw [MvPolynomial.eval_map]
  have h : (fun t => PowerSeries.constantCoeff (periodTuple B.d completeFrac t)) =
      (fun t : Option (Fin B.d) => t.elim 0 fun i => completeFrac i.val) := by
    funext t
    cases t with
    | none => exact PowerSeries.constantCoeff_X
    | some i => simp [periodTuple, residueSeries]
  rw [h]
  rfl

private theorem native_den (hb : B.Valid) : nativePull (denomQ B) ≠ 0 := by
  rw [← vector_evalQ, map_formalDen]
  let f := periodTuple B.d completeFrac
  have hc : (PowerSeries.constantCoeff (R := K)).comp (MvPolynomial.aeval f).toRingHom =
      MvPolynomial.eval (fun i => PowerSeries.constantCoeff (f i)) := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp
  rw [← hc]
  change PowerSeries.constantCoeff (MvPolynomial.aeval f (formalDenominator K B)) ≠ 0
  rw [formalDenominator_constant hb _ (fun _ h => completeFrac_of_neg h)]
  exact G_zero_det_ne_zero hb

private theorem native_w_eq (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d) :
    stream B completeFrac true false 1 - stream B completeFrac false true 1 =
      nativePull F.numeratorQ / nativePull (denomQ B) := by
  rw [F.first_W_quotient hb he completeFrac (fun _ h => completeFrac_of_neg h) completeFrac_zero
    (G_zero_det_ne_zero hb)]
  rw [← F.map_firstNumerator (algebraMap ℚ K), ← map_formalDen (B := B) (algebraMap ℚ K),
    vector_evalQ, vector_evalQ, div_eq_mul_inv]

private theorem native_wSlope_cleared (hb : B.Valid) (i : Fin B.d) :
    nativePull (denomQ B) ^ 2 * F.wSlope completeFrac i =
      nativePull (denomQ B) * nativePull (pderiv (some i) F.numeratorQ) -
      nativePull F.numeratorQ * nativePull (pderiv (some i) (denomQ B)) := by
  have hs (x : Option (Fin B.d) → K) (p : MvPolynomial (Option (Fin B.d)) K) :
      residueDerivative x (Pi.single (some i) 1) p = MvPolynomial.eval x (pderiv (some i) p) := by
    classical
    unfold residueDerivative
    rw [Fintype.sum_eq_single (some i)]
    · simp
    · intro j hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
  unfold wSlope matchedFirstDerivative
  dsimp only
  simp only [hs, ← F.map_firstNumerator (algebraMap ℚ K), ← map_formalDen (B := B) (algebraMap ℚ K),
    pderiv_map, vector_evalQ]
  have hq := native_den (B := B) hb
  change nativePull (denomQ B) ^ 2 * ((_ - (nativePull F.numeratorQ * (nativePull (denomQ B))⁻¹) * _) *
    (nativePull (denomQ B))⁻¹) = _
  field_simp [hq]

private theorem chart_w_partial (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d)
    (i : Fin B.d) (hi : (B.a : ℤ) + F.span < i.val) :
    let y := highLetters B.a F.span B.d completeFrac
    let w := atInfinityNumerator B y (MvPolynomial.C Polynomial.X)
    let q := (atInfinityMatrix B y (MvPolynomial.C Polynomial.X)).det ^ 2
    inc (intoChart (quotientPartial i.val w q)) =
      inc invParameter ^ 2 * inc (intoChart q) ^ 2 * F.chartMap hb (F.wSlope completeFrac i) := by
  let y := highLetters B.a F.span B.d completeFrac
  let w := atInfinityNumerator B y (MvPolynomial.C Polynomial.X)
  let q := (atInfinityMatrix B y (MvPolynomial.C Polynomial.X)).det ^ 2
  let W := intoChart w
  let Q := intoChart q
  let p := F.basePull F.numeratorQ
  let d := F.basePull (denomQ B)
  let f := F.chartMap hb
  have hd : inc d ≠ 0 := by
    rw [← F.chartMap_pull hb]
    exact map_ne_zero_iff f f.injective |>.2 (native_den hb)
  have hc : W * d = invParameter ^ 2 * Q * p := by
    apply IsFractionRing.injective ChartRing ChartField
    change inc (W * d) = inc (_ * Q * p)
    rw [map_mul, map_mul, map_mul, map_pow]
    have h := F.cleared_in_chart hb he
    dsimp only at h
    rw [← map_sub, F.native_w_eq hb he, map_div₀, F.chartMap_pull hb, F.chartMap_pull hb] at h
    change inc Q * inc invParameter ^ 2 * (inc p / inc d) = inc W at h
    field_simp [hd] at h
    linear_combination -h
  let D := pderiv (i.val : ℤ) (R := LaurentPolynomial K)
  have dh := congrArg D hc
  have hz : pderiv (i.val : ℤ) (invParameter ^ 2) = 0 := by
    change pderiv _ ((MvPolynomial.C _ : ChartRing) ^ 2) = 0
    rw [← map_pow, pderiv_C]
  change pderiv _ (_ * _) = pderiv _ (_ * _ * _) at dh
  simp only [pderiv_mul, hz, zero_mul, zero_add] at dh
  have cross : d ^ 2 * (Q * D W - W * D Q) = invParameter ^ 2 * Q ^ 2 * (d * D p - p * D d) := by
    linear_combination (Q * d) * dh - (Q * D d + d * D Q) * hc
  have hnat := congrArg f (F.native_wSlope_cleared hb i)
  have hmap (a : MvPolynomial (Option (Fin B.d)) ℚ) : f (nativePull a) = inc (F.basePull a) :=
    F.chartMap_pull hb a
  simp only [map_mul, map_sub, map_pow, hmap] at hnat
  have hl := F.partial_pull i hi F.numeratorQ
  have hr := F.partial_pull i hi (denomQ B)
  change D p = _ at hl
  change D d = _ at hr
  rw [← hl, ← hr] at hnat
  have hform := congrArg inc cross
  simp only [map_mul, map_sub, map_pow] at hform
  change inc d ^ 2 * f (F.wSlope completeFrac i) = inc d * inc (D p) - inc p * inc (D d) at hnat
  rw [← hnat] at hform
  have hJ : intoChart (quotientPartial i.val w q) = Q * D W - W * D Q := by
    simp only [intoChart, quotientPartial, map_sub, map_mul, pderiv_map, Q, D, W]
  dsimp only
  rw [hJ, map_sub, map_mul, map_mul]
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  linear_combination hform

private theorem native_head (hb : B.Valid) (hmono : StrictMono F.left)
    (hc : ∀ i : Fin s, B.cut (F.left i.succ) ≤ B.cut (F.left i.castSucc) + B.a) :
    let H := (G B completeFrac 0).submatrix F.left F.left
    H.det ≠ 0 ∧ H⁻¹ 0 (Fin.last s) ≠ 0 := by
  let J := initialComponent hb F.left hmono F.first hc
  have hH : (G B completeFrac 0).submatrix F.left F.left = componentMatrix J := by
    ext i j
    change completeFrac (0 * B.d + B.a + B.cut (F.left i) - B.cut (F.left j)) =
      completeFrac ((B.cut (F.left i) : ℤ) - (B.cut (F.left j) - B.a))
    congr 1; ring
  dsimp only
  rw [hH]
  exact ⟨det_componentMatrix_ne_zero J, component_corner_ne_zero J⟩

private theorem map_highGradient {A D : Type*} [CommRing A] [CommRing D]
    (f : A →+* D) (row : Fin (s + 1) → A) (j : ℤ) :
    f (F.highGradient row j) = F.highGradient (f ∘ row) j := by
  unfold highGradient
  simp only [map_sum, apply_ite f, map_mul, map_zero, Function.comp_apply]

private theorem chart_head_gradient (hb : B.Valid) (hmono : StrictMono F.left) :
    let H := (G B completeFrac 0).submatrix F.left F.left
    ∃ c : ChartField, ∀ j, inc (intoChart (MvPolynomial.C (F.highGradient (F.clearedHead 0) j))) =
      c * F.chartMap hb (F.highGradient (H⁻¹ 0) j) := by
  let f := F.chartMap hb
  let e : Polynomial K →+* ChartField := inc.comp (MvPolynomial.C.comp Polynomial.toLaurent)
  let H := (G B completeFrac 0).submatrix F.left F.left
  let M := atInfinityMatrix B (Polynomial.C ∘ completeFrac) Polynomial.X
  let v := inc parameter
  have hparam : v * f (completeFrac B.a) = 1 := by
    rw [F.chartMap_complete hb, chartRead, ite_eq_left rfl]
    change inc parameter * inc invParameter = 1
    rw [← map_mul, parameter_mul, map_one]
  have heX : e Polynomial.X = v := by simp [e,v,parameter]
  have hm : e.mapMatrix (M.submatrix F.left F.left) = v • f.mapMatrix H := by
    ext i j
    change e (M (F.left i) (F.left j)) = v * f (H i j)
    by_cases hij : i = j
    · subst j
      simpa [M, H, atInfinityMatrix, G] using hparam.symm
    · have hne := (hb.mono.comp hmono).injective.ne hij
      have hij' := hmono.injective.ne hij
      let u := (B.a : ℤ) + B.cut (F.left i) - B.cut (F.left j)
      have hsmall : u ≤ F.span := by
        have h1 : B.cut (F.left i) ≤ F.span := (hb.mono.comp hmono).monotone (Fin.le_last i)
        have h2 := hb.cut_bounds (F.left j)
        dsimp [u]; omega
      have hna : u ≠ B.a := by
        intro hx; apply hne; change B.cut (F.left i) = B.cut (F.left j)
        dsimp [u] at hx; omega
      have hraw : f (completeFrac u) = e (Polynomial.C (completeFrac u)) := by
        simp [f, F.chartMap_complete hb, chartRead, hna, highLetters,
          show ¬ (B.a : ℤ) + F.span < u by omega, e, intoChart]
      simp only [M,H,atInfinityMatrix,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,
        smul_eq_mul, Matrix.one_apply_ne hij', mul_zero, sub_zero, zero_add,
        Matrix.submatrix_apply, G, Matrix.of_apply, zero_mul, zero_add, Function.comp_apply, map_mul, heX]
      exact congrArg (v * ·) hraw.symm
  have hz : e.mapMatrix F.clearedHead = v ^ s • f.mapMatrix H.adjugate := by
    change e.mapMatrix (M.submatrix F.left F.left).adjugate = _
    rw [e.map_adjugate, hm, Matrix.adjugate_smul, f.map_adjugate]
    simp only [Fintype.card_fin, Nat.add_sub_cancel]
  have hd : H.det ≠ 0 := G_zero_submatrix_det_ne_zero hb _ hmono
  let c := v ^ s * f H.det
  have hrow (i) : e (F.clearedHead 0 i) = c * f (H⁻¹ 0 i) := by
    have he := congrArg (fun N : Matrix (Fin (s + 1)) (Fin (s + 1)) ChartField => N 0 i) hz
    change e (F.clearedHead 0 i) = v ^ s * f (H.adjugate 0 i) at he
    rw [he, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, map_mul, map_inv₀]
    have hn := (map_ne_zero_iff f f.injective).2 hd
    dsimp only [c]
    field_simp [hn]
  refine ⟨c ^ 2, fun j => ?_⟩
  rw [show ∀ z, inc (intoChart (MvPolynomial.C z)) = e z by intro z; simp [e, intoChart],
    F.map_highGradient e, F.map_highGradient f]
  unfold highGradient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp [hrow]
  ring

/-- The minor of the actual physical interior gradient and of the actual
delayed slope, not merely of their leading polynomial parts. -/
theorem native_high_minor (hb : B.Valid) (hmono : StrictMono F.left)
    (hc : ∀ i : Fin s, B.cut (F.left i.succ) ≤ B.cut (F.left i.castSucc) + B.a)
    (hn : ∃ u, cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) u ≠ 0) :
    let H := (G B completeFrac 0).submatrix F.left F.left
    let g := F.highGradient (H⁻¹ 0)
    ∃ i j : Fin B.d, (B.a : ℤ) + F.span < i.val ∧ (B.a : ℤ) + F.span < j.val ∧
      g i.val * F.wSlope completeFrac j - g j.val * F.wSlope completeFrac i ≠ 0 := by
  let p := (B.a : ℤ) + 2 * F.span
  obtain ⟨j,hj,hjd,_,hm⟩ := F.high_minor hb hmono hc hn
  have hp' := F.span_strict
  have hL : (B.a : ℤ) ≤ F.span := by exact_mod_cast (hb.cut_bounds (F.left (Fin.last s))).1
  have ha := hb.pos
  let i' : Fin B.d := ⟨p.toNat, by dsimp [p]; omega⟩
  let j' : Fin B.d := ⟨j.toNat, by omega⟩
  have hi : (i'.val : ℤ) = p := by dsimp [i',p]; omega
  have hj' : (j'.val : ℤ) = j := by dsimp [j']; omega
  have hiz : (B.a : ℤ) + F.span < i'.val := by rw [hi]; dsimp [p]; omega
  have hjz : (B.a : ℤ) + F.span < j'.val := hj' ▸ hj
  refine ⟨i',j',hiz,hjz,?_⟩
  have he : B.cut (Fin.last r) + B.a = B.d := by
    have h := F.mirror 0
    rw [F.first,F.last,hb.first] at h
    omega
  let z := F.highGradient (F.clearedHead 0)
  let g := F.highGradient (((G B completeFrac 0).submatrix F.left F.left)⁻¹ 0)
  let y := highLetters B.a F.span B.d completeFrac
  let w := atInfinityNumerator B y (MvPolynomial.C Polynomial.X)
  let q := (atInfinityMatrix B y (MvPolynomial.C Polynomial.X)).det ^ 2
  let J (k : ℤ) := quotientPartial k w q
  let f := F.chartMap hb
  let scale := inc invParameter ^ 2 * inc (intoChart q) ^ 2
  change MvPolynomial.C (z p) * J j - MvPolynomial.C (z j) * J p ≠ 0 at hm
  rw [← hi, ← hj'] at hm
  let embed := inc.comp intoChart
  have hinj : Function.Injective embed := (IsFractionRing.injective ChartRing ChartField).comp
    (MvPolynomial.map_injective _ Polynomial.toLaurent_injective)
  have hdet := (map_ne_zero_iff embed hinj).2 hm
  obtain ⟨c,hz⟩ := F.chart_head_gradient hb hmono
  intro hzero
  apply hdet
  change inc (intoChart (_ * _ - _ * _)) = _
  simp only [map_sub, map_mul]
  rw [hz, hz]
  have hwi : inc (intoChart (J i'.val)) = scale * f (F.wSlope completeFrac i') :=
    F.chart_w_partial hb he i' hiz
  have hwj : inc (intoChart (J j'.val)) = scale * f (F.wSlope completeFrac j') :=
    F.chart_w_partial hb he j' hjz
  rw [hwi, hwj]
  have h := congrArg f hzero
  simp only [map_zero, map_sub, map_mul] at h
  linear_combination (c * scale) * h

/-- In a nonpalindromic matched board the exceptional difference is genuinely
nonzero in the native rational function field. -/
theorem W_one_ne_zero (hb : B.Valid) (hmono : StrictMono F.left)
    (hc : ∀ i : Fin s, B.cut (F.left i.succ) ≤ B.cut (F.left i.castSucc) + B.a)
    (hn : ∃ u, cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) u ≠ 0) :
    stream B completeFrac true false 1 - stream B completeFrac false true 1 ≠ 0 := by
  let y := highLetters B.a F.span B.d completeFrac
  let w := atInfinityNumerator B y (MvPolynomial.C Polynomial.X)
  have he : B.cut (Fin.last r) + B.a = B.d := by
    have h := F.mirror 0
    rw [F.first,F.last,hb.first] at h
    omega
  obtain ⟨j,_,_,_,hj⟩ := F.high_minor hb hmono hc hn
  have hw : w ≠ 0 := by
    intro hz
    apply hj
    dsimp only [quotientPartial]
    change _ * (_ * pderiv j w - w * _) - _ * (_ * pderiv _ w - w * _) = 0
    simp [hz]
  have h := F.cleared_in_chart hb he
  dsimp only at h
  intro hz
  rw [← map_sub, hz, map_zero, mul_zero] at h
  exact (map_ne_zero_iff (inc.comp intoChart) ((IsFractionRing.injective ChartRing ChartField).comp
    (MvPolynomial.map_injective _ Polynomial.toLaurent_injective))).2 hw h.symm

end Chart

section Prescription

variable {E : Type*} [Field E]

include F in
/-- In the matched case the actual first difference belongs to the base
alphabet; changing any letter above its period cannot change the exception. -/
theorem W_one_of_agree (hb : B.Valid) (he : B.cut (Fin.last r) + B.a = B.d) (a b : ℤ → E)
    (hh : ∀ j < 0, a j = 0) (h0 : a 0 = 1) (hd : (G B a 0).det ≠ 0)
    (hag : AgreeThrough B.d a b) : stream B b true false 1 - stream B b false true 1 =
      stream B a true false 1 - stream B a false true 1 := by
  have hneg (j : ℤ) (hj : j < 0) : b j = 0 := (hag j (by omega)).trans (hh j hj)
  have hg := (base_blocks hb hag).1
  have hbase : (fun i => PowerSeries.constantCoeff (periodTuple B.d b i)) =
      (fun i => PowerSeries.constantCoeff (periodTuple B.d a i)) := by
    funext i; cases i with
    | none => rfl
    | some i =>
      change b ((0 * B.d + i.val : ℕ) : ℤ) = a ((0 * B.d + i.val : ℕ) : ℤ)
      apply hag; have := i.isLt; omega
  rw [F.first_W_quotient hb he a hh h0 hd,
    F.first_W_quotient hb he b hneg ((hag 0 (by positivity)).trans h0) (by rwa [hg])]
  simp only [hbase]

private theorem residue_single {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L]
    (i : ι) (z : ι → L) (p : MvPolynomial ι L) :
    residueDerivative z (Pi.single i 1) p = MvPolynomial.eval z (MvPolynomial.pderiv i p) := by
  unfold residueDerivative
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj; simp [Pi.single_eq_of_ne hj]

private theorem slope_extension (f : K →+* E) (i : Fin B.d) :
    F.wSlope (f ∘ completeFrac) i = f (F.wSlope completeFrac i) := by
  have hx (t : Option (Fin B.d)) :
      PowerSeries.constantCoeff (periodTuple B.d (f ∘ completeFrac) t) =
        f (PowerSeries.constantCoeff (periodTuple B.d completeFrac t)) := by
    cases t with
    | none => simp [periodTuple]
    | some j => rfl
  let y := fun i => PowerSeries.constantCoeff (periodTuple B.d completeFrac i)
  have hEval (p : MvPolynomial (Option (Fin B.d)) K) :
      MvPolynomial.eval (f ∘ y) (MvPolynomial.map f p) = f (MvPolynomial.eval y p) := by
    rw [MvPolynomial.eval_map]
    exact (MvPolynomial.eval₂_comp f y p).symm
  have hD (p : MvPolynomial (Option (Fin B.d)) K) :
      residueDerivative (f ∘ y) (Pi.single (some i) 1) (MvPolynomial.map f p) =
        f (residueDerivative y (Pi.single (some i) 1) p) := by
    rw [residue_single (some i) (f ∘ y) (MvPolynomial.map f p), residue_single (some i) y p,
      MvPolynomial.pderiv_map, hEval]
  unfold wSlope
  rw [funext hx]
  change matchedFirstDerivative F (f ∘ y) (Pi.single (some i) 1) =
    f (matchedFirstDerivative F y (Pi.single (some i) 1))
  unfold matchedFirstDerivative
  dsimp only
  rw [← F.map_firstNumerator f, ← map_formalDen (B := B) f]
  simp only [hD, hEval, map_mul, map_sub, map_inv₀]

/-- Prescribe all finite positive periods on a signed alphabet extending the
actual physical base. In particular the only exceptional read is the actual
first difference, never an assumed or a free coefficient. -/
theorem matched_prescription (hb : B.Valid) (hmono : StrictMono F.left)
    (hc : ∀ i : Fin s, B.cut (F.left i.succ) ≤ B.cut (F.left i.castSucc) + B.a)
    (hn : ∃ u, cutDefect (interiorCutSet B) ((B.d : ℤ) - 2 * B.a) u ≠ 0)
    (f : K →+* E) (N : ℕ) (target : ℕ → Fin 4 → E) :
    ∃ b, AgreeThrough B.d (f ∘ completeFrac) b ∧
      ∀ k, 0 < k → k ≤ N → matchedRead B b k = target k := by
  let H := (G B completeFrac 0).submatrix F.left F.left
  have hd := F.native_head hb hmono hc
  change H.det ≠ 0 ∧ H⁻¹ 0 (Fin.last s) ≠ 0 at hd
  have hH : (G B (f ∘ completeFrac) 0).submatrix F.left F.left = f.mapMatrix H := rfl
  have hdet : (f.mapMatrix H).det ≠ 0 := by
    rw [← f.map_det]; exact (map_ne_zero_iff f f.injective).2 hd.1
  have hrow : (f.mapMatrix H)⁻¹ = f.mapMatrix H⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.1), map_one]
  obtain ⟨i,j,hi,hj,hm⟩ := F.native_high_minor hb hmono hc hn
  apply F.prescribe_of_base_minor hb hmono (f ∘ completeFrac) (fun j hj => by simp [completeFrac_of_neg hj])
    (by simp) (map_base_inverse f hb).1 (hH ▸ hdet) _ i j hi hj _ N target
  · rw [hH, hrow]
    exact (map_ne_zero_iff f f.injective).2 hd.2
  · dsimp only
    rw [hH, hrow, F.slope_extension f i, F.slope_extension f j]
    change F.highGradient (f ∘ H⁻¹ 0) i.val * f (F.wSlope completeFrac j) -
      F.highGradient (f ∘ H⁻¹ 0) j.val * f (F.wSlope completeFrac i) ≠ 0
    rw [← F.map_highGradient, ← F.map_highGradient, ← map_mul, ← map_mul, ← map_sub]
    exact (map_ne_zero_iff f f.injective).2 hm

end Prescription
end FacingHeads

end SkewRibbonThickening.BoundaryResponse
