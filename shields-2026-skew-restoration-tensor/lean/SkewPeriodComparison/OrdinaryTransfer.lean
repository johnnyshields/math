-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/OrdinaryTransfer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/OrdinaryTransfer.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/OrdinaryTransfer.lean (dependency closure of the cell admission)
import SkewPeriodComparison.EmptySourceMixed
import CornerGluing.IntegralSchur
import CornerGluing.IntegralCofactor
import SkewRibbonPeriod.Empty.SeamWords
import SkewMarkedFactor.MixedBoundary
import SkewGluing.Coding.Ordinary
import SkewRibbonPeriod.Geometry.CompositeCoding
import SkewRibbonPeriod.Core.LastWindow
import SkewRibbonPeriod.Coincident.Chart.BetaWindow
import SkewRibbonPeriod.Response.DetDerivation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Ordinary row-power transfer at a private cut

The determinant part of `lem:ordinary-transfer`: truncating the Toeplitz symbol
recovers the finite middle elimination. At width zero the right cap is a single
row; its series and the left maximal minors give the scalar transfer. The low
incoming correction is contracted before choosing the coefficient field.
-/

namespace SkewPeriodComparison.OrdinaryTransfer

open Matrix MvPolynomial
open scoped BigOperators Matrix

noncomputable section

section Offset

variable {A : Type*} [CommRing A]

/-- The actual residue channel with index `i`, with the usual convention at `h₀`. -/
def residue (h : ℤ → A) (p : ℕ) (i : Fin p) : PowerSeries A :=
  PowerSeries.mk fun n => h ((n : ℤ) * p + i.val)

/-- A symbol entry before separating complete indices by their residues. -/
def offset (h : ℤ → A) (p : ℕ) (b : ℤ) : PowerSeries A :=
  PowerSeries.mk fun n => h ((n : ℤ) * p + b)

private theorem coeff_offset (h : ℤ → A) (p : ℕ) (b : ℤ) (n : ℕ) :
    (offset h p b).coeff n = h ((n : ℤ) * p + b) := PowerSeries.coeff_mk _ _

theorem offset_negative (h : ℤ → A) (hz : ∀ b < 0, h b = 0) {p : ℕ} (i : Fin p) :
    offset h p ((i.val : ℤ) - p) = PowerSeries.X * residue h p i := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
      have hi := i.isLt
      have hn : (i.val : ℤ) - p < 0 := by omega
      simp [coeff_offset, hz _ hn]
  | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_offset, residue, PowerSeries.coeff_mk]
      congr 1
      push_cast
      ring

theorem offset_wrapped (h : ℤ → A) {p : ℕ} (i : Fin p) :
    PowerSeries.X * offset h p ((p : ℤ) + i.val) =
      residue h p i - PowerSeries.C (h i.val) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [residue]
  | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, coeff_offset, map_sub, residue, PowerSeries.coeff_mk]
      simp only [PowerSeries.coeff_C, Nat.succ_ne_zero, ite_false, sub_zero]
      congr 1
      push_cast
      ring

/-- The non-wrapping offset uses at most the parameter and a single residue; no low
coefficient is taken out of the actual series. -/
private theorem offset_of_small (h : ℤ → A) (hz : ∀ b < 0, h b = 0)
    {p : ℕ} {b : ℤ} (hl : -(p : ℤ) < b) (hr : b < p) :
    ∃ i : Fin p, offset h p b = residue h p i ∨
      offset h p b = PowerSeries.X * residue h p i := by
  by_cases hb : 0 ≤ b
  · let i : Fin p := ⟨b.toNat, by omega⟩
    refine ⟨i, Or.inl ?_⟩
    have hi : (i.val : ℤ) = b := by dsimp [i]; omega
    change offset h p b = offset h p (i.val : ℤ)
    rw [hi]
  · let i : Fin p := ⟨(b + p).toNat, by omega⟩
    have hi : (i.val : ℤ) - p = b := by dsimp [i]; omega
    exact ⟨i, Or.inr (hi ▸ offset_negative h hz i)⟩

end Offset

section Caps

variable {A : Type*} [CommRing A] {v : ℕ}

/-- The signed maximal minors of the rectangular left cap (expansion along row zero). -/
def leftCofactor (L : Matrix (Fin v) (Fin (v + 1)) A) (j : Fin (v + 1)) : A :=
  (-1) ^ j.val * (L.submatrix id j.succAbove).det

/-- Insert the sole right-cap row before the left rows. This order will also be used
in the finite Schur complement. -/
def prependRow {β : Type*} (L : Matrix (Fin v) β A) (r : β → A) :
    Matrix (Fin (v + 1)) β A := fun i j => Fin.cases (r j) (fun k => L k j) i

omit [CommRing A] in
@[simp] theorem prependRow_zero {β : Type*} (L : Matrix (Fin v) β A) (r : β → A) (j : β) :
    prependRow L r 0 j = r j := rfl

omit [CommRing A] in
@[simp] theorem prependRow_succ {β : Type*} (L : Matrix (Fin v) β A) (r : β → A)
    (i : Fin v) (j : β) : prependRow L r i.succ j = L i j := rfl

theorem det_prependRow (L : Matrix (Fin v) (Fin (v + 1)) A) (r : Fin (v + 1) → A) :
    (prependRow L r).det = ∑ j, leftCofactor L j * r j := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hm : (prependRow L r).submatrix Fin.succ j.succAbove = L.submatrix id j.succAbove := by
    ext i k
    rfl
  rw [hm]
  change (-1 : A) ^ j.val * r j * _ = _
  unfold leftCofactor
  ring

/-- The contraction of a retained left-cap row against the minor vector is zero. -/
theorem leftCofactor_contract_row (L : Matrix (Fin v) (Fin (v + 1)) A) (i : Fin v) :
    ∑ j, leftCofactor L j * L i j = 0 := by
  rw [← det_prependRow]
  exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by rfl)

end Caps

section Toeplitz

variable {A ι β : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]

/-- Finite lower-triangular Toeplitz truncation. The within-block states are not
ordered or assumed nonempty. -/
def toeplitz (M : Matrix ι ι (PowerSeries A)) (n : ℕ) :
    Matrix (Fin n × ι) (Fin n × ι) A :=
  fun i j => if j.1.val ≤ i.1.val then (M i.2 j.2).coeff (i.1.val - j.1.val) else 0

/-- Coefficients with degree strictly below `n`, in increasing order of degree. -/
def truncate (U : Matrix ι β (PowerSeries A)) (n : ℕ) : Matrix (Fin n × ι) β A :=
  fun i j => (U i.2 j).coeff i.1.val

/-- The determinant of the finite middle board is a power of the *actual* diagonal block. -/
theorem det_toeplitz (M : Matrix ι ι (PowerSeries A)) (n : ℕ) :
    (toeplitz M n).det = (M.map PowerSeries.constantCoeff).det ^ n := by
  classical
  have ht : (toeplitz M n).BlockTriangular (fun i => OrderDual.toDual i.1) := by
    intro i j hij
    have h : i.1.val < j.1.val := hij
    exact ite_eq_right (not_le_of_gt h)
  rw [ht.det_fintype]
  have hb (a : (Fin n)ᵒᵈ) : ((toeplitz M n).toSquareBlock
      (fun i => OrderDual.toDual i.1) a).det = (M.map PowerSeries.constantCoeff).det := by
    let e : ι ≃ {x : Fin n × ι // OrderDual.toDual x.1 = a} :=
      { toFun := fun j => ⟨(OrderDual.ofDual a, j), rfl⟩
        invFun := fun j => j.val.2
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨j, k⟩, hj⟩
          have ha : j = OrderDual.ofDual a := hj
          subst j
          rfl }
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext i j
    simp [e, Matrix.toSquareBlock_def, toeplitz, PowerSeries.coeff_zero_eq_constantCoeff]
  simp [hb]

private theorem coeff_mul_trunc (f g : PowerSeries A) {i n : ℕ} (hi : i < n) :
    (f * g).coeff i = ∑ j : Fin n,
      if j.val ≤ i then f.coeff (i - j.val) * g.coeff j.val else 0 := by
  rw [mul_comm f g, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => g.coeff a * f.coeff b),
    Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      if j ≤ i then f.coeff (i - j) * g.coeff j else 0)]
  calc
    _ = ∑ j ∈ Finset.range (i + 1),
        if j ≤ i then f.coeff (i - j) * g.coeff j else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_left (by have := Finset.mem_range.mp hj; omega), mul_comm]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      rw [ite_eq_right (by have := mt Finset.mem_range.mpr hj; omega)]

omit [DecidableEq ι] in
/-- Truncating symbol multiplication is exactly multiplication by the finite middle matrix. -/
theorem truncate_mul (M : Matrix ι ι (PowerSeries A)) (U : Matrix ι β (PowerSeries A))
    (n : ℕ) : truncate (M * U) n = toeplitz M n * truncate U n := by
  ext i b
  simp only [truncate, Matrix.mul_apply, map_sum, Fintype.sum_prod_type]
  simp_rw [coeff_mul_trunc _ _ i.1.isLt]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    by_cases hj : j.val ≤ i.1.val <;> simp [toeplitz, hj]

/-- The outgoing symbol starts at degree one. Thus at degree `n` the product uses
exactly the `n` retained middle blocks, not a putative block at index `n`. -/
def outgoing (Q : Matrix Unit ι (PowerSeries A)) (n : ℕ) : Matrix Unit (Fin n × ι) A :=
  fun _ j => (Q () j.2).coeff (n - j.1.val)

omit [DecidableEq ι] in
private theorem coeff_outgoing_mul (Q : Matrix Unit ι (PowerSeries A))
    (hQ : ∀ k, (Q () k).coeff 0 = 0) (U : Matrix ι β (PowerSeries A)) (n : ℕ) (b : β) :
    ((Q * U) () b).coeff n = (outgoing Q n * truncate U n) () b := by
  simp only [Matrix.mul_apply, map_sum, Fintype.sum_prod_type]
  simp_rw [coeff_mul_trunc _ _ (Nat.lt_succ_self n)]
  simp_rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, le_refl, ite_true, Nat.sub_self, hQ, zero_mul, add_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    have hj : j.val ≤ n := Nat.le_of_lt j.isLt
    simp [outgoing, truncate, hj]

end Toeplitz

section EmptyCap

variable {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι] {v : ℕ}

/-- Finite width-zero board with the middle moved first. The row before the left cap
is the sole right-cap row. Columns after the middle are the left columns. -/
def emptyCapBoard (L : Matrix (Fin v) (Fin (v + 1)) A)
    (M : Matrix ι ι (PowerSeries A)) (P : Matrix ι (Fin (v + 1)) (PowerSeries A))
    (Q : Matrix Unit ι (PowerSeries A)) (C : Fin (v + 1) → PowerSeries A)
    (n : ℕ) : Matrix ((Fin n × ι) ⊕ Fin (v + 1)) ((Fin n × ι) ⊕ Fin (v + 1)) A :=
  Matrix.fromBlocks (toeplitz M n) (truncate P n)
    (prependRow 0 (outgoing Q n ())) (prependRow L (fun j => (C j).coeff n))

/-- Eliminating the finite middle block gives exactly the corresponding coefficient
of the inverse-symbol transfer, with no inverse of a cap minor. -/
theorem det_emptyCapBoard (L : Matrix (Fin v) (Fin (v + 1)) A)
    (M : Matrix ι ι (PowerSeries A)) (P U : Matrix ι (Fin (v + 1)) (PowerSeries A))
    (Q : Matrix Unit ι (PowerSeries A)) (C : Fin (v + 1) → PowerSeries A)
    (hU : M * U = P) (hQ : ∀ k, (Q () k).coeff 0 = 0)
    (hM : IsUnit ((M.map PowerSeries.constantCoeff).det)) (n : ℕ) :
    (emptyCapBoard L M P Q C n).det = (M.map PowerSeries.constantCoeff).det ^ n *
      ((∑ j, PowerSeries.C (leftCofactor L j) * (C j - (Q * U) () j)).coeff n) := by
  let T := toeplitz M n
  have ht : IsUnit T.det := by rw [det_toeplitz]; exact hM.pow _
  let : Invertible T := ((Matrix.isUnit_iff_isUnit_det T).mpr ht).invertible
  have hT : T * truncate U n = truncate P n := by rw [← truncate_mul, hU]
  have hsolve : ⅟T * truncate P n = truncate U n := by
    rw [← hT, ← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
  unfold emptyCapBoard
  rw [Matrix.det_fromBlocks₁₁, Matrix.mul_assoc, hsolve, det_toeplitz]
  have hcap : prependRow L (fun j => (C j).coeff n) -
      prependRow 0 (outgoing Q n ()) * truncate U n =
        prependRow L (fun j => (C j - (Q * U) () j).coeff n) := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · change (C j).coeff n - (outgoing Q n * truncate U n) () j =
        (C j - (Q * U) () j).coeff n
      rw [map_sub, coeff_outgoing_mul Q hQ U]
    · simp [Matrix.sub_apply, Matrix.mul_apply]
  rw [hcap, det_prependRow, map_sum]
  simp only [PowerSeries.coeff_C_mul]

end EmptyCap

section MixedCorrection

variable {R : Type*} [CommRing R] {v p : ℕ}

private theorem deriv_leftCofactor_zero {K A : Type*}
    [CommRing K] [CommRing A] [Algebra K A] (D : Derivation K A A)
    (L : Matrix (Fin v) (Fin (v + 1)) A)
    (hrows : ∀ i, (∀ j, D (L i j) = 0) ∨ ∃ k ≠ i, ∀ j, D (L i j) = L k j)
    (j : Fin (v + 1)) : D (leftCofactor L j) = 0 := by
  let T := L.submatrix id j.succAbove
  change D ((-1 : A) ^ j.val * T.det) = 0
  have hsign : D ((-1 : A) ^ j.val) = 0 := by simp [Derivation.leibniz_pow]
  rw [Derivation.leibniz, hsign, smul_zero, add_zero, smul_eq_mul]
  suffices hT : D T.det = 0 by rw [hT, mul_zero]
  rw [SkewRibbonPeriod.Response.derivation_det_row]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases hrows i with hz | ⟨k, hk, he⟩
  · apply Matrix.det_eq_zero_of_row_eq_zero i
    intro t
    rw [Matrix.updateRow_self]
    exact hz (j.succAbove t)
  · apply Matrix.det_zero_of_row_eq hk.symm
    funext t
    rw [Matrix.updateRow_self, Matrix.updateRow_ne hk]
    exact he (j.succAbove t)

/-- A cofactor using the whole left prefix is Hall-fixed if each shifted row is
negative or still belongs to that prefix. The argument works over every characteristic. -/
theorem hall_leftCofactor_zero {s : ℕ} (hs : 0 < s)
    (l : Fin v → ℤ) (c : Fin (v + 1) → ℤ) (hc : ∀ j, 0 ≤ c j)
    (hclosed : ∀ i, l i - s < 0 ∨ ∃ k, l k = l i - s)
    (j : Fin (v + 1)) :
    hallDerivationR (R := R) s
      (leftCofactor (Matrix.of fun i j => hallGen (R := R) (l i - c j)) j) = 0 := by
  apply deriv_leftCofactor_zero
  intro i
  have hentry (t : Fin (v + 1)) :
      hallDerivationR (R := R) s (hallGen (l i - c t)) = hallGen (l i - s - c t) := by
    rw [hallDerivationR_hallGen hs]
    congr 1
    ring
  rcases hclosed i with hh | ⟨k, hk⟩
  · exact Or.inl fun t => (hentry t).trans (hallGen_of_neg (by have := hc t; omega))
  · have hki : k ≠ i := by intro e; subst k; omega
    exact Or.inr ⟨k, hki, fun t => by
      change hallDerivationR s (hallGen (l i - c t)) = hallGen (l k - c t)
      rw [hentry, hk]⟩

/-- At width zero, a wrapped incoming correction is constant at `x = P`, and
is annihilated by the left minor vector at `x > P` when `x - P` is a retained row. -/
theorem empty_incoming_correction {A : Type*} [CommRing A]
    (h : ℤ → A) (h₀ : h 0 = 1) (hneg : ∀ b < 0, h b = 0)
    (l : Fin v → ℤ) (c : Fin (v + 1) → ℤ)
    (hc : ∀ j, 0 ≤ c j) {x : ℤ} (hx : (p : ℤ) ≤ x)
    (hrow : (p : ℤ) < x → ∃ i, l i = x - p) :
    let L : Matrix (Fin v) (Fin (v + 1)) A := Matrix.of fun i j => h (l i - c j)
    (∑ j, leftCofactor L j * h (x - p - c j)) =
      if x = p then ∑ j, leftCofactor L j * (if c j = 0 then 1 else 0) else 0 := by
  dsimp only
  split_ifs with he
  · refine Finset.sum_congr rfl fun j _ => ?_
    have he' : x - p - c j = -c j := by omega
    rw [he']
    by_cases hj : c j = 0
    · simp [hj, h₀]
    · rw [ite_eq_right hj, hneg _ (by have := hc j; omega)]
  · obtain ⟨i, hi⟩ := hrow (lt_of_le_of_ne hx (Ne.symm he))
    simpa only [Matrix.of_apply, hi] using
      (leftCofactor_contract_row (Matrix.of fun i j => h (l i - c j)) i)

/-- For positive width as well, the only possibly high finite correction contracts
to a repeated row; below the cut it involves only indices at most the mark width. -/
theorem hall_incoming_correction_zero {s w : ℕ} (hws : w < s)
    (l : Fin v → ℤ) (c : Fin (v + 1) → ℤ) (hc : ∀ j, 0 ≤ c j)
    (hclosed : ∀ i, l i - s < 0 ∨ ∃ k, l k = l i - s)
    {x : ℤ} (hrow : (p : ℤ) + w < x → ∃ i, l i = x - p) :
    let L : Matrix (Fin v) (Fin (v + 1)) (MvPolynomial ℕ+ R) :=
      Matrix.of fun i j => hallGen (l i - c j)
    hallDerivationR (R := R) s (∑ j, leftCofactor L j * hallGen (x - p - c j)) = 0 := by
  dsimp only
  by_cases hx : (p : ℤ) + w < x
  · obtain ⟨i, hi⟩ := hrow hx
    have hz := leftCofactor_contract_row
      (Matrix.of fun i j => hallGen (R := R) (l i - c j)) i
    simp only [Matrix.of_apply, hi] at hz
    rw [hz, map_zero]
  · rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Derivation.leibniz, hall_leftCofactor_zero (R := R) (by omega) l c hc hclosed,
      hallDerivationR_hallGen (by omega), hallGen_of_neg (by have := hc j; omega),
      smul_zero, smul_zero, add_zero]

/-- The signed maximal minors of the right cap are fixed by any Hall shift
larger than its width. The transposed cap has the left-cofactor convention. -/
theorem hall_rightCofactor_zero {s w z : ℕ} (hws : w < s)
    (x : Fin (z + 1) → ℤ) (y : Fin z → ℤ)
    (hwidth : ∀ i j, x i - y j ≤ (w : ℤ)) (i : Fin (z + 1)) :
    hallDerivationR (R := R) s
      (leftCofactor (Matrix.of fun j i => hallGen (R := R) (x i - y j)) i) = 0 := by
  apply deriv_leftCofactor_zero
  intro j
  left
  intro i
  change hallDerivationR s (hallGen (x i - y j)) = 0
  rw [hallDerivationR_hallGen (by omega),
    hallGen_of_neg (by have := hwidth i j; omega)]

end MixedCorrection

section Rational

variable {A : Type*} [Field A] (S : Subfield A) {p : ℕ}

/-- Evaluate the parameter variable and the residue variables in the actual series ring. -/
def residueEval (h : ℤ → A) :
    MvPolynomial (Option (Fin p)) S →+* PowerSeries A :=
  MvPolynomial.eval₂Hom (PowerSeries.C.comp S.subtype) (fun
    | none => PowerSeries.X
    | some i => residue h p i)

local notation "Ply" => MvPolynomial (Option (Fin p)) S

/-- The evaluation into Laurent series, using the same parameter and actual residue
series as the Hall-tail chain rule. -/
def laurentEval (h : ℤ → A) : Ply →ₐ[S] LaurentSeries A :=
  MvPolynomial.aeval (fun
    | none => HahnSeries.single 1 1
    | some i => HahnSeries.ofPowerSeries ℤ A (residue h p i))

theorem ofPowerSeries_residueEval (h : ℤ → A) (F : Ply) :
    HahnSeries.ofPowerSeries ℤ A (residueEval S h F) = laurentEval S h F := by
  induction F using MvPolynomial.induction_on with
  | C a =>
      simp [residueEval, laurentEval, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        HahnSeries.ofPowerSeries_C]
      rfl
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
      rw [map_mul, map_mul, map_mul, hf]
      cases i <;> simp [residueEval, laurentEval, HahnSeries.ofPowerSeries_X]

/-- The cross-multiplied transfer identity gives the Laurent quotient once its
actual denominator is known to have nonzero constant coefficient. -/
theorem laurent_fraction (h : ℤ → A) (P Q : Ply) (G : PowerSeries A)
    (hG : residueEval S h Q * G = residueEval S h P)
    (hQ : PowerSeries.constantCoeff (residueEval S h Q) ≠ 0) :
    laurentEval S h Q ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ A G = laurentEval S h P / laurentEval S h Q := by
  have hps : residueEval S h Q ≠ 0 := by
    intro he
    exact hQ (by simp [he])
  have hn : laurentEval S h Q ≠ 0 := by
    rw [← ofPowerSeries_residueEval]
    exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hps
  refine ⟨hn, (eq_div_iff hn).mpr ?_⟩
  have h := congrArg (HahnSeries.ofPowerSeries ℤ A) hG
  rw [map_mul, ofPowerSeries_residueEval, ofPowerSeries_residueEval] at h
  simpa only [mul_comm] using h

/-- The reciprocal used for the vertical empty gauge swaps the numerator and
denominator, and its new denominator is nonzero because the normalized series is a unit. -/
theorem laurent_fraction_inverse (h : ℤ → A) (P Q : Ply) (G : (PowerSeries A)ˣ)
    (hG : HahnSeries.ofPowerSeries ℤ A (↑G : PowerSeries A) =
      laurentEval S h P / laurentEval S h Q) :
    laurentEval S h P ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ A (↑G⁻¹ : PowerSeries A) =
        laurentEval S h Q / laurentEval S h P := by
  let e := HahnSeries.ofPowerSeries ℤ A
  have hm : e (↑G⁻¹ : PowerSeries A) * e (↑G : PowerSeries A) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hn : e (↑G : PowerSeries A) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hm
    exact zero_ne_one hm
  have hinv : e (↑G⁻¹ : PowerSeries A) = (e (↑G : PowerSeries A))⁻¹ :=
    ((eq_div_iff hn).mpr hm).trans (one_div _)
  have hP : laurentEval S h P ≠ 0 := by
    intro hzero
    exact hn (by simp [e, hG, hzero])
  exact ⟨hP, by rw [show HahnSeries.ofPowerSeries ℤ A (↑G⁻¹ : PowerSeries A) =
    (HahnSeries.ofPowerSeries ℤ A (↑G : PowerSeries A))⁻¹ from hinv, hG, inv_div]⟩


private theorem eval_small_offset (h : ℤ → A) (hz : ∀ b < 0, h b = 0)
    {b : ℤ} (hl : -(p : ℤ) < b) (hr : b < p) :
    ∃ f : Ply, residueEval S h f = offset h p b := by
  obtain ⟨i, hi | hi⟩ := offset_of_small h hz hl hr
  · exact ⟨MvPolynomial.X (some i), by simpa [residueEval] using hi.symm⟩
  · exact ⟨MvPolynomial.X none * MvPolynomial.X (some i),
      by simpa [residueEval] using hi.symm⟩

/-- One multiplication by the parameter clears every offset denominator. Only the
single wrap correction `h_(b-p)` can remain. -/
private theorem eval_wrapped_offset (h : ℤ → A) (hz : ∀ b < 0, h b = 0)
    {b : ℤ} (hl : -(p : ℤ) < b) (hr : b < 2 * (p : ℤ)) :
    ∃ f : Ply, residueEval S h f =
      PowerSeries.X * offset h p b + PowerSeries.C (h (b - p)) := by
  by_cases hb : b < p
  · obtain ⟨f, hf⟩ := eval_small_offset S h hz hl hb
    have he : h (b - p) = 0 := hz _ (by omega)
    refine ⟨MvPolynomial.X none * f, ?_⟩
    rw [map_mul, hf, he, map_zero, add_zero]
    simp [residueEval]
  · let i : Fin p := ⟨(b - p).toNat, by omega⟩
    have hi : (i.val : ℤ) = b - p := by dsimp [i]; omega
    have hb' : (p : ℤ) + i.val = b := by omega
    refine ⟨MvPolynomial.X (some i), ?_⟩
    have he := offset_wrapped h i
    rw [hb', hi] at he
    rw [he, sub_add_cancel]
    simp [residueEval]

/-- Contract first, then clear the offset denominators. Individual low incoming
entries need not belong to the coefficient field. -/
private theorem eval_contracted_offset {γ : Type*} [Fintype γ]
    (h : ℤ → A) (hz : ∀ b < 0, h b = 0)
    (b : γ → ℤ) (hb : ∀ j, -(p : ℤ) < b j ∧ b j < 2 * (p : ℤ))
    (lam : γ → S) (c : S)
    (hc : ∑ j, (lam j : A) * h (b j - p) = c) :
    ∃ f : Ply, residueEval S h f =
      PowerSeries.X * ∑ j, PowerSeries.C (lam j : A) * offset h p (b j) := by
  classical
  choose f hf using fun j => eval_wrapped_offset (p := p) S h hz (hb j).1 (hb j).2
  have hC (x : S) : residueEval (p := p) S h (MvPolynomial.C x) = PowerSeries.C (x : A) := by
    simp [residueEval]
  refine ⟨(∑ j, MvPolynomial.C (lam j) * f j) - MvPolynomial.C c, ?_⟩
  simp only [map_sub, map_sum, map_mul, hC, hf]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hsum : (∑ j, PowerSeries.C (lam j : A) * PowerSeries.C (h (b j - p))) =
      PowerSeries.C (c : A) := by
    simp only [← map_mul, ← map_sum, hc]
  rw [hsum, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun j _ => by ring

section Evaluation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℕ}

/-- The contracted incoming column. Keeping this contraction outside the inverse
has the same effect as eliminating the middle before applying the minor vector. -/
def contractedColumn (W : Matrix ι (Fin (v + 1)) (PowerSeries A))
    (lam : Fin (v + 1) → A) : Matrix ι Unit (PowerSeries A) :=
  fun i _ => ∑ j, PowerSeries.C (lam j) * W i j

/-- The contracted cross entry viewed as a one-by-one matrix. -/
def contractedCross (C : Fin (v + 1) → PowerSeries A) (lam : Fin (v + 1) → A) :
    Matrix Unit Unit (PowerSeries A) :=
  fun _ _ => ∑ j, PowerSeries.C (lam j) * C j

omit [DecidableEq ι] in
private theorem mul_contractedColumn {κ : Type*} (M : Matrix κ ι (PowerSeries A))
    (W : Matrix ι (Fin (v + 1)) (PowerSeries A)) (lam : Fin (v + 1) → A) :
    M * contractedColumn W lam = contractedColumn (M * W) lam := by
  apply Matrix.ext
  intro i j
  simp only [contractedColumn, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The scalar in the width-zero determinant gluing formula. -/
def capTransfer (U : Matrix ι (Fin (v + 1)) (PowerSeries A))
    (Q : Matrix Unit ι (PowerSeries A)) (C : Fin (v + 1) → PowerSeries A)
    (lam : Fin (v + 1) → A) : PowerSeries A :=
  ∑ j, PowerSeries.C (lam j) * (C j - (Q * U) () j)

/-- The inverse-symbol formula as a fraction with its *actual* constant determinant.
The two cleared columns both carry the same factor `t`; this gives a numerator for
`t` times the scalar transfer without adding `t` to the denominator. -/
theorem eval_capTransfer (h : ℤ → A)
    (M : Matrix ι ι (PowerSeries A))
    (P U : Matrix ι (Fin (v + 1)) (PowerSeries A))
    (Q : Matrix Unit ι (PowerSeries A)) (C : Fin (v + 1) → PowerSeries A)
    (lam : Fin (v + 1) → A)
    (hU : M * U = P) (hM : IsUnit M.det)
    (m : Matrix ι ι Ply) (a : Matrix ι Unit Ply) (b : Matrix Unit ι Ply)
    (c : Matrix Unit Unit Ply)
    (hm : m.map (residueEval S h) = M)
    (ha : a.map (residueEval S h) = (PowerSeries.X : PowerSeries A) • contractedColumn P lam)
    (hb : b.map (residueEval S h) = Q)
    (hc : c.map (residueEval S h) = (PowerSeries.X : PowerSeries A) • contractedCross C lam) :
    residueEval S h (Matrix.fromBlocks m a b c).det =
      M.det * (PowerSeries.X * capTransfer U Q C lam) := by
  let : Invertible M := ((Matrix.isUnit_iff_isUnit_det M).mpr hM).invertible
  have hsolve : ⅟M * ((PowerSeries.X : PowerSeries A) • contractedColumn P lam) =
      (PowerSeries.X : PowerSeries A) • contractedColumn U lam := by
    rw [Matrix.mul_smul, ← hU, ← mul_contractedColumn, ← Matrix.mul_assoc,
      invOf_mul_self, Matrix.one_mul]
  rw [RingHom.map_det]
  change ((Matrix.fromBlocks m a b c).map (residueEval S h)).det = _
  rw [Matrix.fromBlocks_map, hm, ha, hb, hc,
    Matrix.det_fromBlocks₁₁, Matrix.mul_assoc, hsolve, Matrix.mul_smul, ← smul_sub,
    Matrix.det_unique (n := Unit)]
  congr 1
  rw [mul_contractedColumn]
  change PowerSeries.X * (contractedCross C lam () () - contractedColumn (Q * U) lam () ()) = _
  simp only [contractedCross, contractedColumn, capTransfer, mul_sub, Finset.sum_sub_distrib]

end Evaluation

section Frame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℕ}

/-- The beta labels at the final width-zero cut. Middle labels are specified in their
residue interval `[0,P)`, before translating them to the block `[P,2P)`. -/
structure EmptyBetaCut (p v : ℕ) (ι : Type*) where
  leftRows : Fin v → Fin p
  leftCols : Fin (v + 1) → Fin p
  bulkRows : ι → Fin p
  bulkCols : ι → Fin p

namespace EmptyBetaCut

variable (B : EmptyBetaCut p v ι) (h : ℤ → A)

def left : Matrix (Fin v) (Fin (v + 1)) A :=
  fun i j => h (((B.leftRows i).val : ℤ) - (B.leftCols j).val)

def bulk : Matrix ι ι (PowerSeries A) :=
  fun i j => offset h p (((B.bulkRows i).val : ℤ) - (B.bulkCols j).val)

def incoming : Matrix ι (Fin (v + 1)) (PowerSeries A) :=
  fun i j => offset h p ((p : ℤ) + (B.bulkRows i).val - (B.leftCols j).val)

def out : Matrix Unit ι (PowerSeries A) :=
  fun _ j => offset h p (-((B.bulkCols j).val : ℤ)) -
    PowerSeries.C (h (-((B.bulkCols j).val : ℤ)))

def cross (j : Fin (v + 1)) : PowerSeries A :=
  offset h p ((p : ℤ) - (B.leftCols j).val)

omit [Fintype ι] [DecidableEq ι] in
theorem out_coeff_zero (j : ι) : (B.out h () j).coeff 0 = 0 := by
  rw [out, map_sub, coeff_offset, PowerSeries.coeff_zero_C]
  simp

/-- Row labels in the finite elimination order, before the signed reindexing. -/
def betaRow (n : ℕ) : (Fin n × ι) ⊕ Fin (v + 1) → ℤ
  | .inl (i, k) => ((i.val : ℤ) + 1) * p + (B.bulkRows k).val
  | .inr i => Fin.cases (((n : ℤ) + 1) * p) (fun k => (B.leftRows k).val) i

/-- Column labels in the finite elimination order. -/
def betaCol (n : ℕ) : (Fin n × ι) ⊕ Fin (v + 1) → ℤ
  | .inl (i, k) => ((i.val : ℤ) + 1) * p + (B.bulkCols k).val
  | .inr j => (B.leftCols j).val

omit [Fintype ι] [DecidableEq ι] in
/-- Equality of actual beta entries, without abbreviating an arbitrary determinant
as an assumed Toeplitz determinant. The grouping puts the middle blocks first. -/
theorem betaBoard_eq (hz : ∀ b < 0, h b = 0) (n : ℕ) :
    Matrix.of (fun i j => h (B.betaRow n i - B.betaCol n j)) =
      emptyCapBoard (B.left h) (B.bulk h) (B.incoming h) (B.out h) (B.cross h) n := by
  unfold betaRow betaCol
  apply Matrix.ext
  rintro (⟨i, k⟩ | i) (⟨j, l⟩ | j)
  · simp only [Matrix.of_apply, emptyCapBoard, Matrix.fromBlocks_apply₁₁, toeplitz]
    by_cases hij : j.val ≤ i.val
    · rw [ite_eq_left hij]
      simp only [bulk, coeff_offset, Int.natCast_sub hij]
      congr 1
      ring
    · rw [ite_eq_right hij]
      apply hz
      have h₁ : ((i.val : ℤ) + 1) * p + p ≤ ((j.val : ℤ) + 1) * p := by
        have hh := mul_le_mul_of_nonneg_right
          (show (i.val : ℤ) + 2 ≤ (j.val : ℤ) + 1 by omega) (Int.natCast_nonneg p)
        linarith
      have h₂ := (B.bulkRows k).isLt
      omega
  · simp only [Matrix.of_apply, emptyCapBoard, Matrix.fromBlocks_apply₁₂, truncate,
      incoming, coeff_offset]
    congr 1
    ring
  · refine Fin.cases ?_ (fun i => ?_) i
    · change h (((n : ℤ) + 1) * p - (((j.val : ℤ) + 1) * p + (B.bulkCols l).val)) =
        (B.out h () l).coeff (n - j.val)
      rw [out, map_sub, coeff_offset, PowerSeries.coeff_C,
        ite_eq_right (show n - j.val ≠ 0 by have := j.isLt; omega), sub_zero,
        Int.natCast_sub j.isLt.le]
      congr 1
      ring
    · change h (((B.leftRows i).val : ℤ) - (((j.val : ℤ) + 1) * p + (B.bulkCols l).val)) = 0
      apply hz
      have hh := (B.leftRows i).isLt
      have h₁ : (p : ℤ) ≤ ((j.val : ℤ) + 1) * p := by
        nlinarith [mul_nonneg (Int.natCast_nonneg j.val) (Int.natCast_nonneg p)]
      omega
  · refine Fin.cases ?_ (fun i => ?_) i
    · change h (((n : ℤ) + 1) * p - (B.leftCols j).val) = (B.cross h j).coeff n
      rw [cross, coeff_offset]
      congr 1
      ring
    · rfl

private def descendingBlockIndex (n r : ℕ) :
    (Fin n × Fin r) ⊕ Fin (r + 1) ≃ Fin (n * r + (r + 1)) :=
  (Equiv.sumCongr ((Equiv.prodCongr Fin.revPerm (Equiv.refl _)).trans finProdFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

private theorem shifted_residue_lt {a b p : ℤ} (hab : a < b) (hp : 0 ≤ p)
    {x y : ℤ} (hx : x < p) (hy : 0 ≤ y) :
    (a + 1) * p + x < (b + 1) * p + y := by
  have hh := mul_le_mul_of_nonneg_right (show a + 2 ≤ b + 1 by omega) hp
  linarith

private theorem middle_index_anti {p n r : ℕ} (f : Fin r → Fin p) (hf : StrictAnti f)
    (a b : Fin n × Fin r)
    (hab : descendingBlockIndex n r (.inl a) < descendingBlockIndex n r (.inl b)) :
    ((b.1.val : ℤ) + 1) * p + (f b.2).val < ((a.1.val : ℤ) + 1) * p + (f a.2).val := by
  change a.2.val + r * (n - (a.1.val + 1)) < b.2.val + r * (n - (b.1.val + 1)) at hab
  rcases lt_trichotomy b.1.val a.1.val with h | h | h
  · exact shifted_residue_lt (by omega) (by positivity) (by have := (f b.2).isLt; omega)
      (by positivity)
  · rw [h] at hab
    have h₂ : a.2 < b.2 := by omega
    have hf₂ : (f b.2).val < (f a.2).val := hf h₂
    rw [h]
    omega
  · have hs : n - (b.1.val + 1) + 1 ≤ n - (a.1.val + 1) := by
      have := b.1.isLt
      omega
    have hmul := Nat.mul_le_mul_left r hs
    rw [Nat.mul_add, mul_one] at hmul
    have := b.2.isLt
    omega

private theorem range_reindex {α β γ : Type*} (f : β → γ) (e : α ≃ β) :
    Set.range (f ∘ e) = Set.range f := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨e.symm i, by simp⟩

private theorem beta_column_anti {p r : ℕ} (B : EmptyBetaCut p r (Fin r)) (n : ℕ)
    (hb : StrictAnti B.bulkCols) (hl : StrictAnti B.leftCols) :
    StrictAnti (B.betaCol n ∘ (descendingBlockIndex n r).symm) := by
  let e := descendingBlockIndex n r
  change StrictAnti (B.betaCol n ∘ e.symm)
  intro i j hij
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · exact middle_index_anti B.bulkCols hb i j hij
  · change ((B.leftCols j).val : ℤ) < ((i.1.val : ℤ) + 1) * p + (B.bulkCols i.2).val
    have h₁ := (B.leftCols j).isLt
    have h₂ := mul_nonneg (Int.natCast_nonneg i.1.val) (Int.natCast_nonneg p)
    nlinarith [Int.natCast_nonneg (B.bulkCols i.2).val]
  · have hh : (e (.inl j)).val < n * r :=
      (finProdFinEquiv (j.1.rev, j.2)).isLt
    change n * r + i.val < (e (.inl j)).val at hij
    omega
  · have h : i < j := by
      change n * r + i.val < n * r + j.val at hij
      exact Nat.lt_of_add_lt_add_left hij
    change ((B.leftCols j).val : ℤ) < (B.leftCols i).val
    exact_mod_cast (show (B.leftCols j).val < (B.leftCols i).val from hl h)

private theorem beta_row_anti {p r : ℕ} (B : EmptyBetaCut p r (Fin r)) (n : ℕ)
    (hb : StrictAnti B.bulkRows) (hl : StrictAnti B.leftRows) :
    let e := descendingBlockIndex n r
    let s := e (.inr 0)
    StrictAnti (B.betaRow n ∘ (e.trans (Fin.cycleRange s)).symm) := by
  let e := descendingBlockIndex n r
  let s := e (.inr 0)
  let τ := Fin.cycleRange s
  let e' := e.trans τ
  have hi (a : Fin n × Fin r) : e (.inl a) < s := (finProdFinEquiv (a.1.rev, a.2)).isLt
  have hs (a : Fin r) : s < e (.inr a.succ) := by
    change n * r + 0 < n * r + (a.val + 1)
    omega
  have hbtop (a : Fin n × Fin r) :
      ((a.1.val : ℤ) + 1) * p + (B.bulkRows a.2).val < ((n : ℤ) + 1) * p := by
    have ha := a.1.isLt
    simpa using shifted_residue_lt (a := (a.1.val : ℤ)) (b := n)
      (x := (B.bulkRows a.2).val) (y := 0) (by omega) (Int.natCast_nonneg p)
      (by have := (B.bulkRows a.2).isLt; omega) le_rfl
  have hleft (a : Fin r) : ((B.leftRows a).val : ℤ) < ((n : ℤ) + 1) * p := by
    have hh := mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg p)
    have := (B.leftRows a).isLt
    nlinarith
  change StrictAnti (B.betaRow n ∘ e'.symm)
  intro i j hij
  obtain ⟨i, rfl⟩ := e'.surjective i
  obtain ⟨j, rfl⟩ := e'.surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change τ (e i) < τ (e j) at hij
  rcases i with i | i <;> rcases j with j | j
  · have hh : (τ (e (.inl i))).val < (τ (e (.inl j))).val := hij
    dsimp [τ] at hh
    rw [Fin.coe_cycleRange_of_lt (hi i), Fin.coe_cycleRange_of_lt (hi j)] at hh
    have hij' : e (.inl i) < e (.inl j) := by
      change (e (.inl i)).val < (e (.inl j)).val
      omega
    exact middle_index_anti B.bulkRows hb i j hij'
  · refine Fin.cases ?_ (fun j => ?_) j hij
    · intro h
      change τ (e (.inl i)) < τ s at h
      rw [show τ s = 0 from Fin.cycleRange_self s] at h
      exact (Fin.not_lt_zero _ h).elim
    · intro _
      change ((B.leftRows j).val : ℤ) <
        ((i.1.val : ℤ) + 1) * p + (B.bulkRows i.2).val
      have h₁ := (B.leftRows j).isLt
      nlinarith [mul_nonneg (Int.natCast_nonneg i.1.val) (Int.natCast_nonneg p),
        Int.natCast_nonneg (B.bulkRows i.2).val]
  · refine Fin.cases ?_ (fun i => ?_) i hij
    · intro _
      exact hbtop j
    · intro h
      have hu : (τ (e (.inr i.succ))).val < (τ (e (.inl j))).val := h
      dsimp [τ] at hu
      rw [Fin.cycleRange_of_gt (hs i), Fin.coe_cycleRange_of_lt (hi j)] at hu
      have h₁ : (e (.inl j)).val < s.val := hi j
      have h₂ : s.val < (e (.inr i.succ)).val := hs i
      omega
  · refine Fin.cases ?_ (fun i => ?_) i hij
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        exact (lt_irrefl _ h).elim
      · intro _
        exact hleft j
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro h
        change τ (e (.inr i.succ)) < τ s at h
        rw [show τ s = 0 from Fin.cycleRange_self s] at h
        exact (Fin.not_lt_zero _ h).elim
      · intro h
        change Fin.cycleRange s (e (.inr i.succ)) < Fin.cycleRange s (e (.inr j.succ)) at h
        rw [Fin.cycleRange_of_gt (hs i), Fin.cycleRange_of_gt (hs j)] at h
        have hh : i < j := by
          change n * r + (i.val + 1) < n * r + (j.val + 1) at h
          omega
        change ((B.leftRows j).val : ℤ) < (B.leftRows i).val
        exact_mod_cast (show (B.leftRows j).val < (B.leftRows i).val from hl hh)

/-- Recover the sign of the actual decreasing beta order. The simultaneous block
reversal contributes no sign; the sole right-cap row crosses `n*r` rows. -/
theorem det_betaBoard_of_ranges {p r m : ℕ} (B : EmptyBetaCut p r (Fin r))
    (h : ℤ → A) (hz : ∀ b < 0, h b = 0) (n : ℕ)
    (hBr : StrictAnti B.bulkRows) (hBc : StrictAnti B.bulkCols)
    (hLr : StrictAnti B.leftRows) (hLc : StrictAnti B.leftCols)
    {x y : Fin m → ℤ} (hx : StrictAnti x) (hy : StrictAnti y)
    (hrow : Set.range (B.betaRow n) = Set.range x)
    (hcol : Set.range (B.betaCol n) = Set.range y) :
    (Matrix.of (fun i j => h (x i - y j))).det =
      ((-1 : A) ^ r) ^ n *
        (emptyCapBoard (B.left h) (B.bulk h) (B.incoming h) (B.out h) (B.cross h) n).det := by
  classical
  let e := descendingBlockIndex n r
  let s := e (.inr 0)
  let τ := Fin.cycleRange s
  let u := B.betaRow n ∘ (e.trans τ).symm
  let v := B.betaCol n ∘ e.symm
  have hu : StrictAnti u := beta_row_anti B n hBr hLr
  have hv : StrictAnti v := beta_column_anti B n hBc hLc
  have hur : Set.range u = Set.range x := (range_reindex _ _).trans hrow
  have hvr : Set.range v = Set.range y := (range_reindex _ _).trans hcol
  let d := (Equiv.ofInjective u hu.injective).trans
    ((Equiv.subtypeEquivRight (fun z => by rw [hur])).trans (Equiv.ofInjective x hx.injective).symm)
  have hc : n * r + (r + 1) = m := by simpa using Fintype.card_congr d
  let g := finCongr hc
  have heX : u = x ∘ g :=
    (StrictAnti.range_inj_of_wellFoundedGT hu (hx.comp_strictMono (fun _ _ h => h))).mp
      (hur.trans (range_reindex _ _).symm)
  have heY : v = y ∘ g :=
    (StrictAnti.range_inj_of_wellFoundedGT hv (hy.comp_strictMono (fun _ _ h => h))).mp
      (hvr.trans (range_reindex _ _).symm)
  let M := Matrix.of (fun i j => h (B.betaRow n i - B.betaCol n j))
  have hm : (Matrix.of (fun i j => h (x i - y j))).submatrix g g =
      (M.submatrix e.symm e.symm).submatrix τ.symm id := by
    apply Matrix.ext
    intro i j
    change h (x (g i) - y (g j)) = h (u i - v j)
    rw [heX, heY]
    rfl
  rw [← Matrix.det_submatrix_equiv_self g, hm, Matrix.det_permute,
    Matrix.det_submatrix_equiv_self]
  dsimp [M]
  have hτ : τ.symm = τ⁻¹ := rfl
  rw [B.betaBoard_eq h hz, hτ, Equiv.Perm.sign_inv]
  dsimp [τ]
  rw [Fin.sign_cycleRange]
  change ((↑((-1 : ℤˣ) ^ (n * r)) : ℤ) : A) * _ = _
  simp [pow_mul, Nat.mul_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- All four symbols in `prop:empty-source-mixed` have polynomial representatives
after clearing the two wrapped cap entries. Only the minor vector needs to be
lifted to the field; the previously high incoming subtraction is not a coefficient. -/
theorem has_polynomial_symbols (h₀ : h 0 = 1) (hz : ∀ b < 0, h b = 0)
    (hrow : ∀ i, 0 < (B.bulkRows i).val → ∃ k, B.leftRows k = B.bulkRows i)
    (lam : Fin (v + 1) → S) (hlam : ∀ j, (lam j : A) = leftCofactor (B.left h) j) :
    ∃ (m : Matrix ι ι Ply) (a : Matrix ι Unit Ply) (b : Matrix Unit ι Ply)
      (c : Matrix Unit Unit Ply),
      m.map (residueEval S h) = B.bulk h ∧
      a.map (residueEval S h) = (PowerSeries.X : PowerSeries A) •
        contractedColumn (B.incoming h) (fun j => lam j) ∧
      b.map (residueEval S h) = B.out h ∧
      c.map (residueEval S h) = (PowerSeries.X : PowerSeries A) •
        contractedCross (B.cross h) (fun j => lam j) := by
  classical
  have hl (i j : ι) : -(p : ℤ) < ((B.bulkRows i).val : ℤ) - (B.bulkCols j).val := by
    have := (B.bulkCols j).isLt
    omega
  have hr (i j : ι) : ((B.bulkRows i).val : ℤ) - (B.bulkCols j).val < p := by
    have := (B.bulkRows i).isLt
    omega
  choose m hm using fun i j => eval_small_offset S h hz (hl i j) (hr i j)
  have hp : 0 < p := by have := (B.leftCols 0).isLt; omega
  have hb (j : ι) : ∃ f : Ply, residueEval S h f = B.out h () j := by
    obtain ⟨f, hf⟩ := eval_small_offset S h hz
      (show -(p : ℤ) < -((B.bulkCols j).val : ℤ) by have := (B.bulkCols j).isLt; omega)
      (show -((B.bulkCols j).val : ℤ) < p by omega)
    let z : S := if (B.bulkCols j).val = 0 then 1 else 0
    have hval : (z : A) = h (-((B.bulkCols j).val : ℤ)) := by
      by_cases hj : (B.bulkCols j).val = 0
      · simp [z, hj, h₀]
      · simp [z, hj, hz _ (by omega : -((B.bulkCols j).val : ℤ) < 0)]
    refine ⟨f - MvPolynomial.C z, ?_⟩
    rw [map_sub, hf]
    simp [residueEval, hval, out]
  choose b hb using hb
  have ha (i : ι) : ∃ f : Ply, residueEval S h f =
      PowerSeries.X * contractedColumn (B.incoming h) (fun j => lam j) i () := by
    let d : Fin (v + 1) → ℤ := fun j =>
      (p : ℤ) + (B.bulkRows i).val - (B.leftCols j).val
    let z : S := if (B.bulkRows i).val = 0 then
      ∑ j, lam j * (if (B.leftCols j).val = 0 then 1 else 0) else 0
    have hsum : (∑ j, (lam j : A) * h (d j - p)) = (z : A) := by
      have he := empty_incoming_correction (p := p) h h₀ hz
        (fun k => (B.leftRows k).val) (fun j => (B.leftCols j).val) (fun _ => Int.natCast_nonneg _)
        (x := (p : ℤ) + (B.bulkRows i).val) (by omega) (by
          intro hh
          obtain ⟨k, hk⟩ := hrow i (by omega)
          exact ⟨k, by simp [hk]⟩)
      change (∑ j, leftCofactor (B.left h) j *
        h ((p : ℤ) + (B.bulkRows i).val - p - (B.leftCols j).val)) =
        if (p : ℤ) + (B.bulkRows i).val = p then
          ∑ j, leftCofactor (B.left h) j *
            (if ((B.leftCols j).val : ℤ) = 0 then 1 else 0) else 0 at he
      have hi : (p : ℤ) + (B.bulkRows i).val = p ↔ (B.bulkRows i).val = 0 := by omega
      have hj (j : Fin (v + 1)) : ((B.leftCols j).val : ℤ) = 0 ↔ (B.leftCols j).val = 0 := by
        omega
      simp only [hi, hj, ← hlam] at he
      have hd (j : Fin (v + 1)) :
          d j - p = (p : ℤ) + (B.bulkRows i).val - p - (B.leftCols j).val := by
        dsimp [d]
        ring
      simp_rw [hd, he]
      change _ = S.subtype z
      by_cases hi' : (B.bulkRows i).val = 0 <;> simp [z, hi', apply_ite, map_sum]
    exact eval_contracted_offset S h hz d (fun j => by
      have h₁ := (B.bulkRows i).isLt
      have h₂ := (B.leftCols j).isLt
      dsimp [d]
      omega) lam z hsum
  choose a ha using ha
  have hc : ∃ f : Ply, residueEval S h f =
      PowerSeries.X * contractedCross (B.cross h) (fun j => lam j) () () := by
    let d : Fin (v + 1) → ℤ := fun j => (p : ℤ) - (B.leftCols j).val
    let z : S := ∑ j, lam j * (if (B.leftCols j).val = 0 then 1 else 0)
    have hz' : (∑ j, (lam j : A) * h (d j - p)) = (z : A) := by
      change _ = S.subtype z
      simp only [z, map_sum, map_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : (B.leftCols j).val = 0
      · simp [d, hj, h₀]
      · have hh : d j - p < 0 := by dsimp [d]; omega
        simp [hz _ hh, hj]
    exact eval_contracted_offset S h hz d (fun j => by
      have := (B.leftCols j).isLt
      dsimp [d]
      omega) lam z hz'
  obtain ⟨c, hc⟩ := hc
  refine ⟨m, fun i _ => a i, fun _ j => b j, fun _ _ => c, ?_, ?_, ?_, ?_⟩
  · exact Matrix.ext hm
  · exact Matrix.ext fun i j => by cases j; exact ha i
  · exact Matrix.ext fun i j => by cases i; exact hb j
  · exact Matrix.ext fun i j => by cases i; cases j; exact hc

/-- Rational presentation of the complete signed width-zero row-power series at
`t = θz`. The denominator is the actual bulk determinant. The input `hF` is the
comparison with the increasing beta order; it records both permutations used to
put the middle and the sole right-cap row first. -/
theorem rational_scaled_rowPower (h₀ : h 0 = 1) (hz : ∀ b < 0, h b = 0)
    (hrow : ∀ i, 0 < (B.bulkRows i).val → ∃ k, B.leftRows k = B.bulkRows i)
    (orientation : S)
    (lam : Fin (v + 1) → S) (hlam : ∀ j, (lam j : A) = leftCofactor (B.left h) j)
    {θ : S} (hθ : (θ : A) = (-1) ^ Fintype.card ι * ((B.bulk h).map PowerSeries.constantCoeff).det)
    (hM : ((B.bulk h).map PowerSeries.constantCoeff).det ≠ 0)
    (F : PowerSeries A) (hF₀ : F.coeff 0 = 1)
    (hF : ∀ n, F.coeff (n + 1) = (orientation : A) * ((-1 : A) ^ Fintype.card ι) ^ n *
      (emptyCapBoard (B.left h) (B.bulk h) (B.incoming h) (B.out h) (B.cross h) n).det) :
    ∃ (P Q : Ply) (G : PowerSeries A),
      F = PowerSeries.rescale (θ : A) G ∧ residueEval S h Q * G = residueEval S h P ∧
      PowerSeries.constantCoeff (residueEval S h Q) =
        ((B.bulk h).map PowerSeries.constantCoeff).det := by
  obtain ⟨m, a, b, c, hm, ha, hb, hc⟩ := B.has_polynomial_symbols S h h₀ hz hrow lam hlam
  have hblock : IsUnit ((B.bulk h).map PowerSeries.constantCoeff).det := isUnit_iff_ne_zero.mpr hM
  have hsm : IsUnit (B.bulk h).det := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rwa [RingHom.map_det]
  let U := (B.bulk h)⁻¹ * B.incoming h
  have hU : B.bulk h * U = B.incoming h :=
    Matrix.mul_nonsing_inv_cancel_left (B.bulk h) (B.incoming h) hsm
  let V := capTransfer U (B.out h) (B.cross h) (fun j => (lam j : A))
  let α : S := orientation * θ⁻¹
  let G : PowerSeries A := 1 + PowerSeries.C (α : A) * (PowerSeries.X * V)
  have hnum := eval_capTransfer S h (B.bulk h) (B.incoming h) U (B.out h)
    (B.cross h) (fun j => (lam j : A)) hU hsm m a b c hm ha hb hc
  have hden : residueEval S h m.det = (B.bulk h).det := by
    rw [RingHom.map_det]
    change (m.map (residueEval S h)).det = _
    rw [hm]
  refine ⟨m.det + MvPolynomial.C α * (Matrix.fromBlocks m a b c).det, m.det, G, ?_, ?_, ?_⟩
  · have ht : (θ : A) ≠ 0 := by rw [hθ]; exact mul_ne_zero (pow_ne_zero _ (by simp)) hM
    have half (n : ℕ) :
        (emptyCapBoard (B.left h) (B.bulk h) (B.incoming h) (B.out h) (B.cross h) n).det =
          ((B.bulk h).map PowerSeries.constantCoeff).det ^ n * V.coeff n := by
      simpa only [V, capTransfer, hlam] using
        det_emptyCapBoard (B.left h) (B.bulk h) (B.incoming h) U (B.out h)
          (B.cross h) hU (B.out_coeff_zero h) hblock n
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
        simp [G, hF₀]
    | succ n =>
        rw [hF, half, PowerSeries.coeff_rescale]
        have hG : G.coeff (n + 1) = (α : A) * V.coeff n := by
          simp [G, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul]
        rw [hG, pow_succ, show (α : A) = (orientation : A) * (θ : A)⁻¹ by simp [α]]
        calc
          (orientation : A) * ((-1 : A) ^ Fintype.card ι) ^ n *
              (((B.bulk h).map PowerSeries.constantCoeff).det ^ n * V.coeff n) =
              (orientation : A) * (θ : A) ^ n * V.coeff n := by rw [hθ, mul_pow]; ring
          _ = _ := by field_simp
  · rw [hden, map_add, map_mul, hden, hnum]
    have hC : residueEval (p := p) S h (MvPolynomial.C α) = PowerSeries.C (α : A) := by
      simp [residueEval]
    rw [hC]
    dsimp [G]
    ring
  · rw [hden, RingHom.map_det]
    rfl

end EmptyBetaCut

end Frame

end Rational

section FixedField

/-- The common fixed field for any family of derivations, including the Hall shifts
and the fresh partials. The geometric construction only needs membership of the
actual scale and cap minors in this field. -/
def fixedField {K A σ : Type*} [CommRing K] [Field A] [Algebra K A]
    (D : σ → Derivation K A A) : Subfield A where
  carrier := {x | ∀ i, D i x = 0}
  zero_mem' i := map_zero (D i)
  one_mem' i := Derivation.map_one_eq_zero (D i)
  add_mem' hx hy i := by simp [map_add, hx i, hy i]
  neg_mem' hx i := by simp [map_neg, hx i]
  mul_mem' hx hy i := by simp [Derivation.leibniz, hx i, hy i]
  inv_mem' x hx i := by simp [Derivation.leibniz_inv, hx i]

theorem mem_fixedField {K A σ : Type*} [CommRing K] [Field A] [Algebra K A]
    (D : σ → Derivation K A A) (x : A) : x ∈ fixedField D ↔ ∀ i, D i x = 0 := Iff.rfl

/-- Regard each given differential as a derivation over their common fixed field.
This is the coefficient base needed by the rational chain rule. -/
def derivationOverFixedField {K A σ : Type*} [CommRing K] [Field A] [Algebra K A]
    (D : σ → Derivation K A A) (i : σ) : Derivation (fixedField D) A A where
  toLinearMap :=
    { toFun := D i
      map_add' := map_add (D i)
      map_smul' := by
        intro c x
        have hc := (mem_fixedField D (c : A)).mp c.property i
        change D i ((c : A) * x) = (c : A) * D i x
        rw [Derivation.leibniz, hc, smul_eq_mul, smul_zero, add_zero] }
  map_one_eq_zero' := Derivation.map_one_eq_zero (D i)
  leibniz' _ _ := Derivation.leibniz (D i) _ _

theorem derivationOverFixedField_apply {K A σ : Type*} [CommRing K] [Field A] [Algebra K A]
    (D : σ → Derivation K A A) (i : σ) (x : A) :
    derivationOverFixedField D i x = D i x := rfl

/-- On the actual final-cut label ranges a fresh partial kills every cap entry.
A Hall shift kills the whole cap minor when its row-prefix shift is closed. -/
theorem EmptyBetaCut.cap_minors_mem_fixedField {K A σ ι : Type*}
    [CommRing K] [Field A] [Algebra K A] {p v : ℕ} (B : EmptyBetaCut p v ι)
    (D : σ → Derivation K A A) (h : ℤ → A) (hz : ∀ b < 0, h b = 0)
    (hD : ∀ i, (∀ b < (p : ℤ), D i (h b) = 0) ∨
      ∃ s : ℕ, 0 < s ∧ (∀ b, D i (h b) = h (b - s)) ∧
      ∀ r, ((B.leftRows r).val : ℤ) - s < 0 ∨
        ∃ t, ((B.leftRows t).val : ℤ) = ((B.leftRows r).val : ℤ) - s)
    (j : Fin (v + 1)) : leftCofactor (B.left h) j ∈ fixedField D := by
  intro i
  apply deriv_leftCofactor_zero
  intro r
  rcases hD i with hf | ⟨s, hs, hshift, hclosed⟩
  · exact Or.inl fun a => hf _ (by have := (B.leftRows r).isLt; omega)
  · rcases hclosed r with hneg | ⟨t, ht⟩
    · left
      intro a
      change D i (h (((B.leftRows r).val : ℤ) - (B.leftCols a).val)) = 0
      rw [hshift, hz _ (by omega)]
    · refine Or.inr ⟨t, ?_, ?_⟩
      · intro he
        subst t
        omega
      · intro a
        change D i (h (((B.leftRows r).val : ℤ) - (B.leftCols a).val)) =
          h (((B.leftRows t).val : ℤ) - (B.leftCols a).val)
        rw [hshift, ht]
        congr 1
        ring

end FixedField

section Prime

private theorem map_integralHH_hallGen (R : Type*) [CommRing R] (b : ℤ) :
    MvPolynomial.map (Int.castRingHom R) (CornerGluing.integralHH b) = hallGen (R := R) b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [CornerGluing.integralHH, ite_eq_left hb, map_zero, hallGen_of_neg hb]
  · simp [CornerGluing.integralHH, CornerGluing.hExp, hallGen]
  · let j : ℕ+ := ⟨b.toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = b := by dsimp [j]; omega
    rw [← hj, CornerGluing.integralHH_pnat, hallGen_coe, MvPolynomial.map_X]

/-- The actual integral block stays nonzero after reducing to any nontrivial
coefficient ring. The admissibility of the two finite beta lists is explicit. -/
theorem hall_block_det_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    {r : ℕ} {x y : Fin r → ℤ} (hx : StrictAnti x) (hy : StrictAnti y)
    (hxy : ∀ i, y i ≤ x i) :
    (Matrix.of (fun i j => hallGen (R := R) (x i - y j))).det ≠ 0 := by
  have he : MvPolynomial.map (Int.castRingHom R) (CornerGluing.integralBetaDet x y) =
      (Matrix.of (fun i j => hallGen (R := R) (x i - y j))).det := by
    rw [CornerGluing.integralBetaDet, RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    exact map_integralHH_hallGen R _
  rw [← he]
  exact CornerGluing.map_integralBetaDet_ne_zero hx hy hxy

end Prime

section Actual

open SkewGluing SkewGluing.Plan SkewRibbonPeriod SkewMarkedFactor

private theorem rowWords_zero {n : ℕ} {k : ℤ} (hk₁ : 1 ≤ k)
    (hk₂ : k < n) :
    wordA (rowCells 0 (n : ℤ)) k = 0 ∧ wordB (rowCells 0 (n : ℤ)) k = 0 := by
  have hmin := minContent_rowCells (s := 0) (e := (n : ℤ)) (by omega)
  have hi (a : ℤ) (ha : 0 ≤ a) (ha' : a < n) : diagHi (rowCells 0 (n : ℤ)) a = 0 := by
    have hm : a ∈ contents (rowCells 0 (n : ℤ)) := by
      rw [contents_rowCells]
      exact Finset.mem_Ico.mpr ⟨ha, ha'⟩
    exact (mem_rowCells.mp (diagHi_mem hm)).1
  constructor
  · simp [wordA, bitA, hmin, diagLo_rowCells (by omega : (0 : ℤ) ≤ k - 1)
      (by omega : k - 1 < (n : ℤ)), diagLo_rowCells (by omega : (0 : ℤ) ≤ k) hk₂]
  · simp [wordB, bitB, hmin, hi _ (by omega) (by omega : k - 1 < (n : ℤ)),
      hi _ (by omega) hk₂]

/-- The boundary-word coding of every nonseam beta label in an actual empty ordinary
row power. Both lists are periodic off the joining residues. -/
theorem empty_actual_beta_off {ω : MarkedInner} (he : ω.IsLegalEmpty) {n x : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hx' : x < n * ω.period.toNat)
    (hx₀ : x % ω.period.toNat ≠ 0) :
    let F := ω.compose (rowCells 0 (n : ℤ))
    let a := x % ω.period.toNat
    ((x : ℤ) ∈ Finset.univ.image (cellProfile F).2.xi ↔
      (a : ℤ) ∈ Finset.univ.image (cellProfile ω.E).2.xi) ∧
    ((x : ℤ) ∈ Finset.univ.image (cellProfile F).2.zeta ↔
      (a : ℤ) ∈ Finset.univ.image (cellProfile ω.E).2.zeta) := by
  let D := rowCells 0 (n : ℤ)
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by omega)
  have hDn : span D = n := by simp [D, span_rowCells]
  have hF := he.1.isConnectedSkew_compose hD
  have hN : span (ω.compose D) = n * ω.period.toNat := by rw [span_compose_empty he hD, hDn]
  have hE : span ω.E = ω.period.toNat := by
    have he' := he.span_eq
    omega
  have hmod := Nat.mod_lt x (period_toNat_pos_of_empty he)
  have hpos := Nat.pos_of_ne_zero hx₀
  have hxN : x < span (ω.compose D) := by rwa [hN]
  have h1 := wordA_compose_empty_off he hD hx hxN hx₀
  have h2 := wordB_compose_empty_off he hD hx hxN hx₀
  dsimp only
  change ((x : ℤ) ∈ Finset.univ.image (cellProfile (ω.compose D)).2.xi ↔ _) ∧
    ((x : ℤ) ∈ Finset.univ.image (cellProfile (ω.compose D)).2.zeta ↔ _)
  constructor
  · rw [mem_xi_iff_word hF, mem_xi_iff_word he.1.1.1, hN, hE, h2]
    omega
  · rw [mem_zeta_iff_word hF, mem_zeta_iff_word he.1.1.1, hN, hE, h1]
    omega

/-- At every genuine joining step of an empty ordinary row power neither beta list
has an event. This uses the supplied row power, not a representative of its Schur fiber. -/
theorem empty_actual_beta_seam {ω : MarkedInner} (he : ω.IsLegalEmpty) {n j : ℕ}
    (hj : 0 < j) (hjn : j < n) :
    let F := ω.compose (rowCells 0 (n : ℤ))
    ((j * ω.period.toNat : ℕ) : ℤ) ∉ Finset.univ.image (cellProfile F).2.xi ∧
    ((j * ω.period.toNat : ℕ) : ℤ) ∉ Finset.univ.image (cellProfile F).2.zeta := by
  let D := rowCells 0 (n : ℤ)
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by omega)
  have hDn : span D = n := by simp [D, span_rowCells]
  have hF := he.1.isConnectedSkew_compose hD
  have hN : span (ω.compose D) = n * ω.period.toNat := by rw [span_compose_empty he hD, hDn]
  have hperiod := period_toNat_pos_of_empty he
  have hlt := Nat.mul_lt_mul_of_pos_right hjn hperiod
  have hpos := Nat.mul_pos hj hperiod
  have hw := word_compose_empty_join he hD hj (by rwa [hDn])
  obtain ⟨hA, hB⟩ := rowWords_zero (n := n) (k := j) (by omega) (by omega)
  change wordA D (j : ℤ) = 0 at hA
  change wordB D (j : ℤ) = 0 at hB
  rw [hA, hB] at hw
  change _ ∉ Finset.univ.image (cellProfile (ω.compose D)).2.xi ∧
    _ ∉ Finset.univ.image (cellProfile (ω.compose D)).2.zeta
  constructor
  · rw [mem_xi_iff_word hF, hN, hw.2]
    omega
  · rw [mem_zeta_iff_word hF, hw.1]
    omega

/-- Canonical width-zero frame from the literal inner profile: the middle block is
the inner beta lists with the highest row and the zero column removed. -/
def emptyProfileCut {ω : MarkedInner} (he : ω.IsLegalEmpty) :
    EmptyBetaCut ω.period.toNat (cellProfile ω.E).1 (Fin (cellProfile ω.E).1) := by
  let P := (cellProfile ω.E).2
  have hp : (ω.period.toNat : ℤ) = P.xi 0 :=
    he.1.period_toNat_cast.trans (he.span_eq.symm.trans (span_eq_xi_zero he.1.1.1))
  have hr (i : Fin (cellProfile ω.E).1) : (P.xi i.succ).toNat < ω.period.toNat := by
    have hi := P.xi_strictAnti (Fin.succ_pos i)
    have hnn := P.xi_pos i.succ
    omega
  have hc (j : Fin ((cellProfile ω.E).1 + 1)) : (P.zeta j).toNat < ω.period.toNat := by
    have hle := P.xi_strictAnti.antitone (Fin.zero_le j)
    have hlen := P.xi_sub_zeta j
    have hpos := P.r_pos j
    have hnn := P.zeta_nonneg j
    omega
  exact
    { leftRows := fun i => ⟨(P.xi i.succ).toNat, hr i⟩
      leftCols := fun j => ⟨(P.zeta j).toNat, hc j⟩
      bulkRows := fun i => ⟨(P.xi i.succ).toNat, hr i⟩
      bulkCols := fun j => ⟨(P.zeta j.castSucc).toNat, hc j.castSucc⟩ }

theorem emptyProfileCut_incoming_row {ω : MarkedInner} (he : ω.IsLegalEmpty)
    (i : Fin (cellProfile ω.E).1) :
    ∃ j, (emptyProfileCut he).leftRows j = (emptyProfileCut he).bulkRows i := ⟨i, rfl⟩

private theorem empty_cut_row_value {ω : MarkedInner} (he : ω.IsLegalEmpty)
    (i : Fin (cellProfile ω.E).1) :
    ((emptyProfileCut he).bulkRows i).val = ((cellProfile ω.E).2.xi i.succ).toNat := rfl

private theorem empty_cut_row_value_int {ω : MarkedInner} (he : ω.IsLegalEmpty)
    (i : Fin (cellProfile ω.E).1) :
    (((emptyProfileCut he).bulkRows i).val : ℤ) = (cellProfile ω.E).2.xi i.succ :=
  Int.toNat_of_nonneg ((cellProfile ω.E).2.xi_pos _).le

private theorem empty_cut_col_value_int {ω : MarkedInner} (he : ω.IsLegalEmpty)
    (j : Fin ((cellProfile ω.E).1 + 1)) :
    (((emptyProfileCut he).leftCols j).val : ℤ) = (cellProfile ω.E).2.zeta j :=
  Int.toNat_of_nonneg ((cellProfile ω.E).2.zeta_nonneg _)

private theorem empty_cut_col_last {ω : MarkedInner} (he : ω.IsLegalEmpty) :
    (((emptyProfileCut he).leftCols (Fin.last _)).val : ℤ) = 0 :=
  (empty_cut_col_value_int he _).trans ((cellProfile ω.E).2.zeta_last)

private theorem empty_cut_bulk_col_pos {ω : MarkedInner} (he : ω.IsLegalEmpty)
    (j : Fin (cellProfile ω.E).1) : 0 < ((emptyProfileCut he).bulkCols j).val := by
  change 0 < ((emptyProfileCut he).leftCols j.castSucc).val
  have h := (cellProfile ω.E).2.zeta_strictAnti (Fin.castSucc_lt_last j)
  rw [(cellProfile ω.E).2.zeta_last, ← empty_cut_col_value_int he] at h
  exact_mod_cast h

private theorem empty_cut_row_event {ω : MarkedInner} (he : ω.IsLegalEmpty)
    (a : Fin ω.period.toNat) :
    (a.val : ℤ) ∈ Finset.univ.image (cellProfile ω.E).2.xi ↔
      ∃ i, ((emptyProfileCut he).bulkRows i).val = a.val := by
  have htop : (ω.period.toNat : ℤ) = (cellProfile ω.E).2.xi 0 :=
    he.1.period_toNat_cast.trans (he.span_eq.symm.trans (span_eq_xi_zero he.1.1.1))
  constructor
  · rintro hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    refine Fin.cases ?_ (fun i => ?_) j hj
    · intro hj
      have := a.isLt
      omega
    · intro hj
      refine ⟨i, ?_⟩
      exact_mod_cast (empty_cut_row_value_int he i).trans hj
  · rintro ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, by
      rw [← empty_cut_row_value_int he, hi]⟩

private theorem empty_cut_col_event {ω : MarkedInner} (he : ω.IsLegalEmpty)
    (a : Fin ω.period.toNat) (ha : 0 < a.val) :
    (a.val : ℤ) ∈ Finset.univ.image (cellProfile ω.E).2.zeta ↔
      ∃ i, ((emptyProfileCut he).bulkCols i).val = a.val := by
  constructor
  · rintro hm
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
    refine Fin.lastCases ?_ (fun i => ?_) j hj
    · intro hj
      rw [(cellProfile ω.E).2.zeta_last] at hj
      omega
    · intro hj
      refine ⟨i, ?_⟩
      exact_mod_cast (empty_cut_col_value_int he i.castSucc).trans hj
  · rintro ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, by
      rw [← empty_cut_col_value_int he]
      exact congrArg (fun n : ℕ => (n : ℤ)) hi⟩

private def tileLabel {p r n : ℕ} (f : Fin r → Fin p) (a : Fin (n + 1) × Fin r) : ℤ :=
  (a.1.val : ℤ) * p + (f a.2).val

private theorem nat_mem_tileLabel {p r n : ℕ} (f : Fin r → Fin p) (hp : 0 < p) (x : ℕ) :
    (x : ℤ) ∈ Set.range (tileLabel (n := n) f) ↔
      x < (n + 1) * p ∧ ∃ k, (f k).val = x % p := by
  constructor
  · rintro ⟨⟨i, k⟩, hi⟩
    have hx : i.val * p + (f k).val = x := by
      change (i.val : ℤ) * p + (f k).val = x at hi
      exact_mod_cast hi
    rw [← hx]
    have he := Nat.mul_le_mul_right p (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at he
    refine ⟨by have := (f k).isLt; omega, k, ?_⟩
    rw [Nat.mul_comm i.val p, Nat.add_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (f k).isLt]
  · rintro ⟨hx, k, hk⟩
    let i : Fin (n + 1) := ⟨x / p, (Nat.div_lt_iff_lt_mul hp).mpr hx⟩
    have hi : x / p * p + x % p = x := by
      simpa only [mul_comm, add_comm] using Nat.mod_add_div x p
    exact ⟨(i, k), by
      change ((x / p : ℕ) : ℤ) * p + (f k).val = x
      exact_mod_cast (hk.symm ▸ hi)⟩

private theorem empty_cut_row_range {ω : MarkedInner} (he : ω.IsLegalEmpty) (n : ℕ) :
    Set.range ((emptyProfileCut he).betaRow n) =
      insert (((n : ℤ) + 1) * ω.period.toNat)
        (Set.range (tileLabel (n := n) (emptyProfileCut he).bulkRows)) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨i | i, rfl⟩
    · right
      exact ⟨(i.1.succ, i.2), by simp [tileLabel, EmptyBetaCut.betaRow]⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact Or.inl rfl
      · exact Or.inr ⟨(0, i), by simp [tileLabel, EmptyBetaCut.betaRow]; rfl⟩
  · rintro (rfl | ⟨⟨i, j⟩, rfl⟩)
    · exact ⟨.inr 0, rfl⟩
    · refine Fin.cases ⟨.inr j.succ, by simp [tileLabel, EmptyBetaCut.betaRow]; rfl⟩
        (fun i => ⟨.inl (i, j), by simp [tileLabel, EmptyBetaCut.betaRow]⟩) i

private theorem empty_cut_col_range {ω : MarkedInner} (he : ω.IsLegalEmpty) (n : ℕ) :
    Set.range ((emptyProfileCut he).betaCol n) =
      insert 0 (Set.range (tileLabel (n := n) (emptyProfileCut he).bulkCols)) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨i | i, rfl⟩
    · exact Or.inr ⟨(i.1.succ, i.2), by simp [tileLabel, EmptyBetaCut.betaCol]⟩
    · refine Fin.lastCases (Or.inl (empty_cut_col_last he)) (fun i => ?_) i
      exact Or.inr ⟨(0, i), by simp [tileLabel, EmptyBetaCut.betaCol]; rfl⟩
  · rintro (rfl | ⟨⟨i, j⟩, rfl⟩)
    · exact ⟨.inr (Fin.last _), empty_cut_col_last he⟩
    · refine Fin.cases ⟨.inr j.castSucc, by simp [tileLabel, EmptyBetaCut.betaCol]; rfl⟩
        (fun i => ⟨.inl (i, j), by simp [tileLabel, EmptyBetaCut.betaCol]⟩) i

private theorem empty_cut_bulk_row_pos {ω : MarkedInner} (he : ω.IsLegalEmpty)
    (j : Fin (cellProfile ω.E).1) : 0 < ((emptyProfileCut he).bulkRows j).val := by
  exact_mod_cast ((empty_cut_row_value_int he j).symm ▸ (cellProfile ω.E).2.xi_pos j.succ)

private theorem range_mem_image {α : Type*} [Fintype α] (f : α → ℤ) (x : ℤ) :
    x ∈ Set.range f ↔ x ∈ Finset.univ.image f := by
  simp

/-- The periodic component of the actual beta lists, with the two exceptional
endpoints kept out of the residue test. -/
private theorem empty_cut_interior_events {ω : MarkedInner} (he : ω.IsLegalEmpty)
    {n x : ℕ} (hx : 0 < x) (hx' : x < (n + 1) * ω.period.toNat) :
    let F := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
    (((x : ℤ) ∈ Set.range (cellProfile F).2.xi) ↔
      ∃ k, ((emptyProfileCut he).bulkRows k).val = x % ω.period.toNat) ∧
    (((x : ℤ) ∈ Set.range (cellProfile F).2.zeta) ↔
      ∃ k, ((emptyProfileCut he).bulkCols k).val = x % ω.period.toNat) := by
  let p := ω.period.toNat
  have hp : 0 < p := period_toNat_pos_of_empty he
  dsimp only
  rw [range_mem_image, range_mem_image]
  by_cases hmod : x % p = 0
  · have hmul : (x / p) * p = x := by
      simpa only [hmod, zero_add, mul_comm] using Nat.mod_add_div x p
    have hq : 0 < x / p := by
      rcases Nat.eq_zero_or_pos (x / p) with h | h
      · rw [h, zero_mul] at hmul
        exact False.elim (Nat.ne_of_lt hx hmul)
      · exact h
    have hq' : x / p < n + 1 := (Nat.div_lt_iff_lt_mul hp).mpr hx'
    have hseam := empty_actual_beta_seam he hq hq'
    change ((x / p * p : ℕ) : ℤ) ∉ _ ∧ ((x / p * p : ℕ) : ℤ) ∉ _ at hseam
    rw [hmul] at hseam
    exact ⟨iff_of_false hseam.1 (by
      rintro ⟨k, hk⟩
      change _ = x % p at hk
      have := empty_cut_bulk_row_pos he k
      omega), iff_of_false hseam.2 (by
      rintro ⟨k, hk⟩
      change _ = x % p at hk
      have := empty_cut_bulk_col_pos he k
      omega)⟩
  · let a : Fin p := ⟨x % p, Nat.mod_lt _ hp⟩
    have hactual := empty_actual_beta_off he (Nat.succ_pos n) hx hx' hmod
    exact ⟨hactual.1.trans (empty_cut_row_event he a),
      hactual.2.trans (empty_cut_col_event he a (Nat.pos_of_ne_zero hmod))⟩

/-- Every beta label of the literal empty horizontal row power occurs in the
canonical block frame, with the top row label and zero column label separate. -/
theorem empty_actual_beta_ranges {ω : MarkedInner} (he : ω.IsLegalEmpty) (n : ℕ) :
    let F := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
    Set.range ((emptyProfileCut he).betaRow n) = Set.range (cellProfile F).2.xi ∧
      Set.range ((emptyProfileCut he).betaCol n) = Set.range (cellProfile F).2.zeta := by
  let D := rowCells 0 ((n + 1 : ℕ) : ℤ)
  let F := ω.compose D
  let p := ω.period.toNat
  let N := (n + 1) * p
  have hp : 0 < p := period_toNat_pos_of_empty he
  have hN : 0 < N := Nat.mul_pos (Nat.succ_pos _) hp
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by dsimp [D]; omega)
  have hF := he.1.isConnectedSkew_compose hD
  have hspan : span F = N := by
    rw [show F = ω.compose D from rfl, span_compose_empty he hD]
    simp [D, N, p, span_rowCells]
  have htop : ((n : ℤ) + 1) * ω.period.toNat = (N : ℤ) := rfl
  have hnonneg {f : Fin (cellProfile ω.E).1 → Fin p}
      {x : ℤ} (hx : x ∈ Set.range (tileLabel (n := n) f)) : 0 ≤ x := by
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (Int.natCast_nonneg _)
  dsimp only
  change _ = Set.range (cellProfile F).2.xi ∧ _ = Set.range (cellProfile F).2.zeta
  rw [empty_cut_row_range, empty_cut_col_range, htop]
  constructor
  · ext x
    rcases lt_or_ge x 0 with hx | hx
    · rw [Set.mem_insert_iff, range_mem_image (cellProfile F).2.xi x, mem_xi_iff_word hF, hspan]
      refine iff_of_false ?_ (by omega)
      rintro (he | he)
      · omega
      · exact (not_le.mpr hx) (hnonneg he)
    · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      rw [Set.mem_insert_iff, nat_mem_tileLabel _ hp]
      by_cases hin : x < N
      · by_cases hx : 0 < x
        · rw [(empty_cut_interior_events he hx hin).1, and_iff_right hin]
          simp [p, Nat.ne_of_lt hin]
        · have hx₀ : x = 0 := by omega
          subst x
          rw [range_mem_image, mem_xi_iff_word hF, hspan]
          simp only [Nat.cast_zero, Nat.zero_mod]
          exact iff_of_false (by
            rintro (h | ⟨_, k, hk⟩)
            · omega
            · have := empty_cut_bulk_row_pos he k
              omega) (by omega)
      · rw [range_mem_image, mem_xi_iff_word hF, hspan]
        exact or_congr Iff.rfl (iff_of_false (by tauto) (by omega))
  · ext x
    rcases lt_or_ge x 0 with hx | hx
    · rw [Set.mem_insert_iff, range_mem_image (cellProfile F).2.zeta x, mem_zeta_iff_word hF]
      exact iff_of_false (by rintro (e | e); exacts [by omega, (not_le.mpr hx) (hnonneg e)])
        (by omega)
    · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      rw [Set.mem_insert_iff, nat_mem_tileLabel _ hp]
      by_cases hx : x = 0
      · subst x
        rw [range_mem_image, mem_zeta_iff_word hF]
        simp
      · by_cases hin : x < N
        · rw [(empty_cut_interior_events he (Nat.pos_of_ne_zero hx) hin).2, and_iff_right hin]
          simp [p, hx]
        · rw [range_mem_image, mem_zeta_iff_word hF, hspan]
          exact or_congr Iff.rfl (iff_of_false (by tauto) (by omega))

/-- The diagonal of the canonical width-zero frame is exactly the unsigned
highest-entry minor of the inner, over every characteristic. -/
theorem emptyProfileCut_diagonal {R : Type*} [CommRing R] {ω : MarkedInner}
    (he : ω.IsLegalEmpty) :
    (Matrix.of (fun i j : Fin (cellProfile ω.E).1 =>
      hallGen (R := R) ((↑((emptyProfileCut he).bulkRows i).val : ℤ) -
          ((emptyProfileCut he).bulkCols j).val))) =
      Matrix.of (fun i j => hallGen
        ((cellProfile ω.E).2.xi i.succ - (cellProfile ω.E).2.zeta j.castSucc)) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.of_apply, emptyProfileCut]
  rw [Int.toNat_of_nonneg ((cellProfile ω.E).2.xi_pos _).le,
    Int.toNat_of_nonneg ((cellProfile ω.E).2.zeta_nonneg _)]

theorem emptyProfileCut_diagonal_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    {ω : MarkedInner} (he : ω.IsLegalEmpty) :
    (Matrix.of (fun i j : Fin (cellProfile ω.E).1 =>
      hallGen (R := R) ((↑((emptyProfileCut he).bulkRows i).val : ℤ) -
          ((emptyProfileCut he).bulkCols j).val))).det ≠ 0 := by
  rw [emptyProfileCut_diagonal]
  refine hall_block_det_ne_zero (fun i j h => ?_) (fun i j h => ?_)
    (fun i => (cellProfile ω.E).2.zeta_le_xi_succ i)
  · exact (cellProfile ω.E).2.xi_strictAnti (by simpa using h)
  · exact (cellProfile ω.E).2.zeta_strictAnti (by simpa using h)

/-- The primitive middle determinant is a unit at `t = 0` in any field
containing the reduced complete-variable ring injectively. -/
theorem emptyProfileCut_symbol_constant_ne_zero {R A : Type*} [CommRing R] [Nontrivial R] [Field A]
    {ω : MarkedInner} (he : ω.IsLegalEmpty) (f : MvPolynomial ℕ+ R →+* A)
    (hf : Function.Injective f) :
    (((emptyProfileCut he).bulk (fun b => f (hallGen b))).map PowerSeries.constantCoeff).det ≠ 0 := by
  let B := emptyProfileCut he
  let M : Matrix (Fin (cellProfile ω.E).1) (Fin (cellProfile ω.E).1) (MvPolynomial ℕ+ R) :=
    Matrix.of fun i j => hallGen (((B.bulkRows i).val : ℤ) - (B.bulkCols j).val)
  have hM : ((B.bulk (fun b => f (hallGen b))).map PowerSeries.constantCoeff) = M.map f := by
    apply Matrix.ext
    intro i j
    simp [M, EmptyBetaCut.bulk, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_offset]
  have hdet : f M.det = (M.map f).det := RingHom.map_det f M
  change ((B.bulk (fun b => f (hallGen b))).map PowerSeries.constantCoeff).det ≠ 0
  rw [hM, ← hdet]
  exact (map_ne_zero_iff f hf).mpr (emptyProfileCut_diagonal_ne_zero he)

/-- The signed middle determinant is the left-cap cofactor at its zero
column. Hence fixing the cap minors already fixes the scale, also after reduction. -/
theorem emptyProfileCut_scale_eq_leftCofactor {A : Type*} [CommRing A]
    {ω : MarkedInner} (he : ω.IsLegalEmpty) (h : ℤ → A) :
    let B := emptyProfileCut he
    (-1 : A) ^ (cellProfile ω.E).1 * ((B.bulk h).map PowerSeries.constantCoeff).det =
      leftCofactor (B.left h) (Fin.last _) := by
  let B := emptyProfileCut he
  change (-1 : A) ^ (cellProfile ω.E).1 * ((B.bulk h).map PowerSeries.constantCoeff).det =
    leftCofactor (B.left h) (Fin.last _)
  rw [leftCofactor, Fin.val_last]
  apply congrArg (fun M : Matrix (Fin (cellProfile ω.E).1) (Fin (cellProfile ω.E).1) A =>
    (-1 : A) ^ (cellProfile ω.E).1 * M.det)
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, Matrix.submatrix_apply, Fin.succAbove_last]
  simp [EmptyBetaCut.bulk, EmptyBetaCut.left, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_offset, B, emptyProfileCut]

private theorem hallGen_rat (b : ℤ) : hallGen (R := ℚ) b = hh b :=
  (map_integralHH_hallGen ℚ b).symm.trans (CornerGluing.map_integralHH b)

/-- The signed canonical width-zero determinant scale is the actual horizontal
covariance scale; no comparison of two formal quotients is needed. -/
theorem emptyProfileCut_scale {ω : MarkedInner} (he : ω.IsLegalEmpty) :
    ooChi ω = (-1 : Lambda) ^ (cellProfile ω.E).1 *
      (Matrix.of (fun i j : Fin (cellProfile ω.E).1 =>
        hallGen (R := ℚ) ((↑((emptyProfileCut he).bulkRows i).val : ℤ) -
            ((emptyProfileCut he).bulkCols j).val))).det := by
  have hE := he.1.1.1
  have hcase : ω.case = .a := by
    rcases he.1.1.2 with hem | hn
    · exact hem.2.2
    · exact (hn.1.ne_empty he.2).elim
  let P := (cellProfile ω.E).2
  have hj : (P.topVar : ℕ) = span ω.E := by
    have ht := P.topVar_coe
    have hs := span_eq_xi_zero hE
    change (span ω.E : ℤ) = P.xi 0 at hs
    omega
  have hp : (P.topVar : ℕ) = ω.period.toNat := by
    have hs := he.span_eq
    omega
  have hd := pDeriv_eq_pderiv (d := P.topVar) (f := cellSchur ω.E) (fun k hk => by
    rw [hj]
    exact cellSchur_vars_le hE k hk)
  rw [emptyProfileCut_diagonal, ooChi, ooSigma, ite_eq_right (by simp [hcase]), one_mul,
    xi, ← hp, hd, cellSchur_of_isConnectedSkew hE]
  simpa only [P, SkewGluing.betaDet, hallGen_rat] using P.pderiv_schur_top


/-- The covariance scale is fixed by the landed mixed Hall shift. -/
theorem empty_covariance_scale_fixed {ω : MarkedInner} (he : ω.IsLegalEmpty)
    {q s : ℕ} (hland : EmptySourceMixed.HasMixedChartAt ω.E q) (hs : 0 < s) (hqs : q ∣ s) :
    pDeriv s (ooChi ω) = 0 := by
  have hp := period_toNat_pos_of_empty he
  have hE := EmptySourceMixed.landed_mixed_hall_zero hland hs hqs
  have hxi : pDeriv s (xi ω) = 0 := by
    rw [xi, pDeriv_commute hs hp, hE, map_zero]
  have hsign : pDeriv s (ooSigma ω) = 0 := by
    unfold ooSigma
    split <;> simp
  rw [ooChi, Derivation.leibniz, hsign, hxi]
  simp

/-- In the `(V,H)` orientation an actual mixed chart gives downward closure of
the nonterminal row-beta prefix. At the zero residue the cap step is zero,
so the shifted label cannot be the non-retained label zero. -/
theorem mixed_d_beta_prefix_closed {η : MarkedInner} (hη : η.IsReadoutLegal)
    (hd : η.case = .d) {D : Diagram} (hD : IsConnectedSkew D) :
    let P := (cellProfile (η.compose D)).2
    ∀ (k : ℕ) (i : Fin (cellProfile (η.compose D)).1),
      P.xi i.succ - (k : ℤ) * η.period < 0 ∨
        ∃ j : Fin (cellProfile (η.compose D)).1,
          P.xi j.succ = P.xi i.succ - (k : ℤ) * η.period := by
  let F := η.compose D
  let P := (cellProfile F).2
  have hl := mixed_readout_legal hη (show η.case.IsMixed from Or.inr hd)
  have hF := hl.isConnectedSkew_compose hD
  have hp := hl.period_pos
  have htop : (span F : ℤ) = P.xi 0 := span_eq_xi_zero hF
  have hstep (i : Fin (cellProfile F).1) :
      P.xi i.succ - η.period < 0 ∨
        ∃ j : Fin (cellProfile F).1, P.xi j.succ = P.xi i.succ - η.period := by
    let x := P.xi i.succ
    have hx : x < span F := by rw [htop]; exact P.xi_strictAnti (Fin.succ_pos i)
    have hx' : x < span (η.compose D) := hx
    have hw : wordB F x = 1 := by
      have hm : x ∈ Finset.univ.image P.xi := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      rcases (mem_xi_iff_word hF x).mp hm with he | he
      · exact ((ne_of_lt hx') he).elim
      · exact he.2.2
    rcases lt_trichotomy x η.period with hs | hs | hs
    · exact Or.inl (sub_neg.mpr hs)
    · have hzero : wordB F η.period = 0 := (mixed_boundary_caps hη hd hD).2.1
      rw [hs, hzero] at hw
      exact (zero_ne_one hw).elim
    · right
      have he := mixed_boundary hη hd hD (t := x - η.period) (by omega)
        (by rw [sub_add_cancel]; exact hx')
      have hh : minContent F + (x - η.period) + η.period = minContent F + x := by ring
      change southeastStep F (minContent F + (x - η.period) + η.period) =
        southeastStep F (minContent F + (x - η.period)) at he
      rw [hh] at he
      have he' : wordB F x = wordB F (x - η.period) := he
      have hm : x - η.period ∈ Finset.univ.image P.xi :=
        (mem_xi_iff_word hF _).mpr
          (Or.inr ⟨by omega, (sub_lt_self _ hp).trans hx', he' ▸ hw⟩)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
      refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) j hj
      intro hj
      change P.xi 0 = x - η.period at hj
      rw [← htop] at hj
      omega
  change ∀ (k : ℕ) (i : Fin (cellProfile F).1), P.xi i.succ - (k : ℤ) * η.period < 0 ∨
    ∃ j : Fin (cellProfile F).1, P.xi j.succ = P.xi i.succ - (k : ℤ) * η.period
  intro k i
  induction k with
  | zero => exact Or.inr ⟨i, by simp⟩
  | succ k ih =>
      have he : P.xi i.succ - ((k + 1 : ℕ) : ℤ) * η.period =
          (P.xi i.succ - (k : ℤ) * η.period) - η.period := by push_cast; ring
      rw [he]
      rcases ih with hneg | ⟨j, hj⟩
      · exact Or.inl (by omega)
      · rw [← hj]
        exact hstep j

/-- Coefficients of the actual width-zero symbol are fixed over any characteristic.
The only algebraic input is the action on the specialized complete entries; the
literal mixed chart supplies the required downward-closed prefix. -/
theorem empty_mixed_symbol_fixed_coefficients {ω η : MarkedInner} (he : ω.IsLegalEmpty)
    (hm : η.IsReadoutLegal) (hd : η.case = .d) {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) (hinner : ω.E = translate v (η.compose D))
    {K A σ : Type*} [CommRing K] [Field A] [Algebra K A]
    (h : ℤ → A) (hz : ∀ b < 0, h b = 0) (Δ : σ → Derivation K A A)
    (hΔ : ∀ i, (∀ b < (ω.period.toNat : ℤ), Δ i (h b) = 0) ∨
      ∃ k : ℕ, 0 < k ∧ ∀ b, Δ i (h b) = h (b - ((k * η.period.toNat : ℕ) : ℤ))) :
    let B := emptyProfileCut he
    (-1 : A) ^ (cellProfile ω.E).1 * ((B.bulk h).map PowerSeries.constantCoeff).det ∈ fixedField Δ ∧
      ∀ j, leftCofactor (B.left h) j ∈ fixedField Δ := by
  let B := emptyProfileCut he
  have hl := mixed_readout_legal hm (show η.case.IsMixed from Or.inr hd)
  have hηp : (η.period.toNat : ℤ) = η.period := hl.period_toNat_cast
  have hη₀ : 0 < η.period.toNat := by have := hl.period_pos; omega
  have hprof : cellProfile ω.E = cellProfile (η.compose D) := by
    rw [hinner, cellProfile_translate (hl.isConnectedSkew_compose hD)]
  have hclosed : ∀ (k : ℕ) (r : Fin (cellProfile ω.E).1),
      (cellProfile ω.E).2.xi r.succ - (k : ℤ) * η.period < 0 ∨
        ∃ t : Fin (cellProfile ω.E).1,
          (cellProfile ω.E).2.xi t.succ = (cellProfile ω.E).2.xi r.succ - (k : ℤ) * η.period := by
    rw [hprof]
    exact mixed_d_beta_prefix_closed hm hd hD
  have hcof (j : Fin ((cellProfile ω.E).1 + 1)) : leftCofactor (B.left h) j ∈ fixedField Δ := by
    apply B.cap_minors_mem_fixedField Δ h hz _ j
    intro i
    rcases hΔ i with hlow | ⟨k, hk, hshift⟩
    · exact Or.inl hlow
    · right
      refine ⟨k * η.period.toNat, Nat.mul_pos hk hη₀, hshift, ?_⟩
      intro r
      change (((B.bulkRows r).val : ℤ) - ((k * η.period.toNat : ℕ) : ℤ) < 0) ∨
        ∃ t, ((B.bulkRows t).val : ℤ) =
          ((B.bulkRows r).val : ℤ) - ((k * η.period.toNat : ℕ) : ℤ)
      simpa only [B, empty_cut_row_value_int, Nat.cast_mul, hηp] using hclosed k r
  exact ⟨by rw [emptyProfileCut_scale_eq_leftCofactor he h]; exact hcof _, hcof⟩

/-- Produce the fixed coefficient fields of the actual final cut from a supplied
mixed `(V,H)` chart. Only the actions of the extended differentials are inputs.
The prefix closure and the vanishing of the scale come from the literal chart. -/
theorem empty_mixed_fixed_coefficients {ω η : MarkedInner} (he : ω.IsLegalEmpty)
    (hm : η.IsReadoutLegal) (hd : η.case = .d) {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) (hinner : ω.E = translate v (η.compose D))
    {K A σ : Type*} [CommRing K] [Field A] [Algebra K A] (f : Lambda →+* A)
    (Δ : σ → Derivation K A A)
    (hΔ : ∀ i, (∀ b < (ω.period.toNat : ℤ), Δ i (f (hh b)) = 0) ∨
      ∃ k : ℕ, 0 < k ∧ ∀ F : Lambda, Δ i (f F) = f (pDeriv (k * η.period.toNat) F)) :
    f (ooChi ω) ∈ fixedField Δ ∧
      ∀ j, leftCofactor ((emptyProfileCut he).left (fun b => f (hh b))) j ∈ fixedField Δ := by
  let h : ℤ → A := fun b => f (hh b)
  let B := emptyProfileCut he
  have hl := mixed_readout_legal hm (show η.case.IsMixed from Or.inr hd)
  have hη₀ : 0 < η.period.toNat := by have := hl.period_pos; omega
  have hv := empty_mixed_symbol_fixed_coefficients he hm hd hD v hinner h
    (fun b hb => by simp [h, hh_of_neg hb]) Δ (by
      intro i
      rcases hΔ i with hlow | ⟨k, hk, hDk⟩
      · exact Or.inl hlow
      · right
        refine ⟨k, hk, fun b => ?_⟩
        change Δ i (f (hh b)) = _
        rw [hDk, SkewGluing.Plan.pDeriv_hh (Nat.mul_pos hk hη₀)])
  have hscale : f (ooChi ω) =
      (-1 : A) ^ (cellProfile ω.E).1 * ((B.bulk h).map PowerSeries.constantCoeff).det := by
    rw [emptyProfileCut_scale he, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
    congr 1
    apply congrArg Matrix.det
    apply Matrix.ext
    intro a b
    change f (hallGen (((B.bulkRows a).val : ℤ) - (B.bulkCols b).val)) =
      PowerSeries.constantCoeff (B.bulk h a b)
    simp [h, hallGen_rat, EmptyBetaCut.bulk, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_offset]
  exact ⟨hscale.symm ▸ hv.1, hv.2⟩


open EmptySourceMixed (emptyRowSeries)

private theorem row_card_eq_span (j : ℕ) :
    (rowCells 0 (j : ℤ)).card = span (rowCells 0 (j : ℤ)) := by
  rw [span_rowCells]
  unfold rowCells
  rw [Finset.card_image_of_injective _
    (show Function.Injective (fun x : ℤ => ((0 : ℤ), x)) from fun _ _ e => (Prod.mk.inj e).2),
    Int.card_Ico]

private theorem empty_modifiedValue_row {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (ho : ω.IsOrdinary) (hW : ω.W = ∅) (j : ℕ) :
    modifiedValue ω (rowCells 0 (j : ℤ)) = compositionMap ω (hPos j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hz := rowCells_zero_zero
    change rowCells (0 : ℤ) (0 : ℤ) = ∅ at hz
    change modifiedValue ω (rowCells (0 : ℤ) (0 : ℤ)) = compositionMap ω (hPos 0)
    rw [hz, modified_empty, compositionMap_hPos_zero]
  · have hD := isConnectedSkew_rowCells (s := 0) (e := (j : ℤ)) (by omega)
    have hA : normalizerRow ω = 1 := by rw [normalizerRow, hW, cellSchur_empty]
    have hB : normalizerColumn ω = 1 := by
      rw [normalizerColumn, EsDiff.hatMarkFin_empty hW, cellSchur_empty]
    rw [modified_normalization_nonempty hω ho hD.1 hD.2.1, compositionMap_hPos ω hj,
      normalizationFactor, hA, hB, row_card_eq_span]
    simp

private theorem empty_readout_coeff (ω : MarkedInner) (j : ℕ) :
    (emptyRowSeries ω).coeff j = compositionMap ω (hPos j) := by
  rw [emptyRowSeries, PowerSeries.coeff_map, hSeries, PowerSeries.coeff_mk]
  rfl

/-- The actual aligned Hall identity of `lem:ordinary-transfer` in either supplied
empty reading. In the vertical gauge the scale is `-ξ`, with the external sign `-1`. -/
theorem empty_readout_series_hall {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (ho : ω.IsOrdinary) (hW : ω.W = ∅) {k : ℕ} (hk : 0 < k) :
    coeffDeriv (pDeriv (k * ω.period.toNat)) (emptyRowSeries ω) =
      PowerSeries.C (ooSigma ω * ooChi ω ^ k) *
        (PowerSeries.X ^ k * emptyRowSeries ω) := by
  have hsign : ordinarySign ω k * xi ω ^ k = ooSigma ω * ooChi ω ^ k := by
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    unfold ordinarySign ooChi ooSigma
    split_ifs
    · simp only [Nat.add_sub_cancel, mul_pow, pow_succ]
      ring
    · simp
  have hstep (j : ℕ) : pDeriv (k * ω.period.toNat) (compositionMap ω (hPos j)) =
      if k ≤ j then ordinarySign ω k * xi ω ^ k * compositionMap ω (hPos (j - k))
        else 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [(show ¬ k ≤ 0 by omega)]
    · have hD := isConnectedSkew_rowCells (s := 0) (e := (j : ℤ)) (by omega)
      rw [← empty_modifiedValue_row hω ho hW j, ordinary_action hω ho hD.1 hk]
      by_cases hkj : k ≤ j
      · rw [ite_eq_left hkj, ribbonSumRight, rightRibbons_rowCells hk hkj, Finset.sum_singleton,
          rowCells_sdiff hkj, ribbonSign_rowCells (by omega),
          empty_modifiedValue_row hω ho hW]
        simp
      · rw [ite_eq_right hkj, ribbonSumRight, rightRibbons_rowCells_of_lt (by omega)]
        simp
  apply PowerSeries.ext
  intro j
  rw [coeff_coeffDeriv, empty_readout_coeff, hstep, hsign, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', empty_readout_coeff]
  split_ifs <;> simp

private theorem empty_vertical_gen {E : Diagram} (hE : IsConnectedSkew E) (j : ℕ) :
    compositionMap (emptyMarkV E) (hPos j) = compositionMap (emptyMarkH E) (elem j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hPos_zero, elem]
  · let D := rowCells 0 (j : ℤ)
    have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by omega)
    have hh := emptyMarkH_isLegal hE
    have hH : (emptyMarkH E).IsOrdinary := by
      simp [MarkedInner.IsOrdinary, emptyMarkH, AttachCase.IsMixed]
    have hV : (emptyMarkV E).IsOrdinary := by
      simp [MarkedInner.IsOrdinary, emptyMarkV, AttachCase.IsMixed]
    have hc : cellSchur (antitranspose D) = elem j := by
      rw [cellSchur_antitranspose, cellSchur_rowCells, hh_natCast, schurInvolution_hPos]
    have hv : modifiedValue (emptyMarkV E) D = modifiedValue (emptyMarkH E) (antitranspose D) := by
      classical
      rw [modified_eq_mod_comp hh]
      unfold modifiedValue
      rw [ite_eq_left (show (emptyMarkV E).W = ∅ ∧ (emptyMarkV E).case = .b from ⟨rfl, rfl⟩)]
      rfl
    have hd := isConnectedSkew_antitranspose hD
    have he : modifiedValue (emptyMarkH E) (antitranspose D) =
        compositionMap (emptyMarkH E) (cellSchur (antitranspose D)) := by
      rw [modified_normalization_nonempty hh.readoutLegal hH hd.1 hd.2.1,
        compositionMap_cellSchur hh hd, fullNormalizer, signExponent_ordinary hH]
      simp
    rw [← empty_modifiedValue_row (MarkedInner.emptyMarkV_readoutLegal hE) hV rfl j]
    exact hv.trans (he.trans (congrArg (compositionMap (emptyMarkH E)) hc))

/-- The actual vertical empty row series is the reciprocal of the horizontal series
after negating its parameter. The input is the literal inner in both readings. -/
theorem empty_vertical_series_product {E : Diagram} (hE : IsConnectedSkew E) :
    PowerSeries.rescale (-1) (emptyRowSeries (emptyMarkH E)) *
      emptyRowSeries (emptyMarkV E) = 1 := by
  let φ := (compositionMap (emptyMarkH E)).toRingHom
  have he : PowerSeries.rescale (-1) (emptyRowSeries (emptyMarkV E)) =
      PowerSeries.map φ eSeries := by
    apply PowerSeries.ext
    intro j
    rw [PowerSeries.coeff_rescale, empty_readout_coeff, empty_vertical_gen hE,
      PowerSeries.coeff_map, eSeries, PowerSeries.coeff_mk]
    simp [φ]
  have hp : PowerSeries.rescale (-1) (emptyRowSeries (emptyMarkV E)) *
      emptyRowSeries (emptyMarkH E) = 1 := by
    rw [he, emptyRowSeries, ← map_mul, eSeries_mul_hSeries, map_one]
  have hs := congrArg (PowerSeries.rescale (-1 : Lambda)) hp
  simpa [PowerSeries.rescale_rescale, PowerSeries.rescale_one, mul_comm] using hs

/-- At the signed scale `-θ` the vertical empty row series is the inverse of the
normalized horizontal unit at scale `θ`. This statement uses the explicit vertical
empty reading, not the horizontal-only gluing predicate. -/
theorem empty_vertical_series_rescale {E : Diagram} (hE : IsConnectedSkew E)
    (θ : Lambda) (G : (PowerSeries Lambda)ˣ)
    (hG : emptyRowSeries (emptyMarkH E) = PowerSeries.rescale θ (↑G : PowerSeries Lambda)) :
    emptyRowSeries (emptyMarkV E) = PowerSeries.rescale (-θ) (↑G⁻¹ : PowerSeries Lambda) := by
  have h := empty_vertical_series_product hE
  rw [hG, PowerSeries.rescale_rescale, mul_neg_one] at h
  have hinv : PowerSeries.rescale (-θ) (↑G⁻¹ : PowerSeries Lambda) *
      PowerSeries.rescale (-θ) (↑G : PowerSeries Lambda) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  calc
    emptyRowSeries (emptyMarkV E) =
        (PowerSeries.rescale (-θ) (↑G⁻¹ : PowerSeries Lambda) *
          PowerSeries.rescale (-θ) (↑G : PowerSeries Lambda)) *
            emptyRowSeries (emptyMarkV E) := by rw [hinv, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

/-- The reciprocal vertical reading commutes with a coefficient extension carrying
the horizontal normalized series, in particular the fraction field used for transfer. -/
theorem empty_vertical_series_rescale_map {E : Diagram} (hE : IsConnectedSkew E)
    {A : Type*} [CommRing A] (f : Lambda →+* A) (θ : A) (G : (PowerSeries A)ˣ)
    (hG : PowerSeries.map f (emptyRowSeries (emptyMarkH E)) =
      PowerSeries.rescale θ (↑G : PowerSeries A)) :
    PowerSeries.map f (emptyRowSeries (emptyMarkV E)) =
      PowerSeries.rescale (-θ) (↑G⁻¹ : PowerSeries A) := by
  have h := congrArg (PowerSeries.map f) (empty_vertical_series_product hE)
  rw [map_mul, map_one, ← PowerSeries.rescale_map, map_neg, map_one, hG,
    PowerSeries.rescale_rescale, mul_neg_one] at h
  have hinv : PowerSeries.rescale (-θ) (↑G⁻¹ : PowerSeries A) *
      PowerSeries.rescale (-θ) (↑G : PowerSeries A) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  calc
    PowerSeries.map f (emptyRowSeries (emptyMarkV E)) =
        (PowerSeries.rescale (-θ) (↑G⁻¹ : PowerSeries A) *
          PowerSeries.rescale (-θ) (↑G : PowerSeries A)) *
            PowerSeries.map f (emptyRowSeries (emptyMarkV E)) := by rw [hinv, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

set_option maxHeartbeats 1000000 in
/-- The signed finite determinant of the actual horizontal empty row power,
with any choice of complete entries that vanish at negative indices. -/
theorem empty_actual_beta_det {ω : MarkedInner} (he : ω.IsLegalEmpty)
    {A : Type*} [Field A] (h : ℤ → A) (hz : ∀ b < 0, h b = 0) (n : ℕ) :
    let B := emptyProfileCut he
    let P := (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2
    (Matrix.of (fun i j => h (P.xi i - P.zeta j))).det =
      ((-1 : A) ^ (cellProfile ω.E).1) ^ n *
        (emptyCapBoard (B.left h) (B.bulk h) (B.incoming h) (B.out h) (B.cross h) n).det := by
  let B := emptyProfileCut he
  let F := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
  obtain ⟨hrows, hcols⟩ := empty_actual_beta_ranges he n
  have hBr : StrictAnti B.bulkRows := by
    intro i j hij
    change (B.bulkRows j).val < (B.bulkRows i).val
    apply (Int.ofNat_lt).mp
    rw [empty_cut_row_value_int he, empty_cut_row_value_int he]
    exact (cellProfile ω.E).2.xi_strictAnti (by simpa using hij)
  have hLc : StrictAnti B.leftCols := by
    intro i j hij
    change (B.leftCols j).val < (B.leftCols i).val
    apply (Int.ofNat_lt).mp
    rw [empty_cut_col_value_int he, empty_cut_col_value_int he]
    exact (cellProfile ω.E).2.zeta_strictAnti hij
  have hBc : StrictAnti B.bulkCols := fun _ _ hij => hLc (by simpa using hij)
  exact B.det_betaBoard_of_ranges h hz n hBr hBc hBr hLc
    (cellProfile F).2.xi_strictAnti (cellProfile F).2.zeta_strictAnti hrows hcols

private theorem mapDet_of {R A ι : Type*} [CommRing R] [CommRing A]
    [Fintype ι] [DecidableEq ι] (f : R →+* A) (M : ι → ι → R) :
    f (Matrix.of M).det = (Matrix.of fun i j => f (M i j)).det := by
  rw [RingHom.map_det]
  rfl

set_option maxHeartbeats 1000000 in
/-- The actual signed finite determinant of a horizontal empty row series
after a coefficient embedding. -/
theorem empty_actual_signed_beta_board {ω : MarkedInner} (he : ω.IsLegalEmpty)
    {A : Type*} [Field A] (f : Lambda →+* A) (n : ℕ) :
    let B := emptyProfileCut he
    let h := fun b : ℤ => f (hh b)
    (PowerSeries.map f (emptyRowSeries ω)).coeff (n + 1) =
      ((-1 : A) ^ (cellProfile ω.E).1) ^ n *
        (emptyCapBoard (B.left h) (B.bulk h) (B.incoming h) (B.out h) (B.cross h) n).det := by
  let F := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
  let P := (cellProfile F).2
  have hF : IsConnectedSkew F :=
    he.1.isConnectedSkew_compose (isConnectedSkew_rowCells (by omega))
  have hA : normalizerRow ω = 1 := by rw [normalizerRow, he.2, cellSchur_empty]
  have hz (b : ℤ) (hb : b < 0) : f (hh b) = 0 := by rw [hh_of_neg hb, map_zero]
  have hdet := empty_actual_beta_det he (fun b => f (hh b)) hz n
  dsimp only at hdet ⊢
  calc
    _ = f P.schur := by
      rw [PowerSeries.coeff_map, empty_readout_coeff, compositionMap_hPos ω (Nat.succ_pos n),
        hA, one_pow, one_mul, cellSchur_of_isConnectedSkew hF]
    _ = (Matrix.of fun i j => f (hh (P.xi i - P.zeta j))).det :=
      mapDet_of f (fun i j => hh (P.xi i - P.zeta j))
    _ = _ := hdet

set_option maxHeartbeats 1000000 in
/-- The same signed beta determinant before or after reducing the integral
Jacobi--Trudi entries. No map out of the characteristic-zero fraction field
is used in the prime-characteristic reading. -/
theorem empty_actual_integral_beta_board {ω : MarkedInner} (he : ω.IsLegalEmpty)
    {A : Type*} [Field A] (f : MvPolynomial ℕ+ ℤ →+* A) (n : ℕ) :
    let B := emptyProfileCut he
    let h := fun b : ℤ => f (CornerGluing.integralHH b)
    let P := (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2
    f (CornerGluing.integralBetaDet P.xi P.zeta) =
      ((-1 : A) ^ (cellProfile ω.E).1) ^ n *
        (emptyCapBoard (B.left h) (B.bulk h) (B.incoming h) (B.out h) (B.cross h) n).det := by
  let P := (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2
  have hz (b : ℤ) (hb : b < 0) : f (CornerGluing.integralHH b) = 0 := by
    rw [CornerGluing.integralHH, ite_eq_left hb, map_zero]
  have hdet := empty_actual_beta_det he (fun b => f (CornerGluing.integralHH b)) hz n
  dsimp only at hdet ⊢
  calc
    _ = (Matrix.of fun i j => f (CornerGluing.integralHH (P.xi i - P.zeta j))).det :=
      mapDet_of f (fun i j => CornerGluing.integralHH (P.xi i - P.zeta j))
    _ = _ := hdet

/-- Attach the width-zero rational formula to a supplied horizontal row series.
The remaining geometric input `horder` is its signed beta reindexing, not an
assumption about the rational symbol or its denominator. -/
theorem empty_horizontal_rational_of_order {ω : MarkedInner} (he : ω.IsLegalEmpty)
    {A : Type*} [Field A] (S : Subfield A) (f : Lambda →+* A) (hf : Function.Injective f)
    (hθ : f (ooChi ω) ∈ S)
    (hlam : ∀ j, leftCofactor ((emptyProfileCut he).left (fun b => f (hh b))) j ∈ S)
    (horder : ∀ n,
      (PowerSeries.map f (emptyRowSeries ω)).coeff (n + 1) =
        ((-1 : A) ^ (cellProfile ω.E).1) ^ n *
          (emptyCapBoard ((emptyProfileCut he).left (fun b => f (hh b)))
            ((emptyProfileCut he).bulk (fun b => f (hh b)))
            ((emptyProfileCut he).incoming (fun b => f (hh b)))
            ((emptyProfileCut he).out (fun b => f (hh b)))
            ((emptyProfileCut he).cross (fun b => f (hh b))) n).det) :
    ∃ (P Q : MvPolynomial (Option (Fin ω.period.toNat)) S) (G : (PowerSeries A)ˣ),
      PowerSeries.map f (emptyRowSeries ω) = PowerSeries.rescale (f (ooChi ω)) ↑G ∧
      laurentEval S (fun b => f (hh b)) Q ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ A (↑G : PowerSeries A) =
        laurentEval S (fun b => f (hh b)) P / laurentEval S (fun b => f (hh b)) Q := by
  let B := emptyProfileCut he
  let h : ℤ → A := fun b => f (hh b)
  let F := PowerSeries.map f (emptyRowSeries ω)
  let θ : S := ⟨f (ooChi ω), hθ⟩
  let lam : Fin ((cellProfile ω.E).1 + 1) → S := fun j =>
    ⟨leftCofactor (B.left h) j, hlam j⟩
  let M : Matrix (Fin (cellProfile ω.E).1) (Fin (cellProfile ω.E).1) Lambda :=
    Matrix.of fun i j => hallGen (R := ℚ)
      (((B.bulkRows i).val : ℤ) - (B.bulkCols j).val)
  have hMmap : (B.bulk h).map PowerSeries.constantCoeff = M.map f := by
    apply Matrix.ext
    intro i j
    simp [M, EmptyBetaCut.bulk, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_offset, h, hallGen_rat]
  have hMd : f M.det = (M.map f).det := RingHom.map_det f M
  have hM : ((B.bulk h).map PowerSeries.constantCoeff).det ≠ 0 := by
    rw [hMmap, ← hMd]
    exact (map_ne_zero_iff f hf).mpr (emptyProfileCut_diagonal_ne_zero (R := ℚ) he)
  have hscale : (θ : A) = (-1) ^ Fintype.card (Fin (cellProfile ω.E).1) *
      ((B.bulk h).map PowerSeries.constantCoeff).det := by
    rw [hMmap, ← hMd, Fintype.card_fin]
    change f (ooChi ω) = _
    rw [emptyProfileCut_scale he]
    simp [M, B]
  have hconst : F.coeff 0 = 1 := by
    simp [F, PowerSeries.coeff_map, EmptySourceMixed.empty_row_series_constant]
  obtain ⟨P, Q, G, hg, hq, hq₀⟩ := B.rational_scaled_rowPower S h
    (by simp [h]) (by intro b hb; simp [h, hh_of_neg hb])
    (fun i _ => emptyProfileCut_incoming_row he i) 1 lam (fun _ => rfl)
    hscale hM F hconst (fun n => by simpa only [Subfield.coe_one, one_mul, Fintype.card_fin] using horder n)
  have hG₀ : G.coeff 0 = 1 := by
    have hs := congrArg (PowerSeries.coeff 0) hg
    simpa [hconst, PowerSeries.coeff_rescale] using hs.symm
  have hG : IsUnit G := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hG₀]
    exact isUnit_one)
  obtain ⟨G, rfl⟩ := hG
  exact ⟨P, Q, G, hg, laurent_fraction S h P Q ↑G hq (by rwa [hq₀])⟩

/-- The actual horizontal empty transfer has a rational expansion in a subfield
containing the cap minors and scale. The signed board is no longer an input. -/
theorem empty_horizontal_rational {ω : MarkedInner} (he : ω.IsLegalEmpty)
    {A : Type*} [Field A] (S : Subfield A) (f : Lambda →+* A) (hf : Function.Injective f)
    (hθ : f (ooChi ω) ∈ S)
    (hlam : ∀ j, leftCofactor ((emptyProfileCut he).left (fun b => f (hh b))) j ∈ S) :
    ∃ (P Q : MvPolynomial (Option (Fin ω.period.toNat)) S) (G : (PowerSeries A)ˣ),
      PowerSeries.map f (emptyRowSeries ω) = PowerSeries.rescale (f (ooChi ω)) ↑G ∧
      laurentEval S (fun b => f (hh b)) Q ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ A (↑G : PowerSeries A) =
        laurentEval S (fun b => f (hh b)) P / laurentEval S (fun b => f (hh b)) Q :=
  empty_horizontal_rational_of_order he S f hf hθ hlam (empty_actual_signed_beta_board he f)

end Actual

section TwoCaps

variable {A : Type*} [CommRing A] {v r : ℕ}

private abbrev CapIndex (v r : ℕ) := Fin (r + 1) ⊕ Fin v

/-- Put the first left column in the distinguished position of the right cap.
The remaining columns have the order right then left. -/
private def capColumns (v r : ℕ) : CapIndex v r ≃ Fin r ⊕ Fin (v + 1) where
  toFun
    | .inl i => Fin.cases (.inr 0) Sum.inl i
    | .inr j => .inr j.succ
  invFun
    | .inl i => .inl i.succ
    | .inr i => Fin.cases (.inl 0) Sum.inr i
  left_inv := by
    rintro (i | j)
    · exact Fin.cases rfl (fun _ => rfl) i
    · rfl
  right_inv := by
    rintro (i | j)
    · rfl
    · exact Fin.cases rfl (fun _ => rfl) j

private def capBorder (v r : ℕ) : Unit ⊕ (Fin r ⊕ Fin v) ≃ CapIndex v r where
  toFun
    | .inl _ => .inl 0
    | .inr (.inl i) => .inl i.succ
    | .inr (.inr j) => .inr j
  invFun
    | .inl i => Fin.cases (.inl ()) (fun j => .inr (.inl j)) i
    | .inr j => .inr (.inr j)
  left_inv := by
    rintro (u | (i | j))
    · cases u
      rfl
    · rfl
    · rfl
  right_inv := by
    rintro (i | j)
    · exact Fin.cases rfl (fun _ => rfl) i
    · rfl

/-- The two rectangular caps in their bordered order. Exactly one right row
must use a left column. -/
def twoCapMatrix (L : Matrix (Fin v) (Fin (v + 1)) A)
    (R : Matrix (Fin (r + 1)) (Fin r) A) (C : Matrix (Fin (r + 1)) (Fin (v + 1)) A) :
    Matrix (CapIndex v r) (CapIndex v r) A :=
  (Matrix.fromBlocks R C 0 L).submatrix id (capColumns v r)

private theorem cap_term_card (L : Matrix (Fin v) (Fin (v + 1)) A)
    (R : Matrix (Fin (r + 1)) (Fin r) A) (C : Matrix (Fin (r + 1)) (Fin (v + 1)) A)
    (s : Finset (CapIndex v r))
    (hn : (Matrix.of (s.piecewise (twoCapMatrix 0 0 C) (twoCapMatrix L R 0))).det ≠ 0) :
    ∃ i : Fin (r + 1), s = {Sum.inl i} := by
  classical
  let M : Matrix (CapIndex v r) (CapIndex v r) A :=
    s.piecewise (twoCapMatrix 0 0 C) (twoCapMatrix L R 0)
  change M.det ≠ 0 at hn
  rw [Matrix.det_apply'] at hn
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hentry (j : CapIndex v r) : M (σ j) j ≠ 0 := by
    intro hz
    have hp : ∏ k, M (σ k) k = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hz
    exact hσ (by rw [hp, mul_zero])
  let right : Fin r → CapIndex v r := fun j => (capColumns v r).symm (.inl j)
  let remaining : Finset (CapIndex v r) :=
    (Finset.univ.image (Sum.inl : Fin (r + 1) → CapIndex v r)) \ s
  have hleft (i : Fin v) : Sum.inr i ∉ s := by
    intro hi
    exact hentry (σ.symm (.inr i)) (by
      cases hc : capColumns v r (σ.symm (.inr i)) <;>
        simp [M, Finset.piecewise, hi, twoCapMatrix, Matrix.fromBlocks, hc])
  have himage : Finset.univ.image (σ ∘ right) = remaining := by
    ext a
    constructor
    · intro ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      have hn' := hentry (right j)
      change σ (right j) ∈ remaining
      cases he : σ (right j) with
      | inr i =>
          exfalso
          apply hn'
          simp [M, Finset.piecewise, he, hleft, right, twoCapMatrix, Matrix.fromBlocks]
      | inl i =>
          refine Finset.mem_sdiff.mpr ⟨by simp, ?_⟩
          intro hi
          exact hn' (by simp [M, Finset.piecewise, he, hi, right, twoCapMatrix,
            Matrix.fromBlocks])
    · intro ha
      obtain ⟨ha, hs⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      let j := σ.symm (.inl i)
      have hj : σ j = .inl i := σ.apply_symm_apply _
      cases hcol : capColumns v r j with
      | inl k =>
          have hk : right k = j := (capColumns v r).injective (by simp [right, hcol])
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by
            change σ (right k) = .inl i
            rw [hk, hj]⟩
      | inr k =>
          exact (hentry j (by
            simp [M, Finset.piecewise, hj, hs, twoCapMatrix, Matrix.fromBlocks, hcol])).elim
  have hcount : remaining.card = r := by
    rw [← himage, Finset.card_image_of_injective]
    · simp
    · exact σ.injective.comp ((capColumns v r).symm.injective.comp Sum.inl_injective)
  have hs : s ⊆ Finset.univ.image (Sum.inl : Fin (r + 1) → CapIndex v r) := by
    intro i hi
    cases i with
    | inl j => simp
    | inr j => exact (hleft j hi).elim
  have hc := Finset.card_sdiff_add_card_eq_card hs
  change remaining.card + s.card = _ at hc
  rw [hcount, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Fintype.card_fin] at hc
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
  cases i with
  | inl j => exact ⟨j, hi⟩
  | inr j => exact (hleft j (hi ▸ Finset.mem_singleton_self _)).elim

private theorem cap_single_cross (L : Matrix (Fin v) (Fin (v + 1)) A)
    (R : Matrix (Fin (r + 1)) (Fin r) A) (i : Fin (r + 1)) (j : Fin (v + 1)) (a : A) :
    ((twoCapMatrix L R (0 : Matrix (Fin (r + 1)) (Fin (v + 1)) A)).updateRow (.inl i)
      (fun k => if capColumns v r k = .inr j then a else 0)).det =
      leftCofactor Rᵀ i * a * leftCofactor L j := by
  classical
  let K := (twoCapMatrix L R (0 : Matrix (Fin (r + 1)) (Fin (v + 1)) A)).updateRow (.inl i)
    (fun k => if capColumns v r k = .inr j then a else 0)
  let e := capBorder v r
  let f := capColumns v r
  let τ : Equiv.Perm (CapIndex v r) := Equiv.sumCongr i.cycleRange.symm (Equiv.refl _)
  let σ : Equiv.Perm (CapIndex v r) :=
    f.symm.permCongr (Equiv.sumCongr (Equiv.refl _) j.cycleRange.symm)
  let T : Matrix (Fin r ⊕ Fin v) (Fin r ⊕ Fin v) A :=
    Matrix.fromBlocks (R.submatrix i.succAbove id) 0 0 (L.submatrix id j.succAbove)
  have hm : ((K.submatrix τ σ).submatrix e e) =
      Matrix.fromBlocks (Matrix.of (fun _ _ : Unit => a)) 0
        (Matrix.of (fun k (_ : Unit) => Sum.elim (fun _ => 0) (fun b => L b j) k)) T := by
    have hcol (y : Unit ⊕ (Fin r ⊕ Fin v)) : capColumns v r (σ (e y)) =
        Equiv.sumCongr (Equiv.refl (Fin r)) j.cycleRange.symm (capColumns v r (e y)) := by
      change f (f.symm ((Equiv.sumCongr (Equiv.refl (Fin r)) j.cycleRange.symm) (f (e y)))) = _
      rw [Equiv.apply_symm_apply]
    ext x y
    simp only [Matrix.submatrix_apply, K, Matrix.updateRow_apply, twoCapMatrix, id_eq, hcol]
    rcases x with (u | (x | x)) <;> rcases y with (u' | (y | y)) <;>
      simp [e, τ, T, capColumns, capBorder, Matrix.fromBlocks, Matrix.submatrix_apply,
        Fin.succAbove_ne]
  have hrot : (K.submatrix τ σ).det =
      (-1 : A) ^ i.val * ((-1 : A) ^ j.val * K.det) := by
    rw [show K.submatrix τ σ = (K.submatrix id σ).submatrix τ id by rfl,
      Matrix.det_permute, Matrix.det_permute']
    simp [τ, σ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  have hc : (K.submatrix τ σ).det =
      a * (R.submatrix i.succAbove id).det * (L.submatrix id j.succAbove).det := by
    rw [← Matrix.det_submatrix_equiv_self e, hm, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_unique (n := Unit)]
    dsimp [T]
    rw [Matrix.det_fromBlocks_zero₁₂, mul_assoc]
  have hRi : (Rᵀ.submatrix id i.succAbove).det = (R.submatrix i.succAbove id).det := by
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
  have hs (n : ℕ) : (-1 : A) ^ n * (-1 : A) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  change K.det = _
  rw [leftCofactor, leftCofactor, hRi]
  calc
    K.det = (-1 : A) ^ i.val * ((-1 : A) ^ j.val * (K.submatrix τ σ).det) := by
      rw [hrot]
      linear_combination -K.det * ((-1 : A) ^ j.val * (-1 : A) ^ j.val) * hs i - K.det * hs j
    _ = _ := by rw [hc]; ring

/-- Imbalance-one Laplace elimination. Unlike a Schur complement with a chosen
cap minor as pivot, this formula works over a ring and inverts no cap minor. -/
theorem det_twoCapMatrix (L : Matrix (Fin v) (Fin (v + 1)) A)
    (R : Matrix (Fin (r + 1)) (Fin r) A) (C : Matrix (Fin (r + 1)) (Fin (v + 1)) A) :
    (twoCapMatrix L R C).det =
      ∑ i, ∑ j, leftCofactor Rᵀ i * C i j * leftCofactor L j := by
  classical
  let B := twoCapMatrix 0 0 C
  let E := twoCapMatrix L R (0 : Matrix (Fin (r + 1)) (Fin (v + 1)) A)
  let singles := Finset.univ.image (fun i : Fin (r + 1) => ({Sum.inl i} : Finset (CapIndex v r)))
  have hinj : Function.Injective (fun i : Fin (r + 1) => ({Sum.inl i} : Finset (CapIndex v r))) := by
    intro i j h
    simpa using h
  have hadd : twoCapMatrix L R C = B + E := by
    ext i j
    obtain ⟨j, rfl⟩ := (capColumns v r).symm.surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [B, E, twoCapMatrix, Matrix.submatrix_apply, Matrix.fromBlocks]
  rw [hadd]
  have hsum : (B + E).det = ∑ s : Finset (CapIndex v r),
      (Matrix.of (s.piecewise B E)).det :=
    Matrix.detRowAlternating.map_add_univ (fun i j => B i j) (fun i j => E i j)
  rw [hsum]
  rw [← Finset.sum_subset (s₁ := singles) (Finset.subset_univ _) (fun s _ hs => by
    change (Matrix.of (s.piecewise B E)).det = 0
    by_contra hn
    obtain ⟨i, rfl⟩ := cap_term_card L R C s hn
    exact hs (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))]
  rw [Finset.sum_image hinj.injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  let row : Fin (v + 1) → CapIndex v r → A :=
    fun j k => if capColumns v r k = .inr j then C i j else 0
  have hr : (∑ j, row j) = B (.inl i) := by
    funext k
    cases hk : capColumns v r k with
    | inl j => simp [row, B, twoCapMatrix, Matrix.submatrix_apply, Matrix.fromBlocks, hk]
    | inr j => simp [row, B, twoCapMatrix, Matrix.submatrix_apply, Matrix.fromBlocks, hk]
  have he : Matrix.of (({Sum.inl i} : Finset (CapIndex v r)).piecewise B E) =
      E.updateRow (.inl i) (∑ j, row j) := by
    rw [hr]
    ext j k
    by_cases hj : j = .inl i <;>
      simp [hj, Finset.piecewise, Matrix.updateRow_apply]
  change (Matrix.of (({Sum.inl i} : Finset (CapIndex v r)).piecewise B E)).det = _
  have hdet : (E.updateRow (.inl i) (∑ j, row j)).det =
      ∑ j, (E.updateRow (.inl i) (row j)).det := by
    have hd := Matrix.detRowAlternating.map_update_sum Finset.univ
      (Sum.inl i : CapIndex v r) row (fun i j => E i j)
    exact hd
  rw [he, hdet]
  exact Finset.sum_congr rfl fun j _ => cap_single_cross L R i j (C i j)

end TwoCaps

section TwoCapTransfer

variable {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι] {v r : ℕ}

private def padCapColumns {β : Type*} (W : Matrix β (Fin (v + 1)) A) :
    Matrix β (CapIndex v r) A :=
  fun i j => Sum.elim (fun _ => 0) (fun k => W i k) (capColumns v r j)

private def truncateOutgoing (Q : Matrix (Fin (r + 1)) ι (PowerSeries A)) (n : ℕ) :
    Matrix (CapIndex v r) (Fin n × ι) A :=
  fun i j => Sum.elim (fun k => (Q k j.2).coeff (n - j.1.val)) (fun _ => 0) i

/-- The finite Jacobi–Trudi block layout after the two caps and the period
blocks have been reindexed. This retains every cap and cross entry. -/
def twoCapBoard (L : Matrix (Fin v) (Fin (v + 1)) A)
    (R : Matrix (Fin (r + 1)) (Fin r) A)
    (M : Matrix ι ι (PowerSeries A)) (P : Matrix ι (Fin (v + 1)) (PowerSeries A))
    (Q : Matrix (Fin (r + 1)) ι (PowerSeries A))
    (C : Matrix (Fin (r + 1)) (Fin (v + 1)) (PowerSeries A)) (n : ℕ) :
    Matrix ((Fin n × ι) ⊕ CapIndex v r) ((Fin n × ι) ⊕ CapIndex v r) A :=
  Matrix.fromBlocks (toeplitz M n) (truncate (padCapColumns P) n)
    (truncateOutgoing Q n) (twoCapMatrix L R (C.map (PowerSeries.coeff n)))

private def capCovector {β : Type*} (Q : Matrix (Fin (r + 1)) β (PowerSeries A))
    (rho : Fin (r + 1) → A) : Matrix Unit β (PowerSeries A) :=
  fun _ j => ∑ i, PowerSeries.C (rho i) * Q i j

private theorem capCovector_mul {β γ : Type*} [Fintype β]
    (Q : Matrix (Fin (r + 1)) β (PowerSeries A)) (U : Matrix β γ (PowerSeries A))
    (rho : Fin (r + 1) → A) :
    capCovector (Q * U) rho = capCovector Q rho * U := by
  apply Matrix.ext
  intro i j
  simp only [capCovector, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The scalar `ρᵀ(C-QU)λ` after solving the middle symbol `MU=P`. -/
def twoCapTransfer (U : Matrix ι (Fin (v + 1)) (PowerSeries A))
    (Q : Matrix (Fin (r + 1)) ι (PowerSeries A))
    (C : Matrix (Fin (r + 1)) (Fin (v + 1)) (PowerSeries A))
    (rho : Fin (r + 1) → A) (lam : Fin (v + 1) → A) : PowerSeries A :=
  ∑ i, ∑ j, PowerSeries.C (rho i) * (C i j - (Q * U) i j) * PowerSeries.C (lam j)

/-- Finite elimination through the periodic block, followed by the two-cap
Laplace contraction. This is the coefficient form of the transfer formula. -/
theorem det_twoCapBoard (L : Matrix (Fin v) (Fin (v + 1)) A)
    (R : Matrix (Fin (r + 1)) (Fin r) A)
    (M : Matrix ι ι (PowerSeries A)) (P U : Matrix ι (Fin (v + 1)) (PowerSeries A))
    (Q : Matrix (Fin (r + 1)) ι (PowerSeries A))
    (C : Matrix (Fin (r + 1)) (Fin (v + 1)) (PowerSeries A))
    (hU : M * U = P) (hQ : ∀ i j, (Q i j).coeff 0 = 0)
    (hM : IsUnit ((M.map PowerSeries.constantCoeff).det)) (n : ℕ) :
    (twoCapBoard L R M P Q C n).det = (M.map PowerSeries.constantCoeff).det ^ n *
      (twoCapTransfer U Q C (leftCofactor Rᵀ) (leftCofactor L)).coeff n := by
  let T := toeplitz M n
  have ht : IsUnit T.det := by rw [det_toeplitz]; exact hM.pow _
  let : Invertible T := ((Matrix.isUnit_iff_isUnit_det T).mpr ht).invertible
  have hPad : M * (padCapColumns (r := r) U) = padCapColumns P := by
    apply Matrix.ext
    intro i j
    obtain ⟨j, rfl⟩ := (capColumns v r).symm.surjective j
    rcases j with j | j
    · simp [padCapColumns, Matrix.mul_apply]
    · simpa [padCapColumns, Matrix.mul_apply] using congrFun (congrFun hU i) j
  have hT : T * truncate (padCapColumns (r := r) U) n = truncate (padCapColumns P) n := by
    rw [← truncate_mul, hPad]
  have hs : ⅟T * truncate (padCapColumns (r := r) P) n = truncate (padCapColumns U) n := by
    rw [← hT, ← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
  have hcap : twoCapMatrix L R (C.map (PowerSeries.coeff n)) -
      truncateOutgoing Q n * truncate (padCapColumns U) n =
        twoCapMatrix L R ((C - Q * U).map (PowerSeries.coeff n)) := by
    apply Matrix.ext
    intro i j
    obtain ⟨j, rfl⟩ := (capColumns v r).symm.surjective j
    rcases i with i | i <;> rcases j with j | j
    · simp [twoCapMatrix, Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.sub_apply,
        Matrix.mul_apply, truncate, padCapColumns]
    · have hc := coeff_outgoing_mul (fun (_ : Unit) k => Q i k) (hQ i) U n j
      change ((Q * U) i j).coeff n = _ at hc
      simpa [twoCapMatrix, Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.sub_apply,
        Matrix.mul_apply, truncate, truncateOutgoing, outgoing, padCapColumns, map_sub] using
        congrArg (fun a => (C i j).coeff n - a) hc.symm
    · simp [twoCapMatrix, Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.sub_apply,
        Matrix.mul_apply, truncateOutgoing]
    · simp [twoCapMatrix, Matrix.submatrix_apply, Matrix.fromBlocks, Matrix.sub_apply,
        Matrix.mul_apply, truncateOutgoing]
  unfold twoCapBoard
  rw [Matrix.det_fromBlocks₁₁, Matrix.mul_assoc, hs, det_toeplitz, hcap, det_twoCapMatrix,
    twoCapTransfer, map_sum]
  simp only [map_sum, Matrix.map_apply, Matrix.sub_apply, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_C]

end TwoCapTransfer

section TwoCapRational

variable {A ι : Type*} [Field A] [Fintype ι] [DecidableEq ι] {v r p : ℕ}

omit [DecidableEq ι] in
private theorem twoCapTransfer_contracted (U : Matrix ι (Fin (v + 1)) (PowerSeries A))
    (Q : Matrix (Fin (r + 1)) ι (PowerSeries A))
    (C : Matrix (Fin (r + 1)) (Fin (v + 1)) (PowerSeries A))
    (rho : Fin (r + 1) → A) (lam : Fin (v + 1) → A) :
    capTransfer U (capCovector Q rho) (fun j => capCovector C rho () j) lam =
      twoCapTransfer U Q C rho lam := by
  unfold twoCapTransfer capTransfer
  rw [← capCovector_mul]
  simp only [capCovector, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The actual two-cap coefficient formula gives a rational series with its
original middle determinant as denominator, once the four symbols have been
expressed in residues. No additional determinant from a cap is inverted. -/
theorem rational_twoCapBoard (S : Subfield A) (h : ℤ → A)
    (L : Matrix (Fin v) (Fin (v + 1)) A) (R : Matrix (Fin (r + 1)) (Fin r) A)
    (M : Matrix ι ι (PowerSeries A)) (P : Matrix ι (Fin (v + 1)) (PowerSeries A))
    (Q : Matrix (Fin (r + 1)) ι (PowerSeries A))
    (C : Matrix (Fin (r + 1)) (Fin (v + 1)) (PowerSeries A))
    (hQ : ∀ i j, (Q i j).coeff 0 = 0)
    (hM : ((M.map PowerSeries.constantCoeff).det) ≠ 0)
    (m : Matrix ι ι (MvPolynomial (Option (Fin p)) S))
    (a : Matrix ι Unit (MvPolynomial (Option (Fin p)) S))
    (b : Matrix Unit ι (MvPolynomial (Option (Fin p)) S))
    (c : Matrix Unit Unit (MvPolynomial (Option (Fin p)) S))
    (hm : m.map (residueEval S h) = M)
    (ha : a.map (residueEval S h) = (PowerSeries.X : PowerSeries A) •
      contractedColumn P (leftCofactor L))
    (hb : b.map (residueEval S h) = capCovector Q (leftCofactor Rᵀ))
    (hc : c.map (residueEval S h) = (PowerSeries.X : PowerSeries A) •
      contractedCross (fun j => capCovector C (leftCofactor Rᵀ) () j) (leftCofactor L))
    (orient A₀ scale : S)
    (hscale : (scale : A) = (-1) ^ Fintype.card ι * (M.map PowerSeries.constantCoeff).det)
    (F : PowerSeries A) (hF₀ : F.coeff 0 = A₀)
    (hF : ∀ n, F.coeff (n + 1) = (orient : A) * ((-1 : A) ^ Fintype.card ι) ^ n *
      (twoCapBoard L R M P Q C n).det) :
    ∃ (num den : MvPolynomial (Option (Fin p)) S) (G : PowerSeries A),
      F = PowerSeries.rescale (scale : A) G ∧ residueEval S h den * G = residueEval S h num ∧
      PowerSeries.constantCoeff (residueEval S h den) = (M.map PowerSeries.constantCoeff).det := by
  have hunit : IsUnit ((M.map PowerSeries.constantCoeff).det) := isUnit_iff_ne_zero.mpr hM
  have hM' : IsUnit M.det := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have he : PowerSeries.constantCoeff M.det = (M.map PowerSeries.constantCoeff).det :=
      RingHom.map_det PowerSeries.constantCoeff M
    rwa [he]
  let U := M⁻¹ * P
  have hU : M * U = P := Matrix.mul_nonsing_inv_cancel_left M P hM'
  let V := twoCapTransfer U Q C (leftCofactor Rᵀ) (leftCofactor L)
  let α := orient * scale⁻¹
  let G : PowerSeries A := PowerSeries.C (A₀ : A) +
    PowerSeries.C (α : A) * (PowerSeries.X * V)
  have hnum := eval_capTransfer S h M P U (capCovector Q (leftCofactor Rᵀ))
    (fun j => capCovector C (leftCofactor Rᵀ) () j) (leftCofactor L) hU hM'
    m a b c hm ha hb hc
  rw [twoCapTransfer_contracted] at hnum
  have hden : residueEval S h m.det = M.det := by
    rw [RingHom.map_det]
    change (m.map (residueEval S h)).det = _
    rw [hm]
  refine ⟨MvPolynomial.C A₀ * m.det + MvPolynomial.C α * (Matrix.fromBlocks m a b c).det,
    m.det, G, ?_, ?_, ?_⟩
  · have hθ : (scale : A) ≠ 0 := by rw [hscale]; exact mul_ne_zero (pow_ne_zero _ (by simp)) hM
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
        rw [PowerSeries.coeff_rescale, pow_zero, one_mul, hF₀]
        simp [G]
    | succ n =>
        rw [hF, det_twoCapBoard L R M P U Q C hU hQ hunit, PowerSeries.coeff_rescale]
        have hG : G.coeff (n + 1) = (α : A) * V.coeff n := by
          simp [G, PowerSeries.coeff_succ_X_mul]
        rw [hG, pow_succ, show (α : A) = (orient : A) * (scale : A)⁻¹ by simp [α]]
        calc
          _ = (orient : A) * (scale : A) ^ n * V.coeff n := by
            rw [hscale, mul_pow]
            dsimp [V]
            ring
          _ = _ := by field_simp
  · have hC (x : S) : residueEval (p := p) S h (MvPolynomial.C x) = PowerSeries.C (x : A) := by
      simp [residueEval]
    rw [hden, map_add, map_mul, map_mul, hden, hnum, hC, hC]
    dsimp [G, V]
    ring
  · rw [hden, RingHom.map_det]
    rfl

end TwoCapRational

section FinalCut

variable {p w v r : ℕ} {ι : Type*}

/-- The label windows of the final private cut. The repeated blocks are in
`[P,2P)`, the left prefix is in `[0,P)`, and the right cap is in `[P,P+w]`;
the last two sets of labels on the right are stored relative to `P`. -/
structure FinalBetaCut (p w v r : ℕ) (ι : Type*) where
  leftBulk : EmptyBetaCut p v ι
  rightRows : Fin (r + 1) → Fin (w + 1)
  rightCols : Fin r → Fin (w + 1)

namespace FinalBetaCut

variable (B : FinalBetaCut p w v r ι)

/-- Literal rows in the order used by the finite transfer determinant. -/
def betaRow (n : ℕ) : (Fin n × ι) ⊕ CapIndex v r → ℤ
  | .inl (i, a) => ((i.val : ℤ) + 1) * p + (B.leftBulk.bulkRows a).val
  | .inr (.inl i) => ((n : ℤ) + 1) * p + (B.rightRows i).val
  | .inr (.inr i) => (B.leftBulk.leftRows i).val

/-- Literal columns with the distinguished left column placed in the right cap. -/
def betaCol (n : ℕ) : (Fin n × ι) ⊕ CapIndex v r → ℤ
  | .inl (j, b) => ((j.val : ℤ) + 1) * p + (B.leftBulk.bulkCols b).val
  | .inr j => match capColumns v r j with
    | .inl j => ((n : ℤ) + 1) * p + (B.rightCols j).val
    | .inr j => (B.leftBulk.leftCols j).val

variable {A : Type*} [CommRing A] (h : ℤ → A)

def right : Matrix (Fin (r + 1)) (Fin r) A :=
  fun i j => h (((B.rightRows i).val : ℤ) - (B.rightCols j).val)

def outgoingSymbol : Matrix (Fin (r + 1)) ι (PowerSeries A) :=
  fun i j =>
    let d : ℤ := ((B.rightRows i).val : ℤ) - (B.leftBulk.bulkCols j).val
    offset h p d - PowerSeries.C (h d)

def crossSymbol : Matrix (Fin (r + 1)) (Fin (v + 1)) (PowerSeries A) :=
  fun i j => offset h p ((p : ℤ) + (B.rightRows i).val - (B.leftBulk.leftCols j).val)

theorem outgoingSymbol_coeff_zero (i : Fin (r + 1)) (j : ι) :
    (B.outgoingSymbol h i j).coeff 0 = 0 := by
  rw [outgoingSymbol, map_sub, coeff_offset, PowerSeries.coeff_zero_C]
  simp

/-- The full two-cap matrix is the literal complete-index beta matrix. This
identity uses the geometric label windows, not a determinant hypothesis. -/
theorem betaBoard_eq (hz : ∀ b < 0, h b = 0) (n : ℕ) :
    Matrix.of (fun i j => h (B.betaRow n i - B.betaCol n j)) =
      twoCapBoard (B.leftBulk.left h) (B.right h) (B.leftBulk.bulk h)
        (B.leftBulk.incoming h) (B.outgoingSymbol h) (B.crossSymbol h) n := by
  apply Matrix.ext
  rintro (⟨i, a⟩ | (i | i)) (⟨j, b⟩ | j)
  · change h (((i.val : ℤ) + 1) * p + (B.leftBulk.bulkRows a).val -
      (((j.val : ℤ) + 1) * p + (B.leftBulk.bulkCols b).val)) =
        (if j.val ≤ i.val then (B.leftBulk.bulk h a b).coeff (i.val - j.val) else 0)
    by_cases hij : j.val ≤ i.val
    · rw [ite_eq_left hij, EmptyBetaCut.bulk, coeff_offset, Int.natCast_sub hij]
      congr 1
      ring
    · rw [ite_eq_right hij]
      apply hz
      have he := EmptyBetaCut.shifted_residue_lt (a := i.val) (b := j.val) (p := p)
        (x := (B.leftBulk.bulkRows a).val) (y := (B.leftBulk.bulkCols b).val)
        (by omega) (Int.natCast_nonneg _) (by have := (B.leftBulk.bulkRows a).isLt; omega)
        (Int.natCast_nonneg _)
      omega
  · obtain ⟨j, rfl⟩ := (capColumns v r).symm.surjective j
    rcases j with j | j
    · change h (((i.val : ℤ) + 1) * p + (B.leftBulk.bulkRows a).val -
        (((n : ℤ) + 1) * p + (B.rightCols j).val)) = 0
      apply hz
      have he := EmptyBetaCut.shifted_residue_lt
        (a := i.val) (b := n) (p := p) (x := (B.leftBulk.bulkRows a).val) (y := (B.rightCols j).val)
        (by have := i.isLt; omega) (Int.natCast_nonneg _) (by have := (B.leftBulk.bulkRows a).isLt; omega)
        (Int.natCast_nonneg _)
      omega
    · simp only [Matrix.of_apply, betaCol, twoCapBoard, Matrix.fromBlocks_apply₁₂, truncate,
        padCapColumns, Equiv.apply_symm_apply]
      change h (((i.val : ℤ) + 1) * p + (B.leftBulk.bulkRows a).val - (B.leftBulk.leftCols j).val) =
        (B.leftBulk.incoming h a j).coeff i.val
      rw [EmptyBetaCut.incoming, coeff_offset]
      congr 1
      ring
  · change h (((n : ℤ) + 1) * p + (B.rightRows i).val -
      (((j.val : ℤ) + 1) * p + (B.leftBulk.bulkCols b).val)) =
        (B.outgoingSymbol h i b).coeff (n - j.val)
    rw [outgoingSymbol, map_sub, coeff_offset, PowerSeries.coeff_C,
      ite_eq_right (show n - j.val ≠ 0 by have := j.isLt; omega), sub_zero,
      Int.natCast_sub j.isLt.le]
    congr 1
    ring
  · obtain ⟨j, rfl⟩ := (capColumns v r).symm.surjective j
    rcases j with j | j
    · change h (((n : ℤ) + 1) * p + (B.rightRows i).val -
        (((n : ℤ) + 1) * p + (B.rightCols j).val)) =
          h (((B.rightRows i).val : ℤ) - (B.rightCols j).val)
      congr 1
      ring
    · simp only [Matrix.of_apply, betaCol, twoCapBoard, Matrix.fromBlocks_apply₂₂, twoCapMatrix,
        Matrix.submatrix_apply, Equiv.apply_symm_apply]
      change h (((n : ℤ) + 1) * p + (B.rightRows i).val - (B.leftBulk.leftCols j).val) =
        (B.crossSymbol h i j).coeff n
      rw [crossSymbol, coeff_offset]
      congr 1
      ring
  · change h (((B.leftBulk.leftRows i).val : ℤ) -
      (((j.val : ℤ) + 1) * p + (B.leftBulk.bulkCols b).val)) = 0
    apply hz
    have hi := (B.leftBulk.leftRows i).isLt
    have hp := mul_nonneg (Int.natCast_nonneg j.val) (Int.natCast_nonneg p)
    nlinarith [Int.natCast_nonneg (B.leftBulk.bulkCols b).val]
  · obtain ⟨j, rfl⟩ := (capColumns v r).symm.surjective j
    rcases j with j | j
    · change h (((B.leftBulk.leftRows i).val : ℤ) -
        (((n : ℤ) + 1) * p + (B.rightCols j).val)) = 0
      apply hz
      have hi := (B.leftBulk.leftRows i).isLt
      have hp := mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg p)
      nlinarith [Int.natCast_nonneg (B.rightCols j).val]
    · simp only [Matrix.of_apply, betaRow, betaCol, twoCapBoard, Matrix.fromBlocks_apply₂₂, twoCapMatrix,
        Matrix.submatrix_apply, Equiv.apply_symm_apply]
      rfl

end FinalBetaCut
end FinalCut

section PositiveResidues

variable {p w v r : ℕ} {ι A : Type*} [Field A]
variable (B : FinalBetaCut p w v r ι) (S : Subfield A) (h : ℤ → A)

/-- The wrapped incoming correction belongs to the same field as the cap
minors: above the mark it contracts against an existing left-cap row. -/
theorem FinalBetaCut.incoming_correction_mem
    (hlam : ∀ j, leftCofactor (B.leftBulk.left h) j ∈ S)
    (hlow : ∀ b ≤ (w : ℤ), h b ∈ S)
    (hrow : ∀ i, w < (B.leftBulk.bulkRows i).val →
      ∃ k, B.leftBulk.leftRows k = B.leftBulk.bulkRows i) (i : ι) :
    (∑ j, leftCofactor (B.leftBulk.left h) j *
      h (((B.leftBulk.bulkRows i).val : ℤ) - (B.leftBulk.leftCols j).val)) ∈ S := by
  by_cases hi : w < (B.leftBulk.bulkRows i).val
  · obtain ⟨k, hk⟩ := hrow i hi
    have hzero := leftCofactor_contract_row (B.leftBulk.left h) k
    simp only [EmptyBetaCut.left, hk] at hzero
    rw [hzero]
    exact S.zero_mem
  · apply S.sum_mem
    intro j _
    exact S.mul_mem (hlam j) (hlow _ (by omega))

/-- The four evaluated symbols at the final private cut, with finite
corrections removed only after contraction by the cap vectors. -/
theorem FinalBetaCut.residue_symbols (hw : w < p) (hz : ∀ b < 0, h b = 0)
    (hlam : ∀ j, leftCofactor (B.leftBulk.left h) j ∈ S)
    (hrho : ∀ i, leftCofactor (B.right h)ᵀ i ∈ S)
    (hlow : ∀ b ≤ (w : ℤ), h b ∈ S)
    (hrow : ∀ i, w < (B.leftBulk.bulkRows i).val →
      ∃ k, B.leftBulk.leftRows k = B.leftBulk.bulkRows i) :
    ∃ (m : Matrix ι ι (MvPolynomial (Option (Fin p)) S))
      (a : Matrix ι Unit (MvPolynomial (Option (Fin p)) S))
      (b : Matrix Unit ι (MvPolynomial (Option (Fin p)) S))
      (c : Matrix Unit Unit (MvPolynomial (Option (Fin p)) S)),
      m.map (residueEval S h) = B.leftBulk.bulk h ∧
      a.map (residueEval S h) = (PowerSeries.X : PowerSeries A) •
        contractedColumn (B.leftBulk.incoming h) (leftCofactor (B.leftBulk.left h)) ∧
      b.map (residueEval S h) = capCovector (B.outgoingSymbol h) (leftCofactor (B.right h)ᵀ) ∧
      c.map (residueEval S h) = (PowerSeries.X : PowerSeries A) •
        contractedCross (fun j => capCovector (B.crossSymbol h) (leftCofactor (B.right h)ᵀ) () j)
          (leftCofactor (B.leftBulk.left h)) := by
  classical
  let E := residueEval (p := p) S h
  let lam (j : Fin (v + 1)) : S := ⟨leftCofactor (B.leftBulk.left h) j, hlam j⟩
  let rho (i : Fin (r + 1)) : S := ⟨leftCofactor (B.right h)ᵀ i, hrho i⟩
  have hC (c : S) : E (MvPolynomial.C c) = PowerSeries.C (c : A) := by
    simp [E, residueEval]
  have hm (i j : ι) : ∃ f, E f = B.leftBulk.bulk h i j := by
    apply eval_small_offset S h hz
    · have := (B.leftBulk.bulkCols j).isLt
      omega
    · have := (B.leftBulk.bulkRows i).isLt
      omega
  choose m hm using hm
  have ha (i : ι) : ∃ f, E f = PowerSeries.X *
      contractedColumn (B.leftBulk.incoming h) (leftCofactor (B.leftBulk.left h)) i () := by
    let d (j : Fin (v + 1)) := (p : ℤ) + (B.leftBulk.bulkRows i).val - (B.leftBulk.leftCols j).val
    let k : S := ⟨∑ j, (lam j : A) *
      h (((B.leftBulk.bulkRows i).val : ℤ) - (B.leftBulk.leftCols j).val),
      B.incoming_correction_mem S h hlam hlow hrow i⟩
    have hk : ∑ j, (lam j : A) * h (d j - p) = (k : A) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      dsimp [d]
      ring
    exact eval_contracted_offset S h hz d (fun j => by
      have h₁ := (B.leftBulk.bulkRows i).isLt
      have h₂ := (B.leftBulk.leftCols j).isLt
      dsimp [d]
      omega) lam k hk
  choose a ha using ha
  have hq (i : Fin (r + 1)) (j : ι) : ∃ f, E f = B.outgoingSymbol h i j := by
    let d := ((B.rightRows i).val : ℤ) - (B.leftBulk.bulkCols j).val
    have hi := (B.rightRows i).isLt
    have hj := (B.leftBulk.bulkCols j).isLt
    obtain ⟨f, hf⟩ := eval_small_offset S h hz
      (show -(p : ℤ) < d by dsimp [d]; omega) (show d < p by dsimp [d]; omega)
    let k : S := ⟨h d, hlow _ (by dsimp [d]; omega)⟩
    refine ⟨f - MvPolynomial.C k, ?_⟩
    rw [map_sub, hf, hC]
    rfl
  choose q hq using hq
  have hc (i : Fin (r + 1)) : ∃ f, E f = PowerSeries.X *
      ∑ j, PowerSeries.C (lam j : A) * B.crossSymbol h i j := by
    let d (j : Fin (v + 1)) := (p : ℤ) + (B.rightRows i).val - (B.leftBulk.leftCols j).val
    let k : S := ∑ j, lam j * (⟨h (d j - p), hlow _ (by
      have := (B.rightRows i).isLt
      dsimp [d]
      omega)⟩ : S)
    have hk : ∑ j, (lam j : A) * h (d j - p) = (k : A) := by
      change _ = S.subtype k
      simp [k, map_sum]
    exact eval_contracted_offset S h hz d (fun j => by
      have h₁ := (B.rightRows i).isLt
      have h₂ := (B.leftBulk.leftCols j).isLt
      dsimp [d]
      omega) lam k hk
  choose c hc using hc
  refine ⟨m, fun i _ => a i, fun _ j => ∑ i, MvPolynomial.C (rho i) * q i j,
    fun _ _ => ∑ i, MvPolynomial.C (rho i) * c i, Matrix.ext hm, ?_, ?_, ?_⟩
  · exact Matrix.ext fun i j => by cases j; exact ha i
  · apply Matrix.ext
    intro i j
    cases i
    change E (∑ i, MvPolynomial.C (rho i) * q i j) = _
    simp only [map_sum, map_mul, hC, hq, capCovector]
    rfl
  · apply Matrix.ext
    intro i j
    cases i
    cases j
    change E (∑ i, MvPolynomial.C (rho i) * c i) =
      PowerSeries.X * ∑ j, PowerSeries.C (lam j : A) *
        ∑ i, PowerSeries.C (rho i : A) * B.crossSymbol h i j
    simp only [map_sum, map_mul, hC, hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

variable [Fintype ι] [DecidableEq ι]

/-- Positive-width transfer after the signed alignment of the actual beta
lists. The middle determinant is explicitly the constant denominator. -/
theorem FinalBetaCut.rational_of_signed_labels (hw : w < p) (hz : ∀ b < 0, h b = 0)
    (hlam : ∀ j, leftCofactor (B.leftBulk.left h) j ∈ S)
    (hrho : ∀ i, leftCofactor (B.right h)ᵀ i ∈ S)
    (hlow : ∀ b ≤ (w : ℤ), h b ∈ S)
    (hrow : ∀ i, w < (B.leftBulk.bulkRows i).val →
      ∃ k, B.leftBulk.leftRows k = B.leftBulk.bulkRows i)
    (hM : ((B.leftBulk.bulk h).map PowerSeries.constantCoeff).det ≠ 0)
    (orient A₀ scale : S)
    (hscale : (scale : A) = (-1) ^ Fintype.card ι *
      ((B.leftBulk.bulk h).map PowerSeries.constantCoeff).det)
    (F : PowerSeries A) (hF₀ : F.coeff 0 = A₀)
    (hF : ∀ n, F.coeff (n + 1) = (orient : A) * ((-1 : A) ^ Fintype.card ι) ^ n *
      (Matrix.of (fun i j => h (B.betaRow n i - B.betaCol n j))).det) :
    ∃ (num den : MvPolynomial (Option (Fin p)) S) (G : PowerSeries A),
      F = PowerSeries.rescale (scale : A) G ∧ residueEval S h den * G = residueEval S h num ∧
      PowerSeries.constantCoeff (residueEval S h den) =
        ((B.leftBulk.bulk h).map PowerSeries.constantCoeff).det := by
  obtain ⟨m, a, b, c, hm, ha, hb, hc⟩ := B.residue_symbols S h hw hz hlam hrho hlow hrow
  exact rational_twoCapBoard S h (B.leftBulk.left h) (B.right h) (B.leftBulk.bulk h)
    (B.leftBulk.incoming h) (B.outgoingSymbol h) (B.crossSymbol h) (B.outgoingSymbol_coeff_zero h)
    hM m a b c hm ha hb hc orient A₀ scale hscale F hF₀ (fun n => by
      rw [hF, B.betaBoard_eq h hz n])

end PositiveResidues

section SignedFinalCut

private def moveRightFirst {α β γ : Type*} : α ⊕ (β ⊕ γ) ≃ β ⊕ (α ⊕ γ) where
  toFun
    | .inl a => .inr (.inl a)
    | .inr (.inl b) => .inl b
    | .inr (.inr c) => .inr (.inr c)
  invFun
    | .inl b => .inr (.inl b)
    | .inr (.inl a) => .inl a
    | .inr (.inr c) => .inr (.inr c)
  left_inv := by rintro (a | (b | c)) <;> rfl
  right_inv := by rintro (b | (a | c)) <;> rfl

private def threeBandIndex (n d a b : ℕ) :
    (Fin n × Fin d) ⊕ (Fin a ⊕ Fin b) ≃ Fin (a + (n * d + b)) :=
  moveRightFirst.trans <|
    (Equiv.sumCongr (Equiv.refl _) <|
      (Equiv.sumCongr ((Equiv.prodCongr Fin.revPerm (Equiv.refl _)).trans finProdFinEquiv)
        (Equiv.refl _)).trans finSumFinEquiv).trans finSumFinEquiv

private def threeBandLabels {n d a b p w : ℕ} (bulk : Fin d → Fin p)
    (right : Fin a → Fin (w + 1)) (left : Fin b → Fin p) :
    ((Fin n × Fin d) ⊕ (Fin a ⊕ Fin b)) → ℤ
  | .inl (j, i) => ((j.val : ℤ) + 1) * p + (bulk i).val
  | .inr (.inl i) => ((n : ℤ) + 1) * p + (right i).val
  | .inr (.inr i) => (left i).val

private theorem threeBand_anti {n d a b p w : ℕ} (bulk : Fin d → Fin p)
    (right : Fin a → Fin (w + 1)) (left : Fin b → Fin p)
    (hb : StrictAnti bulk) (hr : StrictAnti right) (hl : StrictAnti left) :
    StrictAnti (threeBandLabels bulk right left ∘ (threeBandIndex n d a b).symm) := by
  let e := threeBandIndex n d a b
  let k (i : Fin n × Fin d) : Fin (n * d) := finProdFinEquiv (i.1.rev, i.2)
  change StrictAnti (threeBandLabels bulk right left ∘ e.symm)
  intro i j hij
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · change a + (k i).val < a + (k j).val at hij
    have hh : EmptyBetaCut.descendingBlockIndex n d (.inl i) <
        EmptyBetaCut.descendingBlockIndex n d (.inl j) :=
      Nat.lt_of_add_lt_add_left hij
    exact EmptyBetaCut.middle_index_anti bulk hb i j hh
  · change a + (k i).val < j.val at hij
    have := j.isLt
    omega
  · change ((left j).val : ℤ) < ((i.1.val : ℤ) + 1) * p + (bulk i.2).val
    have h₁ : ((left j).val : ℤ) < p := by exact_mod_cast (left j).isLt
    nlinarith [mul_nonneg (Int.natCast_nonneg i.1.val) (Int.natCast_nonneg p),
      Int.natCast_nonneg (bulk i.2).val]
  · exact EmptyBetaCut.shifted_residue_lt
      (a := j.1.val) (b := n) (p := p) (x := (bulk j.2).val) (y := (right i).val)
      (by have := j.1.isLt; omega) (Int.natCast_nonneg _)
      (by have := (bulk j.2).isLt; omega) (Int.natCast_nonneg _)
  · change ((n : ℤ) + 1) * p + (right j).val < ((n : ℤ) + 1) * p + (right i).val
    have hh : ((right j).val : ℤ) < (right i).val := by
      exact_mod_cast (show (right j).val < (right i).val from hr hij)
    exact add_lt_add_right hh _
  · change ((left j).val : ℤ) < ((n : ℤ) + 1) * p + (right i).val
    have h₁ : ((left j).val : ℤ) < p := by exact_mod_cast (left j).isLt
    nlinarith [mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg p),
      Int.natCast_nonneg (right i).val]
  · change a + (n * d + i.val) < a + (k j).val at hij
    have := (k j).isLt
    omega
  · change a + (n * d + i.val) < j.val at hij
    have := j.isLt
    omega
  · change a + (n * d + i.val) < a + (n * d + j.val) at hij
    have hh : i < j := by change i.val < j.val; omega
    change ((left j).val : ℤ) < (left i).val
    exact_mod_cast (show (left j).val < (left i).val from hl hh)

private theorem threeBand_column_cycle (n d v r : ℕ) :
    let e := threeBandIndex n d (r + 1) v
    let f := (Equiv.sumCongr (Equiv.refl (Fin n × Fin d)) (capColumns v r)).trans
      ((threeBandIndex n d r (v + 1)).trans (finCongr (by omega)))
    let k : Fin (r + 1 + (n * d + v)) := ⟨r + n * d, by omega⟩
    f = e.trans k.cycleRange.symm := by
  intro e f k
  apply Equiv.ext
  intro a
  apply k.cycleRange.injective
  change k.cycleRange (f a) = k.cycleRange (k.cycleRange.symm (e a))
  rw [Equiv.apply_symm_apply]
  rcases a with a | (a | a)
  · let u := finProdFinEquiv (a.1.rev, a.2)
    have hu : f (.inl a) < k := by
      change r + u.val < r + n * d
      exact Nat.add_lt_add_left u.isLt r
    apply Fin.ext
    rw [Fin.coe_cycleRange_of_lt hu]
    change r + u.val + 1 = r + 1 + u.val
    omega
  · refine Fin.cases ?_ (fun a => ?_) a
    · rw [show f (.inr (.inl 0)) = k from Fin.ext rfl, Fin.cycleRange_self]
      exact Fin.ext rfl
    · have hu : f (.inr (.inl a.succ)) < k := by
        change a.val < r + n * d
        have := a.isLt
        omega
      apply Fin.ext
      rw [Fin.coe_cycleRange_of_lt hu]
      rfl
  · have hu : k < f (.inr (.inr a)) := by
      change r + n * d < r + (n * d + (a.val + 1))
      omega
    rw [Fin.cycleRange_of_gt hu]
    apply Fin.ext
    change r + (n * d + (a.val + 1)) = r + 1 + (n * d + a.val)
    omega

/-- Recover the exact sorting sign of a positive-width chart from its literal
beta ranges. Simultaneous reindexing puts the right cap first; the remaining
column permutation moves just the distinguished left column past the right
columns and the repeated blocks. -/
theorem FinalBetaCut.det_of_ranges {p w v r d m : ℕ} {A : Type*} [CommRing A]
    (B : FinalBetaCut p w v r (Fin d)) (h : ℤ → A) (hz : ∀ b < 0, h b = 0) (n : ℕ)
    (hBr : StrictAnti B.leftBulk.bulkRows) (hBc : StrictAnti B.leftBulk.bulkCols)
    (hLr : StrictAnti B.leftBulk.leftRows) (hLc : StrictAnti B.leftBulk.leftCols)
    (hRr : StrictAnti B.rightRows) (hRc : StrictAnti B.rightCols)
    {x y : Fin m → ℤ} (hx : StrictAnti x) (hy : StrictAnti y)
    (hrow : Set.range (B.betaRow n) = Set.range x)
    (hcol : Set.range (B.betaCol n) = Set.range y) :
    (Matrix.of (fun i j => h (x i - y j))).det =
      (-1 : A) ^ r * ((-1 : A) ^ d) ^ n *
        (twoCapBoard (B.leftBulk.left h) (B.right h) (B.leftBulk.bulk h)
          (B.leftBulk.incoming h) (B.outgoingSymbol h) (B.crossSymbol h) n).det := by
  classical
  let e := threeBandIndex n d (r + 1) v
  let g := threeBandIndex n d r (v + 1)
  let c := Equiv.sumCongr (Equiv.refl (Fin n × Fin d)) (capColumns v r)
  let f := c.trans (g.trans (finCongr (by omega : r + (n * d + (v + 1)) = r + 1 + (n * d + v))))
  let k : Fin (r + 1 + (n * d + v)) := ⟨r + n * d, by omega⟩
  let τ := k.cycleRange
  have he : f = e.trans τ.symm := threeBand_column_cycle n d v r
  let u := B.betaRow n ∘ e.symm
  let v' := B.betaCol n ∘ f.symm
  have hu : StrictAnti u := by
    have hEq : B.betaRow n = threeBandLabels B.leftBulk.bulkRows B.rightRows B.leftBulk.leftRows := by
      funext i
      rcases i with (⟨j, a⟩ | (i | i)) <;> rfl
    change StrictAnti (B.betaRow n ∘ e.symm)
    rw [hEq]
    exact threeBand_anti B.leftBulk.bulkRows B.rightRows B.leftBulk.leftRows hBr hRr hLr
  have hv : StrictAnti v' := by
    have h' := threeBand_anti (n := n) B.leftBulk.bulkCols B.rightCols B.leftBulk.leftCols hBc hRc hLc
    have hs : StrictMono (finCongr (by omega : r + (n * d + (v + 1)) = r + 1 + (n * d + v))).symm :=
      fun _ _ h => h
    have hEq : B.betaCol n = threeBandLabels B.leftBulk.bulkCols B.rightCols B.leftBulk.leftCols ∘ c := by
      funext a
      rcases a with (⟨i, j⟩ | j)
      · rfl
      · change (match capColumns v r j with
          | .inl k => ((n : ℤ) + 1) * p + (B.rightCols k).val
          | .inr k => (B.leftBulk.leftCols k).val) = _
        cases hcase : capColumns v r j <;> simp [c, hcase, threeBandLabels]
    change StrictAnti (B.betaCol n ∘ f.symm)
    rw [hEq]
    have hcancel : (⇑c : _ → _) ∘ (⇑c.symm : _ → _) = id :=
      funext c.apply_symm_apply
    simpa [f, g, Function.comp_assoc, ← Function.comp_assoc c c.symm, hcancel] using
      h'.comp_strictMono hs
  have hur : Set.range u = Set.range x := (EmptyBetaCut.range_reindex _ _).trans hrow
  have hvr : Set.range v' = Set.range y := (EmptyBetaCut.range_reindex _ _).trans hcol
  let eqv := (Equiv.ofInjective u hu.injective).trans
    ((Equiv.subtypeEquivRight (fun z => by rw [hur])).trans (Equiv.ofInjective x hx.injective).symm)
  have hcard : r + 1 + (n * d + v) = m := by simpa using Fintype.card_congr eqv
  let l := finCongr hcard
  have hX : u = x ∘ l :=
    (StrictAnti.range_inj_of_wellFoundedGT hu (hx.comp_strictMono (fun _ _ h => h))).mp
      (hur.trans (EmptyBetaCut.range_reindex _ _).symm)
  have hY : v' = y ∘ l :=
    (StrictAnti.range_inj_of_wellFoundedGT hv (hy.comp_strictMono (fun _ _ h => h))).mp
      (hvr.trans (EmptyBetaCut.range_reindex _ _).symm)
  let M := Matrix.of (fun i j => h (B.betaRow n i - B.betaCol n j))
  have hm : (Matrix.of (fun i j => h (x i - y j))).submatrix l l =
      (M.submatrix e.symm e.symm).submatrix id τ := by
    have hτ : ∀ j, f.symm j = e.symm (τ j) := by
      intro j
      rw [he]
      rfl
    apply Matrix.ext
    intro i j
    change h (x (l i) - y (l j)) = h (B.betaRow n (e.symm i) - B.betaCol n (e.symm (τ j)))
    rw [← hτ]
    change h (x (l i) - y (l j)) = h (u i - v' j)
    rw [hX, hY]
    rfl
  rw [← Matrix.det_submatrix_equiv_self l, hm, Matrix.det_permute',
    Matrix.det_submatrix_equiv_self]
  dsimp [M, τ]
  rw [B.betaBoard_eq h hz, Fin.sign_cycleRange]
  change ((↑((-1 : ℤˣ) ^ (r + n * d)) : ℤ) : A) * _ = _
  simp [pow_add, pow_mul, Nat.mul_comm, mul_assoc]

end SignedFinalCut

section PositiveActual

open SkewGluing SkewMarkedFactor

/-- The unnormalized ordinary row-power series, with the mark as its constant
coefficient. This is the series of `lem:ordinary-transfer`. -/
def ordinaryRowPowerSeries (ω : MarkedInner) : PowerSeries Lambda :=
  PowerSeries.mk (fun n => if n = 0 then normalizerRow ω else
    cellSchur (ω.compose (rowCells 0 (n : ℤ))))

set_option maxHeartbeats 800000 in
/-- Aligned Hall covariance for the actual unnormalized row coefficients.
The polynomial form records that its covariance scale is `ooChi ω / A`
when the normalizer `A` is inverted. It does not identify that quotient
with the signed middle determinant. -/
theorem ordinary_positive_row_hall {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    normalizerRow ω ^ k *
      SkewGluing.Plan.pDeriv (k * ω.period.toNat) ((ordinaryRowPowerSeries ω).coeff n) =
      if k ≤ n then ooSigma ω * ooChi ω ^ k * (ordinaryRowPowerSeries ω).coeff (n - k)
      else 0 := by
  open SkewGluing.Plan in
  let A := normalizerRow ω
  let F := ordinaryRowPowerSeries ω
  let δ := pDeriv (k * ω.period.toNat)
  have hA₀ : A ≠ 0 := MarkFacts.cellSchur_ne_zero hω.1.isSkew_W
  have hp : ω.width < ω.period.toNat := by
    have h : (ω.width : ℤ) < ω.period := hω.width_lt_period
    rw [← hω.1.period_toNat_cast] at h
    exact_mod_cast h
  have hA : δ A = 0 := by
    change pDeriv (k * ω.period.toNat) (cellSchur ω.W) = 0
    have hmul : ω.period.toNat ≤ k * ω.period.toNat := by
      simpa only [one_mul] using Nat.mul_le_mul_right ω.period.toNat (show 1 ≤ k from hk)
    exact pDeriv_cellSchur_eq_zero_of_span_lt (by
      change ω.width < k * ω.period.toNat
      omega)
  have hF₀ : F.coeff 0 = A := by simp [F, ordinaryRowPowerSeries, A]
  have hΦ (m : ℕ) (hm : 0 < m) :
      compositionMap ω (hh (m : ℤ)) = A ^ (m - 1) * F.coeff m := by
    let j : ℕ+ := ⟨m, hm⟩
    change compositionMap ω (hh ((j : ℕ) : ℤ)) = _
    rw [hh_pnat, compositionMap_X, modifiedGen, rowComposite_eq]
    change A ^ (m - 1) * cellSchur (ω.compose (rowCells 0 (m : ℤ))) = _
    rw [show F.coeff m = cellSchur (ω.compose (rowCells 0 (m : ℤ))) by
      change (ordinaryRowPowerSeries ω).coeff m = _
      rw [ordinaryRowPowerSeries, PowerSeries.coeff_mk, ite_eq_right hm.ne']]
  have ha (m : ℕ) (hm : 0 < m) :
      A ^ (m - 1) * δ (F.coeff m) =
        ooSigma ω * ooChi ω ^ k * compositionMap ω (hh ((m : ℤ) - k)) := by
    have h := oo_hall_covariance hω.1 ho (Nat.one_le_iff_ne_zero.mpr hk.ne') (hh (m : ℤ))
    rw [pDeriv_hh hk, hΦ m hm] at h
    change δ (A ^ (m - 1) * F.coeff m) = _ at h
    have hz : δ (A ^ (m - 1)) = 0 := by
      simp only [Derivation.leibniz_pow, hA, smul_zero]
    simpa only [Derivation.leibniz, hz, smul_eq_mul, mul_zero, add_zero] using h
  change A ^ k * δ (F.coeff n) =
    if k ≤ n then ooSigma ω * ooChi ω ^ k * F.coeff (n - k) else 0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hF₀, hA, mul_zero, ite_eq_right (by omega)]
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · have hz := ha n hn
    rw [hh_of_neg (show (n : ℤ) - k < 0 by omega), map_zero, mul_zero] at hz
    rw [(mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hA₀), mul_zero,
      ite_eq_right (by omega)]
  · have hpow : A ^ n = A * A ^ (n - 1) := by
      calc
        A ^ n = A ^ (n - 1 + 1) := congrArg (A ^ ·) (Nat.sub_add_cancel hn).symm
        _ = _ := by rw [pow_succ']
    rw [ite_eq_left le_rfl, Nat.sub_self, hF₀, hpow, mul_assoc, ha n hn]
    simp only [sub_self, hh_zero, map_one, mul_one]
    ring
  · rw [ite_eq_left hgt.le]
    apply (mul_right_inj' (pow_ne_zero (n - k - 1) hA₀)).mp
    calc
      A ^ (n - k - 1) * (A ^ k * δ (F.coeff n)) =
          A ^ (n - 1) * δ (F.coeff n) := by
        rw [← mul_assoc, ← pow_add, show n - k - 1 + k = n - 1 by omega]
      _ = _ := by
        rw [ha n hn, ← Int.natCast_sub hgt.le, hΦ (n - k) (by omega)]
        ring

/-- An admissible middle beta block gives the primitive denominator before or
after reduction. The injectivity required here is the coefficient-field
embedding *after* reduction, not a map from a characteristic-zero field. -/
theorem FinalBetaCut.symbol_constant_ne_zero {p w v r d : ℕ} {R A : Type*}
    [CommRing R] [Nontrivial R] [Field A] (B : FinalBetaCut p w v r (Fin d))
    (f : MvPolynomial ℕ+ R →+* A) (hf : Function.Injective f)
    (hBr : StrictAnti B.leftBulk.bulkRows) (hBc : StrictAnti B.leftBulk.bulkCols)
    (hadm : ∀ i, B.leftBulk.bulkCols i ≤ B.leftBulk.bulkRows i) :
    ((B.leftBulk.bulk (fun k => f (hallGen k))).map PowerSeries.constantCoeff).det ≠ 0 := by
  let x (i : Fin d) : ℤ := (B.leftBulk.bulkRows i).val
  let y (i : Fin d) : ℤ := (B.leftBulk.bulkCols i).val
  let M : Matrix (Fin d) (Fin d) (MvPolynomial ℕ+ R) :=
    Matrix.of (fun i j => hallGen (x i - y j))
  have hX : StrictAnti x := by
    intro i j hij
    change ((B.leftBulk.bulkRows j).val : ℤ) < (B.leftBulk.bulkRows i).val
    exact_mod_cast (show (B.leftBulk.bulkRows j).val < (B.leftBulk.bulkRows i).val from hBr hij)
  have hY : StrictAnti y := by
    intro i j hij
    change ((B.leftBulk.bulkCols j).val : ℤ) < (B.leftBulk.bulkCols i).val
    exact_mod_cast (show (B.leftBulk.bulkCols j).val < (B.leftBulk.bulkCols i).val from hBc hij)
  have hM : M.det ≠ 0 := hall_block_det_ne_zero hX hY (fun i => by
    change ((B.leftBulk.bulkCols i).val : ℤ) ≤ (B.leftBulk.bulkRows i).val
    exact_mod_cast (show (B.leftBulk.bulkCols i).val ≤ (B.leftBulk.bulkRows i).val from hadm i))
  have hm : ((B.leftBulk.bulk (fun k => f (hallGen k))).map PowerSeries.constantCoeff) =
      M.map f := by
    apply Matrix.ext
    intro i j
    simp [M, x, y, EmptyBetaCut.bulk, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_offset]
  have hd : f M.det = (M.map f).det := RingHom.map_det f M
  rw [hm, ← hd]
  exact (map_ne_zero_iff f hf).mpr hM

set_option maxHeartbeats 1000000 in
/-- Signed finite coefficient of the actual positive-width row power. The
geometric hypothesis names only the beta ranges, not their order, sign, or
the value of the determinant. -/
theorem FinalBetaCut.signed_actual_coeff {ω : MarkedInner} (hω : ω.IsLegal)
    {v r d : ℕ} {A : Type*} [Field A]
    (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d))
    (f : Lambda →+* A) (n : ℕ)
    (hBr : StrictAnti B.leftBulk.bulkRows) (hBc : StrictAnti B.leftBulk.bulkCols)
    (hLr : StrictAnti B.leftBulk.leftRows) (hLc : StrictAnti B.leftBulk.leftCols)
    (hRr : StrictAnti B.rightRows) (hRc : StrictAnti B.rightCols)
    (hrow : Set.range (B.betaRow n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.xi)
    (hcol : Set.range (B.betaCol n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.zeta) :
    (PowerSeries.map f (ordinaryRowPowerSeries ω)).coeff (n + 1) =
      (-1 : A) ^ r * ((-1 : A) ^ d) ^ n *
        (Matrix.of (fun i j => f (hh (B.betaRow n i - B.betaCol n j)))).det := by
  let D := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
  let P := (cellProfile D).2
  let h : ℤ → A := fun b => f (hh b)
  have hD : IsConnectedSkew D := hω.isConnectedSkew_compose (isConnectedSkew_rowCells (by omega))
  have hz (b : ℤ) (hb : b < 0) : h b = 0 := by simp [h, hh_of_neg hb]
  have hd := B.det_of_ranges h hz n hBr hBc hLr hLc hRr hRc P.xi_strictAnti P.zeta_strictAnti
    hrow hcol
  rw [← B.betaBoard_eq h hz n] at hd
  calc
    _ = f P.schur := by
      rw [PowerSeries.coeff_map, ordinaryRowPowerSeries, PowerSeries.coeff_mk,
        ite_eq_right (Nat.succ_ne_zero n), cellSchur_of_isConnectedSkew hD]
    _ = (Matrix.of (fun i j => h (P.xi i - P.zeta j))).det :=
      mapDet_of f (fun i j => hh (P.xi i - P.zeta j))
    _ = _ := hd

set_option maxHeartbeats 1000000 in
/-- Positive-width rational transfer for actual row powers from their label
windows and coefficient field. In particular the signed coefficient identity and
survival of the middle denominator are derived, not additional assumptions. -/
theorem FinalBetaCut.rational_of_actual_ranges {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    {v r d : ℕ} {A : Type*} [Field A] (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d))
    (f : Lambda →+* A) (hf : Function.Injective f) (S : Subfield A)
    (hBr : StrictAnti B.leftBulk.bulkRows) (hBc : StrictAnti B.leftBulk.bulkCols)
    (hLr : StrictAnti B.leftBulk.leftRows) (hLc : StrictAnti B.leftBulk.leftCols)
    (hRr : StrictAnti B.rightRows) (hRc : StrictAnti B.rightCols)
    (hadm : ∀ i, B.leftBulk.bulkCols i ≤ B.leftBulk.bulkRows i)
    (hrow : ∀ n, Set.range (B.betaRow n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.xi)
    (hcol : ∀ n, Set.range (B.betaCol n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.zeta)
    (hlam : ∀ j, leftCofactor (B.leftBulk.left (fun b => f (hh b))) j ∈ S)
    (hrho : ∀ i, leftCofactor (B.right (fun b => f (hh b)))ᵀ i ∈ S)
    (hlow : ∀ b ≤ (ω.width : ℤ), f (hh b) ∈ S)
    (hretain : ∀ i, ω.width < (B.leftBulk.bulkRows i).val →
      ∃ k, B.leftBulk.leftRows k = B.leftBulk.bulkRows i)
    (A₀ scale : S) (hA : (A₀ : A) = f (normalizerRow ω))
    (hscale : (scale : A) = (-1) ^ d *
      ((B.leftBulk.bulk (fun b => f (hh b))).map PowerSeries.constantCoeff).det) :
    ∃ (num den : MvPolynomial (Option (Fin ω.period.toNat)) S) (G : PowerSeries A),
      PowerSeries.map f (ordinaryRowPowerSeries ω) = PowerSeries.rescale (scale : A) G ∧
      laurentEval S (fun b => f (hh b)) den ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ A G =
        laurentEval S (fun b => f (hh b)) num / laurentEval S (fun b => f (hh b)) den := by
  let h : ℤ → A := fun b => f (hh b)
  have hw : ω.width < ω.period.toNat := by
    have hlt : (ω.width : ℤ) < ω.period := hω.width_lt_period
    rw [← hω.1.period_toNat_cast] at hlt
    exact_mod_cast hlt
  have hz (b : ℤ) (hb : b < 0) : h b = 0 := by simp [h, hh_of_neg hb]
  have hM : ((B.leftBulk.bulk h).map PowerSeries.constantCoeff).det ≠ 0 := by
    simpa only [h, hallGen_rat] using B.symbol_constant_ne_zero (R := ℚ) f hf hBr hBc hadm
  let F := PowerSeries.map f (ordinaryRowPowerSeries ω)
  have hF₀ : F.coeff 0 = A₀ := by simp [F, ordinaryRowPowerSeries, hA, PowerSeries.coeff_map]
  have horient : (((-1 : S) ^ r : S) : A) = (-1 : A) ^ r := by
    change S.subtype ((-1 : S) ^ r) = _
    rw [map_pow, map_neg, map_one]
  obtain ⟨num, den, G, hg, hden, hden₀⟩ := B.rational_of_signed_labels S h hw hz hlam hrho
    hlow hretain hM ((-1 : S) ^ r) A₀ scale (by simpa only [Fintype.card_fin] using hscale)
    F hF₀ (fun n => by
      simpa only [horient, Fintype.card_fin] using
        B.signed_actual_coeff hω.1 f n hBr hBc hLr hLc hRr hRc (hrow n) (hcol n))
  exact ⟨num, den, G, hg, laurent_fraction S h num den G hden (by rwa [hden₀])⟩

end PositiveActual

section OrdinaryCutGeometry

open SkewGluing SkewGluing.MarkedInner SkewRibbonPeriod

private theorem row_diag_pair {n : ℕ} {j : ℤ} (hj : 0 ≤ j) (hjn : j ≤ n) :
    diagLo (rowCells 0 ((n + 1 : ℕ) : ℤ)) j = 0 ∧
      diagHi (rowCells 0 ((n + 1 : ℕ) : ℤ)) j = 0 := by
  have hm : j ∈ contents (rowCells 0 ((n + 1 : ℕ) : ℤ)) := by
    rw [contents_rowCells, Finset.mem_Ico]
    exact ⟨hj, by omega⟩
  exact ⟨diagLo_rowCells hj (by omega), (mem_rowCells.mp (diagHi_mem hm)).1⟩

private theorem row_ord_corrections {ω : MarkedInner} {s t J a : ℤ} {n : ℕ}
    (hJ : 0 ≤ J) (hJn : J ≤ n) (ha : 0 < J ∨ ω.widthZ ≤ a) :
    let D := rowCells 0 ((n + 1 : ℕ) : ℤ)
    ω.ordGLo D s t J a = (if ω.ordT = 0 then
        if a < ω.widthZ ∧ a < t then -1 else 0 else 0) ∧
      ω.ordGHi D s t J a = (if ω.ordT = 0 then 0 else
        if a < ω.widthZ ∧ a < t then 1 else 0) := by
  let D := rowCells 0 ((n + 1 : ℕ) : ℤ)
  have hmin : minContent D = 0 := minContent_rowCells (by omega)
  have hmax : maxContent D = n := by
    dsimp [D]
    rw [maxContent_rowCells (by omega)]
    omega
  have hcur := row_diag_pair hJ hJn
  change diagLo D J = 0 ∧ diagHi D J = 0 at hcur
  change ω.ordGLo D s t J a = _ ∧ ω.ordGHi D s t J a = _
  rcases ha with hpos | hpriv
  · have hprev := row_diag_pair (n := n) (j := J - 1) (by omega) (by omega)
    change diagLo D (J - 1) = 0 ∧ diagHi D (J - 1) = 0 at hprev
    simp [ordGLo, ordGHi, hmin, hmax, hJn, hpos, hcur.1, hcur.2, hprev.1, hprev.2]
  · simp [ordGLo, ordGHi, hmin, hmax, hJn, not_lt.mpr hpriv, hcur.1, hcur.2]

private theorem row_ord_steps_sub_shift {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {s t : ℤ} (hph : ω.IsPhases s t)
    {n m : ℕ} {J J' a : ℤ} (hJ : 0 ≤ J) (hJn : J ≤ n) (hJ' : 0 ≤ J') (hJ'm : J' ≤ m)
    (ha : 0 ≤ a) (hband : (0 < J ∧ 0 < J') ∨ ω.widthZ ≤ a) :
    let D := rowCells 0 ((n + 1 : ℕ) : ℤ)
    let D' := rowCells 0 ((m + 1 : ℕ) : ℤ)
    ω.ordLo D J a - J * ω.rowShift = ω.ordLo D' J' a - J' * ω.rowShift ∧
      ω.ordHi D J a - J * ω.rowShift = ω.ordHi D' J' a - J' * ω.rowShift := by
  let D := rowCells 0 ((n + 1 : ℕ) : ℤ)
  let D' := rowCells 0 ((m + 1 : ℕ) : ℤ)
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by omega)
  have hD' : IsConnectedSkew D' := isConnectedSkew_rowCells (by omega)
  have hv (k : ℕ) (z : ℤ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ k) :
      ValidClass (minContent (rowCells 0 ((k + 1 : ℕ) : ℤ)))
        (maxContent (rowCells 0 ((k + 1 : ℕ) : ℤ))) ω.widthZ z a := by
    apply Or.inl
    rw [minContent_rowCells (by omega), maxContent_rowCells (by omega)]
    exact ⟨hz₀, by omega⟩
  have h₁ := row_ord_corrections (ω := ω) (s := s) (t := t) hJ hJn (hband.elim
    (fun hh => Or.inl hh.1) Or.inr)
  have h₂ := row_ord_corrections (ω := ω) (s := s) (t := t) hJ' hJ'm (hband.elim
    (fun hh => Or.inl hh.2) Or.inr)
  dsimp only at h₁ h₂
  change ω.ordLo D J a - J * ω.rowShift = _ ∧ ω.ordHi D J a - J * ω.rowShift = _
  constructor
  · rw [ordLo_formula hω hD ho hph ha (hv n J hJ hJn),
      ordLo_formula hω hD' ho hph ha (hv m J' hJ' hJ'm), h₁.1, h₂.1]
    ring
  · rw [ordHi_formula hω hD ho hph ha (hv n J hJ hJn),
      ordHi_formula hω hD' ho hph ha (hv m J' hJ' hJ'm), h₁.2, h₂.2]
    ring

private theorem row_ord_class_words {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {n : ℕ} {J a : ℤ}
    (hJ : 0 ≤ J) (hJn : J ≤ n) (ha : 0 ≤ a) (hap : a < ω.period)
    (hjoin : a = 0 → 0 < J) :
    let D := rowCells 0 ((n + 1 : ℕ) : ℤ)
    wordA (ω.compose D) (J * ω.period + a) = classBitLo ω.period (ω.ordLo D) J a ∧
      wordB (ω.compose D) (J * ω.period + a) = classBitHi ω.period (ω.ordHi D) J a := by
  let D := rowCells 0 ((n + 1 : ℕ) : ℤ)
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by omega)
  have hmin : minContent D = 0 := minContent_rowCells (by omega)
  have hmax : maxContent D = n := by
    dsimp [D]
    rw [maxContent_rowCells (by omega)]
    omega
  have hv : ValidClass (minContent D) (maxContent D) ω.widthZ J a :=
    Or.inl ⟨by rwa [hmin], by rwa [hmax]⟩
  have hpos : a = 0 → minContent D + 1 ≤ J := by
    intro he
    rw [hmin]
    have := hjoin he
    omega
  have hc := ord_classRows hω hD ho
  have harg : J * ω.period + a = (J - minContent D) * ω.period + a := by rw [hmin, sub_zero]
  exact ⟨hc.wordA_class' (hω.1.minContent_compose hD) harg ha hap hv hpos,
    hc.wordB_class' (hω.1.minContent_compose hD) harg ha hap hv hpos⟩

/-- Every interior tile of the actual ordinary row powers has the same two
words, including both exceptional seam residues. Away from the mark, the
comparison also holds for the first tile. -/
theorem ordinary_row_words_tile {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {s t : ℤ} (hph : ω.IsPhases s t)
    {n m : ℕ} {J J' a : ℤ}
    (hJ : 0 ≤ J) (hJn : J ≤ n) (hJ' : 0 ≤ J') (hJ'm : J' ≤ m)
    (ha : 0 ≤ a) (hap : a < ω.period) (hband : (0 < J ∧ 0 < J') ∨ ω.widthZ < a) :
    let F := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
    let F' := ω.compose (rowCells 0 ((m + 1 : ℕ) : ℤ))
    wordA F (J * ω.period + a) = wordA F' (J' * ω.period + a) ∧
      wordB F (J * ω.period + a) = wordB F' (J' * ω.period + a) := by
  have hw := hω.width_pos
  have hp := hω.width_lt_period
  have hjoin (he : a = 0) : 0 < J ∧ 0 < J' := hband.resolve_right (by omega)
  have h := row_ord_class_words hω ho hJ hJn ha hap (fun he => (hjoin he).1)
  have h' := row_ord_class_words hω ho hJ' hJ'm ha hap (fun he => (hjoin he).2)
  have hcur := row_ord_steps_sub_shift hω ho hph hJ hJn hJ' hJ'm ha
    (hband.elim Or.inl (fun hh => Or.inr hh.le))
  dsimp only at h h' hcur ⊢
  rw [h.1, h'.1, h.2, h'.2]
  by_cases hz : a = 0
  · obtain ⟨hjp, hjp'⟩ := hjoin hz
    have hprev := row_ord_steps_sub_shift hω ho hph (J := J - 1) (J' := J' - 1)
      (a := ω.period - 1) (n := n) (m := m) (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inr (by omega))
    dsimp only at hprev
    rw [hz] at hcur
    unfold classBitLo classBitHi
    simp only [hz, ite_true]
    exact ⟨by linear_combination hprev.1 - hcur.1, by linear_combination hprev.2 - hcur.2⟩
  · have hprev := row_ord_steps_sub_shift hω ho hph hJ hJn hJ' hJ'm
      (a := a - 1) (by omega) (hband.elim Or.inl (fun hh => Or.inr (by omega)))
    dsimp only at hprev
    unfold classBitLo classBitHi
    simp only [hz, ite_false]
    exact ⟨by linear_combination hprev.1 - hcur.1, by linear_combination hprev.2 - hcur.2⟩

/-- At the final private cut of each block, the actual row power has height one. -/
theorem ordinary_row_final_private {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    {n j : ℕ} (hj : j ≤ n) :
    IsSingletonAt (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))
      (((ω.period.toNat * j + (ω.period.toNat - 1) : ℕ)) : ℤ) := by
  let D := rowCells 0 ((n + 1 : ℕ) : ℤ)
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by omega)
  have hp : 2 ≤ ω.period := by
    have := hω.width_lt_period
    have := hω.width_pos
    omega
  have hspan : span D = n + 1 := by simp [D, span_rowCells]
  have hNew := compose_singleton hω.1 hD hp (show j < span D by rw [hspan]; omega)
  apply hNew.2.mpr
  have hm : minContent D = 0 := minContent_rowCells (by omega)
  unfold IsSingletonAt
  rw [hm, zero_add]
  exact (row_diag_pair (n := n) (j := j) (by positivity) (by exact_mod_cast hj)).1.trans
    (row_diag_pair (n := n) (j := j) (by positivity) (by exact_mod_cast hj)).2.symm

private theorem positive_row_span {ω : MarkedInner} (hω : ω.IsLegalNonempty) (n : ℕ) :
    (span (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))) : ℤ) =
      ((n : ℤ) + 1) * ω.period + ω.widthZ := by
  have hD : IsConnectedSkew (rowCells 0 ((n + 1 : ℕ) : ℤ)) :=
    isConnectedSkew_rowCells (by omega)
  have hs : span (rowCells 0 ((n + 1 : ℕ) : ℤ)) = n + 1 := by simp [span_rowCells]
  rw [span_compose hD hω.1, hs]
  push_cast
  change ((n : ℤ) + 1) * ω.period + ω.widthZ = _
  ring

/-- The prefix of the literal beta lists is the same prefix of the supplied inner. -/
theorem positive_row_beta_prefix {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (n : ℕ) {a : ℤ} (ha : 0 ≤ a) (hap : a < ω.period) :
    let F := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
    (a ∈ Set.range (cellProfile F).2.xi ↔ a ∈ Set.range (cellProfile ω.E).2.xi) ∧
      (a ∈ Set.range (cellProfile F).2.zeta ↔ a ∈ Set.range (cellProfile ω.E).2.zeta) := by
  let D := rowCells 0 ((n + 1 : ℕ) : ℤ)
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by omega)
  have hF := hω.1.isConnectedSkew_compose hD
  have hE := hω.1.1.1
  have hp := hω.1.period_pos
  have hw := hω.width_pos
  have hspan : (span (ω.compose D) : ℤ) = ((n : ℤ) + 1) * ω.period + ω.widthZ :=
    positive_row_span hω n
  have hspanE : (span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.1.span_eq
  have hn := mul_nonneg (Int.natCast_nonneg n) hp.le
  dsimp only
  by_cases h₀ : a = 0
  · subst a
    constructor
    · rw [range_mem_image, range_mem_image, mem_xi_iff_word hF, mem_xi_iff_word hE, hspan, hspanE]
      have hN : 0 < ((n : ℤ) + 1) * ω.period + ω.widthZ := by nlinarith
      exact iff_of_false (by rintro (hh | hh) <;> omega) (by rintro (hh | hh) <;> omega)
    · rw [range_mem_image, range_mem_image, mem_zeta_iff_word hF, mem_zeta_iff_word hE]
      simp
  · have h1 : 1 ≤ a := by omega
    have hA := hω.1.wordA_compose_first hD h1 (by omega : a ≤ ω.period - 1)
    have hB := hω.1.wordB_compose_first hD h1 (by omega : a ≤ ω.period - 1)
    constructor
    · rw [range_mem_image, range_mem_image, mem_xi_iff_word hF, mem_xi_iff_word hE, hspan, hspanE, hB]
      have hmax : a < ((n : ℤ) + 1) * ω.period + ω.widthZ := by nlinarith
      omega
    · rw [range_mem_image, range_mem_image, mem_zeta_iff_word hF, mem_zeta_iff_word hE, hspan, hspanE, hA]
      have hmax : a < ((n : ℤ) + 1) * ω.period + ω.widthZ := by nlinarith
      omega

/-- Each complete internal beta block of the literal positive row powers is
the translated block of the double. This includes the two exceptional seams. -/
theorem positive_row_beta_bulk {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {s t : ℤ} (hph : ω.IsPhases s t)
    {n : ℕ} {J a : ℤ} (hJ : 1 ≤ J) (hJn : J ≤ n) (ha : 0 ≤ a) (hap : a < ω.period) :
    let F := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
    let G := ω.compose (rowCells 0 2)
    (J * ω.period + a ∈ Set.range (cellProfile F).2.xi ↔
      ω.period + a ∈ Set.range (cellProfile G).2.xi) ∧
    (J * ω.period + a ∈ Set.range (cellProfile F).2.zeta ↔
      ω.period + a ∈ Set.range (cellProfile G).2.zeta) := by
  let D := rowCells 0 ((n + 1 : ℕ) : ℤ)
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by omega)
  have hD' : IsConnectedSkew (rowCells 0 2) := isConnectedSkew_rowCells (by omega)
  have hF := hω.1.isConnectedSkew_compose hD
  have hG := hω.1.isConnectedSkew_compose hD'
  have hspan : (span (ω.compose D) : ℤ) = ((n : ℤ) + 1) * ω.period + ω.widthZ :=
    positive_row_span hω n
  have hspan' : (span (ω.compose (rowCells 0 2)) : ℤ) = 2 * ω.period + ω.widthZ := by
    simpa using positive_row_span hω 1
  have hp := hω.1.period_pos
  have hw := hω.width_pos
  have hstart := mul_le_mul_of_nonneg_right hJ hp.le
  have hend := mul_le_mul_of_nonneg_right hJn hp.le
  have hlt : J * ω.period + a < ((n : ℤ) + 1) * ω.period + ω.widthZ := by nlinarith
  have hgt : 1 ≤ J * ω.period + a := by nlinarith
  have hW := ordinary_row_words_tile hω ho hph (n := n) (m := 1) (J := J) (J' := 1)
    (a := a) (by omega) hJn (by omega) (by omega) ha hap (Or.inl ⟨by omega, by omega⟩)
  simp only [Nat.reduceAdd, Nat.cast_ofNat, one_mul] at hW
  dsimp only
  constructor
  · rw [range_mem_image, range_mem_image, mem_xi_iff_word hF, mem_xi_iff_word hG, hspan, hspan', hW.2]
    omega
  · rw [range_mem_image, range_mem_image, mem_zeta_iff_word hF, mem_zeta_iff_word hG, hspan, hspan', hW.1]
    omega

/-- The final cap of the actual row power is the translated suffix of the
inner, including the highest row label. -/
theorem positive_row_beta_suffix {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (n : ℕ) {k : ℤ} (hk : ω.period ≤ k) (hkw : k ≤ ω.period + ω.widthZ) :
    let F := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
    (((n : ℤ) * ω.period + k) ∈ Set.range (cellProfile F).2.xi ↔
      k ∈ Set.range (cellProfile ω.E).2.xi) ∧
    (((n : ℤ) * ω.period + k) ∈ Set.range (cellProfile F).2.zeta ↔
      k ∈ Set.range (cellProfile ω.E).2.zeta) := by
  let D := rowCells 0 ((n + 1 : ℕ) : ℤ)
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by omega)
  have hF := hω.1.isConnectedSkew_compose hD
  have hE := hω.1.1.1
  have hp := hω.1.period_pos
  have hw := hω.width_lt_period
  have hn := mul_nonneg (Int.natCast_nonneg n) hp.le
  have hspan : (span (ω.compose D) : ℤ) = ((n : ℤ) + 1) * ω.period + ω.widthZ :=
    positive_row_span hω n
  have hspanE : (span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.1.span_eq
  dsimp only
  by_cases htop : k = ω.period + ω.widthZ
  · constructor
    · rw [range_mem_image, range_mem_image, mem_xi_iff_word hF, mem_xi_iff_word hE, hspan, hspanE]
      have he : (n : ℤ) * ω.period + k = ((n : ℤ) + 1) * ω.period + ω.widthZ := by rw [htop]; ring
      rw [he, htop]
      simp
    · rw [range_mem_image, range_mem_image, mem_zeta_iff_word hF, mem_zeta_iff_word hE, hspan, hspanE]
      have he : (n : ℤ) * ω.period + k = ((n : ℤ) + 1) * ω.period + ω.widthZ := by rw [htop]; ring
      have h₁ : k ≠ 0 := by omega
      have h₂ : (n : ℤ) * ω.period + k ≠ 0 := by nlinarith
      rw [he, htop]
      have hE₀ : ω.period + ω.widthZ ≠ 0 := by omega
      have hF₀ : ((n : ℤ) + 1) * ω.period + ω.widthZ ≠ 0 := by nlinarith
      simp [hE₀, hF₀]
  · have hspanD : span D = n + 1 := by simp [D, span_rowCells]
    have he : ((span D : ℤ) - 1) * ω.period + k = (n : ℤ) * ω.period + k := by
      rw [hspanD]
      push_cast
      ring
    have hkl : k < ω.period + ω.widthZ := lt_of_le_of_ne hkw htop
    have hW₁ : (ω.width : ℤ) + 1 ≤ k := by
      change ω.widthZ + 1 ≤ k
      omega
    have hW₂ : k ≤ ω.period + (ω.width : ℤ) - 1 := by
      change k ≤ ω.period + ω.widthZ - 1
      omega
    have hA := wordA_compose_last hω.1 hD hW₁ hW₂
    have hB := wordB_compose_last hω.1 hD hW₁ hW₂
    rw [he] at hA hB
    have hgt : 1 ≤ (n : ℤ) * ω.period + k := by nlinarith
    have hlt : (n : ℤ) * ω.period + k < ((n : ℤ) + 1) * ω.period + ω.widthZ := by
      calc
        _ < (n : ℤ) * ω.period + (ω.period + ω.widthZ) := add_lt_add_right hkl _
        _ = _ := by ring
    constructor
    · rw [range_mem_image, range_mem_image, mem_xi_iff_word hF, mem_xi_iff_word hE, hspan, hspanE, hB]
      omega
    · rw [range_mem_image, range_mem_image, mem_zeta_iff_word hF, mem_zeta_iff_word hE, hspan, hspanE, hA]
      omega

private def rowBetas (D : Diagram) : Finset ℤ := Finset.univ.image (cellProfile D).2.xi

private def colBetas (D : Diagram) : Finset ℤ := Finset.univ.image (cellProfile D).2.zeta

private theorem rowBetas_nonneg {D : Diagram} {a : ℤ} (ha : a ∈ rowBetas D) : 0 ≤ a := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact ((cellProfile D).2.xi_pos i).le

private theorem colBetas_nonneg {D : Diagram} {a : ℤ} (ha : a ∈ colBetas D) : 0 ≤ a := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact (cellProfile D).2.zeta_nonneg i

private theorem rowBetas_le_span {D : Diagram} (hD : IsConnectedSkew D)
    {a : ℤ} (ha : a ∈ rowBetas D) : a ≤ span D := by
  rcases (mem_xi_iff_word hD a).mp ha with h | h
  · exact h.le
  · exact h.2.1.le

private theorem colBetas_le_span {D : Diagram} (hD : IsConnectedSkew D)
    {a : ℤ} (ha : a ∈ colBetas D) : a ≤ span D := by
  rcases (mem_zeta_iff_word hD a).mp ha with h | h
  · rw [h]
    positivity
  · exact h.2.1.le

private theorem row_col_card (D : Diagram) : (rowBetas D).card = (colBetas D).card := by
  rw [rowBetas, colBetas, Finset.card_image_of_injective _ (cellProfile D).2.xi_strictAnti.injective,
    Finset.card_image_of_injective _ (cellProfile D).2.zeta_strictAnti.injective]

private def betaBands (p : ℤ) (X Y : Finset ℤ) : Finset ℤ × Finset ℤ × Finset ℤ :=
  (X.filter (· < p), Y.filter (fun k => p ≤ k ∧ k < 2 * p), X.filter (p ≤ ·))

private theorem betaBands_counts {ω : MarkedInner} (hω : ω.IsLegalNonempty) :
    let D := ω.compose (rowCells 0 2)
    let R := betaBands ω.period (rowBetas ω.E) (rowBetas D)
    let C := betaBands ω.period (colBetas ω.E) (colBetas D)
    C.1.card = R.1.card + 1 ∧ C.2.1.card = R.2.1.card ∧ R.2.2.card = C.2.2.card + 1 := by
  let F := ω.compose (rowCells 0 ((0 + 1 : ℕ) : ℤ))
  let D := ω.compose (rowCells 0 2)
  have hF : IsConnectedSkew F := hω.1.isConnectedSkew_compose (isConnectedSkew_rowCells (by decide))
  have hD : IsConnectedSkew D := hω.1.isConnectedSkew_compose (isConnectedSkew_rowCells (by decide))
  have hp := hω.1.period_pos
  have hw := hω.width_pos
  have hpc := hω.1.period_toNat_cast
  have hp₀ : 1 ≤ ω.period.toNat := by omega
  let a := ω.period.toNat - 1
  let b := ω.period.toNat * 1 + (ω.period.toNat - 1)
  have ha : (a : ℤ) = ω.period - 1 := by
    dsimp [a]
    rw [Nat.cast_sub hp₀, hpc]
    rfl
  have hb : (b : ℤ) = 2 * ω.period - 1 := by
    dsimp [b]
    rw [mul_one, Nat.cast_sub hp₀, hpc]
    norm_num
    ring
  have hspanF : (span F : ℤ) = ω.period + ω.widthZ := by
    simpa [F] using positive_row_span hω 0
  have hspanD : (span D : ℤ) = 2 * ω.period + ω.widthZ := by
    simpa using positive_row_span hω 1
  have hsingle : IsSingletonAt F (a : ℤ) := by
    simpa [F, a] using ordinary_row_final_private hω (n := 0) (j := 0) le_rfl
  have hheight := isSingletonAt_iff_height.mp hsingle
  have hab : a < span F := by omega
  rw [height_eq_labels hF hab] at hheight
  change SkewRibbonPeriod.height (rowBetas F) (colBetas F) a = 1 at hheight
  rw [ha] at hheight
  have hleftEq (B : Diagram → Finset ℤ) (hpos : ∀ D a, a ∈ B D → 0 ≤ a)
      (hwin : ∀ a, 0 ≤ a → a < ω.period → (a ∈ B F ↔ a ∈ B ω.E)) :
      (B F).filter (· ≤ ω.period - 1) = (B ω.E).filter (· < ω.period) := by
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hk, hkp⟩
      exact ⟨(hwin k (hpos F k hk) (by omega)).mp hk, by omega⟩
    · rintro ⟨hk, hkp⟩
      exact ⟨(hwin k (hpos ω.E k hk) hkp).mpr hk, by omega⟩
  have hleftR := hleftEq rowBetas (fun _ _ => rowBetas_nonneg) (fun k hk hk' => by
    simpa only [F, rowBetas, ← range_mem_image] using
      (positive_row_beta_prefix hω 0 hk hk').1)
  have hleftC := hleftEq colBetas (fun _ _ => colBetas_nonneg) (fun k hk hk' => by
    simpa only [F, colBetas, ← range_mem_image] using
      (positive_row_beta_prefix hω 0 hk hk').2)
  unfold SkewRibbonPeriod.height at hheight
  rw [hleftR, hleftC] at hheight
  have hrightR :
      ((rowBetas ω.E).filter (· < ω.period)).card + ((rowBetas ω.E).filter (ω.period ≤ ·)).card =
        (rowBetas ω.E).card := by
    simpa only [not_lt] using (rowBetas ω.E).card_filter_add_card_filter_not (· < ω.period)
  have hrightC :
      ((colBetas ω.E).filter (· < ω.period)).card + ((colBetas ω.E).filter (ω.period ≤ ·)).card =
        (colBetas ω.E).card := by
    simpa only [not_lt] using (colBetas ω.E).card_filter_add_card_filter_not (· < ω.period)
  have hmidA : IsSingletonAt D (a : ℤ) := by
    simpa [D, a] using ordinary_row_final_private hω (n := 1) (j := 0) (by decide)
  have hmidB : IsSingletonAt D (b : ℤ) := by
    simpa [D, b] using ordinary_row_final_private hω (n := 1) (j := 1) le_rfl
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  have hB : (b : ℤ) < (cellProfile D).2.xi 0 := by
    rw [← span_eq_xi_zero hD, hspanD, hb]
    omega
  have hmid := window_counts_profile (cellProfile D).2 v
    (show 0 ≤ (a : ℤ) by positivity) (show (a : ℤ) ≤ b by omega) hB
    (hv ▸ hmidA) (hv ▸ hmidB)
  have hinterval (x : ℤ) : (a : ℤ) < x ∧ x ≤ (b : ℤ) ↔ ω.period ≤ x ∧ x < 2 * ω.period := by
    rw [ha, hb]
    omega
  simp_rw [hinterval] at hmid
  dsimp [betaBands]
  exact ⟨by omega, hmid.symm, by have := row_col_card ω.E; omega⟩

private def sortedOffsets (W : Finset ℤ) (base : ℤ) (p : ℕ)
    (hW : ∀ z ∈ W, base ≤ z ∧ z < base + p) {k : ℕ} (hcard : W.card = k) :
    Fin k → Fin p := fun i =>
  ⟨(W.orderEmbOfFin hcard i.rev - base).toNat, by
    have h := hW _ (W.orderEmbOfFin_mem hcard i.rev)
    omega⟩

private theorem sortedOffsets_value (W : Finset ℤ) (base : ℤ) (p : ℕ)
    (hW : ∀ z ∈ W, base ≤ z ∧ z < base + p) {k : ℕ} (hcard : W.card = k) (i : Fin k) :
    ((sortedOffsets W base p hW hcard i).val : ℤ) = W.orderEmbOfFin hcard i.rev - base :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (hW _ (W.orderEmbOfFin_mem hcard i.rev)).1)

private theorem sortedOffsets_anti (W : Finset ℤ) (base : ℤ) (p : ℕ)
    (hW : ∀ z ∈ W, base ≤ z ∧ z < base + p) {k : ℕ} (hcard : W.card = k) :
    StrictAnti (sortedOffsets W base p hW hcard) := by
  intro i j hij
  apply (Int.ofNat_lt).mp
  rw [sortedOffsets_value, sortedOffsets_value]
  exact sub_lt_sub_right ((W.orderEmbOfFin hcard).strictMono (Fin.rev_lt_rev.mpr hij)) _

private theorem sortedOffsets_mem (W : Finset ℤ) (base : ℤ) (p : ℕ)
    (hW : ∀ z ∈ W, base ≤ z ∧ z < base + p) {k : ℕ} (hcard : W.card = k)
    (a : Fin p) :
    a ∈ Set.range (sortedOffsets W base p hW hcard) ↔ base + (a.val : ℤ) ∈ W := by
  constructor
  · rintro ⟨i, rfl⟩
    convert W.orderEmbOfFin_mem hcard i.rev using 1
    rw [sortedOffsets_value]
    ring
  · intro ha
    have hn : base + (a.val : ℤ) ∈ Set.range (W.orderEmbOfFin hcard) := by
      rw [W.range_orderEmbOfFin hcard]
      exact ha
    obtain ⟨i, hi⟩ := hn
    have he : ((sortedOffsets W base p hW hcard i.rev).val : ℤ) = a.val := by
      rw [sortedOffsets_value, Fin.rev_rev, hi]
      ring
    exact ⟨i.rev, Fin.ext (Int.natCast_inj.mp he)⟩

private theorem threeBand_range {p w n d r v : ℕ} (hp : 0 < p) (T : Set ℤ)
    (bulk : Fin d → Fin p) (right : Fin r → Fin (w + 1)) (left : Fin v → Fin p)
    (hbound : ∀ z ∈ T, 0 ≤ z ∧ z ≤ ((n : ℤ) + 1) * p + w)
    (hleft : ∀ a : Fin p, (a.val : ℤ) ∈ T ↔ a ∈ Set.range left)
    (hbulk : ∀ j : Fin n, ∀ a : Fin p,
      ((j.val : ℤ) + 1) * p + (a.val : ℤ) ∈ T ↔ a ∈ Set.range bulk)
    (hright : ∀ a : Fin (w + 1), ((n : ℤ) + 1) * p + (a.val : ℤ) ∈ T ↔
      a ∈ Set.range right) :
    Set.range (threeBandLabels (n := n) bulk right left) = T := by
  ext z
  constructor
  · rintro ⟨⟨i, j⟩ | (i | i), rfl⟩
    · exact (hbulk i (bulk j)).mpr ⟨j, rfl⟩
    · exact (hright (right i)).mpr ⟨i, rfl⟩
    · exact (hleft (left i)).mpr ⟨i, rfl⟩
  · intro hz
    obtain ⟨hz₀, hz₁⟩ := hbound z hz
    by_cases hlo : z < p
    · let a : Fin p := ⟨z.toNat, by omega⟩
      have ha : (a.val : ℤ) = z := Int.toNat_of_nonneg hz₀
      obtain ⟨i, hi⟩ := (hleft a).mp (by rwa [ha])
      exact ⟨.inr (.inr i), by change ((left i).val : ℤ) = z; rw [hi, ha]⟩
    · by_cases hhi : ((n : ℤ) + 1) * p ≤ z
      · let a : Fin (w + 1) := ⟨(z - ((n : ℤ) + 1) * p).toNat, by omega⟩
        have ha : (a.val : ℤ) = z - ((n : ℤ) + 1) * p :=
          Int.toNat_of_nonneg (sub_nonneg.mpr hhi)
        have he : ((n : ℤ) + 1) * p + (a.val : ℤ) = z := by omega
        obtain ⟨i, hi⟩ := (hright a).mp (by rwa [he])
        exact ⟨.inr (.inl i), by
          change ((n : ℤ) + 1) * p + ((right i).val : ℤ) = z
          rwa [hi]⟩
      · have hp' : (0 : ℤ) < p := by exact_mod_cast hp
        let J := z / (p : ℤ)
        let b := z % (p : ℤ)
        have hb₀ : 0 ≤ b := Int.emod_nonneg _ hp'.ne'
        have hb₁ : b < p := Int.emod_lt_of_pos _ hp'
        have hJ₀ : 0 ≤ J := Int.ediv_nonneg hz₀ hp'.le
        have hsplit : (p : ℤ) * J + b = z := Int.mul_ediv_add_emod _ _
        have hJ : 0 < J := by
          by_contra hn
          have hzero : J = 0 := by omega
          rw [hzero, mul_zero, zero_add] at hsplit
          omega
        have hJn : J ≤ n := by
          by_contra hn
          have hmul := mul_le_mul_of_nonneg_left (show (n : ℤ) + 1 ≤ J by omega) hp'.le
          nlinarith
        let i : Fin n := ⟨(J - 1).toNat, by omega⟩
        let a : Fin p := ⟨b.toNat, by omega⟩
        have hi : (i.val : ℤ) + 1 = J := by dsimp [i]; omega
        have ha : (a.val : ℤ) = b := Int.toNat_of_nonneg hb₀
        have he : ((i.val : ℤ) + 1) * p + (a.val : ℤ) = z := by rw [hi, ha, mul_comm]; exact hsplit
        obtain ⟨k, hk⟩ := (hbulk i a).mp (by rwa [he])
        exact ⟨.inl (i, k), by change ((i.val : ℤ) + 1) * p + ((bulk k).val : ℤ) = z; rwa [hk]⟩

set_option maxHeartbeats 1500000 in
/-- Assemble the final cut of the actual positive-width chart. Its finite
labels are taken from the first copy and the double. There are no supplied
beta-range or block-size premises. -/
theorem exists_final_beta_cut {ω : MarkedInner} (hω : ω.IsLegalNonempty) (ho : ω.IsOrdinary) :
    ∃ (v r d : ℕ) (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d)),
      StrictAnti B.leftBulk.bulkRows ∧ StrictAnti B.leftBulk.bulkCols ∧
      StrictAnti B.leftBulk.leftRows ∧ StrictAnti B.leftBulk.leftCols ∧
      StrictAnti B.rightRows ∧ StrictAnti B.rightCols ∧
      (∀ n, Set.range (B.betaRow n) =
        Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.xi) ∧
      (∀ n, Set.range (B.betaCol n) =
        Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.zeta) := by
  obtain ⟨s, t, hph⟩ := hω.exists_phases
  let p := ω.period.toNat
  let D := ω.compose (rowCells 0 2)
  let R := betaBands ω.period (rowBetas ω.E) (rowBetas D)
  let C := betaBands ω.period (colBetas ω.E) (colBetas D)
  have hpC : (p : ℤ) = ω.period := hω.1.period_toNat_cast
  have hp : 0 < p := by have := hω.1.period_pos; omega
  have hE := hω.1.1.1
  have hEspan : (span ω.E : ℤ) = ω.period + ω.width := hω.1.1.span_eq
  obtain ⟨hL, hM, hR⟩ := betaBands_counts hω
  change C.1.card = R.1.card + 1 at hL
  change C.2.1.card = R.2.1.card at hM
  change R.2.2.card = C.2.2.card + 1 at hR
  have hLr (k : ℤ) (hk : k ∈ R.1) : 0 ≤ k ∧ k < (0 : ℤ) + p := by
    have hm := Finset.mem_filter.mp hk
    exact ⟨rowBetas_nonneg hm.1, by rw [zero_add, hpC]; exact hm.2⟩
  have hLc (k : ℤ) (hk : k ∈ C.1) : 0 ≤ k ∧ k < (0 : ℤ) + p := by
    have hm := Finset.mem_filter.mp hk
    exact ⟨colBetas_nonneg hm.1, by rw [zero_add, hpC]; exact hm.2⟩
  have hBr (k : ℤ) (hk : k ∈ R.2.1) : ω.period ≤ k ∧ k < ω.period + p := by
    have hm := (Finset.mem_filter.mp hk).2
    rw [hpC]
    omega
  have hBc (k : ℤ) (hk : k ∈ C.2.1) : ω.period ≤ k ∧ k < ω.period + p := by
    have hm := (Finset.mem_filter.mp hk).2
    rw [hpC]
    omega
  have hRr (k : ℤ) (hk : k ∈ R.2.2) : ω.period ≤ k ∧ k < ω.period + (ω.width + 1 : ℕ) := by
    have hm := Finset.mem_filter.mp hk
    have hs := rowBetas_le_span hE hm.1
    exact ⟨hm.2, by omega⟩
  have hRc (k : ℤ) (hk : k ∈ C.2.2) : ω.period ≤ k ∧ k < ω.period + (ω.width + 1 : ℕ) := by
    have hm := Finset.mem_filter.mp hk
    have hs := colBetas_le_span hE hm.1
    exact ⟨hm.2, by omega⟩
  let v := R.1.card
  let r := C.2.2.card
  let d := R.2.1.card
  let B : FinalBetaCut p ω.width v r (Fin d) :=
    { leftBulk :=
        { leftRows := sortedOffsets R.1 0 p hLr rfl
          leftCols := sortedOffsets C.1 0 p hLc hL
          bulkRows := sortedOffsets R.2.1 ω.period p hBr rfl
          bulkCols := sortedOffsets C.2.1 ω.period p hBc hM }
      rightRows := sortedOffsets R.2.2 ω.period (ω.width + 1) hRr hR
      rightCols := sortedOffsets C.2.2 ω.period (ω.width + 1) hRc rfl }
  refine ⟨v, r, d, B, sortedOffsets_anti _ _ _ hBr rfl, sortedOffsets_anti _ _ _ hBc hM,
    sortedOffsets_anti _ _ _ hLr rfl, sortedOffsets_anti _ _ _ hLc hL,
    sortedOffsets_anti _ _ _ hRr hR, sortedOffsets_anti _ _ _ hRc rfl, ?_, ?_⟩
  · intro n
    let F := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
    have hF : IsConnectedSkew F := hω.1.isConnectedSkew_compose (isConnectedSkew_rowCells (by omega))
    have hspan : (span F : ℤ) = ((n : ℤ) + 1) * p + ω.width := by
      rw [hpC]
      exact positive_row_span hω n
    have he : B.betaRow n = threeBandLabels B.leftBulk.bulkRows B.rightRows B.leftBulk.leftRows := by
      funext a
      rcases a with (⟨j, i⟩ | (i | i)) <;> rfl
    rw [he]
    apply threeBand_range hp
    · intro z hz
      have h := (range_mem_image _ _).mp hz
      exact ⟨rowBetas_nonneg h, by rw [← hspan]; exact rowBetas_le_span hF h⟩
    · intro a
      have ha : (a.val : ℤ) < ω.period := by rw [← hpC]; exact_mod_cast a.isLt
      refine (positive_row_beta_prefix hω n (Int.natCast_nonneg _) ha).1.trans ?_
      rw [range_mem_image, show B.leftBulk.leftRows = sortedOffsets R.1 0 p hLr rfl by rfl,
        sortedOffsets_mem, zero_add]
      simp [R, betaBands, rowBetas, ha]
    · intro j a
      have ha : (a.val : ℤ) < ω.period := by rw [← hpC]; exact_mod_cast a.isLt
      rw [hpC]
      refine (positive_row_beta_bulk hω ho hph
        (J := (j.val : ℤ) + 1) (n := n) (a := a.val) (by omega)
        (by have := j.isLt; omega) (Int.natCast_nonneg _) ha).1.trans ?_
      rw [range_mem_image, show B.leftBulk.bulkRows =
        sortedOffsets R.2.1 ω.period p hBr rfl by rfl, sortedOffsets_mem]
      simp [R, betaBands, rowBetas, D, show ω.period ≤ ω.period + (a.val : ℤ) by omega,
        show ω.period + (a.val : ℤ) < 2 * ω.period by omega]
    · intro a
      have ha : (a.val : ℤ) ≤ ω.width := by have := a.isLt; omega
      have hshift : ((n : ℤ) + 1) * p + (a.val : ℤ) =
          (n : ℤ) * ω.period + (ω.period + a.val) := by rw [hpC]; ring
      rw [hshift]
      refine (positive_row_beta_suffix hω n (k := ω.period + a.val) (by omega) (by
        change ω.period + (a.val : ℤ) ≤ ω.period + (ω.width : ℤ); omega)).1.trans ?_
      rw [range_mem_image, show B.rightRows = sortedOffsets R.2.2 ω.period (ω.width + 1) hRr hR by rfl,
        sortedOffsets_mem]
      simp [R, betaBands, rowBetas, show ω.period ≤ ω.period + (a.val : ℤ) by omega]
  · intro n
    let F := ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))
    have hF : IsConnectedSkew F := hω.1.isConnectedSkew_compose (isConnectedSkew_rowCells (by omega))
    have hspan : (span F : ℤ) = ((n : ℤ) + 1) * p + ω.width := by
      rw [hpC]
      exact positive_row_span hω n
    let e := Equiv.sumCongr (Equiv.refl (Fin n × Fin d)) (capColumns v r)
    have he : B.betaCol n = threeBandLabels B.leftBulk.bulkCols B.rightCols B.leftBulk.leftCols ∘ e := by
      funext i
      rcases i with (⟨j, i⟩ | i)
      · rfl
      · cases hi : capColumns v r i <;> simp [FinalBetaCut.betaCol, threeBandLabels, e, hi]
    rw [he, EmptyBetaCut.range_reindex]
    apply threeBand_range hp
    · intro z hz
      have h := (range_mem_image _ _).mp hz
      exact ⟨colBetas_nonneg h, by rw [← hspan]; exact colBetas_le_span hF h⟩
    · intro a
      have ha : (a.val : ℤ) < ω.period := by rw [← hpC]; exact_mod_cast a.isLt
      refine (positive_row_beta_prefix hω n (Int.natCast_nonneg _) ha).2.trans ?_
      rw [range_mem_image, show B.leftBulk.leftCols = sortedOffsets C.1 0 p hLc hL by rfl,
        sortedOffsets_mem, zero_add]
      simp [C, betaBands, colBetas, ha]
    · intro j a
      have ha : (a.val : ℤ) < ω.period := by rw [← hpC]; exact_mod_cast a.isLt
      rw [hpC]
      refine (positive_row_beta_bulk hω ho hph (J := (j.val : ℤ) + 1) (n := n) (a := a.val)
        (by omega) (by have := j.isLt; omega) (Int.natCast_nonneg _) ha).2.trans ?_
      rw [range_mem_image, show B.leftBulk.bulkCols =
        sortedOffsets C.2.1 ω.period p hBc hM by rfl, sortedOffsets_mem]
      simp [C, betaBands, colBetas, D, show ω.period ≤ ω.period + (a.val : ℤ) by omega,
        show ω.period + (a.val : ℤ) < 2 * ω.period by omega]
    · intro a
      have ha : (a.val : ℤ) ≤ ω.width := by have := a.isLt; omega
      have hshift : ((n : ℤ) + 1) * p + (a.val : ℤ) =
          (n : ℤ) * ω.period + (ω.period + a.val) := by rw [hpC]; ring
      rw [hshift]
      refine (positive_row_beta_suffix hω n (k := ω.period + a.val) (by omega) (by
        change ω.period + (a.val : ℤ) ≤ ω.period + (ω.width : ℤ); omega)).2.trans ?_
      rw [range_mem_image, show B.rightCols = sortedOffsets C.2.2 ω.period (ω.width + 1) hRc rfl by rfl,
        sortedOffsets_mem]
      simp [C, betaBands, colBetas, show ω.period ≤ ω.period + (a.val : ℤ) by omega]


set_option maxHeartbeats 1000000 in
/-- Outside the mark, a bulk row label is a retained left-cap row label. -/
theorem FinalBetaCut.retain_high_rows_of_ranges {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {v r d : ℕ} (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d))
    (hrow : ∀ n, Set.range (B.betaRow n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.xi)
    (i : Fin d) (hi : ω.width < (B.leftBulk.bulkRows i).val) :
    ∃ j, B.leftBulk.leftRows j = B.leftBulk.bulkRows i := by
  let a : ℤ := (B.leftBulk.bulkRows i).val
  let F := ω.compose (rowCells 0 ((0 + 1 : ℕ) : ℤ))
  let D := ω.compose (rowCells 0 ((1 + 1 : ℕ) : ℤ))
  have hF : IsConnectedSkew F := hω.1.isConnectedSkew_compose (isConnectedSkew_rowCells (by decide))
  have hD : IsConnectedSkew D := hω.1.isConnectedSkew_compose (isConnectedSkew_rowCells (by decide))
  have hpC := hω.1.period_toNat_cast
  have ha : ω.widthZ < a := by
    change (ω.width : ℤ) < ((B.leftBulk.bulkRows i).val : ℤ)
    exact_mod_cast hi
  have hap : a < ω.period := by
    change ((B.leftBulk.bulkRows i).val : ℤ) < ω.period
    have hiP : ((B.leftBulk.bulkRows i).val : ℤ) < (ω.period.toNat : ℤ) := by
      exact_mod_cast (B.leftBulk.bulkRows i).isLt
    exact hiP.trans_le hpC.le
  have ha₀ : 0 ≤ a := by positivity
  have hspan : (span D : ℤ) = 2 * ω.period + ω.widthZ := by simpa [D] using positive_row_span hω 1
  have hspanF : (span F : ℤ) = ω.period + ω.widthZ := by simpa [F] using positive_row_span hω 0
  have hR : ω.period + a ∈ Set.range (cellProfile D).2.xi := by
    rw [← hrow 1]
    exact ⟨.inl (0, i), by simp [FinalBetaCut.betaRow, hpC, a]⟩
  have hw := hω.width_pos
  have hbit : wordB D (ω.period + a) = 1 := by
    have hm := (range_mem_image _ _).mp hR
    rcases (mem_xi_iff_word hD _).mp hm with he | he
    · rw [hspan] at he
      omega
    · exact he.2.2
  obtain ⟨s, t, hph⟩ := hω.exists_phases
  have hwords := ordinary_row_words_tile hω ho hph (n := 1) (m := 0)
    (J := 1) (J' := 0) (a := a) (by omega) (by omega) (by omega) (by omega) ha₀ hap (Or.inr ha)
  have hw' : wordB D (ω.period + a) = wordB F a := by
    simpa only [F, D, one_mul, zero_mul, zero_add] using hwords.2
  have hbitF : wordB F a = 1 := hw' ▸ hbit
  have hm : a ∈ Set.range (cellProfile F).2.xi :=
    (range_mem_image _ _).mpr ((mem_xi_iff_word hF a).mpr
      (Or.inr ⟨by omega, by rw [hspanF]; omega, hbitF⟩))
  rw [← hrow 0] at hm
  obtain ⟨k, hk⟩ := hm
  rcases k with (⟨k, x⟩ | (k | k))
  · exact Fin.elim0 k
  · change ((0 : ℤ) + 1) * (ω.period.toNat : ℤ) + (B.rightRows k).val = a at hk
    rw [hpC] at hk
    omega
  · change ((B.leftBulk.leftRows k).val : ℤ) = ((B.leftBulk.bulkRows i).val : ℤ) at hk
    exact ⟨k, Fin.ext (Int.natCast_inj.mp hk)⟩

set_option maxHeartbeats 1200000 in
/-- The actual middle block is an admissible Jacobi–Trudi matrix: between
the two private cuts the height is at least the initial height one. -/
theorem FinalBetaCut.admissible_of_ranges {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    {v r d : ℕ} (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d))
    (hBr : StrictAnti B.leftBulk.bulkRows) (hBc : StrictAnti B.leftBulk.bulkCols)
    (hrow : Set.range (B.betaRow 1) = Set.range (cellProfile (ω.compose (rowCells 0 2))).2.xi)
    (hcol : Set.range (B.betaCol 1) = Set.range (cellProfile (ω.compose (rowCells 0 2))).2.zeta)
    (i : Fin d) : B.leftBulk.bulkCols i ≤ B.leftBulk.bulkRows i := by
  classical
  by_contra! hbad
  let p := ω.period.toNat
  let a := p - 1
  let b := p + (B.leftBulk.bulkRows i).val
  let D := ω.compose (rowCells 0 2)
  let x (j : Fin d) : ℤ := (p : ℤ) + (B.leftBulk.bulkRows j).val
  let y (j : Fin d) : ℤ := (p : ℤ) + (B.leftBulk.bulkCols j).val
  have hpC := hω.1.period_toNat_cast
  have hp₀ : 0 < p := by have := hω.1.period_pos; omega
  have hD : IsConnectedSkew D := hω.1.isConnectedSkew_compose (isConnectedSkew_rowCells (by decide))
  have hspan : (span D : ℤ) = (p : ℤ) * 2 + ω.widthZ := by
    rw [show (p : ℤ) = ω.period from hpC]
    convert positive_row_span hω 1 using 1
    ring
  have hcut : (a : ℤ) = (p : ℤ) - 1 := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    rfl
  have hb : b < span D := by
    have he := (B.leftBulk.bulkRows i).isLt
    have hw := hω.width_pos
    dsimp [b]
    omega
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hsing : IsSingletonAt D (a : ℤ) := by
    simpa [D, a, p] using ordinary_row_final_private hω (n := 1) (j := 0) (by decide)
  have hstart := isSingletonAt_iff_height.mp hsing
  rw [height_eq_labels hD (lt_of_le_of_lt hab hb)] at hstart
  have hend := SkewRibbonPeriod.Response.height_pos_of_mem hD
    (show 0 ≤ (b : ℤ) by positivity) (show (b : ℤ) < span D by exact_mod_cast hb)
  rw [height_eq_labels hD hb] at hend
  change SkewRibbonPeriod.height (rowBetas D) (colBetas D) a = 1 at hstart
  change 1 ≤ SkewRibbonPeriod.height (rowBetas D) (colBetas D) b at hend
  unfold SkewRibbonPeriod.height at hstart hend
  let X := (rowBetas D).filter fun z => (p : ℤ) ≤ z ∧ z ≤ (b : ℤ)
  let Y := (colBetas D).filter fun z => (p : ℤ) ≤ z ∧ z ≤ (b : ℤ)
  have hSplitR := card_window_split (rowBetas D) (show (a : ℤ) ≤ b by exact_mod_cast hab)
  have hSplitC := card_window_split (colBetas D) (show (a : ℤ) ≤ b by exact_mod_cast hab)
  have hInt (z : ℤ) : (a : ℤ) < z ∧ z ≤ (b : ℤ) ↔ (p : ℤ) ≤ z ∧ z ≤ (b : ℤ) := by
    rw [hcut]
    omega
  simp_rw [hInt] at hSplitR hSplitC
  have hXY : X.card ≤ Y.card := by dsimp [X, Y]; omega
  have hx : Function.Injective x := by
    intro u v h
    apply hBr.injective
    apply Fin.ext
    apply Int.natCast_inj.mp
    dsimp [x] at h
    omega
  have hy : Function.Injective y := by
    intro u v h
    apply hBc.injective
    apply Fin.ext
    apply Int.natCast_inj.mp
    dsimp [y] at h
    omega
  have hXsub : (Finset.Ici i).image x ⊆ X := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    have hr : x j ∈ Set.range (cellProfile D).2.xi := by
      rw [← hrow]
      exact ⟨.inl (0, j), by simp [FinalBetaCut.betaRow, x, p]⟩
    have hj' := Finset.mem_Ici.mp hj
    have hle : (B.leftBulk.bulkRows j).val ≤ (B.leftBulk.bulkRows i).val :=
      hBr.antitone hj'
    refine Finset.mem_filter.mpr ⟨(range_mem_image _ _).mp hr, ?_, ?_⟩
    · dsimp [x]
      omega
    · dsimp [x, b]
      omega
  have hYsub : Y ⊆ (Finset.Ioi i).image y := by
    intro a ha
    obtain ⟨ha, hlo, hhi⟩ := Finset.mem_filter.mp ha
    have hr : a ∈ Set.range (cellProfile D).2.zeta := (range_mem_image _ _).mpr ha
    rw [← hcol] at hr
    obtain ⟨j, hj⟩ := hr
    rcases j with (⟨k, j⟩ | j)
    · have hk : k = 0 := Subsingleton.elim _ _
      subst k
      have hyj : y j = a := by simpa [FinalBetaCut.betaCol, p, y] using hj
      have hj' : i < j := by
        by_contra! hnj
        have hle : (B.leftBulk.bulkCols i).val ≤ (B.leftBulk.bulkCols j).val :=
          hBc.antitone hnj
        have hbad' : (B.leftBulk.bulkRows i).val < (B.leftBulk.bulkCols i).val := hbad
        dsimp [y] at hyj
        dsimp [b] at hhi
        omega
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Ioi.mpr hj', hyj⟩
    · cases hj' : capColumns v r j with
      | inl k =>
          have hb' : b < p + p := by dsimp [b]; have := (B.leftBulk.bulkRows i).isLt; omega
          simp only [FinalBetaCut.betaCol, hj'] at hj
          exfalso
          change (2 : ℤ) * p + (B.rightCols k).val = a at hj
          have hb'' : (b : ℤ) < (p : ℤ) + p := by exact_mod_cast hb'
          nlinarith [Int.natCast_nonneg (B.rightCols k).val]
      | inr k =>
          have hk := (B.leftBulk.leftCols k).isLt
          simp only [FinalBetaCut.betaCol, hj'] at hj
          exfalso
          omega
  have hlt : (Finset.Ioi i).card < (Finset.Ici i).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · exact fun j hj => Finset.mem_Ici.mpr (Finset.mem_Ioi.mp hj).le
    · intro he
      have hmem : i ∈ Finset.Ioi i := he.symm ▸ Finset.mem_Ici.mpr le_rfl
      exact (lt_irrefl i) (Finset.mem_Ioi.mp hmem)
  have h1 := Finset.card_mono hXsub
  have h2 := Finset.card_mono hYsub
  rw [Finset.card_image_of_injective _ hx] at h1
  rw [Finset.card_image_of_injective _ hy] at h2
  omega

end OrdinaryCutGeometry

section PositiveMixedCoefficients

open SkewGluing SkewGluing.MarkedInner SkewRibbonPeriod SkewMarkedFactor

set_option maxHeartbeats 800000 in
/-- The actual final left cap inherits the mixed row shift from the inner.
The terminal row is outside the left cap; a surviving shifted row stays
below the final cut. -/
theorem FinalBetaCut.mixed_left_prefix_closed_of_ranges {ω η : MarkedInner}
    (hω : ω.IsLegalNonempty) (hm : η.IsReadoutLegal) (hd : η.case = .d)
    {D : Diagram} (hD : IsConnectedSkew D)
    (u : ℤ × ℤ) (hinner : ω.E = translate u (η.compose D))
    {v r d : ℕ} (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d))
    (hrow : Set.range (B.betaRow 0) =
      Set.range (cellProfile (ω.compose (rowCells 0 1))).2.xi) :
    ∀ (k : ℕ) (i : Fin v),
      ((B.leftBulk.leftRows i).val : ℤ) - (k : ℤ) * η.period < 0 ∨
      ∃ j, ((B.leftBulk.leftRows j).val : ℤ) =
        ((B.leftBulk.leftRows i).val : ℤ) - (k : ℤ) * η.period := by
  have hsingle : rowCells 0 1 = ({(0, 0)} : Diagram) := by
    ext x
    simp only [rowCells, Finset.mem_image, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have : z = 0 := by omega
      rw [this]
    · rintro rfl
      exact ⟨0, by norm_num, rfl⟩
  have houter : cellProfile (ω.compose (rowCells 0 1)) = cellProfile ω.E := by
    rw [hsingle, compose_singleton', cellProfile_translate hω.1.1.1]
  have hl := mixed_readout_legal hm (show η.case.IsMixed from Or.inr hd)
  have hc : cellProfile ω.E = cellProfile (η.compose D) := by
    rw [hinner, cellProfile_translate (hl.isConnectedSkew_compose hD)]
  have hclosed := mixed_d_beta_prefix_closed hm hd hD
  rw [← hc] at hclosed
  rw [houter] at hrow
  have hp := hω.1.period_toNat_cast
  have hs := hω.1.1.span_eq
  have htop := span_eq_xi_zero hω.1.1.1
  intro k i
  let x : ℤ := (B.leftBulk.leftRows i).val
  have hx : x < ω.period := by
    have ht : x < (ω.period.toNat : ℤ) := by
      dsimp [x]
      exact_mod_cast (B.leftBulk.leftRows i).isLt
    exact ht.trans_le hp.le
  have hmem : x ∈ Set.range (cellProfile ω.E).2.xi := by
    rw [← hrow]
    exact ⟨.inr (.inr i), rfl⟩
  obtain ⟨j, hj⟩ := hmem
  have hj₀ : j ≠ 0 := by
    intro he
    subst j
    omega
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hj₀
  rcases hclosed k j with hneg | ⟨a, ha⟩
  · left
    simpa only [← show x = (B.leftBulk.leftRows i).val from rfl, hj] using hneg
  · right
    rw [hj] at ha
    have hq := hl.period_pos
    have hle : x - (k : ℤ) * η.period ≤ x :=
      sub_le_self _ (mul_nonneg (by positivity) hq.le)
    have hm' : x - (k : ℤ) * η.period ∈ Set.range (B.betaRow 0) := by
      rw [hrow]
      exact ⟨a.succ, ha⟩
    obtain ⟨b, hb⟩ := hm'
    rcases b with (⟨b, _⟩ | (b | b))
    · exact Fin.elim0 b
    · change ((0 : ℤ) + 1) * (ω.period.toNat : ℤ) + (B.rightRows b).val =
        x - (k : ℤ) * η.period at hb
      rw [hp, zero_add, one_mul] at hb
      omega
    · exact ⟨b, hb⟩

set_option maxHeartbeats 800000 in
/-- The effective cap coefficients of the actual final cut are fixed by the
mixed shifts and by derivations vanishing below the ordinary period. The
width bound also fixes the finite low-index correction terms. -/
theorem FinalBetaCut.mixed_caps_mem_fixedField {ω η : MarkedInner}
    (hω : ω.IsLegalNonempty) (hm : η.IsReadoutLegal) (hd : η.case = .d)
    {D : Diagram} (hD : IsConnectedSkew D)
    (u : ℤ × ℤ) (hinner : ω.E = translate u (η.compose D))
    (hwq : (ω.width : ℤ) < η.period)
    {v r d : ℕ} (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d))
    (hrow : Set.range (B.betaRow 0) =
      Set.range (cellProfile (ω.compose (rowCells 0 1))).2.xi)
    {K A σ : Type*} [CommRing K] [Field A] [Algebra K A]
    (h : ℤ → A) (hz : ∀ b < 0, h b = 0) (Δ : σ → Derivation K A A)
    (hΔ : ∀ i, (∀ b < (ω.period.toNat : ℤ), Δ i (h b) = 0) ∨
      ∃ k : ℕ, 0 < k ∧ ∀ b, Δ i (h b) = h (b - (k : ℤ) * η.period)) :
    (∀ j, leftCofactor (B.leftBulk.left h) j ∈ fixedField Δ) ∧
    (∀ i, leftCofactor (B.right h)ᵀ i ∈ fixedField Δ) ∧
    ∀ b ≤ (ω.width : ℤ), h b ∈ fixedField Δ := by
  have hl := mixed_readout_legal hm (show η.case.IsMixed from Or.inr hd)
  have hq := hl.period_pos
  have hqN := hl.period_toNat_cast
  have hp := hω.1.period_toNat_cast
  have hw : (ω.width : ℤ) < ω.period := hω.width_lt_period
  have hclosed := B.mixed_left_prefix_closed_of_ranges hω hm hd hD u hinner hrow
  have hlow (b : ℤ) (hb : b ≤ (ω.width : ℤ)) : h b ∈ fixedField Δ := by
    intro t
    rcases hΔ t with hsmall | ⟨k, hk, hshift⟩
    · exact hsmall b (by omega)
    · rw [hshift, hz]
      have hkq : η.period ≤ (k : ℤ) * η.period := by
        simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ k by exact_mod_cast hk) hq.le
      omega
  refine ⟨fun j => B.leftBulk.cap_minors_mem_fixedField Δ h hz ?_ j, ?_, hlow⟩
  · intro t
    rcases hΔ t with hsmall | ⟨k, hk, hshift⟩
    · exact Or.inl hsmall
    · have hkn : 0 < k * η.period.toNat := Nat.mul_pos hk (by omega)
      refine Or.inr ⟨k * η.period.toNat, hkn, ?_, ?_⟩
      · simpa only [Nat.cast_mul, hqN] using hshift
      · simpa only [Nat.cast_mul, hqN] using hclosed k
  · intro i t
    apply deriv_leftCofactor_zero
    intro j
    left
    intro b
    exact (hlow _ (by
      have hk := (B.rightRows b).isLt
      show ((B.rightRows b).val : ℤ) - (B.rightCols j).val ≤ ω.width
      omega)) t

end PositiveMixedCoefficients

section OrdinaryLowField

open SkewGluing SkewMarkedFactor

private abbrev CompleteFraction := FractionRing Lambda

private def completeEmbedding : Lambda →ₐ[ℚ] CompleteFraction :=
  IsScalarTower.toAlgHom ℚ Lambda CompleteFraction

/-- The field generated by the complete variables of index strictly below
the period, inside the actual complete-variable fraction field. -/
def ordinaryLowField (p : ℕ) : IntermediateField ℚ CompleteFraction :=
  IntermediateField.adjoin ℚ (Set.range (fun i : Fin p => completeEmbedding (hh (i.val : ℤ))))

private theorem lowField_hh {p : ℕ} {b : ℤ} (hb : b < p) :
    completeEmbedding (hh b) ∈ ordinaryLowField p := by
  rcases lt_or_ge b 0 with hneg | hnon
  · rw [hh_of_neg hneg, map_zero]
    exact (ordinaryLowField p).zero_mem
  · let i : Fin p := ⟨b.toNat, by omega⟩
    refine IntermediateField.subset_adjoin ℚ _ ⟨i, ?_⟩
    have hi : (i.val : ℤ) = b := Int.toNat_of_nonneg hnon
    change completeEmbedding (hh (i.val : ℤ)) = completeEmbedding (hh b)
    rw [hi]

private theorem lowField_mark {ω : MarkedInner} (hω : ω.IsLegalNonempty) :
    completeEmbedding (normalizerRow ω) ∈ ordinaryLowField ω.period.toNat := by
  have hw : ω.width < ω.period.toNat := by
    have hh : (ω.width : ℤ) < ω.period := hω.width_lt_period
    rw [← hω.1.period_toNat_cast] at hh
    exact_mod_cast hh
  have hW : IsSkew ω.W := by
    rcases hω.1.1.2 with he | hn
    · exact (hω.2.ne_empty he.1).elim
    · exact hn.2.1.1
  have hs : smallGens ω.width ≤ (ordinaryLowField ω.period.toNat).toSubalgebra.comap completeEmbedding := by
    rw [smallGens, supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨i, hi, rfl⟩
    change completeEmbedding (MvPolynomial.X i) ∈ ordinaryLowField ω.period.toNat
    rw [← hh_pnat]
    exact lowField_hh (by
      have hle : (i : ℕ) ≤ ω.width := hi
      exact_mod_cast hle.trans_lt hw)
  exact hs (cellSchur_mem_smallGens hW)

private theorem det_mem_field {A n : Type*} [Field A] [Fintype n] [DecidableEq n]
    (S : Subfield A) (M : Matrix n n A) (hM : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply']
  refine S.sum_mem fun σ _ => S.mul_mem (S.intCast_mem _) (S.prod_mem fun j _ => ?_)
  exact hM (σ j) j

private theorem leftCofactor_mem_field {A : Type*} [Field A] {v : ℕ}
    (S : Subfield A) (L : Matrix (Fin v) (Fin (v + 1)) A) (hL : ∀ i j, L i j ∈ S)
    (j : Fin (v + 1)) : leftCofactor L j ∈ S := by
  unfold leftCofactor
  exact S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _)
    (det_mem_field S _ fun i k => hL i (j.succAbove k))

set_option maxHeartbeats 1200000 in
/-- Positive-width ordinary transfer in the actual field generated by the
low complete variables. The finite frame, admissibility, orientation and
membership of every coefficient in the base field are produced from the chart. -/
theorem ordinary_positive_rational_transfer {ω : MarkedInner}
    (hω : ω.IsLegalNonempty) (ho : ω.IsOrdinary) :
    let S := (ordinaryLowField ω.period.toNat).toSubfield
    let h := fun b : ℤ => completeEmbedding (hh b)
    ∃ (scale : S) (num den : MvPolynomial (Option (Fin ω.period.toNat)) S)
      (G : PowerSeries CompleteFraction),
      (scale : CompleteFraction) ≠ 0 ∧
      PowerSeries.map completeEmbedding.toRingHom (ordinaryRowPowerSeries ω) =
        PowerSeries.rescale (scale : CompleteFraction) G ∧
      laurentEval S h den ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ CompleteFraction G =
        laurentEval S h num / laurentEval S h den := by
  let S := (ordinaryLowField ω.period.toNat).toSubfield
  let h : ℤ → CompleteFraction := fun b => completeEmbedding (hh b)
  obtain ⟨v, r, d, B, hBr, hBc, hLr, hLc, hRr, hRc, hrow, hcol⟩ :=
    exists_final_beta_cut hω ho
  have hw : ω.width < ω.period.toNat := by
    have hl : (ω.width : ℤ) < ω.period := hω.width_lt_period
    rw [← hω.1.period_toNat_cast] at hl
    exact_mod_cast hl
  have hV (b : ℤ) (hb : b < ω.period.toNat) : h b ∈ S := lowField_hh hb
  have hlam (j : Fin (v + 1)) : leftCofactor (B.leftBulk.left h) j ∈ S := by
    apply leftCofactor_mem_field S _ _ j
    intro i k
    apply hV
    have := (B.leftBulk.leftRows i).isLt
    omega
  have hrho (i : Fin (r + 1)) : leftCofactor (B.right h)ᵀ i ∈ S := by
    apply leftCofactor_mem_field S _ _ i
    intro j k
    apply hV
    have := (B.rightRows k).isLt
    omega
  let M₀ := (B.leftBulk.bulk h).map PowerSeries.constantCoeff
  have hM₀ : M₀.det ∈ S := by
    apply det_mem_field S
    intro i j
    change PowerSeries.constantCoeff (B.leftBulk.bulk h i j) ∈ S
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, EmptyBetaCut.bulk, coeff_offset]
    apply hV
    have := (B.leftBulk.bulkRows i).isLt
    omega
  let scale : S := ⟨(-1 : CompleteFraction) ^ d * M₀.det,
    S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) hM₀⟩
  let A₀ : S := ⟨completeEmbedding (normalizerRow ω), lowField_mark hω⟩
  have hadm := B.admissible_of_ranges hω hBr hBc (hrow 1) (hcol 1)
  have hf : Function.Injective completeEmbedding.toRingHom :=
    IsFractionRing.injective Lambda CompleteFraction
  have hM : M₀.det ≠ 0 := by
    change ((B.leftBulk.bulk (fun b => completeEmbedding.toRingHom (hh b))).map
      PowerSeries.constantCoeff).det ≠ 0
    simpa only [hallGen_rat] using
      B.symbol_constant_ne_zero (R := ℚ) completeEmbedding.toRingHom hf hBr hBc hadm
  obtain ⟨num, den, G, hF, hDen, hG⟩ :=
    B.rational_of_actual_ranges hω completeEmbedding.toRingHom hf S hBr hBc hLr hLc hRr hRc
      hadm hrow hcol hlam hrho (fun b hb => hV b (by omega))
      (B.retain_high_rows_of_ranges hω ho hrow) A₀ scale rfl rfl
  exact ⟨scale, num, den, G, mul_ne_zero (pow_ne_zero _ (by simp)) hM, hF, hDen, hG⟩

end OrdinaryLowField

section ResidueIndependence

variable {K ι : Type*} [Field K]

private def mapSeriesAlg {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) :
    PowerSeries A →ₐ[K] PowerSeries B :=
  { PowerSeries.map f.toRingHom with
    commutes' := fun r => by
      change PowerSeries.map f.toRingHom (algebraMap K (PowerSeries A) r) =
        algebraMap K (PowerSeries B) r
      rw [PowerSeries.algebraMap_apply, PowerSeries.map_C]
      change PowerSeries.C (f (algebraMap K A r)) = _
      rw [AlgHom.commutes, ← PowerSeries.algebraMap_apply] }

private abbrev OptionPoly (K ι : Type*) [CommRing K] := MvPolynomial (Option ι) K

private def freshAffine (a : ι → K) : Option ι → OptionPoly K ι
  | none => MvPolynomial.X none
  | some i => MvPolynomial.C (a i) + MvPolynomial.X none * MvPolynomial.X (some i)

/-- One retained fresh generator in each residue gives an affine change whose
inverse only requires the parameter to be inverted. -/
private theorem freshAffine_independent (a : ι → K) : AlgebraicIndependent K (freshAffine a) := by
  let B := OptionPoly K ι
  let F := FractionRing B
  let ch : B →ₐ[K] F := IsScalarTower.toAlgHom K B F
  let t : F := ch (MvPolynomial.X none)
  have ht : t ≠ 0 :=
    (map_ne_zero_iff ch (IsFractionRing.injective B F)).mpr (MvPolynomial.X_ne_zero _)
  let J : B →ₐ[K] F := MvPolynomial.aeval (fun
    | none => t
    | some i => (ch (MvPolynomial.X (some i)) - ch (MvPolynomial.C (a i))) / t)
  let T : B →ₐ[K] B := MvPolynomial.aeval (freshAffine a)
  have hC (b : K) : J (MvPolynomial.C b) = ch (MvPolynomial.C b) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
  have hJT : J.comp T = ch := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | none =>
        change J (T (MvPolynomial.X none)) = _
        rw [show T (MvPolynomial.X none) = MvPolynomial.X none from MvPolynomial.aeval_X _ _]
        exact MvPolynomial.aeval_X _ _
    | some i =>
        change J (T (MvPolynomial.X (some i))) = _
        rw [show T (MvPolynomial.X (some i)) =
          MvPolynomial.C (a i) + MvPolynomial.X none * MvPolynomial.X (some i)
            from MvPolynomial.aeval_X _ _, map_add, map_mul, hC]
        have hJt : J (MvPolynomial.X none) = t := MvPolynomial.aeval_X _ _
        have hJi : J (MvPolynomial.X (some i)) =
            (ch (MvPolynomial.X (some i)) - ch (MvPolynomial.C (a i))) / t :=
          MvPolynomial.aeval_X _ _
        rw [hJt, hJi, ← mul_div_assoc, mul_div_cancel_left₀ _ ht]
        ring
  change Function.Injective T
  intro x y hxy
  apply IsFractionRing.injective B F
  exact DFunLike.congr_fun hJT x ▸ DFunLike.congr_fun hJT y ▸ congrArg J hxy

private def optionSeriesEmbedding : OptionPoly K ι →ₐ[K] PowerSeries (MvPolynomial ι K) :=
  ((Polynomial.coeToPowerSeries.algHom (R := MvPolynomial ι K) (MvPolynomial ι K)).restrictScalars K).comp
    (MvPolynomial.optionEquivLeft K ι).toAlgHom

private theorem optionSeriesEmbedding_injective :
    Function.Injective (optionSeriesEmbedding (K := K) (ι := ι)) := by
  intro x y h
  apply (MvPolynomial.optionEquivLeft K ι).injective
  apply Polynomial.coe_injective (MvPolynomial ι K)
  simpa [optionSeriesEmbedding, Polynomial.coeToPowerSeries.algHom_apply] using h

/-- Complete-variable coordinates after adjoining the low field as scalars.
The row zero of the coefficient array is `h_i`; positive rows are the
independent variables `h_(nP+i)`. -/
def freeResidue (a : ι → K) (i : ι) : PowerSeries (MvPolynomial (ℕ × ι) K) :=
  PowerSeries.mk fun n => if n = 0 then MvPolynomial.C (a i) else MvPolynomial.X (n - 1, i)

private def freeJoint (a : ι → K) : Option ι → PowerSeries (MvPolynomial (ℕ × ι) K)
  | none => PowerSeries.X
  | some i => freeResidue a i

private def keepFirstFresh :
    MvPolynomial (ℕ × ι) K →ₐ[K] MvPolynomial ι K :=
  MvPolynomial.aeval (fun k : ℕ × ι => if k.1 = 0 then MvPolynomial.X k.2 else 0)

private theorem keepFirstFresh_residue' (a : ι → K) (i : ι) :
    PowerSeries.map (keepFirstFresh (K := K) (ι := ι)).toRingHom (freeResidue a i) =
      PowerSeries.C (MvPolynomial.C (a i)) + PowerSeries.X * PowerSeries.C (MvPolynomial.X i) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [freeResidue, keepFirstFresh, PowerSeries.coeff_map]
  | succ n =>
      rw [PowerSeries.coeff_map, freeResidue, PowerSeries.coeff_mk, map_add,
        PowerSeries.coeff_succ_X_mul]
      cases n <;> simp [keepFirstFresh, PowerSeries.coeff_C]

/-- The parameter and the actual free residue series are jointly independent.
The specialization keeps just the degree-one generator of each residue. -/
theorem freeResidue_joint_independent (a : ι → K) :
    AlgebraicIndependent K (freeJoint a) := by
  apply AlgebraicIndependent.of_comp (mapSeriesAlg (keepFirstFresh (K := K) (ι := ι)))
  have h := (AlgHom.algebraicIndependent_iff optionSeriesEmbedding
    optionSeriesEmbedding_injective).mpr (freshAffine_independent a)
  have he : mapSeriesAlg keepFirstFresh ∘ freeJoint a =
      optionSeriesEmbedding ∘ freshAffine a := by
    funext i
    cases i with
    | none =>
        simp [mapSeriesAlg, freeJoint, optionSeriesEmbedding, freshAffine,
          MvPolynomial.optionEquivLeft_X_none, Polynomial.coeToPowerSeries.algHom_apply]
    | some i =>
        change PowerSeries.map keepFirstFresh.toRingHom (freeResidue a i) = _
        rw [keepFirstFresh_residue']
        simp [optionSeriesEmbedding, freshAffine, MvPolynomial.optionEquivLeft_C,
          MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some,
          Polynomial.coeToPowerSeries.algHom_apply]
        exact mul_comm _ _
  rw [he]
  exact h

private abbrev ResidueCoefficientField (K ι : Type*) [CommRing K] :=
  FractionRing (MvPolynomial (ℕ × ι) K)

/-- The Laurent residues in the complete-variable fraction field with the low
entries in the scalar field. -/
def freeLaurentResidue (a : ι → K) (i : ι) : LaurentSeries (ResidueCoefficientField K ι) :=
  HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map
    (algebraMap (MvPolynomial (ℕ × ι) K) (ResidueCoefficientField K ι)) (freeResidue a i))

private def freeLaurentJoint (a : ι → K) :
    Option ι → LaurentSeries (ResidueCoefficientField K ι)
  | none => HahnSeries.single 1 1
  | some i => freeLaurentResidue a i

private def freeLaurentScalars : K →+* LaurentSeries (ResidueCoefficientField K ι) :=
  HahnSeries.C.comp (algebraMap K (ResidueCoefficientField K ι))

theorem freeLaurentResidue_joint_independent (a : ι → K) :
    Function.Injective (MvPolynomial.eval₂Hom freeLaurentScalars (freeLaurentJoint a)) := by
  let B := MvPolynomial (ℕ × ι) K
  let F := ResidueCoefficientField K ι
  let f : B →+* F := algebraMap B F
  let e := (HahnSeries.ofPowerSeries ℤ F).comp (PowerSeries.map f)
  have he : Function.Injective e := by
    intro x y hxy
    change (HahnSeries.ofPowerSeries ℤ F) (PowerSeries.map f x) =
      (HahnSeries.ofPowerSeries ℤ F) (PowerSeries.map f y) at hxy
    apply PowerSeries.map_injective f (IsFractionRing.injective B F)
    exact (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F)) hxy
  have hfun : e ∘ freeJoint a = freeLaurentJoint a := by
    funext i
    cases i with
    | none =>
        change HahnSeries.ofPowerSeries ℤ F (PowerSeries.map f PowerSeries.X) = _
        rw [PowerSeries.map_X, HahnSeries.ofPowerSeries_X]
        rfl
    | some i => rfl
  have hC : e.comp (algebraMap K (PowerSeries B)) = freeLaurentScalars (K := K) (ι := ι) := by
    apply RingHom.ext
    intro b
    change HahnSeries.ofPowerSeries ℤ F (PowerSeries.map f (algebraMap K (PowerSeries B) b)) =
      HahnSeries.C (algebraMap K F b)
    rw [PowerSeries.algebraMap_apply, PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
    change HahnSeries.C (algebraMap B F (algebraMap K B b)) = _
    rw [← IsScalarTower.algebraMap_apply K B F]
  have hEval (P : OptionPoly K ι) :
      e (MvPolynomial.aeval (freeJoint a) P) =
        MvPolynomial.eval₂Hom freeLaurentScalars (freeLaurentJoint a) P := by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.map_eval₂Hom, hC]
    change MvPolynomial.eval₂Hom freeLaurentScalars (e ∘ freeJoint a) P = _
    rw [hfun]
  intro P Q hPQ
  apply freeResidue_joint_independent a
  apply he
  rwa [hEval, hEval]

/-- The polynomial parameter is sent to the Laurent monomial `t`. -/
def polynomialParameter {A : Type*} [Field A] [Algebra K A] :
    Polynomial K →+* LaurentSeries A :=
  (HahnSeries.ofPowerSeries ℤ A).comp
    (Polynomial.coeToPowerSeries.algHom (R := K) A).toRingHom

theorem polynomialParameter_injective {A : Type*} [Field A] [Algebra K A] :
    Function.Injective (polynomialParameter (K := K) (A := A)) := by
  intro P Q hpq
  apply Polynomial.coe_injective K
  apply PowerSeries.map_injective (algebraMap K A) (algebraMap K A).injective
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := A)
  exact hpq

/-- The coefficient map for rational functions of `t`, before adjoining any
residue variables. -/
def rationalParameter {A : Type*} [Field A] [Algebra K A] :
    FractionRing (Polynomial K) →+* LaurentSeries A :=
  IsFractionRing.lift (g := polynomialParameter (K := K) (A := A))
    (polynomialParameter_injective (K := K) (A := A))

private theorem polynomialParameter_residues_injective (a : ι → K) :
    Function.Injective
      (MvPolynomial.eval₂Hom (polynomialParameter (K := K) (A := ResidueCoefficientField K ι))
        (freeLaurentResidue a)) := by
  let A := ResidueCoefficientField K ι
  let F := LaurentSeries A
  let E : MvPolynomial ι (Polynomial K) →+* F :=
    MvPolynomial.eval₂Hom polynomialParameter (freeLaurentResidue a)
  let e := MvPolynomial.optionEquivRight K ι
  let J : OptionPoly K ι →+* F := MvPolynomial.eval₂Hom freeLaurentScalars (freeLaurentJoint a)
  have hcomp : E.comp e.toAlgHom.toRingHom = J := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change E (e (MvPolynomial.C b)) = J (MvPolynomial.C b)
      rw [MvPolynomial.optionEquivRight_C]
      rw [show E (MvPolynomial.C (Polynomial.C b)) =
        polynomialParameter (K := K) (A := A) (Polynomial.C b) from MvPolynomial.eval₂Hom_C _ _ _]
      simp [polynomialParameter, Polynomial.coeToPowerSeries.algHom_apply, J,
        freeLaurentScalars, HahnSeries.ofPowerSeries_C]
      rfl
    · intro i
      change E (e (MvPolynomial.X i)) = J (MvPolynomial.X i)
      cases i with
      | none =>
          rw [MvPolynomial.optionEquivRight_X_none]
          rw [show E (MvPolynomial.C Polynomial.X) =
            polynomialParameter (K := K) (A := A) Polynomial.X from MvPolynomial.eval₂Hom_C _ _ _]
          simp [polynomialParameter, Polynomial.coeToPowerSeries.algHom_apply, J,
            freeLaurentJoint, HahnSeries.ofPowerSeries_X]
      | some i =>
          rw [MvPolynomial.optionEquivRight_X_some]
          simp [E, J, freeLaurentJoint]
  have hJ : Function.Injective J := freeLaurentResidue_joint_independent a
  intro U V hUV
  obtain ⟨U, rfl⟩ := e.surjective U
  obtain ⟨V, rfl⟩ := e.surjective V
  apply congrArg e
  apply hJ
  exact (DFunLike.congr_fun hcomp U).symm.trans (hUV.trans (DFunLike.congr_fun hcomp V))

set_option maxHeartbeats 1000000 in
/-- Actual independence over `K(t)`, not just joint polynomial
independence over `K`. Localization clears the denominators in the proposed
relation without imposing any condition on the characteristic. -/
theorem freeLaurentResidue_rationally_independent (a : ι → K) :
    Function.Injective
      (MvPolynomial.eval₂Hom (rationalParameter (K := K) (A := ResidueCoefficientField K ι))
        (freeLaurentResidue a)) := by
  let A := ResidueCoefficientField K ι
  let F := LaurentSeries A
  let D := MvPolynomial ι (Polynomial K)
  let T := MvPolynomial ι (FractionRing (Polynomial K))
  let M : Submonoid D :=
    (nonZeroDivisors (Polynomial K)).map (MvPolynomial.C (σ := ι))
  let : Algebra D T := MvPolynomial.algebraMvPolynomial
  let : IsLocalization M T := MvPolynomial.isLocalization _ _
  let E : D →+* F := MvPolynomial.eval₂Hom polynomialParameter (freeLaurentResidue a)
  let G : T →+* F := MvPolynomial.eval₂Hom rationalParameter (freeLaurentResidue a)
  have hcomp : rationalParameter.comp (algebraMap (Polynomial K) (FractionRing (Polynomial K))) =
      (polynomialParameter : Polynomial K →+* F) := by
    apply RingHom.ext
    intro U
    exact IsFractionRing.lift_algebraMap (g := polynomialParameter (K := K) (A := A))
      (K := FractionRing (Polynomial K)) (polynomialParameter_injective (K := K) (A := A)) U
  have hEval (U : D) : G (algebraMap D T U) = E U := by
    change MvPolynomial.eval₂Hom rationalParameter (freeLaurentResidue a)
      (MvPolynomial.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))) U) = E U
    rw [MvPolynomial.eval₂Hom_map_hom, hcomp]
  change Function.Injective G
  apply (IsLocalization.injective_iff_map_algebraMap_eq M G).mpr
  intro U V
  rw [hEval, hEval]
  constructor
  · intro h
    simpa only [hEval] using congrArg G h
  · intro h
    exact congrArg (algebraMap D T) (polynomialParameter_residues_injective a h)

end ResidueIndependence

section ActualResidueCoordinates

open SkewGluing

private abbrev LowScalar (p : ℕ) := ↥(ordinaryLowField p)

private abbrev CoordinateRing (p : ℕ) := MvPolynomial (ℕ × Fin p) (LowScalar p)

private abbrev CoordinateFraction (p : ℕ) := FractionRing (CoordinateRing p)

private def lowResidueEntry (p : ℕ) (i : Fin p) : LowScalar p :=
  ⟨completeEmbedding (hh (i.val : ℤ)), lowField_hh (by exact_mod_cast i.isLt)⟩

private def highIndex {p : ℕ} (n : ℕ) (i : Fin p) : ℕ := (n + 1) * p + i.val

private def residueCoordinates (p : ℕ) (hp : 0 < p) : Lambda →ₐ[ℚ] CoordinateRing p :=
  MvPolynomial.aeval (fun j : ℕ+ => if hj : (j : ℕ) < p then
    MvPolynomial.C (lowResidueEntry p ⟨j, hj⟩)
  else MvPolynomial.X (((j : ℕ) / p) - 1, ⟨(j : ℕ) % p, Nat.mod_lt _ hp⟩))

private theorem coordinate_low {p : ℕ} (hp : 0 < p) (i : Fin p) :
    residueCoordinates p hp (hh (i.val : ℤ)) = MvPolynomial.C (lowResidueEntry p i) := by
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · have h₁ : lowResidueEntry p i = 1 := by
      apply Subtype.ext
      change completeEmbedding (hh (i.val : ℤ)) = 1
      simp [hi]
    simp [hi, h₁]
  · let j : ℕ+ := ⟨i.val, hi⟩
    have hij : ((j : ℕ) : ℤ) = i.val := rfl
    rw [← hij, hh_pnat]
    exact (show residueCoordinates p hp (MvPolynomial.X j) =
      MvPolynomial.C (lowResidueEntry p i) by
      have hj : (j : ℕ) < p := i.isLt
      rw [residueCoordinates, aeval_X, dite_eq_left hj]
      rfl)

private theorem coordinate_high {p : ℕ} (hp : 0 < p) (n : ℕ) (i : Fin p) :
    residueCoordinates p hp (hh (highIndex n i : ℤ)) = MvPolynomial.X (n, i) := by
  have hix : p ≤ highIndex n i := by
    dsimp [highIndex]
    have h := Nat.mul_le_mul_right p (show 1 ≤ n + 1 by omega)
    rw [one_mul] at h
    omega
  let j : ℕ+ := ⟨highIndex n i, by omega⟩
  have hi : ((j : ℕ) : ℤ) = highIndex n i := rfl
  have hdiv : (j : ℕ) / p = n + 1 := by
    change ((n + 1) * p + i.val) / p = _
    rw [show (n + 1) * p + i.val = i.val + p * (n + 1) by ring,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt i.isLt, zero_add]
  have hmod : (j : ℕ) % p = i.val := by
    change ((n + 1) * p + i.val) % p = _
    rw [show (n + 1) * p + i.val = i.val + p * (n + 1) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hj' : ¬ (j : ℕ) < p := not_lt.mpr hix
  rw [← hi, hh_pnat]
  rw [residueCoordinates, aeval_X, dite_eq_right hj']
  congr 1
  exact Prod.ext (by rw [hdiv, Nat.add_sub_cancel]) (Fin.ext hmod)

private theorem residueCoordinates_injective {p : ℕ} (hp : 0 < p) :
    Function.Injective (residueCoordinates p hp) := by
  let J : CoordinateRing p →ₐ[LowScalar p] CompleteFraction :=
    MvPolynomial.aeval (fun k : ℕ × Fin p => completeEmbedding (hh (highIndex k.1 k.2 : ℤ)))
  have he : (J.restrictScalars ℚ).comp (residueCoordinates p hp) = completeEmbedding := by
    apply MvPolynomial.algHom_ext
    intro j
    change J (residueCoordinates p hp (MvPolynomial.X j)) = _
    by_cases hj : (j : ℕ) < p
    · let i : Fin p := ⟨j, hj⟩
      rw [← hh_pnat, show ((j : ℕ) : ℤ) = i.val from rfl,
        coordinate_low hp i, MvPolynomial.aeval_C]
      rfl
    · have hpos : 0 < (j : ℕ) / p := Nat.div_pos (Nat.le_of_not_lt hj) hp
      let n := (j : ℕ) / p - 1
      let i : Fin p := ⟨(j : ℕ) % p, Nat.mod_lt _ hp⟩
      have hindex : highIndex n i = (j : ℕ) := by
        change (((j : ℕ) / p - 1) + 1) * p + (j : ℕ) % p = _
        rw [Nat.sub_add_cancel (by omega : 1 ≤ (j : ℕ) / p)]
        simpa only [add_comm, mul_comm] using Nat.mod_add_div (j : ℕ) p
      rw [← hh_pnat, ← hindex, coordinate_high hp n i]
      exact MvPolynomial.aeval_X _ _
  intro a b hab
  apply IsFractionRing.injective Lambda CompleteFraction
  change completeEmbedding a = completeEmbedding b
  exact (DFunLike.congr_fun he a).symm.trans ((congrArg J hab).trans (DFunLike.congr_fun he b))
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1200000 in

private theorem exists_residue_lift {p : ℕ} (hp : 0 < p) :
    ∃ e : CompleteFraction →ₐ[ℚ] CoordinateFraction p,
      (∀ b : LowScalar p, e (b : CompleteFraction) = algebraMap (LowScalar p) (CoordinateFraction p) b) ∧
      ∀ n (i : Fin p), e (completeEmbedding (hh (highIndex n i : ℤ))) =
        algebraMap (CoordinateRing p) (CoordinateFraction p) (MvPolynomial.X (n, i)) := by
  let g : Lambda →+* CoordinateFraction p :=
    (algebraMap (CoordinateRing p) (CoordinateFraction p)).comp
      (residueCoordinates p hp).toRingHom
  have hg : Function.Injective g :=
    (IsFractionRing.injective (CoordinateRing p) (CoordinateFraction p)).comp
      (residueCoordinates_injective hp)
  let e : CompleteFraction →ₐ[ℚ] CoordinateFraction p :=
    (IsFractionRing.lift hg : CompleteFraction →+* CoordinateFraction p).toRatAlgHom
  have he (x : Lambda) : e (completeEmbedding x) =
      algebraMap (CoordinateRing p) (CoordinateFraction p) (residueCoordinates p hp x) := by
    exact IsFractionRing.lift_algebraMap hg x
  refine ⟨e, ?_, ?_⟩
  · have heq : e.comp (ordinaryLowField p).val =
        (algebraMap (LowScalar p) (CoordinateFraction p)).toRatAlgHom := by
      apply IntermediateField.algHom_ext_of_eq_adjoin ℚ
        (s := Set.range (fun i : Fin p => completeEmbedding (hh (i.val : ℤ)))) rfl
      rintro _ ⟨i, rfl⟩
      change e (completeEmbedding (hh (i.val : ℤ))) =
        algebraMap (LowScalar p) (CoordinateFraction p) (lowResidueEntry p i)
      rw [he, coordinate_low hp, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    intro b
    exact DFunLike.congr_fun heq b
  · intro n i
    rw [he, coordinate_high hp]

private def mapLaurent {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    LaurentSeries A →+* LaurentSeries B where
  toFun x := x.map f
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

private theorem mapLaurent_ofPowerSeries {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (x : PowerSeries A) :
    mapLaurent f (HahnSeries.ofPowerSeries ℤ A x) =
      HahnSeries.ofPowerSeries ℤ B (PowerSeries.map f x) := by
  apply HahnSeries.ext
  funext n
  change f ((HahnSeries.ofPowerSeries ℤ A x).coeff n) =
    (HahnSeries.ofPowerSeries ℤ B (PowerSeries.map f x)).coeff n
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split <;> simp [PowerSeries.coeff_map]

/-- The Laurent embedding of the actual complete-function residue series. -/
def actualLaurentResidue (p : ℕ) (i : Fin p) : LaurentSeries CompleteFraction :=
  HahnSeries.ofPowerSeries ℤ CompleteFraction
    (residue (fun b => completeEmbedding (hh b)) p i)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1200000 in
/-- The actual complete-function residue series are algebraically independent
over the rational functions in `t` with coefficients in the actual low field. -/
theorem actualLaurentResidue_rationally_independent {p : ℕ} (hp : 0 < p) :
    Function.Injective
      (MvPolynomial.eval₂Hom
        (rationalParameter (K := ↥(ordinaryLowField p)) (A := CompleteFraction))
        (actualLaurentResidue p)) := by
  obtain ⟨e, heLow, heHigh⟩ := exists_residue_lift hp
  let K := LowScalar p
  let F := CoordinateFraction p
  let J := mapLaurent e.toRingHom
  have hseries : (fun i => J (actualLaurentResidue p i)) = freeLaurentResidue (lowResidueEntry p) := by
    funext i
    change mapLaurent e.toRingHom (actualLaurentResidue p i) = _
    rw [actualLaurentResidue, mapLaurent_ofPowerSeries, freeLaurentResidue]
    apply congrArg (HahnSeries.ofPowerSeries ℤ F)
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    cases n with
    | zero =>
        rw [residue, PowerSeries.coeff_mk, freeResidue, PowerSeries.coeff_mk,
          ite_eq_left rfl, Nat.cast_zero, zero_mul, zero_add]
        change e ((lowResidueEntry p i : K) : CompleteFraction) =
          algebraMap (CoordinateRing p) F (MvPolynomial.C (lowResidueEntry p i))
        rw [heLow, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    | succ n =>
        rw [residue, PowerSeries.coeff_mk, freeResidue, PowerSeries.coeff_mk,
          ite_eq_right (Nat.succ_ne_zero n), Nat.succ_sub_one]
        rw [← heHigh n i]
        simp only [highIndex, Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
        rfl
  have hpoly : J.comp (polynomialParameter (K := K) (A := CompleteFraction)) =
      polynomialParameter (K := K) (A := F) := by
    apply Polynomial.ringHom_ext
    · intro b
      change mapLaurent e.toRingHom (HahnSeries.ofPowerSeries ℤ CompleteFraction
        (PowerSeries.map (algebraMap K CompleteFraction) ↑(Polynomial.C b))) =
        HahnSeries.ofPowerSeries ℤ F (PowerSeries.map (algebraMap K F) ↑(Polynomial.C b))
      rw [Polynomial.coe_C, PowerSeries.map_C, PowerSeries.map_C,
        mapLaurent_ofPowerSeries, PowerSeries.map_C]
      exact congrArg (fun a => HahnSeries.ofPowerSeries ℤ F (PowerSeries.C a)) (heLow b)
    · change mapLaurent e.toRingHom (HahnSeries.ofPowerSeries ℤ CompleteFraction
          (PowerSeries.map (algebraMap K CompleteFraction) ↑(Polynomial.X : Polynomial K))) =
          HahnSeries.ofPowerSeries ℤ F (PowerSeries.map (algebraMap K F) ↑(Polynomial.X : Polynomial K))
      rw [Polynomial.coe_X, PowerSeries.map_X, PowerSeries.map_X, mapLaurent_ofPowerSeries,
        PowerSeries.map_X]
  have hrat : J.comp (rationalParameter (K := K) (A := CompleteFraction)) =
      rationalParameter (K := K) (A := F) := by
    refine IsFractionRing.ringHom_ext (A := Polynomial K) (K := FractionRing (Polynomial K))
      (L := LaurentSeries F) (f1 := J.comp rationalParameter) (f2 := rationalParameter) ?_
    intro P
    simp only [RingHom.comp_apply]
    rw [show rationalParameter (K := K) (A := CompleteFraction)
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) P) = polynomialParameter P
      from IsFractionRing.lift_algebraMap (K := FractionRing (Polynomial K))
        (polynomialParameter_injective (K := K) (A := CompleteFraction)) P,
      show rationalParameter (K := K) (A := F)
        (algebraMap (Polynomial K) (FractionRing (Polynomial K)) P) = polynomialParameter P
      from IsFractionRing.lift_algebraMap (K := FractionRing (Polynomial K))
        (polynomialParameter_injective (K := K) (A := F)) P]
    exact DFunLike.congr_fun hpoly P
  intro U V hUV
  apply freeLaurentResidue_rationally_independent (lowResidueEntry p)
  have h := congrArg J hUV
  simpa only [MvPolynomial.map_eval₂Hom, hrat, hseries] using h

end ActualResidueCoordinates

end
end SkewPeriodComparison.OrdinaryTransfer
