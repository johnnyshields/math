/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/RowCap/Basic.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.RowCap.Valuation

/-!
# Physical row caps

Formalizes the increasing flag convention and squared-index diagonal of
«Cap rigidity and coframe comparison» (`sec:fixed-caps`, `sc:row-cap-inverse`).
-/

namespace SkewCoframeRigidity.RowCap

open SkewCofactorIndependence

/-- A nonempty normalized connected diagram, with its flags in increasing order. -/
structure Flags (n : ℕ) where
  /-- Increasing row flags. -/
  x : Fin (n + 1) → ℤ
  /-- Increasing column flags. -/
  y : Fin (n + 1) → ℤ
  x_strictMono : StrictMono x
  y_strictMono : StrictMono y
  y_zero : y 0 = 0
  diag_pos : ∀ i, y i < x i
  adjacent : ∀ i : Fin n, y i.succ ≤ x i.castSucc

/-- The padded Jacobi--Trudi board, including the physical unit `h₀`. -/
noncomputable def board {n : ℕ} (x y : Fin n → ℤ) : Matrix (Fin n) (Fin n) CompleteRing :=
  Matrix.of fun i j => complete (x i - y j)

/-- The first column flag is shifted by `-c`; all other columns are unchanged. -/
def capCols {n : ℕ} (y : Fin (n + 1) → ℤ) (c : ℤ) (j : Fin (n + 1)) : ℤ :=
  if j = 0 then y j - c else y j

lemma capCols_strictMono {n : ℕ} {y : Fin (n + 1) → ℤ} (hy : StrictMono y)
    {c : ℤ} (hc : 0 ≤ c) : StrictMono (capCols y c) := by
  intro i j hij
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt hij)
  have h := hy hij
  by_cases hi : i = 0
  · rw [capCols, capCols, ite_eq_left hi, ite_eq_right hj]
    omega
  · simpa only [capCols, ite_eq_right hi, ite_eq_right hj] using h

private theorem board_rev {n : ℕ} (x y : Fin n → ℤ) :
    board x y = (betaBoard (x ∘ Fin.rev) (y ∘ Fin.rev)).submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  simp [board, betaBoard]

/-- The minimum-square diagonal of an increasing board with no negative diagonal entries. -/
theorem board_initial {n : ℕ} {x y : Fin n → ℤ} (hx : StrictMono x) (hy : StrictMono y)
    (hxy : ∀ i, y i ≤ x i) :
    Base.initialForm sqWeight (board x y).det = ∏ i, complete (x i - y i) := by
  rw [board_rev, Matrix.det_submatrix_equiv_self]
  have hx' : StrictAnti (x ∘ Fin.rev) := fun _ _ h => hx (Fin.rev_lt_rev.mpr h)
  have hy' : StrictAnti (y ∘ Fin.rev) := fun _ _ h => hy (Fin.rev_lt_rev.mpr h)
  rw [sqWeight, betaBoard_square_initialForm _ _ hx' hy' (fun i => hxy i.rev)]
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => rfl)

/-- The minimum-square diagonal ensures a feasible increasing board is nonsingular. -/
theorem board_det_ne_zero {n : ℕ} {x y : Fin n → ℤ} (hx : StrictMono x) (hy : StrictMono y)
    (hxy : ∀ i, y i ≤ x i) : (board x y).det ≠ 0 := by
  intro h
  have he := board_initial hx hy hxy
  rw [h, Base.initialForm_zero] at he
  exact (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (complete_ne_zero_iff _).mpr (sub_nonneg.mpr (hxy i)))
    he.symm

theorem complete_sq_homogeneous (k : ℤ) (hk : 0 ≤ k) :
    MvPolynomial.IsWeightedHomogeneous sqWeight (complete k) ((k : ℝ) ^ 2) := by
  rcases eq_or_lt_of_le hk with he | hp
  · subst k
    simpa using MvPolynomial.isWeightedHomogeneous_one ℚ sqWeight
  · let j : ℕ+ := ⟨k.toNat, by omega⟩
    have hj : sqWeight j = (k : ℝ) ^ 2 := by
      change ((k.toNat : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]
    rw [complete_of_pos hp, ← hj]
    exact MvPolynomial.isWeightedHomogeneous_X ℚ sqWeight j

/-- The squared-index valuation is the sum of the squared diagonal indices. -/
theorem board_cost {n : ℕ} {x y : Fin n → ℤ} (hx : StrictMono x) (hy : StrictMono y)
    (hxy : ∀ i, y i ≤ x i) :
    Base.leastWeight sqWeight (board x y).det = ∑ i, ((x i : ℝ) - (y i : ℝ)) ^ 2 := by
  let P := (board x y).det
  have hp : P ≠ 0 := board_det_ne_zero hx hy hxy
  obtain ⟨e, he, hw⟩ := Base.exists_leastWeight_monomial (w := sqWeight) hp
  have hi : (Base.initialForm sqWeight P).coeff e ≠ 0 := by
    rwa [Base.initialForm, MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left hw]
  have hh : MvPolynomial.IsWeightedHomogeneous sqWeight (Base.initialForm sqWeight P)
      (∑ i, ((x i : ℝ) - (y i : ℝ)) ^ 2) := by
    rw [show Base.initialForm sqWeight P = _ from board_initial hx hy hxy]
    apply MvPolynomial.IsWeightedHomogeneous.prod
    intro i _
    rw [← Int.cast_sub]
    exact complete_sq_homogeneous _ (sub_nonneg.mpr (hxy i))
  exact hw.symm.trans (hh hi)

namespace Flags

variable {n : ℕ} (J : Flags n)

/-- Flags of the same size are equal when both lists agree. -/
@[ext] theorem ext_xy {A B : Flags n} (hx : ∀ i, A.x i = B.x i)
    (hy : ∀ i, A.y i = B.y i) : A = B := by
  have hx' := funext hx
  have hy' := funext hy
  cases A
  cases B
  cases hx'
  cases hy'
  rfl

/-- Agreement of normalized lists, including their size. -/
def SameFlags {m : ℕ} (L : Flags m) : Prop :=
  ∃ e : n = m, (∀ i : Fin (n + 1), J.x i = L.x (Fin.cast (congrArg Nat.succ e) i)) ∧
    (∀ i : Fin (n + 1), J.y i = L.y (Fin.cast (congrArg Nat.succ e) i))

/-- The native determinant before capping. -/
noncomputable def whole : CompleteRing := (board J.x J.y).det

/-- The determinant after one positive row cap. -/
noncomputable def cap (c : ℤ) : CompleteRing := (board J.x (capCols J.y c)).det

/-- The positive row-cap ratio in the physical fraction field. -/
noncomputable def ratio (c : ℤ) : K := toFrac (J.cap c) / toFrac J.whole

/-- The first `m+1` pairs of flags, in their original normalization. -/
def «prefix» (m : ℕ) (hm : m ≤ n) : Flags m where
  x i := J.x (i.castLE (Nat.succ_le_succ hm))
  y i := J.y (i.castLE (Nat.succ_le_succ hm))
  x_strictMono := fun _ _ h => J.x_strictMono h
  y_strictMono := fun _ _ h => J.y_strictMono h
  y_zero := J.y_zero
  diag_pos i := J.diag_pos (i.castLE (Nat.succ_le_succ hm))
  adjacent i := J.adjacent (i.castLE hm)

@[simp] theorem prefix_self : J.prefix n le_rfl = J := by cases J; rfl

@[simp] theorem prefix_prefix {m k : ℕ} (hkm : k ≤ m) (hm : m ≤ n) :
    (J.prefix m hm).prefix k hkm = J.prefix k (hkm.trans hm) := rfl

lemma x_zero_pos : 0 < J.x 0 := J.y_zero ▸ J.diag_pos 0

lemma capCols_le_x {c : ℤ} (hc : 0 ≤ c) (i : Fin (n + 1)) : capCols J.y c i ≤ J.x i := by
  have h := J.diag_pos i
  by_cases hi : i = 0 <;> simp [capCols, hi] at * <;> omega

lemma whole_ne_zero : J.whole ≠ 0 :=
  board_det_ne_zero J.x_strictMono J.y_strictMono (fun i => (J.diag_pos i).le)

lemma cap_ne_zero {c : ℤ} (hc : 0 < c) : J.cap c ≠ 0 :=
  board_det_ne_zero J.x_strictMono (capCols_strictMono J.y_strictMono hc.le) (J.capCols_le_x hc.le)

lemma whole_initial : Base.initialForm sqWeight J.whole = ∏ i, complete (J.x i - J.y i) :=
  board_initial J.x_strictMono J.y_strictMono (fun i => (J.diag_pos i).le)

lemma cap_initial {c : ℤ} (hc : 0 < c) :
    Base.initialForm sqWeight (J.cap c) = complete (J.x 0 + c) *
      ∏ i : Fin n, complete (J.x i.succ - J.y i.succ) := by
  rw [cap, board_initial J.x_strictMono (capCols_strictMono J.y_strictMono hc.le)
    (J.capCols_le_x hc.le), Fin.prod_univ_succ]
  simp [capCols, J.y_zero]

lemma whole_cost : Base.leastWeight sqWeight J.whole = ∑ i, ((J.x i : ℝ) - (J.y i : ℝ)) ^ 2 :=
  board_cost J.x_strictMono J.y_strictMono (fun i => (J.diag_pos i).le)

lemma cap_cost {c : ℤ} (hc : 0 < c) :
    Base.leastWeight sqWeight (J.cap c) = ((J.x 0 : ℝ) + c) ^ 2 +
      ∑ i : Fin n, ((J.x i.succ : ℝ) - (J.y i.succ : ℝ)) ^ 2 := by
  rw [cap, board_cost J.x_strictMono (capCols_strictMono J.y_strictMono hc.le)
    (J.capCols_le_x hc.le), Fin.sum_univ_succ]
  simp [capCols, J.y_zero]

/-- The ratio's valuation recovers the first row length when `c > 0`. -/
lemma fracVal_ratio {c : ℤ} (hc : 0 < c) :
    fracVal (J.ratio c) = (((c : ℝ) ^ 2 + 2 * (c : ℝ) * (J.x 0 : ℝ)) : ℝ) := by
  rw [ratio, fracVal_div _ _ J.whole_ne_zero, Base.monomialValuation_eq_coe (J.cap_ne_zero hc),
    ← WithTop.coe_add, cap_cost _ hc, whole_cost, Fin.sum_univ_succ]
  simp only [J.y_zero, Int.cast_zero, sub_zero]
  congr 1
  ring

/-- The ratio starts with `h_(a₁+c)/h_a₁`. -/
lemma fracInitial_ratio {c : ℤ} (hc : 0 < c) :
    fracInitial (J.ratio c) = toFrac (complete (J.x 0 + c)) / toFrac (complete (J.x 0)) := by
  rw [ratio, fracInitial_div _ _ J.whole_ne_zero, cap_initial _ hc, whole_initial,
    Fin.prod_univ_succ, J.y_zero, sub_zero, map_mul, map_mul]
  apply mul_div_mul_right _ _ (toFrac_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (complete_ne_zero_iff _).mpr (sub_nonneg.mpr (J.diag_pos i.succ).le)))

/-- The part of the first unresolved initial form supported entirely in the known prefix. -/
noncomputable def factor (c : ℤ) : K :=
  toFrac (complete (J.x 0 + c) *
    (∏ i : Fin n, complete (J.x i.castSucc - J.y i.succ) *
      complete (J.x i.succ - J.y i.castSucc))) /
    toFrac (∏ i, complete (J.x i - J.y i)) ^ 2

/-- The prefactor for a prefix of length `m+1`. -/
noncomputable def prefixFactor (c : ℤ) (m : ℕ) (hm : m ≤ n) : K := (J.prefix m hm).factor c

lemma factor_ne_zero {c : ℤ} (hc : 0 < c) : J.factor c ≠ 0 := by
  have he (i : Fin n) := J.adjacent i
  have hl (i : Fin n) : J.y i.castSucc ≤ J.x i.succ :=
    (J.y_strictMono (show i.castSucc < i.succ from Nat.lt_succ_self i.val)).le.trans
      (J.diag_pos i.succ).le
  have hxc : 0 ≤ J.x 0 + c := by linarith [J.x_zero_pos]
  unfold factor
  apply div_ne_zero
  · apply toFrac_ne_zero.mpr
    exact mul_ne_zero ((complete_ne_zero_iff _).mpr hxc)
      (Finset.prod_ne_zero_iff.mpr fun i _ =>
        mul_ne_zero ((complete_ne_zero_iff _).mpr (sub_nonneg.mpr (he i)))
          ((complete_ne_zero_iff _).mpr (sub_nonneg.mpr (hl i))))
  · exact pow_ne_zero _ (toFrac_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (complete_ne_zero_iff _).mpr (sub_nonneg.mpr (J.diag_pos i).le)))

lemma prefixFactor_ne_zero (c : ℤ) (hc : 0 < c) (m : ℕ) (hm : m ≤ n) :
    J.prefixFactor c m hm ≠ 0 := (J.prefix m hm).factor_ne_zero hc

end Flags

end SkewCoframeRigidity.RowCap
