-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/WeakSign.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/WeakSign.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/WeakSign.lean (dependency closure of the cell admission)
-- weak_board_factor_at_cut, generalized from the complete-generator ring to an arbitrary
-- commutative ring and a coefficient function vanishing on negative indices.
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Polynomial.Basic

/-!
# Simultaneous negative-lex sign of weak Jacobi–Trudi determinants

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Weak Jacobi--Trudi signs"
(`lem:weak-sign`).

The determinant of the board `(h_{X_i - Y_j})` with `h_0 = ν > 0` and the positive generators
specialized to `h_k = -T^{B^k}` is a real polynomial in `T`.  For strictly decreasing lists with
`X_i ≥ Y_i`, its leading coefficient has sign `(-1)^{η(X,Y)}` with
`η(X,Y) = #{(i,j) : j ≤ i, Y_j < X_i}`, once the base `B` exceeds the matrix size.  Hence for one
sufficiently large `T`, finitely many such determinants have exactly these signs together.

**Differs from the paper's route.**  The paper reads the leading monomial in the lexicographic
order `h_M ≫ ⋯ ≫ h_1` of the generic determinant and then specializes.  Here the specialization
`h_k = -T^{B^k}` is made first and the leading term in `T` is tracked directly; the comparison
`m B^{M-1} < B^M` replaces the monomial order.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Polynomial Finset

section Split

variable {R : Type*} [CommRing R]

/-- The board `(h (u i - v j))`. -/
def board (h : ℤ → R) {m : ℕ} (u v : Fin m → ℤ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => h (u i - v j)

/-- A negative adjacent index splits the board determinant into its two principal boards. -/
theorem board_det_split (h : ℤ → R) (hneg : ∀ k < 0, h k = 0) {a b : ℕ} (u v : Fin (a + b) → ℤ)
    (hu : StrictAnti u) (hv : StrictAnti v) (ha : 0 < a) (hb : 0 < b)
    (hcut : u ⟨a, by omega⟩ < v ⟨a - 1, by omega⟩) :
    (board h u v).det =
      (board h (fun i => u (i.castAdd b)) (fun i => v (i.castAdd b))).det *
      (board h (fun i => u (i.natAdd a)) (fun i => v (i.natAdd a))).det := by
  classical
  let e : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
  let B : Matrix (Fin a) (Fin b) R :=
    (board h u v).submatrix (Fin.castAdd b) (Fin.natAdd a)
  have hm : (board h u v).submatrix e e = Matrix.fromBlocks
      (board h (fun i => u (i.castAdd b)) (fun i => v (i.castAdd b))) B 0
      (board h (fun i => u (i.natAdd a)) (fun i => v (i.natAdd a))) := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rfl
    · change h (u (i.natAdd a) - v (j.castAdd b)) = 0
      apply hneg
      have hr := hu.antitone
        (show (⟨a, by omega⟩ : Fin (a + b)) ≤ i.natAdd a by change a ≤ a + i.val; omega)
      have hc := hv.antitone
        (show j.castAdd b ≤ (⟨a - 1, by omega⟩ : Fin (a + b)) by
          change j.val ≤ a - 1; omega)
      omega
    · rfl
  have hd := Matrix.det_submatrix_equiv_self e (board h u v)
  rw [hm, Matrix.det_fromBlocks_zero₂₁] at hd
  exact hd.symm

end Split

/-- A determinant of polynomials of degree at most `D` has degree at most `n D`. -/
theorem natDegree_det_le {n D : ℕ} (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : ∀ i j, (A i j).natDegree ≤ D) : (A.det).natDegree ≤ n * D := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (A (σ i) i).natDegree ≤ ∑ _i : Fin n, D := sum_le_sum fun i _ => hA _ _
    _ = n * D := by simp

/-- The specialized generator `h_k`: `0` below zero, `ν` at zero, and `-T^{B^k}` above. -/
noncomputable def hT (ν : ℝ) (B : ℕ) (k : ℤ) : ℝ[X] :=
  if k < 0 then 0 else if k = 0 then C ν else -(X ^ (B ^ k.toNat))

theorem hT_neg (ν : ℝ) (B : ℕ) {k : ℤ} (hk : k < 0) : hT ν B k = 0 := by
  simp [hT, hk]

theorem hT_zero (ν : ℝ) (B : ℕ) : hT ν B 0 = C ν := by
  simp [hT]

theorem hT_pos (ν : ℝ) (B : ℕ) {k : ℤ} (hk : 0 < k) : hT ν B k = -(X ^ (B ^ k.toNat)) := by
  simp [hT, not_lt.mpr hk.le, hk.ne']

theorem natDegree_hT_le (ν : ℝ) {B : ℕ} (hB : 1 ≤ B) {k l : ℤ} (hkl : k ≤ l) :
    (hT ν B k).natDegree ≤ B ^ l.toNat := by
  unfold hT
  split_ifs with h1 h2
  · simp
  · simp
  · rw [natDegree_neg, natDegree_X_pow]
    exact Nat.pow_le_pow_right hB (by omega)

/-- The count `η(X,Y) = #{(i,j) : j ≤ i, Y_j < X_i}`. -/
def negLexExp {m : ℕ} (X Y : Fin m → ℤ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, if j ≤ i ∧ Y j < X i then 1 else 0


theorem negLexExp_connected {n : ℕ} (X Y : Fin (n + 1) → ℤ) (hdiag : ∀ i, Y i < X i) :
    negLexExp X Y = (n + 1) +
      negLexExp (fun i : Fin n => X i.succ) (fun j : Fin n => Y j.castSucc) := by
  unfold negLexExp
  have h1 : ∀ i j : Fin (n + 1), (if j ≤ i ∧ Y j < X i then 1 else 0 : ℕ) =
      (if j = i then 1 else 0) + (if j < i ∧ Y j < X i then 1 else 0) := by
    intro i j
    by_cases hji : j = i
    · subst hji; simp [hdiag]
    · by_cases hlt : j < i
      · simp [hji, hlt, le_of_lt hlt]
      · have : ¬ j ≤ i := fun hle => hlt (lt_of_le_of_ne hle hji)
        simp [hji, hlt, this]
  simp_rw [h1, sum_add_distrib]
  congr 1
  · simp
  · rw [Fin.sum_univ_succ]
    simp only [Fin.not_lt_zero, false_and, ite_false, sum_const_zero, zero_add]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_castSucc]
    have hl : ¬ Fin.last n < i.succ := not_lt.mpr (Fin.le_last _)
    simp [Fin.castSucc_lt_succ_iff, hl]

theorem negLexExp_split {a b : ℕ} (X Y : Fin (a + b) → ℤ) (hX : StrictAnti X)
    (hY : StrictAnti Y) (ha : 0 < a) (hb : 0 < b)
    (hcut : X ⟨a, by omega⟩ < Y ⟨a - 1, by omega⟩) :
    negLexExp X Y = negLexExp (fun i : Fin a => X (i.castAdd b)) (fun i : Fin a => Y (i.castAdd b)) +
      negLexExp (fun i : Fin b => X (i.natAdd a)) (fun i : Fin b => Y (i.natAdd a)) := by
  unfold negLexExp
  rw [Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add]
  have c1 : ∀ (i : Fin a) (j : Fin b),
      (if (j.natAdd a : Fin (a + b)) ≤ i.castAdd b ∧ Y (j.natAdd a) < X (i.castAdd b)
        then 1 else 0 : ℕ) = 0 := by
    intro i j
    have : ¬ (j.natAdd a : Fin (a + b)) ≤ i.castAdd b := by
      simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd, not_le]
      omega
    simp [this]
  have c2 : ∀ (i : Fin b) (j : Fin a),
      (if (j.castAdd b : Fin (a + b)) ≤ i.natAdd a ∧ Y (j.castAdd b) < X (i.natAdd a)
        then 1 else 0 : ℕ) = 0 := by
    intro i j
    have h1 : X (i.natAdd a) ≤ X ⟨a, by omega⟩ := hX.antitone
      (show (⟨a, by omega⟩ : Fin (a + b)) ≤ i.natAdd a by simp [Fin.le_def])
    have h2 : Y ⟨a - 1, by omega⟩ ≤ Y (j.castAdd b) := hY.antitone
      (show (j.castAdd b : Fin (a + b)) ≤ ⟨a - 1, by omega⟩ by
        simp only [Fin.le_def, Fin.val_castAdd]; omega)
    have : ¬ Y (j.castAdd b) < X (i.natAdd a) := by omega
    simp [this]
  have e1 : ∀ i j : Fin a, (Fin.castAdd b i ≤ Fin.castAdd b j) ↔ i ≤ j := fun _ _ => Iff.rfl
  have e2 : ∀ i j : Fin b, (Fin.natAdd a i ≤ Fin.natAdd a j) ↔ i ≤ j := fun _ _ => by
    simp only [Fin.le_def, Fin.val_natAdd]; omega
  simp only [c1, c2, sum_const_zero, add_zero, zero_add, e1, e2]

theorem leadingCoeff_board_sign_zero (ν : ℝ) (B : ℕ) (X Y : Fin 0 → ℤ) :
    0 < (-1 : ℝ) ^ negLexExp X Y * (board (hT ν B) X Y).det.leadingCoeff := by
  simp [negLexExp, board]

theorem leadingCoeff_board_sign_one (ν : ℝ) (hν : 0 < ν) (B : ℕ) (X Y : Fin 1 → ℤ)
    (hf : ∀ i, Y i ≤ X i) :
    0 < (-1 : ℝ) ^ negLexExp X Y * (board (hT ν B) X Y).det.leadingCoeff := by
  have h0 := hf 0
  have hη : negLexExp X Y = if Y 0 < X 0 then 1 else 0 := by
    unfold negLexExp
    simp only [Fin.sum_univ_one]
    simp
  have hd : (board (hT ν B) X Y).det = hT ν B (X 0 - Y 0) := by
    simp [board, Matrix.det_unique]
  rw [hη, hd]
  rcases h0.eq_or_lt with h | h
  · simp [← h, hT_zero, hν]
  · have : 0 < X 0 - Y 0 := by omega
    simp [hT_pos ν B this, h]

/-- The connected step: the top-right entry dominates the first-row expansion. -/
theorem leadingCoeff_board_connected (ν : ℝ) {B n : ℕ} (hB : n + 1 < B) (X Y : Fin (n + 1) → ℤ)
    (hX : StrictAnti X) (hY : StrictAnti Y) (hn : 1 ≤ n)
    (hconn : ∀ i : Fin n, Y i.castSucc ≤ X i.succ)
    (ih : 0 < (-1 : ℝ) ^ negLexExp (fun i : Fin n => X i.succ) (fun j : Fin n => Y j.castSucc) *
      (board (hT ν B) (fun i : Fin n => X i.succ) (fun j : Fin n => Y j.castSucc)).det.leadingCoeff) :
    0 < (-1 : ℝ) ^ negLexExp X Y * (board (hT ν B) X Y).det.leadingCoeff := by
  classical
  have hdiag : ∀ i : Fin (n + 1), Y i < X i := by
    intro i
    rcases Nat.lt_or_ge i.val n with hi | hi
    · let i' : Fin n := ⟨i.val, hi⟩
      have e : i = i'.castSucc := Fin.ext rfl
      have h1 := hconn i'
      have h2 : X i'.succ < X i'.castSucc := hX (Fin.castSucc_lt_succ)
      rw [e]
      omega
    · have hin : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
      subst hin
      let k : Fin n := ⟨n - 1, by omega⟩
      have hk1 : k.succ = Fin.last n := Fin.ext (by simp [k]; omega)
      have h1 := hconn k
      rw [hk1] at h1
      have h2 : Y (Fin.last n) < Y k.castSucc :=
        hY (by rw [Fin.lt_def]; simp [k]; omega)
      omega
  have hη : negLexExp X Y = (n + 1) +
      negLexExp (fun i : Fin n => X i.succ) (fun j : Fin n => Y j.castSucc) :=
    negLexExp_connected X Y hdiag
  set A := board (hT ν B) X Y with hA
  set M : ℤ := X 0 - Y (Fin.last n) with hM
  have h0last : (0 : Fin (n + 1)) < Fin.last n := by
    rw [Fin.lt_def]; simp; omega
  have hM1 : 1 ≤ M := by
    have := hdiag 0
    have h2 : Y (Fin.last n) < Y 0 := hY h0last
    omega
  have hB1 : 1 ≤ B := by omega
  set D : ℕ := B ^ (M - 1).toNat with hD
  have hDpos : 0 < D := pow_pos (by omega) _
  have hBM : B ^ M.toNat = D * B := by
    rw [hD, ← pow_succ]; congr 1; omega
  -- entries of rows `succ i` are of degree at most `D`
  have hrow : ∀ (i : Fin n) (j : Fin (n + 1)), (A i.succ j).natDegree ≤ D := by
    intro i j
    refine natDegree_hT_le ν hB1 ?_
    have h1 : X i.succ < X 0 := hX (Fin.succ_pos i)
    have h2 : Y (Fin.last n) ≤ Y j := hY.antitone (Fin.le_last j)
    omega
  have hrow0 : ∀ j : Fin n, (A 0 j.castSucc).natDegree ≤ D := by
    intro j
    refine natDegree_hT_le ν hB1 ?_
    have h2 : Y (Fin.last n) < Y j.castSucc := hY (Fin.castSucc_lt_last j)
    omega
  have hminor : ∀ j : Fin (n + 1), (A.submatrix Fin.succ j.succAbove).det.natDegree ≤ n * D :=
    fun j => natDegree_det_le _ fun i i' => hrow i (j.succAbove i')
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_castSucc]
  set rest := ∑ i : Fin n, (-1) ^ (i.castSucc : ℕ) * A 0 i.castSucc *
    (A.submatrix Fin.succ i.castSucc.succAbove).det with hrest
  have hrestdeg : rest.natDegree ≤ D + n * D := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    have hp : ((-1 : ℝ[X]) ^ (j.castSucc : ℕ)) = C ((-1 : ℝ) ^ (j.castSucc : ℕ)) := by
      simp [map_pow]
    refine (natDegree_mul_le).trans ?_
    refine add_le_add ?_ (hminor _)
    refine (natDegree_mul_le).trans ?_
    rw [hp, natDegree_C, zero_add]
    exact hrow0 j
  have hsub : A.submatrix Fin.succ (Fin.last n).succAbove =
      board (hT ν B) (fun i : Fin n => X i.succ) (fun j : Fin n => Y j.castSucc) := by
    ext i j
    simp [A, board, Fin.succAbove_last]
  have hL : (A.submatrix Fin.succ (Fin.last n).succAbove).det ≠ 0 := by
    intro h0
    rw [hsub] at h0
    rw [h0] at ih
    simp at ih
  have hAlast : A 0 (Fin.last n) = -(Polynomial.X ^ (B ^ M.toNat)) := by
    simp only [A, board, Matrix.of_apply]
    exact hT_pos ν B (by omega)
  set top := (-1 : ℝ[X]) ^ ((Fin.last n : Fin (n + 1)) : ℕ) * A 0 (Fin.last n) *
    (A.submatrix Fin.succ (Fin.last n).succAbove).det with htop
  have htopeq : top = C ((-1 : ℝ) ^ n * (-1)) *
      (Polynomial.X ^ (B ^ M.toNat) * (A.submatrix Fin.succ (Fin.last n).succAbove).det) := by
    rw [htop, hAlast]
    simp only [Fin.val_last, map_mul, map_pow, map_neg, map_one]
    ring
  have hcn : ((-1 : ℝ) ^ n * (-1)) ≠ 0 := by simp
  have htopdeg : B ^ M.toNat ≤ top.natDegree := by
    rw [htopeq, natDegree_C_mul hcn, natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hL, natDegree_X_pow]
    omega
  have htoplc : top.leadingCoeff = ((-1 : ℝ) ^ n * (-1)) *
      (A.submatrix Fin.succ (Fin.last n).succAbove).det.leadingCoeff := by
    rw [htopeq, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_X_pow, one_mul]
  have hlt : rest.natDegree < top.natDegree := by
    have : D + n * D < D * B := by nlinarith
    omega
  rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hlt), htoplc, hη, hsub]
  generalize negLexExp (fun i : Fin n => X i.succ) (fun j : Fin n => Y j.castSucc) = e at ih ⊢
  generalize (board (hT ν B) (fun i : Fin n => X i.succ)
    (fun j : Fin n => Y j.castSucc)).det.leadingCoeff = l at ih ⊢
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have key : (-1 : ℝ) ^ (n + 1 + e) * ((-1) ^ n * (-1) * l) = (-1) ^ e * l := by
    calc (-1 : ℝ) ^ (n + 1 + e) * ((-1) ^ n * (-1) * l)
        = ((-1 : ℝ) ^ n * (-1) ^ n) * (((-1) * (-1)) * ((-1) ^ e * l)) := by
          rw [pow_add, pow_succ]; ring
      _ = (-1) ^ e * l := by rw [hsq]; ring
  rw [key]
  exact ih

/-- `lem:weak-sign`: the leading coefficient of the specialized weak determinant has the sign
`(-1)^{η(X,Y)}`; in particular the determinant is nonzero. -/
theorem weak_sign_leadingCoeff (ν : ℝ) (hν : 0 < ν) {B N : ℕ} (hB : N < B) :
    ∀ m : ℕ, m ≤ N → ∀ X Y : Fin m → ℤ, StrictAnti X → StrictAnti Y → (∀ i, Y i ≤ X i) →
      0 < (-1 : ℝ) ^ negLexExp X Y * (board (hT ν B) X Y).det.leadingCoeff := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm X Y hX hY hf
    by_cases hcut : ∃ (i : ℕ) (hi : i + 1 < m), X ⟨i + 1, hi⟩ < Y ⟨i, by omega⟩
    · obtain ⟨i, hi, hc⟩ := hcut
      obtain ⟨b, rfl⟩ : ∃ b, m = (i + 1) + b := ⟨m - (i + 1), by omega⟩
      have hb : 0 < b := by omega
      have hmono1 : StrictMono (fun x : Fin (i + 1) => (x.castAdd b : Fin (i + 1 + b))) :=
        fun x y hxy => by simp only [Fin.lt_def, Fin.val_castAdd] at hxy ⊢; omega
      have hmono2 : StrictMono (fun x : Fin b => (x.natAdd (i + 1) : Fin (i + 1 + b))) :=
        fun x y hxy => by simp only [Fin.lt_def, Fin.val_natAdd] at hxy ⊢; omega
      have hsplit := board_det_split (hT ν B) (fun k hk => hT_neg ν B hk) X Y hX hY
        (Nat.succ_pos i) hb hc
      have hη := negLexExp_split X Y hX hY (Nat.succ_pos i) hb hc
      have h1 := ih (i + 1) (by omega) (by omega) (fun x => X (x.castAdd b))
        (fun x => Y (x.castAdd b)) (hX.comp_strictMono hmono1) (hY.comp_strictMono hmono1)
        (fun x => hf _)
      have h2 := ih b (by omega) (by omega) (fun x => X (x.natAdd (i + 1)))
        (fun x => Y (x.natAdd (i + 1))) (hX.comp_strictMono hmono2) (hY.comp_strictMono hmono2)
        (fun x => hf _)
      rw [hsplit, hη, leadingCoeff_mul, pow_add]
      calc (-1 : ℝ) ^ _ * (-1 : ℝ) ^ _ * (_ * _)
          = ((-1 : ℝ) ^ _ * _) * ((-1 : ℝ) ^ _ * _) := by ring
        _ > 0 := mul_pos h1 h2
    · push Not at hcut
      rcases m with _ | _ | n
      · exact leadingCoeff_board_sign_zero ν B X Y
      · exact leadingCoeff_board_sign_one ν hν B X Y hf
      · refine leadingCoeff_board_connected ν (by omega) X Y hX hY (by omega)
          (fun i => hcut i.val (by omega)) ?_
        refine ih (n + 1) (by omega) (by omega) _ _ ?_ ?_ ?_
        · exact hX.comp_strictMono Fin.strictMono_succ
        · exact hY.comp_strictMono Fin.strictMono_castSucc
        · intro i
          exact (hcut i.val (by omega))

theorem eventually_pos_of_leadingCoeff_pos (p : ℝ[X]) (hp : 0 < p.leadingCoeff) :
    ∀ᶠ T in Filter.atTop, 0 < p.eval T := by
  have h := (p.isEquivalent_atTop_lead.isLittleO).def (c := 1 / 2) (by norm_num)
  filter_upwards [h, Filter.eventually_gt_atTop (0 : ℝ)] with T hh hT0
  have hv : 0 < p.leadingCoeff * T ^ p.natDegree := mul_pos hp (pow_pos hT0 _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hv] at hh
  simp only [Pi.sub_apply] at hh
  have := (abs_le.mp hh).1
  linarith

/-- One real parameter `T` realizes the signs `(-1)^η` of finitely many weak determinants
together (`lem:weak-sign`, simultaneity), with `h_0 = ν` and `h_k = -T^{B^k}`. -/
theorem weak_sign_simultaneous (ν : ℝ) (hν : 0 < ν) {ι : Type*} (S : Finset ι) (m : ι → ℕ)
    (X Y : (k : ι) → Fin (m k) → ℤ) (hX : ∀ k ∈ S, StrictAnti (X k))
    (hY : ∀ k ∈ S, StrictAnti (Y k)) (hf : ∀ k ∈ S, ∀ i, Y k i ≤ X k i) :
    ∃ (B : ℕ) (T : ℝ), 2 ≤ B ∧ 0 < T ∧ ∀ k ∈ S,
      0 < (-1 : ℝ) ^ negLexExp (X k) (Y k) *
        (board (fun j => (hT ν B j).eval T) (X k) (Y k)).det := by
  classical
  set N := S.sup m with hN
  have hmN : ∀ k ∈ S, m k ≤ N := fun k hk => Finset.le_sup (f := m) hk
  have hev : ∀ k ∈ S, ∀ᶠ T in Filter.atTop, 0 < (-1 : ℝ) ^ negLexExp (X k) (Y k) *
      (board (fun j => (hT ν (N + 2) j).eval T) (X k) (Y k)).det := by
    intro k hk
    have hlc := weak_sign_leadingCoeff ν hν (B := N + 2) (N := N) (by omega) (m k) (hmN k hk)
      (X k) (Y k) (hX k hk) (hY k hk) (hf k hk)
    have hp : 0 < (C ((-1 : ℝ) ^ negLexExp (X k) (Y k)) *
        (board (hT ν (N + 2)) (X k) (Y k)).det).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C]
      exact hlc
    filter_upwards [eventually_pos_of_leadingCoeff_pos _ hp] with T hh
    have e : (board (fun j => (hT ν (N + 2) j).eval T) (X k) (Y k)).det =
        ((board (hT ν (N + 2)) (X k) (Y k)).det).eval T := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      rfl
    rw [e]
    simpa using hh
  have hall : ∀ᶠ T in Filter.atTop, ∀ k ∈ S, 0 < (-1 : ℝ) ^ negLexExp (X k) (Y k) *
      (board (fun j => (hT ν (N + 2) j).eval T) (X k) (Y k)).det :=
    (Filter.eventually_all_finset S).mpr hev
  obtain ⟨T, hh, hT0⟩ := (hall.and (Filter.eventually_gt_atTop 0)).exists
  exact ⟨N + 2, T, by omega, hT0, hh⟩

end Contacts

end SkewRibbonPeriod
