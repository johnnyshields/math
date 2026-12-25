/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ShiftContraction.lean (cited tensor)
import SkewRestorationTensor.LeadingResidual
import SkewRestorationTensor.PairedShifts
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Coefficient contraction on the neutral strip

Specializes the identities of `lem:paired-shifts` to monomial inputs and physical output
coefficients, in `shields-2026-skew-restoration-tensor.tex`, `sec:domino`.
-/

open Finset Polynomial
open scoped BigOperators

namespace SkewRestorationTensor
namespace ShiftContraction

variable {K : Type*} [CommRing K] {N p w : ℕ}

/-- Rows and columns of the compensated matrix through the physical horizon `N`. -/
abbrev Block (K : Type*) (N : ℕ) := Matrix (Fin (N + 1)) (Fin (N + 1)) K

/-- Matrix entry with zero padding beyond the physical rows or columns. -/
def entry (M : Block K N) (r c : ℤ) : K :=
  if hr : 0 ≤ r ∧ r ≤ N then
    if hc : 0 ≤ c ∧ c ≤ N then
      M ⟨r.toNat, by omega⟩ ⟨c.toNat, by omega⟩
    else 0
  else 0

private theorem entry_row_zero (M : Block K N) {r c : ℤ} (h : ¬ (0 ≤ r ∧ r ≤ N)) :
    entry M r c = 0 := by simp only [entry, dite_eq_right h]

private theorem entry_col_zero (M : Block K N) {r c : ℤ} (h : ¬ (0 ≤ c ∧ c ≤ N)) :
    entry M r c = 0 := by
  simp [entry, h]

/-- A polynomial lift of a matrix column. Multiplication in the polynomial ring computes
exactly the truncated product when only coefficients through `N` are read. -/
noncomputable def column (M : Block K N) (i : ℕ) : K[X] :=
  ∑ r ∈ range (N + 1), monomial r (entry M (r : ℤ) i)

/-- The action reads only the input coefficients through `N`, using the physical matrix. -/
noncomputable def action (M : Block K N) : K[X] →ₗ[K] K[X] :=
  ∑ i ∈ range (N + 1), (Polynomial.lcoeff K i).smulRight (column M i)

/-- The coefficient at a signed degree, with zero at a negative degree. -/
def coeffAt (f : K[X]) (r : ℤ) : K := if 0 ≤ r then f.coeff r.toNat else 0

@[simp] theorem coeffAt_nat (f : K[X]) (r : ℕ) : coeffAt f r = f.coeff r := by simp [coeffAt]

@[simp] theorem coeffAt_zero (r : ℤ) : coeffAt (0 : K[X]) r = 0 := by simp [coeffAt]

@[simp] theorem coeffAt_add (f g : K[X]) (r : ℤ) :
    coeffAt (f + g) r = coeffAt f r + coeffAt g r := by
  by_cases hr : 0 ≤ r <;> simp [coeffAt, hr]

@[simp] theorem coeffAt_sub (f g : K[X]) (r : ℤ) :
    coeffAt (f - g) r = coeffAt f r - coeffAt g r := by
  by_cases hr : 0 ≤ r <;> simp [coeffAt, hr]

@[simp] theorem coeffAt_smul (a : K) (f : K[X]) (r : ℤ) :
    coeffAt (a • f) r = a * coeffAt f r := by
  by_cases hr : 0 ≤ r <;> simp [coeffAt, hr, smul_eq_mul]

private theorem coeff_column (M : Block K N) (i r : ℕ) :
    (column M i).coeff r = entry M (r : ℤ) i := by
  by_cases hr : r ≤ N
  · simp [column, coeff_monomial, Finset.sum_ite_eq', hr]
  · have hz := entry_row_zero M (c := (i : ℤ)) (r := (r : ℤ)) (by omega)
    simp [column, coeff_monomial, Finset.sum_ite_eq', hr, hz]

/-- The actual coefficient matrix readout of an operator application. -/
theorem coeffAt_action (M : Block K N) (f : K[X]) (r : ℤ) :
    coeffAt (action M f) r =
      ∑ i ∈ range (N + 1), entry M r (i : ℤ) * f.coeff i := by
  by_cases hr : 0 ≤ r
  · simp only [coeffAt, ite_eq_left hr, action, LinearMap.sum_apply, Polynomial.finsetSum_coeff,
      LinearMap.smulRight_apply, lcoeff_apply, coeff_smul, smul_eq_mul, coeff_column]
    rw [Int.toNat_of_nonneg hr]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm ..
  · rw [coeffAt, ite_eq_right hr]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [entry_row_zero M (fun h ↦ hr h.1), zero_mul]

/-- Evaluating a matrix on a fitting monomial reads its column. -/
theorem coeffAt_action_monomial (M : Block K N) {i : ℕ} (hi : i ≤ N) (r : ℤ) :
    coeffAt (action M (X ^ i)) r = entry M r (i : ℤ) := by
  rw [coeffAt_action]
  simp [coeff_X_pow, mul_ite, hi]

private theorem coeffAt_monomial_mul (f : K[X]) (i : ℕ) (r : ℤ) :
    coeffAt (X ^ i * f) r = coeffAt f (r - i) := by
  by_cases hr : 0 ≤ r
  · rw [coeffAt, ite_eq_left hr, coeff_X_pow_mul', coeffAt]
    by_cases hi : (i : ℤ) ≤ r
    · have hni : i ≤ r.toNat := by omega
      have hs : (r - i).toNat = r.toNat - i := by omega
      rw [ite_eq_left hni, ite_eq_left (show 0 ≤ r - i by omega), hs]
    · rw [ite_eq_right (show ¬ i ≤ r.toNat by omega), ite_eq_right (show ¬ 0 ≤ r - i by omega)]
  · rw [coeffAt, ite_eq_right hr, coeffAt, ite_eq_right (show ¬ 0 ≤ r - i by omega)]

private noncomputable def mixedLeft (Z B : Block K N) (i j : ℕ) : K[X] :=
  action Z (X ^ i) * action B (X ^ j) + action Z (X ^ j) * action B (X ^ i)

private noncomputable def mixedRight (Z B : Block K N) (i j : ℕ) : K[X] :=
  action Z (X ^ i * action B (X ^ j) + X ^ j * action B (X ^ i)) +
    action B (X ^ i * action Z (X ^ j) + X ^ j * action Z (X ^ i))

/-- The mixed operator identity at two physical monomial inputs, tested only through the
physical horizon. The polynomial lifts need not agree in higher degrees. -/
def MixedAt (Z B : Block K N) (i j : ℕ) : Prop :=
  ∀ r : ℕ, r ≤ N → (mixedLeft Z B i j).coeff r = (mixedRight Z B i j).coeff r

/-- The finite strip's backwards reading and its cut after the initial head. -/
structure StripRules (M : Block K N) (p w : ℕ) : Prop where
  backstep : ∀ r c : ℤ, r ≤ N → p ≤ c → c ≤ N → entry M r c = entry M (r - p) (c - p)
  headCut : ∀ r c : ℤ, 0 ≤ r → r ≤ w → w < c → c < p → entry M r c = 0

/-- Simultaneous periodicity on physical entries, the cut before phase `p`, and the cut after
the initial head give the neutral-strip rules. -/
theorem stripRules_of_periodicity_and_cuts (M : Block K N)
    (periodic : ∀ r c : ℤ, 0 ≤ r → 0 ≤ c → r + p ≤ N → c + p ≤ N →
      entry M (r + p) (c + p) = entry M r c)
    (before : ∀ r c : ℤ, 0 ≤ r → r < p → p ≤ c → c ≤ N → entry M r c = 0)
    (head : ∀ r c : ℤ, 0 ≤ r → r ≤ w → w < c → c < p → entry M r c = 0) :
    StripRules M p w := by
  refine ⟨?_, head⟩
  intro r c hr hcp hc
  by_cases h : (p : ℤ) ≤ r
  · have he := periodic (r - p) (c - p) (by omega) (by omega) (by omega) (by omega)
    simpa only [sub_add_cancel] using he
  · rw [entry_row_zero M (show ¬ (0 ≤ r - p ∧ r - p ≤ N) by omega)]
    by_cases hr0 : 0 ≤ r
    · exact before r c hr0 (by omega) hcp hc
    · exact entry_row_zero M (by omega)

/-- The coefficient on reach `t` in a phase, read in the first period. -/
def reach (M : Block K N) (p : ℕ) (t : ℤ) (i : ZMod p) : K :=
  entry M ((i.val : ℤ) - t) i.val

/-- The phase extension of the neutral entries, keeping the reach integral. -/
def phaseEntry (M : Block K N) (p : ℕ) (r c : ℤ) : K :=
  reach M p (c - r) (c : ZMod p)

private theorem phaseEntry_sub_period (M : Block K N) (p : ℕ) (r c : ℤ) :
    phaseEntry M p (r - p) (c - p) = phaseEntry M p r c := by
  simp only [phaseEntry, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero]
  rw [show c - p - (r - p) = c - r by abel]

private theorem phaseEntry_zero_negative [NeZero p] (M : Block K N) {r c : ℤ}
    (hr : r < 0) (hc : 0 ≤ c) : phaseEntry M p r c = 0 := by
  have hdiv := Int.emod_add_mul_ediv c (p : ℤ)
  have hn : 0 ≤ (p : ℤ) * (c / p) := Int.mul_nonneg (by omega) (Int.ediv_nonneg hc (by omega))
  simp only [phaseEntry, reach, ZMod.val_intCast]
  apply entry_row_zero
  omega

private theorem entry_eq_phase_nat [NeZero p] {M : Block K N} (hM : StripRules M p w)
    (c : ℕ) (hc : c ≤ N) {r : ℤ} (hr : r ≤ N) : entry M r c = phaseEntry M p r c := by
  induction c using Nat.strong_induction_on generalizing r with
  | h c ih =>
    by_cases hcp : c < p
    · simp only [phaseEntry, reach, Int.cast_natCast, ZMod.val_natCast_of_lt hcp]
      rw [show (c : ℤ) - (c - r) = r by abel]
    · have hp : 0 < p := NeZero.pos p
      have hs : (↑(c - p : ℕ) : ℤ) = c - p := by omega
      rw [hM.backstep r c hr (by omega) (by omega), ← hs,
        ih (c - p) (by omega) (by omega) (by omega), hs, phaseEntry_sub_period]

private theorem entry_eq_phase_physical [NeZero p] {M : Block K N} (hM : StripRules M p w)
    {r c : ℤ} (hr : r ≤ N) (hc₀ : 0 ≤ c) (hc : c ≤ N) : entry M r c = phaseEntry M p r c := by
  have h := entry_eq_phase_nat hM c.toNat (by omega) hr
  rwa [Int.toNat_of_nonneg hc₀] at h

/-- The first-head cut also kills a column beyond the last head acting into the horizon. -/
theorem phaseEntry_last_cut [NeZero p] {M : Block K N} (hM : StripRules M p w)
    (hN : N = 2 * p + w) (hw : w < p) {r c : ℤ} (hr : r ≤ N) (hc : N < c) :
    phaseEntry M p r c = 0 := by
  let d := c % (p : ℤ)
  let m := c / (p : ℤ)
  have hp : (0 : ℤ) < p := by exact_mod_cast NeZero.pos p
  have hd₀ : 0 ≤ d := Int.emod_nonneg _ hp.ne'
  have hdp : d < p := Int.emod_lt_of_pos _ hp
  have hdm : d + (p : ℤ) * m = c := Int.emod_add_mul_ediv _ _
  have hm : (2 : ℤ) ≤ m := (Int.le_ediv_iff_mul_le hp).mpr (by omega)
  change entry M ((↑(c : ZMod p).val : ℤ) - (c - r)) (c : ZMod p).val = 0
  have hd : (↑(c : ZMod p).val : ℤ) = d := ZMod.val_intCast c
  rw [hd]
  by_cases h : m = 2
  · have hpc : (p : ℤ) * m = 2 * p := by rw [h, mul_comm]
    by_cases hr₀ : 0 ≤ d - (c - r)
    · exact hM.headCut _ _ hr₀ (by omega) (by omega) hdp
    · exact entry_row_zero M (by omega)
  · have hm' : 3 * (p : ℤ) ≤ p * m := by
      rw [mul_comm 3]
      exact mul_le_mul_of_nonneg_left (by omega) hp.le
    exact entry_row_zero M (by omega)

/-- Zero padding and the physical matrix agree with the periodically read strip for
nonnegative input columns and every output up to the horizon. -/
theorem entry_eq_phase [NeZero p] {M : Block K N} (hM : StripRules M p w)
    (hN : N = 2 * p + w) (hw : w < p) {r c : ℤ} (hr : r ≤ N) (hc₀ : 0 ≤ c) :
    entry M r c = phaseEntry M p r c := by
  by_cases hc : c ≤ N
  · exact entry_eq_phase_physical hM hr hc₀ hc
  · rw [entry_col_zero M (by omega), phaseEntry_last_cut hM hN hw hr (by omega)]

/-- Antidiagonal reflection of the actual finite matrix, with parity `ε`. -/
def AntidiagonalSign (M : Block K N) (ε : K) : Prop :=
  ∀ r c : ℤ, 0 ≤ r → r ≤ N → 0 ≤ c → c ≤ N →
    entry M (N - c) (N - r) = ε * entry M r c

/-- Finite antidiagonal reflection induces the phase reflection in the stated reach range.
If the first representative has a negative row, the representative one period later fits. -/
theorem reach_reflection [NeZero p] {M : Block K N} (hM : StripRules M p w)
    (hN : N = 2 * p + w) {ε : K} (hε : AntidiagonalSign M ε)
    {t : ℤ} (ht₀ : -((p : ℤ) + w + 1) ≤ t) (htp : t < p) (x : ZMod p) :
    reach M p t ((w : ZMod p) + (t : ZMod p) - x) = ε * reach M p t x := by
  have hx : x.val < p := x.val_lt
  let c : ℤ := if 0 ≤ (x.val : ℤ) - t then x.val else (x.val : ℤ) + p
  let r : ℤ := c - t
  have hc₀ : 0 ≤ c := by dsimp [c]; split <;> omega
  have hc : c ≤ N := by dsimp [c]; split <;> omega
  have hr₀ : 0 ≤ r := by dsimp [r, c]; split <;> omega
  have hr : r ≤ N := by dsimp [r, c]; split <;> omega
  have hcast : (c : ZMod p) = x := by
    dsimp only [c]
    split <;> simp
  have hncast : ((N : ℤ) : ZMod p) = w := by
    rw [Int.cast_natCast, hN, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  have hreflectCast : (((N : ℤ) - r : ℤ) : ZMod p) = (w : ZMod p) + (t : ZMod p) - x := by
    rw [Int.cast_sub, hncast]
    have hrcast : (r : ZMod p) = x - (t : ZMod p) := by
      change (((c - t : ℤ)) : ZMod p) = x - (t : ZMod p)
      rw [Int.cast_sub, hcast]
    rw [hrcast]
    abel
  have he := hε r c hr₀ hr hc₀ hc
  rw [entry_eq_phase_physical hM (by omega) (by omega) (by omega),
    entry_eq_phase_physical hM hr hc₀ hc] at he
  simpa only [phaseEntry, show c - r = t by dsimp [r]; abel,
    show (N : ℤ) - r - (N - c) = t by dsimp [r]; abel,
    hreflectCast, hcast] using he

/-- The reach window for the phase reflection, at the physical horizon `2p+w`. -/
def ReachFits (p w : ℕ) (t : ℤ) : Prop := -((p : ℤ) + w + 1) ≤ t ∧ t < p

/-- No coefficient lies at a reach greater than the list's leading reach. -/
def ReachBound (M : Block K N) (p : ℕ) (top : ℤ) : Prop :=
  ∀ t > top, ∀ i, reach M p t i = 0

/-- A cost list indexed by its deficit below a specified leading reach. -/
def costList (M : Block K N) (p : ℕ) (top : ℤ) (a : ℕ) (i : ZMod p) : K :=
  reach M p (top - a) i

private theorem sum_affine_reindex (A L : ℕ) (d : ℤ) (f : ℤ → K)
    (toCost : ∀ x : ℕ, x < L → f x ≠ 0 → 0 ≤ (x : ℤ) - d ∧ (x : ℤ) - d ≤ A)
    (fromCost : ∀ a : ℕ, a ≤ A → f (d + a) ≠ 0 → 0 ≤ d + a ∧ d + a < L) :
    (∑ x ∈ range L, f x) = ∑ a ∈ range (A + 1), f (d + a) := by
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ ((x : ℤ) - d).toNat) ?_ ?_ ?_ ?_
  · intro x hx hf
    have h := toCost x (mem_range.mp hx) hf
    apply mem_range.mpr
    omega
  · intro x hx hfx y hy hfy he
    have h₁ := toCost x (mem_range.mp hx) hfx
    have h₂ := toCost y (mem_range.mp hy) hfy
    omega
  · intro a ha hf
    have h := fromCost a (Nat.lt_succ_iff.mp (mem_range.mp ha)) hf
    let x := (d + (a : ℤ)).toNat
    have he : (x : ℤ) = d + a := by dsimp [x]; omega
    exact ⟨x, mem_range.mpr (by omega), he.symm ▸ hf, by omega⟩
  · intro x hx hf
    have h := toCost x (mem_range.mp hx) hf
    congr 1
    omega

private theorem phase_product_expansion [NeZero p] {Z Y : Block K N}
    (hZ : StripRules Z p w) (hY : StripRules Y p w) (hN : N = 2 * p + w) (hw : w < p)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) {r : ℤ} (hr₀ : 0 ≤ r) (hr : r ≤ N) :
    coeffAt (action Z (X ^ i) * action Y (X ^ j)) r =
      ∑ u ∈ range (r.toNat + 1), phaseEntry Z p u i * phaseEntry Y p (r - u) j := by
  rw [coeffAt, ite_eq_left hr₀, Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' : u ≤ r.toNat := Nat.lt_succ_iff.mp (mem_range.mp hu)
  have hZc : (action Z (X ^ i)).coeff u = phaseEntry Z p (u : ℤ) i := by
    rw [← coeffAt_nat, coeffAt_action_monomial Z hi, entry_eq_phase hZ hN hw (by omega) (by omega)]
  have hYc : (action Y (X ^ j)).coeff (r.toNat - u) =
      phaseEntry Y p (r - u) j := by
    rw [← coeffAt_nat, coeffAt_action_monomial Y hj, entry_eq_phase hY hN hw (by omega) (by omega),
      show ((r.toNat - u : ℕ) : ℤ) = r - u by omega]
  exact congrArg₂ (· * ·) hZc hYc

/-- The coefficient of a product of two fitting monomial columns, expanded by total cost. -/
theorem product_by_cost [NeZero p] {Z Y : Block K N}
    (hZ : StripRules Z p w) (hY : StripRules Y p w) (hN : N = 2 * p + w) (hw : w < p)
    {h b : ℤ} (leadZ : ReachBound Z p h) (leadY : ReachBound Y p b)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (A : ℕ)
    (hr : (i : ℤ) + j - h - b + A ≤ N) :
    coeffAt (action Z (X ^ i) * action Y (X ^ j)) (i + j - h - b + A : ℤ) =
      ∑ a ∈ range (A + 1), costList Z p h a i * costList Y p b (A - a) j := by
  let r : ℤ := i + j - h - b + A
  let d : ℤ := i - h
  let f (u : ℤ) := phaseEntry Z p u i * phaseEntry Y p (r - u) j
  have hterm (a : ℕ) (ha : a ≤ A) :
      f (d + a) = costList Z p h a i * costList Y p b (A - a) j := by
    dsimp only [f, phaseEntry, costList]
    push_cast
    rw [Int.ofNat_sub ha]
    congr 2 <;> dsimp [r, d] <;> abel
  rw [← Finset.sum_congr rfl (fun a ha ↦ hterm a (Nat.lt_succ_iff.mp (mem_range.mp ha)))]
  by_cases hr₀ : 0 ≤ r
  · rw [phase_product_expansion hZ hY hN hw hi hj hr₀ hr]
    refine sum_affine_reindex A (r.toNat + 1) d f ?_ ?_
    · intro u _ hu
      refine ⟨?_, ?_⟩
      · by_contra hn
        apply hu
        have hz : phaseEntry Z p (u : ℤ) i = 0 := leadZ _ (by dsimp [d] at hn; omega) _
        simp only [f, hz, zero_mul]
      · by_contra hn
        apply hu
        have hy : phaseEntry Y p (r - u) j = 0 := leadY _ (by dsimp [r, d] at hn ⊢; omega) _
        simp only [f, hy, mul_zero]
    · intro a _ ha
      refine ⟨?_, ?_⟩
      · by_contra hn
        apply ha
        simp only [f, phaseEntry_zero_negative Z (by omega : d + (a : ℤ) < 0)
          (Int.natCast_nonneg i), zero_mul]
      · by_contra hn
        apply ha
        simp only [f, phaseEntry_zero_negative Y (by omega : r - (d + a) < 0)
          (Int.natCast_nonneg j), mul_zero]
  · rw [coeffAt, ite_eq_right hr₀]
    symm
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : d + (a : ℤ) < 0
    · simp only [f, phaseEntry_zero_negative Z ha (Int.natCast_nonneg i), zero_mul]
    · simp only [f, phaseEntry_zero_negative Y (by omega : r - (d + a) < 0)
        (Int.natCast_nonneg j), mul_zero]

/-- The nested coefficient with inner matrix `Z` and outer matrix `Y`. The intermediate
column in the strip is `i+j-h+a`, even when that column is cut away physically. -/
theorem nested_by_cost [NeZero p] {Z Y : Block K N}
    (hZ : StripRules Z p w) (hY : StripRules Y p w) (hN : N = 2 * p + w) (hw : w < p)
    {h b : ℤ} (leadZ : ReachBound Z p h) (leadY : ReachBound Y p b)
    {i j : ℕ} (hj : j ≤ N) (A : ℕ)
    (hr : (i : ℤ) + j - h - b + A ≤ N) :
    coeffAt (action Y (X ^ i * action Z (X ^ j))) (i + j - h - b + A : ℤ) =
      ∑ a ∈ range (A + 1), costList Z p h a j *
        costList Y p b (A - a) (((i : ℤ) + j - h + a : ℤ) : ZMod p) := by
  let r : ℤ := i + j - h - b + A
  let d : ℤ := i + j - h
  let f (l : ℤ) := phaseEntry Z p (l - i) j * phaseEntry Y p r l
  have hread : coeffAt (action Y (X ^ i * action Z (X ^ j))) r =
      ∑ l ∈ range (N + 1), f l := by
    rw [coeffAt_action]
    apply Finset.sum_congr rfl
    intro l hl
    rw [← coeffAt_nat, coeffAt_monomial_mul, coeffAt_action_monomial Z hj,
      entry_eq_phase hZ hN hw (by have := mem_range.mp hl; omega) (by omega),
      entry_eq_phase hY hN hw hr (by omega)]
    exact mul_comm ..
  have hshift : (∑ l ∈ range (N + 1), f l) = ∑ a ∈ range (A + 1), f (d + a) := by
    apply sum_affine_reindex
    · intro l _ hl
      refine ⟨?_, ?_⟩
      · by_contra hn
        apply hl
        have hz : phaseEntry Z p ((l : ℤ) - i) j = 0 :=
          leadZ _ (by dsimp [d] at hn; omega) _
        simp only [f, hz, zero_mul]
      · by_contra hn
        apply hl
        have hy : phaseEntry Y p r l = 0 := leadY _ (by dsimp [r, d] at hn ⊢; omega) _
        simp only [f, hy, mul_zero]
    · intro a _ ha
      refine ⟨?_, ?_⟩
      · by_contra hn
        apply ha
        simp only [f, phaseEntry_zero_negative Z (by omega : d + (a : ℤ) - i < 0)
          (Int.natCast_nonneg j), zero_mul]
      · by_contra hn
        apply ha
        have hz := phaseEntry_last_cut hY hN hw (r := r) (c := d + a) hr (by omega)
        simp only [f, hz, mul_zero]
  rw [hread, hshift]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ A := Nat.lt_succ_iff.mp (mem_range.mp ha)
  dsimp only [f, phaseEntry, costList, d]
  push_cast
  rw [Int.ofNat_sub ha']
  congr 2 <;> (try dsimp [r]) <;> abel

/-- The third phase used at total cost `A`. -/
def thirdPhase (p w : ℕ) (h b : ℤ) (A i j : ℕ) : ZMod p :=
  (w : ZMod p) + (h : ZMod p) + (b : ZMod p) - A - i - j

private theorem nested_reflected_by_cost [NeZero p] {Z Y : Block K N}
    (hZ : StripRules Z p w) (hY : StripRules Y p w) (hN : N = 2 * p + w) (hw : w < p)
    {h b : ℤ} (leadZ : ReachBound Z p h) (leadY : ReachBound Y p b)
    {ε : K} (hε : AntidiagonalSign Y ε) (hsq : ε * ε = 1) {i j : ℕ} (hj : j ≤ N) (A : ℕ)
    (hr : (i : ℤ) + j - h - b + A ≤ N)
    (hfit : ∀ a ≤ A, ReachFits p w (b - (A - a : ℕ))) :
    coeffAt (action Y (X ^ i * action Z (X ^ j))) (i + j - h - b + A : ℤ) =
      ∑ a ∈ range (A + 1), costList Z p h a j *
        (ε * costList Y p b (A - a) (thirdPhase p w h b A i j)) := by
  rw [nested_by_cost hZ hY hN hw leadZ leadY hj A hr]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ A := Nat.lt_succ_iff.mp (mem_range.mp ha)
  let c : ℤ := (i : ℤ) + j - h + a
  have hphase :
      (w : ZMod p) + ((b - (A - a : ℕ) : ℤ) : ZMod p) - (c : ZMod p) =
        thirdPhase p w h b A i j := by
    simp only [thirdPhase, c, Int.cast_add, Int.cast_sub, Int.cast_natCast, Nat.cast_sub ha']
    abel
  have he := reach_reflection hY hN hε (hfit a ha').1 (hfit a ha').2 (c : ZMod p)
  rw [hphase] at he
  change costList Z p h a j * reach Y p (b - (A - a : ℕ)) (c : ZMod p) =
    costList Z p h a j * (ε * reach Y p (b - (A - a : ℕ)) (thirdPhase p w h b A i j))
  rw [he, ← mul_assoc ε ε, hsq, one_mul]

private theorem sum_reverse_cost (A : ℕ) (f : ℕ → ℕ → K) :
    (∑ a ∈ range (A + 1), f a (A - a)) = ∑ a ∈ range (A + 1), f (A - a) a := by
  rw [← Finset.sum_range_reflect (fun a ↦ f a (A - a)) (A + 1)]
  apply Finset.sum_congr rfl
  intro a ha
  have h : a ≤ A := Nat.lt_succ_iff.mp (mem_range.mp ha)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self h]

/-- The six multiplication-operator terms of the ordered expression on a pulse and a column.
The pulse `i` is the driver of the variation, while `j` is the tested column. -/
noncomputable def orderedResponse (Z Y : Block K N) (ε : K) (i j : ℕ) : K[X] :=
  action Z (X ^ i) * action Y (X ^ j) + action Y (X ^ i) * action Z (X ^ j) +
    ε • action Z (X ^ j * action Y (X ^ i)) - action Y (X ^ j * action Z (X ^ i)) -
    action Z (X ^ i * action Y (X ^ j)) - action Y (X ^ i * action Z (X ^ j))

/-- The phase expression of `eq:ordered`, with costs measured from both upper reaches. -/
def orderedContraction (F G : ℕ → ZMod p → K) (ε : K) (A : ℕ) (i j k : ZMod p) : K :=
  ∑ a ∈ range (A + 1),
    ((F a j - ε * F a k) * G (A - a) i +
      (F a i + F a k) * G (A - a) j - ε * (F a i + F a j) * G (A - a) k)

/-- Coefficient evaluation of `eq:ordered`. The manuscript's `T` is `b-A` and its `U_*` is
`b`, so the upper cost is `A=U_*-T`. The reflected reaches, and both physical input columns,
must fit; the output may be negative, in which case its padded coefficient is zero. -/
theorem ordered_coefficient [NeZero p] {Z Y : Block K N}
    (hZ : StripRules Z p w) (hY : StripRules Y p w) (hN : N = 2 * p + w) (hw : w < p)
    {h b : ℤ} (leadZ : ReachBound Z p h) (leadY : ReachBound Y p b)
    (hZneg : AntidiagonalSign Z (-1)) {ε : K} (hYsign : AntidiagonalSign Y ε)
    (hsq : ε * ε = 1) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (A : ℕ)
    (hr : (i : ℤ) + j - h - b + A ≤ N)
    (hfitZ : ∀ a ≤ A, ReachFits p w (h - a)) (hfitY : ∀ a ≤ A, ReachFits p w (b - a)) :
    coeffAt (orderedResponse Z Y ε i j) (i + j - h - b + A : ℤ) =
      orderedContraction (costList Z p h) (costList Y p b) ε A i j (thirdPhase p w h b A i j) := by
  let r : ℤ := (i : ℤ) + j - h - b + A
  let k := thirdPhase p w h b A i j
  let F := costList Z p h
  let G := costList Y p b
  have eProd (x y : ℕ) (hx : x ≤ N) (hy : y ≤ N) (hxy : x + y = i + j) :
      coeffAt (action Z (X ^ x) * action Y (X ^ y)) r =
        ∑ a ∈ range (A + 1), F a x * G (A - a) y := by
    have hh : (x : ℤ) + y = (i : ℤ) + j := by exact_mod_cast hxy
    have he := product_by_cost hZ hY hN hw leadZ leadY hx hy A (by omega)
    simpa only [F, G, r, hh] using he
  have eY (x y : ℕ) (hy : y ≤ N) (hxy : x + y = i + j) :
      coeffAt (action Y (X ^ x * action Z (X ^ y))) r =
        ∑ a ∈ range (A + 1), F a y * (ε * G (A - a) k) := by
    have hh : (x : ℤ) + y = (i : ℤ) + j := by exact_mod_cast hxy
    have hk : thirdPhase p w h b A x y = k := by
      have hz : (x : ZMod p) + (y : ZMod p) = (i : ZMod p) + (j : ZMod p) := by
        simpa only [Nat.cast_add] using congrArg (fun n : ℕ ↦ (n : ZMod p)) hxy
      dsimp only [thirdPhase, k]
      rw [← sub_add_eq_sub_sub, hz, sub_add_eq_sub_sub]
    have he := nested_reflected_by_cost hZ hY hN hw leadZ leadY hYsign hsq (i := x) hy A
      (by omega) (fun a _ ↦ hfitY (A - a) (Nat.sub_le ..))
    simpa only [r, F, G, hh, hk] using he
  have eZ (x y : ℕ) (hy : y ≤ N) (hxy : x + y = i + j) :
      coeffAt (action Z (X ^ x * action Y (X ^ y))) r =
        ∑ a ∈ range (A + 1), G (A - a) y * (-F a k) := by
    have hh : (x : ℤ) + y = (i : ℤ) + j := by exact_mod_cast hxy
    have hk : thirdPhase p w b h A x y = k := by
      have hz : (x : ZMod p) + (y : ZMod p) = (i : ZMod p) + (j : ZMod p) := by
        simpa only [Nat.cast_add] using congrArg (fun n : ℕ ↦ (n : ZMod p)) hxy
      dsimp only [thirdPhase, k]
      rw [← sub_add_eq_sub_sub, hz, sub_add_eq_sub_sub]
      abel
    have he := nested_reflected_by_cost hY hZ hN hw leadY leadZ hZneg (by ring) (i := x) hy A
      (by omega) (fun a _ ↦ hfitZ (A - a) (Nat.sub_le ..))
    rw [show (x : ℤ) + y - b - h + A = r by dsimp only [r]; omega, hk] at he
    refine he.trans ?_
    have hre := sum_reverse_cost A (fun a c ↦ G a y * (-F c k))
    simpa only [F, G, neg_one_mul] using hre
  change coeffAt (orderedResponse Z Y ε i j) r = orderedContraction F G ε A i j k
  simp only [orderedResponse, coeffAt_add, coeffAt_sub, coeffAt_smul]
  rw [eProd i j hi hj rfl, mul_comm (action Y (X ^ i)), eProd j i hj hi (add_comm ..),
    eZ j i hi (add_comm ..), eY j i hi (add_comm ..), eZ i j hj rfl, eY i j hj rfl]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, orderedContraction]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem orderedResponse_eq_mixed_sub (Z B : Block K N) (i j : ℕ) :
    orderedResponse Z B (-1) i j = mixedLeft Z B i j - mixedRight Z B i j := by
  simp only [orderedResponse, mixedLeft, mixedRight, map_add, neg_one_smul]
  ring

/-- `eq:mixed` annihilates the physical coefficients of the ordered response with `Y=B`. -/
theorem orderedResponse_coefficient_zero_of_mixedAt {Z B : Block K N} {i j : ℕ}
    (hm : MixedAt Z B i j) {r : ℤ} (hr : r ≤ N) : coeffAt (orderedResponse Z B (-1) i j) r = 0 := by
  rw [orderedResponse_eq_mixed_sub, coeffAt_sub]
  by_cases hr₀ : 0 ≤ r
  · simpa only [coeffAt, ite_eq_left hr₀] using sub_eq_zero.mpr (hm r.toNat (by omega))
  · rw [coeffAt, coeffAt, ite_eq_right hr₀, ite_eq_right hr₀, sub_self]

/-- The cyclic three-input expression of `eq:cyclic`. -/
def cyclicContraction (F G : ℕ → ZMod p → K) (A : ℕ) (i j k : ZMod p) : K :=
  ∑ a ∈ range (A + 1), (F a i * (G (A - a) j + G (A - a) k) +
    F a j * (G (A - a) k + G (A - a) i) + F a k * (G (A - a) i + G (A - a) j))

/-- The mixed identity yields the cyclic coefficient equation at all fitting reaches and
all physical input columns, including the padded negative-output case. -/
theorem cyclic_coefficient [NeZero p] {Z B : Block K N}
    (hZ : StripRules Z p w) (hB : StripRules B p w) (hN : N = 2 * p + w) (hw : w < p)
    {h b : ℤ} (leadZ : ReachBound Z p h) (leadB : ReachBound B p b)
    (hZneg : AntidiagonalSign Z (-1)) (hBneg : AntidiagonalSign B (-1))
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (A : ℕ)
    (hr : (i : ℤ) + j - h - b + A ≤ N)
    (hfitZ : ∀ a ≤ A, ReachFits p w (h - a)) (hfitB : ∀ a ≤ A, ReachFits p w (b - a))
    (mixed : MixedAt Z B i j) :
    cyclicContraction (costList Z p h) (costList B p b) A i j (thirdPhase p w h b A i j) = 0 := by
  have he := ordered_coefficient hZ hB hN hw leadZ leadB hZneg hBneg (by ring)
    hi hj A hr hfitZ hfitB
  rw [orderedResponse_coefficient_zero_of_mixedAt mixed hr] at he
  refine Eq.trans ?_ he.symm
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Polarization of the paired responses commutes with taking a physical coefficient.
This version requires equality of the paired responses only through `N`. -/
theorem mixedAt_of_paired_response {C C' D D' : K[X] →ₗ[K] K[X]} {Z B : Block K N}
    (hZ : C - D = action Z) (hB : C - D' = action B) (hSum : C + C' = D + D')
    (i j : ℕ)
    (hResponse : ∀ r : ℕ, r ≤ N →
      (compensatedResponse (K := K) (A := K[X]) C C' (X ^ i) (X ^ j) +
        compensatedResponse C' C (X ^ i) (X ^ j)).coeff r =
      (compensatedResponse D D' (X ^ i) (X ^ j) +
        compensatedResponse D' D (X ^ i) (X ^ j)).coeff r) :
    MixedAt Z B i j := by
  let P := C + C'
  have hC' : C' = P - C := (add_sub_cancel_left C C').symm
  have hD' : D' = P - D := by rw [show P = D + D' from hSum, add_sub_cancel_left]
  have he :
      mixedLeft Z B i j - mixedRight Z B i j =
        (compensatedResponse (K := K) (A := K[X]) C C' (X ^ i) (X ^ j) +
          compensatedResponse C' C (X ^ i) (X ^ j)) -
        (compensatedResponse D D' (X ^ i) (X ^ j) + compensatedResponse D' D (X ^ i) (X ^ j)) := by
    rw [mixedLeft, mixedRight, ← hZ, ← hB, hC', hD']
    simp only [compensatedResponse, LinearMap.sub_apply, mul_sub, sub_mul, map_sub, map_add]
    ring
  intro r hr
  have hh := congrArg (fun f : K[X] ↦ f.coeff r) he
  simp only [coeff_sub, hResponse r hr, sub_self] at hh
  exact sub_eq_zero.mp hh

/-- All pairs of first-period inputs fit the cost-zero cyclic identity. This is the exact
input `CostZeroCyclic` to the leading-separation producer. -/
theorem cost_zero_cyclic_of_mixedAt {L : Type*} [Field L] [NeZero p] {Z B : Block L N}
    (hZ : StripRules Z p w) (hB : StripRules B p w) (hN : N = 2 * p + w) (hw : w < p)
    {h b : ℕ} (hh : h < p) (hb : b < p)
    (leadZ : ReachBound Z p h) (leadB : ReachBound B p b)
    (hZneg : AntidiagonalSign Z (-1)) (hBneg : AntidiagonalSign B (-1))
    (mixed : ∀ i j, i < p → j < p → MixedAt Z B i j) :
    CostZeroCyclic (fun x ↦ reach Z p h x) (fun x ↦ reach B p b x)
      ((w : ZMod p) + h + b) := by
  intro i j
  have hi := i.val_lt
  have hj := j.val_lt
  have hfit (t : ℕ) (ht : t < p) (a : ℕ) (ha : a ≤ 0) : ReachFits p w (t - a : ℤ) := by
    refine ⟨?_, ?_⟩ <;> omega
  have he := cyclic_coefficient hZ hB hN hw leadZ leadB hZneg hBneg
    (i := i.val) (j := j.val) (by omega) (by omega) 0 (by omega)
    (hfit h hh) (hfit b hb)
    (mixed i.val j.val hi hj)
  simpa [cyclicContraction, costList, thirdPhase] using he

section MatrixTurns

private theorem entry_add (M P : Block K N) (r c : ℤ) :
    entry (M + P) r c = entry M r c + entry P r c := by
  by_cases hr : 0 ≤ r ∧ r ≤ N <;> by_cases hc : 0 ≤ c ∧ c ≤ N <;> simp [entry, hr, hc]

private theorem entry_sub (M P : Block K N) (r c : ℤ) :
    entry (M - P) r c = entry M r c - entry P r c := by
  by_cases hr : 0 ≤ r ∧ r ≤ N <;> by_cases hc : 0 ≤ c ∧ c ≤ N <;> simp [entry, hr, hc]

private theorem entry_smul (a : K) (M : Block K N) (r c : ℤ) :
    entry (a • M) r c = a * entry M r c := by
  by_cases hr : 0 ≤ r ∧ r ≤ N <;> by_cases hc : 0 ≤ c ∧ c ≤ N <;>
    simp [entry, hr, hc, smul_eq_mul]

/-- Adding physical matrices adds their polynomial lifts as linear maps. -/
theorem action_add (M P : Block K N) : action (M + P) = action M + action P := by
  apply LinearMap.ext
  intro f
  apply Polynomial.ext
  intro r
  have he : coeffAt (action (M + P) f) r = coeffAt ((action M + action P) f) r := by
    simp only [LinearMap.add_apply, coeffAt_add, coeffAt_action, entry_add, add_mul,
      Finset.sum_add_distrib]
  simpa only [coeffAt_nat] using he

/-- Subtracting physical matrices subtracts their polynomial lifts as linear maps. -/
theorem action_sub (M P : Block K N) : action (M - P) = action M - action P := by
  apply LinearMap.ext
  intro f
  apply Polynomial.ext
  intro r
  have he : coeffAt (action (M - P) f) r = coeffAt ((action M - action P) f) r := by
    simp only [LinearMap.sub_apply, coeffAt_sub, coeffAt_action, entry_sub, sub_mul,
      Finset.sum_sub_distrib]
  simpa only [coeffAt_nat] using he

/-- Antidiagonal transposition of a finite physical matrix. -/
def turn (M : Block K N) : Block K N := fun i j ↦ M j.rev i.rev

omit [CommRing K] in
private theorem turn_turn (M : Block K N) : turn (turn M) = M := by
  ext i j
  simp [turn]

private theorem turn_sub (M P : Block K N) : turn (M - P) = turn M - turn P := rfl

private theorem entry_turn (M : Block K N) {r c : ℤ} (hr : 0 ≤ r ∧ r ≤ N)
    (hc : 0 ≤ c ∧ c ≤ N) : entry (turn M) r c = entry M (N - c) (N - r) := by
  simp only [entry, dite_eq_left hr, dite_eq_left hc, turn,
    dite_eq_left (show 0 ≤ (N : ℤ) - c ∧ (N : ℤ) - c ≤ N by omega),
    dite_eq_left (show 0 ≤ (N : ℤ) - r ∧ (N : ℤ) - r ≤ N by omega)]
  congr 1 <;> apply Fin.ext <;> simp only [Fin.val_rev] <;> omega

private theorem antidiagonalSign_of_turn {M : Block K N} {a : K} (h : turn M = a • M) :
    AntidiagonalSign M a := by
  intro r c hr₀ hr hc₀ hc
  rw [← entry_turn M ⟨hr₀, hr⟩ ⟨hc₀, hc⟩, h, entry_smul]

/-- A common pair sum and actual antidiagonal turns give the negative parity of both
compensated differences `Z=C-D` and `B=C-D'`. -/
theorem paired_differences_sign {C C' D D' : Block K N}
    (hC : turn C = C') (hD : turn D = D') (hSum : C + C' = D + D') :
    AntidiagonalSign (C - D) (-1) ∧ AntidiagonalSign (C - D') (-1) := by
  have he : C' = D + D' - C := by rw [← hSum]; abel
  have hD' : turn D' = D := by rw [← hD, turn_turn]
  constructor <;> apply antidiagonalSign_of_turn <;> rw [turn_sub, hC, neg_one_smul]
  · rw [hD, he]
    abel
  · rw [hD', he]
    abel

/-- A scalar multiple of the neutral pair sum has positive reflection parity. -/
theorem paired_sum_sign (C : Block K N) (a : K) : AntidiagonalSign (a • (C + turn C)) 1 := by
  apply antidiagonalSign_of_turn
  ext i j
  simp [turn, add_comm, mul_add]

/-- The strip readout rules are inherited by linear combinations of the physical matrices. -/
theorem StripRules.sub {C D : Block K N} (hC : StripRules C p w) (hD : StripRules D p w) :
    StripRules (C - D) p w := by
  refine ⟨fun r c hr hp hc ↦ ?_, fun r c hr hw hcw hcp ↦ ?_⟩
  · rw [entry_sub, entry_sub, hC.backstep r c hr hp hc, hD.backstep r c hr hp hc]
  · rw [entry_sub, hC.headCut r c hr hw hcw hcp, hD.headCut r c hr hw hcw hcp, sub_self]

/-- A scalar multiple of a pair sum retains the strip readout rules. -/
theorem StripRules.smul_add {C D : Block K N} (hC : StripRules C p w) (hD : StripRules D p w)
    (a : K) : StripRules (a • (C + D)) p w := by
  refine ⟨fun r c hr hp hc ↦ ?_, fun r c hr hw hcw hcp ↦ ?_⟩
  · rw [entry_smul, entry_smul, entry_add, entry_add,
      hC.backstep r c hr hp hc, hD.backstep r c hr hp hc]
  · rw [entry_smul, entry_add, hC.headCut r c hr hw hcw hcp,
      hD.headCut r c hr hw hcw hcp, add_zero, mul_zero]

end MatrixTurns

/-- Polarization in the physical polynomial model, with the actions obtained
directly from the four input matrices. -/
theorem mixedAt_of_paired_matrix_response {C C' D D' : Block K N}
    (hSum : C + C' = D + D') (i j : ℕ)
    (hResponse : ∀ r : ℕ, r ≤ N →
      (compensatedResponse (K := K) (A := K[X]) (action C) (action C') (X ^ i) (X ^ j) +
        compensatedResponse (action C') (action C) (X ^ i) (X ^ j)).coeff r =
      (compensatedResponse (action D) (action D') (X ^ i) (X ^ j) +
        compensatedResponse (action D') (action D) (X ^ i) (X ^ j)).coeff r) :
    MixedAt (C - D) (C - D') i j := by
  refine mixedAt_of_paired_response (action_sub C D).symm (action_sub C D').symm ?_ i j hResponse
  rw [← action_add, ← action_add, hSum]

/-- The leading cyclic equation produced directly from four physical matrices. Only coefficients
of the paired responses through the physical horizon are used. -/
theorem cost_zero_cyclic_of_paired_matrix_response {L : Type*} [Field L] [NeZero p]
    {C C' D D' : Block L N} (hC : StripRules C p w) (hD : StripRules D p w)
    (hD' : StripRules D' p w) (hN : N = 2 * p + w) (hw : w < p)
    (hc : turn C = C') (hd : turn D = D') (hsum : C + C' = D + D')
    {h b : ℕ} (hh : h < p) (hb : b < p)
    (leadZ : ReachBound (C - D) p h) (leadB : ReachBound (C - D') p b)
    (hResponse : ∀ i j : ℕ, i < p → j < p → ∀ r : ℕ, r ≤ N →
      (compensatedResponse (K := L) (A := L[X]) (action C) (action C') (X ^ i) (X ^ j) +
        compensatedResponse (action C') (action C) (X ^ i) (X ^ j)).coeff r =
      (compensatedResponse (action D) (action D') (X ^ i) (X ^ j) +
        compensatedResponse (action D') (action D) (X ^ i) (X ^ j)).coeff r) :
    CostZeroCyclic (fun x ↦ reach (C - D) p h x) (fun x ↦ reach (C - D') p b x)
      ((w : ZMod p) + h + b) := by
  obtain ⟨hZ, hB⟩ := paired_differences_sign hc hd hsum
  exact cost_zero_cyclic_of_mixedAt (hC.sub hD) (hC.sub hD') hN hw hh hb leadZ leadB hZ hB
    (fun i j hi hj ↦ mixedAt_of_paired_matrix_response hsum i j (hResponse i j hi hj))

/-- The unturned motion difference at a monomial pulse, evaluated on a monomial column. -/
noncomputable def responseDifference (C C' D D' : K[X] →ₗ[K] K[X]) (i j : ℕ) : K[X] :=
  compensatedResponse (K := K) (A := K[X]) C C' (X ^ i) (X ^ j) -
    compensatedResponse D D' (X ^ i) (X ^ j)

/-- The physical coefficient of the unturned compensated motion difference equals the
coefficient of the midpoint response. The equality of paired motions is needed only at the
coefficient being read. -/
theorem midpoint_response_coefficient {L : Type*} [Field L] [CharZero L]
    {C C' D D' : L[X] →ₗ[L] L[X]} {Z S : Block L N}
    (hZ : C - D = action Z) (hCS : C + C' = action S + action S)
    (hDS : D + D' = action S + action S) (i j : ℕ) {r : ℤ} (hr : r ≤ N)
    (hpaired : ∀ n : ℕ, n ≤ N →
      (responseDifference C C' D D' i j + responseDifference C' C D' D i j).coeff n = 0) :
    coeffAt (responseDifference C C' D D' i j) r = coeffAt (orderedResponse Z S 1 i j) r := by
  by_cases hr₀ : 0 ≤ r
  swap
  · simp [coeffAt, hr₀]
  let M := responseDifference C C' D D' i j
  let P := responseDifference C' C D' D i j
  let O := orderedResponse Z S (1 : L) i j
  have hC' : C' = action S + action S - C := by rw [← hCS, add_sub_cancel_left]
  have hD' : D' = action S + action S - D := by rw [← hDS, add_sub_cancel_left]
  have hid : M - P = O + O := by
    dsimp only [M, P, O, responseDifference, orderedResponse]
    rw [← hZ, hC', hD']
    simp only [compensatedResponse, LinearMap.sub_apply, LinearMap.add_apply, one_smul,
      mul_sub, sub_mul, mul_add, add_mul, map_sub, map_add]
    ring
  have he := congrArg (fun f : L[X] ↦ f.coeff r.toNat) hid
  have hp := hpaired r.toNat (by omega)
  change (M + P).coeff r.toNat = 0 at hp
  simp only [coeff_sub, coeff_add] at he hp
  have hz : (2 : L) * (M.coeff r.toNat - O.coeff r.toNat) = 0 := by
    linear_combination he + hp
  simpa only [coeffAt, ite_eq_left hr₀, M, O] using
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left two_ne_zero)

private theorem product_coefficient_beyond_reach [NeZero p] {Z Y : Block K N}
    (hZ : StripRules Z p w) (hY : StripRules Y p w) (hN : N = 2 * p + w) (hw : w < p)
    {h b : ℤ} (leadZ : ReachBound Z p h) (leadY : ReachBound Y p b)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) {r : ℤ} (hr : r ≤ N)
    (hdepth : r < (i : ℤ) + j - h - b) :
    coeffAt (action Z (X ^ i) * action Y (X ^ j)) r = 0 := by
  by_cases hr₀ : 0 ≤ r
  · rw [phase_product_expansion hZ hY hN hw hi hj hr₀ hr]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : h < (i : ℤ) - u
    · have hz : phaseEntry Z p (u : ℤ) i = 0 := leadZ _ hu _
      rw [hz, zero_mul]
    · have hz : phaseEntry Y p (r - u) j = 0 := leadY _ (by omega) _
      rw [hz, mul_zero]
  · rw [coeffAt, ite_eq_right hr₀]

private theorem nested_coefficient_beyond_reach [NeZero p] {Z Y : Block K N}
    (hZ : StripRules Z p w) (hY : StripRules Y p w) (hN : N = 2 * p + w) (hw : w < p)
    {h b : ℤ} (leadZ : ReachBound Z p h) (leadY : ReachBound Y p b)
    {i j : ℕ} (hj : j ≤ N) {r : ℤ} (hr : r ≤ N) (hdepth : r < (i : ℤ) + j - h - b) :
    coeffAt (action Y (X ^ i * action Z (X ^ j))) r = 0 := by
  rw [coeffAt_action]
  apply Finset.sum_eq_zero
  intro l hl
  have hl' := mem_range.mp hl
  rw [← coeffAt_nat, coeffAt_monomial_mul, coeffAt_action_monomial Z hj,
    entry_eq_phase hY hN hw hr (by omega), entry_eq_phase hZ hN hw (by omega) (by omega)]
  by_cases hcol : h < (j : ℤ) - ((l : ℤ) - i)
  · have hz : phaseEntry Z p ((l : ℤ) - i) j = 0 := leadZ _ hcol _
    rw [hz, mul_zero]
  · have hz : phaseEntry Y p r l = 0 := leadY _ (by omega) _
    rw [hz, zero_mul]

/-- When the ordered lower reach `T` lies above the upper bound `b`, the cost range is empty
and the actual response has zero coefficient at that output. -/
theorem ordered_coefficient_empty [NeZero p] {Z Y : Block K N}
    (hZ : StripRules Z p w) (hY : StripRules Y p w) (hN : N = 2 * p + w) (hw : w < p)
    {h b T : ℤ} (leadZ : ReachBound Z p h) (leadY : ReachBound Y p b) (hT : b < T)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (ε : K) (hr : (i : ℤ) + j - h - T ≤ N) :
    coeffAt (orderedResponse Z Y ε i j) (i + j - h - T : ℤ) = 0 := by
  simp only [orderedResponse, coeffAt_add, coeffAt_sub, coeffAt_smul]
  rw [product_coefficient_beyond_reach hZ hY hN hw leadZ leadY hi hj hr (by omega),
    product_coefficient_beyond_reach hY hZ hN hw leadY leadZ hi hj hr (by omega),
    nested_coefficient_beyond_reach hY hZ hN hw leadY leadZ (i := j) hi hr (by omega),
    nested_coefficient_beyond_reach hZ hY hN hw leadZ leadY (i := j) hi hr (by omega),
    nested_coefficient_beyond_reach hY hZ hN hw leadY leadZ (i := i) hj hr (by omega),
    nested_coefficient_beyond_reach hZ hY hN hw leadZ leadY (i := i) hj hr (by omega)]
  simp

end ShiftContraction
end SkewRestorationTensor
