/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ClosedPath.lean (cited tensor)
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Closed paths of head blocks

The coefficient multiplication matrices, closed-path lemma, and boundary trace producers of
`shields-2026-skew-restoration-tensor.tex`, `sec:paths`.
-/

open Matrix Finset
open scoped BigOperators

namespace SkewRestorationTensor
namespace ClosedPath

variable {K : Type*} {w : ℕ}

/-- Coefficients up to degree `w` in the truncated polynomial algebra. -/
abbrev Coeff (K : Type*) (w : ℕ) := Fin (w + 1) → K

/-- Matrices on truncated coefficient vectors, with the output index first. -/
abbrev Block (K : Type*) (w : ℕ) := Matrix (Fin (w + 1)) (Fin (w + 1)) K

section Algebra

variable [CommRing K]

/-- Multiplication by `u` in the monomial basis of the truncated algebra. -/
def multiplication (u : Coeff K w) : Block K w :=
  fun i j ↦ if j ≤ i then u ⟨i.val - j.val, lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩ else 0

/-- The functional `ρ`, in coordinates: `weight i` is the degree `w-i` coefficient of `W°`. -/
def rho (weight u : Coeff K w) : K := weight ⬝ᵥ u

/-- With the reversed coefficient weights of `W`, `ρ u` is the coefficient of degree `w`
in the truncated product `W * u`. -/
theorem rho_eq_top_product (W u : Coeff K w) :
    rho (fun i ↦ W ⟨w - i.val, lt_of_le_of_lt (Nat.sub_le ..) (Nat.lt_succ_self w)⟩) u =
      (multiplication W *ᵥ u) (Fin.last w) := by
  simp only [rho, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  simp only [multiplication, ite_eq_left (Fin.le_last i), Fin.val_last]

/-- The scalar-output exception `Π₀ = e₀ ρ`. -/
def scalarOutput (weight : Coeff K w) : Block K w := vecMulVec (Pi.single 0 1) weight

/-- The local edge with sender `B`, receiver `C`, and first response `b` (`eq:edge`). -/
def edge (B C : Block K w) (u b : Coeff K w) : Block K w :=
  C * multiplication u * (1 - B) + multiplication b * B - C * multiplication b

/-- The low self error `S`, from `eq:self`. -/
def selfError (G X : Block K w) (u : Coeff K w) : Block K w :=
  X * multiplication u * G + G * multiplication u * X + (2 : K) • (X * multiplication u * X) +
    (X * multiplication (G *ᵥ u) - multiplication (G *ᵥ u) * X)

/-- The paired edge error `R`, from `eq:edge-error`, with sender `X` and receiver `Y`. -/
def edgeError (G J X Y : Block K w) (u : Coeff K w) : Block K w :=
  let D := multiplication ((G + (2 : K) • J) *ᵥ u)
  Y * multiplication u * G + G * multiplication u * X + (2 : K) • (Y * multiplication u * X) +
    Y * D - D * X + (G * multiplication (J *ᵥ u) - multiplication (J *ᵥ u) * G)

/-- The symmetric trace pairing used to measure changes on an edge. -/
def energy (u : Coeff K w) (X Y : Block K w) : K :=
  trace ((multiplication u * X) * (multiplication u * Y))

/-- The linear term in the traced edge identity. -/
def drift (G J : Block K w) (u : Coeff K w) (X : Block K w) : K :=
  trace ((multiplication u * multiplication ((G + (2 : K) • J) *ᵥ u)) * X)

private theorem multiplication_comm (u v : Coeff K w) :
    multiplication u * multiplication v = multiplication v * multiplication u := by
  ext i j
  classical
  let s := univ.filter (fun k : Fin (w + 1) ↦ j ≤ k ∧ k ≤ i)
  have mem (k : Fin (w + 1)) : k ∈ s ↔ j.val ≤ k.val ∧ k.val ≤ i.val := by
    simp only [s, mem_filter, mem_univ, true_and, Fin.le_def]
  have restrict (a b : Coeff K w) :
      (multiplication a * multiplication b) i j =
        ∑ k ∈ s, multiplication a i k * multiplication b k j := by
    rw [Matrix.mul_apply, show s = _ from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hj : j ≤ k
    · by_cases hi : k ≤ i <;> simp [hj, hi, multiplication]
    · simp [hj, multiplication]
  rw [restrict, restrict]
  let flip (k : Fin (w + 1)) (hk : k ∈ s) : Fin (w + 1) :=
    ⟨i.val + j.val - k.val, by have := (mem k).mp hk; omega⟩
  have flip_mem (k : Fin (w + 1)) (hk : k ∈ s) : flip k hk ∈ s := by
    have := (mem k).mp hk
    rw [mem]
    dsimp [flip]
    omega
  have flip_flip (k : Fin (w + 1)) (hk : k ∈ s) : flip (flip k hk) (flip_mem k hk) = k := by
    have := (mem k).mp hk
    apply Fin.ext
    dsimp [flip]
    omega
  refine Finset.sum_bij' flip flip flip_mem flip_mem flip_flip flip_flip ?_
  intro k hk
  have h := (mem k).mp hk
  have h' := (mem _).mp (flip_mem k hk)
  have h₁ : i.val - (flip k hk).val = k.val - j.val := by dsimp [flip]; omega
  have h₂ : (flip k hk).val - j.val = i.val - k.val := by dsimp [flip]; omega
  simp only [multiplication, Fin.le_def, ite_eq_left h.1, ite_eq_left h.2,
    ite_eq_left h'.1, ite_eq_left h'.2]
  have e₁ : (⟨i.val - (flip k hk).val, by omega⟩ : Fin (w + 1)) =
      ⟨k.val - j.val, by omega⟩ := Fin.ext h₁
  have e₂ : (⟨(flip k hk).val - j.val, by omega⟩ : Fin (w + 1)) =
      ⟨i.val - k.val, by omega⟩ := Fin.ext h₂
  rw [e₁, e₂, mul_comm]

/-- Multiplication against the scalar-output exception has trace `ρ u`. -/
theorem trace_mul_scalar_output (weight u : Coeff K w) :
    trace (multiplication u * scalarOutput weight) = rho weight u := by
  rw [scalarOutput, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, Matrix.mulVec_single_one]
  have h : (fun i ↦ multiplication u i 0) = u := by
    funext i
    simp [multiplication]
  rw [show (multiplication u).col 0 = u from h, rho, dotProduct_comm]

/-- An error supported on the rank-one line gives the traced equation for a driver in `ker ρ`. -/
theorem trace_eq_zero_of_scalar_output {weight u : Coeff K w} {A : Block K w}
    (hu : rho weight u = 0) (hA : ∃ a : K, A = a • scalarOutput weight) :
    trace (multiplication u * A) = 0 := by
  obtain ⟨a, rfl⟩ := hA
  rw [Matrix.mul_smul, trace_smul, trace_mul_scalar_output, hu, smul_zero]

private theorem trace_mul_right (u v : Coeff K w) (X : Block K w) :
    trace (multiplication u * (X * multiplication v)) =
      trace ((multiplication u * multiplication v) * X) := by
  rw [← Matrix.mul_assoc, trace_mul_cycle, multiplication_comm v u]

private theorem energy_comm (u : Coeff K w) (X Y : Block K w) : energy u X Y = energy u Y X :=
  trace_mul_comm ..

private theorem trace_self_error (G X : Block K w) (u : Coeff K w) :
    trace (multiplication u * selfError G X u) =
      2 * energy u X G + 2 * energy u X X := by
  calc
    _ = energy u X G + energy u G X + 2 * energy u X X := by
      simp only [selfError, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, trace_add, trace_sub,
        trace_smul, smul_eq_mul, trace_mul_right, energy, Matrix.mul_assoc, sub_self, add_zero]
    _ = _ := by rw [energy_comm u G X]; ring

private theorem trace_edge_error (G J X Y : Block K w) (u : Coeff K w) :
    trace (multiplication u * edgeError G J X Y u) =
      energy u Y G + energy u X G + 2 * energy u Y X + drift G J u Y - drift G J u X := by
  rw [← energy_comm u G X]
  simp only [edgeError, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, trace_add, trace_sub,
    trace_smul, smul_eq_mul, trace_mul_right, energy, drift, Matrix.mul_assoc, sub_self, add_zero]

private theorem multiplication_add (u v : Coeff K w) :
    multiplication (u + v) = multiplication u + multiplication v := by
  ext i j
  by_cases h : j ≤ i <;> simp [multiplication, h]

private theorem multiplication_sub (u v : Coeff K w) :
    multiplication (u - v) = multiplication u - multiplication v := by
  ext i j
  by_cases h : j ≤ i <;> simp [multiplication, h]

private theorem multiplication_smul (a : K) (u : Coeff K w) :
    multiplication (a • u) = a • multiplication u := by
  ext i j
  by_cases h : j ≤ i <;> simp [multiplication, h]

/-- The paired perturbed edge minus the paired reference edge is the negative of `R`. -/
theorem paired_edge_sub (P Q J X Y : Block K w) (u : Coeff K w) :
    (edge (P + X) (P + Y) u ((P + J) *ᵥ u) + edge (Q - X) (Q - Y) u ((Q - J) *ᵥ u)) -
      (edge P P u (P *ᵥ u) + edge Q Q u (Q *ᵥ u)) = -edgeError (P - Q) J X Y u := by
  simp only [edge, edgeError, Matrix.add_mulVec, Matrix.sub_mulVec, multiplication_add,
    multiplication_sub, two_smul]
  noncomm_ring

private theorem multiplication_const : multiplication (Pi.single 0 (1 : K)) = (1 : Block K w) := by
  ext i j
  simp only [multiplication, Matrix.one_apply, Pi.single_apply]
  by_cases hij : j ≤ i
  · rw [ite_eq_left hij]
    have hzero : (⟨i.val - j.val, lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩ : Fin (w + 1)) = 0
        ↔ i = j := by
      simp only [Fin.ext_iff, Fin.val_zero]
      have : j.val ≤ i.val := hij
      omega
    simp only [hzero]
  · rw [ite_eq_right hij, ite_eq_right (fun h : i = j => hij h.ge)]

/-- A scalar term in the first response cancels from a self comparison. -/
theorem self_edge_add_scalar (P : Block K w) (u b : Coeff K w) (a : K) :
    edge P P u (b + a • Pi.single 0 1) = edge P P u b := by
  simp only [edge, multiplication_add, multiplication_smul, multiplication_const, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  abel

/-- Equal sender and receiver with zero response discrepancy give the negative of `S`. -/
theorem paired_self_sub (P Q X : Block K w) (u : Coeff K w) :
    (edge (P + X) (P + X) u (P *ᵥ u) + edge (Q - X) (Q - X) u (Q *ᵥ u)) -
      (edge P P u (P *ᵥ u) + edge Q Q u (Q *ᵥ u)) = -selfError (P - Q) X u := by
  have hzero : multiplication (0 : Coeff K w) = 0 := by
    ext i j
    simp [multiplication]
  simpa only [add_zero, sub_zero, edgeError, selfError, smul_zero, Matrix.zero_mulVec, hzero,
    Matrix.mul_zero, Matrix.zero_mul, ← add_sub_assoc] using paired_edge_sub P Q 0 X X u

/-- Actual paired self observations give the self error in the cell run even when the two
response discrepancies are different scalar multiples of the constant vector. -/
theorem self_error_of_paired_observation {P Q X : Block K w} {u : Coeff K w} {a b : K}
    (h : edge (P + X) (P + X) u (P *ᵥ u + a • Pi.single 0 1) +
      edge (Q - X) (Q - X) u (Q *ᵥ u + b • Pi.single 0 1) =
        edge P P u (P *ᵥ u) + edge Q Q u (Q *ᵥ u)) :
    selfError (P - Q) X u = 0 := by
  rw [self_edge_add_scalar, self_edge_add_scalar] at h
  have he := paired_self_sub P Q X u
  rw [h, sub_self] at he
  exact neg_eq_zero.mp he.symm

private theorem multiplication_monomial_apply (d i j : Fin (w + 1)) :
    multiplication (Pi.single d (1 : K)) i j = if j.val + d.val = i.val then 1 else 0 := by
  by_cases h : j ≤ i
  · have hd : (⟨i.val - j.val, by omega⟩ : Fin (w + 1)) = d ↔ j.val + d.val = i.val := by
      constructor
      · intro he
        have he' := congrArg Fin.val he
        change i.val - j.val = d.val at he'
        omega
      · intro he
        apply Fin.ext
        change i.val - j.val = d.val
        omega
    simp only [multiplication, ite_eq_left h, Pi.single_apply, hd]
  · have hne : j.val + d.val ≠ i.val := by omega
    simp [multiplication, h, hne]

private theorem multiplication_monomial_mul_apply (d : Fin (w + 1)) (A : Block K w)
    (i j : Fin (w + 1)) :
    (multiplication (Pi.single d (1 : K)) * A) i j =
      if d ≤ i then A ⟨i.val - d.val, lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩ j else 0 := by
  simp only [Matrix.mul_apply, multiplication_monomial_apply]
  by_cases hd : d ≤ i
  · let k : Fin (w + 1) := ⟨i.val - d.val, by omega⟩
    rw [ite_eq_left hd, Finset.sum_eq_single k]
    · have hk : k.val + d.val = i.val := by dsimp [k]; omega
      rw [ite_eq_left hk, one_mul]
    · intro l _ hl
      have hl' : l.val ≠ k.val := fun h ↦ hl (Fin.ext h)
      have hne : l.val + d.val ≠ i.val := by dsimp [k] at hl'; omega
      simp [hne]
    · simp
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro k _
    have hne : k.val + d.val ≠ i.val := by omega
    simp [hne]

private theorem trace_square_lower (A : Block K w) (h : ∀ r c, r < c → A r c = 0) :
    trace (A * A) = ∑ r, (A r r) ^ 2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, pow_two]
  apply Finset.sum_congr rfl
  intro r _
  refine Finset.sum_eq_single r (fun c _ hc ↦ ?_) (by simp)
  rcases lt_or_gt_of_ne hc with hc | hc
  · rw [h c r hc, mul_zero]
  · rw [h r c hc, zero_mul]

end Algebra

section FormallyReal

variable [Field K] [IsFormallyReal K]

private theorem two_ne_zero : (2 : K) ≠ 0 := by
  intro hzero
  have hone : IsSumSq (1 : K) := IsSumSq.one
  exact one_ne_zero (IsFormallyReal.eq_zero_of_add_left hone hone (by rwa [one_add_one_eq_two]))

private theorem self_energy {weight u : Coeff K w} {G X : Block K w}
    (hu : rho weight u = 0) (hself : ∃ a : K, selfError G X u = a • scalarOutput weight) :
    energy u X G = -energy u X X := by
  have h := trace_self_error G X u
  rw [trace_eq_zero_of_scalar_output hu hself] at h
  have hcancel : (2 : K) * (energy u X G + energy u X X) = 0 := by
    linear_combination -h
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hcancel).resolve_left two_ne_zero)

/-- The energy identity `eq:energy` from the scalar-output self errors and the single
traced edge `eq:edge-trace`, not an untraced vanishing condition. -/
theorem edge_energy {weight u : Coeff K w} {G J X Y : Block K w}
    (hu : rho weight u = 0)
    (hX : ∃ a : K, selfError G X u = a • scalarOutput weight)
    (hY : ∃ a : K, selfError G Y u = a • scalarOutput weight)
    (htrace : trace (multiplication u * edgeError G J X Y u) = 0) :
    energy u (Y - X) (Y - X) = drift G J u (Y - X) := by
  rw [trace_edge_error, self_energy hu hX, self_energy hu hY] at htrace
  simp only [energy, drift, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
  change (energy u Y Y - energy u X Y) - (energy u Y X - energy u X X) =
    drift G J u Y - drift G J u X
  rw [energy_comm u X Y]
  linear_combination -htrace

/-- Over a path with zero endpoints, the quadratic energies of its successive changes sum to
zero for every driver in `ker ρ`. -/
theorem path_energy {n : ℕ} {weight u : Coeff K w} {G J : Block K w}
    (X : Fin (n + 1) → Block K w) (hfirst : X 0 = 0) (hlast : X (Fin.last n) = 0)
    (hu : rho weight u = 0)
    (hself : ∀ i, ∃ a : K, selfError G (X i) u = a • scalarOutput weight)
    (htrace : ∀ i : Fin n,
      trace (multiplication u * edgeError G J (X i.castSucc) (X i.succ) u) = 0) :
    ∑ i : Fin n, energy u (X i.succ - X i.castSucc) (X i.succ - X i.castSucc) = 0 := by
  let f (i : Fin (n + 1)) := drift G J u (X i)
  calc
    _ = ∑ i : Fin n, (f i.succ - f i.castSucc) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [edge_energy hu (hself i.castSucc) (hself i.succ) (htrace i)]
      simp only [f, drift, Matrix.mul_sub, trace_sub]
    _ = 0 := ?_
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  have h₀ : f 0 = 0 := by simp [f, drift, hfirst]
  have h₁ : f (Fin.last n) = 0 := by simp [f, drift, hlast]
  linear_combination h - h₀ + h₁

private theorem each_zero_of_sum_zero {ι : Type*} [Fintype ι] (f : ι → K)
    (hf : ∀ i, IsSumSq (f i)) (hs : ∑ i, f i = 0) (i : ι) : f i = 0 := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hs
  exact IsFormallyReal.eq_zero_of_add_left (IsSumSq.sum (fun j _ ↦ hf j)) (hf i) hs

/-- Closed-path lemma `lem:path`. The endpoints are zero, and only the corner `(0,w)` is
excluded a priori. Every diagonal and upper entry is then zero. -/
theorem closed_path {n : ℕ} {weight : Coeff K w} {G J : Block K w}
    (X : Fin (n + 1) → Block K w) (hfirst : X 0 = 0) (hlast : X (Fin.last n) = 0)
    (hnormal : weight (Fin.last w) = 1) (hcorner : ∀ i, X i 0 (Fin.last w) = 0)
    (hself : ∀ i u, ∃ a : K, selfError G (X i) u = a • scalarOutput weight)
    (htrace : ∀ (i : Fin n) u, rho weight u = 0 →
       trace (multiplication u * edgeError G J (X i.castSucc) (X i.succ) u) = 0) :
    ∀ i r c, r ≤ c → X i r c = 0 := by
  classical
  let Δ (i : Fin n) : Block K w := X i.succ - X i.castSucc
  let s := univ.filter (fun d : Fin (w + 1) ↦
    ∃ (i : Fin n) (r c : Fin (w + 1)), c.val = r.val + d.val ∧ Δ i r c ≠ 0)
  have mem (d : Fin (w + 1)) : d ∈ s ↔
      ∃ (i : Fin n) (r c : Fin (w + 1)), c.val = r.val + d.val ∧ Δ i r c ≠ 0 := by
    simp [s]
  have hempty : ¬ s.Nonempty := by
    intro hs
    let d := s.max' hs
    have hd := (mem d).mp (Finset.max'_mem s hs)
    have hmax (i : Fin n) (r c : Fin (w + 1)) (hrc : r.val + d.val < c.val) : Δ i r c = 0 := by
      by_contra hne
      let e : Fin (w + 1) := ⟨c.val - r.val, by omega⟩
      have he : e ∈ s := (mem e).mpr ⟨i, r, c, by dsimp [e]; omega, hne⟩
      have hle : e.val ≤ d.val := Finset.le_max' s e he
      dsimp [e] at hle
      omega
    let ed : Coeff K w := Pi.single d 1
    let ew : Coeff K w := Pi.single (Fin.last w) 1
    let u := ed - rho weight ed • ew
    have hu : rho weight u = 0 := by
      simp only [u, rho, dotProduct_sub, dotProduct_smul, ew, dotProduct_single_one, hnormal,
        smul_eq_mul, mul_one, sub_self]
    let A (i : Fin n) := multiplication u * Δ i
    have hshift (i : Fin n) (r c : Fin (w + 1)) (hrc : r ≤ c) :
        A i r c = (multiplication ed * Δ i) r c := by
      have hw : (multiplication ew * Δ i) r c = 0 := by
        simp only [ew, multiplication_monomial_mul_apply]
        split
        · rename_i hr
          have hr' : w ≤ r.val := by simpa only [Fin.le_def, Fin.val_last] using hr
          have hrow : r = Fin.last w := Fin.ext (by rw [Fin.val_last]; omega)
          have hcol : c = Fin.last w := Fin.ext (by rw [Fin.val_last]; omega)
          subst r
          subst c
          have hzero : (⟨(Fin.last w).val - (Fin.last w).val, by omega⟩ : Fin (w + 1)) = 0 :=
            Fin.ext (by simp)
          simp only [hzero, Δ, Matrix.sub_apply, hcorner, sub_self]
        · rfl
      simp only [A, u, multiplication_sub, multiplication_smul, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.sub_apply, Matrix.smul_apply, hw, smul_zero, sub_zero]
    have htri (i : Fin n) (r c : Fin (w + 1)) (hrc : r < c) : A i r c = 0 := by
      simp only [hshift i r c hrc.le, ed, multiplication_monomial_mul_apply]
      split
      · exact hmax i _ c (by dsimp; omega)
      · rfl
    have hsum : ∑ i : Fin n, ∑ r : Fin (w + 1), (A i r r) ^ 2 = 0 := by
      have h := path_energy X hfirst hlast hu (fun i ↦ hself i u) (fun i ↦ htrace i u hu)
      change ∑ i : Fin n, trace (A i * A i) = 0 at h
      calc
        _ = ∑ i : Fin n, trace (A i * A i) :=
          Finset.sum_congr rfl (fun i _ ↦ (trace_square_lower (A i) (htri i)).symm)
        _ = 0 := h
    obtain ⟨i, r, c, hc, hne⟩ := hd
    have hrow : ∑ k : Fin (w + 1), (A i k k) ^ 2 = 0 :=
      each_zero_of_sum_zero _ (fun j ↦ IsSumSq.sum_sq univ (fun k ↦ A j k k)) hsum i
    have hdiag : A i c c = 0 := by
      have hsq := each_zero_of_sum_zero _
        (fun k ↦ by simpa only [pow_two] using IsSumSq.mul_self (A i k k)) hrow c
      exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hsq
    have hdc : d ≤ c := by omega
    simp only [hshift i c c le_rfl, ed, multiplication_monomial_mul_apply, ite_eq_left hdc] at hdiag
    have hrc : (⟨c.val - d.val, by omega⟩ : Fin (w + 1)) = r := by
      apply Fin.ext
      change c.val - d.val = r.val
      omega
    exact hne (by simpa only [hrc] using hdiag)
  intro i r c hrc
  induction i using Fin.induction with
  | zero => simp [hfirst]
  | succ i hi =>
    have hchange : Δ i r c = 0 := by
      by_contra hne
      let e : Fin (w + 1) := ⟨c.val - r.val, by omega⟩
      exact hempty ⟨e, (mem e).mpr ⟨i, r, c, by dsimp [e]; omega, hne⟩⟩
    exact (sub_eq_zero.mp hchange).trans hi

end FormallyReal

private theorem multiplication_two (u : Coeff ℚ 1) :
    multiplication u = !![u 0, 0; u 1, u 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The two-dimensional example in `sec:paths`: both edge errors have zero positive output,
but the entrance trace at the constant driver is `-2`. The exit itself is zero for all drivers. -/
theorem projected_entrance_counterexample :
    ∃ (weight : Coeff ℚ 1) (G X : Block ℚ 1),
      weight 1 = 1 ∧ X 0 1 = 0 ∧ X 0 0 ≠ 0 ∧
      (∀ u, rho weight u = u 1 ∧ selfError G X u = 0 ∧
        edgeError G 0 0 X u = !![-2 * u 0, 0; 0, 0] ∧ edgeError G 0 X 0 u = 0) ∧
      trace (multiplication (Pi.single 0 1) * edgeError G 0 0 X (Pi.single 0 1)) = -2 := by
  let weight : Coeff ℚ 1 := Pi.single 1 1
  let G : Block ℚ 1 := !![1, 0; 0, -1]
  let X : Block ℚ 1 := !![-1, 0; 0, 0]
  have hs (u : Coeff ℚ 1) : selfError G X u = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, X, selfError, multiplication_two, dotProduct, Fin.sum_univ_two]
    all_goals ring
  have he (u : Coeff ℚ 1) : edgeError G 0 0 X u = !![-2 * u 0, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, X, edgeError, multiplication_two, dotProduct, Fin.sum_univ_two]
    all_goals ring
  have hx (u : Coeff ℚ 1) : edgeError G 0 X 0 u = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, X, edgeError, multiplication_two, dotProduct, Fin.sum_univ_two]
  refine ⟨weight, G, X, by simp [weight], by simp [X], by simp [X], fun u ↦
    ⟨single_one_dotProduct .., hs u, he u, hx u⟩, ?_⟩
  rw [he, multiplication_two, trace_fin_two]
  norm_num [Pi.single_apply]

section BoundaryAlgebra

variable [CommRing K]

private theorem multiplication_mulVec_const (u : Coeff K w) :
    multiplication u *ᵥ Pi.single 0 1 = u := by
  rw [Matrix.mulVec_single_one]
  funext i
  simp [multiplication, Matrix.col]

private theorem multiplication_apply_comm (u v : Coeff K w) :
    multiplication u *ᵥ v = multiplication v *ᵥ u := by
  simpa only [← Matrix.mulVec_mulVec, multiplication_mulVec_const] using
    congrArg (fun M : Block K w ↦ M *ᵥ Pi.single 0 1) (multiplication_comm u v)

private theorem multiplication_product (u v : Coeff K w) :
    multiplication (multiplication u *ᵥ v) = multiplication u * multiplication v := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let b : Coeff K w := Pi.single j 1
  change multiplication (multiplication u *ᵥ v) *ᵥ b = (multiplication u * multiplication v) *ᵥ b
  rw [multiplication_apply_comm (multiplication u *ᵥ v) b, Matrix.mulVec_mulVec,
    multiplication_comm b u, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    multiplication_apply_comm b v]

private theorem multiplication_zero : multiplication (0 : Coeff K w) = 0 := by
  ext i j
  simp [multiplication]

private theorem edgeError_zero_response (G X Y : Block K w) (u : Coeff K w) :
    edgeError G 0 X Y u =
      Y * multiplication u * G + G * multiplication u * X + (2 : K) • (Y * multiplication u * X) +
        Y * multiplication (G *ᵥ u) - multiplication (G *ᵥ u) * X := by
  simp only [edgeError, smul_zero, add_zero, Matrix.zero_mulVec, multiplication_zero,
    Matrix.mul_zero, Matrix.zero_mul, sub_zero]

/-- At the entrance, interchanging the sender input and driver turns the edge into a self error. -/
theorem entrance_apply (G J : Block K w) (u x : Coeff K w) :
    edgeError G J 0 J u *ᵥ x = selfError G J x *ᵥ u := by
  have hD := multiplication_apply_comm ((G + (2 : K) • J) *ᵥ u) x
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec] at hD
  simp only [edgeError, selfError, Matrix.mul_zero, add_zero, sub_zero, smul_zero,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    multiplication_apply_comm u (G *ᵥ x), hD,
    multiplication_apply_comm (J *ᵥ u) x, multiplication_apply_comm (J *ᵥ u) (G *ᵥ x)]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
  abel

/-- The matrix of the exit error as a function of the driver, with the sender column `x` fixed. -/
def exitDriver (G J Y : Block K w) (x : Coeff K w) : Block K w :=
  G * multiplication (Y *ᵥ x) - multiplication (Y *ᵥ x) * (G + (2 : K) • J) +
    G * multiplication x * J - multiplication (G *ᵥ x) * J

/-- The exit error is linear in the driver, with matrix `exitDriver`. -/
theorem exit_apply (G J Y : Block K w) (u x : Coeff K w) :
    edgeError G J Y 0 u *ᵥ x = exitDriver G J Y x *ᵥ u := by
  have hD := multiplication_apply_comm ((G + (2 : K) • J) *ᵥ u) (Y *ᵥ x)
  rw [Matrix.add_mulVec] at hD
  simp only [edgeError, exitDriver, Matrix.zero_mul, zero_add, add_zero, smul_zero,
    Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    multiplication_apply_comm u (Y *ᵥ x), hD, multiplication_apply_comm (J *ᵥ u) x,
    multiplication_apply_comm (J *ᵥ u) (G *ᵥ x)]
  abel

/-- The Gram matrix of `(x,y) = ρ(xy)` in the monomial basis. -/
def gram (weight : Coeff K w) : Block K w :=
  fun i j ↦ if h : i.val + j.val < w + 1 then weight ⟨i.val + j.val, h⟩ else 0

/-- The Frobenius pairing of two truncated coefficient vectors. -/
def frobenius (weight x y : Coeff K w) : K := x ⬝ᵥ (gram weight *ᵥ y)

private theorem gram_row (weight : Coeff K w) (i : Fin (w + 1)) :
    (fun j ↦ gram weight i j) = weight ᵥ* multiplication (Pi.single i 1) := by
  funext j
  simp only [gram, Matrix.vecMul, dotProduct, multiplication_monomial_apply]
  by_cases h : i.val + j.val < w + 1
  · let k : Fin (w + 1) := ⟨i.val + j.val, h⟩
    rw [dite_eq_left h, Finset.sum_eq_single k]
    · have hk : j.val + i.val = k.val := Nat.add_comm ..
      simp [hk, k]
    · intro l _ hl
      have hl' : l.val ≠ k.val := fun hh ↦ hl (Fin.ext hh)
      have hne : j.val + i.val ≠ l.val := by dsimp [k] at hl'; omega
      simp [hne]
    · simp
  · rw [dite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hne : j.val + i.val ≠ k.val := by omega
    simp [hne]

private theorem gram_mulVec_apply (weight y : Coeff K w) (i : Fin (w + 1)) :
    (gram weight *ᵥ y) i = rho weight (multiplication (Pi.single i 1) *ᵥ y) := by
  rw [rho, dotProduct_mulVec, ← gram_row]
  rfl

/-- The Gram pairing is exactly the functional applied to the truncated product. -/
theorem frobenius_eq_rho (weight x y : Coeff K w) :
    frobenius weight x y = rho weight (multiplication x *ᵥ y) := by
  rw [frobenius, dotProduct_comm x, multiplication_apply_comm x y, rho, dotProduct_mulVec]
  congr 1
  funext i
  rw [gram_mulVec_apply, multiplication_apply_comm (Pi.single i 1) y, rho, dotProduct_mulVec,
    dotProduct_single_one]

/-- The Frobenius pairing is symmetric. -/
theorem frobenius_comm (weight x y : Coeff K w) : frobenius weight x y = frobenius weight y x := by
  rw [frobenius_eq_rho, frobenius_eq_rho, multiplication_apply_comm x y]

private theorem gram_transpose (weight : Coeff K w) : (gram weight)ᵀ = gram weight := by
  ext i j
  simp [gram, Nat.add_comm]

private theorem gram_const (weight : Coeff K w) : gram weight *ᵥ Pi.single 0 1 = weight := by
  rw [Matrix.mulVec_single_one]
  funext i
  simp [Matrix.col, gram, i.isLt]

private theorem gram_det_unit {weight : Coeff K w} (hw : weight (Fin.last w) = 1) :
    IsUnit (gram weight).det := by
  let T := (gram weight).submatrix (Fin.revPerm : Equiv.Perm (Fin (w + 1))) id
  have htri : T.IsLowerTriangular := by
    intro i j hij
    have h : ¬ i.rev.val + j.val < w + 1 := by
      have hi := i.isLt
      have hij' : i.val < j.val := hij
      simp only [Fin.val_rev]
      omega
    simp only [T, submatrix_apply, Fin.revPerm_apply, id_eq, gram, dite_eq_right h]
  have hdiag (i : Fin (w + 1)) : T i i = 1 := by
    have hi : i.rev.val + i.val = w := by simp only [Fin.val_rev]; omega
    have h : i.rev.val + i.val < w + 1 := by omega
    have he : (⟨i.rev.val + i.val, h⟩ : Fin (w + 1)) = Fin.last w := Fin.ext hi
    simp only [T, submatrix_apply, Fin.revPerm_apply, id_eq, gram, dite_eq_left h, he, hw]
  have hT : T.det = 1 := by rw [Matrix.det_of_isLowerTriangular T htri]; simp [hdiag]
  rw [show T.det = _ from Matrix.det_permute Fin.revPerm (gram weight)] at hT
  exact IsUnit.of_mul_eq_one _ ((mul_comm ..).trans hT)

private theorem matrix_eq_of_dot (A B : Block K w)
    (h : ∀ x y : Coeff K w, x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (B *ᵥ y)) : A = B := by
  apply Matrix.ext_of_mulVec_single
  intro j
  funext i
  simpa only [single_one_dotProduct] using h (Pi.single i 1) (Pi.single j 1)

private theorem gram_mul_multiplication (weight u : Coeff K w) :
    gram weight * multiplication u = (multiplication u)ᵀ * gram weight := by
  apply matrix_eq_of_dot
  intro x y
  simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  rw [dotProduct_comm (gram weight *ᵥ y)]
  change frobenius weight x (multiplication u *ᵥ y) = frobenius weight (multiplication u *ᵥ x) y
  rw [frobenius_eq_rho, frobenius_eq_rho, Matrix.mulVec_mulVec, multiplication_product,
    multiplication_comm x u]

/-- The adjoint for the Frobenius pairing, represented by conjugating the transpose by `gram`. -/
noncomputable def adjoint (weight : Coeff K w) (A : Block K w) : Block K w :=
  (gram weight)⁻¹ * (Aᵀ * gram weight)

private theorem gram_adjoint {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    (A : Block K w) : gram weight * adjoint weight A = Aᵀ * gram weight :=
  Matrix.mul_nonsing_inv_cancel_left _ _ (gram_det_unit hw)

private theorem adjoint_unique {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    {A B : Block K w} (hB : gram weight * B = Aᵀ * gram weight) : adjoint weight A = B := by
  rw [adjoint, ← hB, Matrix.nonsing_inv_mul_cancel_left _ _ (gram_det_unit hw)]

/-- The coordinate adjoint transposes operators for exactly the manuscript's pairing. -/
theorem frobenius_adjoint {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    (A : Block K w) (x y : Coeff K w) :
    frobenius weight (A *ᵥ x) y = frobenius weight x (adjoint weight A *ᵥ y) := by
  rw [frobenius, frobenius, Matrix.mulVec_mulVec, gram_adjoint hw, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec, dotProduct_comm (gram weight *ᵥ y)]

private theorem frobenius_nondegenerate {weight x : Coeff K w} (hw : weight (Fin.last w) = 1)
    (hx : ∀ y, frobenius weight y x = 0) : x = 0 := by
  have h : gram weight *ᵥ x = 0 := by
    funext i
    simpa only [frobenius, single_one_dotProduct, Pi.zero_apply] using hx (Pi.single i 1)
  have hh := congrArg (fun y ↦ (gram weight)⁻¹ *ᵥ y) h
  simpa only [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (gram_det_unit hw),
    Matrix.one_mulVec] using hh

private theorem adjoint_add (weight : Coeff K w) (A B : Block K w) :
    adjoint weight (A + B) = adjoint weight A + adjoint weight B := by
  simp [adjoint, Matrix.add_mul, Matrix.mul_add]

/-- Frobenius adjunction commutes with subtraction. -/
theorem adjoint_sub (weight : Coeff K w) (A B : Block K w) :
    adjoint weight (A - B) = adjoint weight A - adjoint weight B := by
  simp [adjoint, Matrix.sub_mul, Matrix.mul_sub]

private theorem adjoint_neg (weight : Coeff K w) (A : Block K w) :
    adjoint weight (-A) = -adjoint weight A := by simp [adjoint]

private theorem adjoint_smul (weight : Coeff K w) (a : K) (A : Block K w) :
    adjoint weight (a • A) = a • adjoint weight A := by
  simp [adjoint]

private theorem adjoint_mul {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    (A B : Block K w) : adjoint weight (A * B) = adjoint weight B * adjoint weight A := by
  apply adjoint_unique hw
  rw [← Matrix.mul_assoc, gram_adjoint hw, Matrix.mul_assoc, gram_adjoint hw, Matrix.transpose_mul,
    Matrix.mul_assoc]

/-- Taking the Frobenius adjoint twice recovers the matrix. -/
theorem adjoint_adjoint {weight : Coeff K w} (hw : weight (Fin.last w) = 1) (A : Block K w) :
    adjoint weight (adjoint weight A) = A := by
  apply adjoint_unique hw
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, gram_transpose] using
    (congrArg Matrix.transpose (gram_adjoint hw A)).symm

/-- Multiplication in the coefficient algebra is self-adjoint. -/
theorem adjoint_multiplication {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    (u : Coeff K w) : adjoint weight (multiplication u) = multiplication u :=
  adjoint_unique hw (gram_mul_multiplication weight u)

private theorem adjoint_scalar_output {weight : Coeff K w} (hw : weight (Fin.last w) = 1) :
    adjoint weight (scalarOutput weight) = scalarOutput weight := by
  apply adjoint_unique hw
  simp only [scalarOutput, Matrix.mul_vecMulVec, gram_const, Matrix.transpose_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, gram_transpose]

/-- The reflection identity `eq:reflection` at zero response discrepancy. -/
theorem reflected_edge {weight : Coeff K w} (hw : weight (Fin.last w) = 1) {G : Block K w}
    (hG : adjoint weight G = -G) (X Y : Block K w) (u : Coeff K w) :
    adjoint weight (edgeError G 0 X Y u) =
      edgeError G 0 (-adjoint weight Y) (-adjoint weight X) u := by
  simp only [edgeError_zero_response, adjoint_add, adjoint_sub, adjoint_mul hw,
    adjoint_multiplication hw, hG, two_smul]
  noncomm_ring

private theorem scalarOutput_apply (weight u : Coeff K w) :
    scalarOutput weight *ᵥ u = rho weight u • (Pi.single 0 1 : Coeff K w) := by
  rw [scalarOutput, Matrix.vecMulVec_mulVec, op_smul_eq_smul, rho]

/-- The operator is zero after quotienting its output by the constant line. -/
def HasScalarImage (A : Block K w) : Prop :=
  ∀ x, ∃ a : K, A *ᵥ x = a • (Pi.single 0 1 : Coeff K w)

/-- A projected zero can equivalently be read entrywise on the positive rows. -/
theorem hasScalarImage_iff (A : Block K w) :
    HasScalarImage A ↔ ∀ i j, i ≠ 0 → A i j = 0 := by
  constructor
  · intro h i j hi
    obtain ⟨a, ha⟩ := h (Pi.single j 1)
    simpa [Matrix.mulVec_single_one, Matrix.col, Pi.single_apply, hi] using congrFun ha i
  · intro h x
    refine ⟨(A *ᵥ x) 0, ?_⟩
    funext i
    by_cases hi : i = 0
    · subst i
      simp
    · simp [Matrix.mulVec, dotProduct, h i _ hi, hi]

private theorem frobenius_const_right (weight x : Coeff K w) :
    frobenius weight x (Pi.single 0 1) = rho weight x := by
  rw [frobenius, gram_const, rho, dotProduct_comm]

private theorem frobenius_smul_right (weight x y : Coeff K w) (a : K) :
    frobenius weight x (a • y) = a * frobenius weight x y := by
  simp only [frobenius, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private theorem rho_sub_top {weight : Coeff K w} (hw : weight (Fin.last w) = 1) (u : Coeff K w) :
    rho weight (u - rho weight u • Pi.single (Fin.last w) 1) = 0 := by
  simp only [rho, dotProduct_sub, dotProduct_smul, dotProduct_single_one, hw, smul_eq_mul,
    mul_one, sub_self]

private theorem matrix_eq_on_ker_top {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    {A B : Block K w} (hker : ∀ u, rho weight u = 0 → A *ᵥ u = B *ᵥ u)
    (htop : A *ᵥ Pi.single (Fin.last w) 1 = B *ᵥ Pi.single (Fin.last w) 1) : A = B := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let u : Coeff K w := Pi.single j 1
  let t : Coeff K w := Pi.single (Fin.last w) 1
  have h := hker (u - rho weight u • t) (rho_sub_top hw u)
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, show A *ᵥ t = B *ᵥ t from htop] at h
  exact add_right_cancel (by simpa only [sub_eq_add_neg] using h)

private theorem kills_ker_of_adjoint_scalar {weight u : Coeff K w}
    (hw : weight (Fin.last w) = 1) {A : Block K w}
    (hA : HasScalarImage (adjoint weight A)) (hu : rho weight u = 0) : A *ᵥ u = 0 := by
  apply frobenius_nondegenerate hw
  intro x
  obtain ⟨a, ha⟩ := hA x
  rw [frobenius_comm weight x, frobenius_adjoint hw, ha, frobenius_smul_right,
    frobenius_const_right, hu, mul_zero]

/-- If the free-first comparison kills the radical, its reflected difference has scalar image.
This is the first-row correction at the opposite cap. -/
theorem adjoint_has_scalar_image_of_ker_zero {weight : Coeff K w}
    (hw : weight (Fin.last w) = 1) {A : Block K w}
    (hA : ∀ u, rho weight u = 0 → A *ᵥ u = 0) :
    HasScalarImage (adjoint weight A) := by
  let t : Coeff K w := Pi.single (Fin.last w) 1
  let v := A *ᵥ t
  have he : A = vecMulVec v weight := by
    refine matrix_eq_on_ker_top hw (fun u hu => ?_) ?_
    · rw [hA u hu, Matrix.vecMulVec_mulVec, op_smul_eq_smul, ← rho, hu, zero_smul]
    · rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_single_one, hw, one_smul]
  have hAdj : adjoint weight A = vecMulVec (Pi.single 0 1) (gram weight *ᵥ v) := by
    apply adjoint_unique hw
    rw [he, Matrix.mul_vecMulVec, gram_const, Matrix.transpose_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.mulVec_transpose, gram_transpose]
  intro u
  rw [hAdj, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  exact ⟨_, rfl⟩

/-- The reflected first pair fixes the contrast in the cell run. -/
theorem first_pair_contrast {weight : Coeff K w} {P Q J : Block K w}
    (hP : P + J = adjoint weight Q) (hQ : Q - J = adjoint weight P) :
    P - Q + (2 : K) • J = -adjoint weight (P - Q) := by
  rw [adjoint_sub, ← hQ, ← hP, two_smul]
  abel

/-- If an operator and its reflected operator have projected zero image, the operator lies on
the rank-one exception line. -/
theorem scalar_exception_of_both {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    {A : Block K w} (hA : HasScalarImage A) (hA' : HasScalarImage (adjoint weight A)) :
    ∃ a : K, A = a • scalarOutput weight := by
  obtain ⟨a, ha⟩ := hA (Pi.single (Fin.last w) 1)
  refine ⟨a, matrix_eq_on_ker_top hw ?_ ?_⟩
  · intro u hu
    rw [kills_ker_of_adjoint_scalar hw hA' hu, Matrix.smul_mulVec, scalarOutput_apply, hu,
      zero_smul, smul_zero]
  · rw [ha, Matrix.smul_mulVec, scalarOutput_apply, rho, dotProduct_single_one, hw, one_smul]

/-- A projected edge and its projected reflection supply `eq:edge-trace`. -/
theorem reflected_edge_trace {weight : Coeff K w} (hw : weight (Fin.last w) = 1) {G X Y : Block K w}
    (hG : adjoint weight G = -G) {u : Coeff K w} (hu : rho weight u = 0)
    (h : HasScalarImage (edgeError G 0 X Y u))
    (h' : HasScalarImage (edgeError G 0 (-adjoint weight Y) (-adjoint weight X) u)) :
    trace (multiplication u * edgeError G 0 X Y u) = 0 := by
  rw [← reflected_edge hw hG] at h'
  exact trace_eq_zero_of_scalar_output hu (scalar_exception_of_both hw h h')

/-- With first deviation `J`, the self-error hypothesis supplies a zero entrance on `ker ρ`. -/
theorem entrance_zero {weight u : Coeff K w} {G J : Block K w} (hu : rho weight u = 0)
    (hself : ∀ x, ∃ a : K, selfError G J x = a • scalarOutput weight) :
    edgeError G J 0 J u = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨a, ha⟩ := hself (Pi.single j 1)
  rw [entrance_apply, ha, Matrix.smul_mulVec, scalarOutput_apply, hu, zero_smul, smul_zero,
    Matrix.zero_mulVec]

private theorem trace_adjoint {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    (A : Block K w) : trace (adjoint weight A) = trace A := by
  rw [adjoint, trace_mul_comm, Matrix.mul_nonsing_inv_cancel_right _ _ (gram_det_unit hw),
    trace_transpose]

private theorem energy_adjoint {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    (u : Coeff K w) (J : Block K w) :
    energy u (adjoint weight J) (adjoint weight J) = energy u J J := by
  simp only [energy]
  rw [← trace_adjoint hw ((multiplication u * J) * (multiplication u * J))]
  simp only [adjoint_mul hw, adjoint_multiplication hw]
  simpa only [Matrix.mul_assoc] using
    trace_mul_comm (multiplication u) (adjoint weight J * (multiplication u * adjoint weight J))

private theorem drift_adjoint {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    (G J X : Block K w) (u : Coeff K w) : drift G J u (adjoint weight X) = drift G J u X := by
  let M := multiplication u
  let D := multiplication ((G + (2 : K) • J) *ᵥ u)
  change trace ((M * D) * adjoint weight X) = trace ((M * D) * X)
  rw [← trace_adjoint hw ((M * D) * X), adjoint_mul hw, adjoint_mul hw,
    show adjoint weight M = M from adjoint_multiplication hw u,
    show adjoint weight D = D from adjoint_multiplication hw _,
    multiplication_comm ((G + (2 : K) • J) *ᵥ u) u, trace_mul_comm]

/-- A zero exit reflects to a zero entrance at zero response discrepancy. -/
theorem reflected_zero_entrance {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    {G : Block K w} (hG : adjoint weight G = -G) {Y : Block K w} {u : Coeff K w}
    (h : edgeError G 0 Y 0 u = 0) : edgeError G 0 0 (-adjoint weight Y) u = 0 := by
  have he := (reflected_edge hw hG Y 0 u).symm
  rw [h] at he
  simpa [adjoint] using he

private def rankPair (weight a : Coeff K w) : Block K w :=
  vecMulVec (Pi.single 0 1) (gram weight *ᵥ a) + vecMulVec a weight

private theorem rankPair_apply (weight a u : Coeff K w) :
    rankPair weight a *ᵥ u =
      frobenius weight a u • (Pi.single 0 1 : Coeff K w) + rho weight u • a := by
  simp only [rankPair, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, rho]
  rw [dotProduct_comm (gram weight *ᵥ a), ← frobenius, frobenius_comm weight u]

private theorem frobenius_sub_right (weight x y z : Coeff K w) :
    frobenius weight x (y - z) = frobenius weight x y - frobenius weight x z := by
  simp only [frobenius, Matrix.mulVec_sub, dotProduct_sub]

private theorem trace_mul_rankPair (weight v a : Coeff K w) :
    trace (multiplication v * rankPair weight a) = 2 * frobenius weight v a := by
  simp only [rankPair, Matrix.mul_add, Matrix.trace_add, Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec, multiplication_mulVec_const]
  rw [dotProduct_comm (multiplication v *ᵥ a)]
  change frobenius weight v a + rho weight (multiplication v *ᵥ a) = _
  rw [← frobenius_eq_rho]
  ring

private theorem exitDriver_zero_response (G Y : Block K w) (x : Coeff K w) :
    exitDriver G 0 Y x = G * multiplication (Y *ᵥ x) - multiplication (Y *ᵥ x) * G := by
  simp only [exitDriver, smul_zero, add_zero, Matrix.mul_zero, sub_zero]

/-- At a deleted cap the sender deviation has scalar image, so its exit error vanishes without
an outgoing derivative. -/
theorem exit_zero_of_scalar_sender {G X : Block K w} (hX : HasScalarImage X) (u : Coeff K w) :
    edgeError G 0 X 0 u = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨a, ha⟩ := hX (Pi.single j 1)
  rw [edgeError_zero_response]
  simp only [Matrix.zero_mul, zero_add, add_zero, smul_zero, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_smul, multiplication_mulVec_const,
    sub_self, Matrix.zero_mulVec]

end BoundaryAlgebra

section CompletedExits

variable [Field K] [IsFormallyReal K]

private theorem adjoint_response {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    {G J : Block K w} (hD : G + (2 : K) • J = -adjoint weight G) :
    adjoint weight J = J := by
  have h := congrArg (adjoint weight) hD
  rw [adjoint_add, adjoint_smul, adjoint_neg, adjoint_adjoint hw] at h
  have h' : adjoint weight G + (2 : K) • J = -G := by
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = adjoint weight G + (G + (2 : K) • J) := by abel
      _ = 0 := by rw [hD, add_neg_cancel]
  have htwo : (2 : K) • adjoint weight J = (2 : K) • J := add_left_cancel (h.trans h'.symm)
  exact (IsUnit.smul_left_cancel (isUnit_iff_ne_zero.mpr two_ne_zero)).mp htwo

/-- The skew part of the full-driver exit operator is the self error at the response block. -/
theorem exitDriver_sub_adjoint {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    {G J Y : Block K w} (hD : G + (2 : K) • J = -adjoint weight G) (x : Coeff K w) :
    exitDriver G J Y x - adjoint weight (exitDriver G J Y x) = selfError G J x := by
  have hJ := adjoint_response hw hD
  have hG : adjoint weight G = -(G + (2 : K) • J) := by rw [hD, neg_neg]
  simp only [exitDriver, adjoint_sub, adjoint_add, adjoint_mul hw, adjoint_multiplication hw,
    selfError, hJ, hG, two_smul]
  noncomm_ring

private theorem exitDriver_selfAdjoint {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    {G J Y : Block K w} (hD : G + (2 : K) • J = -adjoint weight G) {x : Coeff K w}
    (hself : ∃ a : K, selfError G J x = a • scalarOutput weight) :
    adjoint weight (exitDriver G J Y x) = exitDriver G J Y x := by
  let A := exitDriver G J Y x
  obtain ⟨a, ha⟩ := hself
  have hskew : A - adjoint weight A = a • scalarOutput weight :=
    (exitDriver_sub_adjoint hw hD x).trans ha
  have h := congrArg (adjoint weight) hskew
  rw [adjoint_sub, adjoint_adjoint hw, adjoint_smul, adjoint_scalar_output hw] at h
  have htwo : (2 : K) • (adjoint weight A - A) = 0 := by
    rw [two_smul]
    calc
      _ = (adjoint weight A - A) + (A - adjoint weight A) :=
        congrArg ((adjoint weight A - A) + ·) (h.trans hskew.symm)
      _ = 0 := by abel
  exact sub_eq_zero.mp ((smul_eq_zero.mp htwo).resolve_left two_ne_zero)

/-- A full-driver projected exit, under `D₀ = -G*`, is zero on `ker ρ`. -/
theorem full_driver_exit_zero {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    {G J Y : Block K w} (hD : G + (2 : K) • J = -adjoint weight G)
    (hself : ∀ x, ∃ a : K, selfError G J x = a • scalarOutput weight)
    (hproj : ∀ u, HasScalarImage (edgeError G J Y 0 u)) {u : Coeff K w}
    (hu : rho weight u = 0) : edgeError G J Y 0 u = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : Coeff K w := Pi.single j 1
  have hA : HasScalarImage (adjoint weight (exitDriver G J Y x)) := by
    rw [exitDriver_selfAdjoint hw hD (hself x)]
    intro v
    simpa only [exit_apply] using hproj v x
  rw [exit_apply, Matrix.zero_mulVec]
  exact kills_ker_of_adjoint_scalar hw hA hu

private theorem eq_rankPair_of_scalar_on_ker {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    {A : Block K w} (hA : adjoint weight A = A)
    (hproj : ∀ u, rho weight u = 0 → ∃ b : K, A *ᵥ u = b • (Pi.single 0 1 : Coeff K w)) :
    ∃ a : Coeff K w, A = rankPair weight a := by
  let t : Coeff K w := Pi.single (Fin.last w) 1
  let q := frobenius weight t (A *ᵥ t) / 2
  let a := A *ᵥ t - q • (Pi.single 0 1 : Coeff K w)
  have ht : rho weight t = 1 := by rw [rho]; exact (dotProduct_single_one ..).trans hw
  refine ⟨a, matrix_eq_on_ker_top hw ?_ ?_⟩
  · intro u hu
    obtain ⟨b, hb⟩ := hproj u hu
    have hb' : frobenius weight t (A *ᵥ u) = b := by
      rw [hb, frobenius_smul_right, frobenius_const_right, ht, mul_one]
    have hswap : frobenius weight t (A *ᵥ u) = frobenius weight u (A *ᵥ t) := by
      rw [frobenius_comm weight t, frobenius_adjoint hw, hA]
    have hp : frobenius weight a u = frobenius weight u (A *ᵥ t) := by
      rw [frobenius_comm weight a]
      simp only [a, frobenius_sub_right, frobenius_smul_right, frobenius_const_right, hu,
        mul_zero, sub_zero]
    rw [rankPair_apply, hp, ← hswap, hb', hu, zero_smul, add_zero, hb]
  · change A *ᵥ t = rankPair weight a *ᵥ t
    have hp : frobenius weight a t = q := by
      rw [frobenius_comm weight a]
      simp only [a, frobenius_sub_right, frobenius_smul_right, frobenius_const_right, ht, mul_one]
      let : NeZero (2 : K) := ⟨two_ne_zero⟩
      exact sub_half _
    rw [rankPair_apply, hp, ht, one_smul]
    dsimp only [a]
    abel

/-- If `J = 0` and `G* = -G`, observing the projected exit only on `ker ρ`
suffices for a zero exit on every driver. -/
theorem restricted_exit_zero {weight : Coeff K w} (hw : weight (Fin.last w) = 1)
    {G Y : Block K w} (hG : adjoint weight G = -G)
    (hproj : ∀ u, rho weight u = 0 → HasScalarImage (edgeError G 0 Y 0 u))
    (u : Coeff K w) : edgeError G 0 Y 0 u = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : Coeff K w := Pi.single j 1
  let A := exitDriver G 0 Y x
  have hcomm : A = G * multiplication (Y *ᵥ x) - multiplication (Y *ᵥ x) * G :=
    exitDriver_zero_response G Y x
  have hA : adjoint weight A = A := by
    rw [hcomm]
    simp only [adjoint_sub, adjoint_mul hw, adjoint_multiplication hw, hG]
    noncomm_ring
  obtain ⟨a, ha⟩ := eq_rankPair_of_scalar_on_ker hw hA (fun v hv ↦ by
    simpa only [exit_apply] using hproj v hv x)
  have horth (v : Coeff K w) : frobenius weight v a = 0 := by
    have hz : trace (multiplication v * A) = 0 := by
      rw [hcomm, Matrix.mul_sub, trace_sub, trace_mul_right, Matrix.mul_assoc, sub_self]
    rw [ha, trace_mul_rankPair] at hz
    exact (mul_eq_zero.mp hz).resolve_left two_ne_zero
  have hzero : A = 0 := by
    rw [ha, frobenius_nondegenerate hw horth]
    simp [rankPair]
  rw [exit_apply, Matrix.zero_mulVec]
  change A *ᵥ u = 0
  rw [hzero, Matrix.zero_mulVec]

/-- In the zero-discrepancy comparison of `lem:free-heads`, the two projected exits and
the forward and reflected interior edges close a run of exceptional heads. -/
theorem free_run_upper_zero {n : ℕ} {weight : Coeff K w} {G : Block K w}
    (hw : weight (Fin.last w) = 1) (hG : adjoint weight G = -G)
    (X : Fin (n + 3) → Block K w) (hfirst : X 0 = 0) (hlast : X (Fin.last (n + 2)) = 0)
    (hcorner : ∀ i, X i 0 (Fin.last w) = 0)
    (hself : ∀ i u, ∃ a : K, selfError G (X i) u = a • scalarOutput weight)
    (hentry : ∀ u, rho weight u = 0 →
      HasScalarImage (edgeError G 0 (-adjoint weight (X (Fin.succ 0))) 0 u))
    (hexit : ∀ u, rho weight u = 0 →
      HasScalarImage (edgeError G 0 (X (Fin.last (n + 1)).castSucc) 0 u))
    (hinterior : ∀ (i : Fin (n + 2)), i ≠ 0 → i ≠ Fin.last (n + 1) → ∀ u,
      rho weight u = 0 →
        HasScalarImage (edgeError G 0 (X i.castSucc) (X i.succ) u) ∧
        HasScalarImage (edgeError G 0 (-adjoint weight (X i.succ))
          (-adjoint weight (X i.castSucc)) u)) :
    ∀ i r c, r ≤ c → X i r c = 0 := by
  refine closed_path (J := 0) X hfirst hlast hw hcorner hself ?_
  intro i u hu
  by_cases h0 : i = 0
  · subst i
    have h := reflected_zero_entrance hw hG (restricted_exit_zero hw hG hentry u)
    have h' : edgeError G 0 0 (X (Fin.succ 0)) u = 0 := by
      simpa only [adjoint_neg, adjoint_adjoint hw, neg_neg] using h
    rw [show X (0 : Fin (n + 2)).castSucc = 0 from hfirst, h', Matrix.mul_zero, trace_zero]
  by_cases hm : i = Fin.last (n + 1)
  · subst i
    rw [Fin.succ_last, hlast, restricted_exit_zero hw hG hexit u, Matrix.mul_zero, trace_zero]
  exact reflected_edge_trace hw hG hu (hinterior i h0 hm u hu).1 (hinterior i h0 hm u hu).2

/-- If the last deviation is `-J*`, the traced entrance with first deviation `J`
supplies the traced exit, provided the endpoint deviations satisfy the self condition. -/
theorem terminal_trace_of_entrance {weight u : Coeff K w} (hw : weight (Fin.last w) = 1)
    (hu : rho weight u = 0) {G J : Block K w}
    (hfirst : ∃ a : K, selfError G J u = a • scalarOutput weight)
    (hlast : ∃ a : K, selfError G (-adjoint weight J) u = a • scalarOutput weight)
    (htrace : trace (multiplication u * edgeError G J 0 J u) = 0) :
    trace (multiplication u * edgeError G J (-adjoint weight J) 0 u) = 0 := by
  have hzero : ∃ a : K, selfError G 0 u = a • scalarOutput weight := ⟨0, by simp [selfError]⟩
  have h := edge_energy hu hzero hfirst htrace
  rw [sub_zero] at h
  have he := (energy_adjoint hw u J).trans (h.trans (drift_adjoint hw G J J u).symm)
  rw [trace_edge_error, self_energy hu hlast]
  simpa [energy, drift] using sub_eq_zero.mpr (congrArg Neg.neg he)

end CompletedExits

end ClosedPath
end SkewRestorationTensor
