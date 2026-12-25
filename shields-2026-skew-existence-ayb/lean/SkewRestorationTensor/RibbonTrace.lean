/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonTrace.lean (cited tensor)
import SkewRestorationClock.Words.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Empty-overlap ribbon trace

Finite sum-of-squares cancellation for the diagonal edge identities.
-/

open scoped BigOperators

namespace SkewRestorationTensor

variable {K J : Type*} [Field K] [IsFormallyReal K] [Fintype J]

/-- The energy of a finite vector over a formally real field. -/
def ribbonEnergy (f : J → K) : K := ∑ j : J, f j * f j

/-- The linear coordinate sum in a diagonal edge formula. -/
def ribbonCoordinateSum (f : J → K) : K := ∑ j : J, f j

/-- A vanishing finite sum of squares over a formally real field has zero coordinates. -/
theorem ribbon_energy_eq_zero (f : J → K) (h : ribbonEnergy f = 0) : f = 0 := by
  classical
  funext j
  have hsum : f j * f j + ∑ k ∈ Finset.univ.erase j, f k * f k = 0 := by
    calc
      _ = ∑ k : J, f k * f k :=
        Finset.add_sum_erase Finset.univ (fun k => f k * f k) (Finset.mem_univ j)
      _ = 0 := h
  have hz : f j * f j = 0 :=
    IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self _)
      (IsSumSq.sum_mul_self _ _) hsum
  simpa using mul_self_eq_zero.mp hz

omit [IsFormallyReal K] in
/-- Adjacent increments telescope coordinate by coordinate. -/
theorem ribbon_coordinate_telescope (x : ℕ → J → K) (n : ℕ) :
    (∑ i ∈ Finset.range n, ribbonCoordinateSum (fun j => x (i + 1) j - x i j)) =
      ribbonCoordinateSum (fun j => x n j - x 0 j) := by
  classical
  unfold ribbonCoordinateSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_range_sub (fun i => x i j) n

omit [IsFormallyReal K] in
/-- The adjacent and long-edge energies sum to zero when their signed linear
coefficients are opposite.  The edge hypotheses are precisely the displayed
post-observation diagonal identities. -/
theorem ribbon_energy_cancellation (x : ℕ → J → K) (n : ℕ) (c₁ c₂ : K)
    (opposite : c₁ + c₂ = 0)
    (adjacent : ∀ i, i < n →
      ribbonEnergy (fun j => x (i + 1) j - x i j) =
        c₁ * ribbonCoordinateSum (fun j => x (i + 1) j - x i j))
    (long : ribbonEnergy (fun j => x n j - x 0 j) =
      c₂ * ribbonCoordinateSum (fun j => x n j - x 0 j)) :
    (∑ i ∈ Finset.range n, ribbonEnergy (fun j => x (i + 1) j - x i j)) +
      ribbonEnergy (fun j => x n j - x 0 j) = 0 := by
  have ha : (∑ i ∈ Finset.range n,
      ribbonEnergy (fun j => x (i + 1) j - x i j)) =
      c₁ * ribbonCoordinateSum (fun j => x n j - x 0 j) := by
    calc
      _ = ∑ i ∈ Finset.range n,
          c₁ * ribbonCoordinateSum (fun j => x (i + 1) j - x i j) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact adjacent i (Finset.mem_range.mp hi)
      _ = c₁ * (∑ i ∈ Finset.range n,
          ribbonCoordinateSum (fun j => x (i + 1) j - x i j)) := by
        rw [Finset.mul_sum]
      _ = _ := by rw [ribbon_coordinate_telescope]
  rw [ha, long, ← add_mul, opposite, zero_mul]

/-- The edge identities and reflected coefficients force every adjacent
private diagonal to be stationary.  This includes the case of two blocks. -/
theorem ribbon_diagonal_stationary (x : ℕ → J → K) (M : ℕ) (c₁ c₂ : K)
    (_hM : 2 ≤ M) (opposite : c₁ + c₂ = 0)
    (adjacent : ∀ i, i < M - 1 →
      ribbonEnergy (fun j => x (i + 1) j - x i j) =
        c₁ * ribbonCoordinateSum (fun j => x (i + 1) j - x i j))
    (long : ribbonEnergy (fun j => x (M - 1) j - x 0 j) =
      c₂ * ribbonCoordinateSum (fun j => x (M - 1) j - x 0 j)) :
    ∀ i, i < M - 1 → x (i + 1) = x i := by
  classical
  have hcancel := ribbon_energy_cancellation x (M - 1) c₁ c₂ opposite adjacent long
  have heach : ∀ i ∈ Finset.range (M - 1),
      ribbonEnergy (fun j => x (i + 1) j - x i j) = 0 := by
    intro i hi
    let E : ℕ → K := fun i => ribbonEnergy (fun j => x (i + 1) j - x i j)
    have hrest : IsSumSq (∑ k ∈ (Finset.range (M - 1)).erase i, E k) := by
      apply IsSumSq.sum
      intro k _
      exact IsSumSq.sum_mul_self _ _
    have hlong : IsSumSq (ribbonEnergy (fun j => x (M - 1) j - x 0 j)) :=
      IsSumSq.sum_mul_self _ _
    have hfirst : IsSumSq (E i) := IsSumSq.sum_mul_self _ _
    have hwhole : E i + ((∑ k ∈ (Finset.range (M - 1)).erase i, E k) +
        ribbonEnergy (fun j => x (M - 1) j - x 0 j)) = 0 := by
      rw [← add_assoc, Finset.add_sum_erase _ E hi]
      exact hcancel
    exact IsFormallyReal.eq_zero_of_add_right hfirst (hrest.add hlong) hwhole
  intro i hi
  have hz := ribbon_energy_eq_zero (fun j => x (i + 1) j - x i j)
    (heach i (Finset.mem_range.mpr hi))
  funext j
  exact sub_eq_zero.mp (congrFun hz j)

/-- Reflection turns the two printed head coefficients into opposite coefficients. -/
theorem ribbon_diagonal_stationary_of_head_reflection
    (x : ℕ → J → K) (M v : ℕ) (εplus εminus : ℕ → K)
    (hM : 2 ≤ M)
    (reflection : εplus (M - 1) - εminus (M - 1) = -(εplus 1 - εminus 1))
    (adjacent : ∀ i, i < M - 1 →
      ribbonEnergy (fun j => x (i + 1) j - x i j) =
        (if v = 0 then εplus 1 - εminus 1 else 0) *
          ribbonCoordinateSum (fun j => x (i + 1) j - x i j))
    (long : ribbonEnergy (fun j => x (M - 1) j - x 0 j) =
      (if v = 0 then εplus (M - 1) - εminus (M - 1) else 0) *
        ribbonCoordinateSum (fun j => x (M - 1) j - x 0 j)) :
    ∀ i, i < M - 1 → x (i + 1) = x i := by
  apply ribbon_diagonal_stationary x M
    (if v = 0 then εplus 1 - εminus 1 else 0)
    (if v = 0 then εplus (M - 1) - εminus (M - 1) else 0)
    hM
  · by_cases h : v = 0 <;> simp [h, reflection]
  · exact adjacent
  · exact long

/-- For two blocks the reflected head difference itself vanishes. -/
theorem ribbon_two_block_coefficient_zero (εplus εminus : ℕ → K)
    (reflection : εplus 1 - εminus 1 = -(εplus 1 - εminus 1)) :
    εplus 1 - εminus 1 = 0 := by
  let d := εplus 1 - εminus 1
  have hd : d = -d := reflection
  have hsq : d * d + d * d = 0 := by
    linear_combination d * hd
  have hz : d * d = 0 :=
    IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self d) (IsSumSq.mul_self d) hsq
  exact mul_self_eq_zero.mp hz

/-- Every private diagonal agrees with its initial copy. -/
theorem ribbon_diagonal_eq_first
    (x : ℕ → J → K) (M v : ℕ) (εplus εminus : ℕ → K)
    (hM : 2 ≤ M)
    (reflection : εplus (M - 1) - εminus (M - 1) = -(εplus 1 - εminus 1))
    (adjacent : ∀ i, i < M - 1 →
      ribbonEnergy (fun j => x (i + 1) j - x i j) =
        (if v = 0 then εplus 1 - εminus 1 else 0) *
          ribbonCoordinateSum (fun j => x (i + 1) j - x i j))
    (long : ribbonEnergy (fun j => x (M - 1) j - x 0 j) =
      (if v = 0 then εplus (M - 1) - εminus (M - 1) else 0) *
        ribbonCoordinateSum (fun j => x (M - 1) j - x 0 j)) :
    ∀ i, i < M → x i = x 0 := by
  have hs := ribbon_diagonal_stationary_of_head_reflection x M v εplus εminus hM
    reflection adjacent long
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hstep := hs i (by omega)
    exact hstep.trans (ih (by omega))

open SkewGluing SkewRestorationClock.Words

/-- If both private support words repeat in every copy at positive phase,
only the two phase-zero labeled slots can vary. -/
theorem ribbon_two_slots_of_private_repeat {B : Diagram} {p M : ℕ}
    (hp : 0 < p) (hspan : span B = M * p)
    (hrep : ∀ l r, 0 < r → r < p → ∀ i, i < M →
      support (wordX B) (wordY B) l (i * p + r) =
        support (wordX B) (wordY B) l r) :
    diagramVariesSet B p ⊆ {(.X, 0), (.Y, 0)} ∧
      (diagramVariesSet B p).card ≤ 2 := by
  classical
  have hs : diagramVariesSet B p ⊆ {(.X, 0), (.Y, 0)} := by
    intro a ha
    obtain ⟨l, r⟩ := a
    have hv := (mem_variesSet.mp ha).2
    have hr := (mem_variesSet.mp ha).1
    have hrzero : r = 0 := by
      by_contra hn
      have hrpos : 0 < r := Nat.pos_of_ne_zero hn
      obtain ⟨i, hi, j, hj, hir, hjr, hne⟩ := varies_iff_support.mp hv
      have hiB : i ≤ M * p := by
        have hh := Finset.mem_range.mp hi
        rw [hspan] at hh
        omega
      have hjB : j ≤ M * p := by
        have hh := Finset.mem_range.mp hj
        rw [hspan] at hh
        omega
      have hil : i < M * p := by
        by_contra h
        have he : i = M * p := by omega
        rw [he] at hir
        simp at hir
        omega
      have hjl : j < M * p := by
        by_contra h
        have he : j = M * p := by omega
        rw [he] at hjr
        simp at hjr
        omega
      have hiq : i / p < M := (Nat.div_lt_iff_lt_mul hp).2 hil
      have hjq : j / p < M := (Nat.div_lt_iff_lt_mul hp).2 hjl
      have hei : i = i / p * p + r := by
        simpa [hir, Nat.mul_comm] using (Nat.div_add_mod i p).symm
      have hej : j = j / p * p + r := by
        simpa [hjr, Nat.mul_comm] using (Nat.div_add_mod j p).symm
      apply hne
      rw [hei, hej, hrep l r hrpos hr _ hiq, hrep l r hrpos hr _ hjq]
    subst r
    cases l <;> simp
  refine ⟨hs, ?_⟩
  have hc := Finset.card_le_card hs
  simpa using hc

/-- The trace cancellation gives the two-slot bound when the actual private
support bits are read from the diagonal vectors by a fixed observation map. -/
theorem ribbon_two_slots_of_diagonal_observation
    {B : Diagram} {p M v : ℕ} (x : ℕ → J → K) (εplus εminus : ℕ → K)
    (observe : Label → ℕ → (J → K) → ℤ)
    (hp : 0 < p) (hM : 2 ≤ M) (hspan : span B = M * p)
    (observed : ∀ l r, 0 < r → r < p → ∀ i, i < M →
      support (wordX B) (wordY B) l (i * p + r) = observe l r (x i))
    (reflection : εplus (M - 1) - εminus (M - 1) = -(εplus 1 - εminus 1))
    (adjacent : ∀ i, i < M - 1 →
      ribbonEnergy (fun j => x (i + 1) j - x i j) =
        (if v = 0 then εplus 1 - εminus 1 else 0) *
          ribbonCoordinateSum (fun j => x (i + 1) j - x i j))
    (long : ribbonEnergy (fun j => x (M - 1) j - x 0 j) =
      (if v = 0 then εplus (M - 1) - εminus (M - 1) else 0) *
        ribbonCoordinateSum (fun j => x (M - 1) j - x 0 j)) :
    diagramVariesSet B p ⊆ {(.X, 0), (.Y, 0)} ∧
      (diagramVariesSet B p).card ≤ 2 := by
  apply ribbon_two_slots_of_private_repeat hp hspan
  intro l r hr hp' i hi
  have hs := ribbon_diagonal_eq_first x M v εplus εminus hM reflection adjacent long i hi
  have h0 := observed l r hr hp' 0 (by omega)
  simp only [Nat.zero_mul, zero_add] at h0
  rw [observed l r hr hp' i hi, hs, h0]

end SkewRestorationTensor
