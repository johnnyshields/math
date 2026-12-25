/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Connectivity
import SkewExistenceAyb.Grids.Increment

/-!
# Reductions of `prop:exact-grid` and of the increment assertion

The two statements of the paper, and for each one case to which it reduces.  The increment case is
proved in `Grids.IncrementProof`; the exact-grid case is not proved.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset Relation

/-! ### `prop:exact-grid` -/

/-- The part of `prop:exact-grid` that is not proved: the words have span at least half of `N`, and
if their span is below `N` they are turns of one another. -/
def ExactGridLargeStatement (N : ℕ) : Prop :=
  OrientedBelow N → ∀ (A B : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
    cellSchur A = cellSchur B → ¬IsTranslate A B → 1 < gridDivisor hA hB →
    2 * (span A / gridDivisor hA hB) ≤ N → N ≤ 2 * span A →
    (span A < N → IsTranslate (rotate A) B) → CommonTemplate (gridDivisor hA hB) A B

/-- **`prop:exact-grid`** from its unproved part, under the three cited statements. -/
theorem exactGrid_of_large (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ} (h : ExactGridLargeStatement N) :
    ExactGridStatement N := by
  intro hN A B hA hB co hne hp hsize
  have hsmall := smallerGrid hP hfix hfaith N
  by_cases h1 : 2 * span A < N
  · exact grid_of_two_span_lt hsmall hN hA hB co hne h1 hp
  by_cases h2 : span A < N ∧ ¬IsTranslate (rotate A) B
  · exact hsmall hN A B ⟨hA, hB, co, hne, h2.2⟩ h2.1 hp
  refine h hN A B hA hB co hne hp hsize (not_lt.1 h1) fun c => ?_
  by_contra t
  exact h2 ⟨c, t⟩

/-! ### The increment assertion of `lem:primitive-graph` -/

/-- **`lem:primitive-graph`, the increment assertion**, as a statement: for a primitive arrow of
span `m` with `2 m ≤ N`, a binary list on `[0, m-1]` or on `[0, m]` with constant increment across
every supported step is constant. -/
def IncrementStatement (N : ℕ) : Prop :=
  OrientedBelow N → ∀ (A B : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
    cellSchur A = cellSchur B → ¬IsTranslate A B → gridDivisor hA hB = 1 → 2 * span A ≤ N →
    ∀ n, n = span A ∨ n = span A + 1 → ∀ w : ℕ → ℤ, (∀ i < n, w i = 0 ∨ w i = 1) →
      (∀ s ∈ gridSteps hA hB, ConstIncrement w n s) → ∀ i < n, w i = w 0

/-- The last case of the increment assertion: there is no binary list on `[0, m-1]`
with a first nonperiod `s` whose two windows carry opposite values, anti-symmetric under
`i ↦ m-1-i`. -/
def IncrementRemainingStatement (N : ℕ) : Prop :=
  OrientedBelow N → ∀ (A B : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
    cellSchur A = cellSchur B → ¬IsTranslate A B → gridDivisor hA hB = 1 → 2 * span A ≤ N →
    ∀ w : ℕ → ℤ, (∀ i < span A, w i = 0 ∨ w i = 1) →
      (∀ s ∈ gridSteps hA hB, ConstIncrement w (span A) s) →
      ∀ s ∈ gridSteps hA hB, s < span A → ∀ a : ℤ, a = 0 ∨ a = 1 →
        (∀ i, i + s < span A → w i = a ∧ w (i + s) = 1 - a) →
        (∀ t ∈ gridSteps hA hB, t < s → ∀ i, i + t < span A → w (i + t) = w i) →
        (∀ i < span A, w (span A - 1 - i) = 1 - w i) → False

/-- **The increment assertion** from its last case, under the three cited statements. -/
theorem increment_of_remaining (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ} (h : IncrementRemainingStatement N) :
    IncrementStatement N := by
  intro hN A B hA hB co hne prim hsp n hn w bin inc
  set m := span A with hm
  have m0 : 0 < m := span_pos hA
  obtain ⟨q, q0, qm, hq, hu, hlt⟩ := exists_first_coeff_ratio hA hB co hne
  rw [← hm] at qm
  have q2 : 2 * q < m := eq_half hA hB co hne q0 (fun i hi => (hlt i hi).symm) hu.symm
  have qS : q ∈ gridSteps hA hB := by
    simp only [gridSteps, mem_filter, mem_Icc, ← hm]
    exact ⟨⟨by omega, qm.le⟩, hq⟩
  have qmin : ∀ t ∈ gridSteps hA hB, q ≤ t := by
    intro t ht
    simp only [gridSteps, mem_filter, mem_Icc] at ht
    refine not_lt.1 fun c => ht.2 ?_
    have h1 : (PowerSeries.X : PowerSeries HField) ^ q ∣ (ratio hA hB - 1) * mk (uA hA) := by
      refine X_pow_dvd_iff.2 fun i hi => ?_
      rw [sub_mul, ratio_mul, one_mul, map_sub, coeff_mk, coeff_mk, hlt i hi, sub_self]
    have h2 : mk (uA hA) * (mk (uA hA))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]; exact one_ne_zero)
    have h3 := h1.mul_right (mk (uA hA))⁻¹
    rw [mul_assoc, h2, mul_one] at h3
    have := X_pow_dvd_iff.1 h3 t c
    rwa [map_sub, coeff_one, ite_eq_right (by omega : t ≠ 0), sub_zero] at this
  have short : ∀ (bin : ∀ i < m, w i = 0 ∨ w i = 1)
      (inc : ∀ s ∈ gridSteps hA hB, ConstIncrement w m s), ∀ i < m, w i = w 0 := by
    intro bin inc
    have con := (stepConnected hP hfix hfaith hN hA hB co hne prim hsp).1
    rcases const_or_antisymmetric bin con inc qS qmin q2 with c | ⟨s, sS, -, sm, a, ha, win,
      below, anti⟩
    · exact c
    exact (h hN A B hA hB co hne prim hsp w bin inc s sS sm a ha win below anti).elim
  rcases hn with rfl | rfl
  · exact short bin inc
  have inc' : ∀ s ∈ gridSteps hA hB, ConstIncrement w m s := fun s hs => by
    obtain ⟨c, hc⟩ := inc s hs
    exact ⟨c, fun i hi => hc i (by omega)⟩
  exact const_succ bin (inc q qS) q0 q2 (short (fun i hi => bin i (by omega)) inc')

end SkewExistenceAyb.Grids
