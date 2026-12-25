/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReversePrefix
import SkewExistenceAyb.Boxes.FirstFailure

/-! # The homogeneous product at a positive reverse-clock overrun

The layer is not presumed gridded. Regular completion and mixed clearance are
kept as distinct inputs on the actual fitting triple.
-/
namespace SkewExistenceAyb.AfterChange

open SkewExistenceAyb

/-- At a positive overrun, the reach is positive and shorter than both the pulse
reach and the leading support step; no old-total cost is a multiple of `L`. -/
theorem overrun_bounds_and_not_multiple {U r H δ d L : ℕ}
    (hδ : δ ≤ H) (δd : δ < d) (dL : d ≤ L)
    (old : U < H - δ) (last : U + r < H) (pulse : H - δ < U + r)
    (LU : L ∣ U) (r0 : 0 < r) (rL : r < L) :
    0 < U + r - (H - δ) ∧ U + r - (H - δ) < δ ∧
      U + r - (H - δ) < d ∧ U + r - (H - δ) < L ∧
      U + r - (H - δ) < r ∧ δ < L ∧ ¬L ∣ U + r := by
  have nd : ¬L ∣ r := fun h => (not_le_of_gt rL) (Nat.le_of_dvd r0 h)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro h
  exact nd ((Nat.dvd_add_right LU).mp h)

/-- The tested carrier total has no simultaneously `L`-divisible pair. -/
theorem overrun_no_simultaneous_pair {N H δ U r L a b : ℕ}
    (hH : H ≤ N) (hδ : δ ≤ H) (pulse : H - δ ≤ U + r)
    (Lm : L ∣ N - H) (notCost : ¬L ∣ U + r)
    (total : a + b = N - δ + (U + r - (H - δ))) :
    ¬(L ∣ a ∧ L ∣ b) := by
  intro ⟨ha, hb⟩
  apply notCost
  have sum : L ∣ (N - H) + (U + r) := by
    have e : N - δ + (U + r - (H - δ)) = N - H + (U + r) := by omega
    rw [← e, ← total]
    exact dvd_add ha hb
  exact (Nat.dvd_add_right Lm).mp sum

/-- On an all-private fitting triple, the actual two-box identity already cancels
the leading homogeneous product. The local `RegularLifts` input carries the
true list and is not a truncated coequal pair. -/
theorem overrun_all_private {K : Type*} [Field K] {L ρ η N : ℕ}
    {B : ZMod L → K} {x : ℕ → K} (h : RegularLifts L ρ η N B x)
    {Y X : ℕ → ℕ → K} {δ s i j k : ℕ}
    (sum : i + j + k = N + η)
    (iN : i ≤ N) (jN : j ≤ N) (kN : k ≤ N)
    (ip : (i : ZMod L) ≠ ρ) (jp : (j : ZMod L) ≠ ρ) (kp : (k : ZMod L) ≠ ρ)
    (readB : ∀ a ∈ ({i, j, k} : Finset ℕ), tabC Y N 0 a = B a)
    (readX : ∀ a ∈ ({i, j, k} : Finset ℕ), tabX X N δ s a = x a) :
    Terminal.cyc (fun a b c => tabC Y N 0 a *
      (tabX X N δ s b + tabX X N δ s c)) i j k = 0 := by
  have e := h.triple i j k sum iN jN kN (Or.inr ip) jp kp
  have bi := readB i (by simp)
  have bj := readB j (by simp)
  have bk := readB k (by simp)
  have xi := readX i (by simp)
  have xj := readX j (by simp)
  have xk := readX k (by simp)
  dsimp only [Terminal.cyc]
  rw [bi, bj, bk, xi, xj, xk]
  linear_combination e

/-- The first mixed representative is an actual two-box test; no mixed
clearance is needed at that particular lift. -/
theorem overrun_first_mixed_lift {K : Type*} [Field K] {L ρ η N : ℕ}
    {B : ZMod L → K} {x : ℕ → K} (h : RegularLifts L ρ η N B x)
    {Y X : ℕ → ℕ → K} {δ s j k : ℕ}
    (sum : ρ + j + k = N + η)
    (ρN : ρ ≤ N) (jN : j ≤ N) (kN : k ≤ N)
    (jp : (j : ZMod L) ≠ ρ) (kp : (k : ZMod L) ≠ ρ)
    (readB : ∀ a ∈ ({ρ, j, k} : Finset ℕ), tabC Y N 0 a = B a)
    (readX : ∀ a ∈ ({ρ, j, k} : Finset ℕ), tabX X N δ s a = x a) :
    Terminal.cyc (fun a b c => tabC Y N 0 a *
      (tabX X N δ s b + tabX X N δ s c)) ρ j k = 0 := by
  have e := h.triple ρ j k sum ρN jN kN (Or.inl rfl) jp kp
  have bi := readB ρ (by simp)
  have bj := readB j (by simp)
  have bk := readB k (by simp)
  have xi := readX ρ (by simp)
  have xj := readX j (by simp)
  have xk := readX k (by simp)
  dsimp only [Terminal.cyc]
  rw [bi, bj, bk, xi, xj, xk]
  linear_combination e

/-- The cost test is exactly the nondivisibility needed by the completed layer. -/
theorem overrun_layer_not_multiple {N H δ U r L : ℕ}
    (hH : H ≤ N) (hδ : δ ≤ H) (last : U + r < H)
    (pulse : H - δ ≤ U + r) (Lm : L ∣ N - H) (notCost : ¬L ∣ U + r) :
    ¬L ∣ N - (δ - (U + r - (H - δ))) := by
  intro layer
  apply notCost
  have eq : N - (δ - (U + r - (H - δ))) = (N - H) + (U + r) := by omega
  rw [eq] at layer
  exact (Nat.dvd_add_right Lm).mp layer

/-- Nondivisibility of the tested layer total separates the two exceptional classes
of the actual regular completion. -/
theorem overrun_distinct_exceptions {K : Type*} [Field K] {L ρ η N : ℕ}
    {B : ZMod L → K} {x : ℕ → K} (h : RegularLifts L ρ η N B x)
    (notTotal : ¬L ∣ N - η) : (ρ : ZMod L) ≠ η := by
  intro same
  apply notTotal
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub (by have := h.long; omega), h.center, same, sub_self]

/-- With one mixed position, the genuine completed regular layer cancels the
homogeneous product provided the two explicitly displayed mixed discrepancies
are cleared. The other two positions need only be private, not off the second
exceptional class. -/
theorem overrun_one_mixed_of_clearance {K : Type*} [Field K] [CharZero K]
    {L ρ η N : ℕ} [NeZero L] {B : ZMod L → K} {x : ℕ → K}
    (h : RegularLifts L ρ η N B x) (distinct : (ρ : ZMod L) ≠ η)
    {Y X : ℕ → ℕ → K} {δ s i j k : ℕ}
    (sum : i + j + k = N + η)
    (_i0 : 0 < i) (_iN : i < N) (j0 : 0 < j) (jN : j < N) (k0 : 0 < k) (kN : k < N)
    (im : (i : ZMod L) = ρ) (jp : (j : ZMod L) ≠ ρ) (kp : (k : ZMod L) ≠ ρ)
    (readBj : tabC Y N 0 j = B j) (readBk : tabC Y N 0 k = B k)
    (readX : ∀ a ∈ ({i, j, k} : Finset ℕ), tabX X N δ s a = x a)
    (clearX : (x i - x ρ) * (B j + B k) = 0)
    (clearB : (tabC Y N 0 i - B i) * (x j + x k) = 0) :
    Terminal.cyc (fun a b c => tabC Y N 0 a *
      (tabX X N δ s b + tabX X N δ s c)) i j k = 0 := by
  obtain ⟨F, fit, odd, Frho, triple⟩ := h.exists_completion
  have zsum : (i : ZMod L) + j + k = (ρ : ZMod L) + η := by
    have eq := congrArg (fun t : ℕ => (t : ZMod L)) sum
    simpa only [Nat.cast_add, h.center] using eq
  have t := triple i j k zsum
    (by simp [im, jp]) (by simp [jp]) (by simp [im, kp])
  have fi : F i = x ρ := by rw [im, Frho, ite_eq_right distinct]
  have term {a b c : ℕ} (a0 : 0 < a) (aN : a < N)
      (ap : (a : ZMod L) ≠ ρ) (ss : (a : ZMod L) + b + c = (ρ : ZMod L) + η) :
      F a * (B b + B c) = x a * (B b + B c) := by
    by_cases special : (a : ZMod L) = η
    · have bc : (b : ZMod L) = (ρ : ZMod L) - c := by
        rw [special] at ss
        linear_combination ss
      rw [bc, h.odd, neg_add_cancel, mul_zero, mul_zero]
    · rw [fit a a0 aN ap special]
  have fj := term (a := j) (b := k) (c := i) j0 jN jp (by linear_combination zsum)
  have fk := term (a := k) (b := i) (c := j) k0 kN kp (by linear_combination zsum)
  have fip : F i * (B j + B k) = x i * (B j + B k) := by
    rw [fi]
    linear_combination -clearX
  rw [fip, fj, fk] at t
  have xi := readX i (by simp)
  have xj := readX j (by simp)
  have xk := readX k (by simp)
  dsimp only [Terminal.cyc]
  rw [readBj, readBk, xi, xj, xk]
  linear_combination t + clearB

/-- The actual reverse-prefix equation at positive overrun on all-private triples:
earlier opposite grades are paid by `reverse_prefix_of_arrays`, and the
homogeneous product is discharged by the true regular-lift identity. -/
theorem reverse_prefix_overrun_all_private
    {X₀ X Y : ℕ → ℕ → HField} {N H δ U r d L ρ i j k : ℕ}
    (facts : History.ArrayFacts N (N - H) N X₀ X Y) (hδ : δ ≤ H)
    (old : U < H - δ) (last : U + r < H) (pulse : H - δ < U + r)
    (δd : δ < d) (dN : d ∣ N)
    (paid : ∀ u, 0 < u → u < r → ∀ a b,
      a + b = N + u → Y a b ≠ 0 → d ∣ a ∧ d ∣ b)
    {B : ZMod L → HField} {x : ℕ → HField}
    (lift : RegularLifts L ρ (δ - (U + r - (H - δ))) N B x)
    (sum : i + j + k = N + (δ - (U + r - (H - δ))))
    (iN : i ≤ N) (jN : j ≤ N) (kN : k ≤ N)
    (ip : (i : ZMod L) ≠ ρ) (jp : (j : ZMod L) ≠ ρ) (kp : (k : ZMod L) ≠ ρ)
    (readB : ∀ a ∈ ({i, j, k} : Finset ℕ), tabC Y N 0 a = B a)
    (readX : ∀ a ∈ ({i, j, k} : Finset ℕ),
      tabX X N δ (U + r - (H - δ)) a = x a) :
    Terminal.cyc (oldPrefixTerm X Y N H δ (U + r - (H - δ))) i j k = 0 := by
  have bound := reverse_prefix_overrun (P := d) hδ δd old last (by omega)
  have homogeneous := overrun_all_private lift sum iN jN kN ip jp kp readB readX
  apply reverse_prefix_of_arrays facts hδ old last (by omega) δd dN paid
    (i := i) (j := j) (k := k) (by omega) (by omega) (by exact_mod_cast iN)
    (by omega) (by exact_mod_cast jN) (by omega) (by exact_mod_cast kN)
  exact homogeneous

end SkewExistenceAyb.AfterChange
