/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowShortGroup
import SkewExistenceAyb.Boxes.Assembly

/-!
# `app:cutoffs`: the reference pivot of the high choice

The high protected arguments alone are used when `D = s`, or when `L ∣ R` and `J` is zero off `L`.
If `J` acts at a distance `0 < w < L` the second alternative is impossible, so `D = s`.  Then the
lag row is the row `s` of `X`.  A nonzero entry of it at a score `l < R` would be an earlier direct
incidence at the argument `1`, forcing `L = 1`; hence it sits at the score `R`, and `A_{R-1} ≠ 0`.
-/

namespace SkewExistenceAyb.History

open Finset

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- **The physical pivot row.**  Row `D` of the normalized array `X` has a nonzero entry of total
at most `N`: its first entry is unchanged by the common change of variable. -/
theorem lag_row_of_prepared (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) : ∃ j, D + j ≤ N ∧ X D j ≠ 0 := by
  classical
  obtain ⟨D', -, -, hu, hune, rows, j₀, hj₀, ne₀⟩ :=
    h.exists_pivot_row cutWindow pair.not_same
  have e : D' = D := by
    rcases lt_trichotomy D' D with c | c | c
    · exact absurd (data.lag_eq D' c) hune
    · exact c
    · exact absurd (hu D c) data.lag_ne
  rw [e] at rows hj₀ ne₀
  have ex : ∃ j, ent h.xM D j ≠ 0 := ⟨j₀, ne₀⟩
  set j := Nat.find ex with hj
  have jne : ent h.xM D j ≠ 0 := Nat.find_spec ex
  have jj : j ≤ j₀ := Nat.find_min' ex ne₀
  have below : ∀ q < j, ent h.xM D q = 0 := fun q hq => not_not.1 (Nat.find_min ex hq)
  have base : ∀ i < D, ∀ k, ent h.xM i k = 0 := by
    intro i hi k
    by_cases hk : k ≤ N
    · exact rows i hi k hk
    · exact dite_eq_right fun c => hk (by omega)
  obtain ⟨φ, tang, sub⟩ := Signal.changed_eq_subst pre.1
  have keep : X D j = ent h.xM D j := by
    rw [sub, substXY, sum_eq_single D, sum_eq_single j, powC_self tang.1 tang.2,
      powC_self tang.1 tang.2, one_mul, one_mul]
    · intro q hq ne
      rw [mem_range] at hq
      rw [below q (by omega), mul_zero]
    · exact fun c => absurd (mem_range.2 (by omega)) c
    · intro i hi ne
      rw [mem_range] at hi
      exact sum_eq_zero fun q _ => by rw [base i (by omega), mul_zero]
    · exact fun c => absurd (mem_range.2 (by omega)) c
  exact ⟨j, by omega, keep ▸ jne⟩

/-- **The reference pivot** `A_{R-1} ≠ 0` at `D = s`, when `L ≠ 1`. -/
theorem reference_pivot (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀)
    (pre : Prepared h m Q p X Y) {R s γ P : ℕ} (γs : γ < s) (NR : N = R * s + γ) (Ds : D = s)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (L1 : earlierGcd X R s P ≠ 1) : gridA X R s (R - 1) ≠ 0 := by
  have H := arrayFacts data pre
  have s0 : 0 < s := by omega
  obtain ⟨j, jN, ne⟩ := lag_row_of_prepared pair data pre
  rw [Ds] at jN ne
  obtain ⟨-, k, rfl⟩ := grid s j (by omega) ne
  have k0 : 0 < k := by
    refine Nat.pos_of_ne_zero fun c => ne ?_
    rw [c, mul_zero, H.X_skew, H.X_row, neg_zero]
  have kR : k < R := by
    refine Nat.lt_of_mul_lt_mul_left (a := s) ?_
    have : s * R = R * s := Nat.mul_comm _ _
    omega
  have last : k + 1 = R := by
    by_contra c
    have one := earlierGcd_dvd X (R := R) (s := s) (P := P) (k + 1) (by omega) 1 (by omega)
      (by rwa [one_mul, Nat.add_sub_cancel, mul_comm k])
    exact L1 (Nat.dvd_one.1 one)
  unfold gridA
  rw [H.X_skew, show R - (R - 1) = 1 by omega, show R - 1 = k by omega, one_mul, mul_comm k]
  exact neg_ne_zero.2 ne

/-- **An acting distance forces `D = s`** in the high choice: with `L ∣ R` and `J` zero off `L`,
`J_{R-w} = 0` at `0 < w < L`. -/
theorem lag_eq_of_acting {R s P : ℕ} (large : earlierGcd X R s P ≤ R)
    (high : D = s ∨ (earlierGcd X R s P ∣ R ∧
      ∀ y, 0 < y → y < R → ¬earlierGcd X R s P ∣ y → gridJ Y R s y = 0))
    (acting : ∃ j, 0 < j ∧ j < earlierGcd X R s P ∧ gridJ Y R s (R - j) ≠ 0) :
    D = s := by
  rcases high with Ds | ⟨LR, off⟩
  · exact Ds
  obtain ⟨j, j0, jL, ne⟩ := acting
  refine absurd ?_ ne
  have jR : j < R := by omega
  refine off (R - j) (by omega) (by omega) fun d => ?_
  have dj := Nat.dvd_sub LR d
  rw [Nat.sub_sub_self jR.le] at dj
  have := Nat.le_of_dvd j0 dj
  omega

/-- **The reference level of `U` in the acting case of the high choice**, the pivot derived. -/
theorem current_table_constant_high (pair : IsNonrotationPair F B) (data : Entry h m n Q t D q₀)
    (LD : LeadingData h m n p l W') (pQ : p ∣ Q) (lowm : 2 * Q + p ≤ m) (mN : m ≤ N)
    (pre : Prepared h m Q p X Y) (mn : m < n)
    {R s γ e v : ℕ} [NeZero s] (sp : s ∣ p) (aR : m / s < R) (RP : R - m / s < p / s)
    (γs : γ < s) (es : e < s) (vs : v < s) (NR : N = R * s + γ) (nN : n + e = N)
    (regular : ¬s ∣ n + v)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (high : D = s ∨ (earlierGcd X R s (p / s) ∣ R ∧
      ∀ y, 0 < y → y < R → ¬earlierGcd X R s (p / s) ∣ y → gridJ Y R s y = 0))
    (acting : ∃ j, 0 < j ∧ j < earlierGcd X R s (p / s) ∧ gridJ Y R s (R - j) ≠ 0)
    (f : ℕ → ZMod s → HField) (read : OffJoint Y N n R e (max v (R * s - n)) f)
    (zero : ZeroCompleted n R f)
    (paid : ∀ v, n + v < R * s →
      (∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
        (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
        ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0) ∧
      (∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0))
    (grid_paid : ∀ x, earlierGcd X R s (p / s) < x → x ≤ R →
      (¬earlierGcd X R s (p / s) ∣ x ∨ R - earlierGcd X R s (p / s) < x) →
      ∀ r, cycleCharge (postCoeff X R s) f γ v (x * s) r = 0)
    (private_paid : ∀ I, ¬s ∣ I → I ≤ N → ∀ r, cycleCharge (postCoeff X R s) f γ v I r = 0) :
    D = s ∧ ∀ y, 0 < y → y ≤ R →
      cycleY Y n v ((y * s : ℕ) : ℤ) = cycleY Y n v ((R * s : ℕ) : ℤ) := by
  have s0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, _, big, _⟩ := leadScore_facts data LD pQ lowm mN s0 sp
  have LR : earlierGcd X R s (p / s) ≤ R := by
    have h1 : earlierGcd X R s (p / s) ≤ p / s := Nat.le_of_dvd P0 (Nat.gcd_dvd_right _ _)
    have h2 : p / s ≤ Q / s := Nat.le_of_dvd q0 Pq
    omega
  have Ds : D = s := lag_eq_of_acting LR high acting
  have L1 : earlierGcd X R s (p / s) ≠ 1 := by
    obtain ⟨j, j0, jL, _⟩ := acting
    omega
  exact ⟨Ds, current_table_constant_acting data LD pQ lowm mN pre mn sp aR RP γs es vs NR nN
    regular grid (reference_pivot pair data pre γs NR Ds grid L1) acting f read zero paid
    grid_paid private_paid⟩

end SkewExistenceAyb.History
