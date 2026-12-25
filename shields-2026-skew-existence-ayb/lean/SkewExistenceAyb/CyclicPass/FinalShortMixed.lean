/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMinimumAssembly

/-!
# The short mixed width

The fitted mixed split only needs a full `d`-window in the remaining width.  It does not
need that width to reach the lag `D`; choosing `D=d` in the previously proved mixed
consumer exposes this directly.  The physical cyclic equation keeps both other terms.
-/

namespace SkewExistenceAyb.CyclicPass

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- The actual fitted grade-zero triple at a mixed site.  Both physical opposite terms
are present; any zero-axis transfer is made by the whole-triple lemma. -/
theorem final_short_mixed_fitted_triple {X Y : ℕ → ℕ → HField}
    {N p n r j k : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (hp : 0 < p) (pN : p ∣ N) (hs : r + j + k + n = N)
    (Ar : Admissible X N r) (Aj : Admissible X N j) (Ak : Admissible X N k)
    (hr : r = 0 ∨ ¬ p ∣ r) (hj : j = 0 ∨ ¬ p ∣ j) (hk : k = 0 ∨ ¬ p ∣ k)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ u < n, PositiveBox X (fittedCompletion Y N p F₀) N p n u) :
    mv (carrierList X N) (fittedCompletion Y N p F₀) n n r j +
      mv (carrierList X N) (fittedCompletion Y N p F₀) n n j k +
      mv (carrierList X N) (fittedCompletion Y N p F₀) n n k r = 0 := by
  exact final_grade_zero_triple F₀ skX skY pol vY fitPeriod pN hp hs Ar Aj Ak hr hj hk
    x0 hzero base step positive

/-- The actual mixed contradiction needs only `d ≤ N-n-r`.  In particular it applies
when the true remaining width is below the lag. -/
theorem final_short_mixed_fitted_contradiction {X Y : ℕ → ℕ → HField}
    {N p n d r : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (periodD : listPeriod (fittedCompletion Y N p F₀ 0) = d)
    (small : ∀ a, 0 < a → a < d → ¬ d ∣ a + n → carrierList X N n a = 0)
    (rpos : 0 < r) (rd : d ∣ r) (rp : ¬ p ∣ r)
    (width : d ≤ N - n - r) (offShift : ¬ d ∣ r + n)
    (active : carrierList X N n r ≠ 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → fittedCompletion Y N p F₀ 0 a = B a)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ u < n, PositiveBox X (fittedCompletion Y N p F₀) N p n u) : False := by
  exact final_mixed_fitted_of_regular (D := d) F₀ skX skY pol vY fitPeriod strict pN hd h2 hdp
    periodD small rpos rd rp (by omega) width le_rfl offShift active B odd least initial refl
    x0 hzero base step positive

/-- Any remaining actual mixed carrier is confined to a width strictly below `d`.
This applies to the stationary-mate boundary without assuming a lag-width inequality. -/
theorem final_mixed_fitted_forces_tiny_width {X Y : ℕ → ℕ → HField}
    {N p n d r : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (periodD : listPeriod (fittedCompletion Y N p F₀ 0) = d)
    (small : ∀ a, 0 < a → a < d → ¬ d ∣ a + n → carrierList X N n a = 0)
    (rpos : 0 < r) (rd : d ∣ r) (rp : ¬ p ∣ r)
    (offShift : ¬ d ∣ r + n) (active : carrierList X N n r ≠ 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → fittedCompletion Y N p F₀ 0 a = B a)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ u < n, PositiveBox X (fittedCompletion Y N p F₀) N p n u) :
    N < r + n + d := by
  by_contra h
  apply final_short_mixed_fitted_contradiction F₀ skX skY pol vY fitPeriod strict pN hd h2 hdp
    periodD small rpos rd rp (by omega) offShift active B odd least initial refl x0 hzero base step
    positive

/-- After paying the real mixed split, a minimum witness can only be in one of the two
short-probe alternatives.  The lag is not used to supply the remaining mixed width. -/
theorem final_minimum_two_probe_boundaries {X Y : ℕ → ℕ → HField}
    {N p n d D : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p) (dD : d ≤ D)
    (periodD : listPeriod (fittedCompletion Y N p F₀ 0) = d)
    (small : ∀ a, 0 < a → a < d → ¬ d ∣ a + n → carrierList X N n a = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → fittedCompletion Y N p F₀ 0 a = B a)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ u < n, PositiveBox X (fittedCompletion Y N p F₀) N p n u)
    (witness : WeightWitness (carrierList X N) (fittedCompletion Y N p F₀) p n) :
    (∃ u r v, u < n ∧ v < p ∧ carrierList X N u r ≠ 0 ∧
      ¬ p ∣ r ∧ ¬ p ∣ r + u ∧
      fittedCompletion Y N p F₀ (n - u) (v + (r + u)) ≠
        fittedCompletion Y N p F₀ (n - u) v ∧ N < r + v + n) ∨
    (∃ r v, carrierList X N n r ≠ 0 ∧ ¬ p ∣ r ∧
      fittedCompletion Y N p F₀ 0 (v + (r + n)) ≠ fittedCompletion Y N p F₀ 0 v ∧
      N < r + n + d) := by
  have outcomes := final_minimum_fitted_boundary_only (D := D) F₀ skX skY pol vY fitPeriod
    strict pN hd h2 hdp dD periodD small B odd least initial refl x0 hzero base step positive witness
  rcases outcomes with overflow | short | ⟨r, r0, rd, rp, rs, active, win, _⟩
  · exact Or.inl overflow
  · exact Or.inr short
  · exact (final_short_mixed_fitted_contradiction F₀ skX skY pol vY fitPeriod strict pN hd h2
      hdp periodD small r0 rd rp (by omega) rs active B odd least initial refl x0 hzero base step
      positive).elim

end SkewExistenceAyb.CyclicPass
