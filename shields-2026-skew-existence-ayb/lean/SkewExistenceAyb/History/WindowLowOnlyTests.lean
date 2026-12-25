/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.WindowAllLowPostFit

/-!
# True regular paired tests at a low-only first post

All scores and three post legs are read on physical positions.  A private leg
is not discarded merely because it is private: it disappears only off the
residue of the first post and under the explicit grid-private support condition.
-/

namespace SkewExistenceAyb.History

open Finset
open SkewGluing SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField}

/-- Sum of all direct-score contributions to the actual regular terminal test. -/
noncomputable def earlyScore (X Y : ℕ → ℕ → HField)
    (n a R s κ y b : ℕ) : HField :=
  ∑ l ∈ Icc a R, if y < l then X (y * s) ((l - y) * s) *
    (cycleY Y n (κ + (R - l) * s) ((b : ℤ) - ((l - y) * s : ℕ)) -
      cycleY Y n (κ + (R - l) * s) b) else 0

/-- At this cost every physical nonzero pair has a grid leg.  Low-only
support implies this but is deliberately not conflated with it. -/
def GridPrivateAt (X : ℕ → ℕ → HField) (N R s κ : ℕ) : Prop :=
  ∀ I J, I + J = R * s + κ → I ≤ N → J ≤ N → X I J ≠ 0 → s ∣ I ∨ s ∣ J

/-- A genuinely low/unprotected-only first cost.  This is a support
alternative, not a choice of high protected arguments. -/
def LowOnlyAt (X : ℕ → ℕ → HField) (N R s L κ : ℕ) : Prop :=
  ∀ I J, I + J = R * s + κ → I ≤ N → J ≤ N → X I J ≠ 0 →
    (s ∣ I ∧ ¬HighArg L R (I / s)) ∨ (s ∣ J ∧ ¬HighArg L R (J / s))

theorem low_only_grid_private {R s L κ : ℕ} (low : LowOnlyAt X N R s L κ) :
    GridPrivateAt X N R s κ := by
  intro I J sum IN JN active
  rcases low I J sum IN JN active with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- A nonzero proper grid post in the low-only alternative is genuinely at a
low or unprotected grid argument, with its actual mate private. -/
theorem low_only_active_grid_witness {R s γ κ L y : ℕ}
    (s0 : 0 < s) (κ0 : 0 < κ) (κs : κ < s)
    (NR : N = R * s + γ) (y0 : 0 < y) (yR : y ≤ R)
    (low : LowOnlyAt X N R s L κ)
    (active : X (y * s) (R * s + κ - y * s) ≠ 0) :
    (y ≤ L ∨ (L ∣ y ∧ y ≤ R - L)) ∧ ¬s ∣ R * s + κ - y * s := by
  have yN : y * s ≤ N := by
    have := Nat.mul_le_mul_right s yR
    omega
  have ys : s ≤ y * s := by nlinarith
  have ytotal : y * s ≤ R * s + κ := by
    have := Nat.mul_le_mul_right s yR
    omega
  have mateN : R * s + κ - y * s ≤ N := by omega
  have sum : y * s + (R * s + κ - y * s) = R * s + κ := by omega
  have privateMate := first_post_grid_mate_private κ0 κs sum (dvd_mul_left s y)
  have choices := low (y * s) (R * s + κ - y * s) sum yN mateN active
  rcases choices with h | h
  · have notHigh : ¬HighArg L R y := by
      simpa [Nat.mul_comm, Nat.mul_div_cancel_left y s0] using h.2
    exact ⟨not_high_iff_low.mp notHigh, privateMate⟩
  · exact (privateMate h.1).elim

/-- Off the cost residue, a private leg has no post when first-cost support is
grid-private.  The mate is proved physical rather than discarded by padding. -/
theorem private_post_zero_off_cost {R s γ κ I : ℕ} (κs : κ < s)
    (NR : N = R * s + γ) (support : GridPrivateAt X N R s κ)
    (IN : I ≤ N) (lower : s ≤ I) (privateI : ¬s ∣ I) (residue : I % s ≠ κ) :
    postCoeff X R s κ I = 0 := by
  unfold postCoeff
  split_ifs with fit
  swap
  · rfl
  by_contra active
  have mateN : R * s + κ - I ≤ N := by omega
  have mate : s ∣ R * s + κ - I :=
    (support I (R * s + κ - I) (by omega) IN mateN active).resolve_left privateI
  have md := congrArg (fun x : ℕ => x % s)
    (show I + (R * s + κ - I) = R * s + κ by omega)
  have : I % s = κ := by
    simpa [Nat.add_mod, Nat.mod_eq_zero_of_dvd mate, Nat.mod_eq_of_lt κs] using md
  exact residue this

/-- A concrete regular triple has all the data consumed by the fitted row. -/
def FittedRegular (N n R s _γ κ y b c : ℕ) : Prop :=
  y * s + b + c = R * s + (n + κ) ∧
  y * s ≤ N ∧ b ≤ N ∧ c ≤ N ∧ ¬s ∣ b ∧ ¬s ∣ c ∧
  s ≤ y * s ∧ s ≤ b ∧ s ≤ c

/-- Two genuine fitted triples give the exact paired test, keeping all three
post-leg differences.  In particular this needs no cyclic completion. -/
theorem paired_fitted_tests
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ κ y b₀ c₀ b₁ c₁ : ℕ}
    (s0 : 0 < s) (γs : γ < s) (γκ : γ < κ) (κs : κ ≤ s)
    (NR : N = R * s + γ) (am : a * s = m)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ)
    (t₀ : FittedRegular N n R s γ κ y b₀ c₀)
    (t₁ : FittedRegular N n R s γ κ y b₁ c₁) :
    earlyScore X Y n a R s κ y b₀ - earlyScore X Y n a R s κ y b₁ =
      (firstPostLeg X Y n R s κ (y * s) b₀ - firstPostLeg X Y n R s κ (y * s) b₁) +
      (firstPostLeg X Y n R s κ b₀ c₀ - firstPostLeg X Y n R s κ b₁ c₁) +
      (firstPostLeg X Y n R s κ c₀ ((y * s : ℕ) : ℤ) -
        firstPostLeg X Y n R s κ c₁ ((y * s : ℕ) : ℤ)) := by
  obtain ⟨sum₀, yN₀, bN₀, cN₀, pb₀, pc₀, yb₀, bb₀, cb₀⟩ := t₀
  obtain ⟨sum₁, yN₁, bN₁, cN₁, pb₁, pc₁, yb₁, bb₁, cb₁⟩ := t₁
  have e₀ := first_all_post_fitted_row H s0 γs γκ κs NR am sum₀ grid pb₀ pc₀ yN₀ bN₀ cN₀ first yb₀ bb₀ cb₀
  have e₁ := first_all_post_fitted_row H s0 γs γκ κs NR am sum₁ grid pb₁ pc₁ yN₁ bN₁ cN₁ first yb₁ bb₁ cb₁
  change earlyScore X Y n a R s κ y b₀ = _ at e₀
  change earlyScore X Y n a R s κ y b₁ = _ at e₁
  rw [e₀, e₁]
  ring

/-- On a regular phase where neither private residue is the post residue, the
two private post legs vanish in both tests; the grid post remains explicit. -/
theorem paired_tests_off_cost
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ κ y b₀ c₀ b₁ c₁ : ℕ}
    (s0 : 0 < s) (γs : γ < s) (γκ : γ < κ) (κs : κ < s)
    (NR : N = R * s + γ) (am : a * s = m)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) (support : GridPrivateAt X N R s κ)
    (t₀ : FittedRegular N n R s γ κ y b₀ c₀)
    (t₁ : FittedRegular N n R s γ κ y b₁ c₁)
    (rb₀ : b₀ % s ≠ κ) (rc₀ : c₀ % s ≠ κ)
    (rb₁ : b₁ % s ≠ κ) (rc₁ : c₁ % s ≠ κ) :
    earlyScore X Y n a R s κ y b₀ - earlyScore X Y n a R s κ y b₁ =
      firstPostLeg X Y n R s κ (y * s) b₀ - firstPostLeg X Y n R s κ (y * s) b₁ := by
  have z₀ := private_post_zero_off_cost κs NR support t₀.2.2.1 t₀.2.2.2.2.2.2.2.1 t₀.2.2.2.2.1 rb₀
  have w₀ := private_post_zero_off_cost κs NR support t₀.2.2.2.1 t₀.2.2.2.2.2.2.2.2 t₀.2.2.2.2.2.1 rc₀
  have z₁ := private_post_zero_off_cost κs NR support t₁.2.2.1 t₁.2.2.2.2.2.2.2.1 t₁.2.2.2.2.1 rb₁
  have w₁ := private_post_zero_off_cost κs NR support t₁.2.2.2.1 t₁.2.2.2.2.2.2.2.2 t₁.2.2.2.2.2.1 rc₁
  have row := paired_fitted_tests H s0 γs γκ κs.le NR am grid first t₀ t₁
  simp only [firstPostLeg, z₀, w₀, z₁, w₁, zero_mul, sub_self, add_zero] at row
  exact row

/-- A positive early remainder of at least four always has a regular split
whose two residues both avoid the first-cost residue. -/
theorem off_cost_positive_split {s κ T : ℕ} (Ts : T < s) (T4 : 4 ≤ T) :
    ∃ τ σ, 0 < τ ∧ τ < s ∧ 0 < σ ∧ σ < s ∧ τ + σ = T ∧ τ ≠ κ ∧ σ ≠ κ := by
  by_cases h : κ = 1 ∨ κ + 1 = T
  · refine ⟨2, T - 2, ?_⟩
    rcases h with h | h <;> omega
  · refine ⟨1, T - 1, ?_⟩
    omega

/-- In the strict early case, the true remainder is short; when it is at
least four the preceding regular phase exists without an extra fit axiom. -/
theorem early_off_cost_split {R s γ e κ : ℕ} (R0 : 0 < R)
    (NR : N = R * s + γ) (nN : n + e = N) (_es : e < s)
    (early : n + κ < R * s) (wide : 4 ≤ s + γ + κ - e) :
    ∃ τ σ, 0 < τ ∧ τ < s ∧ 0 < σ ∧ σ < s ∧
      n + κ = (R - 1) * s + τ + σ ∧ τ ≠ κ ∧ σ ≠ κ := by
  have step : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have Tshort : s + γ + κ - e < s := by omega
  obtain ⟨τ, σ, τ0, τs, σ0, σs, sum, τκ, σκ⟩ :=
    off_cost_positive_split Tshort wide
  exact ⟨τ, σ, τ0, τs, σ0, σs, by omega, τκ, σκ⟩

/-- The small early remainder is a separate branch, not an implicit
regular-phase hypothesis. -/
theorem early_remainder_cases {s γ e κ : ℕ} (es : e < s) :
    4 ≤ s + γ + κ - e ∨ 1 ≤ s + γ + κ - e ∧ s + γ + κ - e ≤ 3 := by
  omega

/-- Remainder one has no split into two positive regular residues. -/
theorem remainder_one_no_regular_split :
    ¬∃ τ σ : ℕ, 0 < τ ∧ 0 < σ ∧ τ + σ = 1 := by
  rintro ⟨τ, σ, τ0, σ0, sum⟩
  omega

/-- Two adjacent actual starts in the short regular phase.  The condition
`2 ≤ y < R` leaves both private exponents at least `s` at both starts. -/
theorem early_adjacent_fitted {R s γ κ y τ σ : ℕ}
    (s0 : 0 < s) (NR : N = R * s + γ) (y2 : 2 ≤ y) (yR : y < R)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (split : n + κ = (R - 1) * s + τ + σ) :
    FittedRegular N n R s γ κ y ((R - 2) * s + τ) ((R - y + 1) * s + σ) ∧
    FittedRegular N n R s γ κ y ((R - 1) * s + τ) ((R - y) * s + σ) := by
  have second := early_regular_triple s0 NR (show 0 < y by omega) yR τ0 τs σ0 σs split
  have bstep : (R - 2) * s + s = (R - 1) * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have cstep : (R - y) * s + s = (R - y + 1) * s := by rw [Nat.succ_mul]
  have lowerB : s ≤ (R - 2) * s := by
    have := Nat.mul_le_mul_right s (show 1 ≤ R - 2 by omega)
    simpa using this
  have lowerC : s ≤ (R - y) * s := by
    have := Nat.mul_le_mul_right s (show 1 ≤ R - y by omega)
    simpa using this
  have boundC : (R - y + 1) * s ≤ (R - 1) * s :=
    Nat.mul_le_mul_right s (by omega)
  have boundRs : (R - 1) * s + s = R * s := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have pb : ¬s ∣ (R - 2) * s + τ := by
    intro d
    have : s ∣ τ := (Nat.dvd_add_right (dvd_mul_left s (R - 2))).1 d
    exact (Nat.not_dvd_of_pos_of_lt τ0 τs) this
  have pc : ¬s ∣ (R - y + 1) * s + σ := by
    intro d
    have : s ∣ σ := (Nat.dvd_add_right (dvd_mul_left s (R - y + 1))).1 d
    exact (Nat.not_dvd_of_pos_of_lt σ0 σs) this
  rcases second with ⟨sum, yN, bN, cN, pb1, pc1, yb, bb, cb⟩
  constructor
  · exact ⟨by omega, yN, by omega, by omega, pb, pc, yb, by omega, by omega⟩
  · exact ⟨sum, yN, bN, cN, pb1, pc1, yb, bb, cb⟩

/-- The concrete adjacent phase tests, with the two private legs eliminated
only when both residues avoid the first-post residue. -/
theorem early_adjacent_off_cost
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ κ y τ σ : ℕ}
    (s0 : 0 < s) (γs : γ < s) (γκ : γ < κ) (κs : κ < s)
    (NR : N = R * s + γ) (am : a * s = m) (y2 : 2 ≤ y) (yR : y < R)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (τκ : τ ≠ κ) (σκ : σ ≠ κ)
    (split : n + κ = (R - 1) * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) (support : GridPrivateAt X N R s κ) :
    let b₀ := (R - 2) * s + τ
    let b₁ := (R - 1) * s + τ
    earlyScore X Y n a R s κ y b₀ - earlyScore X Y n a R s κ y b₁ =
      firstPostLeg X Y n R s κ (y * s) b₀ - firstPostLeg X Y n R s κ (y * s) b₁ := by
  obtain ⟨t₀, t₁⟩ := early_adjacent_fitted s0 NR y2 yR τ0 τs σ0 σs split
  apply paired_tests_off_cost H s0 γs γκ κs NR am grid first support t₀ t₁
  · simpa [Nat.add_mod, Nat.mod_eq_of_lt τs] using τκ
  · simpa [Nat.add_mod, Nat.mod_eq_of_lt σs] using σκ
  · simpa [Nat.add_mod, Nat.mod_eq_of_lt τs] using τκ
  · simpa [Nat.add_mod, Nat.mod_eq_of_lt σs] using σκ

/-- The first scalar relation left by the adjacent test.  The linked-score
hypothesis is local, on the true two starts and their shifted landings; it is
not a completed cycle.  The active coefficient is the genuine low post. -/
theorem linked_scores_force_post_increment
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ κ y b₀ c₀ b₁ c₁ : ℕ}
    (s0 : 0 < s) (γs : γ < s) (γκ : γ < κ) (κs : κ < s)
    (NR : N = R * s + γ) (am : a * s = m)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) (support : GridPrivateAt X N R s κ)
    (t₀ : FittedRegular N n R s γ κ y b₀ c₀)
    (t₁ : FittedRegular N n R s γ κ y b₁ c₁)
    (rb₀ : b₀ % s ≠ κ) (rc₀ : c₀ % s ≠ κ)
    (rb₁ : b₁ % s ≠ κ) (rc₁ : c₁ % s ≠ κ)
    (active : postCoeff X R s κ (y * s) ≠ 0)
    (linked : ∀ l ∈ Icc a R, y < l →
      cycleY Y n (κ + (R - l) * s) ((b₀ : ℤ) - ((l - y) * s : ℕ)) -
          cycleY Y n (κ + (R - l) * s) b₀ =
      cycleY Y n (κ + (R - l) * s) ((b₁ : ℤ) - ((l - y) * s : ℕ)) -
          cycleY Y n (κ + (R - l) * s) b₁) :
    cycleY Y n 0 b₀ - cycleY Y n 0 ((b₀ : ℤ) + y * s - R * s - κ) =
    cycleY Y n 0 b₁ - cycleY Y n 0 ((b₁ : ℤ) + y * s - R * s - κ) := by
  have eqscore : earlyScore X Y n a R s κ y b₀ = earlyScore X Y n a R s κ y b₁ := by
    unfold earlyScore
    apply sum_congr rfl
    intro l hl
    split_ifs with yl
    · rw [linked l hl yl]
    · rfl
  have row := paired_tests_off_cost H s0 γs γκ κs NR am grid first support t₀ t₁ rb₀ rc₀ rb₁ rc₁
  rw [eqscore, sub_self] at row
  unfold firstPostLeg at row
  have z : postCoeff X R s κ (y * s) *
      ((cycleY Y n 0 b₀ - cycleY Y n 0 ((b₀ : ℤ) + (y * s : ℕ) - R * s - κ)) -
       (cycleY Y n 0 b₁ - cycleY Y n 0 ((b₁ : ℤ) + (y * s : ℕ) - R * s - κ))) = 0 := by
    linear_combination -row
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left active)
  simpa only [Nat.cast_mul] using eq

/-- On an actual active low-only grid post, the adjacent early test forces
the leading-increment equality whenever the earlier linked-score differences
agree at those two real starts. -/
theorem early_adjacent_low_active_increment
    (H : ArrayFacts N m n (ent h.xM) X Y)
    {a R s γ κ L y τ σ : ℕ}
    (s0 : 0 < s) (γs : γ < s) (γκ : γ < κ) (κs : κ < s)
    (NR : N = R * s + γ) (am : a * s = m) (y2 : 2 ≤ y) (yR : y < R)
    (τ0 : 0 < τ) (τs : τ < s) (σ0 : 0 < σ) (σs : σ < s)
    (τκ : τ ≠ κ) (σκ : σ ≠ κ)
    (split : n + κ = (R - 1) * s + τ + σ)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (first : FirstAllPost X N R s γ κ) (low : LowOnlyAt X N R s L κ)
    (active : X (y * s) (R * s + κ - y * s) ≠ 0)
    (linked : ∀ l ∈ Icc a R, y < l →
      cycleY Y n (κ + (R - l) * s)
          ((((R - 2) * s + τ : ℕ) : ℤ) - ((l - y) * s : ℕ)) -
        cycleY Y n (κ + (R - l) * s) (((R - 2) * s + τ : ℕ) : ℤ) =
      cycleY Y n (κ + (R - l) * s)
          ((((R - 1) * s + τ : ℕ) : ℤ) - ((l - y) * s : ℕ)) -
        cycleY Y n (κ + (R - l) * s) (((R - 1) * s + τ : ℕ) : ℤ)) :
    let b₀ := (R - 2) * s + τ
    let b₁ := (R - 1) * s + τ
    cycleY Y n 0 b₀ - cycleY Y n 0 ((b₀ : ℤ) + y * s - R * s - κ) =
    cycleY Y n 0 b₁ - cycleY Y n 0 ((b₁ : ℤ) + y * s - R * s - κ) := by
  obtain ⟨t₀, t₁⟩ := early_adjacent_fitted s0 NR y2 yR τ0 τs σ0 σs split
  have active' : postCoeff X R s κ (y * s) ≠ 0 := by
    unfold postCoeff
    rw [ite_eq_left (by
      have := Nat.mul_le_mul_right s yR.le
      omega)]
    exact active
  apply linked_scores_force_post_increment H s0 γs γκ κs NR am grid first
    (low_only_grid_private low) t₀ t₁
  · simpa [Nat.add_mod, Nat.mod_eq_of_lt τs] using τκ
  · simpa [Nat.add_mod, Nat.mod_eq_of_lt σs] using σκ
  · simpa [Nat.add_mod, Nat.mod_eq_of_lt τs] using τκ
  · simpa [Nat.add_mod, Nat.mod_eq_of_lt σs] using σκ
  · exact active'
  · exact linked

end SkewExistenceAyb.History
