/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMinimum
import SkewExistenceAyb.CyclicPass.SmallRegularOpeningReads

/-!
# The regular split at grade zero

The primitive odd leading cycle supplies two positive private summands.  The actual skew
carrier then puts their sum opposite the least active carrier.  Joint omissions are not
identified with zeros.
-/

namespace SkewExistenceAyb.CyclicPass

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- A non-grid length at least `d` splits into two positive private lengths with a nonzero
sum of actual leading levels.  The omitted increments in the cycle argument are restored as
a pair by `small_opening_private_move`. -/
theorem final_regular_cycle_split {d r : ℕ} (hd : 0 < d) (hdr : d ≤ r) (off : ¬ d ∣ r)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0) :
    ∃ j k, 0 < j ∧ 0 < k ∧ j + k = r ∧ ¬ d ∣ j ∧ ¬ d ∣ k ∧ B j + B k ≠ 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  have rnz : (r : ZMod d) ≠ 0 := fun h => off ((ZMod.natCast_eq_zero_iff r d).mp h)
  let s := (-(r : ZMod d)).val
  have sd : s < d := ZMod.val_lt _
  have scast : (s : ZMod d) = -(r : ZMod d) := ZMod.natCast_zmod_val _
  have s0 : 0 < s := by
    have sn : s ≠ 0 := by
      intro h
      have := scast
      rw [h, Nat.cast_zero, zero_eq_neg] at this
      exact rnz this
    omega
  obtain ⟨j, hj, hjd, hshift, hm⟩ := small_opening_private_move hd s0 sd B odd least
  let k := r - j
  have jk : j + k = r := by dsimp [k]; omega
  have kh : (k : ZMod d) = (r : ZMod d) - j := by
    dsimp [k]
    rw [Nat.cast_sub (by omega)]
  have eq : ((j + s : ℕ) : ZMod d) = -(k : ZMod d) := by
    rw [Nat.cast_add, scast, kh]
    abel
  have hjoff : ¬ d ∣ j := Nat.not_dvd_of_pos_of_lt hj hjd
  have hkoff : ¬ d ∣ k := by
    intro h
    apply hshift
    rw [← ZMod.natCast_eq_zero_iff] at h ⊢
    rw [eq, h, neg_zero]
  have hm' : B (-(k : ZMod d)) ≠ B j := by
    rw [← eq]
    simpa only [Nat.cast_add] using hm
  refine ⟨j, k, hj, by dsimp [k]; omega, jk, hjoff, hkoff, ?_⟩
  rw [odd] at hm'
  intro zero
  apply hm'
  linear_combination -zero

/-- Select the least positive actual private carrier; the minimum is over carrier values,
not over a cyclic completion or a leading-list increment. -/
theorem final_least_private_carrier {X : ℕ → ℕ → HField} {N p n : ℕ}
    (existsCarrier : ∃ a, 0 < a ∧ ¬ p ∣ a ∧ carrierList X N n a ≠ 0) :
    ∃ r, 0 < r ∧ ¬ p ∣ r ∧ carrierList X N n r ≠ 0 ∧
      ∀ a, 0 < a → a < r → ¬ p ∣ a → carrierList X N n a = 0 := by
  classical
  let r := Nat.find existsCarrier
  obtain ⟨rpos, roff, rne⟩ := Nat.find_spec existsCarrier
  refine ⟨r, rpos, roff, rne, ?_⟩
  intro a ha har hoff
  by_contra hne
  exact (Nat.find_min' existsCarrier ⟨ha, hoff, hne⟩).not_gt har

/-- A least actual private carrier with a non-grid split length is impossible once the
fitted grade-zero triple is available.  Both other carriers are proved zero from strict
minimality before invoking `final_grade_zero_increment`. -/
theorem final_regular_split_contradiction
    {X : ℕ → ℕ → HField} {W : ℕ → ℕ → HField} {N p n d r : ℕ}
    (skX : ∀ a b, X a b = -X b a)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hdp : 2 * d ≤ p) (hd : 0 < d)
    (hrp : r < p) (hrd : ¬ d ∣ r) (hrshift : ¬ p ∣ r + n)
    (hactive : carrierList X N n r ≠ 0)
    (small : ∀ a, 0 < a → a < d → ¬ d ∣ a + n → carrierList X N n a = 0)
    (hrshiftD : ¬ d ∣ r + n)
    (leastCarrier : ∀ a, 0 < a → a < r → ¬ p ∣ a → carrierList X N n a = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (leastB : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (profile : ∀ a, 0 < a → a < p → ¬ d ∣ a → W 0 a = B a)
    (refl : Reflect W N)
    (equation : ∀ a b c, a + b + c + n = N →
      Admissible X N a → Admissible X N b → Admissible X N c →
      (a = 0 ∨ ¬ p ∣ a) → (b = 0 ∨ ¬ p ∣ b) → (c = 0 ∨ ¬ p ∣ c) →
      triple (carrierList X N) W n n a b c = 0) : False := by
  have rpos : 0 < r := by
    by_contra h
    have z : r = 0 := by omega
    subst r
    exact hrd (dvd_zero _)
  have dr : d ≤ r := by
    by_contra h
    exact hactive (small r rpos (by omega) hrshiftD)
  obtain ⟨j, k, hj, hk, hjk, hjd, hkd, hmove⟩ :=
    final_regular_cycle_split hd dr hrd B odd leastB
  have hjr : j < r := by omega
  have hkr : k < r := by omega
  have hjp : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt hj (by omega)
  have hkp : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk (by omega)
  let a := N - n - r
  have hs : a + j + k + n = N := by dsimp [a]; omega
  have haoff : ¬ p ∣ a := by
    have h := off_axis_box_reflect pN (b := r + n) (by omega) hrshift
    simpa [a, Nat.sub_sub, Nat.add_comm] using h
  have Aa : Admissible X N a := admissible_of_strict strict pN (by omega) (Or.inr haoff)
  have Aj : Admissible X N j := admissible_of_strict strict pN (by omega) (Or.inr hjp)
  have Ak : Admissible X N k := admissible_of_strict strict pN (by omega) (Or.inr hkp)
  have hja := leastCarrier j hj hjr hjp
  have hka := leastCarrier k hk hkr hkp
  have hskew := carrier_skew_retime skX (B := N) (n := n) (u := n) (c := r)
    le_rfl (by omega)
  have ha : carrierList X N n a ≠ 0 := by
    dsimp [a]
    rw [hskew]
    simpa using hactive
  have eqn := equation a j k hs Aa Aj Ak (Or.inr haoff) (Or.inr hjp) (Or.inr hkp)
  have inc := final_grade_zero_increment eqn hja hka ha
  have ref := refl 0 k (by omega)
  have hidx : j + a + n = N - k := by omega
  rw [hidx] at inc
  have sum : W 0 j + W 0 k = 0 := by
    simp only [Nat.sub_zero] at ref
    linear_combination inc + ref
  rw [profile j hj (by omega) hjd, profile k hk (by omega) hkd] at sum
  exact hmove sum

/-- The same contradiction on the actual fitted coefficient box.  The positive-grade
family is exactly the output of `physical_positive_descent_canonical`; no grade-zero
individual joint values are filled in. -/
theorem final_regular_fitted_contradiction {X Y : ℕ → ℕ → HField} {N p n d r : ℕ}
    (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (wide : 4 * p ≤ N) (hn : 2 * n ≤ p)
    (hdp : 2 * d ≤ p) (hd : 0 < d)
    (hrp : r < p) (hrd : ¬ d ∣ r) (hrshift : ¬ p ∣ r + n)
    (hactive : carrierList X N n r ≠ 0)
    (small : ∀ a, 0 < a → a < d → ¬ d ∣ a + n → carrierList X N n a = 0)
    (hrshiftD : ¬ d ∣ r + n)
    (leastCarrier : ∀ a, 0 < a → a < r → ¬ p ∣ a → carrierList X N n a = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (leastB : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (profile : ∀ a, 0 < a → a < p → ¬ d ∣ a →
      fittedCompletion Y N p F₀ 0 a = B a)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ u < n, PositiveBox X (fittedCompletion Y N p F₀) N p n u) : False := by
  have hp : 0 < p := by omega
  apply final_regular_split_contradiction skX strict pN wide hn hdp hd hrp hrd hrshift
    hactive small hrshiftD leastCarrier B odd leastB profile refl
  intro a b c hs Aa Ab Ac ha hb hc
  exact final_grade_zero_triple F₀ skX skY pol vY fitPeriod pN hp hs Aa Ab Ac ha hb hc
    x0 hzero base step positive

/-- Combine ordinary small zeros with the checked actual exceptional-zero producer.  The
ordinary premise covers exactly the complement of the stated exceptional geometry; no
classification of the geometry is assumed to follow merely from coequalness. -/
theorem final_small_zeros_from_actual {F G : Diagram} {N p n d D Q L m T : ℕ}
    (h : Coequal F G N) {θ : PowerSeries HField} (F₀ : ℕ → HField)
    (hθ : PowerSeries.constantCoeff θ = 1)
    (hD : 0 < D) (low : ∀ k < D, uA h.left k = uA h.right k)
    (ne : uA h.left D ≠ uA h.right D)
    (strict : ∀ a b, a + b < N →
      substXY (PowerSeries.X * θ) (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (leading : ∀ a, a ≤ N →
      substXY (PowerSeries.X * θ) (ent h.xM) a (N - a) ≠ 0 → d ∣ a)
    (hm : MinWeight (carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N)
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀) n p)
    (hd : listPeriod
      (fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0) = d)
    (hdp : d ∣ p) (hn : 2 * n ≤ p) (h2 : 2 * d ≤ p) (wideN : 4 * p ≤ N)
    (hDQ : D < Q)
    (below : ∀ a b, a + b < N → substXY (PowerSeries.X * θ) (ent h.turn.xM) a b = 0)
    (pos : IsPositiveItem (wordX F) (wordY F) Q (Q + L))
    (wide : p ≤ L) (endfit : Q + L < N)
    (Qm : Q ≤ m) (mN : m < N)
    (active : substXY (PowerSeries.X * θ) (ent h.xM) Q (m - Q) ≠ 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ T → z + (b + p) ≤ N →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N z b)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b =
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 (b + p) =
        oppositeList (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N 0 b)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ v, (∀ x, B (x + v) = B x) → v = 0)
    (profile : ∀ b, 0 < b → b < N → (b < L ∨ Q < b ∧ b < Q + L) → ¬ d ∣ b →
      fittedCompletion (substXY (PowerSeries.X * θ) (ent h.turn.xM)) N p F₀ 0 b = -B b)
    (ordinary : ∀ a, 0 < a → a < d → ¬ d ∣ a + n →
      (¬ ∃ t, a + n = D + t ∧ 0 < t ∧ t < a ∧ t < n ∧ t ≤ T) →
      carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N n a = 0) :
    ∀ a, 0 < a → a < d → ¬ d ∣ a + n →
      carrierList (substXY (PowerSeries.X * θ) (ent h.xM)) N n a = 0 := by
  intro a ha had hoff
  by_cases ex : ∃ t, a + n = D + t ∧ 0 < t ∧ t < a ∧ t < n ∧ t ≤ T
  · obtain ⟨t, place, ht, hta, htn, htT⟩ := ex
    have hfitN : D + t ≤ N := by have w := wideN; omega
    apply small_reads_exceptional_zero h F₀ hθ hD low ne strict leading hm hd hdp had hn h2
      place ht htn (by omega) hfitN hDQ below pos wide endfit Qm mN active
      (fun z b hz hzt hf => fitPeriod z b hz (by omega) hf) base step B odd least profile
  · exact ordinary a ha had hoff ex

end SkewExistenceAyb.CyclicPass
