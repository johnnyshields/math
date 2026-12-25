/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMixedSplit

/-!
# Regular moving products on their full physical fitting range

The least moving-regular carrier is selected among actual fitting products, not among
nonzero carriers or cyclic completions.  If the initial split hits the `p`-axis, the mixed
split's one-period transfer gives a genuinely private split without changing its levels.
-/

namespace SkewExistenceAyb.CyclicPass

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- The least moving regular argument works on the entire fitting triangle, without a
first-period restriction.  Both other regular legs are paid as products by minimality,
not by asserting that their carriers are zero. -/
theorem final_regular_no_fitted_moving
    {X W : ℕ → ℕ → HField} {N p n d : ℕ}
    (skX : ∀ a b, X a b = -X b a)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (periodD : ∀ b, W 0 (b + d) = W 0 b)
    (periodP : ∀ b, W 0 (b + p) = W 0 b)
    (small : ∀ a, 0 < a → a < d → ¬ d ∣ a + n → carrierList X N n a = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (leastB : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (profile : ∀ a, 0 < a → a < N → ¬ d ∣ a → W 0 a = B a)
    (refl : Reflect W N)
    (equation : ∀ a b c, a + b + c + n = N →
      Admissible X N a → Admissible X N b → Admissible X N c →
      (a = 0 ∨ ¬ p ∣ a) → (b = 0 ∨ ¬ p ∣ b) → (c = 0 ∨ ¬ p ∣ c) →
      triple (carrierList X N) W n n a b c = 0) :
    ∀ c v, ¬ d ∣ c → ¬ p ∣ c → ¬ p ∣ v → c + v + n ≤ N →
      carrierList X N n c ≠ 0 → W 0 v = W 0 (v + c + n) := by
  classical
  by_contra notAll
  push Not at notAll
  obtain ⟨c, v, cd, cp, vp, fit, active, moved⟩ := notAll
  have c0 : 0 < c := by
    by_contra h
    have : c = 0 := by omega
    subst c
    exact cd (dvd_zero _)
  have ex : ∃ r, 0 < r ∧ ¬ d ∣ r ∧ ¬ p ∣ r ∧ ∃ b,
      ¬ p ∣ b ∧ r + b + n ≤ N ∧ carrierList X N n r ≠ 0 ∧
        W 0 b ≠ W 0 (b + r + n) := ⟨c, c0, cd, cp, v, vp, fit, active, moved⟩
  let r := Nat.find ex
  obtain ⟨r0, rd, rp, b, bp, bfit, ractive, bmoved⟩ := Nat.find_spec ex
  change W 0 b ≠ W 0 (b + r + n) at bmoved
  have shiftD : ¬ d ∣ r + n := by
    intro h
    apply bmoved
    simpa [Nat.add_assoc] using (periodic_of_dvd periodD h b).symm
  have shiftP : ¬ p ∣ r + n := by
    intro h
    apply bmoved
    simpa [Nat.add_assoc] using (periodic_of_dvd periodP h b).symm
  have b0 : 0 < b := by
    by_contra h
    have : b = 0 := by omega
    subst b
    exact bp (dvd_zero _)
  have rf : r + n < N := by omega
  have dr : d ≤ r := by
    by_contra h
    exact ractive (small r r0 (by omega) shiftD)
  have earlier : ∀ c v, 0 < c → c < r → ¬ d ∣ c → ¬ p ∣ c → ¬ p ∣ v →
      c + v + n ≤ N → carrierList X N n c ≠ 0 → W 0 v = W 0 (v + c + n) := by
    intro c v hc hcr hcd hcp hv hfit hactive
    by_contra hmove
    have ex' : 0 < c ∧ ¬ d ∣ c ∧ ¬ p ∣ c ∧ ∃ v,
        ¬ p ∣ v ∧ c + v + n ≤ N ∧ carrierList X N n c ≠ 0 ∧
          W 0 v ≠ W 0 (v + c + n) := ⟨hc, hcd, hcp, v, hv, hfit, hactive, hmove⟩
    exact (Nat.find_min' ex ex').not_gt hcr
  obtain ⟨j, k, hj, hk, hjk, hjd, hkd, hjp, hkp, hmove⟩ :=
    final_mixed_private_split hd h2 hdp dr rd B odd leastB
  let a := N - n - r
  have hs : a + j + k + n = N := by dsimp [a]; omega
  have ha0 : 0 < a := by dsimp [a]; omega
  have haoff : ¬ p ∣ a := by
    have h := off_axis_box_reflect pN (b := r + n) (by omega) shiftP
    simpa [a, Nat.sub_sub, Nat.add_comm] using h
  have Aa : Admissible X N a := admissible_of_strict strict pN (by omega) (Or.inr haoff)
  have Aj : Admissible X N j := admissible_of_strict strict pN (by omega) (Or.inr hjp)
  have Ak : Admissible X N k := admissible_of_strict strict pN (by omega) (Or.inr hkp)
  have hskew := carrier_skew_retime skX (B := N) (n := n) (u := n) (c := r)
    le_rfl (by omega)
  have ha : carrierList X N n a ≠ 0 := by
    dsimp [a]
    rw [hskew]
    simpa using ractive
  have paidJ : mv (carrierList X N) W n n j k = 0 := by
    by_cases z : carrierList X N n j = 0
    · simp [mv, z]
    · have e := earlier j k hj (by omega) hjd hjp hkp (by omega) z
      simp [mv, e]
  have paidK : mv (carrierList X N) W n n k a = 0 := by
    by_cases z : carrierList X N n k = 0
    · simp [mv, z]
    · have e := earlier k a hk (by omega) hkd hkp haoff (by omega) z
      simp [mv, e]
  have eqn := equation a j k hs Aa Aj Ak (Or.inr haoff) (Or.inr hjp) (Or.inr hkp)
  unfold triple at eqn
  rw [paidJ, paidK, add_zero, add_zero] at eqn
  have inc : W 0 j = W 0 (j + a + n) := by
    unfold mv at eqn
    simp only [Nat.sub_self] at eqn
    exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left ha)
  have ref := refl 0 k (by omega)
  have hidx : j + a + n = N - k := by omega
  rw [hidx] at inc
  have sum : W 0 j + W 0 k = 0 := by
    simp only [Nat.sub_zero] at ref
    linear_combination inc + ref
  rw [profile j hj (by omega) hjd, profile k hk (by omega) hkd] at sum
  exact hmove sum

/-- A measured initial private `d`-window determines the completed leading values at every
private position, without extrapolating any raw or joint physical entry. -/
theorem final_regular_profile_of_initial {W : ℕ → ℕ → HField} {d : ℕ}
    (hd : 0 < d) (period : ∀ b, W 0 (b + d) = W 0 b)
    (B : ZMod d → HField)
    (initial : ∀ a, 0 < a → a < d → W 0 a = B a) :
    ∀ a, ¬ d ∣ a → W 0 a = B a := by
  intro a hoff
  have rempos : 0 < a % d := by
    have h : a % d ≠ 0 := fun h => hoff (Nat.dvd_of_mod_eq_zero h)
    omega
  have hrem : a % d < d := Nat.mod_lt a hd
  have split : a % d + (a / d) * d = a := by
    simpa [Nat.mul_comm] using Nat.mod_add_div a d
  have e := periodic_mul period (a / d) (a % d)
  rw [split] at e
  rw [e, initial (a % d) rempos hrem]
  congr 1
  simp

/-- All regular products on the actual fitted box are paid.  The `d`-period is the intrinsic
least period of the actual completed grade-zero list, not an assumed period of the carrier. -/
theorem final_regular_fitted_no_moving {X Y : ℕ → ℕ → HField} {N p n d : ℕ}
    (F₀ : ℕ → HField)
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
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (leastB : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → fittedCompletion Y N p F₀ 0 a = B a)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ u < n, PositiveBox X (fittedCompletion Y N p F₀) N p n u) :
    ∀ c v, ¬ d ∣ c → ¬ p ∣ c → ¬ p ∣ v → c + v + n ≤ N →
      carrierList X N n c ≠ 0 →
        fittedCompletion Y N p F₀ 0 v = fittedCompletion Y N p F₀ 0 (v + c + n) := by
  have hp : 0 < p := by omega
  have per : ∀ b, fittedCompletion Y N p F₀ 0 (b + d) = fittedCompletion Y N p F₀ 0 b :=
    fun b => by simpa [periodD] using listPeriod_periodic (fittedCompletion Y N p F₀ 0) b
  have profile := final_regular_profile_of_initial hd per B initial
  apply final_regular_no_fitted_moving skX strict pN hd h2 hdp per
    (fittedCompletion_periodic Y N p F₀ 0) small B odd leastB
    (fun a _ _ h => profile a h) refl
  intro a b c hs Aa Ab Ac ha hb hc
  exact final_grade_zero_triple F₀ skX skY pol vY fitPeriod pN hp hs Aa Ab Ac ha hb hc
    x0 hzero base step positive

/-- The mixed grade-zero contradiction with regular payment constructed on the entire
physical fitting triangle rather than postulated. -/
theorem final_mixed_fitted_of_regular {X Y : ℕ → ℕ → HField} {N p n d D r : ℕ}
    (F₀ : ℕ → HField)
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
    (fit : r + n ≤ N) (width : D ≤ N - n - r) (dD : d ≤ D)
    (offShift : ¬ d ∣ r + n) (active : carrierList X N n r ≠ 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (leastB : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → fittedCompletion Y N p F₀ 0 a = B a)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ u < n, PositiveBox X (fittedCompletion Y N p F₀) N p n u) : False := by
  have per : ∀ b, fittedCompletion Y N p F₀ 0 (b + d) = fittedCompletion Y N p F₀ 0 b :=
    fun b => by simpa [periodD] using listPeriod_periodic (fittedCompletion Y N p F₀ 0) b
  have profile := final_regular_profile_of_initial hd per B initial
  have regular := final_regular_fitted_no_moving F₀ skX skY pol vY fitPeriod strict pN hd h2 hdp
    periodD small B odd leastB initial refl x0 hzero base step positive
  exact final_mixed_fitted_contradiction F₀ skX skY pol vY fitPeriod strict pN hd h2 hdp
    rpos rd rp fit width dD offShift active B odd leastB (fun a _ _ h => profile a h) refl regular x0 hzero base step
    positive

end SkewExistenceAyb.CyclicPass
