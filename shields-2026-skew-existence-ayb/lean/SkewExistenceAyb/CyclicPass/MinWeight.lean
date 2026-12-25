/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.Weights
import SkewExistenceAyb.CyclicPass.Link
import SkewExistenceAyb.CyclicPass.SingularWindow
import SkewExistenceAyb.CyclicPass.RegularWindow

/-!
# Minimum weight and the singular descent

The minimum is taken over actual carrier entries and actual failures of translation invariance.
The finite lcm is built from supplied least periods of the individual lists. The third leg of the
singular window is then discharged using the weight and the true `p`-period, not a period of the
lower sum in the regular argument.
-/

namespace SkewExistenceAyb.CyclicPass

open SkewExistenceAyb.Shifted

variable {K : Type*} [Field K]

/-- A weight witnessed by a nonzero, off-axis carrier and a genuinely moving list. -/
def WeightWitness (x W : ℕ → ℕ → K) (p n : ℕ) : Prop :=
  ∃ u c z b, x u c ≠ 0 ∧ ¬ p ∣ c ∧ ¬ p ∣ c + u ∧
    W z (b + (c + u)) ≠ W z b ∧ n = u + z

/-- An actual least witnessed weight satisfies the invariant used in the descent. -/
theorem minimum_weight {x W : ℕ → ℕ → K} {p : ℕ}
    (hex : ∃ n, WeightWitness x W p n) :
    ∃ n, WeightWitness x W p n ∧ MinWeight x W n p := by
  classical
  let n := Nat.find hex
  refine ⟨n, Nat.find_spec hex, ?_⟩
  intro u c hu hx hc hs z hz b
  by_contra h
  have hw : WeightWitness x W p (u + z) := ⟨u, c, z, b, hx, hc, hs, h, rfl⟩
  have hle := Nat.find_min' hex hw
  dsimp [n] at *
  omega

/-- The same minimum for the actual carrier and opposite lists of the box. -/
theorem box_minimum_weight {X Y : ℕ → ℕ → HField} {B p : ℕ}
    (hex : ∃ n, WeightWitness (carrierList X B) (oppositeList Y B) p n) :
    ∃ n, WeightWitness (carrierList X B) (oppositeList Y B) p n ∧
      MinWeight (carrierList X B) (oppositeList Y B) n p :=
  minimum_weight hex

/-- The minimizing carrier is an admissible box position under the strict-support criterion.
The range condition is stated explicitly: the raw natural-indexed matrix has no automatic
zero-completion outside the box. -/
theorem admissible_box_minimum {X Y : ℕ → ℕ → HField} {B p : ℕ}
    (strict : ∀ a b, a + b < B → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pB : p ∣ B) (inBox : ∀ u c, carrierList X B u c ≠ 0 → c ≤ B)
    (hex : ∃ n, WeightWitness (carrierList X B) (oppositeList Y B) p n) :
    ∃ n u c z b, MinWeight (carrierList X B) (oppositeList Y B) n p ∧
      Admissible X B c ∧ carrierList X B u c ≠ 0 ∧ ¬ p ∣ c ∧ ¬ p ∣ c + u ∧
      oppositeList Y B z (b + (c + u)) ≠ oppositeList Y B z b ∧ n = u + z := by
  obtain ⟨n, ⟨u, c, z, b, hx, hc, hs, hw, hn⟩, hm⟩ := box_minimum_weight hex
  exact ⟨n, u, c, z, b, hm, admissible_of_strict strict pB (inBox u c hx) (Or.inr hc),
    hx, hc, hs, hw, hn⟩

/-- The one-place left shift of a list. -/
def listShift {α : Type*} (f : ℕ → α) : ℕ → α := fun b => f (b + 1)

omit [Field K] in
/-- Iterating the list shift really is translation of the argument. -/
theorem listShift_iterate {α : Type*} (f : ℕ → α) (s b : ℕ) :
    (listShift^[s] f) b = f (b + s) := by
  induction s generalizing b with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    change (listShift^[s] f) (b + 1) = _
    rw [ih]
    congr 1
    omega

/-- The intrinsic least period of a list, zero when it has no positive period. -/
noncomputable def listPeriod {α : Type*} (f : ℕ → α) : ℕ :=
  Function.minimalPeriod listShift f

omit [Field K] in
/-- Every actual period is divisible by the intrinsic least period. -/
theorem listPeriod_dvd {α : Type*} (f : ℕ → α) {s : ℕ}
    (h : ∀ b, f (b + s) = f b) : listPeriod f ∣ s := by
  apply Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
  change listShift^[s] f = f
  funext b
  rw [listShift_iterate]
  exact h b

omit [Field K] in
/-- The intrinsic least period is itself an actual translation period. -/
theorem listPeriod_periodic {α : Type*} (f : ℕ → α) (b : ℕ) :
    f (b + listPeriod f) = f b := by
  calc
    f (b + listPeriod f) = (listShift^[listPeriod f] f) b :=
      (listShift_iterate f _ b).symm
    _ = f b := congrFun (Function.iterate_minimalPeriod (f := listShift) (x := f)) b

/-- A positive period makes the intrinsic least period positive. -/
theorem listPeriod_pos {α : Type*} (f : ℕ → α) {p : ℕ} (hp : 0 < p)
    (hper : ∀ b, f (b + p) = f b) : 0 < listPeriod f := by
  have h : Function.IsPeriodicPt listShift p f := by
    change listShift^[p] f = f
    funext b
    rw [listShift_iterate, hper]
  exact h.minimalPeriod_pos hp

/-- Partial lcm of the actual least periods below grade `z`. -/
def periodLCM (period : ℕ → ℕ) (z : ℕ) : ℕ :=
  (Finset.range z).lcm period

omit [Field K] in
/-- If each supplied period divides every translation preserving that list, their partial lcm
  divides every translation preserving all earlier lists. -/
theorem periodLCM_dvd (W : ℕ → ℕ → K) (period : ℕ → ℕ)
    (least : ∀ z s, (∀ b, W z (b + s) = W z b) → period z ∣ s) :
    ∀ z s, (∀ z' < z, ∀ b, W z' (b + s) = W z' b) → periodLCM period z ∣ s := by
  intro z s h
  apply Finset.lcm_dvd
  intro i hi
  exact least i s (h i (Finset.mem_range.mp hi))

omit [Field K] in
/-- The partial lcm can be instantiated canonically, without a period-divisibility hypothesis. -/
theorem actual_periodLCM_dvd (W : ℕ → ℕ → K) :
    ∀ z s, (∀ z' < z, ∀ b, W z' (b + s) = W z' b) →
      periodLCM (fun i => listPeriod (W i)) z ∣ s :=
  periodLCM_dvd W _ (fun z _ h => listPeriod_dvd (W z) h)

/-- An lcm of positive periods is positive, including the empty lcm. -/
theorem periodLCM_pos (period : ℕ → ℕ) (positive : ∀ z, 0 < period z) (n : ℕ) :
    0 < periodLCM period n := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro z hz
  exact Nat.ne_of_gt (positive z)

/-- Earlier partial lcms divide later partial lcms. -/
theorem periodLCM_mono (period : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    periodLCM period a ∣ periodLCM period b := by
  apply Finset.lcm_dvd
  intro i hi
  exact Finset.dvd_lcm (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hab))

/-- Each grade below a partial lcm has its own intrinsic period dividing that lcm. -/
theorem period_dvd_periodLCM (period : ℕ → ℕ) {z v : ℕ} (hv : v < z) :
    period v ∣ periodLCM period z :=
  Finset.dvd_lcm (Finset.mem_range.mpr hv)

/-- If every proper divisor step has a growth source before that step, the partial lcm at any
positive grade below `p` exceeds the grade. -/
theorem periodLCM_growth (period : ℕ → ℕ) {p : ℕ} (positive : ∀ z, 0 < period z)
    (perioddiv : ∀ z, period z ∣ p)
    (source : ∀ d, 0 < d → d < p → d ∣ p → ∃ z < d, ¬ period z ∣ d) :
    ∀ n, 0 < n → n < p → n < periodLCM period n := by
  intro n hn hnp
  by_contra h
  have hle : periodLCM period n ≤ n := by omega
  have hnz : periodLCM period n ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro z hz
    exact Nat.ne_of_gt (positive z)
  have hpos : 0 < periodLCM period n := Nat.pos_of_ne_zero hnz
  have hdp : periodLCM period n ∣ p := by
    apply Finset.lcm_dvd
    intro z hz
    exact perioddiv z
  obtain ⟨z, hz, hnd⟩ := source _ hpos (by omega) hdp
  apply hnd
  exact Finset.dvd_lcm (Finset.mem_range.mpr (by omega))

/-- Finite stabilization forces a genuinely moving grade for an age-zero off-axis carrier.
The displayed stabilization equality concerns actual global list periods. -/
theorem age_zero_produces_minimum {x W : ℕ → ℕ → K} {p T c : ℕ}
    (hx : x 0 c ≠ 0) (hc : ¬ p ∣ c) (hT : T ≤ p)
    (stable : periodLCM (fun z => listPeriod (W z)) T = p)
    (base : ∀ c, x 0 c ≠ 0 → ∀ b, W 0 (b + c) = W 0 b)
    (growth : ∀ n, 0 < n → n < p →
      n < periodLCM (fun z => listPeriod (W z)) n) :
    ∃ n, WeightWitness x W p n ∧ MinWeight x W n p ∧ 0 < n ∧ n < p ∧
      n < periodLCM (fun z => listPeriod (W z)) n ∧
      periodLCM (fun z => listPeriod (W z)) n ∣ c := by
  classical
  have moving : ∃ z < T, ∃ b, W z (b + c) ≠ W z b := by
    by_contra h
    push Not at h
    have hd := actual_periodLCM_dvd W T c h
    rw [stable] at hd
    exact hc hd
  obtain ⟨z, hz, b, hb⟩ := moving
  have hex : ∃ n, WeightWitness x W p n := by
    refine ⟨z, 0, c, z, b, hx, hc, ?_, ?_, by omega⟩
    · simpa using hc
    · simpa using hb
  obtain ⟨n, hw, hm⟩ := minimum_weight hex
  have hnz : n ≠ 0 := by
    intro hn
    obtain ⟨u, d, v, q, hxd, _, _, hmove, he⟩ := hw
    have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    subst u
    subst v
    apply hmove
    simpa using base d hxd q
  have hnle : n ≤ z := by
    by_contra hn
    have hp0 := hm 0 c (by omega) hx hc (by simpa using hc) z (by omega) b
    exact hb (by simpa using hp0)
  have hnpos : 0 < n := Nat.pos_of_ne_zero hnz
  have hnp : n < p := by omega
  have hcL : periodLCM (fun z => listPeriod (W z)) n ∣ c := by
    apply actual_periodLCM_dvd W
    intro j hj q
    have h := hm 0 c (by omega) hx hc (by simpa using hc) j (by omega) q
    simpa using h
  exact ⟨n, hw, hm, hnpos, hnp, growth n hnpos hnp, hcL⟩

/-- The age-zero witness also makes the intermediate lcm a proper divisor of `p`. -/
theorem age_zero_produces_short_minimum {x W : ℕ → ℕ → K} {p T c : ℕ}
    (hx : x 0 c ≠ 0) (hc : ¬ p ∣ c) (hT : T ≤ p)
    (stable : periodLCM (fun z => listPeriod (W z)) T = p)
    (base : ∀ c, x 0 c ≠ 0 → ∀ b, W 0 (b + c) = W 0 b)
    (growth : ∀ n, 0 < n → n < p →
      n < periodLCM (fun z => listPeriod (W z)) n)
    (hp : ∀ z b, W z (b + p) = W z b) :
    ∃ n, WeightWitness x W p n ∧ MinWeight x W n p ∧ 0 < n ∧
      n < periodLCM (fun z => listPeriod (W z)) n ∧
      2 * periodLCM (fun z => listPeriod (W z)) n ≤ p ∧
      periodLCM (fun z => listPeriod (W z)) n ∣ c := by
  obtain ⟨n, hw, hm, hn, hnp, hLn, hcL⟩ :=
    age_zero_produces_minimum hx hc hT stable base growth
  have hLp : periodLCM (fun z => listPeriod (W z)) n ∣ p :=
    actual_periodLCM_dvd W n p (fun z _ => hp z)
  have hne : periodLCM (fun z => listPeriod (W z)) n ≠ p := by
    intro he
    apply hc
    rwa [he] at hcL
  obtain ⟨k, hk⟩ := hLp
  have hk2 : 2 ≤ k := by
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      cases k with
      | zero => simp at hk; exact (hne hk.symm).elim
      | succ k => omega
  refine ⟨n, hw, hm, hn, hLn, ?_, hcL⟩
  nlinarith

/-- Skewness retimes the opposite carrier position from the remaining length `B-n-c`
to the current partner at `c + (n-u)`. -/
theorem carrier_skew_retime {X : ℕ → ℕ → HField} {B n u c : ℕ}
    (skX : ∀ i j, X i j = -X j i) (hu : u ≤ n) (fit : c + n ≤ B) :
    carrierList X B u (B - n - c) =
      -carrierList X B u (c + (n - u)) := by
  unfold carrierList
  rw [show B - (B - n - c) = c + n by omega,
    show B - n - c + u = B - (c + (n - u)) by omega,
    show c + (n - u) + u = c + n by omega, skX]

/-- Both ends of an actual skew carrier have the divisibility forced by the minimum, provided
  both positions and shifts are off the carrier axis. -/
theorem carrier_and_reflection_dvd {X Y : ℕ → ℕ → HField} {B n p u c : ℕ}
    (skX : ∀ i j, X i j = -X j i)
    (hm : MinWeight (carrierList X B) (oppositeList Y B) n p)
    (period : ℕ → ℕ)
    (least : ∀ z s, (∀ b, oppositeList Y B z (b + s) = oppositeList Y B z b) →
      period z ∣ s)
    (hu : u ≤ n) (fit : c + u ≤ B) (hx : carrierList X B u c ≠ 0)
    (hc : ¬ p ∣ c) (hs : ¬ p ∣ c + u)
    (hrc : ¬ p ∣ B - c - u) (hrs : ¬ p ∣ (B - c - u) + u) :
    periodLCM period (n - u) ∣ c + u ∧
      periodLCM period (n - u) ∣ (B - c - u) + u := by
  have mate : carrierList X B u (B - c - u) = -carrierList X B u c := by
    unfold carrierList
    rw [show B - (B - c - u) = c + u by omega,
      show B - c - u + u = B - c by omega, skX]
  have hmne : carrierList X B u (B - c - u) ≠ 0 := by rw [mate]; exact neg_ne_zero.mpr hx
  exact ⟨carrier_dvd hm (periodLCM period) (periodLCM_dvd _ _ least) hu hx hc hs,
    carrier_dvd hm (periodLCM period) (periodLCM_dvd _ _ least) hu hmne hrc hrs⟩

/-- For a box whose side is on the carrier axis, reflection automatically preserves the two
off-axis conditions. The lcm here is built from the opposite lists themselves. -/
theorem actual_carrier_and_reflection_dvd {X Y : ℕ → ℕ → HField} {B n p u c : ℕ}
    (skX : ∀ i j, X i j = -X j i) (pB : p ∣ B)
    (hm : MinWeight (carrierList X B) (oppositeList Y B) n p)
    (hu : u ≤ n) (fit : c + u ≤ B) (hx : carrierList X B u c ≠ 0)
    (hc : ¬ p ∣ c) (hs : ¬ p ∣ c + u) :
    periodLCM (fun i => listPeriod (oppositeList Y B i)) (n - u) ∣ c + u ∧
      periodLCM (fun i => listPeriod (oppositeList Y B i)) (n - u) ∣
        (B - c - u) + u := by
  have hrc : ¬ p ∣ B - c - u := by
    intro h
    apply hs
    have hd := Nat.dvd_sub pB h
    rwa [show B - (B - c - u) = c + u by omega] at hd
  have hrs : ¬ p ∣ (B - c - u) + u := by
    intro h
    apply hc
    have hd := Nat.dvd_sub pB h
    rwa [show B - ((B - c - u) + u) = c by omega] at hd
  exact carrier_and_reflection_dvd skX hm _ (fun z _ h => listPeriod_dvd _ h)
    hu fit hx hc hs hrc hrs

/-- The third moving product vanishes on the singular grid. An on-axis shift uses the actual
`p`-period; an off-axis shift uses the least-weight divisibility. -/
theorem third_from_minimum {x W : ℕ → ℕ → K} {n p r u : ℕ}
    (hm : MinWeight x W n p) (period : ℕ → ℕ)
    (least : ∀ z s, (∀ b, W z (b + s) = W z b) → period z ∣ s)
    (hp : ∀ z b, W z (b + p) = W z b)
    (hu : u < n) (hLr : periodLCM period (n - u) ∣ r)
    (hLgt : n - u < periodLCM period (n - u))
    {c : ℕ} (hc : ¬ p ∣ c) (hcn : r ∣ c + n) (b : ℕ) : mv x W n u c b = 0 := by
  by_cases hs : p ∣ c + u
  · unfold mv
    rw [show b + c + u = b + (c + u) by omega,
      periodic_of_dvd (hp (n - u)) hs b, sub_self, mul_zero]
  · exact mv_eq_zero_of_x (carrier_zero_third hm (periodLCM period)
      (periodLCM_dvd _ _ least) hu hLr hLgt hc hs hcn) b

/-- The singular window with its third-leg premise derived from the minimum. At grade zero
the two levels agree by the lower-grade period. -/
theorem singular_window_from_minimum [CharZero K]
    (x W : ℕ → ℕ → K) {n p u₀ r M B : ℕ} [NeZero M] (hu₀ : u₀ < n)
    (hm : MinWeight x W n p) (period : ℕ → ℕ)
    (least : ∀ z s, (∀ b, W z (b + s) = W z b) → period z ∣ s)
    (hp : ∀ z b, W z (b + p) = W z b)
    (hL : ∀ u, u₀ ≤ u → u < n →
      periodLCM period (n - u) ∣ r ∧ n - u < periodLCM period (n - u))
    (hru : r ∣ u₀) (hrB : r ∣ B) (refl : Reflect W B)
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b)
    (perP : ∀ b, W (n - u₀) (b + M * r) = W (n - u₀) b) (A : ℕ → Prop)
    (hmin : ∀ i j k, A i → A j → A k → i + j + k + n = B → cycSum x W n i j k = 0)
    (hi : ∀ u < u₀, ∀ c b, A c → A b → mv x W n u c b = 0)
    (hoff : ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r →
      ¬ p ∣ B - n - a - j)
    (hAwin : ∀ a, r ∣ a → a < M * r → A a)
    (hAk : ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r → A (B - n - a - j))
    (hfit : 2 * (M * r) + n ≤ B) :
    ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r → mv x W n u₀ a j = 0 := by
  apply singular_window x W hu₀.le hru refl per perP A hmin hi ?_ hAwin hAk hfit
  intro u hu hun a j ha ha' hj hj'
  by_cases hn : u = n
  · subst u
    have hp0 : ∀ b, W 0 (b + r) = W 0 b := by
      simpa using per n hu₀ le_rfl
    have hlast : r ∣ a + (B - n - a - j) + n := by
      have hd := Nat.dvd_sub hrB hj
      have he : B - j = a + (B - n - a - j) + n := by omega
      rw [← he]
      exact hd
    unfold mv
    simp only [Nat.sub_self]
    rw [show a + (B - n - a - j) + n =
        0 + (a + (B - n - a - j) + n) by omega,
      periodic_of_dvd hp0 hlast 0, show a = 0 + a by omega,
      periodic_of_dvd hp0 ha 0, sub_self, mul_zero]
  · have hu' : u < n := by omega
    have hk : r ∣ (B - n - a - j) + n := by
      have hd := Nat.dvd_sub (Nat.dvd_sub hrB ha) hj
      have he : B - a - j = (B - n - a - j) + n := by omega
      rw [← he]
      exact hd
    exact third_from_minimum hm period least hp hu' (hL u hu hu').1 (hL u hu hu').2
      (hoff a j ha ha' hj hj') hk a

/-- Literal zero and all sites in the first singular window are admissible. The large third
site is strictly off the carrier axis because its residue is `-n` modulo `r`. -/
theorem singular_box_positions {X : ℕ → ℕ → HField} {B p n u₀ r M : ℕ}
    (strict : ∀ a b, a + b < B → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (hrp : r ∣ p) (pB : p ∣ B) (hru : r ∣ u₀) (hu : u₀ < n)
    (hsmall : n - u₀ < r) (hP : M * r ≤ p) (hfit : 2 * (M * r) + n ≤ B) :
    (∀ a, r ∣ a → a < M * r → Admissible X B a) ∧
    (∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r →
      Admissible X B (B - n - a - j)) ∧
    (∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r →
      ¬ p ∣ B - n - a - j) := by
  have hrB : r ∣ B := hrp.trans pB
  have hn : ¬ r ∣ n := by
    intro hn
    have hv : r ∣ n - u₀ := Nat.dvd_sub hn hru
    have hvpos : 0 < n - u₀ := by omega
    have := Nat.le_of_dvd hvpos hv
    omega
  have hoff : ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r →
      ¬ p ∣ B - n - a - j := by
    intro a j ha ha' hj hj' hpk
    apply hn
    have hkr : r ∣ B - n - a - j := hrp.trans hpk
    have hsum : r ∣ (B - n - a - j) + n := by
      have hd := Nat.dvd_sub (Nat.dvd_sub hrB ha) hj
      have he : B - a - j = (B - n - a - j) + n := by omega
      rw [← he]
      exact hd
    have hd := Nat.dvd_sub hsum hkr
    simpa using hd
  refine ⟨?_, ?_, hoff⟩
  · intro a _ ha
    apply admissible_of_strict strict pB (by omega)
    by_cases hz : a = 0
    · exact Or.inl hz
    · right
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · intro a j ha ha' hj hj'
    exact admissible_of_strict strict pB (by omega) (Or.inr (hoff a j ha ha' hj hj'))

/-- On actual box lists the three-point equation used by the window is available at every
admissible triple. -/
theorem box_equations {X Y : ℕ → ℕ → HField} {B n : ℕ}
    (skX : ∀ i j, X i j = -X j i)
    (pol : ∀ a ≤ B, ∀ b ≤ B, ∀ c ≤ B,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ i j, i + j < B → Y i j = 0) :
    ∀ i j k, Admissible X B i → Admissible X B j → Admissible X B k →
      i + j + k + n = B →
      cycSum (carrierList X B) (oppositeList Y B) n i j k = 0 := by
  intro i j k hi hj hk hs
  exact cycSum_eq_zero skX pol vY hs hi hj hk

/-- Complete the measured physical `p`-window periodically; grade zero uses its separately
zero-completed private profile. -/
def fittedCompletion (Y : ℕ → ℕ → HField) (B p : ℕ) (F₀ : ℕ → HField) (z b : ℕ) : HField :=
  if z = 0 then F₀ (b % p) else oppositeList Y B z (b % p)

/-- The completion has a real global period; this says nothing about the carrier or `t_j`. -/
theorem fittedCompletion_periodic (Y : ℕ → ℕ → HField) (B p : ℕ) (F₀ : ℕ → HField) (z b : ℕ) :
    fittedCompletion Y B p F₀ z (b + p) = fittedCompletion Y B p F₀ z b := by
  simp [fittedCompletion]

/-- The completed positive grades agree with the raw matrix at every point inside its true
fitting triangle, provided each physical step by `p` fits and has been measured there. -/
theorem fittedCompletion_agrees {Y : ℕ → ℕ → HField} {B p n : ℕ} (F₀ : ℕ → HField)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ B →
      oppositeList Y B z (b + p) = oppositeList Y B z b) :
    ∀ z b, 0 < z → z ≤ n → z + b ≤ B →
      fittedCompletion Y B p F₀ z b = oppositeList Y B z b := by
  intro z b hz hzn hb
  have iter : ∀ t a, z + (a + t * p) ≤ B →
      oppositeList Y B z (a + t * p) = oppositeList Y B z a := by
    intro t
    induction t with
    | zero => intro a _; simp
    | succ t ih =>
      intro a ha
      have he : a + (t + 1) * p = (a + t * p) + p := by ring
      rw [he, fitPeriod z _ hz hzn (by omega), ih a (by omega)]
  have hsplit : b % p + b / p * p = b := by
    simpa [Nat.mul_comm] using Nat.mod_add_div b p
  have hiter := iter (b / p) (b % p) (by omega)
  rw [hsplit] at hiter
  simp only [fittedCompletion, Nat.ne_of_gt hz, ↓reduceIte]
  exact hiter.symm

/-- Literal zero at positive grade is the actual physical endpoint, not an inferred periodic
sample. -/
theorem fittedCompletion_zero {Y : ℕ → ℕ → HField} {B p z : ℕ} (F₀ : ℕ → HField)
    (hz : 0 < z) : fittedCompletion Y B p F₀ z 0 = oppositeList Y B z 0 := by
  simp [fittedCompletion, Nat.ne_of_gt hz]

/-- The age-zero producer for the actual carrier and bounded-physical completion. -/
theorem physical_age_zero_minimum {X Y : ℕ → ℕ → HField} {B p T c : ℕ}
    (F₀ : ℕ → HField) (hx : carrierList X B 0 c ≠ 0) (hc : ¬ p ∣ c) (hT : T ≤ p)
    (stable : periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) T = p)
    (base : ∀ c, carrierList X B 0 c ≠ 0 → ∀ b,
      fittedCompletion Y B p F₀ 0 (b + c) = fittedCompletion Y B p F₀ 0 b)
    (growth : ∀ n, 0 < n → n < p →
      n < periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) n) :
    ∃ n, WeightWitness (carrierList X B) (fittedCompletion Y B p F₀) p n ∧
      MinWeight (carrierList X B) (fittedCompletion Y B p F₀) n p ∧ 0 < n ∧
      n < periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) n ∧
      2 * periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) n ≤ p ∧
      periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) n ∣ c :=
  age_zero_produces_short_minimum hx hc hT stable base growth
    (fittedCompletion_periodic Y B p F₀)

/-- The minimizing moving carrier supplied by the physical completion is admissible when
strict support and the explicit box-range condition hold. -/
theorem physical_admissible_minimum {X Y : ℕ → ℕ → HField} {B p T c : ℕ}
    (F₀ : ℕ → HField) (hx : carrierList X B 0 c ≠ 0) (hc : ¬ p ∣ c) (hT : T ≤ p)
    (stable : periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) T = p)
    (base : ∀ c, carrierList X B 0 c ≠ 0 → ∀ b,
      fittedCompletion Y B p F₀ 0 (b + c) = fittedCompletion Y B p F₀ 0 b)
    (growth : ∀ n, 0 < n → n < p →
      n < periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) n)
    (strict : ∀ a b, a + b < B → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pB : p ∣ B) (inBox : ∀ u c, carrierList X B u c ≠ 0 → c ≤ B) :
    ∃ n u i z b, MinWeight (carrierList X B) (fittedCompletion Y B p F₀) n p ∧
      0 < n ∧ n < periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) n ∧
      2 * periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) n ≤ p ∧
      periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) n ∣ c ∧
      Admissible X B i ∧ carrierList X B u i ≠ 0 ∧ ¬ p ∣ i ∧ ¬ p ∣ i + u ∧ b < p ∧
      fittedCompletion Y B p F₀ z (b + (i + u)) ≠ fittedCompletion Y B p F₀ z b ∧
      n = u + z := by
  obtain ⟨n, ⟨u, i, z, b, hxi, hi, hs, hw, hn⟩, hm, hn0, hnL, hLp, hcL⟩ :=
    physical_age_zero_minimum F₀ hx hc hT stable base growth
  have hp : 0 < p := by omega
  have hleft : fittedCompletion Y B p F₀ z (b % p + (i + u)) =
      fittedCompletion Y B p F₀ z (b + (i + u)) := by
    simp [fittedCompletion, Nat.add_mod]
  have hright : fittedCompletion Y B p F₀ z (b % p) =
      fittedCompletion Y B p F₀ z b := by
    simp [fittedCompletion]
  refine ⟨n, u, i, z, b % p, hm, hn0, hnL, hLp, hcL,
    admissible_of_strict strict pB (inBox u i hxi) (Or.inr hi), hxi, hi, hs,
    Nat.mod_lt b hp, ?_, hn⟩
  rw [hleft, hright]
  exact hw

/-- Transfer one physical box equation to a periodic completion. Positive-grade coordinates
are matched only inside the true fitting triangle; at grade zero only the entire paired triple
is required to agree, so a joint omission need not be filled pointwise. -/
theorem fitted_box_equation {X Y : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B n i j k : ℕ}
    (skX : ∀ a b, X a b = -X b a)
    (pol : ∀ a ≤ B, ∀ b ≤ B, ∀ c ≤ B,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < B → Y a b = 0)
    (hs : i + j + k + n = B)
    (hi : Admissible X B i) (hj : Admissible X B j) (hk : Admissible X B k)
    (fitted : ∀ z b, 0 < z → z ≤ n → z + b ≤ B →
      W z b = oppositeList Y B z b)
    (pairedZero : triple (carrierList X B) W n n i j k =
      triple (carrierList X B) (oppositeList Y B) n n i j k) :
    cycSum (carrierList X B) W n i j k = 0 := by
  have eqsum : cycSum (carrierList X B) W n i j k =
      cycSum (carrierList X B) (oppositeList Y B) n i j k := by
    unfold cycSum
    apply Finset.sum_congr rfl
    intro u hu
    have hun : u ≤ n := by simpa using Finset.mem_range.mp hu
    by_cases h : u = n
    · subst u
      exact pairedZero
    · have hp : 0 < n - u := by omega
      unfold triple mv
      rw [fitted (n - u) j hp (by omega) (by omega),
        fitted (n - u) (j + i + u) hp (by omega) (by omega),
        fitted (n - u) k hp (by omega) (by omega),
        fitted (n - u) (k + j + u) hp (by omega) (by omega),
        fitted (n - u) i hp (by omega) (by omega),
        fitted (n - u) (i + k + u) hp (by omega) (by omega)]
  rw [eqsum]
  exact box_equations skX pol vY i j k hi hj hk hs

/-- Singular descent requiring the box equation only at its actual window placements. -/
theorem singular_window_local [CharZero K] (x W : ℕ → ℕ → K)
    {n p u₀ r M B : ℕ} [NeZero M] (hu₀ : u₀ < n)
    (hm : MinWeight x W n p) (period : ℕ → ℕ)
    (least : ∀ z s, (∀ b, W z (b + s) = W z b) → period z ∣ s)
    (hp : ∀ z b, W z (b + p) = W z b)
    (hL : ∀ u, u₀ ≤ u → u < n →
      periodLCM period (n - u) ∣ r ∧ n - u < periodLCM period (n - u))
    (hru : r ∣ u₀) (hrB : r ∣ B) (refl : Reflect W B)
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b)
    (perP : ∀ b, W (n - u₀) (b + M * r) = W (n - u₀) b) (A : ℕ → Prop)
    (hmin : ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r →
      cycSum x W n a j (B - n - a - j) = 0)
    (offA : ∀ c, A c → c = 0 ∨ ¬ p ∣ c)
    (hi : ∀ u < u₀, ∀ c b, A c → A b → (c = 0 ∨ ¬ p ∣ c) → (b = 0 ∨ ¬ p ∣ b) →
      c + b + n ≤ B → mv x W n u c b = 0)
    (hoff : ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r →
      ¬ p ∣ B - n - a - j)
    (hAwin : ∀ a, r ∣ a → a < M * r → A a)
    (hAk : ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r → A (B - n - a - j))
    (hfit : 2 * (M * r) + n ≤ B) :
    ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r → mv x W n u₀ a j = 0 := by
  have third : ∀ u, u₀ ≤ u → u ≤ n → ∀ a j,
      r ∣ a → a < M * r → r ∣ j → j < M * r →
      mv x W n u (B - n - a - j) a = 0 := by
    intro u hu hun a j ha ha' hj hj'
    by_cases hn : u = n
    · subst u
      have hp0 : ∀ b, W 0 (b + r) = W 0 b := by
        simpa using per n hu₀ le_rfl
      have hlast : r ∣ a + (B - n - a - j) + n := by
        have hd := Nat.dvd_sub hrB hj
        have he : B - j = a + (B - n - a - j) + n := by omega
        rw [← he]
        exact hd
      unfold mv
      simp only [Nat.sub_self]
      rw [show a + (B - n - a - j) + n =
          0 + (a + (B - n - a - j) + n) by omega,
        periodic_of_dvd hp0 hlast 0, show a = 0 + a by omega,
        periodic_of_dvd hp0 ha 0, sub_self, mul_zero]
    · have hu' : u < n := by omega
      have hk : r ∣ (B - n - a - j) + n := by
        have hd := Nat.dvd_sub (Nat.dvd_sub hrB ha) hj
        have he : B - a - j = (B - n - a - j) + n := by omega
        rw [← he]
        exact hd
      exact third_from_minimum hm period least hp hu' (hL u hu hu').1 (hL u hu hu').2
        (hoff a j ha ha' hj hj') hk a
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro a j _ ha
    simp at ha
  let μ : ZMod M := ((u₀ / r : ℕ) : ZMod M)
  let x' : ZMod M → K := fun α => x u₀ (α.val * r)
  let W' : ZMod M → K := fun α => W (n - u₀) (α.val * r)
  let f' : ZMod M → K := fun α => lowerSum x W n u₀ (α.val * r)
  have cast : ∀ α β : ZMod M,
      W' (β + α + μ) = W (n - u₀) (β.val * r + α.val * r + u₀) := by
    intro α β
    have e1 : β + α + μ = ((β.val + α.val + u₀ / r : ℕ) : ZMod M) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have e2 : (β + α + μ).val = (β.val + α.val + u₀ / r) % M := by
      rw [e1, ZMod.val_natCast]
    have e3 : β.val * r + α.val * r + u₀ =
        ((β.val + α.val + u₀ / r) % M) * r +
          ((β.val + α.val + u₀ / r) / M) * (M * r) := by
      have h : (β.val + α.val + u₀ / r) * r = β.val * r + α.val * r + u₀ := by
        rw [add_mul, add_mul, Nat.div_mul_cancel hru]
      rw [← h]
      conv_lhs => rw [← Nat.mod_add_div (β.val + α.val + u₀ / r) M]
      ring
    change W (n - u₀) ((β + α + μ).val * r) = _
    rw [e2, e3, periodic_mul perP]
  have win : ∀ α : ZMod M, α.val * r < M * r := fun α => by
    have := ZMod.val_lt α
    nlinarith
  have key : ∀ α β : ZMod M,
      x' α * (W' β - W' (β + α + μ)) + x' β * (W' α - W' (α + β + μ))
        = (-f' α) + (-f' β) := by
    intro α β
    have ha := win α
    have hb := win β
    have hk : α.val * r + β.val * r + (B - n - α.val * r - β.val * r) + n = B := by omega
    have h := singular_separated x W hu₀.le hk refl (dvd_mul_left r _) (dvd_mul_left r _) per
      (fun u hu => by
        unfold triple
        have h1 := hAwin _ (dvd_mul_left r _) ha
        have h2 := hAwin _ (dvd_mul_left r _) hb
        have h3 := hAk _ _ (dvd_mul_left r _) ha (dvd_mul_left r _) hb
        rw [hi u hu _ _ h1 h2 (offA _ h1) (offA _ h2) (by omega),
          hi u hu _ _ h2 h3 (offA _ h2) (offA _ h3) (by omega),
          hi u hu _ _ h3 h1 (offA _ h3) (offA _ h1) (by omega)]
        ring)
      (fun u hu hun => third u hu hun _ _ (dvd_mul_left r _) ha (dvd_mul_left r _) hb)
      (hmin _ _ (dvd_mul_left r _) ha (dvd_mul_left r _) hb)
    unfold mv at h
    rw [← cast α β, ← cast β α] at h
    simp only [x', W', f']
    linear_combination h
  have vanish := Shifted.singular_products_vanish x' W' (fun α => -f' α) (fun β => -f' β) μ key
  intro a j hra ha hrj hj
  have ha' : a / r < M := by
    rw [Nat.div_lt_iff_lt_mul hr]; exact ha
  have hj' : j / r < M := by
    rw [Nat.div_lt_iff_lt_mul hr]; exact hj
  have va : (((a / r : ℕ) : ZMod M)).val * r = a := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.div_mul_cancel hra]
  have vj : (((j / r : ℕ) : ZMod M)).val * r = j := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj', Nat.div_mul_cancel hrj]
  have h := vanish ((a / r : ℕ) : ZMod M) ((j / r : ℕ) : ZMod M)
  have c := cast ((a / r : ℕ) : ZMod M) ((j / r : ℕ) : ZMod M)
  simp only [x', W'] at h c
  rw [c, va, vj] at h
  exact h

/-- First singular window on fitted physical coordinates. Grade-zero joint omissions are kept
inside `pairedZero`; no pointwise value at such an endpoint is assumed. -/
theorem fitted_singular_window {X Y : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B p n u₀ r M : ℕ} [NeZero M]
    (skX : ∀ i j, X i j = -X j i)
    (pol : ∀ a ≤ B, ∀ b ≤ B, ∀ c ≤ B,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ i j, i + j < B → Y i j = 0)
    (fitted : ∀ z b, 0 < z → z ≤ n → z + b ≤ B →
      W z b = oppositeList Y B z b)
    (pairedZero : ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r →
      triple (carrierList X B) W n n a j (B - n - a - j) =
        triple (carrierList X B) (oppositeList Y B) n n a j (B - n - a - j))
    (strict : ∀ a b, a + b < B → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (hm : MinWeight (carrierList X B) W n p)
    (hrp : r ∣ p) (pB : p ∣ B) (hru : r ∣ u₀) (hu : u₀ < n)
    (hsmall : n - u₀ < r) (hP : M * r ≤ p) (hfit : 2 * (M * r) + n ≤ B)
    (refl : Reflect W B)
    (hp : ∀ z b, W z (b + p) = W z b)
    (hL : ∀ u, u₀ ≤ u → u < n →
      periodLCM (fun z => listPeriod (W z)) (n - u) ∣ r ∧
        n - u < periodLCM (fun z => listPeriod (W z)) (n - u))
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b)
    (perP : ∀ b, W (n - u₀) (b + M * r) = W (n - u₀) b)
    (hi : ∀ u < u₀, ∀ c b, Admissible X B c → Admissible X B b →
      (c = 0 ∨ ¬ p ∣ c) → (b = 0 ∨ ¬ p ∣ b) → c + b + n ≤ B →
      mv (carrierList X B) W n u c b = 0) :
    ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r →
      mv (carrierList X B) W n u₀ a j = 0 := by
  obtain ⟨hAwin, hAk, hoff⟩ :=
    singular_box_positions strict hrp pB hru hu hsmall hP hfit
  have hAwin' : ∀ a, r ∣ a → a < M * r → Admissible X B a ∧ (a = 0 ∨ ¬ p ∣ a) := by
    intro a ha ha'
    refine ⟨hAwin a ha ha', ?_⟩
    by_cases h : a = 0
    · exact Or.inl h
    · exact Or.inr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hAk' : ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r →
      Admissible X B (B - n - a - j) ∧ (B - n - a - j = 0 ∨ ¬ p ∣ B - n - a - j) := by
    intro a j ha ha' hj hj'
    exact ⟨hAk a j ha ha' hj hj', Or.inr (hoff a j ha ha' hj hj')⟩
  apply singular_window_local (carrierList X B) W hu hm
    (fun z => listPeriod (W z)) (fun z _ h => listPeriod_dvd _ h) hp hL hru
    (hrp.trans pB) refl per perP (fun c => Admissible X B c ∧ (c = 0 ∨ ¬ p ∣ c)) ?_
    (fun c hc => hc.2)
    (fun u hu c b hc hb hc' hb' hf => hi u hu c b hc.1 hb.1 hc' hb' hf)
    hoff hAwin' hAk' hfit
  intro a j ha ha' hj hj'
  have hsum : a + j + (B - n - a - j) + n = B := by omega
  exact fitted_box_equation skX pol vY hsum (hAwin a ha ha') (hAwin j hj hj')
    (hAk a j ha ha' hj hj') fitted (pairedZero a j ha ha' hj hj')

/-- The first singular window using the explicit bounded-physical periodic completion.
`pairedZero` and reflection are kept as physical compatibility obligations. -/
theorem physical_singular_window {X Y : ℕ → ℕ → HField} {B p n u₀ r M : ℕ} [NeZero M]
    (F₀ : ℕ → HField)
    (skX : ∀ i j, X i j = -X j i)
    (pol : ∀ a ≤ B, ∀ b ≤ B, ∀ c ≤ B,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ i j, i + j < B → Y i j = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ B →
      oppositeList Y B z (b + p) = oppositeList Y B z b)
    (pairedZero : ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r →
      triple (carrierList X B) (fittedCompletion Y B p F₀) n n a j (B - n - a - j) =
        triple (carrierList X B) (oppositeList Y B) n n a j (B - n - a - j))
    (strict : ∀ a b, a + b < B → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (hm : MinWeight (carrierList X B) (fittedCompletion Y B p F₀) n p)
    (hrp : r ∣ p) (pB : p ∣ B) (hru : r ∣ u₀) (hu : u₀ < n)
    (hsmall : n - u₀ < r) (hP : M * r ≤ p) (hfit : 2 * (M * r) + n ≤ B)
    (refl : Reflect (fittedCompletion Y B p F₀) B)
    (hL : ∀ u, u₀ ≤ u → u < n →
      periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) (n - u) ∣ r ∧
        n - u < periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) (n - u))
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b,
      fittedCompletion Y B p F₀ (n - u) (b + r) = fittedCompletion Y B p F₀ (n - u) b)
    (perP : ∀ b, fittedCompletion Y B p F₀ (n - u₀) (b + M * r) =
      fittedCompletion Y B p F₀ (n - u₀) b)
    (hi : ∀ u < u₀, ∀ c b, Admissible X B c → Admissible X B b →
      (c = 0 ∨ ¬ p ∣ c) → (b = 0 ∨ ¬ p ∣ b) → c + b + n ≤ B →
      mv (carrierList X B) (fittedCompletion Y B p F₀) n u c b = 0) :
    ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r →
      mv (carrierList X B) (fittedCompletion Y B p F₀) n u₀ a j = 0 :=
  fitted_singular_window skX pol vY (fittedCompletion_agrees F₀ fitPeriod) pairedZero strict
    hm hrp pB hru hu hsmall hP hfit refl (fittedCompletion_periodic Y B p F₀)
    hL per perP hi

/-- A regular current-grade leg vanishes by minimum weight; both off-`p` conditions follow
from the off-`r` shift when `r ∣ p` and `r ∣ u`. -/
theorem regular_current_from_minimum {x W : ℕ → ℕ → K} {n p r u c : ℕ}
    (hm : MinWeight x W n p) (period : ℕ → ℕ)
    (least : ∀ z s, (∀ b, W z (b + s) = W z b) → period z ∣ s)
    (hr : periodLCM period (n - u) = r) (hu : u ≤ n) (hrp : r ∣ p)
    (hru : r ∣ u) (hc : ¬ r ∣ c + u) (b : ℕ) : mv x W n u c b = 0 := by
  have hcp : ¬ p ∣ c := by
    intro h
    exact hc (dvd_add (hrp.trans h) hru)
  have hsp : ¬ p ∣ c + u := fun h => hc (hrp.trans h)
  exact mv_eq_zero_of_x
    (carrier_zero_current hm (periodLCM period) (periodLCM_dvd _ _ least)
      hr hu hcp hsp hc) b

/-- If `I = B-a-u` is at least `P+v`, each regular window test through `P-r` fits.
The representative `ρ` is strictly below `r`, so no fictitious final sample is used. -/
theorem regular_window_fit {B a u n P r M ρ κ : ℕ}
    (hu : u ≤ n) (ha : a + u ≤ B) (hρ : ρ < r)
    (hκ : κ < M) (hP : P = M * r) (hI : P + (n - u) ≤ B - a - u) :
    a + (ρ + κ * r) + n ≤ B := by
  have hmul : (κ + 1) * r ≤ M * r := Nat.mul_le_mul_right r (by omega)
  rw [Nat.add_mul, one_mul] at hmul
  omega

/-- The regular telescope needs the literal-zero carrier only through the tested cost `n`. -/
theorem regular_telescope_bounded (x W : ℕ → ℕ → K) {n u₀ r a j k B : ℕ}
    (hu₀ : u₀ ≤ n) (hk : a + j + k + n = B) (hra : r ∣ a)
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b)
    (x0 : ∀ u ≤ n, x u 0 = 0)
    (hi₁ : ∀ u < u₀, triple x W n u a j k = 0)
    (hi₂ : ∀ u < u₀, triple x W n u 0 (a + j) k = 0)
    (cur₁ : mv x W n u₀ j k = 0) (cur₂ : mv x W n u₀ k a = 0)
    (cur₃ : mv x W n u₀ (a + j) k = 0) (cur₄ : mv x W n u₀ k 0 = 0)
    (heq₁ : cycSum x W n a j k = 0) (heq₂ : cycSum x W n 0 (a + j) k = 0) :
    legSum x W n u₀ B (a + j) - legSum x W n u₀ B j =
      mv x W n u₀ a j + armSum x W n u₀ a j := by
  open Finset in
  have S₁ : ∑ u ∈ Ico (u₀ + 1) (n + 1), triple x W n u a j k =
      armSum x W n u₀ a j + legSum x W n u₀ B j +
        ∑ u ∈ Ico (u₀ + 1) (n + 1), x u k * (W (n - u) 0 - W (n - u) (k + u)) := by
    unfold armSum legSum
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_Ico] at hu
    have p := per u (by omega) (by omega)
    unfold triple mv
    have e1 : W (n - u) (j + a + u) = W (n - u) (j + u) := by
      rw [show j + a + u = (j + u) + a by ring]
      exact periodic_of_dvd p hra _
    have e2 : W (n - u) k = W (n - u) (B - n - j) := by
      rw [show B - n - j = k + a by omega]
      exact (periodic_of_dvd p hra _).symm
    have e3 : W (n - u) (k + j + u) = W (n - u) (B - n + u) := by
      rw [show B - n + u = (k + j + u) + a by omega]
      exact (periodic_of_dvd p hra _).symm
    have e4 : W (n - u) a = W (n - u) 0 := by simpa using periodic_of_dvd p hra 0
    have e5 : W (n - u) (a + k + u) = W (n - u) (k + u) := by
      rw [show a + k + u = (k + u) + a by ring]
      exact periodic_of_dvd p hra _
    rw [e1, e2, e3, e4, e5]
  open Finset in
  have S₂ : ∑ u ∈ Ico (u₀ + 1) (n + 1), triple x W n u 0 (a + j) k =
      legSum x W n u₀ B (a + j) +
        ∑ u ∈ Ico (u₀ + 1) (n + 1), x u k * (W (n - u) 0 - W (n - u) (k + u)) := by
    unfold legSum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    have hun : u ≤ n := by have := mem_Ico.mp hu; omega
    unfold triple mv
    rw [x0 u hun, zero_mul, zero_add, show B - n - (a + j) = k by omega,
      show k + (a + j) + u = B - n + u by omega, show 0 + k + u = k + u by ring]
  have t₁ : triple x W n u₀ a j k = mv x W n u₀ a j := by
    unfold triple
    rw [cur₁, cur₂]
    ring
  have t₂ : triple x W n u₀ 0 (a + j) k = 0 := by
    unfold triple mv
    rw [x0 u₀ hu₀, zero_mul, zero_add]
    change mv x W n u₀ (a + j) k + mv x W n u₀ k 0 = 0
    rw [cur₃, cur₄, add_zero]
  rw [cycSum_split x W hu₀] at heq₁ heq₂
  open Finset in
  rw [sum_eq_zero fun u hu => hi₁ u (mem_range.1 hu), zero_add, t₁, S₁] at heq₁
  open Finset in
  rw [sum_eq_zero fun u hu => hi₂ u (mem_range.1 hu), zero_add, t₂, S₂] at heq₂
  linear_combination heq₂ - heq₁

/-- The fitted physical box supplies the regular subtraction at an actual pair of triples.
Grade-zero omissions are retained in each whole-triple comparison. -/
theorem fitted_regular_telescope {X Y : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B n u₀ r a j : ℕ}
    (skX : ∀ i j, X i j = -X j i)
    (pol : ∀ i ≤ B, ∀ j ≤ B, ∀ k ≤ B,
      SkewExistenceAyb.polTerm X Y i j k + SkewExistenceAyb.polTerm X Y j k i +
        SkewExistenceAyb.polTerm X Y k i j = 0)
    (vY : ∀ i j, i + j < B → Y i j = 0)
    (fitted : ∀ z b, 0 < z → z ≤ n → z + b ≤ B →
      W z b = oppositeList Y B z b)
    (fit : a + j + n ≤ B) (hu : u₀ ≤ n) (hra : r ∣ a)
    (Aa : Admissible X B a) (Aj : Admissible X B j)
    (Aaj : Admissible X B (a + j)) (A0 : Admissible X B 0)
    (Ak : Admissible X B (B - n - a - j))
    (paired₁ : triple (carrierList X B) W n n a j (B - n - a - j) =
      triple (carrierList X B) (oppositeList Y B) n n a j (B - n - a - j))
    (paired₂ : triple (carrierList X B) W n n 0 (a + j) (B - n - a - j) =
      triple (carrierList X B) (oppositeList Y B) n n 0 (a + j) (B - n - a - j))
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b)
    (x0 : ∀ u ≤ n, carrierList X B u 0 = 0)
    (hi₁ : ∀ u < u₀, triple (carrierList X B) W n u a j (B - n - a - j) = 0)
    (hi₂ : ∀ u < u₀, triple (carrierList X B) W n u 0 (a + j) (B - n - a - j) = 0)
    (cur₁ : mv (carrierList X B) W n u₀ j (B - n - a - j) = 0)
    (cur₂ : mv (carrierList X B) W n u₀ (B - n - a - j) a = 0)
    (cur₃ : mv (carrierList X B) W n u₀ (a + j) (B - n - a - j) = 0)
    (cur₄ : mv (carrierList X B) W n u₀ (B - n - a - j) 0 = 0) :
    legSum (carrierList X B) W n u₀ B (a + j) - legSum (carrierList X B) W n u₀ B j =
      mv (carrierList X B) W n u₀ a j + armSum (carrierList X B) W n u₀ a j := by
  have hsum : a + j + (B - n - a - j) + n = B := by omega
  have hsum' : 0 + (a + j) + (B - n - a - j) + n = B := by omega
  exact regular_telescope_bounded (carrierList X B) W hu hsum hra per x0 hi₁ hi₂
    cur₁ cur₂ cur₃ cur₄
    (fitted_box_equation skX pol vY hsum Aa Aj Ak fitted paired₁)
    (fitted_box_equation skX pol vY hsum' A0 Aaj Ak fitted paired₂)

/-- The explicit two-triple physical fit for a regular subtraction. The grade-zero
compatibilities are whole-triple equalities. -/
def RegularTest (X Y : ℕ → ℕ → HField) (W : ℕ → ℕ → HField)
    (B n u r a j : ℕ) : Prop :=
  a + j + n ≤ B ∧ Admissible X B a ∧ Admissible X B j ∧ Admissible X B (a + j) ∧
  Admissible X B (B - n - a - j) ∧ ¬ r ∣ j + u ∧ ¬ r ∣ a + j + u ∧
  ¬ r ∣ (B - n - a - j) + u ∧
  triple (carrierList X B) W n n a j (B - n - a - j) =
    triple (carrierList X B) (oppositeList Y B) n n a j (B - n - a - j) ∧
  triple (carrierList X B) W n n 0 (a + j) (B - n - a - j) =
    triple (carrierList X B) (oppositeList Y B) n n 0 (a + j) (B - n - a - j)

/-- All regular test positions are admissible and off the current `r`-axis under the
physical residue and fit conditions. Only the two paired grade-zero checks remain. -/
theorem regularTest_of_physical {X Y : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B p n u r a ρ κ : ℕ}
    (strict : ∀ i j, i + j < B → X i j ≠ 0 → p ∣ i ∧ p ∣ j)
    (pB : p ∣ B) (hrp : r ∣ p) (hru : r ∣ u) (hra : r ∣ a) (hu : u ≤ n)
    (hρ : 0 < ρ) (hρr : ρ < r) (hρv : ¬ r ∣ ρ + (n - u))
    (ha : a = 0 ∨ ¬ p ∣ a) (hfit : a + (ρ + κ * r) + n ≤ B)
    (pair₁ : triple (carrierList X B) W n n a (ρ + κ * r) (B - n - a - (ρ + κ * r)) =
      triple (carrierList X B) (oppositeList Y B) n n a (ρ + κ * r)
        (B - n - a - (ρ + κ * r)))
    (pair₂ : triple (carrierList X B) W n n 0 (a + (ρ + κ * r)) (B - n - a - (ρ + κ * r)) =
      triple (carrierList X B) (oppositeList Y B) n n 0 (a + (ρ + κ * r))
        (B - n - a - (ρ + κ * r))) :
    RegularTest X Y W B n u r a (ρ + κ * r) := by
  have hρn : ¬ r ∣ ρ := Nat.not_dvd_of_pos_of_lt hρ hρr
  have hj : ¬ r ∣ (ρ + κ * r) + u := by
    intro h
    apply hρn
    have hd := Nat.dvd_sub h (dvd_add (dvd_mul_left r κ) hru)
    rwa [show ρ + κ * r + u - (κ * r + u) = ρ by omega] at hd
  have haj : ¬ r ∣ a + (ρ + κ * r) + u := by
    intro h
    apply hρn
    have hd := Nat.dvd_sub h (dvd_add (dvd_add hra (dvd_mul_left r κ)) hru)
    rwa [show a + (ρ + κ * r) + u - (a + κ * r + u) = ρ by omega] at hd
  have hk : ¬ r ∣ (B - n - a - (ρ + κ * r)) + u := by
    intro h
    apply hρv
    have hd := Nat.dvd_sub (hrp.trans pB) h
    have he := Nat.dvd_sub hd (dvd_add hra (dvd_mul_left r κ))
    rwa [show B - ((B - n - a - (ρ + κ * r)) + u) - (a + κ * r) =
      ρ + (n - u) by omega] at he
  have hjp : ¬ p ∣ ρ + κ * r := by
    intro h
    exact hj (dvd_add (hrp.trans h) hru)
  have hajp : ¬ p ∣ a + (ρ + κ * r) := by
    intro h
    exact haj (dvd_add (hrp.trans h) hru)
  have hkp : ¬ p ∣ B - n - a - (ρ + κ * r) := by
    intro h
    exact hk (dvd_add (hrp.trans h) hru)
  exact ⟨hfit, admissible_of_strict strict pB (by omega) ha,
    admissible_of_strict strict pB (by omega) (Or.inr hjp),
    admissible_of_strict strict pB (by omega) (Or.inr hajp),
    admissible_of_strict strict pB (by omega) (Or.inr hkp), hj, haj, hk, pair₁, pair₂⟩

/-- The actual two-triple test supplies a regular telescope. All non-site current legs are
discharged by minimum weight rather than assumed zero. -/
theorem regular_test_telescope {X Y : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B p n u r a j : ℕ}
    (skX : ∀ i j, X i j = -X j i)
    (pol : ∀ i ≤ B, ∀ j ≤ B, ∀ k ≤ B,
      SkewExistenceAyb.polTerm X Y i j k + SkewExistenceAyb.polTerm X Y j k i +
        SkewExistenceAyb.polTerm X Y k i j = 0)
    (vY : ∀ i j, i + j < B → Y i j = 0)
    (fitted : ∀ z b, 0 < z → z ≤ n → z + b ≤ B → W z b = oppositeList Y B z b)
    (hm : MinWeight (carrierList X B) W n p)
    (hr : periodLCM (fun z => listPeriod (W z)) (n - u) = r)
    (hu : u ≤ n) (hrp : r ∣ p) (hru : r ∣ u) (hra : r ∣ a)
    (A0 : Admissible X B 0) (test : RegularTest X Y W B n u r a j)
    (haoff : a = 0 ∨ ¬ p ∣ a)
    (per : ∀ u', u < u' → u' ≤ n → ∀ b, W (n - u') (b + r) = W (n - u') b)
    (x0 : ∀ u' ≤ n, carrierList X B u' 0 = 0)
    (hi : ∀ u' < u, ∀ c b, Admissible X B c → Admissible X B b →
      (c = 0 ∨ ¬ p ∣ c) → (b = 0 ∨ ¬ p ∣ b) → c + b + n ≤ B →
      mv (carrierList X B) W n u' c b = 0) :
    legSum (carrierList X B) W n u B (a + j) - legSum (carrierList X B) W n u B j =
      mv (carrierList X B) W n u a j + armSum (carrierList X B) W n u a j := by
  obtain ⟨hfit, Aa, Aj, Aaj, Ak, hj, haj, hk, hp₁, hp₂⟩ := test
  have hoff : ∀ c, ¬ r ∣ c + u → ¬ p ∣ c := by
    intro c hc hd
    exact hc (dvd_add (hrp.trans hd) hru)
  have hjoff : j = 0 ∨ ¬ p ∣ j := Or.inr (hoff j hj)
  have hajoff : a + j = 0 ∨ ¬ p ∣ a + j := Or.inr (hoff (a + j) haj)
  have hkoff : B - n - a - j = 0 ∨ ¬ p ∣ B - n - a - j := Or.inr (hoff _ hk)
  have cur : ∀ c, ¬ r ∣ c + u → ∀ b, mv (carrierList X B) W n u c b = 0 := by
    intro c hc b
    exact regular_current_from_minimum hm
      (fun z => listPeriod (W z)) (fun z _ h => listPeriod_dvd _ h) hr hu hrp hru hc b
  apply fitted_regular_telescope skX pol vY fitted hfit hu hra Aa Aj Aaj A0 Ak hp₁ hp₂ per x0
  · intro u' hu'
    unfold triple
    rw [hi u' hu' _ _ Aa Aj haoff hjoff (by omega),
      hi u' hu' _ _ Aj Ak hjoff hkoff (by omega),
      hi u' hu' _ _ Ak Aa hkoff haoff (by omega)]
    ring
  · intro u' hu'
    unfold triple
    rw [hi u' hu' _ _ A0 Aaj (Or.inl rfl) hajoff (by omega),
      hi u' hu' _ _ Aaj Ak hajoff hkoff (by omega),
      hi u' hu' _ _ Ak A0 hkoff (Or.inl rfl) (by omega)]
    ring
  · exact cur j hj _
  · exact cur _ hk _
  · exact cur _ haj _
  · exact cur _ hk _

/-- Telescoping a true finite sequence does not require cyclicity of the sequence itself. -/
theorem finite_step_telescope {K : Type*} [Field K] (t g : ℕ → K) (C : K)
    {j r m : ℕ}
    (step : ∀ h < m, t (j + (h + 1) * r) - t (j + h * r) = g (j + h * r) + C) :
    t (j + m * r) - t j = ∑ h ∈ Finset.range m, g (j + h * r) + (m : K) * C := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := ih (fun h hh => step h (by omega))
    have b := step m (by omega)
    rw [Finset.sum_range_succ, Nat.cast_succ]
    ring_nf at a b ⊢
    linear_combination a + b

/-- On one regular class, a site equation minus the finite `r`-step telescope has no `t`
term. This is the pre-Fourier two-site identity and assumes no periodicity of the lower sum. -/
theorem regular_two_site_finite {K : Type*} [Field K] (x W : ℕ → ℕ → K)
    {n u₀ B j r β : ℕ}
    (ta : legSum x W n u₀ B (β * r + j) - legSum x W n u₀ B j =
      mv x W n u₀ (β * r) j + armSum x W n u₀ (β * r) j)
    (tr : ∀ h < β,
      legSum x W n u₀ B (j + (h + 1) * r) - legSum x W n u₀ B (j + h * r) =
        mv x W n u₀ r (j + h * r) + armSum x W n u₀ r (j + h * r))
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b) :
    mv x W n u₀ (β * r) j -
        ∑ h ∈ Finset.range β, mv x W n u₀ r (j + h * r) =
      (β : K) * armSum x W n u₀ r j - armSum x W n u₀ (β * r) j := by
  have ht := finite_step_telescope (legSum x W n u₀ B) (mv x W n u₀ r)
    (armSum x W n u₀ r j) (fun h hh => by
      rw [← armSum_class x W per r j h]
      exact tr h hh)
  have hj : j + β * r = β * r + j := by omega
  rw [hj] at ht
  linear_combination ht - ta

/-- A full-period finite sum can be shifted without any assertion about a different sequence. -/
theorem periodic_range_sum_shift {K : Type*} [Field K] (f : ℕ → K) (M : ℕ)
    (per : ∀ k, f (k + M) = f k) :
    ∀ q, (∑ k ∈ Finset.range M, f (k + q)) = ∑ k ∈ Finset.range M, f k := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have h := per q
    have hsum : (∑ k ∈ Finset.range (M + 1), f (k + q)) =
        (∑ k ∈ Finset.range M, f (k + (q + 1))) + f q := by
      rw [Finset.sum_range_succ']
      simp only [zero_add]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      congr 1
      omega
    have hsum' : (∑ k ∈ Finset.range (M + 1), f (k + q)) =
        (∑ k ∈ Finset.range M, f (k + q)) + f q := by
      rw [Finset.sum_range_succ, Nat.add_comm M q, h]
    rw [hsum'] at hsum
    linear_combination ih - hsum

/-- Over a full cycle, the one-step moving products have zero total whenever `r ∣ u₀`.
Only the genuinely periodic opposite list is reindexed. -/
theorem regular_cycle_moving_sum {K : Type*} [Field K] (x W : ℕ → ℕ → K)
    {n u₀ j r M : ℕ} (hru : r ∣ u₀)
    (perP : ∀ b, W (n - u₀) (b + M * r) = W (n - u₀) b) :
    (∑ h ∈ Finset.range M, mv x W n u₀ r (j + h * r)) = 0 := by
  let f : ℕ → K := fun h => W (n - u₀) (j + h * r)
  have per : ∀ h, f (h + M) = f h := by
    intro h
    change W (n - u₀) (j + (h + M) * r) = W (n - u₀) (j + h * r)
    rw [show j + (h + M) * r = (j + h * r) + M * r by ring, perP]
  have hshift := periodic_range_sum_shift f M per (1 + u₀ / r)
  have he : ∀ h, j + h * r + r + u₀ = j + (h + (1 + u₀ / r)) * r := by
    intro h
    rw [add_mul, add_mul, one_mul, Nat.div_mul_cancel hru]
    ring
  simp only [mv, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hf : (∑ h ∈ Finset.range M, W (n - u₀) (j + h * r + r + u₀)) =
      ∑ h ∈ Finset.range M, W (n - u₀) (j + h * r) := by
    simpa only [f, he] using hshift
  rw [hf, sub_self, mul_zero]

/-- The exact finite-cycle endpoint correction. It vanishes only with an additional condition
on the period-sum of the one-step moving products and on the lower arm. -/
theorem regular_cycle_endpoint {K : Type*} [Field K] (x W : ℕ → ℕ → K)
    {n u₀ B j r M : ℕ}
    (tr : ∀ h < M,
      legSum x W n u₀ B (j + (h + 1) * r) - legSum x W n u₀ B (j + h * r) =
        mv x W n u₀ r (j + h * r) + armSum x W n u₀ r (j + h * r))
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b) :
    legSum x W n u₀ B (j + M * r) - legSum x W n u₀ B j =
      (∑ h ∈ Finset.range M, mv x W n u₀ r (j + h * r)) +
        (M : K) * armSum x W n u₀ r j :=
  finite_step_telescope (legSum x W n u₀ B) (mv x W n u₀ r)
    (armSum x W n u₀ r j) (fun h hh => by
      rw [← armSum_class x W per r j h]
      exact tr h hh)

/-- The exact endpoint correction is `M * C_r`: the moving-product cycle sum cancels by
periodicity of the opposite list. No periodicity of `legSum` is used. -/
theorem regular_cycle_drift {K : Type*} [Field K] (x W : ℕ → ℕ → K)
    {n u₀ B j r M : ℕ} (hru : r ∣ u₀)
    (perP : ∀ b, W (n - u₀) (b + M * r) = W (n - u₀) b)
    (tr : ∀ h < M,
      legSum x W n u₀ B (j + (h + 1) * r) - legSum x W n u₀ B (j + h * r) =
        mv x W n u₀ r (j + h * r) + armSum x W n u₀ r (j + h * r))
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b) :
    legSum x W n u₀ B (j + M * r) - legSum x W n u₀ B j =
      (M : K) * armSum x W n u₀ r j := by
  rw [regular_cycle_endpoint x W tr per, regular_cycle_moving_sum x W hru perP, zero_add]

/-- In characteristic zero, the uncorrected lower sum is cyclic at a fitting placement
exactly when the lower arm vanishes; this does not follow from list periodicity alone. -/
theorem regular_cycle_iff_arm_zero {K : Type*} [Field K] [CharZero K] (x W : ℕ → ℕ → K)
    {n u₀ B j r M : ℕ} [NeZero M] (hru : r ∣ u₀)
    (perP : ∀ b, W (n - u₀) (b + M * r) = W (n - u₀) b)
    (tr : ∀ h < M,
      legSum x W n u₀ B (j + (h + 1) * r) - legSum x W n u₀ B (j + h * r) =
        mv x W n u₀ r (j + h * r) + armSum x W n u₀ r (j + h * r))
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b) :
    legSum x W n u₀ B (j + M * r) = legSum x W n u₀ B j ↔
      armSum x W n u₀ r j = 0 := by
  have h := regular_cycle_drift x W hru perP tr per
  constructor
  · intro ht
    rw [ht, sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne M))
  · intro hc
    rw [hc, mul_zero] at h
    exact sub_eq_zero.mp h

/-- Subtracting the actual linear drift makes the lower sum cyclic on the fitting interval. -/
theorem regular_detrended_cycle {K : Type*} [Field K] (x W : ℕ → ℕ → K)
    {n u₀ B ρ κ r M : ℕ} (hru : r ∣ u₀)
    (perP : ∀ b, W (n - u₀) (b + M * r) = W (n - u₀) b)
    (tr : ∀ h < M,
      legSum x W n u₀ B (ρ + κ * r + (h + 1) * r) -
          legSum x W n u₀ B (ρ + κ * r + h * r) =
        mv x W n u₀ r (ρ + κ * r + h * r) +
          armSum x W n u₀ r (ρ + κ * r + h * r))
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b) :
    legSum x W n u₀ B (ρ + (κ + M) * r) - ((κ + M : ℕ) : K) * armSum x W n u₀ r ρ =
      legSum x W n u₀ B (ρ + κ * r) - (κ : K) * armSum x W n u₀ r ρ := by
  have h := regular_cycle_drift x W hru perP tr per
  rw [armSum_class x W per r ρ κ] at h
  have he : ρ + κ * r + M * r = ρ + (κ + M) * r := by ring
  rw [he] at h
  push_cast
  linear_combination h

/-- Character-by-character small-site exit: if the character moves the cost, no reflected
site is used. `E` is the Fourier transform of the affine-corrected telescope. -/
theorem weighted_character_small {L : Type*} [Field L] (z Hτ HW : L) (x : ℤ → L)
    (s b₁ : ℤ) (A : ℤ → Prop) (hz : z ≠ 0) (Ab₁ : A b₁)
    (hroot : z ^ (b₁ + s) = 1) (hmove : z ^ s ≠ 1)
    (E : ∀ b, A b → x b * (1 - z ^ (b + s)) * HW = (z ^ b - 1) * Hτ) :
    ∀ b, A b → x b * (1 - z ^ (b + s)) * HW = 0 := by
  have hb : z ^ b₁ ≠ 1 := by
    intro h
    apply hmove
    rw [zpow_add₀ hz, h, one_mul] at hroot
    exact hroot
  have hτ : Hτ = 0 := by
    have h := E b₁ Ab₁
    rw [hroot, sub_self, mul_zero, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hb)
  intro b Ab
  rw [E b Ab, hτ, mul_zero]

/-- When the cost is one `r`-step, the small site alone makes the cyclic lower sum constant.
No reflected site is required. -/
theorem cyclic_one_step_exit {K : Type*} [Field K] [CharZero K] {M : ℕ} [NeZero M]
    (τ w : ZMod M → K) (x c : ℤ → K) (A : ℤ → Prop) (b₁ : ℤ)
    (hb₁ : A b₁) (hb : (M : ℤ) ∣ b₁ + 1)
    (tel : ∀ b, A b → ∀ k : ZMod M,
      τ (k + b) - τ k = x b * (w k - w (k + b + 1)) + c b) :
    ∀ b, A b → ∀ k : ZMod M, x b * (w k - w (k + b + 1)) = 0 := by
  classical
  have sumdiff : ∀ (f : ZMod M → K) (d : ZMod M),
      (∑ k : ZMod M, (f (k + d) - f k)) = 0 := by
    intro f d
    have hshift : (∑ k : ZMod M, f (k + d)) = ∑ k : ZMod M, f k := by
      simpa only [Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight d) f
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  have hbz : (b₁ : ZMod M) + 1 = 0 := by
    rw [← Int.cast_one, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hb
  have htel : ∀ k : ZMod M, τ (k + b₁) - τ k = c b₁ := by
    intro k
    have h := tel b₁ hb₁ k
    rw [show k + (b₁ : ZMod M) + 1 = k by rw [add_assoc, hbz, add_zero],
      sub_self, mul_zero, zero_add] at h
    exact h
  have hc : (M : K) * c b₁ = 0 := by
    calc
      (M : K) * c b₁ = ∑ _k : ZMod M, c b₁ := by simp [ZMod.card, nsmul_eq_mul]
      _ = ∑ k : ZMod M, (τ (k + b₁) - τ k) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact (htel k).symm
      _ = 0 := sumdiff τ b₁
  have hc0 : c b₁ = 0 := (mul_eq_zero.mp hc).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne M))
  have hstep : ∀ k : ZMod M, τ (k + 1) = τ k := by
    intro k
    have h := htel (k + 1)
    rw [show k + 1 + (b₁ : ZMod M) = k by
      have : (b₁ : ZMod M) = -1 := eq_neg_of_add_eq_zero_left hbz
      rw [this]; ring, hc0, sub_eq_zero] at h
    exact h.symm
  have hconst : ∀ k : ZMod M, τ k = τ 0 := by
    have hn : ∀ n : ℕ, τ (n : ZMod M) = τ 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, hstep]
        exact ih
    intro k
    simpa only [ZMod.natCast_zmod_val] using hn k.val
  intro b Ab k
  have h := tel b Ab k
  rw [hconst (k + b), hconst k, sub_self] at h
  have hc' : (M : K) * c b = 0 := by
    calc
      (M : K) * c b = ∑ _k : ZMod M, c b := by simp [ZMod.card, nsmul_eq_mul]
      _ = ∑ k : ZMod M, -(x b * (w k - w (k + b + 1))) := by
        apply Finset.sum_congr rfl
        intro k hk
        have z := tel b Ab k
        rw [hconst (k + b), hconst k, sub_self] at z
        linear_combination -z
      _ = -(x b * ∑ k : ZMod M, (w k - w (k + (b : ZMod M) + 1))) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      _ = 0 := by
        have z := sumdiff w ((b : ZMod M) + 1)
        simp only [← add_assoc] at z
        have z' : (∑ k : ZMod M, (w k - w (k + (b : ZMod M) + 1))) =
            -(∑ k : ZMod M, (w (k + (b : ZMod M) + 1) - w k)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          ring
        rw [z', z, neg_zero, mul_zero, neg_zero]
  have hc0' : c b = 0 := (mul_eq_zero.mp hc').resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne M))
  rw [hc0', add_zero] at h
  exact h.symm

/-- Fourier weighted-site exit with a finite-window endpoint correction, rather than a false
periodicity hypothesis on the raw lower sum. The only cyclicized object is the detrended sum. -/
theorem regular_weighted_detrended {K : Type*} [Field K] [CharZero K] {M J : ℕ} [NeZero M]
    (t : ℕ → K) (w : ZMod M → K) (x c : ℤ → K) (C : K) (s R q b₁ : ℤ)
    (A : ℤ → Prop)
    (fit : ∀ b, A b → 0 ≤ b → ∀ k < M, k + b.toNat ≤ J)
    (tel : ∀ b, A b → 0 ≤ b → ∀ k < M,
      t (k + b.toNat) - t k =
        x b * (w (k : ZMod M) - w ((k : ZMod M) + b + s)) + c b)
    (drift : ∀ k, k + M ≤ J → t (k + M) - t k = (M : K) * C)
    (Mq : (M : ℤ) ∣ q) (MR : (M : ℤ) ∣ R)
    (Ab₁ : A b₁ ∧ 0 ≤ b₁) (Mb₁ : (M : ℤ) ∣ b₁ + s)
    (A₂ : s ≠ 1 → A (2 * q - 1) ∧ 0 ≤ 2 * q - 1)
    (A₃ : s ≠ 1 → A (R - s - (2 * q - 1)) ∧ 0 ≤ R - s - (2 * q - 1))
    (skew : s ≠ 1 → x (R - s - (2 * q - 1)) = -x (2 * q - 1)) :
    ∀ b, A b → 0 ≤ b → ∀ k : ZMod M,
      x b * (w k - w (k + b + s)) = 0 := by
  let T : ℕ → K := fun k => t k - (k : K) * C
  let τ : ZMod M → K := fun k => T k.val
  let c' : ℤ → K := fun b => c b - (b.toNat : K) * C
  have periodic : ∀ k, k + M * 1 ≤ J → T (k + M * 1) = T k := by
    intro k hk
    have h := drift k (by omega)
    have he : t (k + M) = t k + (M : K) * C := by linear_combination h
    dsimp [T]
    simp only [mul_one, Nat.cast_add]
    rw [he]
    ring
  have eqtel : ∀ b : ℤ, (A b ∧ 0 ≤ b) → ∀ k : ZMod M,
      τ (k + b) - τ k = x b * (w k - w (k + b + s)) + c' b := by
    intro b hb k
    have hk := ZMod.val_lt k
    have hn := tel b hb.1 hb.2 k.val hk
    have e : k + (b : ZMod M) = ((k.val + b.toNat : ℕ) : ZMod M) := by
      have eb : ((b.toNat : ℕ) : ZMod M) = (b : ZMod M) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hb.2]
      push_cast
      rw [ZMod.natCast_zmod_val, eb]
    have g := guard_cast (f := T) (M := M) (r := 1) (J := J) periodic 0
      (k.val + b.toNat) (by simpa using fit b hb.1 hb.2 k.val hk) _ e
    have left : τ (k + b) = T (k.val + b.toNat) := by
      change T (k + b).val = _
      simpa using g
    rw [left]
    change T (k.val + b.toNat) - T k.val =
      x b * (w k - w (k + b + s)) + c' b
    have kv : ((k.val : ℕ) : ZMod M) = k := ZMod.natCast_zmod_val k
    rw [kv] at hn
    dsimp [T, c']
    push_cast
    linear_combination hn
  intro b hb hb0 k
  by_cases hs1 : s = 1
  · subst s
    have z := cyclic_one_step_exit τ w x c' (fun b => A b ∧ 0 ≤ b) b₁ Ab₁ Mb₁
      (fun b hb k => by simpa only [Int.cast_one] using eqtel b hb k) b ⟨hb, hb0⟩ k
    simpa only [Int.cast_one] using z
  · exact Shifted.regular_products_vanish τ w x c' s R q b₁ (fun b => A b ∧ 0 ≤ b)
      eqtel Mq MR Ab₁ Mb₁ (A₂ hs1) (A₃ hs1) (skew hs1) b ⟨hb, hb0⟩ k

/-- The regular-window moving products vanish with finite-window drift correction. The supplied
site and one-step equations are on actual natural indices; neither `legSum` nor the carrier is
assumed periodic. -/
theorem regular_window_affine [CharZero K] (x W : ℕ → ℕ → K)
    {n u₀ B ρ r M J : ℕ} [NeZero M] (hru : r ∣ u₀)
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b)
    (perP : ∀ b, W (n - u₀) (b + M * r) = W (n - u₀) b)
    (Sb : ℕ → Prop)
    (fit : ∀ β, Sb β → ∀ κ < M, κ + β ≤ J)
    (site : ∀ β, Sb β → ∀ κ < M,
      legSum x W n u₀ B (β * r + (ρ + κ * r)) -
          legSum x W n u₀ B (ρ + κ * r) =
        mv x W n u₀ (β * r) (ρ + κ * r) +
          armSum x W n u₀ (β * r) (ρ + κ * r))
    (step : ∀ κ, κ + M ≤ J → ∀ h < M,
      legSum x W n u₀ B (ρ + κ * r + (h + 1) * r) -
          legSum x W n u₀ B (ρ + κ * r + h * r) =
        mv x W n u₀ r (ρ + κ * r + h * r) +
          armSum x W n u₀ r (ρ + κ * r + h * r))
    (s R q b₁ : ℤ) (hs : s = ((u₀ / r : ℕ) : ℤ))
    (Mq : (M : ℤ) ∣ q) (MR : (M : ℤ) ∣ R)
    (Ab₁ : 0 ≤ b₁ ∧ Sb b₁.toNat) (Mb₁ : (M : ℤ) ∣ b₁ + s)
    (A₂ : s ≠ 1 → 0 ≤ 2 * q - 1 ∧ Sb (2 * q - 1).toNat)
    (A₃ : s ≠ 1 → 0 ≤ R - s - (2 * q - 1) ∧ Sb (R - s - (2 * q - 1)).toNat)
    (skew : s ≠ 1 →
      x u₀ ((R - s - (2 * q - 1)).toNat * r) = -x u₀ ((2 * q - 1).toNat * r)) :
    ∀ β, Sb β → ∀ κ < M, mv x W n u₀ (β * r) (ρ + κ * r) = 0 := by
  let t : ℕ → K := fun κ => legSum x W n u₀ B (ρ + κ * r)
  let w : ZMod M → K := fun κ => W (n - u₀) (ρ + κ.val * r)
  let x' : ℤ → K := fun b => x u₀ (b.toNat * r)
  let c' : ℤ → K := fun b => armSum x W n u₀ (b.toNat * r) ρ
  have htel : ∀ b, (0 ≤ b ∧ Sb b.toNat) → 0 ≤ b → ∀ κ < M,
      t (κ + b.toNat) - t κ =
        x' b * (w (κ : ZMod M) - w ((κ : ZMod M) + b + s)) + c' b := by
    intro b hb _ κ hκ
    have hv : (((κ : ℕ) : ZMod M)).val = κ := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hκ]
    have e : ((κ : ℕ) : ZMod M) + (b : ZMod M) + (s : ZMod M) =
        ((κ + b.toNat + u₀ / r : ℕ) : ZMod M) := by
      have eb : ((b.toNat : ℕ) : ZMod M) = (b : ZMod M) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hb.1]
      rw [hs, Int.cast_natCast]
      push_cast
      rw [eb]
    have g := guard_cast (f := W (n - u₀)) (M := M) (r := r)
      (J := ρ + (κ + b.toNat + u₀ / r) * r)
      (fun j _ => perP j) ρ (κ + b.toNat + u₀ / r) le_rfl _ e
    have hw : w ((κ : ZMod M) + b + s) =
        W (n - u₀) ((ρ + κ * r) + b.toNat * r + u₀) := by
      change W (n - u₀) (ρ + (((κ : ZMod M) + b + s).val) * r) = _
      rw [g, show ρ + (κ + b.toNat + u₀ / r) * r =
          (ρ + κ * r) + b.toNat * r + u₀ by
        rw [add_mul, add_mul, Nat.div_mul_cancel hru]; ring]
    have h := site b.toNat hb.2 κ hκ
    have hh : b.toNat * r + (ρ + κ * r) = ρ + (κ + b.toNat) * r := by ring
    rw [hh, armSum_class x W per (b.toNat * r) ρ κ] at h
    simp only [t, w, hv, x', c', hw]
    unfold mv at h
    exact h
  have hd : ∀ κ, κ + M ≤ J → t (κ + M) - t κ = (M : K) * armSum x W n u₀ r ρ := by
    intro κ hk
    have h := regular_cycle_drift x W hru perP (step κ hk) per
    rw [armSum_class x W per r ρ κ] at h
    have he : ρ + κ * r + M * r = ρ + (κ + M) * r := by ring
    rw [he] at h
    exact h
  have H := regular_weighted_detrended t w x' c' (armSum x W n u₀ r ρ)
    s R q b₁ (fun b => 0 ≤ b ∧ Sb b.toNat)
    (fun b hb _ κ hκ => fit b.toNat hb.2 κ hκ) htel hd Mq MR
    ⟨Ab₁, Ab₁.1⟩ Mb₁ (fun hs1 => ⟨A₂ hs1, (A₂ hs1).1⟩)
    (fun hs1 => ⟨A₃ hs1, (A₃ hs1).1⟩) (fun hs1 => skew hs1)
  intro β hβ κ hκ
  have h := H (β : ℤ) ⟨by simp, by simpa using hβ⟩ (by simp) ((κ : ℕ) : ZMod M)
  have hv : (((κ : ℕ) : ZMod M)).val = κ := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hκ]
  have e : ((κ : ℕ) : ZMod M) + ((β : ℤ) : ZMod M) + (s : ZMod M) =
      ((κ + β + u₀ / r : ℕ) : ZMod M) := by
    rw [hs, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_add]
  have g := guard_cast (f := W (n - u₀)) (M := M) (r := r)
    (J := ρ + (κ + β + u₀ / r) * r)
    (fun j _ => perP j) ρ (κ + β + u₀ / r) le_rfl _ e
  simp only [x', Int.toNat_natCast, w, hv] at h
  rw [g] at h
  unfold mv
  rw [show ρ + (κ + β + u₀ / r) * r = (ρ + κ * r) + β * r + u₀ by
    rw [add_mul, add_mul, Nat.div_mul_cancel hru]; ring] at h
  exact h

/-- The integer reflected site is the actual natural reflected carrier position, with no
unjustified use of cyclic reindexing. -/
theorem regular_reflected_index {B u r : ℕ} {R s a : ℤ}
    (hrB : r ∣ B) (hru : r ∣ u)
    (hR : R = ((B / r : ℕ) : ℤ)) (hs : s = ((u / r : ℕ) : ℤ))
    (ha : 0 ≤ a) (hb : 0 ≤ R - s - a) :
    (R - s - a).toNat * r = B - u - a.toNat * r := by
  have hnat : (R - s - a).toNat + u / r + a.toNat = B / r := by omega
  have hmul := congrArg (fun k : ℕ => k * r) hnat
  rw [Nat.add_mul, Nat.add_mul, Nat.div_mul_cancel hru, Nat.div_mul_cancel hrB] at hmul
  omega

/-- At positive cost below `P = M r`, the small Fourier site is the actual `P-u`, and its
step index plus the cost is exactly one cycle. -/
theorem regular_small_site {M r u : ℕ} (hr : 0 < r) (hru : r ∣ u)
    (hu : 0 < u) (hsmall : u < M * r) :
    (M - u / r) * r = M * r - u ∧ (M - u / r) * r < M * r ∧
      (M : ℤ) ∣ (((M - u / r : ℕ) : ℤ) + ((u / r : ℕ) : ℤ)) := by
  have hq : u / r < M := (Nat.div_lt_iff_lt_mul hr).2 hsmall
  have heq : (M - u / r) * r + u = M * r := by
    calc
      (M - u / r) * r + u = (M - u / r) * r + (u / r) * r := by
        rw [Nat.div_mul_cancel hru]
      _ = (M - u / r + u / r) * r := by ring
      _ = M * r := by rw [Nat.sub_add_cancel (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  have hi : (((M - u / r : ℕ) : ℤ) + ((u / r : ℕ) : ℤ)) = M := by
    exact_mod_cast Nat.sub_add_cancel (show u / r ≤ M by omega)
  rw [hi]

/-- At zero cost the literal-zero site replaces the formal site `P`, which may lie on `p`. -/
theorem regular_zero_small_site (M : ℕ) : (M : ℤ) ∣ (0 : ℤ) + 0 := by simp

/-- The far Fourier site is the actual position `2p-r`, not merely a residue class. -/
theorem regular_far_site {p r : ℕ} {q : ℤ} (hp : 0 < p) (hrp : r ∣ p)
    (hq : q = ((p / r : ℕ) : ℤ)) :
    (2 * q - 1).toNat * r = 2 * p - r := by
  have hr : 0 < r := by
    by_contra h
    have : r = 0 := by omega
    subst r
    have : p = 0 := by simpa using hrp
    omega
  have hpr : r ≤ p := Nat.le_of_dvd hp hrp
  have hqpos : 0 < p / r := Nat.div_pos hpr hr
  have ha : (2 * q - 1).toNat = 2 * (p / r) - 1 := by omega
  rw [ha]
  have he : (2 * (p / r) - 1) * r + r = 2 * p := by
    calc
      (2 * (p / r) - 1) * r + r = (2 * (p / r) - 1 + 1) * r := by ring
      _ = (2 * (p / r)) * r := by congr 1; omega
      _ = 2 * p := by rw [Nat.mul_assoc, Nat.div_mul_cancel hrp]
  omega

/-- Regular-window vanishing on actual carrier entries and the bounded physical completion.
The remaining placement and grade-zero checks are exactly the displayed `RegularTest` premises;
the skew value at the reflected required site is derived from the skew matrix. -/
theorem physical_regular_window {X Y : ℕ → ℕ → HField}
    {B p n u₀ ρ r M J : ℕ} [NeZero M] (F₀ : ℕ → HField)
    (skX : ∀ i j, X i j = -X j i)
    (pol : ∀ i ≤ B, ∀ j ≤ B, ∀ k ≤ B,
      SkewExistenceAyb.polTerm X Y i j k + SkewExistenceAyb.polTerm X Y j k i +
        SkewExistenceAyb.polTerm X Y k i j = 0)
    (vY : ∀ i j, i + j < B → Y i j = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ B →
      oppositeList Y B z (b + p) = oppositeList Y B z b)
    (strict : ∀ a b, a + b < B → X a b ≠ 0 → p ∣ a ∧ p ∣ b) (pB : p ∣ B)
    (hp : 0 < p)
    (hm : MinWeight (carrierList X B) (fittedCompletion Y B p F₀) n p)
    (hr : periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) (n - u₀) = r)
    (hu : u₀ ≤ n) (hrp : r ∣ p) (hru : r ∣ u₀)
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b,
      fittedCompletion Y B p F₀ (n - u) (b + r) = fittedCompletion Y B p F₀ (n - u) b)
    (perP : ∀ b, fittedCompletion Y B p F₀ (n - u₀) (b + M * r) =
      fittedCompletion Y B p F₀ (n - u₀) b)
    (x0 : ∀ u ≤ n, carrierList X B u 0 = 0)
    (hi : ∀ u < u₀, ∀ c b, Admissible X B c → Admissible X B b →
      (c = 0 ∨ ¬ p ∣ c) → (b = 0 ∨ ¬ p ∣ b) → c + b + n ≤ B →
      mv (carrierList X B) (fittedCompletion Y B p F₀) n u c b = 0)
    (Sb : ℕ → Prop)
    (siteOff : ∀ β, Sb β → β * r = 0 ∨ ¬ p ∣ β * r)
    (stepOff : r = 0 ∨ ¬ p ∣ r)
    (fit : ∀ β, Sb β → ∀ κ < M, κ + β ≤ J)
    (siteTest : ∀ β, Sb β → ∀ κ < M,
      RegularTest X Y (fittedCompletion Y B p F₀) B n u₀ r (β * r) (ρ + κ * r))
    (stepTest : ∀ κ, κ + M ≤ J → ∀ h < M,
      RegularTest X Y (fittedCompletion Y B p F₀) B n u₀ r r (ρ + κ * r + h * r))
    (s R q b₁ : ℤ) (hs : s = ((u₀ / r : ℕ) : ℤ))
    (Mq : (M : ℤ) ∣ q) (MR : (M : ℤ) ∣ R)
    (Ab₁ : 0 ≤ b₁ ∧ Sb b₁.toNat) (Mb₁ : (M : ℤ) ∣ b₁ + s)
    (A₂ : s ≠ 1 → 0 ≤ 2 * q - 1 ∧ Sb (2 * q - 1).toNat)
    (A₃ : s ≠ 1 → 0 ≤ R - s - (2 * q - 1) ∧ Sb (R - s - (2 * q - 1)).toNat)
    (hR : R = ((B / r : ℕ) : ℤ)) (hq : q = ((p / r : ℕ) : ℤ)) :
    ∀ β, Sb β → ∀ κ < M,
      mv (carrierList X B) (fittedCompletion Y B p F₀) n u₀ (β * r) (ρ + κ * r) = 0 := by
  let W := fittedCompletion Y B p F₀
  have hfit := fittedCompletion_agrees F₀ fitPeriod
  have A0 : Admissible X B 0 := admissible_of_strict strict pB (by omega) (Or.inl rfl)
  have loc : ∀ a j, r ∣ a → RegularTest X Y W B n u₀ r a j → (a = 0 ∨ ¬ p ∣ a) →
      legSum (carrierList X B) W n u₀ B (a + j) -
          legSum (carrierList X B) W n u₀ B j =
        mv (carrierList X B) W n u₀ a j + armSum (carrierList X B) W n u₀ a j :=
    fun a j ha ht hoff =>
      regular_test_telescope skX pol vY hfit hm hr hu hrp hru ha A0 ht hoff per x0 hi
  have hsite : ∀ β, Sb β → ∀ κ < M,
      legSum (carrierList X B) W n u₀ B (β * r + (ρ + κ * r)) -
          legSum (carrierList X B) W n u₀ B (ρ + κ * r) =
        mv (carrierList X B) W n u₀ (β * r) (ρ + κ * r) +
          armSum (carrierList X B) W n u₀ (β * r) (ρ + κ * r) :=
    fun β hb κ hk =>
      loc (β * r) (ρ + κ * r) (dvd_mul_left r β) (siteTest β hb κ hk) (siteOff β hb)
  have hstep : ∀ κ, κ + M ≤ J → ∀ h < M,
      legSum (carrierList X B) W n u₀ B (ρ + κ * r + (h + 1) * r) -
          legSum (carrierList X B) W n u₀ B (ρ + κ * r + h * r) =
        mv (carrierList X B) W n u₀ r (ρ + κ * r + h * r) +
          armSum (carrierList X B) W n u₀ r (ρ + κ * r + h * r) := by
    intro κ hk h hh
    have z := loc r (ρ + κ * r + h * r) (dvd_refl r) (stepTest κ hk h hh) stepOff
    have he : r + (ρ + κ * r + h * r) = ρ + κ * r + (h + 1) * r := by ring
    rw [he] at z
    exact z
  have skew : s ≠ 1 → carrierList X B u₀ ((R - s - (2 * q - 1)).toNat * r) =
      -carrierList X B u₀ ((2 * q - 1).toNat * r) := by
    intro hs1
    have hfar : 2 * p - r + u₀ ≤ B := by
      have z := (siteTest (2 * q - 1).toNat (A₂ hs1).2 0 (NeZero.pos M)).1
      rw [regular_far_site hp hrp hq] at z
      omega
    have hphysical : (2 * q - 1).toNat * r + u₀ ≤ B := by
      rw [regular_far_site hp hrp hq]
      exact hfar
    have hskew := carrier_skew_retime skX (n := u₀) (u := u₀)
      (c := (2 * q - 1).toNat * r) (le_refl u₀) hphysical
    rw [regular_reflected_index (hrp.trans pB) hru hR hs (A₂ hs1).1 (A₃ hs1).1]
    simpa using hskew
  exact regular_window_affine (carrierList X B) W hru per perP Sb fit hsite hstep
    s R q b₁ hs Mq MR Ab₁ Mb₁ A₂ A₃ skew

/-- Reflection about a box side divisible by `p` preserves being off the `p`-axis. -/
theorem off_axis_box_reflect {p B b : ℕ} (pB : p ∣ B) (hb : b ≤ B) (off : ¬ p ∣ b) :
    ¬ p ∣ B - b := by
  intro h
  apply off
  have hd := Nat.dvd_sub pB h
  rwa [Nat.sub_sub_self hb] at hd

/-- At three off-axis positions, the grade-zero term is transferred using only the measured
private profile; none of the six endpoint samples is a grid omission. -/
theorem paired_zero_off_axis {X Y : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B p n i j k : ℕ} (pB : p ∣ B) (hs : i + j + k + n = B)
    (hi : ¬ p ∣ i) (hj : ¬ p ∣ j) (hk : ¬ p ∣ k)
    (hprivate : ∀ b, b ≤ B → ¬ p ∣ b → W 0 b = oppositeList Y B 0 b) :
    triple (carrierList X B) W n n i j k =
      triple (carrierList X B) (oppositeList Y B) n n i j k := by
  have hi' := off_axis_box_reflect pB (b := i) (by omega) hi
  have hj' := off_axis_box_reflect pB (b := j) (by omega) hj
  have hk' := off_axis_box_reflect pB (b := k) (by omega) hk
  unfold triple mv
  simp only [Nat.sub_self]
  rw [show j + i + n = B - k by omega, show k + j + n = B - i by omega,
    show i + k + n = B - j by omega,
    hprivate j (by omega) hj, hprivate (B - k) (by omega) hk',
    hprivate k (by omega) hk, hprivate (B - i) (by omega) hi',
    hprivate i (by omega) hi, hprivate (B - j) (by omega) hj']

/-- At one literal-zero position, the two omitted endpoints cancel as a pair by skewness of
the carrier and reflection of the two grade-zero lists. No pointwise cap equality is used. -/
theorem paired_zero_literal {X Y : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B p n j k : ℕ} (skX : ∀ i h, X i h = -X h i) (skY : ∀ i h, Y i h = -Y h i)
    (pB : p ∣ B) (hs : j + k + n = B) (x0 : carrierList X B n 0 = 0)
    (hj : j = 0 ∨ ¬ p ∣ j) (hk : k = 0 ∨ ¬ p ∣ k)
    (hprivate : ∀ b, b ≤ B → ¬ p ∣ b → W 0 b = oppositeList Y B 0 b)
    (caps : W 0 0 = -W 0 B) :
    triple (carrierList X B) W n n 0 j k =
      triple (carrierList X B) (oppositeList Y B) n n 0 j k := by
  have hsk := carrier_skew_retime skX (B := B) (n := n) (u := n) (c := j) le_rfl (by omega)
  have hxk : carrierList X B n k = -carrierList X B n j := by
    simpa only [Nat.sub_self, add_zero, show B - n - j = k by omega] using hsk
  by_cases hzero : carrierList X B n j = 0
  · have hxk0 : carrierList X B n k = 0 := by rw [hxk, hzero, neg_zero]
    simp [triple, mv, x0, hzero, hxk0]
  · have hj0 : j ≠ 0 := by intro h; subst j; exact hzero x0
    have hk0 : k ≠ 0 := by
      intro h
      subst k
      rw [x0] at hxk
      exact hzero (neg_eq_zero.mp hxk.symm)
    have hjp : ¬ p ∣ j := hj.resolve_left hj0
    have hkp : ¬ p ∣ k := hk.resolve_left hk0
    have hbj := off_axis_box_reflect pB (b := j) (by omega) hjp
    have rawcaps := reflect_of_skew (B := B) skY 0 0 (by omega)
    simp only [Nat.sub_zero] at rawcaps
    unfold triple mv
    simp only [Nat.sub_self, x0, zero_mul, zero_add, zero_add, hxk]
    rw [show k + j + n = B by omega, show k + n = B - j by omega,
      hprivate k (by omega) hkp, hprivate (B - j) (by omega) hbj, caps, rawcaps]
    ring

/-- The zero-completed profile agrees at each fitted off-`p` grade-zero point if its first
private window and each fitting private period step agree with the physical list. -/
theorem fittedCompletion_private {Y : ℕ → ℕ → HField} {B p : ℕ} (F₀ : ℕ → HField)
    (hp : 0 < p)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y B 0 b)
    (step : ∀ b, b + p ≤ B → ¬ p ∣ b →
      oppositeList Y B 0 (b + p) = oppositeList Y B 0 b) :
    ∀ b, b ≤ B → ¬ p ∣ b →
      fittedCompletion Y B p F₀ 0 b = oppositeList Y B 0 b := by
  intro b hb hoff
  have hrem : ¬ p ∣ b % p := by
    intro h
    apply hoff
    have hd : p ∣ b % p + (b / p) * p := dvd_add h (dvd_mul_left p _)
    rwa [Nat.mul_comm (b / p) p, Nat.mod_add_div] at hd
  have iter : ∀ t a, a + t * p ≤ B → ¬ p ∣ a →
      oppositeList Y B 0 (a + t * p) = oppositeList Y B 0 a := by
    intro t
    induction t with
    | zero => intro a _ _; simp
    | succ t ih =>
      intro a ha hoff'
      have haoff : ¬ p ∣ a + t * p := by
        intro hd
        apply hoff'
        have hz := Nat.dvd_sub hd (dvd_mul_left p t)
        rwa [show a + t * p - t * p = a by omega] at hz
      have he : a + (t + 1) * p = (a + t * p) + p := by ring
      rw [he, step _ (by omega) haoff, ih a (by omega) hoff']
  have hsplit : b % p + b / p * p = b := by
    simpa [Nat.mul_comm] using Nat.mod_add_div b p
  have hiter := iter (b / p) (b % p) (by omega) hrem
  rw [hsplit] at hiter
  simp only [fittedCompletion, ↓reduceIte]
  rw [base _ (Nat.mod_lt b hp) hrem]
  exact hiter.symm

/-- Zero-completion at the grid phase gives the reflected pair of literal caps. -/
theorem fittedCompletion_caps {Y : ℕ → ℕ → HField} {B p : ℕ} (F₀ : ℕ → HField)
    (pB : p ∣ B) (hzero : F₀ 0 = 0) :
    fittedCompletion Y B p F₀ 0 0 = -fittedCompletion Y B p F₀ 0 B := by
  simp [fittedCompletion, Nat.mod_eq_zero_of_dvd pB, hzero]

/-- The full grade-zero triple transfers on actual admissible positions. A literal zero is
handled by the paired-cap cancellation, never by identifying the omitted cap separately. -/
theorem paired_zero_from_private {X Y : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B p n i j k : ℕ} (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pB : p ∣ B) (hs : i + j + k + n = B) (x0 : carrierList X B n 0 = 0)
    (hi : i = 0 ∨ ¬ p ∣ i) (hj : j = 0 ∨ ¬ p ∣ j) (hk : k = 0 ∨ ¬ p ∣ k)
    (hprivate : ∀ b, b ≤ B → ¬ p ∣ b → W 0 b = oppositeList Y B 0 b)
    (caps : W 0 0 = -W 0 B) :
    triple (carrierList X B) W n n i j k =
      triple (carrierList X B) (oppositeList Y B) n n i j k := by
  by_cases hi0 : i = 0
  · subst i
    exact paired_zero_literal skX skY pB (by omega) x0 hj hk hprivate caps
  by_cases hj0 : j = 0
  · subst j
    have h := paired_zero_literal skX skY pB (j := k) (k := i)
      (by omega) x0 hk hi hprivate caps
    unfold triple at h ⊢
    linear_combination h
  by_cases hk0 : k = 0
  · subst k
    have h := paired_zero_literal skX skY pB (j := i) (k := j)
      (by omega) x0 hi hj hprivate caps
    unfold triple at h ⊢
    linear_combination h
  · exact paired_zero_off_axis pB hs (hi.resolve_left hi0) (hj.resolve_left hj0)
      (hk.resolve_left hk0) hprivate

/-- Every grade-zero singular-window triple transfers from the fitting private profile.
Literal zero uses the paired-cap identity. -/
theorem singular_pairs_of_completed_private {X Y : ℕ → ℕ → HField}
    {B p n u₀ r M : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ i j, X i j = -X j i) (skY : ∀ i j, Y i j = -Y j i)
    (strict : ∀ i j, i + j < B → X i j ≠ 0 → p ∣ i ∧ p ∣ j)
    (pB : p ∣ B) (hp : 0 < p) (hrp : r ∣ p) (hru : r ∣ u₀) (hu : u₀ < n)
    (hsmall : n - u₀ < r) (hP : M * r ≤ p) (hfit : 2 * (M * r) + n ≤ B)
    (x0 : carrierList X B n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y B 0 b)
    (step : ∀ b, b + p ≤ B → ¬ p ∣ b →
      oppositeList Y B 0 (b + p) = oppositeList Y B 0 b) :
    ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r →
      triple (carrierList X B) (fittedCompletion Y B p F₀) n n a j (B - n - a - j) =
        triple (carrierList X B) (oppositeList Y B) n n a j (B - n - a - j) := by
  obtain ⟨_, _, hoff⟩ := singular_box_positions strict hrp pB hru hu hsmall hP hfit
  have hprivate := fittedCompletion_private F₀ hp base step
  have caps := fittedCompletion_caps (Y := Y) F₀ pB hzero
  intro a j ha ha' hj hj'
  have hao : a = 0 ∨ ¬ p ∣ a := by
    by_cases h : a = 0
    · exact Or.inl h
    · exact Or.inr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hjo : j = 0 ∨ ¬ p ∣ j := by
    by_cases h : j = 0
    · exact Or.inl h
    · exact Or.inr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  exact paired_zero_from_private skX skY pB (by omega) x0 hao hjo
    (Or.inr (hoff a j ha ha' hj hj')) hprivate caps

/-- Every regular site has an actual representative `0 < ρ < r` with both required regular
residues; no class or window position is postulated. -/
theorem regular_class_representative {j v r : ℕ} (hr : 0 < r)
    (hj : ¬ r ∣ j) (hjv : ¬ r ∣ j + v) :
    0 < j % r ∧ j % r < r ∧ ¬ r ∣ j % r + v ∧
      j = j % r + (j / r) * r := by
  have hrem : j % r ≠ 0 := fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have hreg : ¬ r ∣ j % r + v := by
    intro h
    apply hjv
    have hd : r ∣ (j % r + v) + (j / r) * r := dvd_add h (dvd_mul_left r _)
    have he : (j % r + v) + (j / r) * r = j + v := by
      have hz := Nat.mod_add_div j r
      rw [Nat.mul_comm r (j / r)] at hz
      omega
    rwa [he] at hd
  exact ⟨Nat.pos_of_ne_zero hrem, Nat.mod_lt j hr, hreg, by
    simpa [Nat.mul_comm] using (Nat.mod_add_div j r).symm⟩

/-- The regular physical test, including both paired grade-zero omissions, follows from
fitting private-profile comparisons and the actual residue and box bounds. -/
theorem regularTest_of_completed_private {X Y : ℕ → ℕ → HField}
    {B p n u r a ρ κ : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ i j, X i j = -X j i) (skY : ∀ i j, Y i j = -Y j i)
    (strict : ∀ i j, i + j < B → X i j ≠ 0 → p ∣ i ∧ p ∣ j)
    (pB : p ∣ B) (hp : 0 < p) (hrp : r ∣ p) (hru : r ∣ u) (hra : r ∣ a) (hu : u ≤ n)
    (hρ : 0 < ρ) (hρr : ρ < r) (hρv : ¬ r ∣ ρ + (n - u))
    (ha : a = 0 ∨ ¬ p ∣ a) (hfit : a + (ρ + κ * r) + n ≤ B)
    (x0 : carrierList X B n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y B 0 b)
    (step : ∀ b, b + p ≤ B → ¬ p ∣ b →
      oppositeList Y B 0 (b + p) = oppositeList Y B 0 b) :
    RegularTest X Y (fittedCompletion Y B p F₀) B n u r a (ρ + κ * r) := by
  have hρn : ¬ r ∣ ρ := Nat.not_dvd_of_pos_of_lt hρ hρr
  have hj : ¬ r ∣ (ρ + κ * r) + u := by
    intro h
    apply hρn
    have hd := Nat.dvd_sub h (dvd_add (dvd_mul_left r κ) hru)
    rwa [show ρ + κ * r + u - (κ * r + u) = ρ by omega] at hd
  have haj : ¬ r ∣ a + (ρ + κ * r) + u := by
    intro h
    apply hρn
    have hd := Nat.dvd_sub h (dvd_add (dvd_add hra (dvd_mul_left r κ)) hru)
    rwa [show a + (ρ + κ * r) + u - (a + κ * r + u) = ρ by omega] at hd
  have hk : ¬ r ∣ (B - n - a - (ρ + κ * r)) + u := by
    intro h
    apply hρv
    have hd := Nat.dvd_sub (hrp.trans pB) h
    have he := Nat.dvd_sub hd (dvd_add hra (dvd_mul_left r κ))
    rwa [show B - ((B - n - a - (ρ + κ * r)) + u) - (a + κ * r) =
      ρ + (n - u) by omega] at he
  have hjp : ¬ p ∣ ρ + κ * r := fun h => hj (dvd_add (hrp.trans h) hru)
  have hajp : ¬ p ∣ a + (ρ + κ * r) := fun h => haj (dvd_add (hrp.trans h) hru)
  have hkp : ¬ p ∣ B - n - a - (ρ + κ * r) := fun h => hk (dvd_add (hrp.trans h) hru)
  have hprivate := fittedCompletion_private F₀ hp base step
  have caps := fittedCompletion_caps (Y := Y) F₀ pB hzero
  have pair₁ := paired_zero_from_private skX skY pB
    (i := a) (j := ρ + κ * r) (k := B - n - a - (ρ + κ * r))
    (by omega) x0 ha (Or.inr hjp) (Or.inr hkp) hprivate caps
  have pair₂ := paired_zero_from_private skX skY pB
    (i := 0) (j := a + (ρ + κ * r)) (k := B - n - a - (ρ + κ * r))
    (by omega) x0 (Or.inl rfl) (Or.inr hajp) (Or.inr hkp) hprivate caps
  exact regularTest_of_physical strict pB hrp hru hra hu hρ hρr hρv ha hfit pair₁ pair₂

/-- All finite regular-window placement tests follow from the physical width condition
`I ≥ P+v`, private-profile comparisons and the explicit regular residue. The step range is
bounded by the actual remaining box length, not by a cyclic extension of carrier entries. -/
theorem regularTests_from_width {X Y : ℕ → ℕ → HField}
    {B p n u r M ρ : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ i j, X i j = -X j i) (skY : ∀ i j, Y i j = -Y j i)
    (strict : ∀ i j, i + j < B → X i j ≠ 0 → p ∣ i ∧ p ∣ j)
    (pB : p ∣ B) (hp : 0 < p) (hrp : r ∣ p) (hru : r ∣ u) (hu : u ≤ n)
    (hρ : 0 < ρ) (hρr : ρ < r) (hρv : ¬ r ∣ ρ + (n - u))
    (hrp' : r < p) (hstart : ρ + n ≤ B)
    (x0 : carrierList X B n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y B 0 b)
    (step : ∀ b, b + p ≤ B → ¬ p ∣ b →
      oppositeList Y B 0 (b + p) = oppositeList Y B 0 b)
    (Sb : ℕ → Prop)
    (siteOff : ∀ β, Sb β → β * r = 0 ∨ ¬ p ∣ β * r)
    (remaining : ∀ β, Sb β → β * r + u ≤ B ∧
      M * r + (n - u) ≤ B - β * r - u) :
    (∀ β, Sb β → ∀ κ < M, κ + β ≤ (B - n - ρ) / r) ∧
    (∀ β, Sb β → ∀ κ < M,
      RegularTest X Y (fittedCompletion Y B p F₀) B n u r (β * r) (ρ + κ * r)) ∧
    (∀ κ, κ + M ≤ (B - n - ρ) / r → ∀ h < M,
      RegularTest X Y (fittedCompletion Y B p F₀) B n u r r (ρ + κ * r + h * r)) := by
  have hr : 0 < r := by omega
  have grid : ρ + ((B - n - ρ) / r) * r + n ≤ B := by
    have h := Nat.div_mul_le_self (B - n - ρ) r
    omega
  have sitefit : ∀ β, Sb β → ∀ κ < M, β * r + (ρ + κ * r) + n ≤ B := by
    intro β hb κ hk
    exact regular_window_fit hu (remaining β hb).1 hρr hk rfl (remaining β hb).2
  refine ⟨?_, ?_, ?_⟩
  · intro β hb κ hk
    apply (Nat.le_div_iff_mul_le hr).2
    have h := sitefit β hb κ hk
    rw [Nat.add_mul]
    omega
  · intro β hb κ hk
    exact regularTest_of_completed_private F₀ skX skY strict pB hp hrp hru
      (dvd_mul_left r β) hu hρ hρr hρv (siteOff β hb) (sitefit β hb κ hk)
      x0 hzero base step
  · intro κ hk h hh
    have hmul : (κ + h + 1) * r ≤ ((B - n - ρ) / r) * r :=
      Nat.mul_le_mul_right r (by omega)
    have hfit : r + (ρ + (κ + h) * r) + n ≤ B := by
      rw [show (κ + h + 1) * r = (κ + h) * r + r by ring] at hmul
      omega
    have ho : r = 0 ∨ ¬ p ∣ r :=
      Or.inr (Nat.not_dvd_of_pos_of_lt hr hrp')
    have ht := regularTest_of_completed_private F₀ skX skY strict pB hp hrp hru
      (dvd_refl r) hu hρ hρr hρv ho hfit x0 hzero base step
    simpa only [Nat.add_mul, Nat.add_assoc] using ht

/-- If the remaining length at a site is short, the skew-reflected site's remaining length
is at least `P+v` under the width and grade bounds of `subsec:equal-head`. -/
theorem short_reflected_geometry {B p n u P a : ℕ} (hB : 4 * p ≤ B)
    (hn : 2 * n ≤ p) (hu : u ≤ n) (hP : P ≤ p) (hafit : a + u ≤ B)
    (hshort : B - a - u < P + (n - u)) :
    P + (n - u) ≤ B - (B - a - u) - u := by
  omega

/-- The reflected site stays off `p` whenever the original shift is off `p`. -/
theorem reflected_site_off_axis {B p a u : ℕ} (pB : p ∣ B) (fit : a + u ≤ B)
    (hoff : ¬ p ∣ a + u) : ¬ p ∣ B - a - u := by
  intro h
  apply hoff
  have hd := Nat.dvd_sub pB h
  rwa [show B - (B - a - u) = a + u by omega] at hd

/-- Under the paper's width and grade bounds, the far site `2p-r` and its actual skew mate
are off `p` and each has at least `P+v` remaining, provided `u ≠ r`. -/
theorem far_reflected_geometry {B p n u r P : ℕ} (hr : 0 < r)
    (pB : p ∣ B) (hwidth : 4 * p ≤ B) (hn : 2 * n ≤ p) (hrsmall : 2 * r ≤ p)
    (hu : u ≤ n) (huneq : u ≠ r) (hP : P ≤ p) :
    ¬ p ∣ 2 * p - r ∧ ¬ p ∣ B - u - (2 * p - r) ∧
      P + (n - u) ≤ B - (2 * p - r) - u ∧
      P + (n - u) ≤ B - (B - u - (2 * p - r)) - u := by
  have hp2 : p ∣ 2 * p := dvd_mul_left p 2
  have hrp : ¬ p ∣ r := Nat.not_dvd_of_pos_of_lt hr (by omega)
  have hfar : ¬ p ∣ 2 * p - r := by
    intro h
    apply hrp
    have hd := Nat.dvd_sub hp2 h
    rwa [show 2 * p - (2 * p - r) = r by omega] at hd
  have hshift : ¬ p ∣ (2 * p - r) + u := by
    intro h
    by_cases hur : r < u
    · have hd := Nat.dvd_sub h hp2
      have hd' : p ∣ u - r := by
        rwa [show (2 * p - r) + u - 2 * p = u - r by omega] at hd
      have hl := Nat.le_of_dvd (show 0 < u - r by omega) hd'
      omega
    · have hd := Nat.dvd_sub hp2 h
      have hd' : p ∣ r - u := by
        rwa [show 2 * p - ((2 * p - r) + u) = r - u by omega] at hd
      have hl := Nat.le_of_dvd (show 0 < r - u by omega) hd'
      omega
  have hmate : ¬ p ∣ B - u - (2 * p - r) := by
    have h := reflected_site_off_axis pB (a := 2 * p - r) (u := u) (by omega) hshift
    simpa only [Nat.sub_sub, Nat.add_comm] using h
  exact ⟨hfar, hmate, by omega, by omega⟩

/-- A nontrivial character fixed by `z^(u/r)` excludes the exceptional cost `u=r`. -/
theorem fixed_character_excludes_one {L : Type*} [Field L] (z : L) {u r : ℕ}
    (hr : 0 < r) (hz : z ≠ 1) (hfixed : z ^ (u / r) = 1) : u ≠ r := by
  intro h
  subst u
  have : r / r = 1 := Nat.div_self (by omega)
  rw [this, pow_one] at hfixed
  exact hz hfixed

/-- Actual off-axis or literal-zero site with enough remaining length for the full window. -/
def LongRegularSite (B p n u r M β : ℕ) : Prop :=
  (β * r = 0 ∨ ¬ p ∣ β * r) ∧ β * r + u ≤ B ∧
    M * r + (n - u) ≤ B - β * r - u

/-- The small weighted site exists in the physical long-window domain. At cost zero it is the
literal zero; otherwise it is `P-u`. -/
theorem long_small_site {B p n u r M : ℕ} (hr : 0 < r) (hru : r ∣ u)
    (hwidth : 4 * p ≤ B) (hn : 2 * n ≤ p) (hu : u ≤ n)
    (hP : M * r ≤ p) (huP : u < M * r) :
    ∃ b₁ : ℤ, 0 ≤ b₁ ∧ LongRegularSite B p n u r M b₁.toNat ∧
      (M : ℤ) ∣ b₁ + ((u / r : ℕ) : ℤ) := by
  by_cases hz : u = 0
  · subst u
    refine ⟨0, by simp, ?_, by simp⟩
    simp only [Int.toNat_zero]
    unfold LongRegularSite
    simp only [zero_mul, zero_add, Nat.sub_zero]
    exact ⟨Or.inl trivial, by omega, by omega⟩
  · have hu0 : 0 < u := Nat.pos_of_ne_zero hz
    obtain ⟨ha, hlt, hdiv⟩ := regular_small_site hr hru hu0 huP
    refine ⟨((M - u / r : ℕ) : ℤ), by positivity, ?_, ?_⟩
    · simp only [Int.toNat_natCast]
      have hapos : 0 < (M - u / r) * r := by omega
      have haoff : ¬ p ∣ (M - u / r) * r :=
        Nat.not_dvd_of_pos_of_lt hapos (by omega)
      exact ⟨Or.inr haoff, by omega, by omega⟩
    · exact hdiv

/-- A physical cycle dividing a length gives the corresponding divisibility in step units. -/
theorem cycle_quotient_dvd {M r N : ℕ} (hr : 0 < r) (h : M * r ∣ N) : M ∣ N / r := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rw [hk, show M * r * k = r * (M * k) by ring, Nat.mul_div_cancel_left _ hr]

/-- The integer far-site and reflected-site coordinates are nonnegative under the physical
width bound. -/
theorem far_indices_nonnegative {B p n u r : ℕ} {s R q : ℤ}
    (hp : 0 < p) (hr : 0 < r) (hrp : r ∣ p) (hru : r ∣ u)
    (hwidth : 4 * p ≤ B) (hn : 2 * n ≤ p) (hu : u ≤ n)
    (hs : s = ((u / r : ℕ) : ℤ)) (hR : R = ((B / r : ℕ) : ℤ))
    (hq : q = ((p / r : ℕ) : ℤ)) :
    0 ≤ 2 * q - 1 ∧ 0 ≤ R - s - (2 * q - 1) := by
  have hpr : r ≤ p := Nat.le_of_dvd hp hrp
  have hqpos : 0 < p / r := Nat.div_pos hpr hr
  have hA₂ : 0 ≤ 2 * q - 1 := by omega
  have hfar := regular_far_site hp hrp hq
  have hmul : (u / r + (2 * q - 1).toNat) * r ≤ B := by
    rw [Nat.add_mul, Nat.div_mul_cancel hru, hfar]
    omega
  have hle : u / r + (2 * q - 1).toNat ≤ B / r :=
    (Nat.le_div_iff_mul_le hr).2 hmul
  exact ⟨hA₂, by omega⟩

/-- The two skew sites required only in the fixed-character case are actual long-window
sites. When `u=r`, no such assertion is made; the one-step small-site exit handles that case. -/
theorem long_far_sites {B p n u r M : ℕ} {s R q : ℤ} (hp : 0 < p) (hr : 0 < r)
    (pB : p ∣ B) (hwidth : 4 * p ≤ B) (hn : 2 * n ≤ p) (hrsmall : 2 * r ≤ p)
    (hu : u ≤ n) (hP : M * r ≤ p) (hrp : r ∣ p) (hru : r ∣ u)
    (hs : s = ((u / r : ℕ) : ℤ)) (hR : R = ((B / r : ℕ) : ℤ))
    (hq : q = ((p / r : ℕ) : ℤ)) (hs1 : s ≠ 1) :
    LongRegularSite B p n u r M (2 * q - 1).toNat ∧
      LongRegularSite B p n u r M (R - s - (2 * q - 1)).toNat := by
  obtain ⟨hA₂, hA₃⟩ := far_indices_nonnegative hp hr hrp hru hwidth hn hu hs hR hq
  have huneq : u ≠ r := by
    intro h
    subst u
    apply hs1
    rw [hs, Nat.div_self (by omega), Nat.cast_one]
  have hg := far_reflected_geometry (P := M * r) hr pB hwidth hn hrsmall hu huneq hP
  have hfar := regular_far_site hp hrp hq
  have href := regular_reflected_index (hrp.trans pB) hru hR hs hA₂ hA₃
  refine ⟨?_, ?_⟩
  · unfold LongRegularSite
    rw [hfar]
    exact ⟨Or.inr hg.1, by omega, hg.2.2.1⟩
  · unfold LongRegularSite
    rw [href, hfar]
    exact ⟨Or.inr hg.2.1, by omega, hg.2.2.2⟩

/-- The actual regular long-window branch, with all weighted sites and `RegularTest` placements
derived from the physical width, bounded private profile and measured period hypotheses. -/
theorem physical_regular_long_window {X Y : ℕ → ℕ → HField}
    {B p n u r M ρ : ℕ} [NeZero M] (F₀ : ℕ → HField)
    (skX : ∀ i j, X i j = -X j i) (skY : ∀ i j, Y i j = -Y j i)
    (pol : ∀ i ≤ B, ∀ j ≤ B, ∀ k ≤ B,
      SkewExistenceAyb.polTerm X Y i j k + SkewExistenceAyb.polTerm X Y j k i +
        SkewExistenceAyb.polTerm X Y k i j = 0)
    (vY : ∀ i j, i + j < B → Y i j = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ B →
      oppositeList Y B z (b + p) = oppositeList Y B z b)
    (strict : ∀ i j, i + j < B → X i j ≠ 0 → p ∣ i ∧ p ∣ j)
    (pB : p ∣ B) (hp : 0 < p) (hr : 0 < r) (hPp : M * r ∣ p)
    (hwidth : 4 * p ≤ B) (hn : 2 * n ≤ p) (hrsmall : 2 * r ≤ p)
    (hu : u ≤ n) (huP : u < M * r) (hru : r ∣ u)
    (hρ : 0 < ρ) (hρr : ρ < r) (hρv : ¬ r ∣ ρ + (n - u))
    (hm : MinWeight (carrierList X B) (fittedCompletion Y B p F₀) n p)
    (hL : periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) (n - u) = r)
    (per : ∀ u', u < u' → u' ≤ n → ∀ b,
      fittedCompletion Y B p F₀ (n - u') (b + r) = fittedCompletion Y B p F₀ (n - u') b)
    (perP : ∀ b, fittedCompletion Y B p F₀ (n - u) (b + M * r) =
      fittedCompletion Y B p F₀ (n - u) b)
    (x0 : ∀ u' ≤ n, carrierList X B u' 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y B 0 b)
    (step : ∀ b, b + p ≤ B → ¬ p ∣ b →
      oppositeList Y B 0 (b + p) = oppositeList Y B 0 b)
    (hi : ∀ u' < u, ∀ c b, Admissible X B c → Admissible X B b →
      (c = 0 ∨ ¬ p ∣ c) → (b = 0 ∨ ¬ p ∣ b) → c + b + n ≤ B →
      mv (carrierList X B) (fittedCompletion Y B p F₀) n u' c b = 0) :
    ∀ β, LongRegularSite B p n u r M β → ∀ κ < M,
      mv (carrierList X B) (fittedCompletion Y B p F₀) n u (β * r) (ρ + κ * r) = 0 := by
  let Sb := LongRegularSite B p n u r M
  let s : ℤ := (u / r : ℕ)
  let q : ℤ := (p / r : ℕ)
  let R : ℤ := (B / r : ℕ)
  have hrp : r ∣ p := (dvd_mul_left r M).trans hPp
  have hP : M * r ≤ p := Nat.le_of_dvd hp hPp
  have hstart : ρ + n ≤ B := by omega
  have hlt : r < p := by omega
  obtain ⟨fit, siteTest, stepTest⟩ :=
    regularTests_from_width F₀ skX skY strict pB hp hrp hru hu hρ hρr hρv hlt hstart
      (x0 n le_rfl) hzero base step Sb (fun β hb => hb.1) (fun β hb => ⟨hb.2.1, hb.2.2⟩)
  obtain ⟨b₁, hb₁, hsite₁, hdiv₁⟩ := long_small_site hr hru hwidth hn hu hP huP
  have Mq : (M : ℤ) ∣ q := by
    dsimp [q]
    exact_mod_cast cycle_quotient_dvd hr hPp
  have MR : (M : ℤ) ∣ R := by
    dsimp [R]
    exact_mod_cast cycle_quotient_dvd hr (hPp.trans pB)
  have ha₂ : s ≠ 1 → 0 ≤ 2 * q - 1 ∧ Sb (2 * q - 1).toNat := by
    intro hs1
    have hnz := far_indices_nonnegative hp hr hrp hru hwidth hn hu rfl rfl rfl
    exact ⟨hnz.1, (long_far_sites hp hr pB hwidth hn hrsmall hu hP hrp hru rfl rfl rfl hs1).1⟩
  have ha₃ : s ≠ 1 → 0 ≤ R - s - (2 * q - 1) ∧ Sb (R - s - (2 * q - 1)).toNat := by
    intro hs1
    have hnz := far_indices_nonnegative hp hr hrp hru hwidth hn hu rfl rfl rfl
    exact ⟨hnz.2, (long_far_sites hp hr pB hwidth hn hrsmall hu hP hrp hru rfl rfl rfl hs1).2⟩
  exact physical_regular_window F₀ skX pol vY fitPeriod strict pB hp hm hL hu hrp hru
    per perP x0 hi Sb (fun β hb => hb.1)
    (Or.inr (Nat.not_dvd_of_pos_of_lt hr hlt)) fit siteTest stepTest s R q b₁ rfl Mq MR
    ⟨hb₁, hsite₁⟩ hdiv₁
    ha₂ ha₃ rfl rfl

/-- At cost zero, moving a product to the actual skew-reflected site reverses the shift and
the carrier sign. Only the completed opposite list is periodically reindexed. -/
theorem moving_reflected_zero {X : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B n a j P : ℕ} (skX : ∀ i k, X i k = -X k i) (ha : a ≤ B)
    (hPB : P ∣ B) (perP : ∀ b, W n (b + P) = W n b) :
    mv (carrierList X B) W n 0 a j =
      mv (carrierList X B) W n 0 (B - a) (j + a) := by
  have hx := carrier_skew_retime skX (n := 0) (u := 0) (c := a) le_rfl (by omega)
  simp only [Nat.sub_zero, add_zero] at hx
  unfold mv
  simp only [Nat.sub_zero, add_zero]
  rw [hx, show j + a + (B - a) = j + B by omega,
    periodic_of_dvd perP hPB j]
  ring

/-- Vanishing on the canonical regular window extends to all its actual lifts, using only the
period of the opposite list. -/
theorem moving_extend_regular {K : Type*} [Field K] (x W : ℕ → ℕ → K)
    {n u a ρ r M : ℕ} [NeZero M]
    (perP : ∀ b, W (n - u) (b + M * r) = W (n - u) b)
    (win : ∀ κ < M, mv x W n u a (ρ + κ * r) = 0) :
    ∀ κ, mv x W n u a (ρ + κ * r) = 0 := by
  intro κ
  have hs : ρ + κ * r =
      (ρ + (κ % M) * r) + (κ / M) * (M * r) := by
    conv_lhs => rw [← Nat.mod_add_div κ M]
    ring
  have h := win (κ % M) (Nat.mod_lt κ (NeZero.pos M))
  unfold mv at h ⊢
  rw [hs, periodic_mul perP (κ / M),
    show (ρ + (κ % M) * r + κ / M * (M * r)) + a + u =
      (ρ + (κ % M) * r + a + u) + (κ / M) * (M * r) by ring,
    periodic_mul perP (κ / M)]
  exact h

/-- In the top grade, a short regular start is paid by the fitted window at its actual
skew-reflected site, without claiming a periodic carrier sequence. -/
theorem regular_short_reflection {X : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B n a ρ κ r M : ℕ} [NeZero M]
    (skX : ∀ i j, X i j = -X j i) (ha : a ≤ B) (hra : r ∣ a)
    (hPB : M * r ∣ B) (perP : ∀ b, W n (b + M * r) = W n b)
    (mate : ∀ ℓ < M, mv (carrierList X B) W n 0 (B - a) (ρ + ℓ * r) = 0) :
    mv (carrierList X B) W n 0 a (ρ + κ * r) = 0 := by
  rw [moving_reflected_zero skX ha hPB perP]
  have he : ρ + κ * r + a = ρ + (κ + a / r) * r := by
    rw [add_mul, Nat.div_mul_cancel hra]
    ring
  rw [he]
  exact moving_extend_regular (carrierList X B) W (n := n) (u := 0) perP mate (κ + a / r)

/-- At a lower grade, a remaining length on the `r`-grid is either at least `P+v` or exactly
`P`, in which case the moving shift is a full `P`-period and the product already vanishes. -/
theorem regular_lower_long_or_stationary {K : Type*} [Field K] (x W : ℕ → ℕ → K)
    {B n u a r M : ℕ} (ha : a + u ≤ B)
    (hra : r ∣ a) (hru : r ∣ u) (hPB : M * r ∣ B)
    (hv : n - u < r) (hI : M * r ≤ B - a - u)
    (perP : ∀ b, W (n - u) (b + M * r) = W (n - u) b) :
    M * r + (n - u) ≤ B - a - u ∨ ∀ j, mv x W n u a j = 0 := by
  have hrB : r ∣ B := (dvd_mul_left r M).trans hPB
  have hIr : r ∣ B - a - u := Nat.dvd_sub (Nat.dvd_sub hrB hra) hru
  by_cases he : B - a - u = M * r
  · right
    have hshift : M * r ∣ a + u := by
      have h1 : M * r ∣ B - (B - a - u) := Nat.dvd_sub hPB (by rw [he])
      rwa [show B - (B - a - u) = a + u by omega] at h1
    intro j
    unfold mv
    rw [show j + a + u = j + (a + u) by omega,
      periodic_of_dvd perP hshift j, sub_self, mul_zero]
  · left
    have hd : r ∣ (B - a - u) - M * r := Nat.dvd_sub hIr (dvd_mul_left r M)
    have hpos : 0 < (B - a - u) - M * r := by omega
    have hle := Nat.le_of_dvd hpos hd
    omega

/-- A short top-grade start is covered by the long-window theorem at its skew-reflected site.
This includes the actual reflected fit and does not assume periodicity of the carrier. -/
theorem regular_short_from_long {X : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B p n a ρ κ r M : ℕ} [NeZero M]
    (skX : ∀ i j, X i j = -X j i) (pB : p ∣ B) (hp : 0 < p)
    (hPp : M * r ∣ p) (hwidth : 4 * p ≤ B) (hn : 2 * n ≤ p)
    (ha : a ≤ B) (hra : r ∣ a) (haoff : ¬ p ∣ a)
    (hshort : B - a < M * r + n)
    (perP : ∀ b, W n (b + M * r) = W n b)
    (longwin : ∀ β, LongRegularSite B p n 0 r M β → ∀ ℓ < M,
      mv (carrierList X B) W n 0 (β * r) (ρ + ℓ * r) = 0) :
    mv (carrierList X B) W n 0 a (ρ + κ * r) = 0 := by
  have hrp : r ∣ p := (dvd_mul_left r M).trans hPp
  have hdiv : r ∣ B - a := Nat.dvd_sub (hrp.trans pB) hra
  have hidx : (B - a) / r * r = B - a := Nat.div_mul_cancel hdiv
  have hoff : ¬ p ∣ B - a := off_axis_box_reflect pB ha haoff
  have hP : M * r ≤ p := Nat.le_of_dvd hp hPp
  have hremain : M * r + n ≤ B - (B - a) := by
    have h := short_reflected_geometry (u := 0) hwidth hn (by omega) hP (by omega) (by omega)
    simpa using h
  have hsite : LongRegularSite B p n 0 r M ((B - a) / r) := by
    unfold LongRegularSite
    rw [hidx]
    exact ⟨Or.inr hoff, by omega, by simpa using hremain⟩
  have mate := longwin ((B - a) / r) hsite
  rw [hidx] at mate
  exact regular_short_reflection skX ha hra (hPp.trans pB) perP mate

/-- The regular branch at every actual start: pay long windows, reflect a short top-grade
start, and use the `I=P` stationary alternative at lower grades. -/
theorem regular_all_starts {X : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B p n u r M : ℕ} [NeZero M]
    (skX : ∀ i j, X i j = -X j i) (pB : p ∣ B) (hp : 0 < p) (hr : 0 < r)
    (hPp : M * r ∣ p) (hwidth : 4 * p ≤ B) (hn : 2 * n ≤ p)
    (hu : u ≤ n) (hru : r ∣ u) (hv : n - u < r)
    (perP : ∀ b, W (n - u) (b + M * r) = W (n - u) b)
    (longwin : ∀ ρ, 0 < ρ → ρ < r → ¬ r ∣ ρ + (n - u) →
      ∀ β, LongRegularSite B p n u r M β → ∀ κ < M,
        mv (carrierList X B) W n u (β * r) (ρ + κ * r) = 0)
    (lowerLag : ∀ a, 0 < u → r ∣ a → ¬ p ∣ a → ¬ p ∣ a + u → a + u ≤ B →
      M * r ≤ B - a - u) :
    ∀ a j, r ∣ a → ¬ p ∣ a → a + u ≤ B → ¬ r ∣ j → ¬ r ∣ j + (n - u) →
      mv (carrierList X B) W n u a j = 0 := by
  intro a j hra ha hfit hj hjv
  obtain ⟨hρ, hρr, hρv, hrepr⟩ := regular_class_representative hr hj hjv
  have hidx : a / r * r = a := Nat.div_mul_cancel hra
  have hPB : M * r ∣ B := hPp.trans pB
  have pay : M * r + (n - u) ≤ B - a - u →
      mv (carrierList X B) W n u a j = 0 := by
    intro hl
    have hsite : LongRegularSite B p n u r M (a / r) := by
      unfold LongRegularSite
      rw [hidx]
      exact ⟨Or.inr ha, hfit, hl⟩
    have win := longwin (j % r) hρ hρr hρv (a / r) hsite
    rw [hidx] at win
    have h := moving_extend_regular (carrierList X B) W perP win (j / r)
    rwa [← hrepr] at h
  by_cases hshift : p ∣ a + u
  · unfold mv
    rw [show j + a + u = j + (a + u) by omega,
      periodic_of_dvd perP (hPp.trans hshift) j, sub_self, mul_zero]
  · by_cases hlong : M * r + (n - u) ≤ B - a - u
    · exact pay hlong
    · by_cases hu0 : u = 0
      · subst u
        have hshort : B - a < M * r + n := by omega
        have h := regular_short_from_long skX pB hp hPp hwidth hn (a := a) (κ := j / r)
          (by omega) hra ha hshort perP (longwin (j % r) hρ hρr hρv)
        rwa [← hrepr] at h
      · have hI := lowerLag a (Nat.pos_of_ne_zero hu0) hra ha hshift hfit
        rcases regular_lower_long_or_stationary (carrierList X B) W hfit hra hru hPB hv hI perP with
          hl | hs
        · exact (hlong hl).elim
        · exact hs j

/-- Minimum weight applied to an actual carrier and its skew mate forces both current axes:
`r ∣ a` and `r ∣ u`. -/
theorem carrier_two_axes {X : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B p n u a r : ℕ} (skX : ∀ i j, X i j = -X j i)
    (pB : p ∣ B) (hrp : r ∣ p)
    (hm : MinWeight (carrierList X B) W n p)
    (hr : periodLCM (fun z => listPeriod (W z)) (n - u) = r)
    (hu : u ≤ n) (hfit : a + u ≤ B) (ha : ¬ p ∣ a) (hs : ¬ p ∣ a + u)
    (hx : carrierList X B u a ≠ 0) : r ∣ a ∧ r ∣ u := by
  have hshift : r ∣ a + u := by
    rw [← hr]
    exact carrier_dvd hm _ (actual_periodLCM_dvd W) hu hx ha hs
  have hmoff : ¬ p ∣ B - u - a := by
    have h := reflected_site_off_axis pB hfit hs
    simpa only [Nat.sub_sub, Nat.add_comm] using h
  have hmshift : ¬ p ∣ (B - u - a) + u := by
    have h := off_axis_box_reflect pB (b := a) (by omega) ha
    rwa [show (B - u - a) + u = B - a by omega]
  have hmate := carrier_skew_retime skX (B := B) (n := u) (u := u) (c := a)
    le_rfl hfit
  have hmne : carrierList X B u (B - u - a) ≠ 0 := by
    rw [hmate]
    simpa using hx
  have hmdiv : r ∣ (B - u - a) + u := by
    rw [← hr]
    exact carrier_dvd hm _ (actual_periodLCM_dvd W) hu hmne hmoff hmshift
  have hBa : r ∣ B - a := by
    rwa [show (B - u - a) + u = B - a by omega] at hmdiv
  have ha' : r ∣ a := by
    have h := Nat.dvd_sub (hrp.trans pB) hBa
    rwa [Nat.sub_sub_self (show a ≤ B by omega)] at h
  exact ⟨ha', by
    have h := Nat.dvd_sub hshift ha'
    simpa using h⟩

/-- The physical product target at a positive cost, restricted to actual private-or-zero
placements on the true coefficient box. -/
def PositiveBox (X : ℕ → ℕ → HField) (W : ℕ → ℕ → HField) (B p n u : ℕ) : Prop :=
  ∀ a b, Admissible X B a → Admissible X B b →
    (a = 0 ∨ ¬ p ∣ a) → (b = 0 ∨ ¬ p ∣ b) → a + b + n ≤ B →
      mv (carrierList X B) W n u a b = 0

/-- The separated singular equation at any fitting physical pair of `r`-sites. The third leg,
the admissibility and the grade-zero paired omission are all derived here. -/
theorem physical_singular_separated {X Y : ℕ → ℕ → HField}
    {B p n u r a j : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ i k, X i k = -X k i) (skY : ∀ i k, Y i k = -Y k i)
    (pol : ∀ i ≤ B, ∀ j ≤ B, ∀ k ≤ B,
      SkewExistenceAyb.polTerm X Y i j k + SkewExistenceAyb.polTerm X Y j k i +
        SkewExistenceAyb.polTerm X Y k i j = 0)
    (vY : ∀ i j, i + j < B → Y i j = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ B →
      oppositeList Y B z (b + p) = oppositeList Y B z b)
    (strict : ∀ i j, i + j < B → X i j ≠ 0 → p ∣ i ∧ p ∣ j)
    (pB : p ∣ B) (hp : 0 < p) (hrp : r ∣ p) (hru : r ∣ u) (hu : u < n)
    (hv : n - u < r) (hra : r ∣ a) (hrj : r ∣ j)
    (ha : a = 0 ∨ ¬ p ∣ a) (hj : j = 0 ∨ ¬ p ∣ j) (hfit : a + j + n ≤ B)
    (hm : MinWeight (carrierList X B) (fittedCompletion Y B p F₀) n p)
    (hL : ∀ u', u ≤ u' → u' < n →
      periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) (n - u') ∣ r ∧
        n - u' < periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) (n - u'))
    (per : ∀ u', u < u' → u' ≤ n → ∀ b,
      fittedCompletion Y B p F₀ (n - u') (b + r) = fittedCompletion Y B p F₀ (n - u') b)
    (refl : Reflect (fittedCompletion Y B p F₀) B)
    (x0 : carrierList X B n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y B 0 b)
    (step : ∀ b, b + p ≤ B → ¬ p ∣ b →
      oppositeList Y B 0 (b + p) = oppositeList Y B 0 b)
    (hi : ∀ u' < u, PositiveBox X (fittedCompletion Y B p F₀) B p n u') :
    mv (carrierList X B) (fittedCompletion Y B p F₀) n u a j +
      mv (carrierList X B) (fittedCompletion Y B p F₀) n u j a =
        -(lowerSum (carrierList X B) (fittedCompletion Y B p F₀) n u a +
          lowerSum (carrierList X B) (fittedCompletion Y B p F₀) n u j) := by
  let W := fittedCompletion Y B p F₀
  let k := B - n - a - j
  have hs : a + j + k + n = B := by dsimp [k]; omega
  have hrB : r ∣ B := hrp.trans pB
  have hn : ¬ r ∣ n := by
    intro h
    have h' := Nat.dvd_sub h hru
    have hp' : 0 < n - u := by omega
    have := Nat.le_of_dvd hp' h'
    omega
  have hkn : r ∣ k + n := by
    have h := Nat.dvd_sub (Nat.dvd_sub hrB hra) hrj
    have he : B - a - j = k + n := by dsimp [k]; omega
    rwa [he] at h
  have hkoff : ¬ p ∣ k := by
    intro h
    apply hn
    have h := Nat.dvd_sub hkn (hrp.trans h)
    simpa using h
  have Aa : Admissible X B a := admissible_of_strict strict pB (by omega) ha
  have Aj : Admissible X B j := admissible_of_strict strict pB (by omega) hj
  have Ak : Admissible X B k := admissible_of_strict strict pB (by omega) (Or.inr hkoff)
  have hprivate := fittedCompletion_private F₀ hp base step
  have caps := fittedCompletion_caps (Y := Y) F₀ pB hzero
  have pair := paired_zero_from_private skX skY pB hs x0 ha hj (Or.inr hkoff) hprivate caps
  have heq : cycSum (carrierList X B) W n a j k = 0 :=
    fitted_box_equation skX pol vY hs Aa Aj Ak (fittedCompletion_agrees F₀ fitPeriod) pair
  have higher : ∀ u' < u, triple (carrierList X B) W n u' a j k = 0 := by
    intro u' hu'
    unfold triple
    rw [hi u' hu' a j Aa Aj ha hj (by omega),
      hi u' hu' j k Aj Ak hj (Or.inr hkoff) (by omega),
      hi u' hu' k a Ak Aa (Or.inr hkoff) ha (by omega)]
    ring
  have third : ∀ u', u ≤ u' → u' ≤ n → mv (carrierList X B) W n u' k a = 0 := by
    intro u' hu' hun
    by_cases h : u' = n
    · subst u'
      have hp0 : ∀ b, W 0 (b + r) = W 0 b := by simpa using per n hu le_rfl
      have hend : r ∣ a + k + n := by
        have h := Nat.dvd_sub hrB hrj
        have he : B - j = a + k + n := by omega
        rwa [he] at h
      unfold mv
      simp only [Nat.sub_self]
      rw [show a + k + n = 0 + (a + k + n) by omega,
        periodic_of_dvd hp0 hend 0, show a = 0 + a by omega,
        periodic_of_dvd hp0 hra 0, sub_self, mul_zero]
    · have hun' : u' < n := by omega
      exact third_from_minimum hm (fun z => listPeriod (W z)) (fun z _ h => listPeriod_dvd _ h)
        (fittedCompletion_periodic Y B p F₀) hun' (hL u' hu' hun').1 (hL u' hu' hun').2
        hkoff hkn a
  exact singular_separated (carrierList X B) W hu.le hs refl hra hrj per higher third heq

/-- The first singular window and the literal-zero column kill the lower one-argument sum
at every small `r`-site, once the separated equation is available there. -/
theorem singular_lower_small {K : Type*} [Field K] (x W : ℕ → ℕ → K)
    {n u r M : ℕ} (hu : u ≤ n) (x0 : ∀ v ≤ n, x v 0 = 0)
    (win : ∀ a j, r ∣ a → a < M * r → r ∣ j → j < M * r → mv x W n u a j = 0)
    (sep : ∀ j, r ∣ j → j < M * r →
      mv x W n u j 0 + mv x W n u 0 j =
        -(lowerSum x W n u j + lowerSum x W n u 0)) :
    ∀ j, r ∣ j → j < M * r → lowerSum x W n u j = 0 := by
  intro j hj hj'
  have hP : 0 < M * r := by omega
  have hzero : lowerSum x W n u 0 = 0 := by
    unfold lowerSum
    apply Finset.sum_eq_zero
    intro v hv
    have hvn : v ≤ n := by have h := Finset.mem_Ico.mp hv; omega
    rw [x0 v hvn, zero_mul]
  have hmv : mv x W n u 0 j = 0 := mv_eq_zero_of_x (x0 u hu) j
  have h := sep j hj hj'
  rw [win j 0 hj hj' (dvd_zero r) hP, hmv, hzero] at h
  linear_combination h

/-- Moving products with an `r`-multiple shift have zero total on a full `P=M r` cycle. -/
theorem singular_moving_cycle_sum {K : Type*} [Field K] (x W : ℕ → ℕ → K)
    {n u a r M : ℕ} (hshift : r ∣ a + u)
    (perP : ∀ b, W (n - u) (b + M * r) = W (n - u) b) :
    (∑ κ ∈ Finset.range M, mv x W n u a (κ * r)) = 0 := by
  let f : ℕ → K := fun κ => W (n - u) (κ * r)
  have per : ∀ κ, f (κ + M) = f κ := by
    intro κ
    change W (n - u) ((κ + M) * r) = W (n - u) (κ * r)
    rw [show (κ + M) * r = κ * r + M * r by ring, perP]
  have hsum := periodic_range_sum_shift f M per ((a + u) / r)
  have he : ∀ κ, κ * r + a + u = (κ + (a + u) / r) * r := by
    intro κ
    rw [add_mul, Nat.div_mul_cancel hshift]
    ring
  simp only [mv, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hf : (∑ κ ∈ Finset.range M, W (n - u) (κ * r + a + u)) =
      ∑ κ ∈ Finset.range M, W (n - u) (κ * r) := by
    simpa only [f, he] using hsum
  rw [hf, sub_self, mul_zero]

/-- Further singular starts vanish once their actual small-leg separated equations have been
obtained: the first-window reverse leg and lower sum leave a constant moving product, whose
cycle average is zero. -/
theorem singular_long_from_separated {K : Type*} [Field K] [CharZero K]
    (x W : ℕ → ℕ → K) {n u a r M : ℕ} [NeZero M]
    (hshift : r ∣ a + u)
    (perP : ∀ b, W (n - u) (b + M * r) = W (n - u) b)
    (low : ∀ j, r ∣ j → j < M * r → lowerSum x W n u j = 0)
    (reverse : ∀ j, r ∣ j → j < M * r → mv x W n u j a = 0)
    (sep : ∀ j, r ∣ j → j < M * r →
      mv x W n u a j + mv x W n u j a =
        -(lowerSum x W n u a + lowerSum x W n u j)) :
    ∀ j, r ∣ j → j < M * r → mv x W n u a j = 0 := by
  by_cases hr : r = 0
  · subst r
    intro j hj hj'
    simp at hj'
  have win : ∀ κ < M, mv x W n u a (κ * r) = -lowerSum x W n u a := by
    intro κ hκ
    have hk : κ * r < M * r := Nat.mul_lt_mul_of_pos_right hκ (Nat.pos_of_ne_zero hr)
    have h := sep (κ * r) (dvd_mul_left r κ) hk
    rw [reverse _ (dvd_mul_left r κ) hk, low _ (dvd_mul_left r κ) hk] at h
    linear_combination h
  have hsum := singular_moving_cycle_sum x W hshift perP
  have hconst : (∑ _κ ∈ Finset.range M, -lowerSum x W n u a) = 0 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro κ hκ
    exact (win κ (Finset.mem_range.mp hκ)).symm
  have hz : (M : K) * (-lowerSum x W n u a) = 0 := by
    simpa [nsmul_eq_mul] using hconst
  have ha : lowerSum x W n u a = 0 := by
    have := (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne M))
    exact neg_eq_zero.mp this
  intro j hj hj'
  have hjlt : j / r < M := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hr)]
    exact hj'
  have h := win (j / r) hjlt
  rw [Nat.div_mul_cancel hj, ha, neg_zero] at h
  exact h

/-- A vanishing singular grid window at one fixed start covers every physical lift of both
singular classes, using skew reflection and the real period of the opposite list. -/
theorem singular_fixed_start_lifts {K : Type*} [Field K] (x W : ℕ → ℕ → K)
    {B n u a b r M : ℕ} [NeZero M] (hu : u ≤ n)
    (hr : 0 < r) (hra : r ∣ a) (hru : r ∣ u) (hrB : r ∣ B) (hfit : a + b + n ≤ B)
    (refl : Reflect W B) (perP : ∀ j, W (n - u) (j + M * r) = W (n - u) j)
    (win : ∀ j, r ∣ j → j < M * r → mv x W n u a j = 0)
    (hs : r ∣ b ∨ r ∣ b + (n - u)) : mv x W n u a b = 0 := by
  have grid : ∀ j, r ∣ j → mv x W n u a j = 0 := by
    intro j hj
    have hwin : ∀ κ < M, mv x W n u a (0 + κ * r) = 0 := by
      intro κ hκ
      simpa only [zero_add] using win (κ * r) (dvd_mul_left r κ)
        (Nat.mul_lt_mul_of_pos_right hκ hr)
    have h := moving_extend_regular x W perP hwin (j / r)
    simpa only [zero_add, Nat.div_mul_cancel hj] using h
  rcases hs with hb | hb
  · exact grid b hb
  · let k := B - n - a - b
    have hk : r ∣ k := by
      have habn : r ∣ a + b + n := by
        have h1 := dvd_add hb hru
        have h2 : r ∣ b + n := by
          have he : b + (n - u) + u = b + n := by omega
          rwa [he] at h1
        simpa only [add_assoc] using dvd_add hra h2
      have hd := Nat.dvd_sub hrB habn
      have he : B - (a + b + n) = k := by dsimp [k]; omega
      rwa [he] at hd
    have hsum : k + a + b + n = B := by dsimp [k]; omega
    rw [mv_mate x W refl hu hsum]
    exact grid k hk

/-- The first singular window covers every lift of either singular class whenever its carrier
start is in the window. Reflection exchanges the two classes, and only the opposite list is
periodically reindexed. -/
theorem singular_small_start_all_lifts {K : Type*} [Field K] (x W : ℕ → ℕ → K)
    {B n u a b r M : ℕ} [NeZero M] (hu : u ≤ n)
    (hra : r ∣ a) (hru : r ∣ u) (hrB : r ∣ B) (ha : a < M * r)
    (hfit : a + b + n ≤ B) (refl : Reflect W B)
    (perP : ∀ j, W (n - u) (j + M * r) = W (n - u) j)
    (win : ∀ c j, r ∣ c → c < M * r → r ∣ j → j < M * r → mv x W n u c j = 0)
    (hs : r ∣ b ∨ r ∣ b + (n - u)) : mv x W n u a b = 0 := by
  have grid : ∀ j, r ∣ j → mv x W n u a j = 0 := by
    intro j hj
    have hwin : ∀ κ < M, mv x W n u a (0 + κ * r) = 0 := by
      intro κ hκ
      have hk : κ * r < M * r := by
        by_cases hr : r = 0
        · subst r
          simp at ha
        · exact Nat.mul_lt_mul_of_pos_right hκ (Nat.pos_of_ne_zero hr)
      simpa only [zero_add] using win a (κ * r) hra ha (dvd_mul_left r κ) hk
    have h := moving_extend_regular x W perP hwin (j / r)
    simpa only [zero_add, Nat.div_mul_cancel hj] using h
  rcases hs with hb | hb
  · exact grid b hb
  · let k := B - n - a - b
    have hk : r ∣ k := by
      have habn : r ∣ a + b + n := by
        have h1 := dvd_add hb hru
        have h2 : r ∣ b + n := by
          have he : b + (n - u) + u = b + n := by omega
          rwa [he] at h1
        simpa only [add_assoc] using dvd_add hra h2
      have hd := Nat.dvd_sub hrB habn
      have he : B - (a + b + n) = k := by dsimp [k]; omega
      rwa [he] at hd
    have hsum : k + a + b + n = B := by dsimp [k]; omega
    rw [mv_mate x W refl hu hsum]
    exact grid k hk

/-- Every fitting singular long start is paid from the first singular window and the actual
box equations; its reflected singular class is included. -/
theorem physical_singular_long {X Y : ℕ → ℕ → HField}
    {B p n u r M a b : ℕ} [NeZero M] (F₀ : ℕ → HField)
    (skX : ∀ i j, X i j = -X j i) (skY : ∀ i j, Y i j = -Y j i)
    (pol : ∀ i ≤ B, ∀ j ≤ B, ∀ k ≤ B,
      SkewExistenceAyb.polTerm X Y i j k + SkewExistenceAyb.polTerm X Y j k i +
        SkewExistenceAyb.polTerm X Y k i j = 0)
    (vY : ∀ i j, i + j < B → Y i j = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ B →
      oppositeList Y B z (b + p) = oppositeList Y B z b)
    (strict : ∀ i j, i + j < B → X i j ≠ 0 → p ∣ i ∧ p ∣ j)
    (pB : p ∣ B) (hp : 0 < p) (hr : 0 < r) (hrp : r ∣ p)
    (hru : r ∣ u) (hu : u < n) (hv : n - u < r)
    (hP : M * r ≤ p) (hwidth : 4 * p ≤ B) (hn : 2 * n ≤ p)
    (hra : r ∣ a) (ha : ¬ p ∣ a) (hafit : a + u ≤ B)
    (hlong : M * r + (n - u) ≤ B - a - u) (hab : a + b + n ≤ B)
    (hsing : r ∣ b ∨ r ∣ b + (n - u))
    (hm : MinWeight (carrierList X B) (fittedCompletion Y B p F₀) n p)
    (hL : ∀ u', u ≤ u' → u' < n →
      periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) (n - u') ∣ r ∧
        n - u' < periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) (n - u'))
    (per : ∀ u', u < u' → u' ≤ n → ∀ t,
      fittedCompletion Y B p F₀ (n - u') (t + r) = fittedCompletion Y B p F₀ (n - u') t)
    (perP : ∀ t, fittedCompletion Y B p F₀ (n - u) (t + M * r) =
      fittedCompletion Y B p F₀ (n - u) t)
    (refl : Reflect (fittedCompletion Y B p F₀) B)
    (x0 : ∀ u' ≤ n, carrierList X B u' 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ t < p, ¬ p ∣ t → F₀ t = oppositeList Y B 0 t)
    (step : ∀ t, t + p ≤ B → ¬ p ∣ t →
      oppositeList Y B 0 (t + p) = oppositeList Y B 0 t)
    (hi : ∀ u' < u, PositiveBox X (fittedCompletion Y B p F₀) B p n u')
    (firstWindow : ∀ c j, r ∣ c → c < M * r → r ∣ j → j < M * r →
      mv (carrierList X B) (fittedCompletion Y B p F₀) n u c j = 0) :
    mv (carrierList X B) (fittedCompletion Y B p F₀) n u a b = 0 := by
  let W := fittedCompletion Y B p F₀
  let x := carrierList X B
  have smallOff : ∀ j, j < M * r → j = 0 ∨ ¬ p ∣ j := by
    intro j hj
    by_cases h : j = 0
    · exact Or.inl h
    · exact Or.inr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have sep : ∀ c j, r ∣ c → r ∣ j → (c = 0 ∨ ¬ p ∣ c) → (j = 0 ∨ ¬ p ∣ j) →
      c + j + n ≤ B →
      mv x W n u c j + mv x W n u j c =
        -(lowerSum x W n u c + lowerSum x W n u j) := by
    intro c j hc hj hc' hj' hf
    exact physical_singular_separated F₀ skX skY pol vY fitPeriod strict pB hp hrp hru hu hv
      hc hj hc' hj' hf hm hL per refl (x0 n le_rfl) hzero base step hi
  have low : ∀ j, r ∣ j → j < M * r → lowerSum x W n u j = 0 := by
    apply singular_lower_small x W hu.le x0 firstWindow
    intro j hj hj'
    exact sep j 0 hj (dvd_zero r) (smallOff j hj') (Or.inl rfl) (by omega)
  have reverse : ∀ j, r ∣ j → j < M * r → mv x W n u j a = 0 := by
    intro j hj hj'
    exact singular_small_start_all_lifts x W hu.le hj hru (hrp.trans pB) hj'
      (by omega) refl perP firstWindow (Or.inl hra)
  have sepLong : ∀ j, r ∣ j → j < M * r →
      mv x W n u a j + mv x W n u j a = -(lowerSum x W n u a + lowerSum x W n u j) := by
    intro j hj hj'
    exact sep a j hra hj (Or.inr ha) (smallOff j hj') (by omega)
  have win := singular_long_from_separated x W (dvd_add hra hru) perP low reverse sepLong
  exact singular_fixed_start_lifts x W hu.le hr hra hru (hrp.trans pB) hab refl perP win hsing

/-- A short top-grade singular start is covered by its actual long skew mate. The other
singular class is first reflected to the grid; only the opposite list is periodically extended. -/
theorem singular_short_from_long {X : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B p n a b r M : ℕ} [NeZero M]
    (skX : ∀ i j, X i j = -X j i) (pB : p ∣ B) (hp : 0 < p) (hr : 0 < r)
    (hPp : M * r ∣ p) (hwidth : 4 * p ≤ B) (hn : 2 * n ≤ p)
    (ha : a ≤ B) (hra : r ∣ a) (haoff : ¬ p ∣ a)
    (hab : a + b + n ≤ B) (hshort : B - a < M * r + n)
    (hsing : r ∣ b ∨ r ∣ b + n) (refl : Reflect W B)
    (perP : ∀ t, W n (t + M * r) = W n t)
    (longwin : ∀ c, r ∣ c → ¬ p ∣ c → c ≤ B → M * r + n ≤ B - c →
      ∀ j, r ∣ j → c + j + n ≤ B → mv (carrierList X B) W n 0 c j = 0) :
    mv (carrierList X B) W n 0 a b = 0 := by
  have hrB : r ∣ B := (dvd_mul_left r M).trans (hPp.trans pB)
  have hdiv : r ∣ B - a := Nat.dvd_sub hrB hra
  have hoff : ¬ p ∣ B - a := off_axis_box_reflect pB ha haoff
  have hP : M * r ≤ p := Nat.le_of_dvd hp hPp
  have hremain : M * r + n ≤ B - (B - a) := by
    have h := short_reflected_geometry (u := 0) (a := a) hwidth hn (by omega) hP
      (by omega) (by omega)
    simpa using h
  have gridPay : ∀ j, r ∣ j → a + j + n ≤ B → mv (carrierList X B) W n 0 a j = 0 := by
    intro j hj hjfit
    have mate : ∀ ℓ < M, mv (carrierList X B) W n 0 (B - a) (0 + ℓ * r) = 0 := by
      intro ℓ hℓ
      have hℓP : ℓ * r < M * r := Nat.mul_lt_mul_of_pos_right hℓ hr
      simpa only [zero_add] using
        longwin (B - a) hdiv hoff (by omega) hremain (ℓ * r) (dvd_mul_left r ℓ) (by omega)
    have hja : r ∣ j + a := dvd_add hj hra
    have h := moving_extend_regular (carrierList X B) W (n := n) (u := 0) perP mate ((j + a) / r)
    simp only [zero_add, Nat.div_mul_cancel hja] at h
    rw [moving_reflected_zero skX ha (hPp.trans pB) perP]
    exact h
  rcases hsing with hb | hb
  · exact gridPay b hb hab
  · let k := B - n - a - b
    have hk : r ∣ k := by
      have habn : r ∣ a + b + n := by
        simpa only [add_assoc] using dvd_add hra hb
      have hd := Nat.dvd_sub hrB habn
      have he : B - (a + b + n) = k := by dsimp [k]; omega
      rwa [he] at hd
    have hsum : k + a + b + n = B := by dsimp [k]; omega
    rw [mv_mate (carrierList X B) W refl (u := 0) (by omega) hsum]
    exact gridPay k hk (by omega)

/-- One positive grade from the proved regular branch and an explicitly supplied singular
branch. The latter is the unresolved further-singular-start exit, not a closure axiom. -/
theorem positive_grade_from_branches {X : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B p n u r M : ℕ} [NeZero M]
    (skX : ∀ i j, X i j = -X j i) (pB : p ∣ B) (hp : 0 < p) (hr : 0 < r)
    (hPp : M * r ∣ p) (hwidth : 4 * p ≤ B) (hn : 2 * n ≤ p) (hu : u < n)
    (hm : MinWeight (carrierList X B) W n p)
    (hL : periodLCM (fun z => listPeriod (W z)) (n - u) = r)
    (hv : n - u < r) (x0 : carrierList X B u 0 = 0)
    (perP : ∀ b, W (n - u) (b + M * r) = W (n - u) b)
    (refl : Reflect W B)
    (longwin : r ∣ u → ∀ ρ, 0 < ρ → ρ < r → ¬ r ∣ ρ + (n - u) →
      ∀ β, LongRegularSite B p n u r M β → ∀ κ < M,
        mv (carrierList X B) W n u (β * r) (ρ + κ * r) = 0)
    (lowerLag : ∀ a, 0 < u → r ∣ a → ¬ p ∣ a → ¬ p ∣ a + u → a + u ≤ B →
      M * r ≤ B - a - u)
    (firstWindow : r ∣ u → ∀ a b, r ∣ a → a < M * r → r ∣ b → b < M * r →
      mv (carrierList X B) W n u a b = 0)
    (singular : ∀ a b, Admissible X B a → Admissible X B b → ¬ p ∣ a →
      (b = 0 ∨ ¬ p ∣ b) → a + b + n ≤ B → r ∣ a → r ∣ u →
      (r ∣ b ∨ r ∣ b + (n - u)) → M * r ≤ a →
        mv (carrierList X B) W n u a b = 0) :
    PositiveBox X W B p n u := by
  intro a b Aa Ab ha hb hab
  rcases ha with rfl | ha
  · exact mv_eq_zero_of_x x0 b
  by_cases hx : carrierList X B u a = 0
  · exact mv_eq_zero_of_x hx b
  by_cases hshift : p ∣ a + u
  · unfold mv
    rw [show b + a + u = b + (a + u) by omega,
      periodic_of_dvd perP (hPp.trans hshift) b, sub_self, mul_zero]
  · have hfit : a + u ≤ B := by omega
    have haxes := carrier_two_axes skX pB ((dvd_mul_left r M).trans hPp)
      hm hL hu.le hfit ha hshift hx
    by_cases hs : r ∣ b ∨ r ∣ b + (n - u)
    · by_cases hfirst : a < M * r
      · exact singular_small_start_all_lifts (carrierList X B) W hu.le haxes.1 haxes.2
          ((dvd_mul_left r M).trans (hPp.trans pB)) hfirst hab refl perP (firstWindow haxes.2) hs
      · exact singular a b Aa Ab ha hb hab haxes.1 haxes.2 hs (by omega)
    · push Not at hs
      exact regular_all_starts skX pB hp hr hPp hwidth hn hu.le haxes.2 hv perP
        (longwin haxes.2) lowerLag a b haxes.1 ha hfit hs.1 hs.2

/-- A positive grade needs no window argument if its cost is off the current axis or if the
current axis already contains a full cycle. -/
theorem positive_grade_no_growth {X : ℕ → ℕ → HField} {W : ℕ → ℕ → HField}
    {B p n u r M : ℕ} (skX : ∀ i j, X i j = -X j i)
    (pB : p ∣ B) (hPp : M * r ∣ p) (hu : u < n)
    (hm : MinWeight (carrierList X B) W n p)
    (hL : periodLCM (fun z => listPeriod (W z)) (n - u) = r)
    (x0 : carrierList X B u 0 = 0)
    (perP : ∀ b, W (n - u) (b + M * r) = W (n - u) b)
    (bad : ¬ r ∣ u ∨ M * r ∣ r) : PositiveBox X W B p n u := by
  intro a b Aa Ab ha hb hab
  rcases ha with rfl | ha
  · exact mv_eq_zero_of_x x0 b
  by_cases hx : carrierList X B u a = 0
  · exact mv_eq_zero_of_x hx b
  by_cases hshift : p ∣ a + u
  · unfold mv
    rw [show b + a + u = b + (a + u) by omega,
      periodic_of_dvd perP (hPp.trans hshift) b, sub_self, mul_zero]
  · have haxes := carrier_two_axes skX pB ((dvd_mul_left r M).trans hPp)
      hm hL hu.le (by omega) ha hshift hx
    rcases bad with hbad | hperiod
    · exact (hbad haxes.2).elim
    · have hshift' : M * r ∣ a + u := dvd_add (hperiod.trans haxes.1) (hperiod.trans haxes.2)
      unfold mv
      rw [show b + a + u = b + (a + u) by omega,
        periodic_of_dvd perP hshift' b, sub_self, mul_zero]

/-- Descending positive-grade assembly on the physical box. Both singular and regular long,
stationary and short-reflected cases are discharged before advancing to the next cost. -/
theorem physical_positive_descent {X Y : ℕ → ℕ → HField} {B p n : ℕ}
    (F₀ : ℕ → HField) (r M : ℕ → ℕ)
    (skX : ∀ i j, X i j = -X j i) (skY : ∀ i j, Y i j = -Y j i)
    (pol : ∀ i ≤ B, ∀ j ≤ B, ∀ k ≤ B,
      SkewExistenceAyb.polTerm X Y i j k + SkewExistenceAyb.polTerm X Y j k i +
        SkewExistenceAyb.polTerm X Y k i j = 0)
    (vY : ∀ i j, i + j < B → Y i j = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ B →
      oppositeList Y B z (b + p) = oppositeList Y B z b)
    (strict : ∀ i j, i + j < B → X i j ≠ 0 → p ∣ i ∧ p ∣ j)
    (pB : p ∣ B) (hp : 0 < p) (hwidth : 4 * p ≤ B) (hn : 2 * n ≤ p)
    (hm : MinWeight (carrierList X B) (fittedCompletion Y B p F₀) n p)
    (hMnz : ∀ u < n, M u ≠ 0)
    (hrpos : ∀ u < n, 0 < r u)
    (hL : ∀ u < n, periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z))
      (n - u) = r u)
    (hv : ∀ u < n, n - u < r u)
    (hPp : ∀ u < n, M u * r u ∣ p)
    (hnP : ∀ u < n, n < M u * r u)
    (perP : ∀ u < n, ∀ b, fittedCompletion Y B p F₀ (n - u) (b + M u * r u) =
      fittedCompletion Y B p F₀ (n - u) b)
    (hreflect : Reflect (fittedCompletion Y B p F₀) B)
    (x0 : ∀ u ≤ n, carrierList X B u 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y B 0 b)
    (step : ∀ b, b + p ≤ B → ¬ p ∣ b →
      oppositeList Y B 0 (b + p) = oppositeList Y B 0 b)
    (lowerLag : ∀ u < n, ∀ a, 0 < u → r u ∣ a → ¬ p ∣ a → ¬ p ∣ a + u →
      a + u ≤ B → M u * r u ≤ B - a - u) :
    ∀ u < n, PositiveBox X (fittedCompletion Y B p F₀) B p n u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu
    let : NeZero (M u) := ⟨hMnz u hu⟩
    have prior : ∀ u' < u, PositiveBox X (fittedCompletion Y B p F₀) B p n u' := by
      intro u' hu'
      exact ih u' hu' (by omega)
    by_cases hru : r u ∣ u
    swap
    · exact positive_grade_no_growth skX pB (hPp u hu) hu hm (hL u hu)
        (x0 u hu.le) (perP u hu) (Or.inl hru)
    by_cases hproper : r u < M u * r u
    swap
    · have hmul : r u ≤ M u * r u := by
        have hM : 1 ≤ M u := Nat.pos_of_ne_zero (hMnz u hu)
        nlinarith
      have he : M u * r u = r u := by omega
      exact positive_grade_no_growth skX pB (hPp u hu) hu hm (hL u hu)
        (x0 u hu.le) (perP u hu) (Or.inr (by rw [he]))
    have htwoR : 2 * r u ≤ p := by
      have hM : 2 ≤ M u := by
        by_contra h
        have hM1 : M u = 1 := by have := hMnz u hu; omega
        rw [hM1, one_mul] at hproper
        omega
      have hP : M u * r u ≤ p := Nat.le_of_dvd hp (hPp u hu)
      nlinarith
    have hwindow : ∀ u', u ≤ u' → u' < n →
        periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) (n - u') ∣ r u ∧
          n - u' < periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) (n - u') := by
      intro u' huu' hu'n
      constructor
      · rw [← hL u hu]
        exact periodLCM_mono _ (by omega)
      · rw [hL u' hu'n]
        exact hv u' hu'n
    have lowerper : ∀ u', u < u' → u' ≤ n → ∀ b,
        fittedCompletion Y B p F₀ (n - u') (b + r u) =
          fittedCompletion Y B p F₀ (n - u') b := by
      intro u' huu' hu'n b
      have hdiv : listPeriod (fittedCompletion Y B p F₀ (n - u')) ∣ r u := by
        rw [← hL u hu]
        exact period_dvd_periodLCM _ (by omega)
      exact periodic_of_dvd (listPeriod_periodic _) hdiv b
    have firstWindow : r u ∣ u → ∀ a j, r u ∣ a → a < M u * r u →
        r u ∣ j → j < M u * r u →
          mv (carrierList X B) (fittedCompletion Y B p F₀) n u a j = 0 := by
      intro hru
      have hrp : r u ∣ p := (dvd_mul_left (r u) (M u)).trans (hPp u hu)
      have hP : M u * r u ≤ p := Nat.le_of_dvd hp (hPp u hu)
      have hfit : 2 * (M u * r u) + n ≤ B := by omega
      have pair := singular_pairs_of_completed_private F₀ skX skY strict pB hp hrp hru hu
        (hv u hu) hP hfit (x0 n le_rfl) hzero base step
      exact physical_singular_window F₀ skX pol vY fitPeriod pair strict hm hrp pB hru hu
        (hv u hu) hP hfit hreflect hwindow lowerper (perP u hu) prior
    have singular : ∀ a b, Admissible X B a → Admissible X B b → ¬ p ∣ a →
        (b = 0 ∨ ¬ p ∣ b) → a + b + n ≤ B → r u ∣ a → r u ∣ u →
        (r u ∣ b ∨ r u ∣ b + (n - u)) → M u * r u ≤ a →
          mv (carrierList X B) (fittedCompletion Y B p F₀) n u a b = 0 := by
      intro a b _Aa _Ab ha _hb hab hra hru hs _hbig
      have hrp : r u ∣ p := (dvd_mul_left (r u) (M u)).trans (hPp u hu)
      have hP : M u * r u ≤ p := Nat.le_of_dvd hp (hPp u hu)
      have hfit : a + u ≤ B := by omega
      by_cases hshift : p ∣ a + u
      · unfold mv
        rw [show b + a + u = b + (a + u) by omega,
          periodic_of_dvd (perP u hu) ((hPp u hu).trans hshift) b, sub_self, mul_zero]
      · by_cases hlong : M u * r u + (n - u) ≤ B - a - u
        · exact physical_singular_long F₀ skX skY pol vY fitPeriod strict pB hp
            (hrpos u hu) hrp hru hu (hv u hu) hP hwidth hn hra ha hfit hlong hab hs
            hm hwindow lowerper (perP u hu) hreflect x0 hzero base step
            prior (firstWindow hru)
        · by_cases hu0 : u = 0
          · subst u
            have hshort : B - a < M 0 * r 0 + n := by omega
            have topLong : ∀ c, r 0 ∣ c → ¬ p ∣ c → c ≤ B → M 0 * r 0 + n ≤ B - c →
                ∀ j, r 0 ∣ j → c + j + n ≤ B →
                  mv (carrierList X B) (fittedCompletion Y B p F₀) n 0 c j = 0 := by
              intro c hc hcOff hcfit hcLong j hj hjfit
              exact physical_singular_long F₀ skX skY pol vY fitPeriod strict pB hp
                (hrpos 0 hu) hrp (dvd_zero (r 0)) hu (hv 0 hu) hP hwidth hn hc hcOff
                (by omega) (by omega) hjfit (Or.inl hj) hm hwindow lowerper
                (perP 0 hu) hreflect x0 hzero base step prior (firstWindow (dvd_zero (r 0)))
            exact singular_short_from_long skX pB hp (hrpos 0 hu) (hPp 0 hu) hwidth hn
              (by omega) hra ha hab hshort (by simpa using hs) hreflect (perP 0 hu) topLong
          · have hI := lowerLag u hu a (Nat.pos_of_ne_zero hu0) hra ha hshift hfit
            rcases regular_lower_long_or_stationary (carrierList X B) (fittedCompletion Y B p F₀)
                hfit hra hru ((hPp u hu).trans pB) (hv u hu) hI (perP u hu) with hl | hs'
            · exact (hlong hl).elim
            · exact hs' b
    have longwin : r u ∣ u → ∀ ρ, 0 < ρ → ρ < r u → ¬ r u ∣ ρ + (n - u) →
        ∀ β, LongRegularSite B p n u (r u) (M u) β → ∀ κ < M u,
          mv (carrierList X B) (fittedCompletion Y B p F₀) n u (β * r u)
            (ρ + κ * r u) = 0 := by
      intro hru ρ hρ hρr hρv
      exact physical_regular_long_window F₀ skX skY pol vY fitPeriod strict pB hp
        (hrpos u hu) (hPp u hu) hwidth hn htwoR hu.le
        (by have := hnP u hu; omega) hru
        hρ hρr hρv hm (hL u hu) lowerper (perP u hu) x0 hzero base step prior
    exact positive_grade_from_branches skX pB hp (hrpos u hu) (hPp u hu) hwidth hn hu
      hm (hL u hu) (hv u hu) (x0 u hu.le) (perP u hu) hreflect longwin (lowerLag u hu)
      firstWindow singular

/-- Positive descent with the paper's actual cycle choice: `P=p` at the top grade and
`P=L_n` at lower grades. The partial lcm growth, physical reflection and lag bound remain
explicit hypotheses. -/
theorem physical_positive_descent_canonical {X Y : ℕ → ℕ → HField} {B p n : ℕ}
    (F₀ : ℕ → HField)
    (skX : ∀ i j, X i j = -X j i) (skY : ∀ i j, Y i j = -Y j i)
    (pol : ∀ i ≤ B, ∀ j ≤ B, ∀ k ≤ B,
      SkewExistenceAyb.polTerm X Y i j k + SkewExistenceAyb.polTerm X Y j k i +
        SkewExistenceAyb.polTerm X Y k i j = 0)
    (vY : ∀ i j, i + j < B → Y i j = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ B →
      oppositeList Y B z (b + p) = oppositeList Y B z b)
    (strict : ∀ i j, i + j < B → X i j ≠ 0 → p ∣ i ∧ p ∣ j)
    (pB : p ∣ B) (hp : 0 < p) (hwidth : 4 * p ≤ B) (hn : 2 * n ≤ p)
    (hm : MinWeight (carrierList X B) (fittedCompletion Y B p F₀) n p)
    (hnL : n < periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) n)
    (growth : ∀ v, 0 < v → v ≤ n →
      v < periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) v)
    (hreflect : Reflect (fittedCompletion Y B p F₀) B)
    (x0 : ∀ u ≤ n, carrierList X B u 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y B 0 b)
    (step : ∀ b, b + p ≤ B → ¬ p ∣ b →
      oppositeList Y B 0 (b + p) = oppositeList Y B 0 b)
    (lowerLag : ∀ u < n, ∀ a, 0 < u →
      periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) (n - u) ∣ a →
      ¬ p ∣ a → ¬ p ∣ a + u → a + u ≤ B →
      periodLCM (fun z => listPeriod (fittedCompletion Y B p F₀ z)) n ≤ B - a - u) :
    ∀ u < n, PositiveBox X (fittedCompletion Y B p F₀) B p n u := by
  let W := fittedCompletion Y B p F₀
  let L := periodLCM (fun z => listPeriod (W z)) n
  let r : ℕ → ℕ := fun u => periodLCM (fun z => listPeriod (W z)) (n - u)
  let P : ℕ → ℕ := fun u => if u = 0 then p else L
  let M : ℕ → ℕ := fun u => P u / r u
  have periodsPos : ∀ z, 0 < listPeriod (W z) := by
    intro z
    exact listPeriod_pos (W z) hp (fittedCompletion_periodic Y B p F₀ z)
  have rpos : ∀ u, 0 < r u := fun u => periodLCM_pos _ periodsPos _
  have Lpos : 0 < L := periodLCM_pos _ periodsPos _
  have Lp : L ∣ p := actual_periodLCM_dvd W n p
    (fun z hz => fittedCompletion_periodic Y B p F₀ z)
  have Lle : L ≤ p := Nat.le_of_dvd hp Lp
  have rL : ∀ u, r u ∣ L := fun u => periodLCM_mono _ (by omega)
  have rP : ∀ u, r u ∣ P u := by
    intro u
    by_cases h : u = 0
    · subst u
      simp only [P, ↓reduceIte]
      exact (rL 0).trans Lp
    · simp only [P, h, ↓reduceIte]
      exact rL u
  have Ppos : ∀ u, 0 < P u := by
    intro u
    by_cases h : u = 0
    · simpa [P, h] using hp
    · simpa [P, h] using Lpos
  have MP : ∀ u, M u * r u = P u := fun u => Nat.div_mul_cancel (rP u)
  have Mnz : ∀ u < n, M u ≠ 0 := by
    intro u hu h
    have he := MP u
    rw [h, zero_mul] at he
    have := Ppos u
    omega
  have Pp : ∀ u < n, M u * r u ∣ p := by
    intro u hu
    rw [MP]
    by_cases h : u = 0
    · simp [P, h]
    · simpa [P, h] using Lp
  have nP : ∀ u < n, n < M u * r u := by
    intro u hu
    rw [MP]
    by_cases h : u = 0
    · simp only [P, h, ↓reduceIte]
      omega
    · simpa [P, h] using hnL
  have cyc : ∀ u < n, ∀ b, W (n - u) (b + M u * r u) = W (n - u) b := by
    intro u hu b
    rw [MP]
    by_cases h : u = 0
    · subst u
      simp only [P, ↓reduceIte]
      exact fittedCompletion_periodic Y B p F₀ (n - 0) b
    · simp only [P, h, ↓reduceIte]
      have hd : listPeriod (W (n - u)) ∣ L := period_dvd_periodLCM _ (by omega)
      exact periodic_of_dvd (listPeriod_periodic _) hd b
  have lag : ∀ u < n, ∀ a, 0 < u → r u ∣ a → ¬ p ∣ a → ¬ p ∣ a + u →
      a + u ≤ B → M u * r u ≤ B - a - u := by
    intro u hu a hu0 ha haoff hs hfit
    rw [MP]
    simp only [P, Nat.ne_of_gt hu0, ↓reduceIte]
    exact lowerLag u hu a hu0 ha haoff hs hfit
  exact physical_positive_descent F₀ r M skX skY pol vY fitPeriod strict pB hp hwidth hn hm
    Mnz (fun u _ => rpos u) (fun u _ => rfl)
    (fun u hu => growth (n - u) (by omega) (by omega)) Pp nP cyc hreflect
    x0 hzero base step lag

/-- The one-step increment is genuinely periodic when the current list is periodic, even if
the lower sum itself has a nonzero endpoint correction. -/
theorem regular_increment_periodic {K : Type*} [Field K] (x W : ℕ → ℕ → K)
    {n u₀ B j r M : ℕ}
    (perP : ∀ b, W (n - u₀) (b + M * r) = W (n - u₀) b)
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b)
    (step₁ : legSum x W n u₀ B (j + r) - legSum x W n u₀ B j =
      mv x W n u₀ r j + armSum x W n u₀ r j)
    (step₂ : legSum x W n u₀ B ((j + M * r) + r) -
        legSum x W n u₀ B (j + M * r) =
      mv x W n u₀ r (j + M * r) + armSum x W n u₀ r (j + M * r)) :
    legSum x W n u₀ B ((j + M * r) + r) - legSum x W n u₀ B (j + M * r) =
      legSum x W n u₀ B (j + r) - legSum x W n u₀ B j := by
  have arm : armSum x W n u₀ r (j + M * r) = armSum x W n u₀ r j :=
    armSum_class x W per r j M
  have move : mv x W n u₀ r (j + M * r) = mv x W n u₀ r j := by
    unfold mv
    rw [perP, show j + M * r + r + u₀ = (j + r + u₀) + M * r by ring, perP]
  rw [step₂, step₁, arm, move]

end SkewExistenceAyb.CyclicPass
