/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.ClockLag
import SkewExistenceAyb.Clocks.Inputs
import SkewExistenceAyb.ClockMeas.FlatWords
import SkewExistenceAyb.ClockMeas.SupportGrid

/-!
# The support data and the zeros below the lag on actual words

The inputs of the support paragraph of `subsec:clock-square` of
`shields-2026-skew-existence-ayb.tex` for the tables of a pair of words.  The two choices of
private residues with a nonzero sum of profile levels follow from the oddness and the least step
of the prescribed profile.  With the zeros of `subsec:clock-lag` this gives
`eq:signed-end-data` from the older terms, the periods and the lag data.
-/

namespace SkewExistenceAyb.ClockMeas

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Caps
  SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

/-- **Two private residues with a nonzero sum of levels.**  A profile odd about `-a` with no
nonzero period has, for each `t ≠ 0`, residues `y₀ ≠ 0` and `y₁ = -a - t - y₀ ≠ 0` with
`φ y₀ + φ y₁ ≠ 0`. -/
theorem exists_private_pair {K G : Type*} [Field K] [CharZero K] [AddCommGroup G] [Finite G]
    (φ : G → K) (a : G) (odd : ∀ y, φ (-a - y) = -φ y)
    (least : ∀ t, (∀ y, φ (y + t) = φ y) → t = 0) {t : G} (t0 : t ≠ 0) :
    ∃ y, y ≠ 0 ∧ -a - t - y ≠ 0 ∧ φ y + φ (-a - t - y) ≠ 0 := by
  classical
  have := Fintype.ofFinite G
  have other : ∀ y, φ (-a - t - y) = -φ (y + t) := fun y => by
    rw [show -a - t - y = -a - (y + t) by abel, odd]
  by_contra no
  set d : G → K := fun y => φ (y + t) - φ y with hd
  have off : ∀ y, y ≠ 0 → y ≠ -a - t → d y = 0 := by
    intro y y0 y1
    by_contra c
    refine no ⟨y, y0, fun h => y1 (sub_eq_zero.1 h).symm, fun h => c ?_⟩
    rw [other] at h
    rw [hd]
    linear_combination -h
  have mirror : d (-a - t) = d 0 := by
    simp only [hd]
    rw [show -a - t + t = -a - 0 by abel, odd, zero_add]
    have := other 0
    rw [sub_zero, zero_add] at this
    rw [this]
    ring
  have total : ∑ y, d y = 0 := by
    simp only [hd, sum_sub_distrib]
    rw [sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ => rfl
  have d0 : d 0 = 0 := by
    by_cases h : -a - t = 0
    · rw [sum_eq_single (0 : G)] at total
      · exact total
      · exact fun y _ y0 => off y y0 (by rw [h]; exact y0)
      · exact fun m => absurd (mem_univ _) m
    · rw [← sum_subset (subset_univ {0, -a - t}), sum_pair (Ne.symm h), mirror] at total
      · have two : (2 : K) * d 0 = 0 := by linear_combination total
        exact (mul_eq_zero.1 two).resolve_left two_ne_zero
      · intro y _ m
        rw [mem_insert, mem_singleton, not_or] at m
        exact off y m.1 m.2
  refine t0 (least t fun y => sub_eq_zero.1 ?_)
  change d y = 0
  by_cases y0 : y = 0
  · rw [y0, d0]
  by_cases y1 : y = -a - t
  · rw [y1, mirror, d0]
  exact off y y0 y1

variable {F G : Diagram} {N : ℕ}

/-- **`SupportData` on actual words.**  The two choices of private residues are derived from the
profile; the older partners get their steps from the two older sums. -/
theorem supportData_of_words (h : Coequal F G N) {φ : PowerSeries HField}
    (hφ : PowerSeries.constantCoeff φ = 0) {M₀ mY γ a c g p h' R P P' P₀ R₂ R₃ smax tmax q' : ℕ}
    {T₂ T₃ : Set ℤ} (hM₀ : M₀ ≤ N) (hmY : mY ≤ M₀)
    (lowX : ∀ i j, i + j < M₀ → substXY φ (ent h.xM) i j = 0)
    (lowY : ∀ i j, i + j < mY → substXY φ (ent h.turn.xM) i j = 0)
    (step_gt : 1 < g) (step_period : g ∣ p) (period_pos : 0 < p) (step_age : g ∣ γ)
    (step_base : g ∣ M₀) (step_prior : g ∣ h') (prior_base : h' ∣ M₀) (prior_period : h' ∣ p)
    (fit_first : a + 2 * p < M₀) (fit_second : γ + c + 2 * p < M₀)
    (fit_span : γ + a + c + 2 * p ≤ N) (fit_window : 2 * p + γ + a + c ≤ R)
    (earlier : ∀ v < c, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ →
      chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ (γ + v : ℕ) w ≠ 0 → (g : ℤ) ∣ w ∧ g ∣ v)
    (new_period : PeriodProper (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀) (γ + c) M₀ N p)
    {ψ : ZMod g → HField}
    (profile : ∀ w : ℤ, -(a : ℤ) < w → w < M₀ → ¬((g : ℤ) ∣ w ∧ (g : ℤ) ∣ w + a) →
      chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀ a w = ψ (w : ZMod g))
    (odd : ∀ y : ZMod g, ψ (-(a : ZMod g) - y) = -ψ y)
    (least : ∀ t : ZMod g, (∀ y, ψ (y + t) = ψ y) → t = 0)
    (period : ∀ s ≤ c, PeriodOffPairs
      (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀ (a + s : ℕ)) (a + s : ℕ) p g R)
    (older_first : OlderGrid (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀) γ h')
    (older_second : OlderGrid (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀) a h')
    (second : SecondPartnerData (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀)
      (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀) M₀ N (M₀ - mY) γ a p h' P R₂ smax T₂)
    (first : FirstPartnerData (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀)
      (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀) M₀ N (M₀ - mY) γ a p q' h' P' P₀ R₃
      tmax 0 T₃)
    (hs : γ + a + c ≤ smax) (hR₂ : R + (γ + a + c) ≤ R₂)
    (ht : γ + a + c + (M₀ - mY) ≤ tmax) (hR₃ : R + (γ + a + c + (M₀ - mY)) ≤ R₃) :
    SupportData (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀)
      (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀) M₀ N 0 ((M₀ - mY : ℕ) : ℤ)
      γ a c g p h' R ψ := by
  have : NeZero g := ⟨by omega⟩
  have pair := h.chronPair (M₀ := M₀) (mX := M₀) (mY := mY) hφ hM₀ lowX lowY
  rw [sub_self, show (M₀ : ℤ) - mY = ((M₀ - mY : ℕ) : ℤ) by omega] at pair
  have neg : ∀ (M : ℕ → ℕ → HField) (u w : ℤ), w + u < 0 → chronTab M M₀ u w = 0 :=
    fun M u w hw => zent_neg_right M hw
  have gγ : ((γ : ℕ) : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 step_age
  have lam : ((γ + a + c : ℕ) : ZMod g) = a + c := by
    push_cast
    rw [gγ, zero_add]
  have pick := fun (t : ZMod g) (t0 : t ≠ 0) =>
    exists_private_pair ψ (a : ZMod g) odd least t0
  refine
    { pair := pair
      age_first := by omega
      age_second := by omega
      step_gt := step_gt
      step_period := step_period
      period_pos := period_pos
      step_age := step_age
      step_base := step_base
      step_prior := step_prior
      prior_base := prior_base
      prior_period := prior_period
      fit_first := fit_first
      fit_second := fit_second
      fit_span := fit_span
      fit_window := fit_window
      earlier := earlier
      new_proper := fun w hw => chronTab_box_proper h φ hw
      new_period := new_period
      profile := profile
      period := period
      older_first := older_first
      older_second := older_second
      partner_second := fun u u0 u1 => ?_
      partner_first := fun v v0 v1 => ?_
      neg_first := neg _
      neg_second := neg _
      private_pair := fun z0 _ zc => ?_
      mixed_pair := fun c0 => ?_ }
  · obtain ⟨s, es⟩ := Int.eq_ofNat_of_zero_le
      (show (0 : ℤ) ≤ (γ + a + c : ℕ) - u by omega)
    rw [es]
    exact second.periodReg (by omega) (by omega)
  · obtain ⟨t, et⟩ := Int.eq_ofNat_of_zero_le
      (show (0 : ℤ) ≤ (γ + a + c : ℕ) - v by omega)
    rw [et]
    exact first.periodReg (by omega) (by omega)
  · obtain ⟨y, y0, y1, sum⟩ := pick (z0 + c) zc
    have e : -((γ + a + c : ℕ) : ZMod g) - z0 - y = -(a : ZMod g) - (z0 + c) - y := by
      rw [lam]
      ring
    exact ⟨y, y0, by rw [e]; exact y1, by rw [e]; exact sum⟩
  · obtain ⟨y, y0, y1, sum⟩ := pick c c0
    have e : -((γ + a + c : ℕ) : ZMod g) - y = -(a : ZMod g) - c - y := by
      rw [lam]
      ring
    refine ⟨y, y0, by rw [e]; exact y1, fun a0 => ⟨fun h => y1 ?_, fun h => y0 ?_⟩,
      by rw [e]; exact sum⟩
    · rw [a0, neg_zero, zero_sub, show y = -(c : ZMod g) from eq_neg_of_add_eq_zero_left h]
      ring
    · rw [e, a0] at h
      linear_combination -h

/-- **`eq:signed-end-data` on actual words**, with `b = k`.  The `k`-grid of the gridded lists is
built cost by cost: `supportData_of_words` supplies the support paragraph and `LagData.lag_zero`
the zeros below the lag, with the change of variable trivial through `k` by `flat_of_price`.
The partner data collect the older terms and periods of the two tables and
`lagdata` the divisor attained first and the hypotheses of `lem:lag-marker` below it. -/
theorem signed_end_data_of_words (h : Coequal F G N) {D w M₀ a k G' d dp mY p h' R P P' P₀ R₂ R₃
      smax tmax q' : ℕ} {T₂ T₃ : Set ℤ} [NeZero p] {φ : PowerSeries HField}
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (hD : 0 < D) (hG : G' ∣ D) (A_eq : N - w = M₀ + a) (M₀N : M₀ ≤ N) (hmY : mY ≤ M₀)
    (GA : G' ∣ N - w) (kG : k ∣ G') (ka : k ∣ a) (k1 : 1 < k) (wk : w < k)
    (Dd : D + G' ≤ d) (ddp : d ≤ 2 * dp) (DM : D + k ≤ M₀) (kH : k ≤ N - M₀)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (grid : ∀ p q, p + q ≤ N → substXY φ (ent h.xM) p q ≠ 0 → G' ∣ p ∧ G' ∣ q)
    (input : substXY φ (ent h.xM) D (N - (D + w)) ≠ 0)
    (last : ∀ a < N - (D + w), substXY φ (ent h.xM) D a = 0)
    (lowX : ∀ i j, i + j < M₀ → substXY φ (ent h.xM) i j = 0)
    (lowY : ∀ i j, i + j < mY → substXY φ (ent h.turn.xM) i j = 0)
    {β : ℕ} {ψ : ZMod k → HField} (kp : k ∣ p) (p0 : 0 < p) (kh : k ∣ h') (hM : h' ∣ M₀)
    (hp : h' ∣ p) (fit_first : β + 2 * p < M₀) (fit_second : a + G' + 2 * p < M₀)
    (fit_span : a + β + G' + 2 * p ≤ N) (fit_window : 2 * p + a + β + G' ≤ R)
    (hs : a + β + G' ≤ smax) (hR₂ : R + (a + β + G') ≤ R₂)
    (ht : a + β + G' + (M₀ - mY) ≤ tmax) (hR₃ : R + (a + β + G' + (M₀ - mY)) ≤ R₃)
    (new_period : ∀ c, w < c → c < G' →
      PeriodProper (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀) (a + c) M₀ N p)
    (profile : ∀ z : ℤ, -(β : ℤ) < z → z < M₀ → ¬((k : ℤ) ∣ z ∧ (k : ℤ) ∣ z + β) →
      chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀ β z = ψ (z : ZMod k))
    (odd : ∀ y : ZMod k, ψ (-(β : ZMod k) - y) = -ψ y)
    (least : ∀ t : ZMod k, (∀ y, ψ (y + t) = ψ y) → t = 0)
    (period : ∀ s < G', PeriodOffPairs
      (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀ (β + s : ℕ)) (β + s : ℕ) p k R)
    (older_first : OlderGrid (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀) a h')
    (older_second : OlderGrid (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀) β h')
    (second : SecondPartnerData (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀)
      (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀) M₀ N (M₀ - mY) a β p h' P R₂ smax T₂)
    (first : FirstPartnerData (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀)
      (chronTab (boxTab (substXY φ (ent h.turn.xM)) N) M₀) M₀ N (M₀ - mY) a β p q' h' P' P₀ R₃
      tmax 0 T₃)
    (item : PriceItem h M₀ k)
    (lagdata : ∀ c, w < c → c < G' → ∃ K U₀ : ℕ, k ∣ K ∧ 0 < K ∧ K ∣ D ∧ K ≤ D ∧ U₀ ≤ w ∧
      c < U₀ + K ∧
      (D = K → uA h.left D ≠ uA h.right D ∧
        (∀ j, 0 < j → j < k → ∀ y, D + (w - U₀) < y → y ≤ D + j → y + (D + (w - U₀)) ≤ N →
          ent h.xM (y + D) (N - (y + (D + (w - U₀)))) = 0) ∧
        (∀ j, 0 < j → j < k → ∀ i c', D < i → i ≤ D + max (w - U₀) j → i ≤ c' → c' ≤ N →
          ent h.xM i (N - c') = 0) ∧
        ent h.xM D (N - (D + (w - U₀))) ≠ 0 ∧ ∀ a < N - (D + (w - U₀)), ent h.xM D a = 0)) :
    k ∣ D ∧ D + k ≤ d ∧ (∀ t, 2 ≤ t → t ≤ k → PowerSeries.coeff t φ = 0) ∧
      (∀ j, 0 < j → j < k →
        ent h.xM D (N - (D + w) + j) = 0 ∧ ∀ a ≤ N, ent h.xM (D + j) a = 0) ∧
      EndData F G N D w := by
  have kM : k ∣ M₀ := (Nat.dvd_add_left ka).1 (A_eq ▸ kG.trans GA)
  have flat := flat_of_price h M₀N k1 kH kM h0 h1 lowX
    (fun p q pq nz => ⟨kG.trans (grid p q pq nz).1, kG.trans (grid p q pq nz).2⟩) item
  obtain ⟨-, r1, r2, r3, r4, r5, -⟩ := signed_end_data_of_support h (k := k) (p := dp)
    (p' := p) (h' := h') (R := R) hD hG A_eq GA kG ka wk Dd ddp h0 h1 low ne grid input last
    (fun c wc cG earlier => by
      have S := supportData_of_words (c := c) (ψ := ψ) h h0 M₀N hmY lowX lowY k1 kp p0 ka kM kh
        hM hp fit_first (by omega) (by omega) (by omega) earlier (new_period c wc cG) profile
        odd least (fun s sc => period s (by omega)) older_first older_second second first
        (by omega) (by omega) (by omega) (by omega)
      obtain ⟨K, U₀, kK, K0, KD, Kle, Uw, cUK, marker⟩ := lagdata c wc cG
      have L : LagData h φ M₀ a k K D U₀ w c :=
        { unit := h0
          tangent := h1
          base_le := M₀N
          through := by omega
          step_gt := k1
          step_divisor := kK
          step_base := kM
          divisor_pos := K0
          divisor_lag := KD
          lag_le := Kle
          lag_base := DM
          first_le := Uw
          post_span := wc
          before := cUK
          earlier := earlier
          low := low
          flat := flat
          marker := marker }
      exact ⟨_, _, _, β, ψ, S, ‹NeZero p›, fun z0 hz _ => L.lag_zero z0 hz⟩)
  exact ⟨r1, r2, r3, r4, r5⟩

end SkewExistenceAyb.ClockMeas
