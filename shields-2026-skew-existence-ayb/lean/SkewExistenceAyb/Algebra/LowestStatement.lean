/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Lowest

/-!
# The conclusions of the support-minimum lemma

`lowest_profile` states every conclusion of `lem:lowest` (`eq:first-divisors`,
`eq:extra-blank` and the two cases `p ∤ n`, `p ∣ n`) for the reading whose support minimum is
larger.  `lowest_nonvacuous` is an instance of its hypotheses.
-/

namespace SkewExistenceAyb

open Function

variable {K : Type*} [Field K] [CharZero K] {a b : ℤ → K} {N m n : ℤ}

omit [Field K] [CharZero K] in
/-- A periodic list on `ℤ` which is not annihilated has a least positive period, dividing every
period. -/
private theorem exists_least_period {B : ℤ → K} {p : ℤ} (hp : 0 < p) (hB : Periodic B p) :
    ∃ l : ℤ, 0 < l ∧ Periodic B l ∧ ∀ d, Periodic B d → l ∣ d := by
  let S : AddSubgroup ℤ :=
    { carrier := {d | Periodic B d}
      zero_mem' := fun x => by rw [add_zero]
      add_mem' := fun ha hb => Periodic.add_period ha hb
      neg_mem' := fun ha => Periodic.neg ha }
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic S
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hg
  have hmem : ∀ d, Periodic B d ↔ (g.natAbs : ℤ) ∣ d := fun d => by
    change d ∈ S ↔ _
    rw [hg, Int.mem_zmultiples_iff]
  refine ⟨g.natAbs, ?_, (hmem _).2 dvd_rfl, fun d hd => (hmem d).1 hd⟩
  refine Int.natCast_pos.2 (Nat.pos_of_ne_zero fun c => ?_)
  obtain ⟨k, hk⟩ := (hmem p).1 hB
  rw [c, Nat.cast_zero, zero_mul] at hk
  omega

/-- **`lem:lowest`** for the reading whose support minimum is larger.  Here `q` and `t` are the
support minima of `a` and `b`, `p` and `q₀` the gcds of their supports, `B` the repeated profile
(a list on `ℤ` of period `p`, that is, a list on `ℤ/p`) and `l` its least period. -/
theorem lowest_profile (ha : SkewList a m) (hb : SkewList b n) (hE : LowestEq a b N (m + n))
    (hmN : m ≤ N) (hnN : n ≤ N) {p q₀ q t : ℤ} (hp : 0 < p) (hq₀0 : 0 < q₀)
    (hA : AddSubgroup.closure (support a) = AddSubgroup.zmultiples p)
    (hB0 : AddSubgroup.closure (support b) = AddSubgroup.zmultiples q₀)
    (hq : a q ≠ 0) (hqmin : ∀ x, a x ≠ 0 → q ≤ x)
    (ht : b t ≠ 0) (htmin : ∀ y, b y ≠ 0 → t ≤ y) (htq : t < q) :
    ∃ (B : ℤ → K) (l : ℤ),
      B ≠ 0 ∧ Periodic B p ∧ 0 < l ∧ Periodic B l ∧ (∀ d, Periodic B d → l ∣ d) ∧
      -- `eq:first-divisors`
      q₀ ∣ l ∧ l ∣ p ∧ p ∣ q ∧ q₀ ≤ t ∧ t < l ∧ p ∣ m ∧ 2 * q + p ≤ m ∧
      (∀ i, B (n - i) = -B i) ∧
      -- the profile is repeated by `b`
      (¬p ∣ n → ∀ i, 0 < i → i < n → b i = B i) ∧
      (p ∣ n → m ≤ n ∧ B 0 = 0 ∧ (∀ i, 0 < i → i < n → ¬p ∣ i → b i = B i) ∧
        LowestEq (fun i => a (p * i)) (fun i => b (p * i)) (N / p) (m / p + n / p)) ∧
      (n < m → (∀ i, n ≤ i → i ≤ m → B i = 0) ∧ m - n + 3 * q₀ ≤ l) ∧
      -- `eq:extra-blank`
      (∀ j, 0 < j → B (max m n + j) ≠ 0 → N - max m n < j) ∧
      ∃ j, 0 < j ∧ j ≤ l - 1 ∧ B (max m n + j) ≠ 0 := by
  obtain ⟨hpm, B, hP⟩ := exists_profile ha hb hE hmN hnN hp hA hq hqmin ht htmin htq
  obtain ⟨l, hl0, hBl, hlmin⟩ := exists_least_period hp hP.periodic
  have ht0 := hP.t_pos
  have htp := hP.t_lt
  have hroom := hP.room
  have hodd := hP.odd
  have hq0 := ha.pos q hq
  have hqm := ha.lt q hq
  have hmod : ∀ x y : ℤ, l ∣ x - y → B x = B y := by
    rintro x y ⟨e, he⟩
    have := Periodic.int_mul hBl e y
    simp only [Int.cast_id] at this
    rwa [show y + e * l = x by linear_combination -he] at this
  have hpt : ¬p ∣ t := fun c => by
    have := Int.le_of_dvd ht0 c
    omega
  have hBt : B t = b t := (hP.eq_B t ht0 (by omega) hpt).symm
  have hBt0 : B t ≠ 0 := by rwa [hBt]
  have hlp : l ∣ p := hlmin p hP.periodic
  have hlep : l ≤ p := Int.le_of_dvd hp hlp
  have hdvd : ∀ x, a x ≠ 0 → p ∣ x := fun x hx => by
    have : x ∈ AddSubgroup.zmultiples p := hA ▸ AddSubgroup.subset_closure hx
    exact Int.mem_zmultiples_iff.1 this
  have hdvd' : ∀ x, b x ≠ 0 → q₀ ∣ x := fun x hx => by
    have : x ∈ AddSubgroup.zmultiples q₀ := hB0 ▸ AddSubgroup.subset_closure hx
    exact Int.mem_zmultiples_iff.1 this
  have htl : t < l := by
    by_contra hc
    have e : B (t - l) = B t := hmod _ _ ⟨-1, by ring⟩
    rcases eq_or_lt_of_le (show l ≤ t by omega) with h | h
    · have h0 : B 0 = B t := by rwa [h, sub_self] at e
      have hn : B n ≠ 0 := by
        have h1 := hodd 0
        rw [sub_zero] at h1
        rw [h1, h0]
        exact neg_ne_zero.2 hBt0
      -- the profile is supported on `lℤ`
      have hsupp : ∀ x, B x ≠ 0 → l ∣ x := by
        intro x hx
        by_contra hlx
        have hr : 0 < x % l := by
          have := Int.emod_nonneg x hl0.ne'
          exact lt_of_le_of_ne this fun c => hlx (Int.dvd_of_emod_eq_zero c.symm)
        have hrl := Int.emod_lt_of_pos x hl0
        have e1 : B x = B (x % l) := hmod _ _ ⟨x / l, by
          have := Int.mul_ediv_add_emod x l
          omega⟩
        have hpr : ¬p ∣ x % l := fun c => by
          have := Int.le_of_dvd hr c
          omega
        rw [e1, ← hP.eq_B _ hr (by omega) hpr] at hx
        have := htmin _ hx
        omega
      have h2 : B n = B 0 := hmod _ _ (by rw [sub_zero]; exact hsupp n hn)
      have h3 := hodd 0
      rw [sub_zero, h2] at h3
      have h4 : (2 : K) * B 0 = 0 := by linear_combination h3
      exact hBt0 (h0 ▸ (mul_eq_zero.1 h4).resolve_left two_ne_zero)
    · have hpr : ¬p ∣ t - l := fun c => by
        have := Int.le_of_dvd (by omega) c
        omega
      have h1 : b (t - l) ≠ 0 := by
        rwa [hP.eq_B _ (by omega) (by omega) hpr, e]
      have := htmin _ h1
      omega
  -- the three active positions `t`, `t + p`, `t + l`
  have htp' : b (t + p) ≠ 0 := by
    have hpr : ¬p ∣ t + p := fun c => hpt (by
      have := c.sub (dvd_refl p)
      rwa [add_sub_cancel_right] at this)
    rw [hP.eq_B _ (by omega) (by omega) hpr, hP.periodic t]
    exact hBt0
  have htl' : b (t + l) ≠ 0 := by
    have e : B (t + l) = B t := hBl t
    by_cases hpn : p ∣ n
    · have hpr : ¬p ∣ t + l := fun c => by
        have h0 := (hP.dvd_case hpn).2
        have e1 : B (t + l) = B (0 + (t + l)) := by rw [zero_add]
        obtain ⟨k, hk⟩ := c
        have e2 := Periodic.int_mul hP.periodic k 0
        simp only [Int.cast_id, zero_add] at e2
        rw [hk, mul_comm, e2, h0] at e
        exact hBt0 e.symm
      rw [hP.eq_B _ (by omega) (by omega) hpr, e]
      exact hBt0
    · rw [hP.eq_B_of_not_dvd hpn _ (by omega) (by omega), e]
      exact hBt0
  have hq₀t : q₀ ∣ t := hdvd' t ht
  have hq₀p : q₀ ∣ p := by
    have := (hdvd' _ htp').sub hq₀t
    rwa [add_sub_cancel_left] at this
  have hq₀l : q₀ ∣ l := by
    have := (hdvd' _ htl').sub hq₀t
    rwa [add_sub_cancel_left] at this
  have hq₀le : q₀ ≤ t := Int.le_of_dvd ht0 hq₀t
  have h2q : 2 * q + p ≤ m := by
    have h1 := hqmin _ (ha.sub_ne_zero hq)
    have hne : m - q ≠ q := fun c => by
      have h2 := ha.odd q
      rw [c] at h2
      have h3 : (2 : K) * a q = 0 := by linear_combination h2
      exact hq ((mul_eq_zero.1 h3).resolve_left two_ne_zero)
    have h3 := (hpm.sub (hdvd q hq)).sub (hdvd q hq)
    have := Int.le_of_dvd (by omega) h3
    omega
  -- a second residue carrying a nonzero value
  have hextra : ∃ j, 0 < j ∧ j ≤ l - 1 ∧ B (max m n + j) ≠ 0 := by
    by_contra hc
    have key : ∀ x, B x ≠ 0 → l ∣ x - max m n := by
      intro x hx
      by_contra hlx
      set r := (x - max m n) % l with hr
      have hr0 : 0 < r := by
        have := Int.emod_nonneg (x - max m n) hl0.ne'
        exact lt_of_le_of_ne this fun c => hlx (Int.dvd_of_emod_eq_zero c.symm)
      have hrl := Int.emod_lt_of_pos (x - max m n) hl0
      refine hc ⟨r, hr0, by omega, ?_⟩
      rw [hmod (max m n + r) x ⟨-((x - max m n) / l), by
        have := Int.mul_ediv_add_emod (x - max m n) l
        rw [mul_neg]
        omega⟩]
      exact hx
    have hBnt : B (n - t) ≠ 0 := by
      rw [hodd]
      exact neg_ne_zero.2 hBt0
    have h1 : B (n - t) = B t := by
      refine hmod _ _ ?_
      have := (key _ hBnt).sub (key _ hBt0)
      rwa [sub_sub_sub_cancel_right] at this
    rw [hodd] at h1
    have h2 : (2 : K) * B t = 0 := by linear_combination -h1
    exact hBt0 ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
  refine ⟨B, l, fun c => hBt0 (by rw [c]; rfl), hP.periodic, hl0, hBl, hlmin, hq₀l, hlp,
    hdvd q hq, hq₀le, htl, hpm, h2q, hodd, hP.eq_B_of_not_dvd, fun hpn => ?_, fun hnm => ?_,
    ?_, hextra⟩
  · refine ⟨(hP.dvd_case hpn).1, (hP.dvd_case hpn).2, hP.eq_B, ?_⟩
    have hmul : ∀ i, 0 ≤ i → i ≤ N / p → 0 ≤ p * i ∧ p * i ≤ N := fun i h0 h1 =>
      ⟨mul_nonneg hp.le h0, (mul_le_mul_of_nonneg_left h1 hp.le).trans
        (Int.mul_ediv_self_le hp.ne')⟩
    intro i j k hi hiN hj hjN hk hkN hs
    have e : p * i + p * j + p * k = m + n := by
      rw [← mul_add, ← mul_add, hs, mul_add, Int.mul_ediv_cancel' hpm,
        Int.mul_ediv_cancel' hpn]
    exact hE _ _ _ (hmul i hi hiN).1 (hmul i hi hiN).2 (hmul j hj hjN).1 (hmul j hj hjN).2
      (hmul k hk hkN).1 (hmul k hk hkN).2 e
  · obtain ⟨hzero, -⟩ := hP.blank hnm
    refine ⟨hzero, ?_⟩
    have hq₀m : q₀ ∣ m := hq₀p.trans hpm
    have hnt : b (n - t) ≠ 0 := by
      rw [hb.odd]
      exact neg_ne_zero.2 ht
    have hq₀n : q₀ ∣ n := by
      have := (hdvd' _ hnt).add hq₀t
      rwa [sub_add_cancel] at this
    obtain ⟨c, hc⟩ := hq₀l
    obtain ⟨d, hd⟩ := hq₀m.sub hq₀n
    have hc0 : 0 < c := pos_of_mul_pos_right (hc ▸ hl0) hq₀0.le
    have hd0 : 0 < d := pos_of_mul_pos_right (hd ▸ (by omega : 0 < m - n)) hq₀0.le
    have hzeros : ∀ k, 0 ≤ k → k ≤ d → B (n + q₀ * k) = 0 := fun k h0 h1 => by
      have h2 : q₀ * k ≤ q₀ * d := mul_le_mul_of_nonneg_left h1 hq₀0.le
      have h3 := mul_nonneg hq₀0.le h0
      exact hzero _ (by omega) (by omega)
    have hdc : d < c := by
      by_contra hcd
      obtain ⟨e, he⟩ := hq₀t.sub hq₀n
      have h0 := Int.emod_nonneg e hc0.ne'
      have h1 := Int.emod_lt_of_pos e hc0
      have h2 := hzeros (e % c) h0 (by omega)
      rw [hmod (n + q₀ * (e % c)) t ⟨-(e / c), by
        have := Int.mul_ediv_add_emod e c
        rw [show e % c = e - c * (e / c) by omega, hc]
        linear_combination -he⟩] at h2
      exact hBt0 h2
    -- the zeros and the two nonzero levels occupy distinct multiples of `q₀` modulo `l`
    have hBnt : B (n - t) = -B t := hodd t
    have hBne : B (n - t) ≠ B t := fun e => by
      rw [hBnt] at e
      have h2 : (2 : K) * B t = 0 := by linear_combination -e
      exact hBt0 ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
    have hres : ∀ x y : ℤ, x % l = y % l → B x = B y := fun x y e =>
      hmod x y (Int.ModEq.dvd (Int.ModEq.symm e))
    set Z : Finset ℤ := (Finset.Icc 0 d).image fun k => (n + q₀ * k) % l with hZ
    have hZcard : Z.card = d.toNat + 1 := by
      rw [hZ, Finset.card_image_of_injOn, Int.card_Icc]
      · omega
      intro i hi j hj e
      rw [Finset.coe_Icc, Set.mem_Icc] at hi hj
      have h1 : l ∣ q₀ * (j - i) := by
        have := Int.ModEq.dvd e
        rwa [show n + q₀ * j - (n + q₀ * i) = q₀ * (j - i) by ring] at this
      rw [hc] at h1
      have h2 := Int.dvd_of_mul_dvd_mul_left hq₀0.ne' h1
      have h3 : j - i = 0 := Int.eq_zero_of_abs_lt_dvd h2 (by
        rw [abs_lt]
        omega)
      omega
    have hZ0 : ∀ z ∈ Z, ∀ x, x % l = z → B x = 0 := by
      intro z hz x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_Icc] at hk
      rw [hres x _ hx]
      exact hzeros k hk.1 hk.2
    have h1 : t % l ∉ Z := fun h => hBt0 (hZ0 _ h t rfl)
    have h2 : (n - t) % l ∉ insert (t % l) Z := by
      rw [Finset.mem_insert, not_or]
      exact ⟨fun e => hBne (hres _ _ e), fun h =>
        hBt0 (neg_eq_zero.1 (hBnt ▸ hZ0 _ h _ rfl))⟩
    have hsub : insert ((n - t) % l) (insert (t % l) Z) ⊆
        (Finset.Ico 0 c).image fun k => q₀ * k := by
      have hform : ∀ x, q₀ ∣ x → x % l ∈ (Finset.Ico 0 c).image fun k => q₀ * k := by
        rintro x ⟨e, rfl⟩
        rw [Finset.mem_image]
        refine ⟨e % c, Finset.mem_Ico.2 ⟨Int.emod_nonneg e hc0.ne', Int.emod_lt_of_pos e hc0⟩, ?_⟩
        rw [hc, Int.mul_emod_mul_of_pos _ _ hq₀0]
      intro z hz
      rw [Finset.mem_insert, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact hform _ (hq₀n.sub hq₀t)
      · exact hform _ hq₀t
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
        exact hform _ (hq₀n.add (dvd_mul_right _ _))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, hZcard] at hcard
    have h3 := hcard.trans Finset.card_image_le
    rw [Int.card_Ico] at h3
    have h4 : d + 3 ≤ c := by omega
    have := mul_le_mul_of_nonneg_left h4 hq₀0.le
    rw [mul_add] at this
    omega
  · intro j hj hBj
    obtain ⟨j₀, ⟨hj₀, hBj₀⟩, hj₀min⟩ := Int.exists_least_of_bdd
      (P := fun j => 0 < j ∧ B (max m n + j) ≠ 0) ⟨0, fun z hz => hz.1.le⟩ ⟨j, hj, hBj⟩
    have hjle := hj₀min j ⟨hj, hBj⟩
    have hj₀l : j₀ ≤ l - 1 := by
      obtain ⟨j₁, h1, h2, h3⟩ := hextra
      have := hj₀min j₁ ⟨h1, h3⟩
      omega
    by_contra hc
    have hsum : max m n + j₀ ≤ N := by omega
    have haH : a (max m n + j₀) = 0 := ha.apply_of_le (by omega)
    have hbH : b (max m n + j₀) = 0 := hb.apply_of_le (by omega)
    have hpq := hdvd q hq
    have hpq' : p ≤ q := Int.le_of_dvd hq0 hpq
    have hperp : ∀ x y : ℤ, p ∣ x - y → B x = B y := fun x y h => hmod x y (hlp.trans h)
    have hr : 0 < min m n - q - j₀ ∧ a q * b (min m n - q - j₀) +
        a (min m n - q - j₀) * b q = 0 ∨ min m n - q - j₀ ≤ 0 := by
      rcases le_or_gt (min m n - q - j₀) 0 with h | h
      · exact Or.inr h
      refine Or.inl ⟨h, ?_⟩
      have := hE (max m n + j₀) q (min m n - q - j₀) (by omega) hsum hq0.le (by omega) h.le
        (by omega) (by omega)
      rw [haH, hbH] at this
      linear_combination this
    rcases le_or_gt m n with hmn | hnm
    · rw [max_eq_right hmn] at hBj₀ haH hbH
      rw [min_eq_left hmn] at hr
      have hrpos : 0 < m - q - j₀ := by omega
      obtain ⟨-, he⟩ := hr.resolve_right (by omega)
      have hpr : ¬p ∣ m - q - j₀ := fun c => by
        have h1 := (hpm.sub hpq).sub c
        rw [sub_sub_cancel] at h1
        have := Int.le_of_dvd hj₀ h1
        omega
      have har : a (m - q - j₀) = 0 := by_contra fun c => hpr (hdvd _ c)
      rw [har, zero_mul, add_zero] at he
      have hbr := (mul_eq_zero.1 he).resolve_left hq
      rw [hP.eq_B _ hrpos (by omega) hpr, hperp (m - q - j₀) (-j₀) (by
        rw [show m - q - j₀ - -j₀ = m - q by ring]; exact hpm.sub hpq)] at hbr
      have h1 := hodd (-j₀)
      rw [sub_neg_eq_add, hbr, neg_zero] at h1
      exact hBj₀ h1
    · rw [max_eq_left hnm.le] at hBj₀ haH hbH
      rw [min_eq_right hnm.le] at hr
      obtain ⟨hzero, hbA⟩ := hP.blank hnm
      have hpn : ¬p ∣ n := fun c => by
        have := (hP.dvd_case c).1
        omega
      have hBmt : B (m + t) ≠ 0 := by
        rw [hperp (m + t) t (by rw [add_sub_cancel_right]; exact hpm)]
        exact hBt0
      have hjt := hj₀min t ⟨ht0, by rwa [max_eq_left hnm.le]⟩
      have hqt := (hbA q hq).2
      have hrpos : 0 < n - q - j₀ := by omega
      obtain ⟨-, he⟩ := hr.resolve_right (by omega)
      rw [(hbA q hq).1, mul_zero, add_zero] at he
      have hbr := (mul_eq_zero.1 he).resolve_left hq
      rw [hP.eq_B_of_not_dvd hpn _ hrpos (by omega), hperp (n - q - j₀) (n - j₀) (by
        rw [show n - q - j₀ - (n - j₀) = -q by ring]; exact hpq.neg_right), hodd,
        neg_eq_zero] at hbr
      refine hBj₀ ?_
      rwa [hperp (m + j₀) j₀ (by rw [add_sub_cancel_right]; exact hpm)]

/-- The hypotheses of `lowest_profile` are satisfiable: `p = 2`, `m = 6`, `q = 2`, `n = 7`,
`t = q₀ = 1`, `N = 7`. -/
theorem lowest_nonvacuous :
    ∃ a b : ℤ → ℚ, SkewList a 6 ∧ SkewList b 7 ∧ LowestEq a b 7 (6 + 7) ∧ a 2 ≠ 0 ∧ b 1 ≠ 0 := by
  refine ⟨fun i => if i = 2 then 1 else if i = 4 then -1 else 0,
    fun i => if 0 < i ∧ i < 7 then (if 2 ∣ i then 1 else -1) else 0,
    ⟨fun i hi => ?_, fun i hi => ?_, fun i => ?_⟩, ⟨fun i hi => ?_, fun i hi => ?_, fun i => ?_⟩,
    ?_, by norm_num, by norm_num⟩
  · split_ifs at hi <;> first | omega | exact absurd rfl hi
  · split_ifs at hi <;> first | omega | exact absurd rfl hi
  · split_ifs <;> first | omega | norm_num
  · split_ifs at hi <;> first | omega | exact absurd rfl hi
  · split_ifs at hi <;> first | omega | exact absurd rfl hi
  · split_ifs <;> first | omega | norm_num
  · intro i j k hi hiN hj hjN hk hkN hs
    interval_cases i <;> interval_cases j <;> interval_cases k <;> first | omega | norm_num

end SkewExistenceAyb
