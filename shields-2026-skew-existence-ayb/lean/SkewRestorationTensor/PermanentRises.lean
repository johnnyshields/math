/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PermanentRises.lean (cited tensor)
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Tactic

/-!
# Permanent rises of a periodic walk

A bilateral integer walk with steps in `{-1, 0, 1}` and positive periodic drift has a last
crossing of each level.  These are the permanent rises used in `lem:starts`.
-/

namespace SkewRestorationTensor

/-- A bounded-step bilateral walk with positive drift over a positive integer period. -/
structure DriftWalk (f : ℤ → ℤ) (c R : ℤ) : Prop where
  /-- The period is positive. -/
  period_pos : 0 < c
  /-- The drift is positive. -/
  drift_pos : 0 < R
  /-- Every step is at least minus one and at most one. -/
  step : ∀ t, -1 ≤ f (t + 1) - f t ∧ f (t + 1) - f t ≤ 1
  /-- Translation by one period adds the drift. -/
  periodic : ∀ t, f (t + c) = f t + R

/-- Translation by any signed number of periods adds the corresponding drift. -/
theorem DriftWalk.periodic_mul {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R)
    (q z : ℤ) : f (z + q * c) = f z + q * R := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have he := h.periodic (z + (n : ℤ) * c)
    rw [ih] at he
    have heq : z + ((n : ℤ) + 1) * c = z + (n : ℤ) * c + c := by ring
    rw [heq, he]
    ring
  | pred n ih =>
    have he := h.periodic (z + (-(n : ℤ) - 1) * c)
    have hn : z + (-(n : ℤ) - 1) * c + c = z + -(n : ℤ) * c := by ring
    rw [hn, ih] at he
    linarith

/-- A finite prefix gives uniform affine floor and ceiling bounds for the bilateral walk. -/
theorem DriftWalk.affine_envelope {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R) :
    ∃ lo hi : ℤ, ∀ z : ℤ,
      lo + (z / c) * R ≤ f z ∧ f z ≤ hi + (z / c) * R := by
  classical
  let S : Finset ℤ := (Finset.Ico 0 c).image f
  have hne : S.Nonempty := by
    refine ⟨f 0, Finset.mem_image.mpr ⟨0, ?_, rfl⟩⟩
    simp [h.period_pos]
  refine ⟨S.min' hne, S.max' hne, ?_⟩
  intro z
  have hr0 : 0 ≤ z % c := Int.emod_nonneg z (ne_of_gt h.period_pos)
  have hrc : z % c < c := Int.emod_lt_of_pos z h.period_pos
  have hmem : f (z % c) ∈ S :=
    Finset.mem_image.mpr ⟨z % c, Finset.mem_Ico.mpr ⟨hr0, hrc⟩, rfl⟩
  have hlo := S.min'_le (f (z % c)) hmem
  have hhi := S.le_max' (f (z % c)) hmem
  have htrans := h.periodic_mul (z / c) (z % c)
  have hz : z % c + z / c * c = z := by
    have := Int.emod_add_mul_ediv z c
    nlinarith
  rw [hz] at htrans
  constructor <;> linarith

/-- Every level has a last position at or below it. -/
theorem DriftWalk.exists_last_below {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R)
    (y : ℤ) : ∃ t, f t ≤ y ∧ ∀ s, t < s → y < f s := by
  obtain ⟨lo, _, henv⟩ := h.affine_envelope
  have hbound : ∃ b : ℤ, ∀ z : ℤ, f z ≤ y → z ≤ b := by
    refine ⟨(|y - lo| + 2) * c, ?_⟩
    intro z hz
    have hlo := (henv z).1
    have hq : z / c ≤ |y - lo| + 1 := by
      by_cases hnonpos : z / c ≤ 0
      · have := abs_nonneg (y - lo)
        omega
      · have hqpos : 0 ≤ z / c := by omega
        have hprod := mul_nonneg hqpos (show 0 ≤ R - 1 by have := h.drift_pos; omega)
        have habs := le_abs_self (y - lo)
        nlinarith
    have hr0 := Int.emod_nonneg z (ne_of_gt h.period_pos)
    have hrc := Int.emod_lt_of_pos z h.period_pos
    have heq := Int.emod_add_mul_ediv z c
    have hprod := mul_nonneg (sub_nonneg.mpr hq) (le_of_lt h.period_pos)
    nlinarith
  have hinh : ∃ z : ℤ, f z ≤ y := by
    let q : ℤ := -(|f 0 - y| + 1)
    have hq : q ≤ 0 := by dsimp [q]; have := abs_nonneg (f 0 - y); omega
    have htrans := h.periodic_mul q 0
    simp only [zero_add] at htrans
    refine ⟨q * c, ?_⟩
    have hprod := mul_nonneg (neg_nonneg.mpr hq) (show 0 ≤ R - 1 by
      have := h.drift_pos
      omega)
    have habs := le_abs_self (f 0 - y)
    dsimp [q] at *
    nlinarith
  obtain ⟨t, ht, hmax⟩ := Int.exists_greatest_of_bdd hbound hinh
  exact ⟨t, ht, fun s hs => by have := hmax s; omega⟩

/-- The last crossing of level `y` is a rise and all subsequent values stay above `y`. -/
def LastRise (f : ℤ → ℤ) (y t : ℤ) : Prop :=
  f t = y ∧ f (t + 1) = y + 1 ∧ ∀ s, t < s → y < f s

/-- Every level has a unique permanent rise. -/
theorem DriftWalk.existsUnique_lastRise {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R)
    (y : ℤ) : ∃! t, LastRise f y t := by
  obtain ⟨t, ht, hafter⟩ := h.exists_last_below y
  have hstep := (h.step t).2
  have hnext := hafter (t + 1) (by omega)
  have hty : f t = y := by omega
  have hnexty : f (t + 1) = y + 1 := by omega
  refine ⟨t, ⟨hty, hnexty, hafter⟩, ?_⟩
  intro u hu
  rcases hu with ⟨hu, _, hafterU⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hut | htu
  · have := hafterU t hut
    omega
  · have := hafter u htu
    omega

/-- The unique last rise of a given integer level. -/
noncomputable def DriftWalk.riseAt {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R) (y : ℤ) : ℤ :=
  Classical.choose (h.existsUnique_lastRise y).exists

/-- The chosen position is the actual last rise. -/
theorem DriftWalk.riseAt_spec {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R) (y : ℤ) :
    LastRise f y (h.riseAt y) :=
  Classical.choose_spec (h.existsUnique_lastRise y).exists

/-- Any actual last rise is the chosen one. -/
theorem DriftWalk.riseAt_eq {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R)
    {y t : ℤ} (ht : LastRise f y t) : h.riseAt y = t :=
  (h.existsUnique_lastRise y).unique (h.riseAt_spec y) ht

/-- A signed period shift carries a last rise to the corresponding shifted level. -/
theorem DriftWalk.lastRise_add_periods {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R)
    {y t : ℤ} (ht : LastRise f y t) (q : ℤ) :
    LastRise f (y + q * R) (t + q * c) := by
  obtain ⟨hty, hnext, hafter⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · rw [h.periodic_mul, hty]
  · have he : t + q * c + 1 = (t + 1) + q * c := by ring
    rw [he, h.periodic_mul, hnext]
    ring
  · intro s hs
    have hgt := hafter (s - q * c) (by omega)
    have he := h.periodic_mul q (s - q * c)
    have heq : s - q * c + q * c = s := by ring
    rw [heq] at he
    omega

/-- The last-rise map is equivariant under all signed period shifts. -/
theorem DriftWalk.riseAt_add_periods {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R)
    (y q : ℤ) : h.riseAt (y + q * R) = h.riseAt y + q * c :=
  h.riseAt_eq (h.lastRise_add_periods (h.riseAt_spec y) q)

/-- The permanent rises in the half-open interval of one period. -/
noncomputable def permanentRises (f : ℤ → ℤ) (c : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Ico 0 c).filter fun t => LastRise f (f t) t

/-- Exactly one permanent rise occurs per unit of drift in every period. -/
theorem DriftWalk.card_permanentRises {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R) :
    (permanentRises f c).card = R.toNat := by
  classical
  have hcard :
      (permanentRises f c).card = (Finset.Ico 0 R).card := by
    apply Finset.card_bij (fun t _ => f t % R)
    · intro t ht
      apply Finset.mem_Ico.mpr
      exact ⟨Int.emod_nonneg _ (ne_of_gt h.drift_pos), Int.emod_lt_of_pos _ h.drift_pos⟩
    · intro t ht u hu heq
      have ht' := Finset.mem_filter.mp ht
      have hu' := Finset.mem_filter.mp hu
      have htRange := Finset.mem_Ico.mp ht'.1
      have huRange := Finset.mem_Ico.mp hu'.1
      have hdvd : R ∣ f u - f t := Int.modEq_iff_dvd.mp heq
      obtain ⟨q, hq⟩ := hdvd
      have hlevel : f u = f t + q * R := by nlinarith [hq]
      have hshift := h.lastRise_add_periods ht'.2 q
      rw [← hlevel] at hshift
      have htime : u = t + q * c := (h.existsUnique_lastRise (f u)).unique hu'.2 hshift
      have hmod : (t + q * c) % c = t % c := Int.add_mul_emod_self_right t q c
      rw [← htime, Int.emod_eq_of_lt huRange.1 huRange.2,
        Int.emod_eq_of_lt htRange.1 htRange.2] at hmod
      exact hmod.symm
    · intro y hy
      have hy' := Finset.mem_Ico.mp hy
      let t := h.riseAt y
      let q := -(t / c)
      let r := t % c
      have hr0 : 0 ≤ r := Int.emod_nonneg t (ne_of_gt h.period_pos)
      have hrc : r < c := Int.emod_lt_of_pos t h.period_pos
      have hr : t + q * c = r := by
        dsimp [q, r]
        have := Int.emod_add_mul_ediv t c
        nlinarith
      have hshift := h.lastRise_add_periods (h.riseAt_spec y) q
      change LastRise f (y + q * R) (t + q * c) at hshift
      rw [hr] at hshift
      have hperm : LastRise f (f r) r := by rw [hshift.1]; exact hshift
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr0, hrc⟩, hperm⟩, ?_⟩
      rw [hshift.1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hy'.1 hy'.2]
  rw [hcard, Int.card_Ico]
  simp

/-- A shift of the time origin preserves periodic drift. -/
theorem DriftWalk.shift_time {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R) (a : ℤ) :
    DriftWalk (fun t => f (a + t)) c R where
  period_pos := h.period_pos
  drift_pos := h.drift_pos
  step t := by simpa [add_assoc] using h.step (a + t)
  periodic t := by simpa [add_assoc] using h.periodic (a + t)

/-- A time shift carries a last-rise statement to the corresponding absolute position. -/
theorem lastRise_shift_time (f : ℤ → ℤ) (a y t : ℤ) :
    LastRise (fun z => f (a + z)) y t ↔ LastRise f y (a + t) := by
  constructor
  · rintro ⟨h0, h1, ha⟩
    refine ⟨h0, ?_, ?_⟩
    · simpa [add_assoc] using h1
    · intro s hs
      have ht := ha (s - a) (by omega)
      simpa using ht
  · rintro ⟨h0, h1, ha⟩
    refine ⟨h0, ?_, ?_⟩
    · simpa [add_assoc] using h1
    · intro s hs
      exact ha (a + s) (by omega)

/-- Permanent rises in an arbitrary half-open interval of length `c`. -/
noncomputable def permanentRisesIn (f : ℤ → ℤ) (a c : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Ico a (a + c)).filter fun t => LastRise f (f t) t

/-- Every period interval contains exactly `R` permanent rises. -/
theorem DriftWalk.card_permanentRisesIn {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R)
    (a : ℤ) : (permanentRisesIn f a c).card = R.toNat := by
  classical
  have hcard : (permanentRises (fun t => f (a + t)) c).card =
      (permanentRisesIn f a c).card := by
    apply Finset.card_bij (fun t _ => a + t)
    · intro t ht
      obtain ⟨hinterval, hrise⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht0, htc⟩ := Finset.mem_Ico.mp hinterval
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        (lastRise_shift_time f a (f (a + t)) t).mp hrise⟩
    · intro t _ u _ heq
      omega
    · intro s hs
      obtain ⟨hinterval, hrise⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs0, hsc⟩ := Finset.mem_Ico.mp hinterval
      refine ⟨s - a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩,
        by omega⟩
      have hshift := (lastRise_shift_time f a (f s) (s - a)).mpr (by simpa using hrise)
      simpa using hshift
  rw [← hcard]
  exact (h.shift_time a).card_permanentRises

/-- Positive values on the nonempty period prefix persist throughout the positive half-line. -/
theorem DriftWalk.positive_after_zero {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R)
    (hprefix : ∀ t, 0 < t → t < c → f 0 < f t) :
    ∀ t, 0 < t → f 0 < f t := by
  intro t ht
  have hr0 : 0 ≤ t % c := Int.emod_nonneg t (ne_of_gt h.period_pos)
  have hrc : t % c < c := Int.emod_lt_of_pos t h.period_pos
  have hq0 : 0 ≤ t / c := Int.ediv_nonneg (le_of_lt ht) (le_of_lt h.period_pos)
  have heq := Int.emod_add_mul_ediv t c
  have htrans := h.periodic_mul (t / c) (t % c)
  have harg : t % c + t / c * c = t := by nlinarith [heq]
  rw [harg] at htrans
  by_cases hr : t % c = 0
  · have hq : 0 < t / c := by
      by_contra hnot
      have : t / c = 0 := by omega
      rw [hr, this] at heq
      simp at heq
      omega
    rw [hr] at htrans
    nlinarith [mul_pos hq h.drift_pos]
  · have hbase := hprefix (t % c) (by omega) hrc
    have hprod := mul_nonneg hq0 (le_of_lt h.drift_pos)
    linarith

/-- Under the positive-prefix hypothesis, the rise at the origin is permanent. -/
theorem DriftWalk.lastRise_zero {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R)
    (hprefix : ∀ t, 0 < t → t < c → f 0 < f t) :
    LastRise f (f 0) 0 := by
  have hafter := h.positive_after_zero hprefix
  have hnext := hafter 1 (by omega)
  have hstep := (h.step 0).2
  simp only [zero_add] at hstep
  refine ⟨rfl, ?_, ?_⟩
  · simpa using (show f 1 = f 0 + 1 by omega)
  · intro t ht
    exact hafter t ht

/-- The initial rise occurs among the representatives of one period. -/
theorem DriftWalk.zero_mem_permanentRises {f : ℤ → ℤ} {c R : ℤ} (h : DriftWalk f c R)
    (hprefix : ∀ t, 0 < t → t < c → f 0 < f t) :
    0 ∈ permanentRises f c := by
  classical
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_Ico.mpr ⟨le_rfl, h.period_pos⟩, h.lastRise_zero hprefix⟩

end SkewRestorationTensor
