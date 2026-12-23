/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.PeriodWords.Cycle

/-!
# Closed residue windows with missing contacts

The edge tests in `a26wide:cycles` use actual positions in the closed
interval. A missing contact edge and a deleted lower port are different:
only the latter removes a vertex from the native cycle.
-/

namespace SkewRestorationBash

open SkewGluing

/-- A residue has a noncontact representative in the actual closed window. -/
def HasClosedRepresentative (J : Finset ℤ) (w q a : ℤ) : Prop :=
  ∃ x : ℤ, 0 ≤ x ∧ x ≤ w ∧ x % q = a ∧ x ∉ J

private def closedRepresentatives (q a : ℤ) (r : ℕ) : Finset ℤ :=
  (Finset.range r).image fun j : ℕ => a + (j : ℤ) * q

private theorem card_closedRepresentatives {q a : ℤ} (hq : 0 < q) (r : ℕ) :
    (closedRepresentatives q a r).card = r := by
  unfold closedRepresentatives
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro i j hij
  have he := add_left_cancel hij
  exact_mod_cast (mul_right_cancel₀ hq.ne' he)

private theorem closedRepresentatives_subset_contacts {w q a : ℤ} {r : ℕ} {J : Finset ℤ}
    (hq : 0 < q) (hw : (r : ℤ) * q - 1 ≤ w) (ha : 0 ≤ a ∧ a < q)
    (hmiss : ¬ HasClosedRepresentative J w q a) : closedRepresentatives q a r ⊆ J := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have hjr : (j : ℤ) + 1 ≤ r := by
    exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  have hle := mul_le_mul_of_nonneg_right hjr hq.le
  rw [add_mul, one_mul] at hle
  have hnonneg : 0 ≤ a + (j : ℤ) * q :=
    add_nonneg ha.1 (mul_nonneg (Int.natCast_nonneg j) hq.le)
  have hmod : (a + (j : ℤ) * q) % q = a := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt ha.1 ha.2]
  by_contra hjJ
  exact hmiss ⟨_, hnonneg, by omega, hmod, hjJ⟩

/-- With `r` representatives and at most `r` contacts, at most one residue
can lose every representative (`a26wide:cycles`, weak bound). -/
theorem closed_representative_unique_missing {w q a b : ℤ} {r : ℕ} {J : Finset ℤ}
    (hq : 0 < q) (hr : 0 < r) (hJ : J.card ≤ r) (hw : (r : ℤ) * q - 1 ≤ w)
    (ha : 0 ≤ a ∧ a < q) (hb : 0 ≤ b ∧ b < q)
    (hmissA : ¬ HasClosedRepresentative J w q a) (hmissB : ¬ HasClosedRepresentative J w q b) :
    a = b := by
  have hA := closedRepresentatives_subset_contacts hq hw ha hmissA
  have hB := closedRepresentatives_subset_contacts hq hw hb hmissB
  have hBe : closedRepresentatives q b r = J :=
    Finset.eq_of_subset_of_card_le hB (by rwa [card_closedRepresentatives hq])
  have haA : a ∈ closedRepresentatives q a r := by
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr, by simp⟩
  have haB : a ∈ closedRepresentatives q b r := hBe.symm ▸ hA haA
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp haB
  have hmod := congrArg (fun x : ℤ => x % q) he
  simpa only [Int.add_mul_emod_self_right, Int.emod_eq_of_lt ha.1 ha.2,
    Int.emod_eq_of_lt hb.1 hb.2] using hmod.symm

/-- With `r+1` representatives and at most `r` contacts, every residue has
an actual representative (`a26wide:cycles`, strong bound). The case `r=0`
is the contact-free bound. -/
theorem closed_representative_of_strong_bound {w q a : ℤ} {r : ℕ} {J : Finset ℤ}
    (hq : 0 < q) (hJ : J.card ≤ r) (hw : ((r : ℤ) + 1) * q - 1 ≤ w)
    (ha : 0 ≤ a ∧ a < q) : HasClosedRepresentative J w q a := by
  by_contra hmiss
  have h := Finset.card_le_card
    (closedRepresentatives_subset_contacts (r := r + 1) hq (by exact_mod_cast hw) ha hmiss)
  rw [card_closedRepresentatives hq] at h
  omega

section Cycles

variable {α : Type*}

private theorem residue_successor (a n p q : ℤ) :
    (p + (a + n * p) % q) % q = (a + (n + 1) * p) % q := by
  apply PeriodWords.emod_eq_of_dvd_sub
  rw [show p + (a + n * p) % q - (a + (n + 1) * p) =
    (a + n * p) % q - (a + n * p) by ring]
  exact dvd_sub_comm.mp ⟨(a + n * p) / q, by
    have := Int.mul_ediv_add_emod (a + n * p) q
    omega⟩

private theorem residue_successor_class (p q z : ℤ) :
    ((p + z) % q) % (Int.gcd p q : ℤ) = z % (Int.gcd p q : ℤ) := by
  rw [Int.emod_emod_of_dvd _ (Int.gcd_dvd_right p q)]
  apply PeriodWords.emod_eq_of_dvd_sub
  simpa using (Int.gcd_dvd_left p q : (Int.gcd p q : ℤ) ∣ p)

/-- Deleting one vertex from an addition-by-`p` cycle leaves one path on
its other vertices. The proof walks the orbit from the successor of the port. -/
theorem native_cycle_const_off_vertex (f : ℤ → α) {p q a : ℤ} (hq : 0 < q)
    (ha : 0 ≤ a ∧ a < q)
    (hedge : ∀ z, 0 ≤ z → z < q → z % (Int.gcd p q : ℤ) = a % (Int.gcd p q : ℤ) →
      z ≠ a → (p + z) % q ≠ a → f z = f ((p + z) % q)) :
    ∀ x, 0 ≤ x → x < q → x % (Int.gcd p q : ℤ) = a % (Int.gcd p q : ℤ) →
      x ≠ a → f ((p + a) % q) = f x := by
  let g : ℕ := Int.gcd p q
  let k : ℕ := q.toNat / g
  have hgZ : (0 : ℤ) < g := by exact_mod_cast Int.gcd_pos_of_ne_zero_right p hq.ne'
  have hqg : (g : ℤ) ∣ q := Int.gcd_dvd_right p q
  have hpg : (g : ℤ) ∣ p := Int.gcd_dvd_left p q
  have hqgNat : g ∣ q.toNat := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg hq.le]
    exact hqg
  have hqEq : q = (g : ℤ) * k := by
    have he : g * k = q.toNat := Nat.mul_div_cancel' hqgNat
    exact (Int.toNat_of_nonneg hq.le).symm.trans (by exact_mod_cast he.symm)
  have hkZ : 0 < (k : ℤ) := by
    by_contra! h
    have hk₀ : (k : ℤ) = 0 := le_antisymm h (Int.natCast_nonneg _)
    rw [hqEq, hk₀, mul_zero] at hq
    exact (lt_irrefl _ hq)
  have hg : (g : ℤ) = p * Int.gcdA p q + q * Int.gcdB p q := Int.gcd_eq_gcd_ab p q
  let R (j : ℤ) := (a + j * p) % q
  have hRclass (j : ℤ) : R j % (g : ℤ) = a % (g : ℤ) := by
    change ((a + j * p) % q) % (g : ℤ) = _
    rw [Int.emod_emod_of_dvd _ hqg]
    apply PeriodWords.emod_eq_of_dvd_sub
    rw [show a + j * p - a = p * j by ring]
    exact dvd_mul_of_dvd_left hpg _
  have hR₀ : R 0 = a := by simp [R, Int.emod_eq_of_lt ha.1 ha.2]
  have hRperiod (j t : ℤ) : R (j + (k : ℤ) * t) = R j := by
    apply PeriodWords.emod_eq_of_dvd_sub
    obtain ⟨c, hc⟩ := hpg
    refine ⟨t * c, ?_⟩
    rw [hqEq, hc]
    ring
  have haway (j : ℕ) (hj : 1 ≤ j) (hjk : j < k) : R j ≠ a := by
    intro he
    have hz : q ∣ (j : ℤ) * p := by
      have hm := PeriodWords.dvd_sub_of_emod_eq
        (he.trans (Int.emod_eq_of_lt ha.1 ha.2).symm)
      rwa [show a + (j : ℤ) * p - a = (j : ℤ) * p by ring] at hm
    have hzg : q ∣ (g : ℤ) * (j : ℤ) := by
      rw [hg, add_mul]
      refine dvd_add ?_ ?_
      · rw [show p * Int.gcdA p q * (j : ℤ) = (j : ℤ) * p * Int.gcdA p q by ring]
        exact dvd_mul_of_dvd_left hz _
      · rw [mul_assoc]
        exact dvd_mul_right _ _
    rw [hqEq] at hzg
    have hkj : (k : ℤ) ∣ (j : ℤ) := (mul_dvd_mul_iff_left hgZ.ne').mp hzg
    have := Int.le_of_dvd (show (0 : ℤ) < j by omega) hkj
    omega
  have hpath : ∀ j : ℕ, 1 ≤ j → j < k → f (R 1) = f (R j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rfl
    | succ j hj ih =>
      intro hjk
      have hv := hedge (R j) (Int.emod_nonneg _ hq.ne') (Int.emod_lt_of_pos _ hq)
        (hRclass j) (haway j hj (by omega))
      have he : (p + R j) % q = R (j + 1 : ℕ) := by
        simpa only [R, Nat.cast_succ] using residue_successor a (j : ℤ) p q
      rw [he] at hv
      exact (ih (by omega)).trans (hv (haway (j + 1) (by omega) hjk))
  intro x hx₀ hx₁ hxa hne
  obtain ⟨t, ht⟩ : (g : ℤ) ∣ x - a := PeriodWords.dvd_sub_of_emod_eq hxa
  let m := Int.gcdA p q * t
  have hRm : R m = x := by
    rw [← Int.emod_eq_of_lt hx₀ hx₁]
    apply PeriodWords.emod_eq_of_dvd_sub
    refine ⟨-(Int.gcdB p q * t), ?_⟩
    have he : x = a + (g : ℤ) * t := by omega
    change a + Int.gcdA p q * t * p - x = _
    rw [he, hg]
    ring
  let j := (m % (k : ℤ)).toNat
  have hj : (j : ℤ) = m % (k : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hkZ.ne')
  have hm : m = (j : ℤ) + (k : ℤ) * (m / (k : ℤ)) := by
    rw [hj, Int.emod_add_mul_ediv]
  have hRj : R (j : ℤ) = x := by
    rw [← hRperiod j (m / (k : ℤ)), ← hm]
    exact hRm
  have hj₀ : 1 ≤ j := by
    by_contra! h
    have hz : j = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
    rw [hz, Nat.cast_zero, hR₀] at hRj
    exact hne hRj.symm
  have hjk : j < k := by
    have he := Int.emod_lt_of_pos m hkZ
    rw [← hj] at he
    exact_mod_cast he
  have hfirst : R 1 = (p + a) % q := by simp only [R, one_mul, add_comm]
  simpa only [hfirst, hRj] using hpath j hj₀ hjk

/-- Deleting only the edge out of `a` retains its incoming edge; the entire
native cycle, now a path, still has one common value. -/
theorem native_cycle_const_off_edge (f : ℤ → α) {p q a x y : ℤ} (hq : 0 < q)
    (ha : 0 ≤ a ∧ a < q) (hx : 0 ≤ x ∧ x < q) (hy : 0 ≤ y ∧ y < q)
    (hxa : x % (Int.gcd p q : ℤ) = a % (Int.gcd p q : ℤ))
    (hya : y % (Int.gcd p q : ℤ) = a % (Int.gcd p q : ℤ))
    (hedge : ∀ z, 0 ≤ z → z < q → z % (Int.gcd p q : ℤ) = a % (Int.gcd p q : ℤ) →
      z ≠ a → f z = f ((p + z) % q)) : f x = f y := by
  have hpath := native_cycle_const_off_vertex f hq ha (fun z hz₀ hz₁ hc hn _ =>
    hedge z hz₀ hz₁ hc hn)
  by_cases hdiv : q ∣ p
  · have hga : (Int.gcd p q : ℤ) = q := by
      apply le_antisymm (Int.le_of_dvd hq (Int.gcd_dvd_right p q))
      have hg : q ∣ (Int.gcd p q : ℤ) := by
        rw [Int.gcd_eq_gcd_ab]
        exact dvd_add (dvd_mul_of_dvd_left hdiv _) (dvd_mul_right _ _)
      exact Int.le_of_dvd (by exact_mod_cast Int.gcd_pos_of_ne_zero_right p hq.ne') hg
    rw [hga, Int.emod_eq_of_lt hx.1 hx.2, Int.emod_eq_of_lt ha.1 ha.2] at hxa
    rw [hga, Int.emod_eq_of_lt hy.1 hy.2, Int.emod_eq_of_lt ha.1 ha.2] at hya
    rw [hxa, hya]
  let b := (a - p) % q
  have hb₀ : 0 ≤ b := Int.emod_nonneg _ hq.ne'
  have hb₁ : b < q := Int.emod_lt_of_pos _ hq
  have hb : (p + b) % q = a := by
    rw [← Int.emod_eq_of_lt ha.1 ha.2]
    apply PeriodWords.emod_eq_of_dvd_sub
    refine ⟨-((a - p) / q), ?_⟩
    change p + (a - p) % q - a = _
    rw [mul_neg]
    have := Int.mul_ediv_add_emod (a - p) q
    omega
  have hba : b % (Int.gcd p q : ℤ) = a % (Int.gcd p q : ℤ) := by
    rw [← residue_successor_class p q b, hb]
  have hne : b ≠ a := by
    intro he
    apply hdiv
    have hmod : (p + a) % q = a % q :=
      (congrArg (fun z : ℤ => (p + z) % q) he.symm).trans
        (hb.trans (Int.emod_eq_of_lt ha.1 ha.2).symm)
    simpa using PeriodWords.dvd_sub_of_emod_eq hmod
  have hstart : f ((p + a) % q) = f a := (hpath b hb₀ hb₁ hba hne).trans (by
    simpa only [hb] using hedge b hb₀ hb₁ hba hne)
  have hall (z : ℤ) (hz : 0 ≤ z ∧ z < q)
      (hza : z % (Int.gcd p q : ℤ) = a % (Int.gcd p q : ℤ)) : f ((p + a) % q) = f z := by
    by_cases he : z = a
    · simpa only [he] using hstart
    · exact hpath z hz.1 hz.2 hza he
  exact (hall x hx hxa).symm.trans (hall y hy hya)

private theorem native_edge_of_closed_representative (full native : ℤ → α)
    {p q w a : ℤ} {H J : Finset ℤ} (ha : HasClosedRepresentative J w q a)
    (hH₀ : a ∉ H) (hH₁ : (p + a) % q ∉ H)
    (hcopy : ∀ z, 0 ≤ z → z ≤ p + w → z % q ∉ H → full z = native (z % q))
    (hcompare : ∀ z, 0 ≤ z → z ≤ w → z ∉ J → full (p + z) = full z)
    (hp : 0 ≤ p) : native a = native ((p + a) % q) := by
  obtain ⟨z, hz₀, hz₁, hza, hzJ⟩ := ha
  have hr : (p + z) % q = (p + a) % q := by
    apply PeriodWords.emod_eq_of_dvd_sub
    rw [show p + z - (p + a) = z - a by ring]
    exact PeriodWords.dvd_sub_of_emod_eq
      ((Int.emod_emod z q).symm.trans (congrArg (fun n : ℤ => n % q) hza))
  have hl := hcopy z hz₀ (by omega) (by rwa [hza])
  have hh := hcopy (p + z) (by omega) (by omega) (by rwa [hr])
  rw [hza] at hl
  rw [hr] at hh
  exact hl.symm.trans ((hcompare z hz₀ hz₁ hzJ).symm.trans hh)

/-- The weak bound gives one native value throughout any gcd class disjoint
from all projected lower ports (`a26wide:cycles`). -/
theorem closed_window_native_const_weak (full native : ℤ → α) {p q w x y : ℤ}
    {H J : Finset ℤ} {r : ℕ} (hp : 0 ≤ p) (hq : 0 < q) (hr : 0 < r)
    (hw : (r : ℤ) * q - 1 ≤ w) (hJ : J.card ≤ r)
    (hx : 0 ≤ x ∧ x < q) (hy : 0 ≤ y ∧ y < q)
    (hxy : x % (Int.gcd p q : ℤ) = y % (Int.gcd p q : ℤ))
    (hH : ∀ z ∈ H, z % (Int.gcd p q : ℤ) ≠ x % (Int.gcd p q : ℤ))
    (hcopy : ∀ z, 0 ≤ z → z ≤ p + w → z % q ∉ H → full z = native (z % q))
    (hcompare : ∀ z, 0 ≤ z → z ≤ w → z ∉ J → full (p + z) = full z) :
    native x = native y := by
  classical
  obtain ⟨a, ha, hax, hva⟩ : ∃ a, (0 ≤ a ∧ a < q) ∧
      a % (Int.gcd p q : ℤ) = x % (Int.gcd p q : ℤ) ∧
      ∀ z, 0 ≤ z → z < q → z % (Int.gcd p q : ℤ) = a % (Int.gcd p q : ℤ) →
        z ≠ a → HasClosedRepresentative J w q z := by
    by_cases he : ∃ a, (0 ≤ a ∧ a < q) ∧ a % (Int.gcd p q : ℤ) = x % (Int.gcd p q : ℤ) ∧
        ¬ HasClosedRepresentative J w q a
    · obtain ⟨a, ha, hax, hm⟩ := he
      refine ⟨a, ha, hax, fun z hz₀ hz₁ _ hne => ?_⟩
      by_contra hz
      exact hne (closed_representative_unique_missing hq hr hJ hw ⟨hz₀, hz₁⟩ ha hz hm)
    · exact ⟨x, hx, rfl, fun z hz₀ hz₁ hzx _ => by
        by_contra hz
        exact he ⟨z, ⟨hz₀, hz₁⟩, hzx, hz⟩⟩
  apply native_cycle_const_off_edge native hq ha hx hy hax.symm (hxy.symm.trans hax.symm)
  intro z hz₀ hz₁ hza hne
  apply native_edge_of_closed_representative full native (hva z hz₀ hz₁ hza hne)
    (fun hz => hH z hz (hza.trans hax)) _ hcopy hcompare hp
  intro hh
  exact hH _ hh ((residue_successor_class p q z).trans (hza.trans hax))

/-- The strong bound gives every native edge whose endpoints are not lower
ports, including `r=0` for a contact-free upper word (`a26wide:cycles`). -/
theorem closed_window_native_edge_strong (full native : ℤ → α) {p q w z : ℤ}
    {H J : Finset ℤ} {r : ℕ} (hp : 0 ≤ p) (hq : 0 < q)
    (hw : ((r : ℤ) + 1) * q - 1 ≤ w) (hJ : J.card ≤ r)
    (hz : 0 ≤ z ∧ z < q) (hH₀ : z ∉ H) (hH₁ : (p + z) % q ∉ H)
    (hcopy : ∀ x, 0 ≤ x → x ≤ p + w → x % q ∉ H → full x = native (x % q))
    (hcompare : ∀ x, 0 ≤ x → x ≤ w → x ∉ J → full (p + x) = full x) :
    native z = native ((p + z) % q) :=
  native_edge_of_closed_representative full native
    (closed_representative_of_strong_bound hq hJ hw hz) hH₀ hH₁ hcopy hcompare hp

/-- All retained edges connect the nonports in a class containing at most
one port. This is the path conclusion of the strong cycle bound. -/
theorem native_cycle_const_off_at_most_one_port (f : ℤ → α) {p q x y : ℤ} {H : Finset ℤ}
    (hq : 0 < q) (hx : 0 ≤ x ∧ x < q) (hy : 0 ≤ y ∧ y < q)
    (hxy : x % (Int.gcd p q : ℤ) = y % (Int.gcd p q : ℤ)) (hxH : x ∉ H) (hyH : y ∉ H)
    (hH : ∀ a b, (0 ≤ a ∧ a < q) → (0 ≤ b ∧ b < q) → a ∈ H → b ∈ H →
      a % (Int.gcd p q : ℤ) = x % (Int.gcd p q : ℤ) →
      b % (Int.gcd p q : ℤ) = x % (Int.gcd p q : ℤ) → a = b)
    (hedge : ∀ z, 0 ≤ z → z < q → z ∉ H → (p + z) % q ∉ H → f z = f ((p + z) % q)) :
    f x = f y := by
  classical
  by_cases he : ∃ a ∈ H, (0 ≤ a ∧ a < q) ∧
    a % (Int.gcd p q : ℤ) = x % (Int.gcd p q : ℤ)
  · obtain ⟨a, haH, ha, hax⟩ := he
    have hpath := native_cycle_const_off_vertex f hq ha (fun z hz₀ hz₁ hza hz hnext => by
      refine hedge z hz₀ hz₁ (fun hh => hz (hH z a ⟨hz₀, hz₁⟩ ha hh haH (hza.trans hax) hax)) ?_
      intro hh
      exact hnext (hH _ a ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩ ha hh haH
        ((residue_successor_class p q z).trans (hza.trans hax)) hax))
    exact (hpath x hx.1 hx.2 hax.symm (fun hh => hxH (hh ▸ haH))).symm.trans
      (hpath y hy.1 hy.2 (hxy.symm.trans hax.symm) (fun hh => hyH (hh ▸ haH)))
  · apply native_cycle_const_off_edge f hq hx hx hy rfl hxy.symm
    intro z hz₀ hz₁ hzx _
    refine hedge z hz₀ hz₁ (fun hh => he ⟨z, hh, ⟨hz₀, hz₁⟩, hzx⟩) ?_
    intro hh
    exact he ⟨_, hh, ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩,
      (residue_successor_class p q z).trans hzx⟩

end Cycles

end SkewRestorationBash
