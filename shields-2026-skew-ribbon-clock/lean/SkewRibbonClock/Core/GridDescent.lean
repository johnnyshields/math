/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.Core.FirstPeriod
import SkewRibbonClock.Core.RepetitionPeriod

/-!
# Descending gcds of supported shifts

Formalizes the cyclic period argument and the truncated test in `sec:generic-orders` of
`shields-2026-skew-ribbon-clock.tex` (`prop:generic-orders`).  The support `S` is abstract:
`grid_descent` takes the fitting comparisons and the implication from a common period to
support divisibility as hypotheses.  It does not require a profile or a nonunit gcd.
-/

namespace SkewRibbonClock

/-- The support through `N - d`, including the endpoint, lies on the grid of spacing `d`. -/
def GridStable (N : ℕ) (S : Finset ℕ) (d : ℕ) : Prop :=
  ∀ i ∈ S, i ≤ N - d → d ∣ i

/-- Starting at `p`, adjoin all supported shifts strictly below the current cutoff. -/
def gridSeq (N : ℕ) (S : Finset ℕ) (p : ℕ) : ℕ → ℕ
  | 0 => p
  | r + 1 =>
    let q := gridSeq N S p r
    q.gcd ((S.filter (· < N - q)).gcd id)

variable {N p d e q : ℕ} {S F H : Finset ℕ}

theorem gridSeq_dvd (N : ℕ) (S : Finset ℕ) (p r : ℕ) : gridSeq N S p r ∣ p := by
  induction r with
  | zero => exact dvd_rfl
  | succ r ih => exact (Nat.gcd_dvd_left _ _).trans ih

/-- A divisor of the starting value that passes its own truncated test survives every step. -/
theorem GridStable.dvd_gridSeq (he : GridStable N S e) (hep : e ∣ p) (hp : 0 < p) (r : ℕ) :
    e ∣ gridSeq N S p r := by
  induction r with
  | zero => exact hep
  | succ r ih =>
    have hq := Nat.pos_of_dvd_of_pos (gridSeq_dvd N S p r) hp
    have hle := Nat.le_of_dvd hq ih
    refine Nat.dvd_gcd ih (Finset.dvd_gcd fun i hi => ?_)
    obtain ⟨hiS, hlt⟩ := Finset.mem_filter.mp hi
    exact he i hiS (by omega)

/-- The least value attained is a fixed point. The excluded endpoint is a multiple too. -/
theorem gridSeq_stabilizes (S : Finset ℕ) (hN : 0 < N) (hpN : p ∣ N) :
    ∃ r, gridSeq N S p (r + 1) = gridSeq N S p r ∧ GridStable N S (gridSeq N S p r) := by
  classical
  have hex : ∃ q, ∃ r, gridSeq N S p r = q := ⟨_, 0, rfl⟩
  obtain ⟨r, hr⟩ := Nat.find_spec hex
  have hqN := (gridSeq_dvd N S p r).trans hpN
  have hfix : gridSeq N S p (r + 1) = gridSeq N S p r := by
    refine le_antisymm (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hqN hN) (Nat.gcd_dvd_left _ _)) ?_
    rw [hr]
    exact Nat.find_min' hex ⟨r + 1, rfl⟩
  refine ⟨r, hfix, fun i hi hle => ?_⟩
  rcases hle.eq_or_lt with rfl | hlt
  · exact Nat.dvd_sub hqN dvd_rfl
  · rw [← hfix]
    exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (f := id) (Finset.mem_filter.mpr ⟨hi, hlt⟩))

/-- A proper divisor passing the truncated test divides each switch, using its complement
when the switch lies above the cutoff. -/
theorem GridStable.dvd_switch (he : GridStable N S e) (heN : e ∣ N) (hlt : e < N)
    (hc : Consistent N F H) (hsub : switches N F H ⊆ S) {E : ℕ} (hE : E ∈ switches N F H) :
    e ∣ E := by
  by_cases h : E ≤ N - e
  · exact he E (hsub hE) h
  have hle := Nat.le_of_dvd (show 0 < N - e by omega) (Nat.dvd_sub heN (dvd_refl e))
  have hE' := switch_symm hc hE
  exact (Nat.dvd_sub_iff_right (mem_switches hE).2.1.le heN).mp (he _ (hsub hE') (by omega))

section Cyclic

/-- Off the final grid, every switch gives a fitting comparison. At the exceptional switch
`E = N - d`, iterate the comparison for the complementary switch `d` instead. -/
private theorem grid_switch_fit (hc : Consistent N F H) (hsub : switches N F H ⊆ S)
    (hdA : ∀ i ∈ switches N F H, d ∣ i)
    (hfit : ∀ i ∈ S, i < N - d → ∀ j, 0 < j → j + i < N → ¬ d ∣ j → sgn F j = sgn F (j + i))
    (E : ℕ) (hE : E ∈ switches N F H) (j : ℕ) (hj : 0 < j) (hji : j + E < N) (hnd : ¬ d ∣ j) :
    sgn F j = sgn F (j + E) := by
  by_cases hlt : E < N - d
  · exact hfit E (hsub hE) hlt j hj hji hnd
  have hE' := switch_symm hc hE
  have hle := Nat.le_of_dvd (mem_switches hE').1 (hdA _ hE')
  have heq : N - E = d := by omega
  rw [heq] at hE'
  have hsmall : d < N - d := by
    have := Nat.le_of_dvd (mem_switches hE).1 (hdA _ hE)
    have := switch_ne_half hc hE'
    omega
  have hinv : ∀ x, 0 < x → x < N - d → ¬ d ∣ x → sgn F x = sgn F (d + x) := by
    intro x hx hxd hnx
    rw [add_comm]
    exact hfit d (hsub hE') hsmall x hx (by omega) hnx
  obtain ⟨m, hm⟩ := hdA _ hE
  rw [Nat.mul_comm] at hm
  rw [hm] at hji ⊢
  exact (chain_of_inv dvd_rfl hinv m j hj hnd hji).symm

/-- The switch gcd is a cyclic period: use the reverse comparison at the complementary
switch whenever the forward translation crosses the end. -/
private theorem grid_switch_period (hN : 0 < N) (hc : Consistent N F H)
    (hsub : switches N F H ⊆ S) (hdN : d ∣ N) (hdA : ∀ i ∈ switches N F H, d ∣ i)
    (hfit : ∀ i ∈ S, i < N - d → ∀ j, 0 < j → j + i < N → ¬ d ∣ j → sgn F j = sgn F (j + i)) :
    Per N F d ((switches N F H).gcd id) := by
  obtain ⟨t, _, hdt, ht, hleast⟩ := exists_least F hN hdN
  refine ht.of_dvd hdN hdt (Finset.dvd_gcd fun E hE => hleast E (hdA E hE) ?_)
  intro k hk hkN hnd
  have h := grid_switch_fit hc hsub hdA hfit
  by_cases hlt : k + E < N
  · rw [Nat.mod_eq_of_lt hlt]
    exact (h E hE k hk hlt hnd).symm
  have hEN := (mem_switches hE).2.1
  obtain ⟨hr, _, hrd⟩ := Per.shift_mem hdN (hdA E hE) hkN hnd
  have heq : (k + E) % N + (N - E) = k := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  simpa only [heq] using h _ (switch_symm hc hE) _ hr (heq.trans_lt hkN) hrd

/-- Reduce a position modulo the current period `q`, where the step by `i` fits inside
`(0, N)`, and compare the translated positions modulo `q` again. -/
private theorem grid_shift_period (hdq : d ∣ q) (hqN : q ∣ N) (hper : Per N F d q)
    {i : ℕ} (hi : i < N - q) (hdi : d ∣ i)
    (hfit : ∀ j, 0 < j → j + i < N → ¬ d ∣ j → sgn F j = sgn F (j + i)) : Per N F d i := by
  intro k hk hkN hnd
  have hdN := hdq.trans hqN
  have hq := Nat.pos_of_dvd_of_pos hqN (show 0 < N by omega)
  have hjq := Nat.mod_lt k hq
  have hjd : ¬ d ∣ k % q := fun h => hnd ((Nat.dvd_mod_iff hdq).mp h)
  have hj : 0 < k % q := Nat.pos_of_ne_zero fun h => hjd (h ▸ dvd_zero d)
  have hjN : k % q + i < N := by omega
  obtain ⟨hr, hrN, hrd⟩ := Per.shift_mem hdN hdi hkN hnd
  have heq : (k + i) % N ≡ k % q + i [MOD q] :=
    ((Nat.mod_modEq (k + i) N).of_dvd hqN).trans ((Nat.mod_modEq k q).add_right i).symm
  calc
    sgn F ((k + i) % N) = sgn F (k % q + i) :=
      hper.eq_of_modEq hdN hdq hr hrN (by omega) hjN hrd heq
    _ = sgn F (k % q) := (hfit _ hj hjN hjd).symm
    _ = sgn F k := hper.eq_of_modEq hdN hdq hj (by omega) hk hkN hjd (Nat.mod_modEq k q)

/-- Every value in the descending sequence is a period off any surviving grid on which
all the fitting comparisons hold. -/
theorem gridSeq_period (hN : 0 < N) (hpN : p ∣ N) (hdp : d ∣ p) (hs : GridStable N S d)
    (hfit : ∀ i ∈ S, i < N - d → ∀ j, 0 < j → j + i < N → ¬ d ∣ j → sgn F j = sgn F (j + i))
    (hbase : Per N F d p) (r : ℕ) : Per N F d (gridSeq N S p r) := by
  induction r with
  | zero => exact hbase
  | succ r ih =>
    have hdN := hdp.trans hpN
    have hqN := (gridSeq_dvd N S p r).trans hpN
    have hdq := hs.dvd_gridSeq hdp (Nat.pos_of_dvd_of_pos hpN hN) r
    have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hqN hN) hdq
    obtain ⟨t, _, hdt, ht, hleast⟩ := exists_least F hN hdN
    refine ht.of_dvd hdN hdt (Nat.dvd_gcd (hleast _ hdq ih) (Finset.dvd_gcd fun i hi => ?_))
    obtain ⟨hiS, hiq⟩ := Finset.mem_filter.mp hi
    have hlt : i < N - d := by omega
    have hdi := hs i hiS hlt.le
    exact hleast i hdi (grid_shift_period hdq hqN ih hiq hdi (hfit i hiS hlt))

end Cyclic

/-- The support gcd is a cyclic period off its own grid. Its divisors among the proper
positive divisors of `N` are detected by truncation through `N - e`. -/
theorem grid_descent (hN : 0 < N) (hA : (switches N F H).Nonempty) (hc : Consistent N F H)
    (hsub : switches N F H ⊆ S) (hbounds : ∀ i ∈ S, 0 < i ∧ i ≤ N)
    (hfit : ∀ d, 0 < d → d ∣ N → (∀ i ∈ switches N F H, d ∣ i) → GridStable N S d →
      ∀ i ∈ S, i < N - d → ∀ j, 0 < j → j + i < N → ¬ d ∣ j → sgn F j = sgn F (j + i))
    (hforward : ∀ d, 0 < d → d ∣ N → (∀ i ∈ switches N F H, d ∣ i) → Per N F d d → d ∣ S.gcd id) :
    let d := S.gcd id
    0 < d ∧ d ∣ N ∧ Per N F d d ∧ (∀ e, 0 < e → e < N → e ∣ N → (e ∣ d ↔ GridStable N S e)) := by
  let p := (switches N F H).gcd id
  have hpA : ∀ E ∈ switches N F H, p ∣ E := fun _ hE => Finset.gcd_dvd (f := id) hE
  obtain ⟨E, hE⟩ := hA
  have hpN : p ∣ N := by
    have := Nat.dvd_add (hpA E hE) (hpA _ (switch_symm hc hE))
    rwa [Nat.add_sub_of_le (mem_switches hE).2.1.le] at this
  have hp := Nat.pos_of_dvd_of_pos hpN hN
  obtain ⟨r, _, hs⟩ := gridSeq_stabilizes S hN hpN
  let d := gridSeq N S p r
  have hdp : d ∣ p := gridSeq_dvd N S p r
  have hdN := hdp.trans hpN
  have hd := Nat.pos_of_dvd_of_pos hdN hN
  have hdA : ∀ i ∈ switches N F H, d ∣ i := fun i hi => hdp.trans (hpA i hi)
  have hf := hfit d hd hdN hdA hs
  have hbase := grid_switch_period hN hc hsub hdN hdA hf
  have hper : Per N F d d := gridSeq_period hN hpN hdp hs hf hbase r
  have hdvd : ∀ i ∈ S, S.gcd id ∣ i := fun _ hi => Finset.gcd_dvd (f := id) hi
  have heq : S.gcd id = d := by
    have hgrid : GridStable N S (S.gcd id) := fun i hi _ => hdvd i hi
    have hgp : S.gcd id ∣ p := Finset.dvd_gcd fun i hi => hdvd i (hsub hi)
    exact Nat.dvd_antisymm (hgrid.dvd_gridSeq hgp hp r) (hforward d hd hdN hdA hper)
  refine ⟨Nat.pos_of_dvd_of_pos (hdvd E (hsub hE)) (hbounds E (hsub hE)).1,
    heq.symm ▸ hdN, heq.symm ▸ hper, ?_⟩
  intro e _ heN he
  refine ⟨fun hed i hi _ => hed.trans (hdvd i hi), fun hgrid => ?_⟩
  have hep : e ∣ p := Finset.dvd_gcd fun _ hi => hgrid.dvd_switch he heN hc hsub hi
  rw [heq]
  exact hgrid.dvd_gridSeq hep hp r

end SkewRibbonClock
