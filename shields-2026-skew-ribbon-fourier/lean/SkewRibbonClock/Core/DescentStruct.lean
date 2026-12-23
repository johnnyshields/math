/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/DescentStruct.lean (the mixed-derivative route to the profile, repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.Repetition
import SkewRibbonClock.Core.ProfileExists
import SkewRibbonCoarsenings.LiteralFactor

/-!
# The structure of the common inner factor

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:descent` (the proof of
`thm:common-inner`, up to the equality `s_δ = s_ζ`).

From a consistent pair `F, H`, distinct and not rotations of one another, the profile
(`exists_profile`) and repetition (`repetition`) give a period `T`.  The two cut sets then repeat
with period `T` off the multiples of `T` and agree there, so by `eq:cuts` (the literal factor
lemma of the copied `SkewRibbonCoarsenings.LiteralFactor`) they share one inner ribbon `ε` of
weight `T`, and the cuts at multiples of `T` are the outer ribbons `δ, ζ`.
The recurrence hypothesis comes from `consistent_of_G_eq` in the application to ribbons.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings Finset

theorem sgn_eq_iff {S S' : Finset ℕ} {j k : ℕ} : sgn S j = sgn S' k ↔ (j ∈ S ↔ k ∈ S') := by
  unfold sgn
  by_cases h : j ∈ S <;> by_cases h' : k ∈ S' <;> simp [h, h']

/-- A word that repeats with period `T` off the multiples of `T`, read cyclically modulo `N`,
gives an off-grid periodic cut set. -/
theorem offGridPeriodic_of_sgn {N T : ℕ} {S : Finset ℕ}
    (h : ∀ k, 0 < k → k < N → ¬ T ∣ k → sgn S ((k + T) % N) = sgn S k) :
    OffGridPeriodic N S T := by
  intro x hxN hx
  have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h0 => hx (h0 ▸ dvd_zero T))
  have := h x hx0 (by omega) hx
  rw [Nat.mod_eq_of_lt hxN] at this
  exact (sgn_eq_iff.mp this).symm

/-- A single inner ribbon of weight `e` occurs in the two given orientations (`eq:cuts`). -/
def SharedInner (N : ℕ) (F H : Finset ℕ) (e : ℕ) : Prop :=
  0 < e ∧ e ∣ N ∧ ∃ A Z E, IsCutSet (N / e) A ∧ IsCutSet (N / e) Z ∧ IsCutSet e E ∧
    F = compCuts (N / e) A e E ∧ H = compCuts (N / e) Z e E

section Shared

variable {N e p ℓ : ℕ} {F H : Finset ℕ} {B0 : ZMod p → ℤ}

/-- A common inner gives agreement and cyclic repetition even across the last join. -/
theorem SharedInner.signs (h : SharedInner N F H e) :
    (∀ k, 0 < k → k < N → ¬ e ∣ k → sgn F k = sgn H k) ∧ Per N F e e := by
  obtain ⟨he, hN, A, Z, E, _, _, hE, rfl, rfl⟩ := h
  have hmul := Nat.div_mul_cancel hN
  constructor
  · intro k _ hk hn
    rw [sgn_eq_iff, mem_compCuts_of_not_dvd he hE hn (by omega),
      mem_compCuts_of_not_dvd he hE hn (by omega)]
  · intro k hk hkN hn
    have hn' : ¬ e ∣ (k + e) % N := (Per.shift_mem hN (dvd_refl e) hkN hn).2.2
    have hlt := Nat.mod_lt (k + e) (show 0 < N by omega)
    rw [sgn_eq_iff, mem_compCuts_of_not_dvd he hE hn' (by omega),
      mem_compCuts_of_not_dvd he hE hn (by omega), Nat.mod_mod_of_dvd _ hN, Nat.add_mod_right]

/-- A switch between two products with the same inner must be a join. -/
theorem SharedInner.dvd_switch (h : SharedInner N F H e) {k : ℕ} (hk : k ∈ switches N F H) :
    e ∣ k := by
  obtain ⟨hk0, hkN, hne⟩ := mem_switches hk
  exact of_not_not fun hn => hne (h.signs.1 k hk0 hkN hn)

/-- Every shared weight in the aligned pair divides the switch gcd. -/
theorem SharedInner.dvd_profile (h : SharedInner N F H e) (hp : Profile N F H p ℓ B0) :
    e ∣ p :=
  hp.p_greatest e h.2.1 fun _ hk => h.dvd_switch hk

/-- Read the common inner from a repeating common word off the grid. -/
theorem sharedInner_of_per (hN : 0 < N) (hF : IsCutSet N F) (hH : IsCutSet N H)
    (he : 0 < e) (hen : e ∣ N)
    (ha : ∀ k, 0 < k → k < N → ¬ e ∣ k → sgn F k = sgn H k)
    (hper : Per N F e e) : SharedInner N F H e := by
  have hm : 0 < N / e := Nat.div_pos (Nat.le_of_dvd hN hen) he
  have hPF := offGridPeriodic_of_sgn hper
  have hag : ∀ x, ¬ e ∣ x → (x ∈ F ↔ x ∈ H) := by
    intro x hx
    by_cases hxN : x < N
    · have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => hx (h ▸ dvd_zero e))
      exact sgn_eq_iff.mp (ha x hx0 hxN hx)
    · have h1 : x ∉ F := fun h => hxN (mem_Ioo.mp (hF h)).2
      have h2 : x ∉ H := fun h => hxN (mem_Ioo.mp (hH h)).2
      simp [h1, h2]
  have hPH : OffGridPeriodic N H e := by
    intro x hxN hx
    have hx' : ¬ e ∣ x + e := fun h => hx ((Nat.dvd_add_left (dvd_refl e)).mp h)
    rw [← hag x hx, ← hag (x + e) hx']
    exact hPF x hxN hx
  obtain ⟨A, E, hA, hE, hFeq⟩ := (literal_factor_iff he hen hF).mpr hPF
  obtain ⟨Z, E', hZ, hE', hHeq⟩ := (literal_factor_iff he hen hH).mpr hPH
  have h1 := (literal_factor_unique he hm hA hE hFeq).1
  have h2 := (literal_factor_unique he hm hZ hE' hHeq).1
  have h3 := (literal_factor_same_inner he hF hH hPF hPH).mpr hag
  have hEE : E = E' := h1.trans (h3.trans h2.symm)
  subst hEE
  exact ⟨he, hen, A, Z, E, hA, hZ, hE, hFeq, hHeq⟩

/-- `sec:descent`: the stopping weight divides every shared weight divisible by `ℓ`. -/
theorem least_shared_inner (hF : IsCutSet N F) (hH : IsCutSet N H)
    (hc : Consistent N F H) (hp : Profile N F H p ℓ B0) :
    ∃ T, T ∣ p ∧ ℓ ∣ T ∧ SharedInner N F H T ∧
      ∀ e, ℓ ∣ e → SharedInner N F H e → T ∣ e := by
  obtain ⟨T, hTp, hℓ, ha, hper, hmin⟩ := repetition hc hp
  have hp0 : 0 < p := by have := hp.one_lt; omega
  have hN : 0 < N := by have := hp.three_le_quot; have := Nat.div_le_self N p; omega
  exact ⟨T, hTp, hℓ, sharedInner_of_per hN hF hH (Nat.pos_of_dvd_of_pos hTp hp0)
    (hTp.trans hp.p_dvd) ha hper, fun e he hs => hmin e he hs.signs.2⟩

end Shared

/-- `thm:common-inner`, the factorization part: `F = δ ∘ ε` and `H' = ζ ∘ ε` with the weights
`m, p` at least three and less than `N`. -/
theorem struct_common_inner {N : ℕ} {F H : Finset ℕ} (hF : IsCutSet N F) (hH : IsCutSet N H)
    (hc : Consistent N F H) (hne : H ≠ F) (hrev : H ≠ revCuts N F) :
    ∃ H' : Finset ℕ, (H' = H ∨ H' = revCuts N H) ∧
      ∃ (m p : ℕ) (A Z E : Finset ℕ), m * p = N ∧ 3 ≤ m ∧ m < N ∧ 3 ≤ p ∧ p < N ∧
        IsCutSet m A ∧ IsCutSet m Z ∧ IsCutSet p E ∧
        F = compCuts m A p E ∧ H' = compCuts m Z p E := by
  obtain ⟨H', hH', hc', p, ℓ, B0, hp⟩ := exists_profile hF hH hc hne hrev
  have hH'cut : IsCutSet N H' := by
    rcases hH' with rfl | rfl
    · exact hH
    · exact revCuts_isCutSet hH
  obtain ⟨T, hTp, hℓT, ⟨ht, _, A, Z, E, hA, hZ, hE, hFeq, hHeq⟩, _⟩ :=
    least_shared_inner hF hH'cut hc' hp
  have hT3 : 3 ≤ T := le_trans hp.three_le_ell (Nat.le_of_dvd ht hℓT)
  have hT0 : 0 < T := by omega
  have hTN : T ∣ N := hTp.trans hp.p_dvd
  have hmT : N / T * T = N := Nat.div_mul_cancel hTN
  have hm3 : 3 ≤ N / T :=
    le_trans hp.three_le_quot (Nat.div_le_div_left (Nat.le_of_dvd (by have := hp.one_lt; omega) hTp)
      hT0)
  have hm0 : 0 < N / T := by omega
  have hTN' : T < N := by
    have : 3 * T ≤ N / T * T := Nat.mul_le_mul_right _ hm3
    omega
  have hmN : N / T < N := Nat.div_lt_self (by omega) (by omega)
  exact ⟨H', hH', N / T, T, A, Z, E, hmT, hm3, hmN, hT3, hTN', hA, hZ, hE, hFeq, hHeq⟩

end SkewRibbonClock
