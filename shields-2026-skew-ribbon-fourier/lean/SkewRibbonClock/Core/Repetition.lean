/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/Repetition.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.FirstPeriod
import SkewRibbonClock.Core.RepetitionConds

/-!
# Repetition of the internal steps

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:repetition` (`prop:repetition`).

`nextT N F T` is the least positive translation by a multiple of `T` preserving the signs of `F`
off `Tℤ`, and `chainT N F ℓ` is the chain `T_0 = ℓ`, `T_{i+1} = nextT T_i`.  If the signs are
`p`-periodic off `T_mℤ` and `T_{m+1} ≠ T_m`, then they are `p`-periodic off `T_{m+1}ℤ`
(`layer_per`): a switch that fails to translate the signs off `T_{m+1}ℤ` produces a descent
`D = (E, x_m, …, x_0)` and a defect `u` (`contra_of_valid`) to which `lem:propagation` applies,
and its conclusion contradicts the period `T_1`.  The chain stops at the first `T_m` with
`T_{m+1} = T_m` (`exists_stationary`), which gives `repetition`.
Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings Finset

section Contra

variable {N : ℕ} {F H : Finset ℕ} {p ℓ : ℕ} {B0 : ZMod p → ℤ} {T : ℕ → ℕ} {m : ℕ}

/-- The descent list and its terminal weight `d ∈ ℓℤ ∖ T_1ℤ` contradict `lem:propagation`. -/
theorem contra_of_valid (hc : Consistent N F H)
    (hp : Profile N F H p ℓ B0) (hch : Chain N F p ℓ T m) {E : ℕ} (hE : E ∈ switches N F H)
    {L : List ℕ} (hV : Valid F T (m + 1) E L) (hTE : T (m + 1) ∣ E)
    (hSt : St N T 0 (E + L.sum)) : False := by
  obtain ⟨hd0, hd1', hd2'⟩ := hSt
  have hd1 : ¬ T 1 ∣ E + L.sum := hd1'
  have hd2 : T 1 ≤ N - (E + L.sum) := hd2'
  have hT1pos : 0 < T 1 := hch.pos 1 (by omega)
  have hbound : E + L.sum < N := by omega
  have hD := propList_of_valid hp hch hE hV hbound
  have hℓT1 : ℓ ∣ T 1 := hch.ell_dvd (by omega)
  have hℓd : ℓ ∣ E + L.sum := by rw [← hch.zero]; exact hd0
  have hℓle : ℓ ≤ T 1 := Nat.le_of_dvd hT1pos hℓT1
  have hsum : (E :: L).sum = E + L.sum := List.sum_cons
  have hh : ℓ ≤ N - (E :: L).sum := by rw [hsum]; omega
  have hyp := propHyp_of_valid hp hch hE hV hTE
  -- a small position where the translation by `d` fails
  have hPer1 : Per N F 1 (E + L.sum) := fun k _ _ h => absurd (one_dvd k) h
  obtain ⟨u, hu0, huT, -, hnu0, hne⟩ :=
    small_mismatch (A := 1) (B := T 0) (C := T 1) (d := E + L.sum) hT1pos (one_dvd _)
      (hch.dvd 0 (Nat.zero_le m)) (hch.dvd_N hp.p_dvd (by omega)) hPer1
      (hch.per 0 (Nat.zero_le m)) (hch.least 0 (Nat.zero_le m)) hd0 hd1 hd2
  have hnu : ¬ ℓ ∣ u := by rw [← hch.zero]; exact hnu0
  have huN : u < N := by omega
  have hpu : ¬ p ∣ u := hp.not_dvd_p hnu
  have hnd : ¬ ℓ ∣ E + L.sum + u := fun h => hnu ((Nat.dvd_add_right hℓd).mp h)
  have hneutral : Neutral N F H u := by
    refine (hp.neutral_iff hu0 huN hpu).mpr ?_
    by_contra hB
    have h1 := sgn_y_shift hp hu0 hB hℓd (by omega)
    rw [← hp.agree (E + L.sum + u) (by omega) (by omega) (hp.not_dvd_p hnd)] at h1
    exact hne h1
  have hdef : IsDefect N F H ℓ (E :: L).sum u := by
    rw [hsum]
    exact ⟨hneutral, hnu, hu0, by omega, hne⟩
  -- the representative of `d + u` modulo `T_1`
  have hnT : ¬ T 1 ∣ E + L.sum + u := fun h => hnd (hℓT1.trans h)
  set v := (E + L.sum + u) % T 1 with hv
  have hvlt : v < T 1 := Nat.mod_lt _ hT1pos
  have hv0 : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hnT
    · exact h
  have hvmod : v ≡ E + L.sum + u [MOD T 1] := Nat.mod_modEq _ _
  have hvu : v ≡ u [MOD ℓ] := by
    have h1 : v ≡ E + L.sum + u [MOD ℓ] := hvmod.of_dvd hℓT1
    have h2 : E + L.sum + u ≡ u [MOD ℓ] := by
      have := (Nat.modEq_zero_iff_dvd.mpr hℓd).add_right u
      simpa using this
    exact h1.trans h2
  have hprop := propagation hc hp hD hh hyp hdef v hv0 (by rw [hsum]; omega) hvu
  have hnv : ¬ ℓ ∣ v := fun h => hnu ((Nat.ModEq.dvd_iff hvu dvd_rfl).mp h)
  have hPer : Per N F ℓ (T 1) := by
    have := hch.per 0 (Nat.zero_le m)
    rwa [hch.zero] at this
  have heq : sgn F v = sgn F (E + L.sum + u) :=
    Per.eq_of_modEq hp.ell_dvd_N hPer hℓT1 hv0 (by omega) (by omega) (by omega) hnv hvmod
  exact hne (by rw [← hprop.1, heq])

/-- If the signs are `p`-periodic off `T_mℤ` and `T_{m+1} ≠ T_m`, they are `p`-periodic off
`T_{m+1}ℤ`. -/
theorem layer_per (hc : Consistent N F H)
    (hp : Profile N F H p ℓ B0) (hch : Chain N F p ℓ T m) : Per N F (T (m + 1)) p := by
  have hp0 : 0 < p := by have := hp.one_lt; omega
  have hN : 0 < N := by
    have h3 := hp.three_le_quot
    have := Nat.div_le_self N p
    omega
  have hSN : T (m + 1) ∣ N := hch.dvd_N hp.p_dvd le_rfl
  obtain ⟨t₀, ht₀, hSt₀, hPt₀, hmin⟩ := exists_least F hN hSN
  have key : ∀ E ∈ switches N F H, Per N F (T (m + 1)) E := by
    intro E hE
    by_contra hnot
    obtain ⟨E', hE', h2p, x₀, hx₀, hx₀d, hRx₀, hSx₀, hne₀⟩ :=
      exists_switch_mismatch hc hp (R := T m) (S := T (m + 1)) (hch.dvd m le_rfl)
        (hch.dvd_p _ le_rfl) hch.base hE hnot
    have hE'p := hp.p_dvd_switch E' hE'
    have hRE' : T m ∣ E' := (hch.dvd_p m (by omega)).trans hE'p
    have hSE' : T (m + 1) ∣ E' := (hch.dvd_p _ le_rfl).trans hE'p
    obtain ⟨x, hx0, h2x, hRx, hSx, hne⟩ :=
      exists_half hp (A := T m) (B := T (m + 1)) (d := E') (hch.ell_dvd (by omega))
        (hch.dvd_N hp.p_dvd (by omega)) (hch.dvd_p _ le_rfl) hRE' hSN hSE' hx₀ hx₀d hRx₀
        hSx₀ hne₀
    have hSle : T (m + 1) ≤ p := Nat.le_of_dvd hp0 (hch.dvd_p _ le_rfl)
    have hst : St N T m (E' + x) :=
      ⟨Dvd.dvd.add hRE' hRx, fun h => hSx ((Nat.dvd_add_right hSE').mp h), by omega⟩
    obtain ⟨L, hV, hSt⟩ := build hp hch m le_rfl (E' + x) hst
    exact contra_of_valid hc hp hch hE' (Valid.cons m E' x L hx0 hRx hSx hne hV) hSE'
      (by simpa [add_assoc] using hSt)
  have hdvdN : t₀ ∣ N := hmin N hSN Per.self_N
  have hdE : ∀ E ∈ switches N F H, t₀ ∣ E := fun E hE =>
    hmin E ((hch.dvd_p _ le_rfl).trans (hp.p_dvd_switch E hE)) (key E hE)
  exact hPt₀.of_dvd hSN hSt₀ (hp.p_greatest t₀ hdvdN hdE)

end Contra

section Chain

variable {N : ℕ} {F H : Finset ℕ} {p ℓ : ℕ} {B0 : ZMod p → ℤ}

open Classical in
/-- The least positive translation by a multiple of `T` preserving the signs off `Tℤ`. -/
noncomputable def nextT (N : ℕ) (F : Finset ℕ) (T : ℕ) : ℕ :=
  if h : ∃ t, 0 < t ∧ T ∣ t ∧ Per N F T t then Nat.find h else 0

theorem nextT_spec {T : ℕ} (hN : 0 < N) (hTN : T ∣ N) (hp0 : 0 < p) (hTp : T ∣ p)
    (hP : Per N F T p) :
    0 < nextT N F T ∧ T ∣ nextT N F T ∧ Per N F T (nextT N F T) ∧
      ∀ t, T ∣ t → Per N F T t → nextT N F T ∣ t := by
  classical
  have hex : ∃ t, 0 < t ∧ T ∣ t ∧ Per N F T t := ⟨p, hp0, hTp, hP⟩
  obtain ⟨t₀, h0, hT0, hP0, hmin⟩ := exists_least F hN hTN
  have : nextT N F T = t₀ := by
    unfold nextT
    rw [dif_pos hex]
    have h1 : Nat.find hex ≤ t₀ := Nat.find_min' hex ⟨h0, hT0, hP0⟩
    have hs := Nat.find_spec hex
    have h2 : t₀ ∣ Nat.find hex := hmin _ hs.2.1 hs.2.2
    exact le_antisymm h1 (Nat.le_of_dvd hs.1 h2)
  rw [this]
  exact ⟨h0, hT0, hP0, hmin⟩

/-- The chain `T_0 = ℓ`, `T_{i+1} = nextT T_i`. -/
noncomputable def chainT (N : ℕ) (F : Finset ℕ) (ℓ j : ℕ) : ℕ := (nextT N F)^[j] ℓ

theorem chainT_zero : chainT N F ℓ 0 = ℓ := rfl

theorem chainT_succ (j : ℕ) : chainT N F ℓ (j + 1) = nextT N F (chainT N F ℓ j) :=
  Function.iterate_succ_apply' _ _ _

/-- The chain up to `T_m` is strictly increasing, with the signs `p`-periodic off each `T_jℤ`. -/
def Good (N : ℕ) (F : Finset ℕ) (p ℓ m : ℕ) : Prop :=
  (∀ j, j ≤ m → 0 < chainT N F ℓ j ∧ chainT N F ℓ j ∣ p ∧ Per N F (chainT N F ℓ j) p) ∧
    ∀ j, j < m → chainT N F ℓ j < chainT N F ℓ (j + 1)

theorem Good.spec (hp : Profile N F H p ℓ B0) {m : ℕ} (hg : Good N F p ℓ m) {j : ℕ}
    (hj : j ≤ m) :
    0 < chainT N F ℓ (j + 1) ∧ chainT N F ℓ j ∣ chainT N F ℓ (j + 1) ∧
      Per N F (chainT N F ℓ j) (chainT N F ℓ (j + 1)) ∧
      ∀ t, chainT N F ℓ j ∣ t → Per N F (chainT N F ℓ j) t → chainT N F ℓ (j + 1) ∣ t := by
  obtain ⟨-, hjp, hjP⟩ := hg.1 j hj
  have hN : 0 < N := by
    have h3 := hp.three_le_quot
    have := Nat.div_le_self N p
    omega
  rw [chainT_succ]
  exact nextT_spec hN (hjp.trans hp.p_dvd) (by have := hp.one_lt; omega) hjp hjP

theorem Good.ell_dvd (hp : Profile N F H p ℓ B0) {m : ℕ} (hg : Good N F p ℓ m) :
    ∀ j, j ≤ m → ℓ ∣ chainT N F ℓ j := by
  intro j
  induction j with
  | zero => intro _; exact dvd_rfl
  | succ j ih =>
    intro hj
    exact (ih (by omega)).trans (hg.spec hp (by omega : j ≤ m)).2.1

theorem Good.chain (hp : Profile N F H p ℓ B0) {m : ℕ} (hg : Good N F p ℓ m)
    (hne : chainT N F ℓ (m + 1) ≠ chainT N F ℓ m) :
    Chain N F p ℓ (chainT N F ℓ) m := by
  have hm := hg.spec hp (le_refl m)
  have hltm : chainT N F ℓ m < chainT N F ℓ (m + 1) :=
    lt_of_le_of_ne (Nat.le_of_dvd hm.1 hm.2.1) (Ne.symm hne)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, (hg.1 m le_rfl).2.2⟩
  · intro j hj
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · exact (hg.1 j (by omega)).1
    · obtain rfl : j = m + 1 := by omega
      exact hm.1
  · intro j hj
    exact (hg.spec hp hj).2.1
  · intro j hj
    rcases Nat.lt_or_ge j m with h | h
    · exact hg.2 j h
    · obtain rfl : j = m := by omega
      exact hltm
  · intro j hj
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · exact (hg.1 j (by omega)).2.1
    · obtain rfl : j = m + 1 := by omega
      exact hm.2.2.2 p (hg.1 m le_rfl).2.1 (hg.1 m le_rfl).2.2
  · intro j hj
    exact (hg.spec hp hj).2.2.1
  · intro j hj
    exact (hg.spec hp hj).2.2.2

theorem Good.step (hc : Consistent N F H)
    (hp : Profile N F H p ℓ B0) {m : ℕ} (hg : Good N F p ℓ m) :
    chainT N F ℓ (m + 1) = chainT N F ℓ m ∨
      (chainT N F ℓ m < chainT N F ℓ (m + 1) ∧ chainT N F ℓ (m + 1) ≤ p ∧
        Good N F p ℓ (m + 1)) := by
  by_cases hne : chainT N F ℓ (m + 1) = chainT N F ℓ m
  · exact Or.inl hne
  · right
    have hch := hg.chain hp hne
    have hper := layer_per hc hp hch
    have hlt := hch.lt m le_rfl
    have hdp := hch.dvd_p (m + 1) le_rfl
    have hpos := hch.pos (m + 1) le_rfl
    have hp0 : 0 < p := by have := hp.one_lt; omega
    refine ⟨hlt, Nat.le_of_dvd hp0 hdp, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_or_ge j (m + 1) with h | h
      · exact hg.1 j (by omega)
      · obtain rfl : j = m + 1 := by omega
        exact ⟨hpos, hdp, hper⟩
    · intro j hj
      rcases Nat.lt_or_ge j m with h | h
      · exact hg.2 j h
      · obtain rfl : j = m := by omega
        exact hlt

/-- A period off its own grid restricts to every earlier domain in the chain. -/
theorem Good.dvd_of_per (hp : Profile N F H p ℓ B0) {m e : ℕ} (hg : Good N F p ℓ m)
    (he : ℓ ∣ e) (hper : Per N F e e) : ∀ j ≤ m, chainT N F ℓ j ∣ e := by
  intro j
  induction j with
  | zero => exact fun _ => he
  | succ j ih =>
    intro hj
    have hd := ih (by omega)
    apply (hg.spec hp (by omega : j ≤ m)).2.2.2 e hd
    exact fun k hk hkN h => hper k hk hkN (fun hke => h (hd.trans hke))

/-- The first stationary value is divisible by `ℓ` and divides every compatible period. -/
theorem exists_stationary (hc : Consistent N F H) (hp : Profile N F H p ℓ B0)
    {m : ℕ} (hg : Good N F p ℓ m) :
    ∃ T, T ∣ p ∧ ℓ ∣ T ∧ Per N F T T ∧ ∀ e, ℓ ∣ e → Per N F e e → T ∣ e := by
  rcases hg.step hc hp with h | ⟨hlt, hle, hg'⟩
  · have hper := (hg.spec hp (le_refl m)).2.2.1
    rw [h] at hper
    exact ⟨_, (hg.1 m le_rfl).2.1, hg.ell_dvd hp m le_rfl, hper,
      fun _ he hpe => hg.dvd_of_per hp he hpe m le_rfl⟩
  · exact exists_stationary hc hp hg'
termination_by p - chainT N F ℓ m
decreasing_by omega

end Chain

/-- `prop:repetition`: the common word repeats off `Tℤ`, where `ℓ ∣ T ∣ p`.
This `T` divides every multiple `e` of `ℓ` for which `F` repeats off `eℤ`. -/
theorem repetition {N : ℕ} {F H : Finset ℕ} {p ℓ : ℕ} {B0 : ZMod p → ℤ}
    (hc : Consistent N F H) (hp : Profile N F H p ℓ B0) :
    ∃ T, T ∣ p ∧ ℓ ∣ T ∧ (∀ k, 0 < k → k < N → ¬ T ∣ k → sgn F k = sgn H k) ∧
      Per N F T T ∧ ∀ e, ℓ ∣ e → Per N F e e → T ∣ e := by
  have hbase : Good N F p ℓ 0 := by
    refine ⟨fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    obtain rfl : j = 0 := by omega
    rw [chainT_zero]
    exact ⟨by have := hp.three_le_ell; omega, hp.ell_dvd, first_period hc hp⟩
  obtain ⟨T, hTp, hℓT, hPer, hmin⟩ := exists_stationary hc hp hbase
  exact ⟨T, hTp, hℓT, fun k hk0 hkN hk => hp.agree k hk0 hkN (fun h => hk (hTp.trans h)),
    hPer, hmin⟩

end SkewRibbonClock
