/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Homog/UnitChain.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Homog.UnitOrder
import SkewRestorationClock.Ribbon.Homog.UnitStep
import SkewRestorationClock.Ribbon.RankLists

/-!
# The leading pole of the gauge at the units

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`lem:threshold` at span zero): "The input at `x_i` has leading pole of order `i` with
numerator the product of the first `i` negative reduced entries.  Earlier seats have order at most
`i - 1` by the cuts and regular eliminated solves."

For a unit setting (`UnitSetting`) with the increasing list `x_1 < ⋯ < x_q` of the units and
`x_0 = 0`, the gauge `W` satisfies `PoleLE (W c) (#units ≤ c)` (`UnitSetting.poleLE`) and
`LeadS (W x_i) i` (`UnitSetting.leadS`): exact pole order `i` and sign `(-1)^i`.  The unknowns
`W x_{i-1}`, `W x_i` satisfy the reduced relation `s W x_{i-1} + T W x_i = g` of `unit_chain_step`,
the intermediate columns forming a square with `c < e c` and the earlier columns having pole order
at most `i - 2`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon.Homog

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon

section Split

theorem sum_split5 {K : Type*} [AddCommMonoid K] (T : Finset ℕ) (f : ℕ → K) {κ l : ℕ}
    (hκl : κ < l) (hκ : κ ∈ T) (hl : l ∈ T) :
    ∑ k ∈ T, f k = ∑ k ∈ T.filter (· < κ), f k + f κ +
      ∑ k ∈ T.filter (fun k => κ < k ∧ k < l), f k + f l + ∑ k ∈ T.filter (l < ·), f k := by
  have hpt : ∀ k, f k = (if k < κ then f k else 0) + (if k = κ then f k else 0) +
      (if κ < k ∧ k < l then f k else 0) + (if k = l then f k else 0) +
      (if l < k then f k else 0) := fun k => by
    split_ifs <;> first | omega | simp_all
  calc ∑ k ∈ T, f k = ∑ k ∈ T, ((if k < κ then f k else 0) + (if k = κ then f k else 0) +
      (if κ < k ∧ k < l then f k else 0) + (if k = l then f k else 0) +
      (if l < k then f k else 0)) := Finset.sum_congr rfl fun k _ => hpt k
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter]
      rw [Finset.filter_eq' T κ, Finset.filter_eq' T l, if_pos hκ, if_pos hl]
      simp

end Split

theorem PoleLE.neg' {f : LaurentSeries KK} {a : ℤ} (hf : PoleLE f a) : PoleLE (-f) a := by
  have := PoleLE.sub (PoleLE.zero a) hf
  simpa using this

section Chain

variable {Cs : Finset ℕ} {e : ℕ → ℕ} {W : ℕ → LaurentSeries KK}

/-- **The reduced relation between consecutive units.** -/
theorem UnitSetting.step (h : UnitSetting Cs e W) {q : ℕ} {x : ℕ → ℕ}
    (hx : Enum (unitSet Cs e) q x) (hx0 : x 0 = 0) {i : ℕ} (hi1 : 1 ≤ i) (hiq : i ≤ q) :
    ∃ s g : LaurentSeries KK,
      (∃ σ : PowerSeries KK, s = HahnSeries.ofPowerSeries ℤ KK σ ∧ 0 < PowerSeries.coeff 0 σ) ∧
      PoleLE g ((i : ℤ) - 2) ∧
      s * W (x (i - 1)) + HahnSeries.single (1 : ℤ) (1 : KK) * W (x i) = g := by
  classical
  have hlU : x i ∈ unitSet Cs e := hx.mem hi1 hiq
  obtain ⟨hlCs, hle⟩ := mem_unitSet.mp hlU
  have hlpos : 0 < x i := by
    rcases Nat.eq_zero_or_pos (x i) with hl0 | hl0
    · exact absurd (hl0 ▸ hlCs) h.zero_notMem
    · exact hl0
  have hκl : x (i - 1) < x i := by
    rcases Nat.eq_zero_or_pos (i - 1) with h0 | h0
    · rw [h0, hx0]; exact hlpos
    · exact hx.1 (i - 1) i h0 (by omega) hiq
  have hκT : x (i - 1) ∈ insert 0 Cs := by
    rcases Nat.eq_zero_or_pos (i - 1) with h0 | h0
    · rw [h0, hx0]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_unitSet.mp (hx.mem h0 (by omega))).1
  have hlT : x i ∈ insert 0 Cs := Finset.mem_insert_of_mem hlCs
  set T := insert 0 Cs with hT
  set E := Cs.filter (fun c => x (i - 1) < c ∧ c < x i) with hE
  have hET : T.filter (fun k => x (i - 1) < k ∧ k < x i) = E := by
    ext k
    simp only [Finset.mem_filter, hT, Finset.mem_insert, hE]
    constructor
    · rintro ⟨hk | hk, h2⟩
      · omega
      · exact ⟨hk, h2⟩
    · rintro ⟨hk, h2⟩; exact ⟨Or.inr hk, h2⟩
  have hnoU : ∀ c ∈ E, c ∉ unitSet Cs e := by
    intro c hc hcU
    obtain ⟨-, hc1, hc2⟩ := Finset.mem_filter.mp hc
    obtain ⟨j, hj, hjc⟩ := Finset.mem_image.mp (hx.2 ▸ hcU)
    rw [Finset.mem_Icc] at hj
    subst hjc
    have h1 : j < i := by
      by_contra hn
      push Not at hn
      rcases hn.lt_or_eq with hlt | heq
      · have := hx.1 i j hi1 hlt hj.2
        omega
      · subst heq; omega
    have h2 : i - 1 < j := by
      rcases Nat.eq_zero_or_pos (i - 1) with h0 | h0
      · omega
      · by_contra hn
        push Not at hn
        rcases hn.lt_or_eq with hlt | heq
        · have := hx.1 j (i - 1) hj.1 hlt (by omega)
          omega
        · rw [heq] at hc1; omega
    omega
  have hCsE : ∀ c ∈ E, c ∈ Cs := fun c hc => (Finset.mem_filter.mp hc).1
  have hmonoE : ∀ a ∈ E, ∀ b ∈ E, a < b → e a < e b := fun a ha b hb hab =>
    h.mono a (hCsE a ha) b (hCsE b hb) hab
  have hltE : ∀ c ∈ E, c < e c := fun c hc => h.lt_row (hCsE c hc) (hnoU c hc)
  have hrowE : ∀ c ∈ E, e c < x i := fun c hc =>
    h.row_lt_unit (hCsE c hc) hlU (Finset.mem_filter.mp hc).2.2
  set FE : ℕ → LaurentSeries KK := fun a => -∑ k ∈ T.filter (· < x (i - 1)), NN (e a) k * W k
    with hFE
  have eqE : ∀ a ∈ E, ∑ b ∈ E, NN (e a) b * W b + NN (e a) (x (i - 1)) * W (x (i - 1)) = FE a := by
    intro a ha
    have hs := h.sys a (hCsE a ha)
    rw [sum_split5 T _ hκl hκT hlT, hET] at hs
    have z1 : NN (e a) (x i) = 0 := NN_eq_zero (hrowE a ha)
    have z2 : ∑ k ∈ T.filter (x i < ·), NN (e a) k * W k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have := hrowE a ha
        have := (Finset.mem_filter.mp hk).2
        rw [NN_eq_zero (by omega), zero_mul]
    rw [z1, zero_mul, z2, add_zero, add_zero] at hs
    simp only [hFE]
    linear_combination hs
  have eqL : ∑ b ∈ E, NN (x i) b * W b + NN (x i) (x (i - 1)) * W (x (i - 1)) +
      NN (x i) (x i) * W (x i) = FE (x i) := by
    have hs := h.sys (x i) hlCs
    rw [hle] at hs
    rw [sum_split5 T _ hκl hκT hlT, hET] at hs
    have z2 : ∑ k ∈ T.filter (x i < ·), NN (x i) k * W k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have := (Finset.mem_filter.mp hk).2
        rw [NN_eq_zero this, zero_mul]
    rw [z2, add_zero] at hs
    simp only [hFE, hle]
    linear_combination hs
  have hpole : ∀ a, PoleLE (FE a) ((i : ℤ) - 2) := by
    intro a
    refine PoleLE.neg' (PoleLE.sum _ _ fun k hk => PoleLE.mul_regular (NN_regular _ _) ?_)
    obtain ⟨hkT, hkκ⟩ := Finset.mem_filter.mp hk
    have hκpos : 0 < x (i - 1) := by omega
    have hi2 : 2 ≤ i := by
      by_contra hn
      have : i - 1 = 0 := by omega
      rw [this, hx0] at hκpos
      exact lt_irrefl _ hκpos
    rcases Finset.mem_insert.mp hkT with hk0 | hkCs
    · rw [hk0, h.W0]
      exact (Regular.poleLE ⟨1, by simp⟩).mono (by omega)
    · refine (h.poleLE k hkCs).mono ?_
      have hsub : (unitSet Cs e).filter (· ≤ k) ⊆ (unitSet Cs e).filter (· < x (i - 1)) := by
        intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, by omega⟩
      have hcard := Finset.card_le_card hsub
      rw [hx.rank (by omega) (by omega)] at hcard
      have : ((unitSet Cs e).filter (· ≤ k)).card ≤ i - 2 := by omega
      omega
  exact unit_chain_step hκl (fun c hc => (Finset.mem_filter.mp hc).2) hmonoE hltE hrowE eqE eqL
    (fun a _ => hpole a) (hpole (x i))

/-- **The leading pole of the gauge at the units.**  `W x_i` has exact pole order `i` and sign
`(-1)^i`, for the increasing list `x_1 < ⋯ < x_q` of the units and `x_0 = 0`. -/
theorem UnitSetting.leadS (h : UnitSetting Cs e W) {q : ℕ} {x : ℕ → ℕ}
    (hx : Enum (unitSet Cs e) q x) (hx0 : x 0 = 0) : ∀ i, i ≤ q → LeadS (W (x i)) i := by
  classical
  have H : ∀ i : ℕ, ∃ s g : LaurentSeries KK, (1 ≤ i → i ≤ q →
      (∃ σ : PowerSeries KK, s = HahnSeries.ofPowerSeries ℤ KK σ ∧ 0 < PowerSeries.coeff 0 σ) ∧
      PoleLE g ((i : ℤ) - 2) ∧
      s * W (x (i - 1)) + HahnSeries.single (1 : ℤ) (1 : KK) * W (x i) = g) := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ q
    · obtain ⟨s, g, h1, h2, h3⟩ := h.step hx hx0 hi.1 hi.2
      exact ⟨s, g, fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose s g hsg using H
  refine chain_leadS q (fun i => W (x i)) s g ?_ (fun i h1 h2 => (hsg i h1 h2).1)
    (fun i h1 h2 => (hsg i h1 h2).2.1) (fun i h1 h2 => (hsg i h1 h2).2.2)
  simp only [hx0, h.W0]
  exact ⟨1, by simp, by simp⟩

/-- **Non-vacuity.**  One unit column `1` with `e 1 = 1` and the gauge `W 1 = -letter(h_1) T⁻¹`
form a unit setting. -/
theorem unitSetting_example :
    UnitSetting {1} (fun k => k)
      (fun k => if k = 0 then 1 else if k = 1 then
        -(HahnSeries.C (letter (MvPolynomial.X 1)) * HahnSeries.single (-1 : ℤ) (1 : KK)) else 0) := by
  refine ⟨by simp, ?_, fun c _ => le_rfl, by simp, ?_, ?_⟩
  · intro c hc d hd hcd
    simp only [Finset.mem_singleton] at hc hd
    omega
  · intro k hk hk0
    simp only [Finset.mem_singleton] at hk
    simp [hk, hk0]
  · intro c hc
    simp only [Finset.mem_singleton] at hc
    subst hc
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    have h1 : NN 1 0 = HahnSeries.C (letter (MvPolynomial.X 1)) := by
      have := expandN_X_pos 1 (by norm_num)
      simpa [NN, hhN] using this
    simp only [if_true, mul_one, one_ne_zero, if_false, NN_self, h1]
    have hTT : HahnSeries.single (1 : ℤ) (1 : KK) * HahnSeries.single (-1 : ℤ) (1 : KK) = 1 := by
      rw [HahnSeries.single_mul_single]; simp
    linear_combination (-(HahnSeries.C (letter (MvPolynomial.X 1)) : LaurentSeries KK)) * hTT

end Chain

end SkewRestorationClock.Ribbon.Homog
