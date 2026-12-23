/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/RepetitionPeriod.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.Setting

/-!
# Translations preserving a sign word off a subgroup

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:repetition` (`prop:repetition`).

`Per N F T t` says that the cyclic translation by `t` modulo `N` preserves the sign word of `F`
on the positions `0 < k < N` outside `Tℤ`.  The translations with `T ∣ t` that do so are closed
under sums, multiples and (truncated) differences (`Per.add`, `Per.mul`, `Per.sub`), so they are
the multiples of a least one (`exists_least`).  Two positions congruent modulo such a translation
carry the same sign (`Per.eq_of_modEq`).
Sorry-free.
-/

namespace SkewRibbonClock

/-- The translation by `t` modulo `N` preserves the signs of `F` at every position `0 < k < N`
outside `Tℤ`. -/
def Per (N : ℕ) (F : Finset ℕ) (T t : ℕ) : Prop :=
  ∀ k, 0 < k → k < N → ¬ T ∣ k → sgn F ((k + t) % N) = sgn F k

namespace Per

variable {N : ℕ} {F : Finset ℕ} {T t : ℕ}

theorem zero : Per N F T 0 := by
  intro k _ hk _
  simp [Nat.mod_eq_of_lt hk]

theorem self_N : Per N F T N := by
  intro k _ hk _
  simp [Nat.mod_eq_of_lt hk]

/-- A translation by a multiple of `T` keeps a position off `Tℤ` off `Tℤ` and inside `(0, N)`. -/
theorem shift_mem (hTN : T ∣ N) (htT : T ∣ t) {k : ℕ} (hkN : k < N) (hk : ¬ T ∣ k) :
    0 < (k + t) % N ∧ (k + t) % N < N ∧ ¬ T ∣ (k + t) % N := by
  have hnd : ¬ T ∣ (k + t) % N := by
    intro h
    exact hk ((Nat.dvd_add_left htT).mp ((Nat.dvd_mod_iff hTN).mp h))
  refine ⟨?_, Nat.mod_lt _ (by omega), hnd⟩
  rcases Nat.eq_zero_or_pos ((k + t) % N) with h0 | h0
  · exact absurd (h0 ▸ dvd_zero T) hnd
  · exact h0

theorem add (hTN : T ∣ N) {t₁ t₂ : ℕ} (h₁ : Per N F T t₁) (h₂ : Per N F T t₂) (ht₁ : T ∣ t₁) :
    Per N F T (t₁ + t₂) := by
  intro k hk0 hkN hk
  obtain ⟨a0, aN, ak⟩ := shift_mem hTN ht₁ hkN hk
  have e : (k + (t₁ + t₂)) % N = ((k + t₁) % N + t₂) % N := by
    rw [Nat.mod_add_mod]; congr 1; ring
  rw [e, h₂ _ a0 aN ak, h₁ k hk0 hkN hk]

theorem mul (hTN : T ∣ N) (h : Per N F T t) (htT : T ∣ t) (c : ℕ) : Per N F T (t * c) := by
  induction c with
  | zero => simpa using (zero : Per N F T 0)
  | succ c ih =>
    rw [Nat.mul_succ]
    exact ih.add hTN h (Dvd.dvd.mul_right htT c)

theorem of_dvd (hTN : T ∣ N) (h : Per N F T t) (htT : T ∣ t) {s : ℕ} (hs : t ∣ s) :
    Per N F T s := by
  obtain ⟨c, rfl⟩ := hs
  exact h.mul hTN htT c

theorem sub (hTN : T ∣ N) {t₁ t₂ : ℕ} (h₁ : Per N F T t₁) (h₂ : Per N F T t₂)
    (ht₁ : T ∣ t₁) (ht₂ : T ∣ t₂) (hle : t₂ ≤ t₁) : Per N F T (t₁ - t₂) := by
  intro k hk0 hkN hk
  have hd : T ∣ t₁ - t₂ := Nat.dvd_sub ht₁ ht₂
  obtain ⟨a0, aN, ak⟩ := shift_mem hTN hd hkN hk
  have e : ((k + (t₁ - t₂)) % N + t₂) % N = (k + t₁) % N := by
    rw [Nat.mod_add_mod]; congr 1; omega
  have := h₂ _ a0 aN ak
  rw [e, h₁ k hk0 hkN hk] at this
  exact this.symm

end Per

/-- The translations by multiples of `T` that preserve the signs off `Tℤ` are the multiples of
a least one. -/
theorem exists_least {N : ℕ} (F : Finset ℕ) {T : ℕ} (hN : 0 < N) (hTN : T ∣ N) :
    ∃ t₀, 0 < t₀ ∧ T ∣ t₀ ∧ Per N F T t₀ ∧ ∀ t, T ∣ t → Per N F T t → t₀ ∣ t := by
  classical
  have hex : ∃ t, 0 < t ∧ T ∣ t ∧ Per N F T t := ⟨N, hN, hTN, Per.self_N⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1,
    (Nat.find_spec hex).2.2, ?_⟩
  intro t ht hPt
  obtain ⟨h0, hT0, hP0⟩ := Nat.find_spec hex
  set t₀ := Nat.find hex with ht₀
  have hq : Per N F T (t₀ * (t / t₀)) := hP0.mul hTN hT0 _
  have hqd : T ∣ t₀ * (t / t₀) := Dvd.dvd.mul_right hT0 _
  have hle : t₀ * (t / t₀) ≤ t := Nat.mul_div_le t t₀
  have hr : Per N F T (t - t₀ * (t / t₀)) := hPt.sub hTN hq ht hqd hle
  have hrd : T ∣ t - t₀ * (t / t₀) := Nat.dvd_sub ht hqd
  have hmod : t - t₀ * (t / t₀) = t % t₀ := by
    have := Nat.mod_add_div t t₀
    omega
  rw [hmod] at hr hrd
  by_contra hnd
  have hpos : 0 < t % t₀ := by
    rcases Nat.eq_zero_or_pos (t % t₀) with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hnd
    · exact h
  exact Nat.find_min hex (Nat.mod_lt t h0) ⟨hpos, hrd, hr⟩

namespace Per

variable {N : ℕ} {F : Finset ℕ} {T t : ℕ}

theorem eq_of_le (hTN : T ∣ N) (h : Per N F T t) (htT : T ∣ t) {a b : ℕ} (ha0 : 0 < a)
    (haN : a < N) (hbN : b < N) (hTa : ¬ T ∣ a) (hle : a ≤ b) (hab : a ≡ b [MOD t]) :
    sgn F a = sgn F b := by
  have hd : t ∣ b - a := (Nat.modEq_iff_dvd' hle).mp hab
  obtain ⟨c, hc⟩ := hd
  have h2 := (h.mul hTN htT c) a ha0 haN hTa
  have e : (a + t * c) % N = b := by
    rw [show a + t * c = b by omega]; exact Nat.mod_eq_of_lt hbN
  rw [e] at h2
  exact h2.symm

/-- Positions in `(0, N)` congruent modulo a translation `t` (with `T ∣ t`) that preserves the
signs off `Tℤ` have the same sign when they lie off `Tℤ`. -/
theorem eq_of_modEq (hTN : T ∣ N) (h : Per N F T t) (htT : T ∣ t) {a b : ℕ} (ha0 : 0 < a)
    (haN : a < N) (hb0 : 0 < b) (hbN : b < N) (hTa : ¬ T ∣ a) (hab : a ≡ b [MOD t]) :
    sgn F a = sgn F b := by
  rcases le_total a b with hle | hle
  · exact h.eq_of_le hTN htT ha0 haN hbN hTa hle hab
  · have hTb : ¬ T ∣ b := by
      intro hb
      apply hTa
      have : a ≡ b [MOD T] := hab.of_dvd htT
      exact (Nat.modEq_zero_iff_dvd.mp (this.trans (Nat.modEq_zero_iff_dvd.mpr hb)))
    exact (h.eq_of_le hTN htT hb0 hbN haN hTb hle hab.symm).symm

end Per

end SkewRibbonClock
