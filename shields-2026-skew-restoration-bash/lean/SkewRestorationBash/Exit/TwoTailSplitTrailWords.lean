/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitSourceResidue

/-!
# The words of the end blocks of a split-zero source at the caps and the first interior pin

With equal end spans, the forward source on `[a, w]` has the words of the last end component `DR`
both at the cap and at the first interior pin, and the turned source on `[a, w]` has the words of
the half-turn of the first end component `DL` at both: the two deletions of the pin board (the
column `t` forward and the row `s` turned) lie before `a`, and the cap deletions agree with them
there.  The leading block has the words of `DL` forward and of the half-turn of `DR` turned.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- The `x`-word of a diagram agrees with a bit that is one exactly on a shifted flag list. -/
theorem tts_local_wordX {P G : Diagram} (hG : IsConnectedSkew G) {S : Finset ℤ} {c d : ℤ}
    (hS : SkewRibbonPeriod.betaX G = localComponentFlags S c d) {O k : ℕ}
    (hspG : (span G : ℤ) = d - c) (hk : k ≤ span G)
    (hbit : Xw P ((O + k : ℕ) : ℤ) = 0 ∨ Xw P ((O + k : ℕ) : ℤ) = 1)
    (hiff : Xw P ((O + k : ℕ) : ℤ) = 1 ↔ c + k ∈ S) :
    Xw P ((O + k : ℕ) : ℤ) = Xw G k := by
  refine tts_wordX_eq hG (by positivity) (by exact_mod_cast hk) hbit ?_
  rw [hS, mem_local_flags]
  constructor
  · intro h
    exact ⟨hiff.mp h, by positivity, by omega⟩
  · rintro ⟨h, -, -⟩
    exact hiff.mpr h

/-- The `y`-word counterpart of `tts_local_wordX`. -/
theorem tts_local_wordY {P G : Diagram} (hG : IsConnectedSkew G) {S : Finset ℤ} {c d : ℤ}
    (hS : SkewRibbonPeriod.betaY G = localComponentFlags S c d) {O k : ℕ}
    (hspG : (span G : ℤ) = d - c) (hk : k ≤ span G)
    (hbit : Yw P ((O + k : ℕ) : ℤ) = 0 ∨ Yw P ((O + k : ℕ) : ℤ) = 1)
    (hiff : Yw P ((O + k : ℕ) : ℤ) = 1 ↔ c + k ∈ S) :
    Yw P ((O + k : ℕ) : ℤ) = Yw G k := by
  refine tts_wordY_eq hG (by positivity) (by exact_mod_cast hk) hbit ?_
  rw [hS, mem_local_flags]
  constructor
  · intro h
    exact ⟨hiff.mp h, by positivity, by omega⟩
  · rintro ⟨h, -, -⟩
    exact hiff.mpr h

/-- **The words of the end blocks of a split-zero source.** -/
theorem tts_split_trail_words {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hs0 : s < χ.ω.widthZ)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM : 2 ≤ span χ.D) {b a : ℤ} {DL DR : Diagram}
    (hf : PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s)
      ((ordinaryFullCols χ.ω.W).erase t) 0 b)
    (htb : t ≤ b) (hbs : b < s) (hba : b < a) (haw : a < (span χ.ω.W : ℤ))
    (hDL : IsConnectedSkew DL) (hDR : IsConnectedSkew DR) (hspL : (span DL : ℤ) = b)
    (hspR : (span DR : ℤ) = (span χ.ω.W : ℤ) - a)
    (hXL : SkewRibbonPeriod.betaX DL =
      localComponentFlags ((ordinaryFullRows χ.ω.W).erase s) 0 b)
    (hYL : SkewRibbonPeriod.betaY DL =
      localComponentFlags ((ordinaryFullCols χ.ω.W).erase t) 0 b)
    (hXR : SkewRibbonPeriod.betaX DR =
      localComponentFlags ((ordinaryFullRows χ.ω.W).erase s) a (span χ.ω.W : ℤ))
    (hYR : SkewRibbonPeriod.betaY DR =
      localComponentFlags ((ordinaryFullCols χ.ω.W).erase t) a (span χ.ω.W : ℤ))
    (hab : a = (χ.ω.width : ℤ) - b) :
    (∀ k : ℕ, k ≤ b.toNat →
      Xw (χ.ω.compose χ.D) ((a.toNat + k : ℕ) : ℤ) = Xw DR k ∧
        Yw (χ.ω.compose χ.D) ((a.toNat + k : ℕ) : ℤ) = Yw DR k) ∧
    (∀ k : ℕ, k ≤ b.toNat →
      Xw (χ.ω.compose χ.D) ((χ.ω.period.toNat + a.toNat + k : ℕ) : ℤ) = Xw DR k ∧
        Yw (χ.ω.compose χ.D) ((χ.ω.period.toNat + a.toNat + k : ℕ) : ℤ) = Yw DR k) ∧
    (∀ k : ℕ, k ≤ b.toNat →
      Xw (rotate (χ.ω.compose χ.D)) ((a.toNat + k : ℕ) : ℤ) = Xw (rotate DL) k ∧
        Yw (rotate (χ.ω.compose χ.D)) ((a.toNat + k : ℕ) : ℤ) = Yw (rotate DL) k) ∧
    (∀ k : ℕ, k ≤ b.toNat →
      Xw (rotate (χ.ω.compose χ.D)) ((χ.ω.period.toNat + a.toNat + k : ℕ) : ℤ) =
          Xw (rotate DL) k ∧
        Yw (rotate (χ.ω.compose χ.D)) ((χ.ω.period.toNat + a.toNat + k : ℕ) : ℤ) =
          Yw (rotate DL) k) ∧
    (∀ k : ℕ, k ≤ b.toNat →
      Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw DL k ∧
        Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw DL k) ∧
    (∀ k : ℕ, k ≤ b.toNat →
      Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (rotate DR) k ∧
        Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) =
          Yw (rotate DR) k) := by
  classical
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hb0 : 0 ≤ b := hf.ordered
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hp0 : 0 < χ.ω.period.toNat := by omega
  obtain ⟨hspF, hFcut, hFrcut⟩ := ordinary_ribbon_source_grid_cuts hωL hp2 hD hI
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hsI, htC⟩ := tts_contacts_mem_flags hχ hW hHH hph ht hs0
  have hsW : Xw χ.ω.W s = 1 := ((mem_fullRows_iff hWc s).mp (Finset.mem_insert_of_mem hsI)).2.2
  have htW : Yw χ.ω.W t = 1 := ((mem_fullCols_iff hWc t).mp (Finset.mem_insert_of_mem htC)).2.2
  have hXmem : ∀ z : ℤ, z ∈ (ordinaryFullRows χ.ω.W).erase s ↔
      z ≠ s ∧ 1 ≤ z ∧ z ≤ (χ.ω.width : ℤ) ∧ Xw χ.ω.W z = 1 := fun z => by
    rw [Finset.mem_erase, mem_fullRows_iff hWc, hwspan]
  have hYmem : ∀ z : ℤ, z ∈ (ordinaryFullCols χ.ω.W).erase t ↔
      z ≠ t ∧ 0 ≤ z ∧ z < (χ.ω.width : ℤ) ∧ Yw χ.ω.W z = 1 := fun z => by
    rw [Finset.mem_erase, mem_fullCols_iff hWc, hwspan]
  have hsrc := fun (j : ℕ) (hj : 0 < j) (hjM : j < span χ.D) (k : ℕ) (hk : k ≤ χ.ω.width) =>
    tts_source_zero_pin_words_gen hχ hW hHH hI hph hj hjM (hz0 j hj hjM) k hk
  have hpinX : ∀ k : ℕ, k ≤ χ.ω.width →
      (Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = 1 ↔
        (k : ℤ) ∈ (ordinaryFullRows χ.ω.W).erase s) := by
    intro k hk
    rw [(hsrc 1 one_pos (by omega) k hk).1, hXmem]
    by_cases hks : (k : ℤ) = s
    · rw [ite_eq_left hks, hks, hsW]
      simp
    · rw [ite_eq_right hks, sub_zero]
      constructor
      · intro h
        refine ⟨hks, ?_, by exact_mod_cast hk, h⟩
        by_contra hlt
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.cast_zero, Xw_zero] at h
        exact absurd h (by norm_num)
      · rintro ⟨-, -, -, h⟩; exact h
  have hpinY : ∀ k : ℕ, k ≤ χ.ω.width →
      (Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) = 1 ↔
        (k : ℤ) ∈ (ordinaryFullCols χ.ω.W).erase t) := by
    intro k hk
    rw [(hsrc 1 one_pos (by omega) k hk).2, hYmem]
    by_cases hkt : (k : ℤ) = t
    · rw [ite_eq_left hkt, hkt, htW]
      simp
    · rw [ite_eq_right hkt, sub_zero]
      constructor
      · intro h
        refine ⟨hkt, by positivity, ?_, h⟩
        by_contra hge
        have hkw : (k : ℤ) = (span χ.ω.W : ℤ) := by
          have hk' : (k : ℤ) ≤ (χ.ω.width : ℤ) := by exact_mod_cast hk
          omega
        have hz := Yw_span (P := χ.ω.W) (span_pos hWc)
        rw [hkw, hz] at h
        exact absurd h (by norm_num)
      · rintro ⟨-, -, -, h⟩; exact h
  have hcapW : ∀ k : ℤ, 0 ≤ k → k ≤ (χ.ω.width : ℤ) →
      Xw (χ.ω.compose χ.D) k = Xw χ.ω.W k - (if k = s then 1 else 0) ∧
        Yw (χ.ω.compose χ.D) k = Yw χ.ω.W k := fun k h1 h2 =>
    ordinary_first_mark_closed_words hω hHH hp2 hph hD h1 h2
  have hspZ : (span (χ.ω.compose χ.D) : ℤ) =
      ((span χ.D * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) := by rw [hspF]
  have hMp : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
    Nat.mul_le_mul_right _ hM
  have hbF : ∀ n : ℕ, n ≤ χ.ω.period.toNat + χ.ω.width →
      (Xw (χ.ω.compose χ.D) (n : ℤ) = 0 ∨ Xw (χ.ω.compose χ.D) (n : ℤ) = 1) ∧
      (Yw (χ.ω.compose χ.D) (n : ℤ) = 0 ∨ Yw (χ.ω.compose χ.D) (n : ℤ) = 1) := fun n hn =>
    ⟨Xw_bit hF (by positivity) (by rw [hspZ]; push_cast; omega),
      Yw_bit hF (by positivity) (by rw [hspZ]; push_cast; omega)⟩
  have hbT : ∀ n : ℕ, n ≤ χ.ω.period.toNat + χ.ω.width →
      (Xw (rotate (χ.ω.compose χ.D)) (n : ℤ) = 0 ∨
        Xw (rotate (χ.ω.compose χ.D)) (n : ℤ) = 1) ∧
      (Yw (rotate (χ.ω.compose χ.D)) (n : ℤ) = 0 ∨
        Yw (rotate (χ.ω.compose χ.D)) (n : ℤ) = 1) := fun n hn =>
    ⟨Xw_bit (isConnectedSkew_rotate hF) (by positivity)
        (by rw [span_rotate, hspZ]; push_cast; omega),
      Yw_bit (isConnectedSkew_rotate hF) (by positivity)
        (by rw [span_rotate, hspZ]; push_cast; omega)⟩
  have hbW : ∀ z : ℤ, 0 ≤ z → z ≤ (χ.ω.width : ℤ) →
      (Xw χ.ω.W z = 0 ∨ Xw χ.ω.W z = 1) ∧ (Yw χ.ω.W z = 0 ∨ Yw χ.ω.W z = 1) := fun z h1 h2 =>
    ⟨Xw_bit hWc h1 (by rw [hwspan]; exact h2), Yw_bit hWc h1 (by rw [hwspan]; exact h2)⟩
  -- forward cap words as membership
  have hcapXiff : ∀ z : ℕ, z ≤ χ.ω.width →
      (Xw (χ.ω.compose χ.D) (z : ℤ) = 1 ↔ (z : ℤ) ∈ (ordinaryFullRows χ.ω.W).erase s) := by
    intro z hz
    rw [(hcapW z (by positivity) (by exact_mod_cast hz)).1, hXmem]
    by_cases hks : (z : ℤ) = s
    · rw [ite_eq_left hks, hks, hsW]
      simp
    · rw [ite_eq_right hks, sub_zero]
      constructor
      · intro h
        refine ⟨hks, ?_, by exact_mod_cast hz, h⟩
        by_contra hlt
        have hk0 : z = 0 := by omega
        rw [hk0, Nat.cast_zero, Xw_zero] at h
        exact absurd h (by norm_num)
      · rintro ⟨-, -, -, h⟩; exact h
  have hcapYiff : ∀ z : ℕ, z ≤ χ.ω.width → (z : ℤ) ≠ t →
      (Yw (χ.ω.compose χ.D) (z : ℤ) = 1 ↔ (z : ℤ) ∈ (ordinaryFullCols χ.ω.W).erase t) := by
    intro z hz hzt
    rw [(hcapW z (by positivity) (by exact_mod_cast hz)).2, hYmem]
    constructor
    · intro h
      refine ⟨hzt, by positivity, ?_, h⟩
      by_contra hge
      have hkw : (z : ℤ) = (span χ.ω.W : ℤ) := by
        have hk' : (z : ℤ) ≤ (χ.ω.width : ℤ) := by exact_mod_cast hz
        omega
      have hzz := Yw_span (P := χ.ω.W) (span_pos hWc)
      rw [hkw, hzz] at h
      exact absurd h (by norm_num)
    · rintro ⟨-, -, -, h⟩; exact h
  -- turned words as membership, at the cap and at the pin
  have htcapW : ∀ k : ℤ, 0 ≤ k → k ≤ (χ.ω.width : ℤ) →
      Xw (rotate (χ.ω.compose χ.D)) ((χ.ω.width : ℤ) - k) =
          Yw χ.ω.W k - (if k = t then 1 else 0) ∧
        Yw (rotate (χ.ω.compose χ.D)) ((χ.ω.width : ℤ) - k) = Xw χ.ω.W k := fun k h1 h2 =>
    ordinary_turned_first_mark_closed_words hω hHH hp2 hph hD h1 h2
  have hMpin : span χ.D - 1 < span χ.D := by omega
  have hMpos : 0 < span χ.D - 1 := by omega
  have hrefl := fun (x : ℕ) (hx : x ≤ χ.ω.width) =>
    reflect_pin_words hF hspF (j := span χ.D - 1) (j' := 1) (x := x) (by omega) hx
  have hwT : ∀ x : ℕ, x ≤ χ.ω.width →
      Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) =
          Yw χ.ω.W ((χ.ω.width : ℤ) - x) - (if ((χ.ω.width : ℤ) - x) = t then 1 else 0) ∧
        Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) =
          Xw χ.ω.W ((χ.ω.width : ℤ) - x) - (if ((χ.ω.width : ℤ) - x) = s then 1 else 0) := by
    intro x hx
    have h := hsrc (span χ.D - 1) hMpos hMpin (χ.ω.width - x) (by omega)
    have e : (((χ.ω.width - x : ℕ)) : ℤ) = (χ.ω.width : ℤ) - x := by omega
    rw [e] at h
    rw [(hrefl x hx).1, (hrefl x hx).2]
    exact ⟨h.2, h.1⟩
  -- turned words at a position, as membership of the reflected position
  have hTXiff : ∀ (z : ℤ) (n : ℕ), 0 ≤ z → z ≤ (χ.ω.width : ℤ) →
      (Xw (rotate (χ.ω.compose χ.D)) (n : ℤ) =
          Yw χ.ω.W z - (if z = t then 1 else 0)) →
      (Xw (rotate (χ.ω.compose χ.D)) (n : ℤ) = 1 ↔ z ∈ (ordinaryFullCols χ.ω.W).erase t) := by
    intro z n h0 h1 hn
    rw [hn, hYmem]
    by_cases hzt : z = t
    · rw [ite_eq_left hzt, hzt, htW]
      simp
    · rw [ite_eq_right hzt, sub_zero]
      constructor
      · intro h
        refine ⟨hzt, h0, ?_, h⟩
        by_contra hge
        have hkw : z = (span χ.ω.W : ℤ) := by omega
        have hzz := Yw_span (P := χ.ω.W) (span_pos hWc)
        rw [hkw, hzz] at h
        exact absurd h (by norm_num)
      · rintro ⟨-, -, -, h⟩; exact h
  have hTYiff : ∀ (z : ℤ) (n : ℕ), 0 ≤ z → z ≤ (χ.ω.width : ℤ) →
      (Yw (rotate (χ.ω.compose χ.D)) (n : ℤ) =
          Xw χ.ω.W z - (if z = s then 1 else 0)) →
      (Yw (rotate (χ.ω.compose χ.D)) (n : ℤ) = 1 ↔ z ∈ (ordinaryFullRows χ.ω.W).erase s) := by
    intro z n h0 h1 hn
    rw [hn, hXmem]
    by_cases hzs : z = s
    · rw [ite_eq_left hzs, hzs, hsW]
      simp
    · rw [ite_eq_right hzs, sub_zero]
      constructor
      · intro h
        refine ⟨hzs, ?_, h1, h⟩
        by_contra hlt
        have hk0 : z = 0 := by omega
        rw [hk0, Xw_zero] at h
        exact absurd h (by norm_num)
      · rintro ⟨-, -, -, h⟩; exact h
  have hXWiff : ∀ z : ℤ, 0 ≤ z → z ≤ (χ.ω.width : ℤ) → z ≠ s →
      (Xw χ.ω.W z = 1 ↔ z ∈ (ordinaryFullRows χ.ω.W).erase s) := by
    intro z h0 h1 hzs
    rw [hXmem]
    constructor
    · intro h
      refine ⟨hzs, ?_, h1, h⟩
      by_contra hlt
      have hk0 : z = 0 := by omega
      rw [hk0, Xw_zero] at h
      exact absurd h (by norm_num)
    · rintro ⟨-, -, -, h⟩; exact h
  have hspLN : span DL = b.toNat := by omega
  have hspRN : span DR = b.toNat := by omega
  have hBw : b.toNat ≤ χ.ω.width := by omega
  have hrDL := isConnectedSkew_rotate hDL
  have hrDR := isConnectedSkew_rotate hDR
  have hRXL : ∀ k : ℕ, k ≤ b.toNat →
      Xw (rotate DL) (k : ℤ) = Yw DL ((b.toNat : ℤ) - k) ∧
      Yw (rotate DL) (k : ℤ) = Xw DL ((b.toNat : ℤ) - k) := by
    intro k hk
    have h := terminal_closed_words_rotate hDL (x := (b.toNat : ℤ) - k) (by omega)
      (by rw [hspLN]; omega)
    have e : (span DL : ℤ) - ((b.toNat : ℤ) - k) = k := by rw [hspLN]; ring
    rw [e] at h
    exact h
  have hRXR : ∀ k : ℕ, k ≤ b.toNat →
      Xw (rotate DR) (k : ℤ) = Yw DR ((b.toNat : ℤ) - k) ∧
      Yw (rotate DR) (k : ℤ) = Xw DR ((b.toNat : ℤ) - k) := by
    intro k hk
    have h := terminal_closed_words_rotate hDR (x := (b.toNat : ℤ) - k) (by omega)
      (by rw [hspRN]; omega)
    have e : (span DR : ℤ) - ((b.toNat : ℤ) - k) = k := by rw [hspRN]; ring
    rw [e] at h
    exact h
  have ha0 : 0 ≤ a := by omega
  have haN : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
  have hbN : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
  have hwab : χ.ω.width = a.toNat + b.toNat := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- forward trailing at the cap
    intro k hk
    have hle : a.toNat + k ≤ χ.ω.width := by omega
    have e : (((a.toNat + k : ℕ)) : ℤ) = a + k := by omega
    have hbt := hbF (a.toNat + k) (by omega)
    refine ⟨tts_local_wordX hDR hXR (by omega) (by omega) hbt.1 ?_,
      tts_local_wordY hDR hYR (by omega) (by omega) hbt.2 ?_⟩
    · rw [hcapXiff _ hle, e]
    · rw [hcapYiff _ hle (by omega), e]
  · -- forward trailing at the pin
    intro k hk
    have hle : a.toNat + k ≤ χ.ω.width := by omega
    have e : (((a.toNat + k : ℕ)) : ℤ) = a + k := by omega
    have e2 : 1 * χ.ω.period.toNat + (a.toNat + k) = χ.ω.period.toNat + a.toNat + k := by omega
    have hbt := hbF (χ.ω.period.toNat + a.toNat + k) (by omega)
    refine ⟨tts_local_wordX hDR hXR (by omega) (by omega) hbt.1 ?_,
      tts_local_wordY hDR hYR (by omega) (by omega) hbt.2 ?_⟩
    · have h := hpinX _ hle
      rw [e2] at h
      rw [h, e]
    · have h := hpinY _ hle
      rw [e2] at h
      rw [h, e]
  · -- turned trailing at the cap
    intro k hk
    have hz0 : (0 : ℤ) ≤ (b.toNat : ℤ) - k := by omega
    have hzw : (b.toNat : ℤ) - k ≤ (χ.ω.width : ℤ) := by omega
    have hpos : (χ.ω.width : ℤ) - ((b.toNat : ℤ) - k) = ((a.toNat + k : ℕ) : ℤ) := by omega
    have hc := htcapW ((b.toNat : ℤ) - k) hz0 hzw
    rw [hpos] at hc
    have hbt := hbT (a.toNat + k) (by omega)
    refine ⟨?_, ?_⟩
    · rw [(hRXL k hk).1]
      refine tts_wordY_eq hDL hz0 (by rw [hspLN]; omega) hbt.1 ?_
      rw [hYL, mem_local_flags, zero_add, hTXiff _ _ hz0 hzw hc.1]
      constructor
      · intro h; exact ⟨h, hz0, by omega⟩
      · rintro ⟨h, -, -⟩; exact h
    · rw [(hRXL k hk).2]
      refine tts_wordX_eq hDL hz0 (by rw [hspLN]; omega) hbt.2 ?_
      rw [hXL, mem_local_flags, zero_add, hc.2, hXWiff _ hz0 hzw (by omega)]
      constructor
      · intro h; exact ⟨h, hz0, by omega⟩
      · rintro ⟨h, -, -⟩; exact h
  · -- turned trailing at the pin
    intro k hk
    have hle : a.toNat + k ≤ χ.ω.width := by omega
    have hz0 : (0 : ℤ) ≤ (b.toNat : ℤ) - k := by omega
    have hzw : (b.toNat : ℤ) - k ≤ (χ.ω.width : ℤ) := by omega
    have e2 : 1 * χ.ω.period.toNat + (a.toNat + k) = χ.ω.period.toNat + a.toNat + k := by omega
    have hpos : (χ.ω.width : ℤ) - ((a.toNat + k : ℕ) : ℤ) = (b.toNat : ℤ) - k := by omega
    have hc := hwT (a.toNat + k) hle
    rw [e2, hpos] at hc
    have hbt := hbT (χ.ω.period.toNat + a.toNat + k) (by omega)
    refine ⟨?_, ?_⟩
    · rw [(hRXL k hk).1]
      refine tts_wordY_eq hDL hz0 (by rw [hspLN]; omega) hbt.1 ?_
      rw [hYL, mem_local_flags, zero_add, hTXiff _ _ hz0 hzw hc.1]
      constructor
      · intro h; exact ⟨h, hz0, by omega⟩
      · rintro ⟨h, -, -⟩; exact h
    · rw [(hRXL k hk).2]
      refine tts_wordX_eq hDL hz0 (by rw [hspLN]; omega) hbt.2 ?_
      rw [hXL, mem_local_flags, zero_add, hTYiff _ _ hz0 hzw hc.2]
      constructor
      · intro h; exact ⟨h, hz0, by omega⟩
      · rintro ⟨h, -, -⟩; exact h
  · -- forward leading
    intro k hk
    have hkw : k ≤ χ.ω.width := by omega
    have hbt := hbF (1 * χ.ω.period.toNat + k) (by omega)
    refine ⟨tts_local_wordX hDL hXL (by omega) (by omega) hbt.1 ?_,
      tts_local_wordY hDL hYL (by omega) (by omega) hbt.2 ?_⟩
    · rw [hpinX k hkw, zero_add]
    · rw [hpinY k hkw, zero_add]
  · -- turned leading
    intro k hk
    have hkw : k ≤ χ.ω.width := by omega
    have hz0 : (0 : ℤ) ≤ (b.toNat : ℤ) - k := by omega
    have hzw : (χ.ω.width : ℤ) - k ≤ (χ.ω.width : ℤ) := by omega
    have hz0' : (0 : ℤ) ≤ (χ.ω.width : ℤ) - k := by omega
    have hc := hwT k hkw
    have hbt := hbT (1 * χ.ω.period.toNat + k) (by omega)
    refine ⟨?_, ?_⟩
    · rw [(hRXR k hk).1]
      refine tts_wordY_eq hDR hz0 (by rw [hspRN]; omega) hbt.1 ?_
      rw [hYR, mem_local_flags, hTXiff _ _ hz0' hzw hc.1]
      have e : a + ((b.toNat : ℤ) - k) = (χ.ω.width : ℤ) - k := by omega
      rw [e]
      constructor
      · intro h; exact ⟨h, hz0, by omega⟩
      · rintro ⟨h, -, -⟩; exact h
    · rw [(hRXR k hk).2]
      refine tts_wordX_eq hDR hz0 (by rw [hspRN]; omega) hbt.2 ?_
      rw [hXR, mem_local_flags, hTYiff _ _ hz0' hzw hc.2]
      have e : a + ((b.toNat : ℤ) - k) = (χ.ω.width : ℤ) - k := by omega
      rw [e]
      constructor
      · intro h; exact ⟨h, hz0, by omega⟩
      · rintro ⟨h, -, -⟩; exact h

end SkewRestorationBash
