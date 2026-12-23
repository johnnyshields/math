/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceCorners
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBits

/-!
# The words of the source at an interior pin whose bit is zero

At an interior pin where the coarse source bit is zero, the words of the source in the forward
reading are those of the spanning zero board \(Z\), and those of the turned reading are the words
of its half-turn.

The paper (`rs:spanning-zero`): "The native all-east head really is \(Z\) in each band".

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)

/-- **A zero-bit pin of the forward source carries the words of the spanning zero board.** -/
theorem tts_source_zero_pin_words {F : Diagram} {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hz : ordinarySourceLiveBit χ.D j = false) :
    ∀ k : ℕ, k ≤ χ.ω.width →
      Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Xw (spZ χ.ω s t hTT.2.2) k ∧
      Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = Yw (spZ χ.ω s t hTT.2.2) k := by
  intro k hk
  have hωL : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hωL.nonemptyMark.2.1
  have hp2 : 2 ≤ χ.ω.period := by
    have h := hχ.1.two_le_period
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hχ.1.2.2.2.period_toNat_cast
    rw [← hpZ]; exact_mod_cast h
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  have hbit : Xw χ.D (j : ℤ) = 0 := by
    have hne : Xw χ.D (j : ℤ) ≠ 1 := fun h => by
      have : ordinarySourceLiveBit χ.D j = true := decide_eq_true h
      rw [hz] at this; exact Bool.false_ne_true this
    rcases Xw_bit hχ.1.1 (k := (j : ℤ)) (by positivity) (by exact_mod_cast hjM.le) with h | h
    · exact h
    · exact absurd h hne
  have hc : (k : ℤ) ≤ χ.ω.widthZ := by
    change (k : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast hk
  have h := ordinary_source_interior_driver_words hχ hW hHH hI hph
    (j := (j : ℤ)) (c := (k : ℤ)) (by exact_mod_cast hj) (by exact_mod_cast hjM)
    (by positivity) hc
  have hp : (χ.ω.period.toNat : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
  rw [hbit] at h
  simp only [Nat.cast_add, Nat.cast_mul, hp]
  have hContacts := ordinary_source_hh_live_contacts hωL hχ.1.1 hHH hp2 hph
  have hsW : s ∈ betaX χ.ω.W := by
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hWc]
    exact ⟨hph.1, by change s ≤ (χ.ω.width : ℤ); exact hph.2.1, hContacts.1⟩
  have htW : t ∈ betaY χ.ω.W := by
    rw [SkewRibbonPeriod.mem_betaY_iff_Yw hWc]
    exact ⟨hph.2.2.1, hph.2.2.2.1, hContacts.2⟩
  have hz' := spanning_zero_board_words hWc hZc hZs hZr hZcol hsW htW hph.1
    (by have := hTT.2.1; omega) (show (0 : ℤ) ≤ k by positivity)
    (by change (k : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast hk)
  rw [h.1, h.2, hz'.1, hz'.2]
  constructor <;> simp

/-- **A zero-bit pin of the turned source carries the words of the half-turn of the spanning zero
board.** -/
theorem tts_source_turned_zero_pin_words {F : Diagram} {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hz : ordinarySourceLiveBit (rotate χ.D) j = false)
    (hSpan : span F = span χ.D * χ.ω.period.toNat + χ.ω.width) :
    ∀ k : ℕ, k ≤ χ.ω.width →
      Xw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
        Xw (rotate (spZ χ.ω s t hTT.2.2)) k ∧
      Yw (rotate F) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
        Yw (rotate (spZ χ.ω s t hTT.2.2)) k := by
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  let M := span χ.D
  let w := χ.ω.width
  let p := χ.ω.period.toNat
  let b := M - j
  have hb : 0 < b := by dsimp only [b, M]; omega
  have hbM : b < M := by dsimp only [b, M]; omega
  have hbZ : (b : ℤ) = (M : ℤ) - j := Nat.cast_sub hjM.le
  have hTurnD := terminal_closed_words_rotate hχ.1.1 (x := (b : ℤ)) (by positivity)
    (by exact_mod_cast hbM.le)
  have he : (span χ.D : ℤ) - b = (j : ℤ) := by change (M : ℤ) - b = _; omega
  rw [he] at hTurnD
  have hbit : Xw (rotate χ.D) (j : ℤ) = 0 := by
    have hne : Xw (rotate χ.D) (j : ℤ) ≠ 1 := fun h => by
      have : ordinarySourceLiveBit (rotate χ.D) j = true := decide_eq_true h
      rw [hz] at this; exact Bool.false_ne_true this
    rcases Xw_bit (isConnectedSkew_rotate hχ.1.1) (k := (j : ℤ)) (by positivity)
        (by rw [span_rotate]; exact_mod_cast hjM.le) with h | h
    · exact h
    · exact absurd h hne
  have hy : Yw χ.D (b : ℤ) = 0 := hTurnD.1.symm.trans hbit
  have hr : Yw χ.D (b : ℤ) = Xw χ.D (b : ℤ) := by
    have h1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
    have h2 : (b : ℤ) < span χ.D := by exact_mod_cast hbM
    rw [Yw_of_mem h1 h2, Xw_of_mem h1 h2]
    exact SkewRibbonPeriod.words_eq_of_ribbon hχ.1.1 hI h1 h2
  have hNative := tts_source_zero_pin_words hχ hW hHH hI hph hTT hb hbM
    (show ordinarySourceLiveBit χ.D b = false by
      have h0 : Xw χ.D (b : ℤ) = 0 := hr.symm.trans hy
      simp [ordinarySourceLiveBit, h0])
  have hF := SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ
  have hZrc : IsConnectedSkew (rotate (spZ χ.ω s t hTT.2.2)) := isConnectedSkew_rotate hZc
  intro k hk
  let c := w - k
  have hc : c ≤ w := Nat.sub_le _ _
  have hcZ : (c : ℤ) = (w : ℤ) - k := Nat.cast_sub hk
  have hMain : (span F : ℤ) - ((b * p + c : ℕ) : ℤ) = ((j * p + k : ℕ) : ℤ) := by
    change span F = M * p + w at hSpan
    rw [hSpan, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
      Nat.cast_mul, hbZ, hcZ]
    ring
  have hv : ((b * p + c : ℕ) : ℤ) ≤ (span F : ℤ) := by
    have : 0 ≤ ((j * p + k : ℕ) : ℤ) := by positivity
    omega
  have hMark : (span (spZ χ.ω s t hTT.2.2) : ℤ) - c = (k : ℤ) := by
    rw [hZs]; change (w : ℤ) - c = _; omega
  have hParent := terminal_closed_words_rotate hF (x := ((b * p + c : ℕ) : ℤ))
    (by positivity) hv
  have hInner := terminal_closed_words_rotate hZc (x := (c : ℤ)) (by positivity)
    (by rw [hZs]; change (c : ℤ) ≤ (w : ℤ); exact_mod_cast hc)
  rw [hMain] at hParent
  rw [hMark] at hInner
  obtain ⟨hX, hY⟩ := hNative c hc
  exact ⟨hParent.1.trans (hY.trans hInner.1.symm), hParent.2.trans (hX.trans hInner.2.symm)⟩

end SkewRestorationBash
