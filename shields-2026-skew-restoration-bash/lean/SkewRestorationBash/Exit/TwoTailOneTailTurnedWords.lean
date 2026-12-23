/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailTurnedWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCalibration
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailReferenceProducts
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceBand
import SkewRestorationBash.OrdinaryCapLabels

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/OneTailTurnedWords.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSector`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# Closed words of the turned source at the initial pin and at an interior zero pin

For phases \((s,0)\) and positions \(0\le c\le w\):  the initial turned window has
\(X(c)=Y_W(w-c)-[c=w]\) and \(Y(c)=X_W(w-c)\); the interior turned window at a pin whose mirrored
forward bit is zero has \(X(jp+c)=Y_W(w-c)-[c=w]\) and \(Y(jp+c)=X_W(w-c)-[w-c=s]\).
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod

/-- The initial turned window's closed words. -/
theorem tt_turned_pin0_words {χ : Chart} (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) {s t : ℤ} (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t) {c : ℕ}
    (hc : c ≤ χ.ω.width) :
    Xw (rotate (χ.ω.compose χ.D)) (c : ℤ) =
        Yw χ.ω.W ((χ.ω.width : ℤ) - c) - (if (χ.ω.width : ℤ) - c = t then 1 else 0) ∧
      Yw (rotate (χ.ω.compose χ.D)) (c : ℤ) = Xw χ.ω.W ((χ.ω.width : ℤ) - c) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hp]; exact_mod_cast hχ.1.two_le_period
  have hk0 : (0 : ℤ) ≤ (χ.ω.width : ℤ) - c := by omega
  have hkw : (χ.ω.width : ℤ) - c ≤ χ.ω.widthZ := by
    change (χ.ω.width : ℤ) - c ≤ (χ.ω.width : ℤ); omega
  have h := ordinary_turned_first_mark_closed_words hω hHH hp2 hph hχ.1.1 hk0 hkw
  have e : χ.ω.widthZ - ((χ.ω.width : ℤ) - c) = (c : ℤ) := by
    change (χ.ω.width : ℤ) - ((χ.ω.width : ℤ) - c) = c; ring
  rw [e] at h
  refine ⟨?_, h.2⟩
  exact h.1

/-- The closed words of the turned window at an interior pin whose mirrored forward step is east. -/
theorem tt_turned_interior_words {χ : Chart} (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t) (hTT : TwoTailSector χ.ω s t)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hX : Xw χ.D ((span χ.D - j : ℕ) : ℤ) = 0) {c : ℕ} (hc : c ≤ χ.ω.width) :
    Xw (rotate (χ.ω.compose χ.D)) ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
        Yw χ.ω.W ((χ.ω.width : ℤ) - c) - (if (χ.ω.width : ℤ) - c = t then 1 else 0) ∧
      Yw (rotate (χ.ω.compose χ.D)) ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
        Xw χ.ω.W ((χ.ω.width : ℤ) - c) - (if (χ.ω.width : ℤ) - c = s then 1 else 0) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : (χ.ω.period.toNat : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := hω.1.isConnectedSkew_compose hχ.1.1
  have hspan : (span (χ.ω.compose χ.D) : ℤ) = (span χ.D : ℤ) * χ.period + χ.ω.widthZ :=
    span_compose_Z hω.1 hχ.1.1
  set j' := span χ.D - j with hj'
  have hj'0 : 0 < j' := by omega
  have hj'M : j' < span χ.D := by omega
  have hc' : (χ.ω.width : ℤ) - c ≤ χ.ω.widthZ := by
    change (χ.ω.width : ℤ) - c ≤ (χ.ω.width : ℤ); omega
  have h := ordinary_source_interior_driver_words hχ hW hHH hI hph (j := (j' : ℤ))
    (c := (χ.ω.width : ℤ) - c) (by exact_mod_cast hj'0) (by exact_mod_cast hj'M)
    (by omega) hc'
  have hjZ : ((span χ.D - j : ℕ) : ℤ) = (span χ.D : ℤ) - j := Nat.cast_sub hjM.le
  rw [hX] at h
  have hpp : (0 : ℤ) ≤ χ.period := by
    have := hω.1.period_pos
    change (0 : ℤ) ≤ χ.ω.period; omega
  have hwc : (0 : ℤ) ≤ (χ.ω.width : ℤ) - c := by omega
  have hxle : (0 : ℤ) ≤ (j' : ℤ) * χ.period + ((χ.ω.width : ℤ) - c) := by
    have := mul_nonneg (Int.natCast_nonneg j') hpp
    linarith
  have hxle' : (j' : ℤ) * χ.period + ((χ.ω.width : ℤ) - c) ≤ (span (χ.ω.compose χ.D) : ℤ) := by
    rw [hspan]
    have hj1 : (j' : ℤ) ≤ (span χ.D : ℤ) := by exact_mod_cast hj'M.le
    have := mul_le_mul_of_nonneg_right hj1 hpp
    have hw : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
    rw [hw]
    linarith [Int.natCast_nonneg c]
  have t := terminal_closed_words_rotate hF hxle hxle'
  have key : (span (χ.ω.compose χ.D) : ℤ) - ((j' : ℤ) * χ.period + ((χ.ω.width : ℤ) - c)) =
      ((j * χ.ω.period.toNat + c : ℕ) : ℤ) := by
    rw [hspan]
    push_cast
    rw [hp]
    have : (j' : ℤ) = (span χ.D : ℤ) - j := by rw [hj', Nat.cast_sub hjM.le]
    rw [this]
    change (span χ.D : ℤ) * χ.ω.period + (χ.ω.width : ℤ) - (((span χ.D : ℤ) - j) * χ.ω.period +
      ((χ.ω.width : ℤ) - c)) = j * χ.ω.period + c
    ring
  rw [key] at t
  have hy := h.2
  have hx := h.1
  refine ⟨?_, ?_⟩
  · rw [t.1, hy]
    simp
  · rw [t.2, hx]
    simp

end SkewRestorationBash
