/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSpSourcePinFlags
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSector

/-!
# The flags of a source window at a pin, nonspanning two-tail sector

The nonspanning forms of `tts_forward_pin_flags` and `tts_turned_pin_flags`, with the source's turned
omitted row `b₀` (of value `w - t`) in place of the column slot of the zero board.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

theorem tt_turned_pin_words_gen {χ : Chart} (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSector χ.ω s t)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    {c : ℕ} (hc : c ≤ χ.ω.width) :
    Xw (rotate (χ.ω.compose χ.D)) ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
        Yw χ.ω.W ((χ.ω.width : ℤ) - c) -
          (if (χ.ω.width : ℤ) - c = t then 1 - Xw χ.D ((span χ.D - j : ℕ) : ℤ) else 0) ∧
      Yw (rotate (χ.ω.compose χ.D)) ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
        Xw χ.ω.W ((χ.ω.width : ℤ) - c) -
          (if (χ.ω.width : ℤ) - c = s then 1 - Xw χ.D ((span χ.D - j : ℕ) : ℤ) else 0) :=
  tts_turned_pin_words_gen hχ hW hHH hI hph hj hjM hc

theorem tt_forward_pin_flags {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSector χ.ω s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (ht : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1)
    (V Z : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))) (a : Fin (χ.ω.width + 1))
    (ha : (a.val : ℤ) = s) (b₀ : Fin (χ.ω.width + 1)) (hb₀ : (b₀.val : ℤ) = (χ.ω.width : ℤ) - t)
    (hV : ∀ i : Fin (χ.ω.width + 1), (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX χ.ω.W) ∧
      (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY χ.ω.W))
    (hZr : Z.rows = V.rows.erase a) (hZc : Z.cols = V.cols.erase b₀.rev) :
    (ordinarySourceLiveBit χ.D j = true →
      (∀ x : Fin (χ.ω.width + 1), x ∈ V.rows ↔
        strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile (χ.ω.compose χ.D)).2 hTop)) ∧
      (∀ x : Fin (χ.ω.width + 1), x ∈ V.cols ↔
        strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile (χ.ω.compose χ.D)).2 hTop))) ∧
    (ordinarySourceLiveBit χ.D j = false →
      (∀ x : Fin (χ.ω.width + 1), x ∈ Z.rows ↔
        strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile (χ.ω.compose χ.D)).2 hTop)) ∧
      (∀ x : Fin (χ.ω.width + 1), x ∈ Z.cols ↔
        strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile (χ.ω.compose χ.D)).2 hTop))) :=
  tts_forward_pin_flags hχ hW hHH hI hph hF hTop hj hjM ht V Z a ha b₀.rev
    (by rw [Fin.val_rev]; have := b₀.isLt; omega) hV hZr hZc

theorem tt_turned_pin_flags {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSector χ.ω s t)
    (hF : IsConnectedSkew (rotate (χ.ω.compose χ.D)))
    (hTop : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (ht : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1)
    (V Z : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))) (a : Fin (χ.ω.width + 1))
    (ha : (a.val : ℤ) = s) (b₀ : Fin (χ.ω.width + 1)) (hb₀ : (b₀.val : ℤ) = (χ.ω.width : ℤ) - t)
    (hV : ∀ i : Fin (χ.ω.width + 1), (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX (rotate χ.ω.W)) ∧
      (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY (rotate χ.ω.W)))
    (hZr : Z.rows = V.rows.erase b₀) (hZc : Z.cols = V.cols.erase a.rev) :
    (ordinarySourceLiveBit (rotate χ.D) j = true →
      (∀ x : Fin (χ.ω.width + 1), x ∈ V.rows ↔
        strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile (rotate (χ.ω.compose χ.D))).2 hTop)) ∧
      (∀ x : Fin (χ.ω.width + 1), x ∈ V.cols ↔
        strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile (rotate (χ.ω.compose χ.D))).2 hTop))) ∧
    (ordinarySourceLiveBit (rotate χ.D) j = false →
      (∀ x : Fin (χ.ω.width + 1), x ∈ Z.rows ↔
        strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile (rotate (χ.ω.compose χ.D))).2 hTop)) ∧
      (∀ x : Fin (χ.ω.width + 1), x ∈ Z.cols ↔
        strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile (rotate (χ.ω.compose χ.D))).2 hTop))) :=
  tts_turned_pin_flags hχ hW hHH hI hph hF hTop hj hjM ht V Z a ha b₀.rev
    (by rw [Fin.val_rev]; have := b₀.isLt; omega) hV (by rw [Fin.rev_rev]; exact hZr) hZc

end SkewRestorationBash
