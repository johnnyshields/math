/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2HeadSel.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Sel
import SkewRestorationClock.Operators.Tied2SigOnce

/-!
# The whole windows of the internal source heads agree

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, nonspanning heads): "On the source all these heads are then one neutral choice and its turn
in the other direction."

`head_sel_eq`: if the internal heads of the source word have the same row and column lists, the selections
of the proper board in the windows `[j p, j p + w]` of two internal heads agree, for the columns and the
rows, in both readings.  This is `lead_sel_eq` for the whole window instead of the leading zone, and needs
no end head.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The whole windows of two internal source heads have equal selections.** -/
theorem head_sel_eq {r : ℕ} (PF : Profile (r + 1)) {M p w j j' : ℕ}
    (hspan : Prof.span PF = M * p + w) (hp : 1 ≤ p) (hj : 1 ≤ j) (hjM : j < M) (hj' : 1 ≤ j')
    (hjM' : j' < M)
    (hneutral : ∀ i, 1 ≤ i → i < M →
      headLists (wordX PF.cells) (wordY PF.cells) p w i =
        headLists (wordX PF.cells) (wordY PF.cells) p w 1)
    (hwj : j * p + (w + 1) ≤ Prof.span PF + 1) (hwj' : j' * p + (w + 1) ≤ Prof.span PF + 1) :
    winSel (j * p) w hwj (Finset.univ.image (Prof.properCol PF)) =
        winSel (j' * p) w hwj' (Finset.univ.image (Prof.properCol PF)) ∧
      winSel (j * p) w hwj (Finset.univ.image (Prof.properRow PF)) =
        winSel (j' * p) w hwj' (Finset.univ.image (Prof.properRow PF)) ∧
      winSel (j * p) w hwj ((Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding) =
        winSel (j' * p) w hwj' ((Finset.univ.image (Prof.properCol PF)).map
          Fin.revPerm.toEmbedding) ∧
      winSel (j * p) w hwj ((Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding) =
        winSel (j' * p) w hwj' ((Finset.univ.image (Prof.properRow PF)).map
          Fin.revPerm.toEmbedding) := by
  have hjp : ∀ i, i ≤ M → i * p ≤ M * p := fun i hi => Nat.mul_le_mul_right p hi
  have hMi : ∀ i, i ≤ M → (M - i) * p + i * p = M * p := fun i hi => by
    rw [← Nat.add_mul]; congr 1; omega
  have hlist : ∀ i, 1 ≤ i → i < M → ∀ q,
      ((q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w i).1 ↔
          q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w j).1) ∧
        (q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w i).2 ↔
          q ∈ (headLists (wordX PF.cells) (wordY PF.cells) p w j).2)) := by
    intro i hi1 hiM q
    rw [hneutral i hi1 hiM, hneutral j hj hjM]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have key : ∀ a b : ℕ, 1 ≤ a → a < M → 1 ≤ b → b < M →
      ∀ (hwa : a * p + 0 + (w + 1) ≤ Prof.span PF + 1) (hwb : b * p + 0 + (w + 1) ≤ Prof.span PF + 1),
      winSel (a * p + 0) w hwa (Finset.univ.image (Prof.properCol PF)) =
          winSel (b * p + 0) w hwb (Finset.univ.image (Prof.properCol PF)) ∧
        winSel (a * p + 0) w hwa (Finset.univ.image (Prof.properRow PF)) =
          winSel (b * p + 0) w hwb (Finset.univ.image (Prof.properRow PF)) := by
    intro a b ha haM hb hbM hwa hwb
    exact winSel_eq_of_headLists PF (p := p) (w := w) (j := a) (j' := b) (r₀ := 0) (len := w) hwa hwb
      (by have := Nat.mul_pos ha (show 0 < p by omega); omega)
      (by have := Nat.mul_pos hb (show 0 < p by omega); omega)
      (by have := hjp a haM.le; have := Nat.mul_lt_mul_of_pos_right haM (show 0 < p by omega); omega)
      (by have := Nat.mul_lt_mul_of_pos_right hbM (show 0 < p by omega); omega) (by omega)
      (fun q _ _ => by
        have x1 := hlist a ha haM q
        have x2 := hlist b hb hbM q
        exact ⟨x1.1.trans x2.1.symm, x1.2.trans x2.2.symm⟩)
  have hw1 : (M - j) * p + 0 + (w + 1) ≤ Prof.span PF + 1 := by
    have := hMi j hjM.le; have := Nat.mul_pos hj (show 0 < p by omega); omega
  have hw2 : (M - j') * p + 0 + (w + 1) ≤ Prof.span PF + 1 := by
    have := hMi j' hjM'.le; have := Nat.mul_pos hj' (show 0 < p by omega); omega
  have hrev1 : (Prof.span PF - j * p - w) + (w + 1) ≤ Prof.span PF + 1 := by
    have := hjp j hjM.le; omega
  have hrev2 : (Prof.span PF - j' * p - w) + (w + 1) ≤ Prof.span PF + 1 := by
    have := hjp j' hjM'.le; omega
  have e1 : Prof.span PF - j * p - w = (M - j) * p + 0 := by
    have := hMi j hjM.le; omega
  have e2 : Prof.span PF - j' * p - w = (M - j') * p + 0 := by
    have := hMi j' hjM'.le; omega
  have hk := key j j' hj hjM hj' hjM' (by simpa using hwj) (by simpa using hwj')
  have hkr := key (M - j) (M - j') (by omega) (by omega) (by omega) (by omega) hw1 hw2
  refine ⟨by simpa using hk.1, by simpa using hk.2, ?_, ?_⟩
  · rw [SkewRestorationClock.Ribbon.winSel_map_rev _ hwj hrev1 (by omega),
      SkewRestorationClock.Ribbon.winSel_map_rev _ hwj' hrev2 (by omega)]
    rw [winSel_congr_pos e1 hrev1 hw1, winSel_congr_pos e2 hrev2 hw2, hkr.1]
  · rw [SkewRestorationClock.Ribbon.winSel_map_rev _ hwj hrev1 (by omega),
      SkewRestorationClock.Ribbon.winSel_map_rev _ hwj' hrev2 (by omega)]
    rw [winSel_congr_pos e1 hrev1 hw1, winSel_congr_pos e2 hrev2 hw2, hkr.2]

end SkewRestorationClock.Operators
