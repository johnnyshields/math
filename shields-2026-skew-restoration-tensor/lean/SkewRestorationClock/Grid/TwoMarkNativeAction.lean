/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkNativeAction.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkNativeStop
import SkewRestorationClock.Grid.TwoMarkNeutralCaps
import SkewRestorationClock.Compensation.TwoMarkEnterChart

/-! Action of an already native predecessor on the compensated entering lift. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Windows SkewRestorationClock.Compensation
  SkewRestorationClock.Cell PowerSeries Matrix

/-- The actual local padded inverse of an already native head acts on `R₀` as any neutral
reference tied to the same end windows. -/
theorem native_projection_diff_of_freeNative {r m p M j w : ℕ} (PH : Profile (r + 1))
    (e : Prof.span PH = m) {ω : MarkedInner}
    (hω : ω.IsLegal) (hper : ω.period = p) (hp : 2 ≤ p) (hwidth : ω.width = w)
    (hsp : Prof.span PH = M * p + w) (hwin : WindowsAgree p ω.E PH.cells)
    (cP0 : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (cM0 : IsCut (antiT (Prof.properPaddedInverse PH)) (w + 1))
    (cP : IsCut (Prof.properPaddedInverse PH) (j * p))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p w M = slotHead cs s t R C 1 0)
    (hn : FreeNative PH ω p M j)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) :
    let L := castBoard PH e
    let W := bW m L
    InitialCap (pB m L 0 w) A →
    InitialCap (pB m (antiT L) 0 w) (adj (gram w W) A) →
    ∃ c : LambdaField, pB m L (j * p) w = A + c • E0 w W := by
  subst w
  subst m
  dsimp only [castBoard]
  intro hAp hAm
  let m := Prof.span PH
  let L := Prof.properPaddedInverse PH
  let W := bW m L
  have hnat := neutral_lists_of_freeNative PH hω hper hp hsp hwin hb hI hT hn
  obtain ⟨_, _, _, hj, hjM, hwinj, hafter, _, _⟩ := hn
  have hpj : 0 < j * p := Nat.mul_pos hj (by omega)
  have hpM : 0 < M * p := Nat.mul_pos (by omega) (by omega)
  have hwj : j * p + (ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have hcut : IsCut L (j * p + (ω.width + 1)) := by simpa only [Nat.add_assoc] using hafter
  have hL := Prof.isPaddedInverse_properPaddedInverse (P := PH)
  have hJ := isPaddedInverse_blk hL hwj cP hcut
  have hlist : headLists (wordX PH.cells) (wordY PH.cells) p ω.width j =
      ((winSel (j * p) ω.width hwj (Finset.univ.image (Prof.properRow PH))).image Fin.val,
       (winSel (j * p) ω.width hwj (Finset.univ.image (Prof.properCol PH))).image Fin.val) := by
    refine Prod.ext ?_ ?_
    · have h := (winSel_rows_map PH hwj hwinj).symm
      rw [Finset.map_eq_image] at h
      exact h
    · have h := (winSel_cols_map PH hwj hpj).symm
      rw [Finset.map_eq_image] at h
      exact h
  have hflagsJ : BetweenCaps (headLists (wordX PH.cells) (wordY PH.cells) p ω.width 0)
      (headLists (wordX PH.cells) (wordY PH.cells) p ω.width M)
      ((winSel (j * p) ω.width hwj (Finset.univ.image (Prof.properRow PH))).image Fin.val,
       (winSel (j * p) ω.width hwj (Finset.univ.image (Prof.properCol PH))).image Fin.val) := by
    rw [hI, hT, ← hlist]
    rcases hnat with h | h
    · rw [h]; exact (neutral_between hb).1
    · rw [h]; exact (neutral_between hb).2
  obtain ⟨hJp, hJm⟩ := paired_initial_caps_of_neutral_flags PH hsp.symm hpM cP0 cM0 hJ hflagsJ
  have hW : constantCoeff W ≠ 0 := castBoard_weight_nonzero PH rfl
  have he : pB m L (j * p) ω.width =
      projOpOf (blk L (j * p) (j * p) (ω.width + 1)) jtSeries (unitU m L jtSeries) :=
    blk_projOpOf L jtSeries (unitU m L jtSeries) hwj cP hcut
  obtain ⟨⟨c, hc⟩, _⟩ := twoMark_neutral_congr_E0 hW hAp hJp hAm hJm
  exact ⟨c, he.trans ((sub_eq_iff_eq_add.mp hc).trans (add_comm _ _))⟩

end SkewRestorationClock.Grid
