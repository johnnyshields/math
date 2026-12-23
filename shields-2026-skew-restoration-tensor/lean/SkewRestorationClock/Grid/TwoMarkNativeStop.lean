/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkNativeStop.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionNativeWords
import SkewRestorationClock.Grid.FreeActionPairedDev
import SkewRestorationClock.Compensation.Comp2HeadDevFree
import SkewRestorationClock.Compensation.Comp2PairRunBoards
import SkewRestorationClock.Cell.NoLaterRowsCell

/-! An internal native stop has the same positive-row contract as a covered start. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Windows
  SkewRestorationClock.Cell SkewRestorationClock.Compensation

/-- The native outer witness exhibits one of the two neutral lists of the actual end caps. -/
theorem neutral_lists_of_freeNative {n p M j : ℕ} (PH : Profile n) {ω : MarkedInner}
    (hω : ω.IsLegal) (hper : ω.period = p) (hp : 2 ≤ p)
    (hsp : Prof.span PH = M * p + ω.width) (hwin : WindowsAgree p ω.E PH.cells)
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p ω.width 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p ω.width M = slotHead cs s t R C 1 0)
    (hn : FreeNative PH ω p M j) :
    headLists (wordX PH.cells) (wordY PH.cells) p ω.width j = slotHead cs s t R C 0 0 ∨
      headLists (wordX PH.cells) (wordY PH.cells) p ω.width j = slotHead cs s t R C 1 1 := by
  obtain ⟨A, hA, hAs, hj, hjM, _, _, hbits, hwords⟩ := hn
  obtain ⟨s', t', hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs', _, ht', _⟩, _⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s₀, rfl⟩ := Int.eq_ofNat_of_zero_le hs'
  obtain ⟨t₀, rfl⟩ := Int.eq_ofNat_of_zero_le ht'
  obtain ⟨_, _, hst⟩ := phases_le hω hph
  obtain ⟨h0, hM⟩ := headLists_ends_compose_of_windowsAgree hω hper hp PH (by omega) hsp hwin hA
  let I := headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width 0
  have e0 : headLists (wordX PH.cells) (wordY PH.cells) p ω.width 0 =
      slotHead ω.case s₀ t₀ I.1 I.2 0 1 := by
    rw [h0, compose_head_eq hω hper hp hph hA (Nat.zero_le _), wordX_zero, wordY_zero]
  have eM : headLists (wordX PH.cells) (wordY PH.cells) p ω.width M =
      slotHead ω.case s₀ t₀ I.1 I.2 1 0 := by
    rw [hM, compose_head_eq hω hper hp hph hA le_rfl, wordX_span hA, wordY_span hA]
  have hslots := slot_pair_sub hst (isBase_hst hb) (e0.symm.trans hI) (eM.symm.trans hT)
  have hlist : headLists (wordX PH.cells) (wordY PH.cells) p ω.width j =
      headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width j := by
    unfold headLists
    refine Prod.ext (Finset.filter_congr fun d hd => ?_) (Finset.filter_congr fun d hd => ?_)
    · rw [(hwords d (Nat.le_of_lt_succ (Finset.mem_range.mp hd))).1]
    · rw [(hwords d (Nat.le_of_lt_succ (Finset.mem_range.mp hd))).2]
  rw [hlist, compose_head_eq hω hper hp hph hA (by omega : j ≤ span A)]
  rcases (word_binary hA j).1 with hX | hX
  · have hY : wordY A j = 0 := by
      rcases (word_binary hA j).2 with h | h
      · exact h
      · have := hbits.mp h
        omega
    rw [hX, hY]
    exact hslots.1
  · rw [hX, hbits.mpr hX]
    exact hslots.2

/-- A native stop with both head cuts has the later-row bound and the row equality the
last-column argument needs. -/
theorem native_stop_rows_of_freeNative {r p M j : ℕ} (PH : Profile (r + 1)) {ω : MarkedInner}
    (hω : ω.IsLegal) (hper : ω.period = p) (hp : 2 ≤ p)
    (hsp : Prof.span PH = M * p + ω.width) (hwin : WindowsAgree p ω.E PH.cells)
    (h0 : IsCut (Prof.properPaddedInverse PH) (ω.width + 1))
    (hbefore : IsCut (Prof.properPaddedInverse PH) (j * p))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p ω.width 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p ω.width M = slotHead cs s t R C 1 0)
    (hn : FreeNative PH ω p M j) :
    let m := Prof.span PH
    let L := Prof.properPaddedInverse PH
    NoLaterRows m ω.width (j * p) L ∧ RowEq (pB m L (j * p) ω.width) (pB m L 0 ω.width) := by
  intro m L
  have hnat := neutral_lists_of_freeNative PH hω hper hp hsp hwin hb hI hT hn
  obtain ⟨_, _, _, hj, hjM, hwinj, hafter, _, _⟩ := hn
  have hc : IsCut L (j * p + (ω.width + 1)) := by simpa only [Nat.add_assoc] using hafter
  have hz := headDev_zero_of_native_lists PH (by omega) hj hjM hsp.symm hb hI hT hnat
    (by omega) (by omega) h0 hbefore hc
  refine ⟨noLaterRows_of_cut hc, fun i hi k => ?_⟩
  have h := (headDev_zero_iff_rows L p ω.width j).mp hz i (fun e => hi (congrArg Fin.val e)) k
  exact sub_eq_zero.mp (by simpa only [Matrix.sub_apply] using h)

end SkewRestorationClock.Grid
