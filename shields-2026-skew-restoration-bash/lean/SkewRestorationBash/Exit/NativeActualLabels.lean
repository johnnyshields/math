/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeActualBridge

/-!
# The bands of an admitted parent carry labels

A band of the spectrum `bandSpectrum p I C` is exactly the board of one label: absent, a deleted
column `del q` (`q ∈ C`) or an added row `add q` (`q < p`, `q ∉ I`; `add 0` the genuine unit).  So
the first `k` admitted bands of a parent `H` are the bands of a labeled exterior over the baseline
board, with `HasBlocks`.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing PeriodBand BandUnion

variable {p k : ℕ} {I C : Finset ℕ}

/-- **Every board of the band spectrum is the board of a valid label.** -/
theorem spectrum_label {b : Finset ℕ × Finset ℕ} (hb : b ∈ bandSpectrum p I C) :
    ∃ L : Band, L.Valid p I C ∧ (L.rows I, L.cols C) = b := by
  rcases hb with (hb | ⟨q, hq, hb⟩) | ⟨q, hq, hqI, hb⟩
  · rw [Set.mem_singleton_iff] at hb
    exact ⟨Band.absent, trivial, hb.symm⟩
  · exact ⟨Band.del q, hq, hb.symm⟩
  · exact ⟨Band.add q, ⟨hq, hqI⟩, hb.symm⟩

open Classical in
/-- The label of the band `m` of the parent `H`, over its baseline board. -/
noncomputable def labelOf (p : ℕ) (H : Diagram) (m : ℕ) : Band :=
  if h : ∃ L : Band, L.Valid p (baselineBoard p H).1 (baselineBoard p H).2 ∧
      (L.rows (baselineBoard p H).1, L.cols (baselineBoard p H).2) = bandFlags p H m
  then h.choose else Band.absent

/-- **The first `k` admitted bands of `H` are the bands of the labeled exterior** `labelOf p H`
over the baseline board. -/
theorem exists_labeled_exterior {H : Diagram} (hp : 0 < p) (hadm : BandsAdmitted p H k) :
    ExtOK p (baselineBoard p H).1 (baselineBoard p H).2 (labelOf p H) k ∧
      HasBlocks p H k (baselineBoard p H).1 (baselineBoard p H).2 (labelOf p H) := by
  classical
  have hsub := baselineBoard_subset p H
  have hlab : ∀ m, 1 ≤ m → m < k →
      (labelOf p H m).Valid p (baselineBoard p H).1 (baselineBoard p H).2 ∧
      ((labelOf p H m).rows (baselineBoard p H).1, (labelOf p H m).cols (baselineBoard p H).2) =
        bandFlags p H m := by
    intro m hm1 hmk
    have hex := spectrum_label (hadm.2 m hm1 hmk)
    unfold labelOf
    rw [dif_pos hex]
    exact hex.choose_spec
  refine ⟨⟨hp, hsub.1, hsub.2, hadm.1.1, fun x _ => hadm.1.2.1 x ‹_›, fun j hj hjk =>
    (hlab j hj hjk).1⟩, fun m hm => ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    unfold rowsBlock colsBlock rowsB colsB
    simp [hm, bandOf, Band.rows, Band.cols]
  · have h1 := (hlab m (Nat.pos_of_ne_zero hm0) hm).2
    have e1 := congrArg Prod.fst h1
    have e2 := congrArg Prod.snd h1
    simp only at e1 e2
    unfold rowsBlock colsBlock rowsB colsB
    simp only [hm, if_true, hm0, if_false, bandOf]
    exact ⟨e1.symm, e2.symm⟩

end Recurrence

end SkewRestorationBash
