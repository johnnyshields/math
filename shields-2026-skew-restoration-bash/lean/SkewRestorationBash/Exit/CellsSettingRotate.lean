/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsMateNative
import SkewRestorationBash.Exit.CellsWindowsRotate

/-!
# The half-turned pure-cell setting

A setting `CellsSetting n F H χ` gives `CellsSetting n (rotate F) H χ.rotate`: the half-turned chart
of a source-minimal chart is source-minimal for the half-turned source, and the interior of the
half-turned outer is the half-turn of the interior, again nonempty and discrete.  The data of the
frame of the half-turned mark is therefore the data of the first frame for the half-turned setting.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (interior)

/-- The half-turned outer of a pure-cell setting has a nonempty discrete interior. -/
theorem hasInteriorTopology_rotate_cells {D : Diagram} (h : hasInteriorTopology D .cells) :
    hasInteriorTopology (rotate D) .cells := by
  obtain ⟨hne, hd⟩ := h
  constructor
  · rw [interior_rotate_shift]
    obtain ⟨x, hx⟩ := hne
    refine ⟨-x - SkewGluing.eCell, ?_⟩
    rw [mem_translate, mem_rotate]
    have : -(-x - SkewGluing.eCell - -SkewGluing.eCell) = x := by abel
    rw [this]; exact hx
  · intro x hx y hy hadj
    rw [interior_rotate_shift, mem_translate, mem_rotate] at hx hy
    refine hd _ hx _ hy ?_
    rw [SkewGluing.cellAdj_iff] at hadj ⊢
    simp only [SkewGluing.eCell, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub] at hadj ⊢
    omega

/-- **The half-turned setting.**  A pure-cell setting with the chart `χ` and the source `F` gives one
with the half-turned chart and the half-turned source, and the same mate `H`. -/
theorem CellsSetting.rotate {n : ℕ} {F H : Diagram} {χ : Chart} (h : CellsSetting n F H χ) :
    CellsSetting n (SkewGluing.rotate F) H χ.rotate := by
  obtain ⟨hχ, hH, hs, hn, hk⟩ := h
  refine ⟨SkewRibbonRecognition.Chart.isSourceMinimal_rotate hχ, hH,
    (cellSchur_rotate F).trans hs, ?_, hasInteriorTopology_rotate_cells hk⟩
  rw [← hn]
  exact Chart.card_rotate F

end SkewRestorationBash
