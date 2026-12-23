/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2CaseSplit.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2SrcColor

/-!
# The case split of the nonspanning heads, and the tied branch of `RibbonSelIncl`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, nonspanning heads): "Call the span and color of a component at local position zero its
initial signature.  A unit has span zero; assign span `-1` to absence.  Let `d` be the largest such span
on the source over the two reads" and "If a largest signature occurs just once in the pair ...  It remains
to treat coincident positive signatures".

`ReadSig L a d`: the component `[0, d]` at local position zero of the read with proper board `L` at the
window start `a`: a cut at `a + d + 1` and a nonzero corner of the window block `[a, a + d]` (a spanning
window).  `readSig_unique`: a read has at most one initial signature, since a cut inside a window kills its
corner.  `nonspanning_cases`: of the two reads, either neither has a signature of positive span, or the
largest signatures coincide (`TiedSig`: the same span `d`, equal corners), or a largest signature occurs
just once in the pair (`LargestOnce`).  `ribbonSelIncl_tied_branch` is the tied branch of
`RibbonSelIncl` over the case hypothesis `TiedSig` at one internal head.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- The initial signature of span `d` of the read with proper board `L` at the window start `a`. -/
def ReadSig {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (a d : ℕ) : Prop :=
  IsCut L (a + (d + 1)) ∧ blk L a a (d + 1) 0 (Fin.last d) ≠ 0

/-- A read has at most one initial signature. -/
theorem readSig_unique {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {a d d' : ℕ}
    (h : ReadSig L a d) (h' : ReadSig L a d') : d = d' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h'.2 (blk_corner_zero_of_cut L h.1 (by omega) (by omega))
  · exact h.2 (blk_corner_zero_of_cut L h'.1 (by omega) (by omega))

/-- Some initial signature of positive span at most `w`. -/
def HasPosSig {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (a w : ℕ) : Prop :=
  ∃ d, 0 < d ∧ d ≤ w ∧ ReadSig L a d

/-- The two largest signatures coincide: the same positive span and the same corner. -/
def TiedSig {m : ℕ} (Lp Lm : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (a w : ℕ) : Prop :=
  ∃ d, 0 < d ∧ d ≤ w ∧ ReadSig Lp a d ∧ ReadSig Lm a d ∧
    blk Lp a a (d + 1) 0 (Fin.last d) = blk Lm a a (d + 1) 0 (Fin.last d)

/-- A largest signature of positive span occurs just once in the pair. -/
def LargestOnce {m : ℕ} (Lp Lm : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (a w : ℕ) : Prop :=
  ∃ d, 0 < d ∧ d ≤ w ∧ (ReadSig Lp a d ∨ ReadSig Lm a d) ∧
    (∀ d', d < d' → d' ≤ w → ¬ ReadSig Lp a d' ∧ ¬ ReadSig Lm a d') ∧
    ¬ (ReadSig Lp a d ∧ ReadSig Lm a d ∧
      blk Lp a a (d + 1) 0 (Fin.last d) = blk Lm a a (d + 1) 0 (Fin.last d))

/-- **The case split of the nonspanning heads.** -/
theorem nonspanning_cases {m : ℕ} (Lp Lm : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (a w : ℕ) :
    (¬ HasPosSig Lp a w ∧ ¬ HasPosSig Lm a w) ∨ TiedSig Lp Lm a w ∨ LargestOnce Lp Lm a w := by
  by_cases hp : HasPosSig Lp a w <;> by_cases hm : HasPosSig Lm a w
  · obtain ⟨d, hd0, hdw, hd⟩ := hp
    obtain ⟨e, he0, hew, he⟩ := hm
    by_cases hde : d = e
    · subst hde
      by_cases hc : blk Lp a a (d + 1) 0 (Fin.last d) = blk Lm a a (d + 1) 0 (Fin.last d)
      · exact Or.inr (Or.inl ⟨d, hd0, hdw, hd, he, hc⟩)
      · refine Or.inr (Or.inr ⟨d, hd0, hdw, Or.inl hd, ?_, fun h => hc h.2.2⟩)
        intro d' h1 h2
        exact ⟨fun h => by have := readSig_unique hd h; omega,
          fun h => by have := readSig_unique he h; omega⟩
    · rcases lt_or_gt_of_ne hde with hlt | hlt
      · refine Or.inr (Or.inr ⟨e, he0, hew, Or.inr he, ?_, fun h => hde (readSig_unique hd h.1)⟩)
        intro d' h1 h2
        exact ⟨fun h => by have := readSig_unique hd h; omega,
          fun h => by have := readSig_unique he h; omega⟩
      · refine Or.inr (Or.inr ⟨d, hd0, hdw, Or.inl hd, ?_,
          fun h => hde (readSig_unique hd h.1 ▸ readSig_unique he h.2.1 ▸ rfl)⟩)
        intro d' h1 h2
        exact ⟨fun h => by have := readSig_unique hd h; omega,
          fun h => by have := readSig_unique he h; omega⟩
  · obtain ⟨d, hd0, hdw, hd⟩ := hp
    refine Or.inr (Or.inr ⟨d, hd0, hdw, Or.inl hd, ?_, fun h => hm ⟨d, hd0, hdw, h.2.1⟩⟩)
    intro d' h1 h2
    exact ⟨fun h => by have := readSig_unique hd h; omega,
      fun h => hm ⟨d', by omega, h2, h⟩⟩
  · obtain ⟨d, hd0, hdw, hd⟩ := hm
    refine Or.inr (Or.inr ⟨d, hd0, hdw, Or.inr hd, ?_, fun h => hp ⟨d, hd0, hdw, h.1⟩⟩)
    intro d' h1 h2
    exact ⟨fun h => hp ⟨d', by omega, h2, h⟩,
      fun h => by have := readSig_unique hd h; omega⟩
  · exact Or.inl ⟨hp, hm⟩

/-- **The tied branch of `RibbonSelIncl`** over the case hypothesis `TiedSig`, at one internal head:
the largest signatures of the two source reads coincide at a positive span `d ≤ w`, and no internal head
of the mate spans. -/
theorem ribbonSelIncl_tied_branch {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ}
    (PF PH : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {M' t : ℕ}
    (hM' : span χ.D = M' + 1) (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
    (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    (hT : TiedSig (Prof.properPaddedInverse PF) (antiT (Prof.properPaddedInverse PF)) (t * p)
      χ.ω.width) :
    (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width (j * p) hw0 hws (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH))) ∧
      (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width ((M' + 1 - j) * p) hw0 hws
          ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding)) := by
  obtain ⟨d, hd0, hdle, ⟨hcp, hsa⟩, ⟨hcm, hsb⟩, hcol⟩ := hT
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have htp : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
  have hMt : (t + 1) * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht
  have hMt1 : (t + 1) * p = t * p + p := by ring
  have hq : t * p + (d + 1) ≤ Prof.span PF := by omega
  have hsigH := source_heights_of_mate_cuts PF PF rfl rfl (q := t * p + (d + 1)) (by omega) hq hcp hcm
  rw [show t * p + (d + 1) - 1 = t * p + d by omega] at hsigH
  exact ribbonSelIncl_of_tied_case hchart hF' hD PF PH v hFeq hS hm hM' hw0 ht1 ht hd0 hdle hnosp
    hsigH hsa hsb hcol

end SkewRestorationClock.Operators
