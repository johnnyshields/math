-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosPiChain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosPiChain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosPiChain.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBridgeENonzero
import SkewRibbonRecognition.Completion.PosPi
import SkewRibbonRecognition.Completion.PosLow

/-!
# The level-zero minors of a positive finer

For a positive case-(a) landing with phases `s, t`, over the fraction field of `Λ`: the determinant
`jtDet (B₊ ∪ B₋) (C₊ ∪ C₋)` of the level-zero system is nonzero, and so is the determinant after
the column `0` is replaced by `t` when `0 < t`.  Both factor over the marked and private blocks;
the marked factor of the second is the interlaced pair `(B₊, (Y_J ∩ [0, v]) ∖ {0})`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

section Pos

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

/-- The marked cut with the column `0` removed and `t` inserted is the whole window of `Y_J`
without `0`. -/
theorem pos_cutCp_swap (ht : 0 < t) :
    insert t ((cutCp μ t).erase 0) = ((betaY μ.E).filter (· < (μ.width : ℤ) + 1)).erase 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨-, hY1, -, -⟩ := ordinary_slots hl hc hph hW
  have hE := hl.1.1
  have htY : t ∈ betaY μ.E := (mem_betaY_iff_Yw hE t).2 ⟨ht0, by omega, hY1⟩
  ext x
  simp only [cutCp, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Int.lt_add_one_iff]
  constructor
  · rintro (rfl | ⟨h1, h2, h3, h4⟩)
    · exact ⟨by omega, htY, by omega⟩
    · exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    by_cases hx : x = t
    · exact Or.inl hx
    · exact Or.inr ⟨h1, h2, h3, hx⟩

/-- **The level-zero determinant** is nonzero. -/
theorem pos_levelZero_ne_zero :
    jtDet hΛ (cutBp μ ∪ cutBm μ) (cutCp μ t ∪ cutCm μ) ≠ 0 := by
  have hd := ordinaryNativeData hl hc hph hW
  rw [jtDet_union hΛ (fun x hx y hy => by
      have := (hd.hp x hx).2; have := (hd.hm y hy).1; omega)
    (fun x hx y hy => by
      have := (hd.hp' x hx).2; have := (hd.hm' y hy).1; omega)
    hd.hcp hd.hcm (fun x hx y hy => hΛ_of_neg (by
      have := (hd.hp x hx).2; have := (hd.hm' y hy).1; omega))]
  exact mul_ne_zero (ordinary_B_ne_zero hl hc hph hW) (ordinary_C_ne_zero hl hc hph hW)

/-- **The swapped level-zero determinant** (`0` replaced by `t`) is nonzero when `0 < t`. -/
theorem pos_levelZero_swap_ne_zero (ht : 0 < t) :
    jtDet hΛ (cutBp μ ∪ cutBm μ) (insert t ((cutCp μ t ∪ cutCm μ).erase 0)) ≠ 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hv1, -, -⟩ := mixed_heights hl
  have hd := ordinaryNativeData hl hc hph hW
  have h0 : (0 : ℤ) ∉ cutCm μ := fun hm => by
    have := (hd.hm' 0 hm).1; omega
  have hsplit : insert t ((cutCp μ t ∪ cutCm μ).erase 0) =
      insert t ((cutCp μ t).erase 0) ∪ cutCm μ := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem h0, Finset.insert_union]
  have hswap := pos_cutCp_swap hl hc hph hW ht
  have hcard : (insert t ((cutCp μ t).erase 0)).card = (cutBp μ).card := by
    have h0C : (0 : ℤ) ∈ cutCp μ t := by
      simp only [cutCp, Finset.mem_filter]
      exact ⟨zero_mem_betaY _, by omega, by omega⟩
    rw [Finset.card_insert_of_notMem (fun h' => (Finset.mem_filter.1
        (Finset.mem_of_mem_erase h')).2.2 rfl), Finset.card_erase_of_mem h0C]
    have := hd.hcp
    have hpos : 0 < (cutCp μ t).card := Finset.card_pos.mpr ⟨0, h0C⟩
    omega
  rw [hsplit, jtDet_union hΛ (fun x hx y hy => by
      have := (hd.hp x hx).2; have := (hd.hm y hy).1; omega)
    (fun x hx y hy => by
      have h1 : x ∈ insert t ((cutCp μ t).erase 0) := hx
      rw [hswap] at h1
      have := (Finset.mem_filter.1 (Finset.mem_of_mem_erase h1)).2
      have := (hd.hm' y hy).1; omega)
    hcard.symm hd.hcm (fun x hx y hy => hΛ_of_neg (by
      have := (hd.hp x hx).2; have := (hd.hm' y hy).1; omega))]
  refine mul_ne_zero ?_ (ordinary_C_ne_zero hl hc hph hW)
  have e1 : cutBp μ = (betaX μ.E).filter (· < (μ.width : ℤ) + 1) := by
    ext x; simp [cutBp, Int.lt_add_one_iff]
  rw [hswap, e1]
  obtain ⟨hc1, hcount⟩ := ordinary_counts hE (q := (μ.width : ℤ) + 1) (n := 0) (by omega)
    (by omega) (by simpa using hv1) (zero_mem_betaY _) (by omega)
  exact jtDet_ne_zero_of_interlaced _ _ hc1.symm hcount

end Pos

end SkewRibbonRecognition
