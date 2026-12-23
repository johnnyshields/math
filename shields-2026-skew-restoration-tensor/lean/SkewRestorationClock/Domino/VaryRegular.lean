/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryRegular.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryAssemble
import SkewRestorationClock.Domino.VaryCountWords
import SkewRestorationClock.Domino.SmallerSlots
import SkewRestorationClock.Domino.CeilReach
import SkewRestorationClock.Domino.Register

/-!
# `RegularVaries`: at most two labeled residues vary, from regular individual levels

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two actual caps» (`lem:smaller`): "Only
two labeled residues can vary".

`regularVaries_of (hThm : ThmPitch) : RegularVaries`: the individual regularity of the four
operators gives, for the strip `S₁` of the source parent and the strip `S₂` of its half-turn, the
one-strip results on `[0, 2p)` of `VaryHeadWords`, `VaryWordsGap`, `VaryCountWords`; these are
assembled by `varyBands_of_halves` and `card_varies_le_two`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **`RegularVaries` from `thm:pitch`.** -/
theorem regularVaries_of (hThm : ThmPitch) : RegularVaries := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hreg
  obtain ⟨hχ, -, -⟩ := ctx.base.pair
  have hq3 := ctx.setting
  have hp2 : 2 ≤ p := hq3.hp
  have hw : w < p := hq3.hw
  have hqpos : 0 < q := by have := hq3.hq; omega
  have hqlt : q < p := hq3.hqp
  have hqd : q ∣ p := hq3.hqd
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hspanPF : Prof.span PF = 2 * p + w := ctx.spanF
  have hNF : span χ.parent = 2 * p + w := by
    have h1 := span_cellProfile hFc
    rw [ctx.base.hcF] at h1
    exact h1.symm.trans hspanPF
  have hVF := varies_le_two hThm hχ
  have hrF := isConnectedSkew_rotate hFc
  have hVrF : (diagramVariesSet (rotate χ.parent) p).card ≤ 2 :=
    (card_varies_rotate hFc (by omega) (by omega)).trans hVF
  have hNrF : span (rotate χ.parent) = 2 * p + w := by rw [span_rotate]; exact hNF
  have hcF := ctx.base.hcF
  have hcrF := cellProfile_rotate hFc
  rw [hcF] at hcrF
  -- the cuts at `p`
  have hcutF : heightB PF.cells (p - 1) = 1 := by
    have h1 := (domino_word_facts hFc hp2 hw hNF hVF).2.1
    have e := heightB_cellProfile hFc (k := p - 1) (by omega)
    rw [hcF] at e
    exact e.trans h1
  have hcutR : heightB PF.rotate.cells (p - 1) = 1 := by
    have h1 := (domino_word_facts hrF hp2 hw hNrF hVrF).2.1
    have e := heightB_cellProfile hrF (k := p - 1) (by rw [span_rotate]; omega)
    rw [hcrF] at e
    exact e.trans h1
  -- the strips
  obtain ⟨hhd1, hhd2, -, -⟩ := strip_headData ctx
  obtain ⟨T₃, T₄, hcan, -⟩ := ctx.strips
  obtain ⟨⟨hU, hL1, hL2, -, -⟩, -⟩ := hcan
  have hSU1 : S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries := hU.1
  have hSU2 : S₂.U = unitU (Prof.span PF.rotate) (Prof.properPaddedInverse PF.rotate) jtSeries :=
    hU.2.1.trans (unitU_rotate PF).symm
  have hL1' : IsPaddedInverse (phaseMat p jtSeries) S₁.L (neutralC PF p) (neutralI PF p) := by
    rw [hcF] at hL1; exact hL1
  have hL2' : IsPaddedInverse (phaseMat p jtSeries) S₂.L (neutralC PF.rotate p)
      (neutralI PF.rotate p) := by
    rw [hcrF] at hL2; exact hL2
  have hreg1 : ∀ a, a < p → RegularLevel q w (indOp S₁ S₁ S₂) (-(a : ℤ)) :=
    fun a ha => hreg _ (mem_fourOps_iff.mpr (Or.inl rfl)) a ha
  have hreg2 : ∀ a, a < p → RegularLevel q w (indOp S₂ S₁ S₂) (-(a : ℤ)) :=
    fun a ha => hreg _ (mem_fourOps_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))) a ha
  have hm1 : 2 * p ≤ Prof.span PF := by omega
  have hspR : Prof.span PF.rotate = Prof.span PF := span_rotate_eq PF
  have hm2 : 2 * p ≤ Prof.span PF.rotate := by omega
  -- the one-strip results
  have R1 : HalfResults p q (w % q) (wordX PF.cells) (wordY PF.cells) := by
    refine ⟨fun i j hi hj hij hg => ?_, fun i hi hr => ?_, fun k hk => ?_, ?_⟩
    · have := words_gap_of_strip PF hqpos hqd hw hm1 hcutF hSU1 hL1' hhd1 hreg1 i j hi hj hij hg
      exact this
    · exact words_up_of_strip PF hqpos hqd hw hm1 hcutF hSU1 hL1' hhd1 hreg1 i hi hr
    · exact words_link_of_strip PF (by omega) hm1 hcutF hSU1 hL1' k hk (S₁ := S₁) (S₂ := S₂)
    · exact head_support_count (height_cut_of_strip PF hqpos hqd hqlt hw hm1 hcutF hSU1 hL1'
        hhd1 hreg1)
  have R2 : HalfResults p q (w % q) (wordX PF.rotate.cells) (wordY PF.rotate.cells) := by
    refine ⟨fun i j hi hj hij hg => ?_, fun i hi hr => ?_, fun k hk => ?_, ?_⟩
    · exact words_gap_of_strip PF.rotate hqpos hqd hw hm2 hcutR hSU2 hL2' hhd2 hreg2 i j hi hj
        hij hg
    · exact words_up_of_strip PF.rotate hqpos hqd hw hm2 hcutR hSU2 hL2' hhd2 hreg2 i hi hr
    · exact words_link_of_strip PF.rotate (by omega) hm2 hcutR hSU2 hL2' k hk (S₁ := S₁) (S₂ := S₂)
    · exact head_support_count (height_cut_of_strip PF.rotate hqpos hqd hqlt hw hm2 hcutR hSU2
        hL2' hhd2 hreg2)
  -- arithmetic of the span
  obtain ⟨c, hc⟩ := hqd
  have hNmod : (2 * p + w) % q = w % q := by
    have : 2 * p + w = q * (2 * c) + w := by rw [hc]; ring
    rw [this, Nat.mul_add_mod]
  have hNM : 2 * p + w = ((2 * p + w) / q) * q + w % q := by
    have := Nat.div_add_mod' (2 * p + w) q
    rw [hNmod] at this
    exact this.symm
  have hwa : w % q < q := Nat.mod_lt _ hqpos
  have hrot := fun j (hj : j ≤ Prof.span PF) => rot_words PF hj
  have hconn := PF.isConnectedSkew_cells
  have hVB := varyBands_of_halves (N := 2 * p + w) (M := (2 * p + w) / q) (p := p) (q := q)
    (a := w % q) (w := w) (X := wordX PF.cells) (Y := wordY PF.cells)
    (X' := wordX PF.rotate.cells) (Y' := wordY PF.rotate.cells) hqpos hwa ⟨c, hc⟩ hqlt hw rfl rfl
    hNM (fun i _ => wordY_01 hconn i) (fun i _ => wordX_01 hconn i)
    (fun j hj => (hrot j (by omega)).1.trans (by rw [hspanPF]))
    (fun j hj => (hrot j (by omega)).2.trans (by rw [hspanPF])) R1 R2
    (head_support_count (height_cut_of_strip PF.rotate hqpos ⟨c, hc⟩ hqlt hw hm2 hcutR hSU2 hL2'
      hhd2 hreg2))
  have hcard := card_varies_le_two hVB
  have hwx : wordX χ.parent = wordX PF.cells := funext fun k => by
    have := wordX_cellProfile hFc k
    rw [hcF] at this
    exact this
  have hwy : wordY χ.parent = wordY PF.cells := funext fun k => by
    have := wordY_cellProfile hFc k
    rw [hcF] at this
    exact this
  unfold diagramVariesSet
  rw [hNF, hwx, hwy]
  exact hcard

end SkewRestorationClock.Domino
