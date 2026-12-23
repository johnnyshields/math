-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplEndpointS.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplEndpointS.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplEndpointS.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplSConv
import SkewRibbonRecognition.Comparison.SplPureBlocks2
import SkewRibbonRecognition.Comparison.SplHPG
import SkewRibbonRecognition.Cofaces.OrdPinWire2

/-!
# The coefficient identity `S` at a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: at a landing with an
original mark and the current equality, the ordinary data (first grade, wave currents, whole data,
killing relations, the pure blocks from `LandingHNonzero`) gives the chart skew sum
(`chart_skew_sum`), hence `EndpointS` (`endpointS_of_chart`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {L : LandingData}

set_option maxHeartbeats 1600000 in
/-- **`EndpointS` at a landing with an original mark and the current equality.** -/
theorem endpointS_of_chart (o : OriginalMark L) (hcurE : CurrentEq L) (hc : L.μ.case = .a)
    (hW : L.μ.W.Nonempty) (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hwv : L.w < L.μ.width)
    (hH : LandingHNonzero L L.μ.width) : EndpointS L := by
  classical
  have hph' : L.μ.HasPhases (L.μ.width : ℤ) ((0 : ℕ) : ℤ) := Or.inr ⟨hW, hph⟩
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have Hb := emptyBaselineHyp_of_current o hcurE hc hph'
  have hcur : LandingWaveCurrents L L.μ.width 0 μ := landingWaveCurrents_of_first Hb μ hfirst
  have bd := ordinary_landing_bundle o hc hph' μ hμ hfirst hcur
  have nl := natListFacts hc hph'
  have d := wholeData_ordinary_landing o hc hph' μ hμ hfirst hcur
  have hk := fineKilling_ordinary_landing o hc hph' μ hμ hfirst hcur
  obtain ⟨hPP, hGG⟩ := fineA_PPGG_zero_ordinary Hb d hk hH
  obtain ⟨hs1, -⟩ := ordWords L.legal hW hc hph
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hT := fun o' => twistConst_fineF_zero' bd (by omega : 1 ≤ L.μ.width) hPP hGG
    (by omega : L.δ + ((0 : ℕ) : ℤ) ≤ (L.μ.width : ℤ)) o'
  set B := listOf (landingRows L) (landingRows L).card with hBdef
  set C := listOf (landingColsOrd L 0) (landingRows L).card with hCdef
  have hrM : 3 ≤ L.M := L.span_ge
  have hA1 : ∀ o j j', partialField (inFine L j') (fineA 0 L.μ.period.toNat L.μ.width L.δ B C o j)
      = 0 := fun o j j' => bd.fb.hess o j j'
  have hOut : ∀ m : ℤ, 2 ≤ m → m ≤ L.M → ∀ i j, partialField (inFine L j)
      (fineF L 0 L.μ.period.toNat L.μ.width L.δ B C m i) = 0 := fun m h2 hm i j => by
    rcases hm.lt_or_eq with h' | h'
    · exact bd.fb.mid m h2 h' i j
    · rw [h', bd.fb.top i, map_zero]
  have hF2 : ∀ o j, partialField (inFine L j)
      (fineF L 0 L.μ.period.toNat L.μ.width L.δ B C 2 o) = 0 :=
    fun o j => hOut 2 le_rfl (by exact_mod_cast (by omega : 2 ≤ L.M)) o j
  have hBX : ∀ b, B b ∈ betaX L.μ.E := fun b => by
    rw [hBdef, ← nl.hB b]; exact (ordinary_pin_list_hyps nl).1 b
  have hCY : ∀ y : ℤ, y ∈ betaY L.μ.E → 0 ≤ y → y < L.μ.period.toNat → y ≠ ((0 : ℕ) : ℤ) →
      ∃ c, C c = y := fun y hy h0 hr ht => by
    obtain ⟨c, hc'⟩ := (ordinary_pin_list_hyps nl).2 y hy h0 hr ht
    exact ⟨c, by rw [hCdef, ← nl.hC c]; exact hc'⟩
  have key := chart_skew_sum hk d bd.lists bd.hD bd.hin bd.mates bd.hs hF2 hA1 bd.hb
    (Nat.zero_le _) hBX hCY (fun p => landing_hpP hc hW hph hwv p) hT
  -- the native lists
  have hBi : Function.Injective (fun b => (natRows L b : ℤ)) :=
    fun a b h => nl.hBinj (by simpa using h)
  have hCi : Function.Injective (fun c => (natCols L 0 c : ℤ)) :=
    fun a b h => nl.hCinj (by simpa using h)
  have hBn : ∀ x, x ∈ Finset.univ.image (fun b => (natRows L b : ℤ)) ↔
      x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period := by
    intro x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, _, rfl⟩
      have := (nl.hρ _).mpr ⟨b, rfl⟩
      simp only [nativeRows, Finset.mem_filter] at this
      exact ⟨this.1, betaX_pos this.1, this.2⟩
    · rintro ⟨hx, -, hlt⟩
      obtain ⟨i, hi⟩ := (nl.hρ x).mp (by
        simp only [nativeRows, Finset.mem_filter]; exact ⟨hx, hlt⟩)
      exact ⟨i, Finset.mem_univ _, hi⟩
  have hCn : ∀ y, y ∈ Finset.univ.image (fun c => (natCols L 0 c : ℤ)) ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ 0 := by
    intro y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨c, _, rfl⟩
      have := (nl.hκ _).mpr ⟨c, rfl⟩
      simp only [nativeCols, Finset.mem_erase, Finset.mem_filter, Nat.cast_zero] at this
      obtain ⟨hne, hy, hlt⟩ := this
      obtain ⟨i, hi⟩ := Endpoints.mem_betaY_iff.mp hy
      exact ⟨hy, by rw [← hi]; exact (cellProfile L.μ.E).2.zeta_nonneg i, hlt, hne⟩
    · rintro ⟨hy, -, hlt, hne⟩
      obtain ⟨i, hi⟩ := (nl.hκ y).mp (by
        simp only [nativeCols, Finset.mem_erase, Finset.mem_filter, Nat.cast_zero]
        exact ⟨hne, hy, hlt⟩)
      exact ⟨i, Finset.mem_univ _, hi⟩
  have en : (fun b => (natRows L b : ℤ)) = B := funext nl.hB
  have ec : (fun c => (natCols L 0 c : ℤ)) = C := funext nl.hC
  have e1 : ∀ o' : OutIn L, fineMap L (coordElt (inFine L o')) = coordElt (inCoord L o') := by
    intro o'; rw [fineMap_coordElt]; rcases o' with p | g <;> rfl
  have hchart : ∑ o' : OutIn L, coordElt (inCoord L o') *
        wholeResp L L.μ.width 0 L.δ (fun b => (natRows L b : ℤ)) (fun c => (natCols L 0 c : ℤ)) 1 o'
      = ∑ g : OutsideG L.μ.E L.μ.width,
          if (L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0 then
            coordElt (landingGC L g) * clockElt L L.μ.width else 0 := by
    rw [en, ec]
    simp only [e1] at key
    rw [key, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : (L.μ.period.toNat : ℤ) + ((0 : ℕ) : ℤ) - (g.val.toNat : ℤ) + L.δ = 0
    · rw [if_pos hg, if_pos hg, map_mul, fineMap_coordElt]; rfl
    · rw [if_neg hg, if_neg hg, map_zero]
  obtain ⟨Gp, hGp, hid⟩ := skew_push hc hW hph _ _ hBi hCi hBn hCn hwv hchart
  exact endpointS_of_push hc hW hph hwv Gp hGp hid

end SkewRibbonRecognition
