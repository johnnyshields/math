/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/HeadPop.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.AtMostTwoAssembly
import SkewRestorationClock.Operators.TiedMateCuts

/-!
# The populations of the initial and terminal heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`): "The initial and terminal populations are `w + 2`, `w` by the unit cuts."

The number of elements of the support pair of the head `j` is `w + 1` plus the sum of `Y - X` over the
head (`card_headSupp`).  A cut of the proper board is the height `1` of the closed word
(`height_of_isCut`), so the head `0` has the sum `H(w) = 1` and the head `M` the sum
`H(N) - H(M p - 1) = -1` (`card_headSupp_zero_sub_last`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

/-- Transport of a cut along an equality of spans. -/
theorem isCut_cast {n n' : ℕ} (hm : n = n') (L : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField)
    {d : ℕ} : IsCut (hm ▸ L) d ↔ IsCut L d := by
  subst hm; exact Iff.rfl

theorem card_headSupp {B : Diagram} (hword : ∀ k, (wordX B k = 0 ∨ wordX B k = 1) ∧
    (wordY B k = 0 ∨ wordY B k = 1)) (p w j : ℕ) :
    ((headSupp B p w j).card : ℤ) =
      (w + 1 : ℤ) + ∑ r ∈ Finset.range (w + 1), (wordY B (j * p + r) - wordX B (j * p + r)) := by
  classical
  have h01 : ∀ (ℓ : Label) k, support (wordX B) (wordY B) ℓ k = 0 ∨
      support (wordX B) (wordY B) ℓ k = 1 := fun ℓ k => by
    have := hword k
    cases ℓ <;> simp only [support] <;> omega
  have hc : ((headSupp B p w j).card : ℤ) =
      ∑ a ∈ (Finset.univ : Finset Label) ×ˢ Finset.range (w + 1),
        support (wordX B) (wordY B) a.1 (j * p + a.2) := by
    unfold headSupp
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases h01 a.1 (j * p + a.2) with h | h <;> simp [h]
  rw [hc, Finset.sum_product]
  have : ∀ r, ∑ ℓ : Label, support (wordX B) (wordY B) ℓ (j * p + r) =
      1 + (wordY B (j * p + r) - wordX B (j * p + r)) := fun r => by
    have := Fintype.sum_equiv (Equiv.refl Label) (fun ℓ => support (wordX B) (wordY B) ℓ (j * p + r))
      (fun ℓ => support (wordX B) (wordY B) ℓ (j * p + r)) (fun _ => rfl)
    rw [show (Finset.univ : Finset Label) = {Label.X, Label.Y} from rfl, Finset.sum_pair (by simp)]
    simp only [support]; ring
  rw [Finset.sum_comm]
  simp only [this, Finset.sum_add_distrib]
  simp

/-- **The populations `w + 2`, `w` of the initial and terminal heads** (`hpop` of
`atMostTwoVary_of_inclusions`): from the cuts of the mate at `w + 1` and `M p`. -/
theorem headSupp_pop {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {M' : ℕ} (hM' : span χ.D = M' + 1) :
    (headSupp PH.cells p χ.ω.width 0).card =
      (headSupp PH.cells p χ.ω.width (M' + 1)).card + 2 := by
  obtain ⟨hm, hcutJ, hcutI⟩ := chart_cuts_all hχ hF hD PF PH v hFeq hS
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hspanPF : Prof.span PF = (M' + 1) * p + χ.ω.width := by
    have : Prof.span PF = span χ.D * p + χ.ω.width := by
      rw [← hspanF, hFeq, SkewGluing.span_translate]
      unfold Prof.span
      exact (Prof.span_cells (P := PF)).symm
    rw [this, hM']
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hN : SkewGluing.span PH.cells = (M' + 1) * p + χ.ω.width := by
    rw [← hsp, Prof.span_cells]; exact hspanPF
  have hNP : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [← hN]; exact (Prof.span_cells (P := PH)).symm
  have hword : ∀ k, (wordX PH.cells k = 0 ∨ wordX PH.cells k = 1) ∧
      (wordY PH.cells k = 0 ∨ wordY PH.cells k = 1) := fun k =>
    ⟨by rw [Prof.wordX_cells]; split_ifs <;> simp, by rw [Prof.wordY_cells]; split_ifs <;> simp⟩
  have hpos : 1 ≤ (M' + 1) * p := by nlinarith
  have c0 : IsCut (Prof.properPaddedInverse PH) (χ.ω.width + 1) := by
    have := (isCut_cast hm _).mp (hcutI 0 (by omega)).2.1
    simpa [add_assoc] using this
  have cM : IsCut (Prof.properPaddedInverse PH) ((M' + 1) * p) :=
    (isCut_cast hm _).mp (hcutJ (M' + 1) (by omega)).2.1
  have h0 := height_of_isCut PH (q := χ.ω.width + 1) (by omega) (by omega) c0
  have hM1 := height_of_isCut PH (q := (M' + 1) * p) hpos (by omega) cM
  have hsp0 := heightB_span PH.isConnectedSkew_cells
  simp only [heightB, wordHeight] at h0 hM1 hsp0
  simp only [Nat.add_sub_cancel] at h0
  rw [Nat.sub_add_cancel hpos] at hM1
  rw [hN] at hsp0
  have e0 := card_headSupp hword p χ.ω.width 0
  have eM := card_headSupp hword p χ.ω.width (M' + 1)
  have s1 : ∑ r ∈ Finset.range (χ.ω.width + 1),
      (wordY PH.cells (0 * p + r) - wordX PH.cells (0 * p + r)) =
      ∑ i ∈ Finset.range (χ.ω.width + 1), (wordY PH.cells i - wordX PH.cells i) := by simp
  have s2 := Finset.sum_range_add (fun i => wordY PH.cells i - wordX PH.cells i)
    ((M' + 1) * p) (χ.ω.width + 1)
  rw [s1, h0] at e0
  rw [show (M' + 1) * p + (χ.ω.width + 1) = (M' + 1) * p + χ.ω.width + 1 by ring, hsp0, hM1] at s2
  have : ((headSupp PH.cells p χ.ω.width 0).card : ℤ) =
      ((headSupp PH.cells p χ.ω.width (M' + 1)).card : ℤ) + 2 := by linarith
  exact_mod_cast this

/-- **At most two labeled residues of the mate vary, from the head inclusions and the rank.**  As
`atMostTwoVary_of_inclusions` with the populations derived from the cuts (`headSupp_pop`). -/
theorem atMostTwoVary_of_incl {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p) {L M' : ℕ}
    (hL : p = χ.ω.width + 1 + L + 1) (hM' : span χ.D = M' + 1)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))
    (hrank : ((Finset.range (L + 1)).filter fun x =>
        wordY PH.cells (χ.ω.width + 1 + M' * p + x) = 1).card =
      ((Finset.range (L + 1)).filter fun x => wordY PH.cells (χ.ω.width + 1 + x) = 1).card)
    (hincl : ∀ j, 1 ≤ j → j < M' + 1 →
      headSupp PH.cells p χ.ω.width j ⊆ headSupp PH.cells p χ.ω.width 0 ∧
        headSupp PH.cells p χ.ω.width (M' + 1) ⊆ headSupp PH.cells p χ.ω.width j) :
    (diagramVariesSet PH.cells p).card ≤ 2 :=
  atMostTwoVary_of_inclusions hχ hF hD PF PH v hFeq hS hw2 hL hM' e he hweak hrank hincl
    (headSupp_pop hχ hF hD PF PH v hFeq hS hM')

end SkewRestorationClock.Ribbon
