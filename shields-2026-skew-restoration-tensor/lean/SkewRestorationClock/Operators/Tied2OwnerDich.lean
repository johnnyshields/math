/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2OwnerDich.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Oriented

/-!
# One reading of the mate owns the terminal copy

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "Orient toward its terminal owner".  `owner_dich_of_data`: for the color
`s` of span `d` with the data of `incl_all_of_data`, the mate pair has exactly one start of `s` at the
local position `w - d` of the initial head (`mate_terminal_sum_one`), so the plain or the turned
reading of the mate owns it (`owner_of_sum`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem owner_dich_of_data {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < χ.ω.width)
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    {CF IF CH IH : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eF c : Fin (Prof.span PF + 1)) : ℕ) < ((eF d : Fin (Prof.span PF + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span PF + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
      ((eH c : Fin (Prof.span PF + 1)) : ℕ) < ((eH d : Fin (Prof.span PF + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((eH c : Fin (Prof.span PF + 1)) : ℕ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    {s : Lambda} {d : ℕ} (hprime : Prime s) (hd0 : 0 < d) (hdw : d ≤ χ.ω.width)
    (hCS : ColorSpan s d)
    (hmax : ∀ d', d < d' → d' ≤ χ.ω.width →
      ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
        ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d')
    (hsrc0 : ∀ j, 1 ≤ j → j < span χ.D →
      startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1)
    (hor : t * p ∉ startsColor eF s) :
    (χ.ω.width - d ∈ startsColor eH s ∨ χ.ω.width - d ∈ startsColor (turnPair eH) s) := by
  classical
  obtain ⟨⟨b, a₀, R₀, hb, hlin, ι, hι⟩, hrowS, hmaxD, hsrc0D, himp⟩ := unique_end_loss_of_data hχ hF' hD
    PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH ht1 ht hprime hd0 hdw hCS hmax hsrc0
  have hcaps := uniqueCaps_of_data hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF eF heF hwF ht1 ht hprime
    hd0 hCS hrowS hmaxD hsrc0D hor
  obtain ⟨hR1, hR2, hR3⟩ := hcaps
  obtain ⟨hmM, hp1, hM, h0Fset, hχc⟩ := chart_loss_data hχ hF' PF PH v hFeq hS hm
  obtain ⟨hm', cutsF, cutsG, cutsH, cutsK⟩ := chart_cut_families hχ hF' hD PF PH v hFeq hS
  obtain ⟨CF0, IF0, CH0, IH0, hF0, hH0, h0F0, h0H0, hlF0, hlH0, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hF0
  subst e1 e2
  obtain ⟨e3, e4⟩ := padded_sel_unique hH hH0
  subst e3 e4
  have hMM : ∃ j', j' ≤ span χ.D ∧ span χ.D * p = j' * p := ⟨span χ.D, le_rfl, rfl⟩
  have hz0 : ∃ j', j' ≤ span χ.D ∧ (0 : ℕ) = j' * p := ⟨0, Nat.zero_le _, by simp⟩
  have hcut1 : ∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < χ.ω.width + 1 :=
    balanced_of_isCut heF hwF hF (by simpa using (cutsF 0 ⟨0, Nat.zero_le _, by simp⟩).2)
  have hcutM : ∀ c' : CF, ((c' : Fin (Prof.span PF + 1)) : ℕ) < span χ.D * p →
      ((eF c' : Fin (Prof.span PF + 1)) : ℕ) < span χ.D * p :=
    balanced_of_isCut heF hwF hF (cutsF _ ⟨span χ.D, le_rfl, rfl⟩).1
  -- one start at `c` in the source pair of the initial head
  have hcM : span χ.D * p ∉ startsColor eF s := by
    intro h
    have := (hR2 0 (Nat.zero_le _)).mp (by simpa using h)
    obtain ⟨hh, -⟩ := this
    obtain ⟨c0, -, hc0⟩ := (mem_startsColor eF s 0).mp hh
    have h2 := c0.2
    have h3 : (c0 : Fin (Prof.span PF + 1)) = 0 := Fin.ext (by simpa using hc0)
    rw [h3] at h2
    exact h0F0 h2
  have hsrcc : startInd (startsColor eF s) p 0 (χ.ω.width - d) +
      startInd (startsColor (turnPair eF) s) p 0 (χ.ω.width - d) = 1 := by
    have t1 := turn_indicator heF hwF hprime hCS (i := 0) (j := span χ.D) (p := p) (w := χ.ω.width)
      (by omega) (by omega) hcutM (l := χ.ω.width - d) (by omega)
    simp only [zero_mul, zero_add] at t1
    have x1 : χ.ω.width - d ∈ startsColor (turnPair eF) s ↔ span χ.D * p ∈ startsColor eF s := by
      rw [t1]; simp
    unfold startInd
    simp only [zero_mul, zero_add]
    rw [if_pos hR1, if_neg (fun h => hcM (x1.mp h))]; norm_num
  -- one start at `c` in the initial head of the mate pair, then the unique owner
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F0 hlF0
  have hsum := mate_terminal_sum_one (M := span χ.D) (σ := d) (c := χ.ω.width - d) (w := χ.ω.width)
    (p := p) heH hwH hH h0H0 hlH0 heF hwF hF h0F0 hlF0 hχc hmM (by omega) (by
      have := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega); omega)
    (cutsH _ hMM).1 (cutsK _ hMM).1 (cutsF _ hMM).1 (cutsG _ hMM).1
    (by simpa using (cutsH 0 hz0).2) (by simpa using (cutsK 0 hz0).2)
    (by simpa using (cutsF 0 hz0).2) (by simpa using (cutsG 0 hz0).2)
    (exists_variation (Prof.span PF)) (bb' := b) hb (by omega) hlin hprime.irreducible ι hι hCS
    (fun y hy => (hR3 y hy).1) (fun y hy => (hR3 y hy).2) hsrcc
  exact owner_of_sum hsum

end SkewRestorationClock.Operators
