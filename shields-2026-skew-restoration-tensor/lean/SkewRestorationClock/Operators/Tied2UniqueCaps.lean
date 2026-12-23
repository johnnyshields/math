/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2UniqueCaps.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2UniqueEnd
import SkewRestorationClock.Operators.UniqueEndOwner
import SkewRestorationClock.Ribbon.SourceShape

/-!
# `lem:unique-end`: the initial and terminal caps of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`), first sentences of the proof: "Fix any such color, and put `c = w - d > 0`.
The paired source heads have one terminal occurrence on `[c, w]`, unchanged in the initial caps: clipping
alters only the first component and cannot create this largest span.  Orient toward its terminal owner."

`UniqueCaps e LF s p M w σ` is that sentence for the color `s` of span `σ`, `c = w - σ`, on the plain source
board with pairing `e` and proper inverse `LF`:

* (R1) `c` is a start of `s` in the initial head: `c ∈ startsColor e s`;
* (R2) the terminal head is the initial head without the copy at `c`:
  `M p + y ∈ startsColor e s ↔ (y ∈ startsColor e s ∧ y ≠ c)` for `y ≤ w`;
* (R3) the bare first rows of the source head `M` vanish above `σ`, in both readings.

None of the three follows from the chart cuts at `j p` and `j p + w + 1` and the equal internal heads: the initial
and terminal heads differ from the neutral heads by the two slot phases and the clipped column `0` and row `N`,
and the paper asserts the comparison in one sentence.  `unique_end_loss_of_caps` is
`unique_end_loss_of_largestOnce` with `hsrcShape` derived from (R1), (R2) (`srcShape_of_terminal`) and `huniq`
from (R1), (R2), (R3) (`mate_terminal_sum_one`, `huniq_of_sum`); the orientation (the plus mate reading
owns `c`) stays a hypothesis.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The caps of the source for a color `s` of span `σ`** (the paper's "unchanged in the initial caps"). -/
def UniqueCaps {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I)
    (LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (s : Lambda) (p M w σ : ℕ) : Prop :=
  (w - σ ∈ startsColor e s) ∧
    (∀ y, y ≤ w → (M * p + y ∈ startsColor e s ↔ (y ∈ startsColor e s ∧ y ≠ w - σ))) ∧
    (∀ y : Fin (w + 1), σ < (y : ℕ) →
      blk LF (M * p) (M * p) (w + 1) 0 y = 0 ∧
        blk (antiT LF) (M * p) (M * p) (w + 1) 0 y = 0)

/-- **`lem:unique-end` from the caps of the source and the orientation.** -/
theorem unique_end_loss_of_caps {F : Diagram} {χ : Chart} {p : ℕ}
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
    (hLO : LargestOnce (Prof.properPaddedInverse PF) (antiT (Prof.properPaddedInverse PF)) (t * p)
      χ.ω.width) :
    ∃ (s : Lambda) (d : ℕ), Prime s ∧ 0 < d ∧ d ≤ χ.ω.width ∧ ColorSpan s d ∧
      (∀ t', (∃ j, 1 ≤ j ∧ j < span χ.D ∧ t' = j * p) → ∀ y : Fin (χ.ω.width + 1), d < (y : ℕ) →
        blk (Prof.properPaddedInverse PF) t' t' (χ.ω.width + 1) 0 y = 0 ∧
          blk (antiT (Prof.properPaddedInverse PF)) t' t' (χ.ω.width + 1) 0 y = 0) ∧
      (∀ d', d < d' → d' ≤ χ.ω.width →
        ¬ ReadSig (Prof.properPaddedInverse PF) (t * p) d' ∧
          ¬ ReadSig (antiT (Prof.properPaddedInverse PF)) (t * p) d') ∧
      (∀ j, 1 ≤ j → j < span χ.D →
        startInd (startsColor eF s) p j 0 + startInd (startsColor (turnPair eF) s) p j 0 = 1) ∧
      (UniqueCaps eF (Prof.properPaddedInverse PF) s p (span χ.D) χ.ω.width d →
        χ.ω.width - d ∈ startsColor eH s →
        ∀ i < span χ.D, ∀ l ∈ Finset.range (χ.ω.width + 1),
          ¬ (i = span χ.D - 1 ∧ l = χ.ω.width - d) →
          startInd (startsColor eH s) p (i + 1) l = startInd (startsColor eH s) p i l) := by
  classical
  obtain ⟨s, d, hprime, hd0, hdw, hCS, ⟨b, a₀, R₀, hb, hlin, ι, hι⟩, hrowS, hmax, hsrc0, himp⟩ :=
    unique_end_loss_of_largestOnce hχ hF' hD PF PH v hFeq hS hm hw0 hnosp hF hH eF eH heF hwF heH hwH
      ht1 ht hLO
  refine ⟨s, d, hprime, hd0, hdw, hCS, hrowS, hmax, hsrc0, fun ⟨hR1, hR2, hR3⟩ hown => ?_⟩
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
  have huniq : χ.ω.width - d ∉ startsColor (turnPair eH) s := by
    have : startInd (startsColor eH s) p 0 (χ.ω.width - d) +
        startInd (startsColor (turnPair eH) s) p 0 (χ.ω.width - d) = 1 := hsum
    exact huniq_of_sum this hown
  exact himp (srcShape_of_terminal heF hwF hprime hCS (w := χ.ω.width) (c := χ.ω.width - d)
    (M := span χ.D) (p := p) (by omega) hmM hcut1 hcutM hR1 hR2) hown huniq

end SkewRestorationClock.Operators
