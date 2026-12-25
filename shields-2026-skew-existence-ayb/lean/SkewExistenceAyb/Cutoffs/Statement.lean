/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Range
import SkewExistenceAyb.History.Ends
import SkewExistenceAyb.History.Equation
import SkewExistenceAyb.History.Growth

/-!
# `prop:short-history`: its statement

The two outcomes of `prop:short-history`: a proper original chart, or a step `b` with physical
periods and one of the end objects.  The proposition itself is **not proved**.
`shortHistoryRange_of` records that together with the passage from a step to a chart it gives the
range `N - m < p`.
-/

namespace SkewExistenceAyb.Cutoffs

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction SkewExistenceAyb.History

/-- **The physical periods** of step `b`: at every grade `0 < v < b`, on the admitted classes, the
entries of total `n + v` at the first exponents `x` and `x + b` agree when both are true
positions. -/
def PhysicalPeriods (Y : ℕ → ℕ → HField) (N n b : ℕ) : Prop :=
  ∀ v x : ℕ, 0 < v → v < b → Admitted n b v x → x + b ≤ N → x + b ≤ n + v → n + v - x ≤ N →
    Y x (n + v - x) = Y (x + b) (n + v - (x + b))

/-- The step alternative of `prop:short-history`: `l ∣ b ∣ p`, `b ∣ D`, physical periods, and at the
width `c = (N - m) mod b` a calibrated longer interval, a calibrated single leaf, or two weak end
copies with their following pieces, at the origins `Q` and `m - Q` of one of the four words.  The
upper comparisons which the paper attaches to these objects at positive width are not recorded. -/
def StepAlternative (F B : Diagram) (N m n Q D p l : ℕ) (Y : ℕ → ℕ → HField) : Prop :=
  ∃ b, l ∣ b ∧ b ∣ p ∧ b ∣ D ∧ PhysicalPeriods Y N n b ∧
    ∃ A, (A = F ∨ A = B ∨ A = rotate F ∨ A = rotate B) ∧ ∃ hA : IsConnectedSkew A,
      EndAlternative A hA b ((N - m) % b) Q (m - Q)

/-- A proper legal chart of one of the two words. -/
def ProperChart (F B : Diagram) : Prop :=
  ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- The data of the range `N - m < p`, followed by a conclusion on `F`, `B`, the totals, `Q`, `D`,
`p`, `l` and `Y`. -/
def OnRange (C : (F B : Diagram) → (N m n Q D p l : ℕ) → (Y : ℕ → ℕ → HField) → Prop) : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      n < N → m < n → q₀ ≤ D → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (P : Parameters) (W : ℤ → HField), LeadingData h m n P.p P.d W →
      P.m = m → P.n = n → P.N = N → P.D = D →
      ∀ (φ : PowerSeries HField), Gridded h m n P.d D q₀ P.d φ →
      ∀ (X Y : ℕ → ℕ → HField), Prepared h m Q P.p X Y → Grid N P.d (N + 1) X →
        C F B N m n Q D P.p P.d Y

/-- **`prop:short-history`.**  On the range, a proper original chart, or the step alternative.  Not
proved. -/
def ShortHistoryStatement : Prop :=
  OnRange fun F B N m n Q D p l Y => ProperChart F B ∨ StepAlternative F B N m n Q D p l Y

/-- The passage from the step alternative to a chart (`prop:upper-chain`, `sec:last-column`).  Not
proved. -/
def StepChartStatement : Prop :=
  OnRange fun F B N m n Q D p l Y => StepAlternative F B N m n Q D p l Y → ProperChart F B

/-- The range `N - m < p` from `prop:short-history` and the passage from a step to a chart. -/
theorem shortHistoryRange_of (short : ShortHistoryStatement) (step : StepChartStatement) :
    ShortHistoryRangeStatement := by
  intro N FM EB F B pair h m n Q t D q₀ nN mn qD lose data P W LD hm hn hN hD φ G X Y pre grid
  rcases short N FM EB F B pair h m n Q t D q₀ nN mn qD lose data P W LD hm hn hN hD φ G X Y pre
    grid with chart | alt
  · exact chart
  · exact step N FM EB F B pair h m n Q t D q₀ nN mn qD lose data P W LD hm hn hN hD φ G X Y pre
      grid alt

end SkewExistenceAyb.Cutoffs
