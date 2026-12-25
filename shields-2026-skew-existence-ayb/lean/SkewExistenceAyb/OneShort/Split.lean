/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wide.OppositeSplit

/-!
# The passed first test, split by head width

`shields-2026-skew-existence-ayb.tex`, `sec:one-short` and `sec:last-column`.  With
`H = N - m`, carrier divisor `p` and leading period `l`, the paper treats a head at least as
wide as `p` according to `p ∣ H` (`subsec:equal-head`, `subsec:owner-test`), and a narrower
head according to `l = p` (`subsec:unreduced-first`) or `l < p` (`subsec:natural-heads`,
`subsec:short-histories`).

`firstTestPasses_of` assembles `Wide.FirstTestPassesStatement` from the four branches.  None of
the four is proved here.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Top SkewGluing
  SkewRestorationClock SkewRestorationClock.Words

/-- `Wide.FirstTestPassesStatement` restricted to the data satisfying `C N m p l`. -/
def PassBranchStatement (C : (N m p l : ℕ) → Prop) : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      m < N → n = N → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      (∃ a, t < a ∧ a < N - t ∧ diagList (ent h.turn.xM) N a ≠ 0) →
      ∀ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W →
        ∀ φ : PowerSeries HField, Gridded h m n l D q₀ l φ → l ∣ D → (N - m < l → D = Q) →
        C N m p l →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- **The split by head width**: the four branches give the passed first test.  The branches are
hypotheses; none is proved here. -/
theorem firstTestPasses_of
    (equalHead : PassBranchStatement fun N m p _ => p ≤ N - m ∧ p ∣ N - m)
    (ownerTest : PassBranchStatement fun N m p _ => p ≤ N - m ∧ ¬p ∣ N - m)
    (unreduced : PassBranchStatement fun N m p l => N - m < p ∧ l = p)
    (short : PassBranchStatement fun N m p l => N - m < p ∧ l < p) :
    Wide.FirstTestPassesStatement := by
  intro N FM EB F B pair h m n Q t D q₀ mN nN lose data interior p l W L φ G lD DQ
  have go : ∀ {C : (N m p l : ℕ) → Prop}, PassBranchStatement C → C N m p l →
      ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B) :=
    fun b c => b N FM EB F B pair h m n Q t D q₀ mN nN lose data interior p l W L φ G lD DQ c
  have lp : l ≤ p := Nat.le_of_dvd L.p_pos L.l_dvd
  by_cases wide : p ≤ N - m
  · by_cases d : p ∣ N - m
    · exact go equalHead ⟨wide, d⟩
    · exact go ownerTest ⟨wide, d⟩
  · rcases lp.lt_or_eq with c | c
    · exact go short ⟨by omega, c⟩
    · exact go unreduced ⟨by omega, c⟩

end SkewExistenceAyb.OneShort
