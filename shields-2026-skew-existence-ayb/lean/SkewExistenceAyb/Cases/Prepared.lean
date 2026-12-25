/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.Reduced

/-!
# The ranges at `P = l` on the normalized matrix

`subsec:unreduced-lower` and the two ranges after it work on arrays with the normalization
`X'_{m-Q,Q+r} = 0` for `r` off `p ℤ`, both of whose indices are multiples of `l` through the span
(`eq:lower-original`).  `gridCase_of_prepared` supplies such arrays, so that the statements
`AlignedGridStatement`, `OverhangGridStatement`, `ShortHistoryGridStatement` follow from their
forms on those arrays.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification SkewExistenceAyb.Boxes

/-- The case `P = l` under the condition `C` on `(N, m, n, p, l)`, with the normalized arrays of
`eq:lower-original`. -/
def PreparedCase (C : (N m n p l : ℕ) → Prop) : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      n < N → m < n → q₀ ≤ D → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W → N - n < l →
      ∀ (φ : PowerSeries HField), Gridded h m n l D q₀ l φ →
      ∀ (X Y : ℕ → ℕ → HField), Prepared h m Q p X Y → Grid N l (N + 1) X → C N m n p l →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- **The normalized arrays at `P = l`**: since `l ∣ D_X`, they have no change off `l`. -/
theorem gridCase_of_prepared (C : (N m n p l : ℕ) → Prop) (H : PreparedCase C) :
    GridCase fun N m n p l P => P = l ∧ C N m n p l := by
  intro N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD small P φ G ⟨Pl, c⟩
  subst Pl
  have S : Setting h m n Q t D q₀ p P W := ⟨FM, EB, pair, lose, data, mn, nN.le, LD⟩
  obtain ⟨X, Y, pre⟩ := exists_prepared S
  have : NeZero P := ⟨LD.l_pos.ne'⟩
  have D0 : 0 < D := data.lag_pos
  have none : ¬∃ i j, i + j ≤ n ∧ X i j ≠ 0 ∧ ¬(P ∣ i ∧ P ∣ j) := by
    intro change
    obtain ⟨r, q, pulse, -⟩ := exists_pulse S pre change
    have := pulse.lag_lt
    have := pulse.lt
    have := Nat.le_of_dvd D0 G.dvd_lag
    omega
  obtain ⟨prof, q0l, -, -, tl⟩ := two_box_profile data mn LD pre.1
  have St : Stage N m n t q₀ P P X Y (fun r => W r.val) :=
    ⟨prof, dvd_rfl, q0l, tl, fun c' => absurd c' (lt_irrefl _)⟩
  have grid : Grid N P (n + 1) X := by
    intro i j _ _ c' ne
    by_contra off
    exact none ⟨i, j, by omega, ne, off⟩
  rcases advance_grid S S.le pre St grid with c' | full
  · omega
  exact H N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p P W LD small φ G X Y pre full c

/-- `subsec:unreduced-lower`, `subsec:displaced-placements` at `p ≤ n - m`.  Not proved here. -/
def AlignedPreparedStatement : Prop := PreparedCase fun _ m n p _ => p ≤ n - m

/-- The overhang, `n - m < p ≤ N - m`.  Not proved here. -/
def OverhangPreparedStatement : Prop := PreparedCase fun N m n p _ => n - m < p ∧ p ≤ N - m

/-- `prop:short-history`, `N - m < p`.  Not proved here. -/
def ShortHistoryPreparedStatement : Prop := PreparedCase fun N m _ p _ => N - m < p

theorem alignedGrid_of (H : AlignedPreparedStatement) : AlignedGridStatement :=
  gridCase_of_prepared _ H

theorem overhangGrid_of (H : OverhangPreparedStatement) : OverhangGridStatement :=
  gridCase_of_prepared _ H

theorem shortHistoryGrid_of (H : ShortHistoryPreparedStatement) : ShortHistoryGridStatement :=
  gridCase_of_prepared _ H

end SkewExistenceAyb.Induction
