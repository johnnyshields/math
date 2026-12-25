/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.Assembly
import SkewExistenceAyb.Cases.Later

/-!
# The later case below the second gcd

`sec:consequences`, "both totals shorter, `m < n`", with `D_X < q₀`.  The entry data of
`lem:lowest` and the normalized arrays of `subsec:two-boxes` are supplied to the statement which
remains; that statement, `SmallLagPreparedStatement`, is **not proved**.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification SkewExistenceAyb.Boxes

/-- The later case at `D_X < q₀` with the data of `lem:lowest` and the normalized arrays.  Not
proved here. -/
def SmallLagPreparedStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      n < N → m < n → D < q₀ → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W → N - n < l →
      p ∣ Q → 2 * Q + p ≤ m → q₀ ∣ l → t < l → D < l →
      ∀ (X Y : ℕ → ℕ → HField), Prepared h m Q p X Y →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- **`LaterSmallLagStatement`** from the statement on the normalized arrays. -/
theorem laterSmallLag_of (H : SmallLagPreparedStatement) : LaterSmallLagStatement := by
  intro N FM EB F B pair h m n Q t D q₀ hc lose data
  obtain ⟨nN, mn, Dq⟩ := hc
  obtain ⟨p, l, W, L, pQ, two, q0l, tl⟩ := exists_leadingData data
  have S : Setting h m n Q t D q₀ p l W := ⟨FM, EB, pair, lose, data, mn, nN.le, L⟩
  obtain ⟨X, Y, pre⟩ := exists_prepared S
  have Dl : D < l := by
    refine lt_of_lt_of_le Dq (Nat.le_of_dvd L.l_pos q0l)
  exact H N FM EB F B pair h m n Q t D q₀ nN mn Dq lose data p l W L (L.remainder_lt mn nN.le)
    pQ two q0l tl Dl X Y pre

end SkewExistenceAyb.Induction
