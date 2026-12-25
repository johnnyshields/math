/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Prepared
import SkewExistenceAyb.History.Parameters

/-!
# The range `N - m < p` at `P = l`: its parameters

The hypotheses of `prop:short-history` on the normalized arrays give the parameters
`eq:short-history`, with `M = m / p`, `H = n - m`, `e = N - n`, `d = l` and lag `D`.  The range
itself is not proved: `ShortHistoryRangeStatement` is its form with those parameters in hand, and
`shortHistoryPrepared_of_range` returns to `ShortHistoryPreparedStatement`.
-/

namespace SkewExistenceAyb.History

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

/-- **The parameters `eq:short-history`** from the data of the range. -/
def shortParameters {F B : Diagram} {N m n p l D q₀ : ℕ} {h : Coequal F B N} {W : ℤ → HField}
    {φ : PowerSeries HField} (LD : LeadingData h m n p l W) (G : Gridded h m n l D q₀ l φ)
    (mn : m < n) (small : N - n < l) (range : N - m < p) (nN : n < N) : Parameters where
  M := m / p
  p := p
  H := n - m
  e := N - n
  d := l
  D := D
  H_pos := by omega
  e_lt := small
  width_lt := by omega
  d_dvd_p := LD.l_dvd
  d_dvd_D := G.dvd_lag

/-- The parameters return the totals of the range. -/
theorem shortParameters_totals {F B : Diagram} {N m n p l D q₀ : ℕ} {h : Coequal F B N}
    {W : ℤ → HField} {φ : PowerSeries HField} (LD : LeadingData h m n p l W)
    (G : Gridded h m n l D q₀ l φ) (mn : m < n) (small : N - n < l) (range : N - m < p)
    (nN : n < N) :
    let P := shortParameters LD G mn small range nN
    P.m = m ∧ P.n = n ∧ P.N = N ∧ P.C = N - m := by
  have hm : m / p * p = m := Nat.div_mul_cancel LD.p_dvd
  refine ⟨hm, ?_, ?_, ?_⟩
  · change m / p * p + (n - m) = n
    omega
  · change m / p * p + (n - m) + (N - n) = N
    omega
  · change n - m + (N - n) = N - m
    omega

/-- **The range `N - m < p` with its parameters.**  Not proved here. -/
def ShortHistoryRangeStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      n < N → m < n → q₀ ≤ D → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (P : Parameters) (W : ℤ → HField), LeadingData h m n P.p P.d W →
      P.m = m → P.n = n → P.N = N → P.D = D →
      ∀ (φ : PowerSeries HField), Gridded h m n P.d D q₀ P.d φ →
      ∀ (X Y : ℕ → ℕ → HField), Prepared h m Q P.p X Y → Grid N P.d (N + 1) X →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

theorem shortHistoryPrepared_of_range (H : ShortHistoryRangeStatement) :
    ShortHistoryPreparedStatement := by
  intro N FM EB F B pair h m n Q t D q₀ nN mn qD lose data p l W LD small φ G X Y pre grid range
  have tot := shortParameters_totals LD G mn small range nN
  exact H N FM EB F B pair h m n Q t D q₀ nN mn qD lose data
    (shortParameters LD G mn small range nN) W LD tot.1 tot.2.1 tot.2.2.1 rfl φ G X Y pre grid

end SkewExistenceAyb.History
