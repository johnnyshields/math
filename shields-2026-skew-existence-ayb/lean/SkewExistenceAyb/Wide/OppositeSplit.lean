/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boxes.Larger
import SkewExistenceAyb.Induction.NoDrop

/-!
# The case `m < N = n`, split on the first period test

`shields-2026-skew-existence-ayb.tex`, `sec:departures` (end), `sec:one-short`,
`sec:last-column`.  The first test of `prop:two-boxes` at the least period `ℓ` of the leading
profile passes when the common grid can be taken at `ℓ` itself.

* `lag_eq_of_passes`: if the test passes and `N - m < ℓ`, then `D_X = Q`.
* `FirstTestFailsStatement`: `sec:departures` at `m < N = n`.  Not proved here.
* `FirstTestPassesStatement`: `sec:one-short` with `sec:last-column`.  Not proved here.
* `fullOppositeInterior_of`: the case `m < N = n` from the two statements.
-/

namespace SkewExistenceAyb.Wide

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Top SkewGluing
  SkewRestorationClock SkewRestorationClock.Words

variable {F B : Diagram} {N m Q t D q₀ p l : ℕ} {h : Coequal F B N} {W : ℤ → HField}
  {φ : PowerSeries HField}

/-- **The pivot after a passed test** (`sec:one-short`, opening): if both indices of the
substituted array are multiples of `ℓ` through total `N` and `N - m < ℓ`, the only total left is
`m`, so the lag is the least first index. -/
theorem lag_eq_of_passes (pair : IsNonrotationPair F B) (data : Entry h m N Q t D q₀)
    (L : LeadingData h m N p l W) (G : Gridded h m N l D q₀ l φ) (short : N - m < l) :
    D = Q := by
  obtain ⟨D', D0, DN, hu, hune, rows, j₀, hj₀, ne₀⟩ :=
    h.exists_pivot_row cutWindow pair.not_same
  have eD : D' = D := by
    rcases lt_trichotomy D' D with c | c | c
    · exact absurd (data.lag_eq D' c) hune
    · exact c
    · exact absurd (hu D c) data.lag_ne
  rw [eD] at rows hj₀ ne₀ D0 DN
  classical
  -- the first entry of the pivot row
  have ex : ∃ j, D + j ≤ N ∧ ent h.xM D j ≠ 0 := ⟨j₀, hj₀, ne₀⟩
  set j := Nat.find ex with hj
  obtain ⟨jN, jne⟩ := Nat.find_spec ex
  have below : ∀ r < j, ent h.xM D r = 0 := fun r hr => by
    by_contra c
    exact Nat.find_min ex hr ⟨by omega, c⟩
  -- it is unchanged by the substitution
  have pow : ∀ n, powC φ n n = 1 := powC_self G.zero G.one
  have entry : substXY φ (ent h.xM) D j = ent h.xM D j := by
    rw [substXY, Finset.sum_eq_single D, Finset.sum_eq_single j, pow, pow, one_mul, one_mul]
    · intro r hr ne
      have := Finset.mem_range.1 hr
      rw [below r (by omega), mul_zero]
    · exact fun c => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) c
    · intro i hi ne
      have := Finset.mem_range.1 hi
      refine Finset.sum_eq_zero fun r hr => ?_
      have := Finset.mem_range.1 hr
      rw [rows i (by omega) r (by omega), mul_zero]
    · exact fun c => absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) c
  obtain ⟨lD, lj⟩ := G.grid D j jN (by rwa [entry])
  have total : m ≤ D + j := by
    by_contra c
    exact jne (data.vX D j DN.le (by omega) (by omega))
  have lm : l ∣ m := L.l_dvd.trans L.p_dvd
  have em : D + j = m := by
    by_contra c
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.dvd_add lD lj) lm)
    omega
  have QD : Q ≤ D := by
    by_contra c
    have z := data.minX D (by omega)
    rw [show m - D = j by omega] at z
    exact jne z
  exact le_antisymm data.lag_le QD

/-- **`sec:departures` at `m < N = n`**: the first test fails.  The conclusion of
`prop:two-boxes` is passed in: the lag is below `q₀`, or the common grid is a proper divisor `P`
of `ℓ`, with its centered profile.  Not proved here. -/
def FirstTestFailsStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      m < N → n = N → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      (∃ a, t < a ∧ a < N - t ∧ diagList (ent h.turn.xM) N a ≠ 0) →
      ∀ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W →
        (∀ φ : PowerSeries HField, ¬Gridded h m n l D q₀ l φ) →
        (D < q₀ ∨ ∃ (P : ℕ) (φ : PowerSeries HField), Gridded h m n l D q₀ P φ ∧ P < l ∧
          CentredProfile h n P) →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- **`sec:one-short` with `sec:last-column`**: the first test passes, so `ℓ ∣ D_X`, and
`D_X = Q` when `N - m < ℓ`.  Not proved here. -/
def FirstTestPassesStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      m < N → n = N → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      (∃ a, t < a ∧ a < N - t ∧ diagList (ent h.turn.xM) N a ≠ 0) →
      ∀ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W →
        ∀ φ : PowerSeries HField, Gridded h m n l D q₀ l φ → l ∣ D → (N - m < l → D = Q) →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- **The case `m < N = n`** from the two branches of the first period test. -/
theorem fullOppositeInterior_of (fails : FirstTestFailsStatement)
    (passes : FirstTestPassesStatement) : FullOppositeInteriorStatement := by
  intro N FM EB F B pair h m n Q t D q₀ mN nN lose data interior
  obtain ⟨p, l, W, L, -⟩ := exists_leadingData data
  by_cases c : ∃ φ : PowerSeries HField, Gridded h m n l D q₀ l φ
  · obtain ⟨φ, G⟩ := c
    refine passes N FM EB F B pair h m n Q t D q₀ mN nN lose data interior p l W L φ G
      G.dvd_lag fun short => ?_
    subst nN
    exact lag_eq_of_passes pair data L G short
  push Not at c
  refine fails N FM EB F B pair h m n Q t D q₀ mN nN lose data interior p l W L c ?_
  rcases SkewExistenceAyb.Boxes.twoBoxes N FM EB F B pair h m n Q t D q₀ (by omega) (by omega)
    lose data p l W L with low | ⟨P, -, φ, G, prof⟩
  · exact Or.inl low
  have Pl : P < l := lt_of_le_of_ne (Nat.le_of_dvd L.l_pos G.P_dvd) fun e => c φ (e ▸ G)
  exact Or.inr ⟨P, φ, G, Pl, prof Pl⟩

end SkewExistenceAyb.Wide
