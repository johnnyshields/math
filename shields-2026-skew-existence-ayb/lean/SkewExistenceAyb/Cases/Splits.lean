/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Alternating
import SkewExistenceAyb.Cases.Later

/-!
# The layer of period above two

`HigherSliceStatement` split as `sec:shorter` and `sec:higher` do: whether the second reading
stays on the grid of the period `k` through the span; on the grid, the tie with `N - m < k` and
the three ranges of the width `c = N - m` against `k`.  On the grid the statements receive the
data of `lem:lowest` and the lag `v_Y ≥ k` of the second reading (`HigherData`).
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification Finset
  SkewExistenceAyb.Layers Function

/-- The facts of the grid case (`eq:higher-data`): the data of `lem:lowest`, with `q₀ ∣ l ∣ p ∣ Q`,
the period `k` below the support minimum `t` of the second diagonal, and the lag `v_Y` of the
second reading, a multiple of `k` above `D_X`. -/
structure HigherData {F B : Diagram} {N : ℕ} (h : Coequal F B N) (m n Q t q₀ D k : ℕ) :
    Prop where
  leading : ∃ (p l : ℕ) (W : ℤ → HField), LeadingData h m n p l W ∧ p ∣ Q ∧ q₀ ∣ l ∧
    2 * Q + p ≤ m ∧ t < l
  le_min : k ≤ t
  lagY : ∃ v, D < v ∧ k ∣ v ∧ (∀ i < v, ∀ j ≤ N, ent h.turn.xM i j = 0) ∧
    ∃ j, v + j ≤ N ∧ ent h.turn.xM v j ≠ 0

/-- `HigherSliceStatement` on the grid of `k`, in the range `C` of `(N, m, n, k)`. -/
def HigherGridCase (C : (N m n k : ℕ) → Prop) : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      m < N → n ≤ m → D < Q → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (X' Y' : ℕ → ℕ → HField), Changed (ent h.xM) (ent h.turn.xM) X' Y' →
      ∀ (r k : ℕ) (f : ℤ → HField), 0 < r → r ≤ N - m →
        (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < m + r → X' i j = 0) →
        (∀ u v : ℕ, 0 < u → u < m + r → u + v = m + r → X' u v = f (-u)) →
        (∃ u v : ℕ, 0 < u ∧ u + v = m + r ∧ X' u v ≠ 0) →
        (∀ s, f (-r - s) = -f s) → Periodic f k →
        2 < k → D < k → k ∣ m → k ∣ m - n → k ∣ Q → k ∣ q₀ → N - m - r < k →
        (∀ i : ℤ, 1 ≤ i → i ≤ N - m - r → f i = 0) →
        (∀ i : ℤ, -(N - m : ℕ) ≤ i → i ≤ -r - 1 → f i = 0) →
        (∀ i j, i + j ≤ N → Y' i j ≠ 0 → k ∣ i ∧ k ∣ j) → HigherData h m n Q t q₀ D k →
        C N m n k →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

/-- `n = m` and `N - m < k`: the short end pieces of `sec:shorter`.  Not proved here. -/
def HigherTieStatement : Prop := HigherGridCase fun N m n k => n = m ∧ N - m < k

/-- `n < m` and `N - m < k`: `sec:higher`, `subsec:negative-ages` onward.  Not proved here. -/
def HigherShortStatement : Prop := HigherGridCase fun N m n k => n < m ∧ N - m < k

/-- `k ≤ N - m < 2 k`: `sec:higher`, the terminal vector entire.  Not proved here. -/
def HigherMiddleStatement : Prop := HigherGridCase fun N m _ k => k ≤ N - m ∧ N - m < 2 * k

/-- `2 k ≤ N - m`: `sec:higher`, `sec:shifted`, two older exposures.  Not proved here. -/
def HigherLongStatement : Prop := HigherGridCase fun N m _ k => 2 * k ≤ N - m

/-- The grid fails: `sec:changes`, `sec:clocks`, `sec:centers`, `sec:cells`,
`sec:terminal-cases`.  Not proved here. -/
def HigherFailStatement : Prop :=
  ∀ N, FirstMarkBelow N → OrientedBelow N →
    ∀ (F B : Diagram), IsNonrotationPair F B → ∀ (h : Coequal F B N) (m n Q t D q₀ : ℕ),
      m < N → n ≤ m → D < Q → TwoReadingsLose F B → Entry h m n Q t D q₀ →
      ∀ (X' Y' : ℕ → ℕ → HField), Changed (ent h.xM) (ent h.turn.xM) X' Y' →
      ∀ (r k : ℕ) (f : ℤ → HField), 0 < r → r ≤ N - m →
        (∀ i ≤ N, ∀ j ≤ N, m < i + j → i + j < m + r → X' i j = 0) →
        (∀ u v : ℕ, 0 < u → u < m + r → u + v = m + r → X' u v = f (-u)) →
        (∃ u v : ℕ, 0 < u ∧ u + v = m + r ∧ X' u v ≠ 0) →
        (∀ s, f (-r - s) = -f s) → Periodic f k →
        2 < k → D < k → k ∣ m → k ∣ m - n → k ∣ Q → k ∣ q₀ → N - m - r < k →
        (∀ i : ℤ, 1 ≤ i → i ≤ N - m - r → f i = 0) →
        (∀ i : ℤ, -(N - m : ℕ) ≤ i → i ≤ -r - 1 → f i = 0) →
        ¬(∀ i j, i + j ≤ N → Y' i j ≠ 0 → k ∣ i ∧ k ∣ j) →
        ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B)

theorem higherSlice_of (ht : HigherTieStatement) (hs : HigherShortStatement)
    (hm' : HigherMiddleStatement) (hl : HigherLongStatement) (hf : HigherFailStatement) :
    HigherSliceStatement := by
  intro N FM EB F B pair h m n Q t D q₀ hm nm hD lose data X' Y' ch r k f hr rc low slice nz
    skew per k2 Dk km kH kQ kq far blank1 blank2
  by_cases grid : ∀ i j, i + j ≤ N → Y' i j ≠ 0 → k ∣ i ∧ k ∣ j
  swap
  · exact hf N FM EB F B pair h m n Q t D q₀ hm nm hD lose data X' Y' ch r k f hr rc low slice nz
      skew per k2 Dk km kH kQ kq far blank1 blank2 grid
  obtain ⟨p, l, W, LD, pQ, room, q0l, tl⟩ := exists_leadingData data
  have tn : t ≤ n := by
    by_contra c
    refine data.activeY ?_
    rw [Nat.sub_eq_zero_of_le (by omega : n ≤ t)]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_col _, rfl]
  have t0 : 0 < t := by
    refine Nat.pos_of_ne_zero fun z => data.activeY ?_
    rw [z]
    unfold ent
    split_ifs
    exacts [h.turn.xM_zero_row _, rfl]
  have qt : q₀ ∣ t := by
    have mem : (t : ℤ) ∈ AddSubgroup.zmultiples (q₀ : ℤ) := by
      rw [← data.gcdY]
      refine AddSubgroup.subset_closure ?_
      rw [mem_support, intList, ite_eq_left (Int.natCast_nonneg t), Int.toNat_natCast, diagList,
        ite_eq_left tn]
      exact data.activeY
    exact_mod_cast Int.mem_zmultiples_iff.1 mem
  obtain ⟨v, v0, kv, rows, piv⟩ := turned_lag_on_grid pair data ch grid
  have higher : HigherData h m n Q t q₀ D k :=
    ⟨⟨p, l, W, LD, pQ, q0l, room, tl⟩, Nat.le_of_dvd t0 (kq.trans qt),
      v, lt_of_lt_of_le Dk (Nat.le_of_dvd v0 kv), kv, rows, piv⟩
  have run : ∀ C : (N m n k : ℕ) → Prop, HigherGridCase C → C N m n k →
      ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf B) := fun C s c =>
    s N FM EB F B pair h m n Q t D q₀ hm nm hD lose data X' Y' ch r k f hr rc low slice nz
      skew per k2 Dk km kH kQ kq far blank1 blank2 grid higher c
  rcases lt_or_ge (N - m) k with c | c
  · rcases lt_or_eq_of_le nm with c' | c'
    · exact run _ hs ⟨c', c⟩
    · exact run _ ht ⟨c', c⟩
  rcases lt_or_ge (N - m) (2 * k) with c' | c'
  · exact run _ hm' ⟨c, c'⟩
  · exact run _ hl c'

end SkewExistenceAyb.Induction
