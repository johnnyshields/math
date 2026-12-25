/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellsSec.Composite
import SkewRestorationClock.Strip.WordsFigCriterion

/-!
# A word satisfying the hypotheses of the end-window transfer

The row of twelve cells: span `12 = 3 · 4`, marked at `f = 4`, with masks of period `b = 2`.
It serves as its own auxiliary word, so the hypotheses of `center_reading_of_auxiliary`
(`lem:center-reading`) are jointly satisfiable.
-/

namespace SkewExistenceAyb.CellsSec

open Finset SkewGluing SkewRestorationClock.Words

/-- The row of twelve cells. -/
def rowTwelve : Diagram := (Finset.range 12).image fun j : ℕ => ((0 : ℤ), (j : ℤ))

private lemma mem_rowTwelve {c : ℤ × ℤ} : c ∈ rowTwelve ↔ c.1 = 0 ∧ 0 ≤ c.2 ∧ c.2 < 12 := by
  unfold rowTwelve
  rw [mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [mem_range] at hj
    exact ⟨rfl, Int.natCast_nonneg _, show (j : ℤ) < 12 by exact_mod_cast hj⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨c.2.toNat, mem_range.mpr (by omega), ?_⟩
    ext <;> simp [h1, h2]

lemma rowTwelve_connected : IsConnectedSkew rowTwelve := by
  refine ⟨by unfold rowTwelve; decide, ⟨⟨(0, 0), mem_rowTwelve.mpr (by simp)⟩, ?_⟩⟩
  set R := fun a b : ℤ × ℤ => a ∈ rowTwelve ∧ b ∈ rowTwelve ∧ CellAdj a b with hR
  have mem : ∀ n : ℕ, n < 12 → ((0 : ℤ), (n : ℤ)) ∈ rowTwelve := fun n hn =>
    mem_rowTwelve.mpr ⟨rfl, Int.natCast_nonneg _, show (n : ℤ) < 12 by exact_mod_cast hn⟩
  have step : ∀ n : ℕ, n + 1 < 12 →
      R (0, (n : ℤ)) (0, ((n + 1 : ℕ) : ℤ)) ∧ R (0, ((n + 1 : ℕ) : ℤ)) (0, (n : ℤ)) := by
    intro n hn
    have a1 : CellAdj (0, (n : ℤ)) (0, ((n + 1 : ℕ) : ℤ)) := by simp [CellAdj]
    have a2 : CellAdj (0, ((n + 1 : ℕ) : ℤ)) (0, (n : ℤ)) := by simp [CellAdj]
    exact ⟨⟨mem n (by omega), mem (n + 1) hn, a1⟩, ⟨mem (n + 1) hn, mem n (by omega), a2⟩⟩
  have walk : ∀ n : ℕ, n < 12 → Relation.ReflTransGen R (0, 0) (0, (n : ℤ)) ∧
      Relation.ReflTransGen R (0, (n : ℤ)) (0, 0) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨.refl, .refl⟩
    | succ n ih =>
      intro hn
      exact ⟨(ih (by omega)).1.tail (step n hn).1, (ih (by omega)).2.head (step n hn).2⟩
  intro a ha b hb
  obtain ⟨a1, a2, a3⟩ := mem_rowTwelve.mp ha
  obtain ⟨b1, b2, b3⟩ := mem_rowTwelve.mp hb
  have ea : a = (0, ((a.2.toNat : ℕ) : ℤ)) := by ext <;> simp [a1, a2]
  have eb : b = (0, ((b.2.toNat : ℕ) : ℤ)) := by ext <;> simp [b1, b2]
  rw [ea, eb]
  exact (walk _ (by omega)).2.trans (walk _ (by omega)).1

lemma span_rowTwelve : span rowTwelve = 12 := by unfold rowTwelve; decide

/-- Lower mask: the value at the last visit. -/
def rowLo : Label → ℕ → ℤ
  | .X, r => if r = 0 then 0 else 1
  | .Y, _ => 0

/-- Upper mask: the value at the first visit. -/
def rowUp : Label → ℕ → ℤ
  | .X, _ => 1
  | .Y, r => if r = 0 then 1 else 0

lemma row_twoFree : TwoFree 2 rowLo rowUp := by
  refine ⟨{(.X, 0), (.Y, 0)}, card_le_two, fun ℓ r hr h => ?_⟩
  have : r = 1 := by
    rcases ℓ <;> simp at h <;> omega
  subst this
  cases ℓ <;> rfl

lemma row_obeys : Obeys 2 rowLo rowUp rowTwelve := by
  have key : ∀ i ∈ Finset.range 13,
      (rowLo .X (i % 2) ≤ support (wordX rowTwelve) (wordY rowTwelve) .X i ∧
        support (wordX rowTwelve) (wordY rowTwelve) .X i ≤ rowUp .X (i % 2)) ∧
      (rowLo .Y (i % 2) ≤ support (wordX rowTwelve) (wordY rowTwelve) .Y i ∧
        support (wordX rowTwelve) (wordY rowTwelve) .Y i ≤ rowUp .Y (i % 2)) := by
    unfold rowTwelve; decide
  intro ℓ i hi
  rw [span_rowTwelve] at hi
  have h := key i (Finset.mem_range.mpr (by omega))
  cases ℓ
  · exact h.1
  · exact h.2

lemma row_marked : (diagramVariesSet rowTwelve 4).card ≤ 2 := by
  unfold rowTwelve; decide

/-- The row of twelve cells meets every hypothesis of `center_reading_of_auxiliary` with
`b = 2`, `f = 4`, `J = 3`, so it has a proper chart at `2`. -/
theorem rowTwelve_chart :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf rowTwelve ∧ χ.period = 2 :=
  center_reading_of_auxiliary rowTwelve_connected (b := 2) (f := 4) (J := 3) (w := 0) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [span_rowTwelve])
    row_marked
    ⟨rowTwelve, rowLo, rowUp, by rw [span_rowTwelve]; norm_num, row_twoFree, row_obeys,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## Composites obey masks at their own pitch -/

/-- A word marked at `f` obeys the masks of period `f` given by its last and first visits, which
differ in at most two labeled positions. -/
theorem exists_masks_of_marked {F : Diagram} (hF : IsConnectedSkew F) {f M w : ℕ} (hf : 2 ≤ f)
    (hM : 2 ≤ M) (hw : w < f) (hN : span F = M * f + w)
    (hV : (diagramVariesSet F f).card ≤ 2) :
    ∃ lo up : Label → ℕ → ℤ, TwoFree f lo up ∧ Obeys f lo up F := by
  set up : Label → ℕ → ℤ := fun ℓ r => support (wordX F) (wordY F) ℓ r with hup
  set lo : Label → ℕ → ℤ := fun ℓ r =>
    support (wordX F) (wordY F) ℓ (lastPos (span F) f r) with hlo
  have hfN : f ≤ span F := by
    have : f ≤ M * f := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have const : ∀ (ℓ : Label) (r : ℕ), r < f → (ℓ, r) ∉ diagramVariesSet F f →
      ∀ i ≤ span F, i % f = r →
      support (wordX F) (wordY F) ℓ i = support (wordX F) (wordY F) ℓ r := by
    intro ℓ r hr hv i hi hir
    by_contra hne
    refine hv (mem_variesSet.mpr ⟨hr, i, Finset.mem_range.mpr (by omega), r,
      Finset.mem_range.mpr (by omega), hir, Nat.mod_eq_of_lt hr, fun e => hne ?_⟩)
    cases ℓ
    · simp only [word] at e
      simp only [support, e]
    · exact e
  refine ⟨lo, up, ⟨diagramVariesSet F f, hV, fun ℓ r hr hv => ?_⟩, fun ℓ i hi => ?_⟩
  · exact const ℓ r hr hv _ (lastPos_le (by omega)) (lastPos_mod hr)
  have hr : i % f < f := Nat.mod_lt _ (by omega)
  by_cases hv : (ℓ, i % f) ∈ diagramVariesSet F f
  · obtain ⟨⟨-, hports, -⟩, -⟩ := two_positions hF hf hM hw hN hV
    obtain ⟨hrw, h1, h0⟩ := hports _ hv
    dsimp only at hrw h1 h0
    have hlp : lastPos (span F) f (i % f) = M * f + i % f := by
      have : (span F - i % f) / f = M := by
        refine Nat.div_eq_of_lt_le ?_ ?_
        · omega
        · rw [add_mul, one_mul]; omega
      rw [lastPos, this, mul_comm]
    simp only [hlo, hup, hlp, h0, h1]
    rcases support_binary hF ℓ hi with e | e <;> rw [e] <;> omega
  · have a := const ℓ _ hr hv i hi rfl
    have b := const ℓ _ hr hv _ (lastPos_le (N := span F) (f := f) (by omega)) (lastPos_mod hr)
    simp only [hlo, hup, a, b, le_refl, and_self]

/-- The hypotheses of `center_reading` are satisfiable: the figure's marked inner, of pitch `3`,
with `b = 3`. -/
theorem center_reading_witness :
    ∃ (ω : MarkedInner) (s t : ℕ) (lo up : Label → ℕ → ℤ), ω.IsLegal ∧ ω.period = (3 : ℕ) ∧
      ω.width = 2 ∧ ω.HasPhases s t ∧ TwoFree 3 lo up ∧ Obeys 3 lo up (ω.compose auxOuter) := by
  have hω := SkewRestorationClock.Strip.fig_legal
  have hp := SkewRestorationClock.Strip.fig_period
  have hw := SkewRestorationClock.Strip.fig_width
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph0
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hN : span (chartFigureInner.compose auxOuter) = 5 * 3 + 2 := by
    rw [SkewRestorationClock.Strip.span_compose_nat hω hp auxOuter_connected, span_auxOuter, hw]
  obtain ⟨lo, up, hfree, h⟩ := exists_masks_of_marked
    (hω.isConnectedSkew_compose auxOuter_connected) (f := 3) (M := 5) (w := 2) (by norm_num)
    (by norm_num) (by norm_num) hN
    (SkewRestorationClock.Strip.card_diagramVariesSet_compose_le hω hp (by norm_num) hph0
      auxOuter_connected)
  exact ⟨chartFigureInner, s, t, lo, up, hω, hp, hw, hph0, hfree, h⟩

end SkewExistenceAyb.CellsSec
