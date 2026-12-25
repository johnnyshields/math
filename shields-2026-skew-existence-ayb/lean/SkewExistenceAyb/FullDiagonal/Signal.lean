/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Prefix.Principal
import SkewExistenceAyb.Top.Prefix
import SkewExistenceAyb.Top.Choice

/-!
# The regular induction of the full diagonal, on the matrices

`shields-2026-skew-existence-ayb.tex`, `sec:top`, with the signal of `lem:principal-prefix`
supplied.

* `_root_.SkewExistenceAyb.Coequal.signal_of_rows`: `R[q+s] = 0` below a vanishing principal
  square, when `q = p`.
* `_root_.SkewExistenceAyb.Coequal.exists_topLists_all`: the data of the two lists from a coequal
  pair, for every `q`.
* `_root_.SkewExistenceAyb.Coequal.regular_induction_all`: the regular induction on the matrices.
* `_root_.SkewExistenceAyb.Coequal.top_equal_totals_all`: the entry of `sec:top` at equal totals.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Induction Function Finset
open SkewExistenceAyb.Top
open PowerSeries (coeff)

variable {F G : Diagram} {N : ℕ}

/-- **The signal below a vanishing principal square.**  When the support of the leading list
generates `q ℤ`, so that `q = p`, and the principal rows of the substituted array vanish through
grade `c < q`, then `R[q+s] = 0` for `0 < s ≤ c`. -/
theorem Coequal.signal_of_rows (h : Coequal F G N) {q : ℕ}
    (vX : VanishesBelow (ent h.xM) N N) (hq : diagList (ent h.xM) N q ≠ 0)
    (hmin : ∀ i < q, diagList (ent h.xM) N i = 0)
    (hint : ∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0)
    (hA : AddSubgroup.closure (support (intList (diagList (ent h.xM) N))) =
      AddSubgroup.zmultiples (q : ℤ))
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    {c : ℕ} (hc : c < q)
    (hrows : ∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ c → (q : ℤ) ≤ i → i + u ≤ (N : ℤ) - q →
      xList h φ u i = 0) :
    ∀ s, 0 < s → s ≤ c → coeff (q + s) h.ratio = 0 := by
  have hqN : q ≤ N := by
    by_contra c'
    exact hq (ite_eq_right c')
  have hq0 : 0 < q := by
    refine Nat.pos_of_ne_zero fun c' => hq ?_
    rw [c']
    exact h.diagList_zero le_rfl
  have H : ActiveFirst h q := h.activeFirst_of_top vX hq0 hqN hq hmin
  have grid : ∀ i ≤ N, diagList (ent h.xM) N i ≠ 0 → q ∣ i := fun i _ hi => by
    have h2 : (i : ℤ) ∈ AddSubgroup.zmultiples (q : ℤ) := by
      rw [← hA]
      refine AddSubgroup.subset_closure ?_
      rwa [mem_support, intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast]
    exact Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 h2)
  have hqNdvd : q ∣ N := by
    have h2 : diagList (ent h.xM) N (N - q) ≠ 0 := by
      rw [h.diagList_odd hqN]
      exact neg_ne_zero.2 hq
    have h4 := Nat.dvd_add (grid _ (Nat.sub_le _ _) h2) (dvd_refl q)
    rwa [Nat.sub_add_cancel hqN] at h4
  have h3 : 3 * q ≤ N := by
    obtain ⟨a, h2, h3, h4⟩ := hint
    have h5 := grid a (by omega) h4
    have h6 := Nat.le_of_dvd (by omega) (Nat.dvd_sub h5 (dvd_refl q))
    omega
  refine H.signal hqNdvd h3 (fun i hi hk => grid i hi (by rwa [← h.diagK_eq_diagList hi])) ?_
    h0 h1 hc (fun a b ha hb hN hc' => ?_)
  · obtain ⟨a, h2, h4, h5⟩ := hint
    exact ⟨a, h2, h4, by rwa [h.diagK_eq_diagList (by omega)]⟩
  have e := hrows (a + b - N) ((N : ℤ) - a) (by omega) (by omega) (by omega) (by omega)
  rwa [xList, ite_eq_left (by omega), show ((N : ℤ) - ((N : ℤ) - a)).toNat = a by omega,
    show ((N : ℤ) - a + ((a + b - N : ℕ) : ℤ)).toNat = b by omega] at e

/-- **The data of the two lists from a coequal pair, for every `q`.** -/
theorem Coequal.exists_topLists_all (h : Coequal F G N) {n q : ℕ} (hn : n ≤ N)
    (vX : VanishesBelow (ent h.xM) N N) (vY : VanishesBelow (ent h.turn.xM) N n)
    (hq : diagList (ent h.xM) N q ≠ 0) (hmin : ∀ i < q, diagList (ent h.xM) N i = 0)
    (ht : ∃ t < q, diagList (ent h.turn.xM) n t ≠ 0)
    (hint : ∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0) :
    ∃ (φ : PowerSeries HField) (p d : ℤ) (G₀ : ℤ → HField),
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      AddSubgroup.closure (support (intList (diagList (ent h.xM) N))) =
        AddSubgroup.zmultiples p ∧
      TopLists N p d ((N - n : ℕ) : ℤ) q G₀ (xList h φ) (yList h φ (N - n)) := by
  obtain ⟨φ, p, d, G₀, h0, h1, hA, hT⟩ :=
    h.exists_topLists_of_signal hn vX vY hq hmin ht hint
  refine ⟨φ, p, d, G₀, h0, h1, hA, hT fun hqp c hc hpr => ?_⟩
  have hA' := hA
  rw [← hqp] at hA'
  exact h.signal_of_rows vX hq hmin hint hA' h0 h1 hc
    (fun u i a b c' d' => hpr u i a b (by omega) (by omega))

/-- **The regular induction on a coequal pair**: `p` generates the subgroup of the support of `X`
on its first diagonal and `d` is the least period of the opposite profile. -/
theorem Coequal.regular_induction_all (h : Coequal F G N) {n q : ℕ} (hn : n ≤ N)
    (vX : VanishesBelow (ent h.xM) N N) (vY : VanishesBelow (ent h.turn.xM) N n)
    (hq : diagList (ent h.xM) N q ≠ 0) (hmin : ∀ i < q, diagList (ent h.xM) N i = 0)
    (ht : ∃ t < q, diagList (ent h.turn.xM) n t ≠ 0)
    (hint : ∃ a, q < a ∧ a < N - q ∧ diagList (ent h.xM) N a ≠ 0) :
    ∃ (φ : PowerSeries HField) (p d : ℤ),
      PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
      AddSubgroup.closure (support (intList (diagList (ent h.xM) N))) =
        AddSubgroup.zmultiples p ∧
      ∀ r : ℕ, 0 < r → (r : ℤ) < p →
        XRegular d (xList h φ) r ∧ YRegular N p d ((N - n : ℕ) : ℤ) (yList h φ (N - n)) r ∧
          XGrid N p d q (xList h φ) r ∧
          YSingular N p d ((N - n : ℕ) : ℤ) q (yList h φ (N - n)) r := by
  obtain ⟨φ, p, d, G₀, h0, h1, hA, hT⟩ := h.exists_topLists_all hn vX vY hq hmin ht hint
  exact ⟨φ, p, d, h0, h1, hA, hT.regular_induction⟩

/-- **The entry of `sec:top` at equal totals.**  For the chosen mate `B`, either `B` loses at most
two labeled positions of `F` (the two-loss exit), or the normalized lists satisfy the three
assertions of the regular induction at every grade `0 < r < p`. -/
theorem Coequal.top_equal_totals_all (h : Coequal F G N)
    (vX : VanishesBelow (ent h.xM) N N) (vY : VanishesBelow (ent h.turn.xM) N N)
    (hX : ∃ a, diagList (ent h.xM) N a ≠ 0) (hY : ∃ b, diagList (ent h.turn.xM) N b ≠ 0) :
    ∃ (B : Diagram) (hB : Coequal F B N), (B = G ∨ B = rotate G) ∧
      ((losses F B).card ≤ 2 ∨
        ∃ (q : ℕ) (φ : PowerSeries HField) (p d : ℤ),
          PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
          AddSubgroup.closure (support (intList (diagList (ent hB.xM) N))) =
            AddSubgroup.zmultiples p ∧
          ∀ r : ℕ, 0 < r → (r : ℤ) < p →
            XRegular d (xList hB φ) r ∧ YRegular N p d 0 (yList hB φ 0) r ∧
              XGrid N p d q (xList hB φ) r ∧
              YSingular N p d 0 q (yList hB φ 0) r) := by
  obtain ⟨B, hB, hBG, vX', vY', q, hq, hmin, ht⟩ := h.exists_carrier vX vY hX hY
  refine ⟨B, hB, hBG, ?_⟩
  by_cases hint : ∃ a, q < a ∧ a < N - q ∧ diagList (ent hB.xM) N a ≠ 0
  swap
  · exact Or.inl (losses_le_two hB vX' hmin fun a h1 h2 =>
      by_contra fun c => hint ⟨a, h1, h2, c⟩)
  obtain ⟨φ, p, d, h0, h1, hA, hind⟩ :=
    hB.regular_induction_all le_rfl vX' vY' hq hmin ht hint
  rw [Nat.sub_self] at hind
  exact Or.inr ⟨q, φ, p, d, h0, h1, hA, hind⟩

end SkewExistenceAyb
