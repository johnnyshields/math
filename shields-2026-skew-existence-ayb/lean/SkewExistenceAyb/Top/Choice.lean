/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.Prefix
import SkewExistenceAyb.Top.TwoLoss

/-!
# The choice of the mate, at equal totals

Formalizes `shields-2026-skew-existence-ayb.tex`, `lem:lowest` as used at the entry of `sec:top`
when both readings have least total `N`: the two support minima are distinct, and the reading with
the larger one is taken as `X`.

* `Coequal.exists_carrier`: the choice.
* `Coequal.top_equal_totals`: with the chosen mate, either at most two losses, or the regular
  induction of `sec:top` (conditional on the post-switch signal when `q = p`).
-/

namespace SkewExistenceAyb.Top

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Induction Matrix Function Finset
open PowerSeries (coeff X)

variable {F G : Diagram} {N : ℕ}

private theorem xM_congr {G₁ G₂ : Diagram} (e : G₁ = G₂) (h₁ : Coequal F G₁ N)
    (h₂ : Coequal F G₂ N) : h₁.xM = h₂.xM := by
  subst e
  rfl

/-- The least active index of a list which is not zero. -/
private theorem exists_min {f : ℕ → HField} (h : ∃ a, f a ≠ 0) :
    ∃ q, f q ≠ 0 ∧ ∀ i < q, f i = 0 := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun i hi => by_contra fun c => Nat.find_min h hi c⟩

/-- **The choice of the mate** at equal totals: one of the readings `G`, `rotate G` has the larger
support minimum. -/
theorem _root_.SkewExistenceAyb.Coequal.exists_carrier (h : Coequal F G N)
    (vX : VanishesBelow (ent h.xM) N N) (vY : VanishesBelow (ent h.turn.xM) N N)
    (hX : ∃ a, diagList (ent h.xM) N a ≠ 0) (hY : ∃ b, diagList (ent h.turn.xM) N b ≠ 0) :
    ∃ (B : Diagram) (hB : Coequal F B N), (B = G ∨ B = rotate G) ∧
      VanishesBelow (ent hB.xM) N N ∧ VanishesBelow (ent hB.turn.xM) N N ∧
      ∃ q, diagList (ent hB.xM) N q ≠ 0 ∧ (∀ i < q, diagList (ent hB.xM) N i = 0) ∧
        ∃ t < q, diagList (ent hB.turn.xM) N t ≠ 0 := by
  obtain ⟨q, hq, hqmin⟩ := exists_min hX
  obtain ⟨t, ht, htmin⟩ := exists_min hY
  obtain ⟨skA, skB, hE⟩ := h.lowest_data le_rfl le_rfl vX vY
  have hnat : ∀ (f : ℕ → HField) (i : ℤ), intList f i ≠ 0 →
      ∃ m : ℕ, (m : ℤ) = i ∧ f m ≠ 0 := fun f i hi => by
    unfold intList at hi
    split_ifs at hi with h0
    · exact ⟨i.toNat, by omega, hi⟩
    · exact absurd rfl hi
  have hcast : ∀ (f : ℕ → HField) (i : ℕ), intList f i = f i := fun f i => by
    rw [intList, ite_eq_left (Int.natCast_nonneg i), Int.toNat_natCast]
  have hne : (q : ℤ) ≠ t := by
    refine lowest_minima_ne skA skB hE le_rfl le_rfl (by rwa [hcast]) (fun x hx => ?_)
      (by rwa [hcast]) (fun y hy => ?_)
    · obtain ⟨m, rfl, hm⟩ := hnat _ x hx
      exact_mod_cast not_lt.1 fun c => hm (hqmin m c)
    · obtain ⟨m, rfl, hm⟩ := hnat _ y hy
      exact_mod_cast not_lt.1 fun c => hm (htmin m c)
  rcases lt_or_gt_of_ne (show q ≠ t by exact_mod_cast hne) with c | c
  · have e : h.turn.turn.xM = h.xM := xM_congr SkewGluing.rotate_rotate _ _
    refine ⟨rotate G, h.turn, Or.inr rfl, vY, by rw [e]; exact vX, t, ht, htmin, q, c, ?_⟩
    rw [e]
    exact hq
  · exact ⟨G, h, Or.inl rfl, vX, vY, q, hq, hqmin, t, c, ht⟩

/-- **The entry of `sec:top` at equal totals.**  For the chosen mate `B`, either `B` loses at most
two labeled positions of `F` (the two-loss exit), or the normalized lists satisfy the three
assertions of the regular induction at every grade `0 < r < p`, given the post-switch signal when
`q = p`. -/
theorem _root_.SkewExistenceAyb.Coequal.top_equal_totals (h : Coequal F G N)
    (vX : VanishesBelow (ent h.xM) N N) (vY : VanishesBelow (ent h.turn.xM) N N)
    (hX : ∃ a, diagList (ent h.xM) N a ≠ 0) (hY : ∃ b, diagList (ent h.turn.xM) N b ≠ 0) :
    ∃ (B : Diagram) (hB : Coequal F B N), (B = G ∨ B = rotate G) ∧
      ((losses F B).card ≤ 2 ∨
        ∃ (q : ℕ) (φ : PowerSeries HField) (p d : ℤ),
          PowerSeries.constantCoeff φ = 0 ∧ coeff 1 φ = 1 ∧
          AddSubgroup.closure (support (intList (diagList (ent hB.xM) N))) =
            AddSubgroup.zmultiples p ∧
          (((q : ℤ) = p → ∀ c : ℕ, c < q →
              (∀ (u : ℕ) (i : ℤ), 0 < u → u ≤ c → p ≤ i → i + u ≤ N - p →
                xList hB φ u i = 0) →
              ∀ s, 0 < s → s ≤ c → coeff (q + s) hB.ratio = 0) →
            ∀ r : ℕ, 0 < r → (r : ℤ) < p →
              XRegular d (xList hB φ) r ∧ YRegular N p d 0 (yList hB φ 0) r ∧
                XGrid N p d q (xList hB φ) r ∧
                YSingular N p d 0 q (yList hB φ 0) r)) := by
  obtain ⟨B, hB, hBG, vX', vY', q, hq, hmin, ht⟩ := h.exists_carrier vX vY hX hY
  refine ⟨B, hB, hBG, ?_⟩
  by_cases hint : ∃ a, q < a ∧ a < N - q ∧ diagList (ent hB.xM) N a ≠ 0
  swap
  · exact Or.inl (losses_le_two hB vX' hmin fun a h1 h2 =>
      by_contra fun c => hint ⟨a, h1, h2, c⟩)
  obtain ⟨φ, p, d, h0, h1, hA, hind⟩ :=
    hB.regular_induction le_rfl vX' vY' hq hmin ht hint
  rw [Nat.sub_self] at hind
  exact Or.inr ⟨q, φ, p, d, h0, h1, hA, hind⟩

end SkewExistenceAyb.Top
