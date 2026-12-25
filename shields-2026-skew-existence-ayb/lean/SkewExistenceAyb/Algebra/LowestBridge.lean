/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.LowestStatement
import SkewExistenceAyb.Boundary.Diagonals

/-!
# The support-minimum lemma on the two diagonal lists

The diagonal lists of total `m` of `X` and of total `n` of `Y` on a coequal pair, extended by
zero to `ℤ`, satisfy the hypotheses of `lem:lowest`: they are skew lists and obey `eq:lowest`.
-/

namespace SkewExistenceAyb

open SkewGluing

/-- A list on `ℕ` extended by zero to `ℤ`. -/
def intList {K : Type*} [Zero K] (a : ℕ → K) (i : ℤ) : K := if 0 ≤ i then a i.toNat else 0

private theorem skewList_intList {K : Type*} [Field K] {a : ℕ → K} {m : ℕ} (h0 : a 0 = 0)
    (htop : ∀ i, m ≤ i → a i = 0) (hodd : ∀ i ≤ m, a (m - i) = -a i) :
    SkewList (intList a) m := by
  have pos : ∀ i, intList a i ≠ 0 → 0 < i := fun i hi => by
    by_contra c
    refine hi ?_
    unfold intList
    split_ifs
    · rwa [show i.toNat = 0 by omega]
    · rfl
  have lt : ∀ i, intList a i ≠ 0 → i < m := fun i hi => by
    by_contra c
    refine hi ?_
    unfold intList
    rw [ite_eq_left (by omega : 0 ≤ i)]
    exact htop _ (by omega)
  refine ⟨pos, lt, fun i => ?_⟩
  by_cases h : 0 ≤ i ∧ i ≤ m
  · unfold intList
    rw [ite_eq_left (by omega : (0 : ℤ) ≤ m - i), ite_eq_left h.1,
      show ((m : ℤ) - i).toNat = m - i.toNat by omega]
    exact hodd _ (by omega)
  have z : ∀ j : ℤ, ¬(0 < j ∧ j < m) → intList a j = 0 := fun j hj =>
    by_contra fun c => hj ⟨pos j c, lt j c⟩
  rw [z i (by omega), z (m - i) (by omega), neg_zero]

/-- The hypotheses of `lem:lowest` on a coequal pair: `lowest_minima_ne` and `lowest_profile`
apply to the two diagonal lists. -/
theorem Coequal.lowest_data {F G : Diagram} {N m n : ℕ} (h : Coequal F G N) (hm : m ≤ N)
    (hn : n ≤ N) (vX : VanishesBelow (ent h.xM) N m) (vY : VanishesBelow (ent h.turn.xM) N n) :
    SkewList (intList (diagList (ent h.xM) m)) m ∧
      SkewList (intList (diagList (ent h.turn.xM) n)) n ∧
      LowestEq (intList (diagList (ent h.xM) m)) (intList (diagList (ent h.turn.xM) n)) N
        (m + n) := by
  have top : ∀ (X : ℕ → ℕ → HField) (m : ℕ), diagList X m m = 0 →
      ∀ i, m ≤ i → diagList X m i = 0 := fun X m h0 i hi => by
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact h0
    · exact ite_eq_right (by omega)
  refine ⟨skewList_intList (h.diagList_zero hm) (top _ _ (h.diagList_top hm))
      (fun i hi => h.diagList_odd hi),
    skewList_intList (h.turn.diagList_zero hn) (top _ _ (h.turn.diagList_top hn))
      (fun i hi => h.turn.diagList_odd hi), ?_⟩
  intro i j k hi hiN hj hjN hk hkN hs
  have e : ∀ (a : ℕ → HField) (x : ℤ), 0 ≤ x → intList a x = a x.toNat := fun a x hx =>
    ite_eq_left hx
  simp only [e _ i hi, e _ j hj, e _ k hk]
  exact h.lowest_equation hm hn vX vY (by omega) (by omega) (by omega) (by omega)

end SkewExistenceAyb
