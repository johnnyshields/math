/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.PrefixSeparation

/-!
# The common beginning of two gaps, from the last raw

`subsec:stopped-pressures`: a new unequal item at a position `l` has last raw at least `l`
(`lem:first-coefficient`).  So two masks of excess one whose inputs differ at each new position
only by letters below it have the same items, through a common weak stop.
-/

namespace SkewExistenceAyb.ForceInputs

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
  SkewExistenceAyb.Coefficient

variable {n : ℕ} {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))} {v₁ v₂ : Fin (n + 1) → HField}

/-- **The next item from the letters.**  After a common cut before `l`, inputs whose difference
at `l` uses only letters below `l` have the same next item. -/
theorem next_item_eq_of_letters (t₁ : S₁.card = P₁.card + 1) (t₂ : S₂.card = P₂.card + 1)
    (h₁ : v₁ ∈ homog S₁ P₁) (h₂ : v₂ ∈ homog S₂ P₂) (e₁ : v₁ 0 = 1) (e₂ : v₂ 0 = 1)
    (l : Fin (n + 1)) (l1 : 0 < l.val)
    (cut : (S₁.filter fun x => x.val < l.val).card = (P₁.filter fun x => x.val < l.val).card + 1)
    (below : ∀ x : Fin (n + 1), x.val < l.val → (x ∈ S₁ ↔ x ∈ S₂) ∧ (x ∈ P₁ ↔ x ∈ P₂))
    (letters : v₁ l - v₂ l ∈ lettersBefore l.val) :
    ∃ e : Fin (n + 1), l ≤ e ∧ (∀ x ≤ e, (x ∈ S₁ ↔ x ∈ S₂) ∧ (x ∈ P₁ ↔ x ∈ P₂)) ∧
      (S₁.filter (· ≤ e)).card = (P₁.filter (· ≤ e)).card + 1 := by
  have ln := l.isLt
  obtain ⟨A, hA, sA, lA, gA⟩ := word_of_mask t₁ h₁ e₁
  obtain ⟨B, hB, sB, lB, gB⟩ := word_of_mask t₂ h₂ e₂
  have wordsBelow : ∀ k < l.val, wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    intro k hk
    have kn : k < n + 1 := by omega
    obtain ⟨y1, x1, _⟩ := lA ⟨k, kn⟩
    obtain ⟨y2, x2, _⟩ := lB ⟨k, kn⟩
    obtain ⟨bs, bp⟩ := below ⟨k, kn⟩ hk
    exact ⟨x2.trans ((if_congr bp.symm rfl rfl).trans x1.symm),
      y2.trans ((if_congr bs.symm rfl rfl).trans y1.symm)⟩
  set t : Fin (n + 1) := ⟨l.val - 1, by omega⟩ with ht
  have tl : t.val = l.val - 1 := rfl
  have fil : ∀ T : Finset (Fin (n + 1)), (T.filter fun x => x.val < l.val) = T.filter (· ≤ t) :=
    fun T => filter_congr fun x _ => by
      rw [Fin.le_def]
      omega
  have hA1 : heightB A (l.val - 1) = 1 := by
    have g := gA t
    rw [fil, fil] at cut
    change heightB A (l.val - 1) = _ at g
    rw [g]
    omega
  have hB1 : heightB B (l.val - 1) = 1 := by
    rw [← hA1]
    unfold heightB wordHeight
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [(wordsBelow i (by omega)).1, (wordsBelow i (by omega)).2]
  have cutA : IsCut A (l.val - 1) := ⟨by omega, hA1⟩
  have cutB : IsCut B (l.val - 1) := ⟨by omega, hB1⟩
  have itemEnd : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = n + 1 →
      IsCut D (l.val - 1) → ∃ e, e < n + 1 ∧ ItemEnd D l.val e := by
    intro D hD sD cutD
    have h := exists_item_of_cut (closedWord_wordX_wordY hD) (a := l.val) l1 (by omega) cutD.2
    rcases h with neutral | ⟨b, bN, item⟩
    · exact ⟨l.val, ln, ⟨by omega, neutral.2.2⟩, Or.inl rfl⟩
    · exact ⟨b, by omega, ⟨bN, item.ret⟩, Or.inr item⟩
  obtain ⟨eA, eAn, endA⟩ := itemEnd hA sA cutA
  obtain ⟨eB, _, endB⟩ := itemEnd hB sB cutB
  have same : eA = eB ∧ ∀ k, l.val ≤ k → k ≤ eA →
      wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    by_contra c
    have differs : eA ≠ eB ∨ ∃ k, l.val ≤ k ∧ k ≤ eA ∧
        ¬(wordX B k = wordX A k ∧ wordY B k = wordY A k) := by
      by_cases e : eA = eB
      · refine Or.inr ?_
        by_contra c'
        exact c ⟨e, fun k k1 k2 => by_contra fun d => c' ⟨k, k1, k2, d⟩⟩
      · exact Or.inl e
    obtain ⟨_, ⟨a, la, _, simple⟩, _⟩ := first_coefficient_spans hA hB (l := l.val) l1 cutA
      wordsBelow endA endB differs
    have zero : dh a (uA hB l.val - uA hA l.val) = 0 := by
      rw [(lB l).2.2, (lA l).2.2, ← neg_sub, dh_neg, letters a la, neg_zero]
    rcases simple with z | z
    · exact dh_ne_zero_of_simple (Or.inl z) zero
    · exact dh_ne_zero_of_simple (Or.inr z) zero
  have le := endA.le
  have words : ∀ k ≤ eA, wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    intro k hk
    rcases Nat.lt_or_ge k l.val with h | h
    · exact wordsBelow k h
    · exact same.2 k h hk
  refine ⟨⟨eA, eAn⟩, by rw [Fin.le_def]; exact le, fun x hx => ?_, ?_⟩
  · have xe : x.val ≤ eA := hx
    obtain ⟨y1, x1, _⟩ := lA x
    obtain ⟨y2, x2, _⟩ := lB x
    have w := words x.val xe
    rw [x2, x1, y2, y1] at w
    have bit : ∀ p q : Prop, [Decidable p] → [Decidable q] →
        (if p then (1 : ℤ) else 0) = (if q then 1 else 0) → (q ↔ p) := by
      intro p q _ _ h
      by_cases a : p <;> by_cases b : q <;> simp [a, b] at h ⊢
    exact ⟨bit _ _ w.2, bit _ _ w.1⟩
  · have g := gA ⟨eA, eAn⟩
    change heightB A eA = _ at g
    rw [endA.1.2] at g
    omega

/-- **The common beginning through a weak stop** (`subsec:stopped-pressures`).  Two masks of
excess one with head-one inputs, a common cut before `l₀`.  If at every position `l`,
`l₀ ≤ l ≤ m`, reached by common items the difference of the inputs uses only letters below `l`,
then the masks agree through a common stop at or past `m`. -/
theorem common_prefix (t₁ : S₁.card = P₁.card + 1) (t₂ : S₂.card = P₂.card + 1)
    (h₁ : v₁ ∈ homog S₁ P₁) (h₂ : v₂ ∈ homog S₂ P₂) (e₁ : v₁ 0 = 1) (e₂ : v₂ 0 = 1)
    {l₀ m : ℕ} (l₀1 : 0 < l₀) (l₀m : l₀ ≤ m) (mn : m ≤ n)
    (cut : (S₁.filter fun x => x.val < l₀).card = (P₁.filter fun x => x.val < l₀).card + 1)
    (below : ∀ x : Fin (n + 1), x.val < l₀ → (x ∈ S₁ ↔ x ∈ S₂) ∧ (x ∈ P₁ ↔ x ∈ P₂))
    (letters : ∀ l : Fin (n + 1), l₀ ≤ l.val → l.val ≤ m →
      (∀ x : Fin (n + 1), x.val < l.val → (x ∈ S₁ ↔ x ∈ S₂) ∧ (x ∈ P₁ ↔ x ∈ P₂)) →
      v₁ l - v₂ l ∈ lettersBefore l.val) :
    ∃ e : Fin (n + 1), m ≤ e.val ∧ (∀ x ≤ e, (x ∈ S₁ ↔ x ∈ S₂) ∧ (x ∈ P₁ ↔ x ∈ P₂)) ∧
      (S₁.filter (· ≤ e)).card = (P₁.filter (· ≤ e)).card + 1 := by
  have step : ∀ d l, m + 1 - l = d → l₀ ≤ l → l ≤ m →
      (S₁.filter fun x => x.val < l).card = (P₁.filter fun x => x.val < l).card + 1 →
      (∀ x : Fin (n + 1), x.val < l → (x ∈ S₁ ↔ x ∈ S₂) ∧ (x ∈ P₁ ↔ x ∈ P₂)) →
      ∃ e : Fin (n + 1), m ≤ e.val ∧ (∀ x ≤ e, (x ∈ S₁ ↔ x ∈ S₂) ∧ (x ∈ P₁ ↔ x ∈ P₂)) ∧
        (S₁.filter (· ≤ e)).card = (P₁.filter (· ≤ e)).card + 1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro l hd l0l lm cutl agr
      have ln : l < n + 1 := by omega
      obtain ⟨e, le, agree, stop⟩ := next_item_eq_of_letters t₁ t₂ h₁ h₂ e₁ e₂ ⟨l, ln⟩
        (show 0 < l by omega) cutl agr (letters ⟨l, ln⟩ l0l lm agr)
      have le' : l ≤ e.val := le
      rcases le_or_gt m e.val with h | h
      · exact ⟨e, h, agree, stop⟩
      have next : ∀ T : Finset (Fin (n + 1)),
          (T.filter fun x => x.val < e.val + 1) = T.filter (· ≤ e) := fun T =>
        filter_congr fun x _ => by
          rw [Fin.le_def]
          omega
      refine ih (m + 1 - (e.val + 1)) (by omega) (e.val + 1) rfl (by omega) (by omega)
        (by rw [next, next]; exact stop) fun x hx => agree x ?_
      rw [Fin.le_def]
      omega
  exact step _ l₀ rfl le_rfl l₀m cut below

/-- A witness: the two masks `({0}, ∅)` with input `1`. -/
example : ∃ e : Fin 2, 1 ≤ e.val ∧ (∀ x ≤ e, (x ∈ ({0} : Finset (Fin 2)) ↔ x ∈ ({0} : Finset _))
      ∧ (x ∈ (∅ : Finset (Fin 2)) ↔ x ∈ (∅ : Finset _))) ∧
    (({0} : Finset (Fin 2)).filter (· ≤ e)).card
      = ((∅ : Finset (Fin 2)).filter (· ≤ e)).card + 1 := by
  have mem : (Pi.single 0 1 : Fin 2 → HField) ∈ homog ({0} : Finset (Fin 2)) ∅ := by
    refine mem_homog.2 ⟨fun x hx => ?_, fun p hp => absurd hp (notMem_empty p)⟩
    rw [Pi.single_apply, ite_eq_right]
    exact fun h => hx (mem_singleton.2 h)
  exact common_prefix (n := 1) (v₁ := Pi.single 0 1) (v₂ := Pi.single 0 1) (l₀ := 1) (m := 1)
    (by decide) (by decide) mem mem (by simp) (by simp) Nat.one_pos le_rfl le_rfl (by decide)
    (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩) fun l _ _ _ => by
      rw [sub_self]
      exact zero_mem _

end SkewExistenceAyb.ForceInputs
