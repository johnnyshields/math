/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The last square component of a pair of seat lists

For a row list \(S\) and a column list \(T\) of seats \(0,\ldots,w\) with \(w\in S\), \(w\notin T\)
and equally many rows and columns, the last square component is the shortest block \([c,w]\)
with as many rows as columns.  Its start \(c\) is a column and not a row, and the span
\(d=w-c\) is positive.
-/

namespace SkewRestorationBash

namespace LastComponent

/-- Rows minus columns on the block \([k,\infty)\). -/
def bal (S T : Finset ℕ) (k : ℕ) : ℤ :=
  ((S.filter (fun x => k ≤ x)).card : ℤ) - (T.filter (fun x => k ≤ x)).card

theorem card_filter_succ (S : Finset ℕ) (k : ℕ) :
    (S.filter (fun x => k ≤ x)).card =
      (S.filter (fun x => k + 1 ≤ x)).card + if k ∈ S then 1 else 0 := by
  by_cases h : k ∈ S
  · have : S.filter (fun x => k ≤ x) = insert k (S.filter (fun x => k + 1 ≤ x)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hk⟩
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hlt⟩
      · rintro (rfl | ⟨hx, hk⟩)
        · exact ⟨h, le_rfl⟩
        · exact ⟨hx, by omega⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
    simp [h]
  · have : S.filter (fun x => k ≤ x) = S.filter (fun x => k + 1 ≤ x) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hk⟩
        refine ⟨hx, ?_⟩
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · exact absurd hx h
        · exact hlt
      · rintro ⟨hx, hk⟩
        exact ⟨hx, by omega⟩
    rw [this]; simp [h]

theorem bal_step (S T : Finset ℕ) (k : ℕ) :
    bal S T k = bal S T (k + 1) + (if k ∈ S then 1 else 0) - (if k ∈ T then 1 else 0) := by
  unfold bal
  rw [card_filter_succ S k, card_filter_succ T k]
  push_cast
  split_ifs <;> ring

theorem bal_zero {S T : Finset ℕ} (h : S.card = T.card) : bal S T 0 = 0 := by
  unfold bal
  simp [h]

theorem bal_top {S T : Finset ℕ} {w : ℕ} (hw : w ∈ S) (hwT : w ∉ T) (hS : ∀ x ∈ S, x ≤ w)
    (hT : ∀ x ∈ T, x ≤ w) : bal S T w = 1 := by
  unfold bal
  have h1 : S.filter (fun x => w ≤ x) = {w} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hk⟩; have := hS x hx; omega
    · rintro rfl; exact ⟨hw, le_rfl⟩
  have h2 : T.filter (fun x => w ≤ x) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hx hk
    have := hT x hx
    have : x = w := by omega
    exact hwT (this ▸ hx)
  rw [h1, h2]; simp

/-- The last square component: a start \(c<w\), a column and not a row, with the block \([c,w]\)
square and no shorter block \([k,w]\), \(c<k\le w\), square. -/
theorem exists_last_component {S T : Finset ℕ} {w : ℕ} (hw : w ∈ S) (hwT : w ∉ T)
    (hS : ∀ x ∈ S, x ≤ w) (hT : ∀ x ∈ T, x ≤ w) (hcard : S.card = T.card) :
    ∃ c, c < w ∧ c ∈ T ∧ c ∉ S ∧ bal S T c = 0 ∧ ∀ k, c < k → k ≤ w → 0 < bal S T k := by
  have htop := bal_top hw hwT hS hT
  have h0 := bal_zero hcard
  classical
  have hex : ∃ k, k ≤ w ∧ bal S T k = 0 := ⟨0, Nat.zero_le _, h0⟩
  set c := Nat.findGreatest (fun k => bal S T k = 0) w with hc
  have hspec : bal S T c = 0 := Nat.findGreatest_spec (P := fun k => bal S T k = 0)
    (Nat.zero_le w) h0
  have hcw : c ≤ w := Nat.findGreatest_le w
  have hbig : ∀ k, c < k → k ≤ w → bal S T k ≠ 0 := fun k hk hkw =>
    Nat.findGreatest_is_greatest (P := fun k => bal S T k = 0) hk hkw
  have hlt : c < w := by
    rcases Nat.eq_or_lt_of_le hcw with h | h
    · rw [h] at hspec; omega
    · exact h
  have hpos : ∀ k, c < k → k ≤ w → 0 < bal S T k := by
    intro k hk hkw
    have key : ∀ m k, k + m = w → c < k → 0 < bal S T k := by
      intro m
      induction m with
      | zero => intro k hk _; have : k = w := by omega
                subst this; omega
      | succ m ih =>
        intro k hk hck
        have hne := hbig k hck (by omega)
        have h2 := ih (k + 1) (by omega) (by omega)
        have hs := bal_step S T k
        split_ifs at hs <;> omega
    exact key (w - k) k (by omega) hk
  have h1 := hpos (c + 1) (by omega) (by omega)
  have hs := bal_step S T c
  refine ⟨c, hlt, ?_, ?_, hspec, hpos⟩
  · by_contra h; split_ifs at hs <;> omega
  · by_contra h; split_ifs at hs <;> omega

end LastComponent

end SkewRestorationBash
