/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.CapWords
import SkewExistenceAyb.Layers.WeakHeads
import SkewExistenceAyb.Boundary.NativeSupport

/-!
# Label masks of an interval

The mask of a word on the sites `[p, p + c]`: a label `(i, true)` for an input at `p + i`, and a
label `(i, false)` for an absent test at `p + i`.  These are the masks of the weak heads and of the
end fragments in `lem:cap-input`.
-/

namespace SkewExistenceAyb.Caps

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Layers Finset

/-- The labels of `A` on `[p, p + c]`: inputs and absent tests. -/
def labels (A : Diagram) (p c : ℕ) : Finset (ℕ × Bool) :=
  (range (c + 1) ×ˢ univ).filter fun q =>
    if q.2 = true then p + q.1 ∈ boundaryY A else p + q.1 ∉ boundaryX A

theorem mem_labels_true {A : Diagram} {p c i : ℕ} :
    (i, true) ∈ labels A p c ↔ i ≤ c ∧ p + i ∈ boundaryY A := by
  simp [labels]

theorem mem_labels_false {A : Diagram} {p c i : ℕ} :
    (i, false) ∈ labels A p c ↔ i ≤ c ∧ p + i ∉ boundaryX A := by
  simp [labels]

theorem le_of_mem_labels {A : Diagram} {p c : ℕ} {q : ℕ × Bool} (h : q ∈ labels A p c) :
    q.1 ≤ c := by
  unfold labels at h
  rw [mem_filter, mem_product, mem_range] at h
  omega

/-- Equality of masks, site by site. -/
theorem labels_eq_iff {A B : Diagram} {p q c : ℕ} :
    labels A p c = labels B q c ↔ ∀ i ≤ c,
      (p + i ∈ boundaryY A ↔ q + i ∈ boundaryY B) ∧
        (p + i ∈ boundaryX A ↔ q + i ∈ boundaryX B) := by
  constructor
  · intro h i hi
    have y := Finset.ext_iff.1 h (i, true)
    have x := Finset.ext_iff.1 h (i, false)
    rw [mem_labels_true, mem_labels_true] at y
    rw [mem_labels_false, mem_labels_false] at x
    simp only [hi, true_and] at x y
    exact ⟨y, not_iff_not.1 x⟩
  · intro h
    ext ⟨i, b⟩
    cases b
    · rw [mem_labels_false, mem_labels_false]
      exact and_congr_right fun hi => not_congr (h i hi).2
    · rw [mem_labels_true, mem_labels_true]
      exact and_congr_right fun hi => (h i hi).1

/-- The number of labels is the width plus the rise of the two supports. -/
theorem card_labels (A : Diagram) (p c : ℕ) :
    ((labels A p c).card : ℤ) = (c + 1) + ∑ i ∈ range (c + 1),
      ((if p + i ∈ boundaryY A then (1 : ℤ) else 0)
        - if p + i ∈ boundaryX A then 1 else 0) := by
  unfold labels
  rw [card_filter, Nat.cast_sum, sum_product]
  have e : ∀ i ∈ range (c + 1), (∑ b : Bool, (((if (if b = true then p + i ∈ boundaryY A
      else p + i ∉ boundaryX A) then 1 else 0 : ℕ)) : ℤ))
      = 1 + ((if p + i ∈ boundaryY A then (1 : ℤ) else 0)
        - if p + i ∈ boundaryX A then 1 else 0) := by
    intro i _
    by_cases h1 : p + i ∈ boundaryY A <;> by_cases h2 : p + i ∈ boundaryX A <;> simp [h1, h2]
  rw [sum_congr rfl e, sum_add_distrib]
  simp

/-- A weak head between two cuts has `c + 1` labels. -/
theorem card_head {A : Diagram} (hA : IsConnectedSkew A) {p c : ℕ} (hp : 1 ≤ p)
    (h : p + c ≤ span A) (cut : heightB A (p - 1) = 1) (cut' : heightB A (p + c) = 1) :
    (labels A p c).card = c + 1 := by
  have bal := height_interval hA hp h
  rw [cut, cut'] at bal
  have := card_labels A p c
  omega

/-- The gains of `G` over `F` on a head are the labels of `G` which are not labels of `F`. -/
theorem sum_gain (F G : Diagram) (p c : ℕ) :
    ∑ i ∈ range (c + 1), gain F G (p + i) = (labels G p c \ labels F p c).card := by
  have e : labels G p c \ labels F p c = (range (c + 1) ×ˢ (univ : Finset Bool)).filter fun q =>
      (if q.2 = true then p + q.1 ∈ boundaryY G else p + q.1 ∉ boundaryX G) ∧
        ¬ (if q.2 = true then p + q.1 ∈ boundaryY F else p + q.1 ∉ boundaryX F) := by
    ext q
    unfold labels
    simp only [mem_sdiff, mem_filter]
    tauto
  rw [e, card_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  unfold gain
  by_cases h1 : p + i ∈ boundaryY G <;> by_cases h2 : p + i ∈ boundaryY F <;>
    by_cases h3 : p + i ∈ boundaryX F <;> by_cases h4 : p + i ∈ boundaryX G <;>
    simp [h1, h2, h3, h4]

/-- Turning exchanges inputs with tests, reverses the sites and complements the mask. -/
theorem mem_labels_rotate {A : Diagram} (hA : IsConnectedSkew A) {p c i : ℕ} (h : p + c ≤ span A)
    (hi : i ≤ c) (b : Bool) :
    (i, b) ∈ labels (rotate A) p c ↔ (c - i, !b) ∉ labels A (span A - (p + c)) c := by
  have e : span A - (p + c) + (c - i) = span A - (p + i) := by omega
  have le : p + i ≤ span A := by omega
  have ci : c - i ≤ c := by omega
  cases b
  · rw [Bool.not_false, mem_labels_false, mem_labels_true, mem_boundaryX_rotate hA, e]
    simp [hi, le]
  · rw [Bool.not_true, mem_labels_true, mem_labels_false, mem_boundaryY_rotate hA, e]
    simp [hi, ci, le]

/-- The height of the turned word. -/
theorem height_rotate {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} (hk : k < span A) :
    heightB (rotate A) k = heightB A (span A - k - 1) := by
  have cw := closedWord_wordX_wordY hA
  have total : heightB A (span A) = 0 := cw.height_span
  unfold heightB wordHeight at total ⊢
  have split : span A + 1 = (span A - k - 1 + 1) + (k + 1) := by omega
  rw [split, sum_range_add] at total
  have refl : ∑ i ∈ range (k + 1), (wordY (rotate A) i - wordX (rotate A) i)
      = -∑ i ∈ range (k + 1), (wordY A (span A - k - 1 + 1 + i)
          - wordX A (span A - k - 1 + 1 + i)) := by
    rw [← sum_neg_distrib, ← sum_range_reflect (fun i => -(wordY A (span A - k - 1 + 1 + i)
          - wordX A (span A - k - 1 + 1 + i))) (k + 1)]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [wordY_rotate hA (by omega), wordX_rotate hA (by omega),
      show span A - k - 1 + 1 + (k + 1 - 1 - i) = span A - i by omega]
    ring
  rw [refl]
  omega

/-- **The input determines the mask**: two words whose inputs agree through `c` have the same
initial fragment on `c + 1` sites. -/
theorem labels_of_uA_eq {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {c : ℕ}
    (ha : c < span A) (hb : c < span B) (h : ∀ k ≤ c, uA hA k = uA hB k) :
    labels A 0 c = labels B 0 c := by
  rw [labels_eq_iff]
  intro i hi
  rw [zero_add]
  have v : vA hA i = vA hB i := by
    unfold vA heat
    exact sum_congr rfl fun j hj => by
      rw [mem_range] at hj
      rw [h j (by omega)]
  refine ⟨?_, ?_⟩
  · rw [← uA_ne_zero_iff hA, ← uA_ne_zero_iff hB, h i hi]
  · rw [← vA_eq_zero_iff hA (by omega), ← vA_eq_zero_iff hB (by omega), v]

/-- **The mask of a cut initial fragment determines its input**: if `A` is cut after `c` and `B`
has the same mask on `[0, c]`, their inputs agree through `c`. -/
theorem uA_eq_of_labels {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) {c : ℕ}
    (ha : c < span A) (hb : c < span B) (cut : heightB A c = 1)
    (same : labels A 0 c = labels B 0 c) : ∀ k ≤ c, uA hA k = uA hB k := by
  rw [labels_eq_iff] at same
  simp only [zero_add] at same
  intro k hk
  have key := (weak_system hA ha cut 0).2 (fun j => uA hA j - uA hB j) ?_ ?_ ?_ k hk
  · exact sub_eq_zero.1 key
  · change uA hA 0 - uA hB 0 = 0
    rw [uA_zero, uA_zero, sub_self]
  · intro j hj hjY
    change uA hA j - uA hB j = 0
    rw [(isInput_uA hA).support j hjY,
      (isInput_uA hB).support j fun m => hjY ((same j hj).1.2 m), sub_self]
  · intro j hj
    have m := mem_upTo.1 hj
    have split : heat (fun j => uA hA j - uA hB j) j = heat (uA hA) j - heat (uA hB) j := by
      unfold heat
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [split, (isInput_uA hA).test j m.2.2 (by omega),
      (isInput_uA hB).test j ((same j m.2.1).2.1 m.2.2) (by omega), sub_self]

/-- Words with equal bits below `t` have the same initial fragment. -/
theorem labels_of_agree {A B : Diagram} {t c : ℕ} (ha : t ≤ span A) (hb : t ≤ span B) (hc : c < t)
    (h : ∀ k < t, wordX B k = wordX A k ∧ wordY B k = wordY A k) :
    labels B 0 c = labels A 0 c := by
  rw [labels_eq_iff]
  intro i hi
  have it : i < t := by omega
  have r : ∀ {D : Diagram}, t ≤ span D → i < span D + 1 := fun hD => by omega
  unfold boundaryX boundaryY
  simp only [zero_add, mem_filter, mem_range, r ha, r hb, true_and, (h i it).1, (h i it).2,
    and_self]

end SkewExistenceAyb.Caps
