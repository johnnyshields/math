/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Statements
import SkewGluing.Decoder.Util

/-!
# `app:edits`: at least two losses

Two coequal connected diagrams which are not translates have at least two losses: with no loss
the words agree, and a single loss would move one bit within one label and change the area.  Hence
`lem:losses` reduces to the case of exactly two losses.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words

variable {A B : Diagram}

theorem eq_translate_of_boundary (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : span A = span B) (hX : boundaryX A = boundaryX B)
    (hY : boundaryY A = boundaryY B) : ∃ v, B = SkewGluing.translate v A := by
  have hcA := closedWord_wordX_wordY hA
  have hcB : ClosedWord (span A) (wordX B) (wordY B) := hspan ▸ closedWord_wordX_wordY hB
  have bits : ∀ {a b : ℤ}, a = 0 ∨ a = 1 → b = 0 ∨ b = 1 → (a = 1 ↔ b = 1) → a = b := by
    intro a b ha hb hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hab ⊢
  have hw : ∀ k, k ≤ span A → wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    intro k hk
    constructor
    · have : k ∈ boundaryX A ↔ k ∈ boundaryX B := by rw [hX]
      simp only [boundaryX, Finset.mem_filter, Finset.mem_range, ← hspan] at this
      exact bits (hcB.binary_le hk).1 (hcA.binary_le hk).1
        (by simpa [Nat.lt_succ_of_le hk] using this.symm)
    · have : k ∈ boundaryY A ↔ k ∈ boundaryY B := by rw [hY]
      simp only [boundaryY, Finset.mem_filter, Finset.mem_range, ← hspan] at this
      exact bits (hcB.binary_le hk).2 (hcA.binary_le hk).2
        (by simpa [Nat.lt_succ_of_le hk] using this.symm)
  obtain ⟨C, -, -, -, huniq⟩ := exists_connectedSkew_of_closedWord hcA
  obtain ⟨v1, h1⟩ := huniq A hA rfl fun k _ => ⟨rfl, rfl⟩
  obtain ⟨v2, h2⟩ := huniq B hB hspan.symm hw
  refine ⟨v2 - v1, ?_⟩
  rw [h2, h1]
  simp only [SkewGluing.translate, Finset.image_image]
  exact Finset.image_congr fun x _ => by simp only [Function.comp]; abel

/-- The losses split into the two labels. -/
theorem card_losses (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (hspan : span A = span B) :
    (losses A B).card =
      (boundaryY A \ boundaryY B).card + (boundaryX B \ boundaryX A).card := by
  have hcA := closedWord_wordX_wordY hA
  have hcB : ClosedWord (span A) (wordX B) (wordY B) := hspan ▸ closedWord_wordX_wordY hB
  have h : losses A B = (boundaryY A \ boundaryY B).image (fun k => (Label.Y, k)) ∪
      (boundaryX B \ boundaryX A).image (fun k => (Label.X, k)) := by
    ext ⟨ℓ, k⟩
    have key : k ≤ span A →
        ((wordY B k = 0 ↔ wordY B k ≠ 1) ∧ (wordX A k = 0 ↔ wordX A k ≠ 1)) := by
      intro hk
      have h1 := (hcB.binary_le hk).2
      have h2 := (hcA.binary_le hk).1
      omega
    have hmem : (ℓ, k) ∈ losses A B ↔ k < span A + 1 ∧ support (wordX A) (wordY A) ℓ k = 1 ∧
        support (wordX B) (wordY B) ℓ k = 0 := by
      unfold losses
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have : ℓ ∈ ({.X, .Y} : Finset Label) := by cases ℓ <;> simp
      simp only [this, true_and]
    have hY : (ℓ, k) ∈ (boundaryY A \ boundaryY B).image (fun k => (Label.Y, k)) ↔
        ℓ = .Y ∧ k ∈ boundaryY A ∧ k ∉ boundaryY B := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, e⟩
        cases e
        exact ⟨rfl, Finset.mem_sdiff.mp hj⟩
      · rintro ⟨rfl, hj⟩
        exact ⟨k, Finset.mem_sdiff.mpr hj, rfl⟩
    have hX : (ℓ, k) ∈ (boundaryX B \ boundaryX A).image (fun k => (Label.X, k)) ↔
        ℓ = .X ∧ k ∈ boundaryX B ∧ k ∉ boundaryX A := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨j, hj, e⟩
        cases e
        exact ⟨rfl, Finset.mem_sdiff.mp hj⟩
      · rintro ⟨rfl, hj⟩
        exact ⟨k, Finset.mem_sdiff.mpr hj, rfl⟩
    have memX : ∀ C : Diagram, span C = span A →
        (k ∈ boundaryX C ↔ k < span A + 1 ∧ wordX C k = 1) := by
      intro C hC; unfold boundaryX; rw [Finset.mem_filter, Finset.mem_range, hC]
    have memY : ∀ C : Diagram, span C = span A →
        (k ∈ boundaryY C ↔ k < span A + 1 ∧ wordY C k = 1) := by
      intro C hC; unfold boundaryY; rw [Finset.mem_filter, Finset.mem_range, hC]
    rw [hmem, Finset.mem_union, hY, hX, memX A rfl, memX B hspan.symm, memY A rfl,
      memY B hspan.symm]
    cases ℓ
    · simp only [support, reduceCtorEq, false_and, false_or, true_and]
      by_cases hk : k < span A + 1
      · have := key (by omega)
        simp only [hk, true_and]
        omega
      · simp only [hk, false_and]
    · simp only [support, reduceCtorEq, false_and, or_false, true_and]
      by_cases hk : k < span A + 1
      · have := key (by omega)
        simp only [hk, true_and]
        omega
      · simp only [hk, false_and]
  rw [h, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (Prod.mk_right_injective _),
    Finset.card_image_of_injective _ (Prod.mk_right_injective _)]
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨k, -, rfl⟩ ⟨j, -, hj⟩
  exact Label.noConfusion (congrArg Prod.fst hj)

/-- The area is the sum of the heights of the words. -/
theorem card_eq_sum_wordHeight (hA : IsConnectedSkew A) :
    (A.card : ℤ) = ∑ k ∈ Finset.range (span A), wordHeight (wordX A) (wordY A) k := by
  rw [card_eq_sum_height hA]
  exact Finset.sum_congr rfl fun k hk => (heightB_eq_height hA (Finset.mem_range.mp hk)).symm

private theorem sum_step (N p : ℕ) (hp : p < N) :
    ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1), (if i = p then (1 : ℤ) else 0)
      = (N : ℤ) - p := by
  have h : ∀ k, ∑ i ∈ Finset.range (k + 1), (if i = p then (1 : ℤ) else 0)
      = if p ≤ k then 1 else 0 := by
    intro k
    rw [Finset.sum_ite_eq' (Finset.range (k + 1)) p fun _ => (1 : ℤ)]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  simp only [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.range N).filter (fun k => p ≤ k) = Finset.Ico p N := by
    ext k; simp [and_comm]
  rw [this, Nat.card_Ico]
  omega

/-- Moving one unit of charge changes the area: if the charges of `A` and `B` differ by
`[· = p] - [· = q]` with `p ≠ q` below the span, the areas differ. -/
theorem card_ne_of_charge_move (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : span A = span B) {p q : ℕ} (hp : p < span A) (hq : q < span A) (hpq : p ≠ q)
    (h : ∀ i < span A, wordY A i - wordX A i =
      (wordY B i - wordX B i) + ((if i = p then 1 else 0) - (if i = q then 1 else 0))) :
    A.card ≠ B.card := by
  intro hc
  have e : ∑ k ∈ Finset.range (span A), wordHeight (wordX A) (wordY A) k
      = ∑ k ∈ Finset.range (span A), wordHeight (wordX B) (wordY B) k + ((q : ℤ) - p) := by
    have hk : ∀ k ∈ Finset.range (span A), wordHeight (wordX A) (wordY A) k
        = wordHeight (wordX B) (wordY B) k
          + (∑ i ∈ Finset.range (k + 1), (if i = p then (1 : ℤ) else 0)
            - ∑ i ∈ Finset.range (k + 1), (if i = q then (1 : ℤ) else 0)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      unfold wordHeight
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact h i (by omega)
    rw [Finset.sum_congr rfl hk, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_step _ _ hp, sum_step _ _ hq]
    ring
  rw [← card_eq_sum_wordHeight hA, hspan, ← card_eq_sum_wordHeight hB, hc] at e
  omega

/-- **At least two losses**: coequal connected diagrams which are not translates of one another
have at least two losses (`app:edits`, first paragraph). -/
theorem two_le_card_losses (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) (hne : ¬ IsTranslate A B) : 2 ≤ (losses A B).card := by
  obtain ⟨hspan, hcard, hcX, hcY⟩ := coequal_invariants hA hB h
  have hcA := closedWord_wordX_wordY hA
  have hcB : ClosedWord (span A) (wordX B) (wordY B) := hspan ▸ closedWord_wordX_wordY hB
  have sX : (boundaryX B \ boundaryX A).card = (boundaryX A \ boundaryX B).card :=
    Finset.card_sdiff_comm hcX.symm
  have sY : (boundaryY B \ boundaryY A).card = (boundaryY A \ boundaryY B).card :=
    Finset.card_sdiff_comm hcY.symm
  have same : ∀ {s t : Finset ℕ}, s.card = t.card → (s \ t).card = 0 → s = t := by
    intro s t hst h0
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
    exact Finset.eq_of_subset_of_card_le h0 hst.ge
  have memY : ∀ (C : Diagram), span C = span A → ∀ k, k ∈ boundaryY C ↔
      k ≤ span A ∧ wordY C k = 1 := by
    intro C hC k; simp [boundaryY, hC]
  have memX : ∀ (C : Diagram), span C = span A → ∀ k, k ∈ boundaryX C ↔
      k ≤ span A ∧ wordX C k = 1 := by
    intro C hC k; simp [boundaryX, hC]
  rw [card_losses hA hB hspan, sX]
  by_contra hlt
  have cases3 : ((boundaryY A \ boundaryY B).card = 0 ∧ (boundaryX A \ boundaryX B).card = 0) ∨
      ((boundaryY A \ boundaryY B).card = 1 ∧ (boundaryX A \ boundaryX B).card = 0) ∨
      ((boundaryY A \ boundaryY B).card = 0 ∧ (boundaryX A \ boundaryX B).card = 1) := by omega
  rcases cases3 with ⟨y0, x0⟩ | ⟨y1, x0⟩ | ⟨y0, x1⟩
  · exact hne (eq_translate_of_boundary hA hB hspan (same hcX x0) (same hcY y0))
  · have hX := same hcX x0
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp y1
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (sY.trans y1)
    have hp' : p ∈ boundaryY A \ boundaryY B := hp ▸ Finset.mem_singleton_self p
    have hq' : q ∈ boundaryY B \ boundaryY A := hq ▸ Finset.mem_singleton_self q
    rw [Finset.mem_sdiff, memY A rfl, memY B hspan.symm] at hp' hq'
    have hpN : p < span A := by
      refine lt_of_le_of_ne hp'.1.1 fun e => ?_
      have := hp'.1.2; rw [e, hcA.cap_span.1] at this; omega
    have hqN : q < span A := by
      refine lt_of_le_of_ne hq'.1.1 fun e => ?_
      have := hq'.1.2; rw [e, hcB.cap_span.1] at this; omega
    refine card_ne_of_charge_move hA hB hspan hpN hqN
      (fun e => hp'.2 (e ▸ hq'.1)) (fun i hi => ?_) hcard
    have hx : wordX A i = wordX B i := by
      have h1 : i ∈ boundaryX A ↔ i ∈ boundaryX B := by rw [hX]
      rw [memX A rfl, memX B hspan.symm] at h1
      have b1 := (hcA.binary_le hi.le).1
      have b2 := (hcB.binary_le hi.le).1
      have hi' : i ≤ span A := hi.le
      simp only [hi', true_and] at h1
      omega
    have b1 := (hcA.binary_le hi.le).2
    have b2 := (hcB.binary_le hi.le).2
    have hi' : i ≤ span A := hi.le
    by_cases hip : i = p
    · subst hip
      have hiq : i ≠ q := fun e => hp'.2 (e ▸ hq'.1)
      have : wordY B i ≠ 1 := fun e => hp'.2 ⟨hi', e⟩
      rw [ite_eq_left rfl, ite_eq_right hiq]
      have := hp'.1.2
      omega
    by_cases hiq : i = q
    · subst hiq
      have : wordY A i ≠ 1 := fun e => hq'.2 ⟨hi', e⟩
      rw [ite_eq_right hip, ite_eq_left rfl]
      have := hq'.1.2
      omega
    rw [ite_eq_right hip, ite_eq_right hiq]
    have h1 : i ∈ boundaryY A ↔ i ∈ boundaryY B := by
      constructor
      · intro hm
        by_contra hm'
        have : i ∈ boundaryY A \ boundaryY B := Finset.mem_sdiff.mpr ⟨hm, hm'⟩
        rw [hp, Finset.mem_singleton] at this
        exact hip this
      · intro hm
        by_contra hm'
        have : i ∈ boundaryY B \ boundaryY A := Finset.mem_sdiff.mpr ⟨hm, hm'⟩
        rw [hq, Finset.mem_singleton] at this
        exact hiq this
    rw [memY A rfl, memY B hspan.symm] at h1
    simp only [hi', true_and] at h1
    omega
  · have hY := same hcY y0
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (sX.trans x1)
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp x1
    have hp' : p ∈ boundaryX B \ boundaryX A := hp ▸ Finset.mem_singleton_self p
    have hq' : q ∈ boundaryX A \ boundaryX B := hq ▸ Finset.mem_singleton_self q
    rw [Finset.mem_sdiff, memX A rfl, memX B hspan.symm] at hp' hq'
    have hpN : p < span A := by
      refine lt_of_le_of_ne hp'.1.1 fun e => ?_
      exact hp'.2 ⟨hp'.1.1, by rw [e, hcA.cap_span.2]⟩
    have hqN : q < span A := by
      refine lt_of_le_of_ne hq'.1.1 fun e => ?_
      exact hq'.2 ⟨hq'.1.1, by rw [e, hcB.cap_span.2]⟩
    refine card_ne_of_charge_move hA hB hspan hpN hqN
      (fun e => hp'.2 (e ▸ hq'.1)) (fun i hi => ?_) hcard
    have hy : wordY A i = wordY B i := by
      have h1 : i ∈ boundaryY A ↔ i ∈ boundaryY B := by rw [hY]
      rw [memY A rfl, memY B hspan.symm] at h1
      have b1 := (hcA.binary_le hi.le).2
      have b2 := (hcB.binary_le hi.le).2
      have hi' : i ≤ span A := hi.le
      simp only [hi', true_and] at h1
      omega
    have b1 := (hcA.binary_le hi.le).1
    have b2 := (hcB.binary_le hi.le).1
    have hi' : i ≤ span A := hi.le
    by_cases hip : i = p
    · subst hip
      have hiq : i ≠ q := fun e => hp'.2 (e ▸ hq'.1)
      have : wordX A i ≠ 1 := fun e => hp'.2 ⟨hi', e⟩
      rw [ite_eq_left rfl, ite_eq_right hiq]
      have := hp'.1.2
      omega
    by_cases hiq : i = q
    · subst hiq
      have : wordX B i ≠ 1 := fun e => hq'.2 ⟨hi', e⟩
      rw [ite_eq_right hip, ite_eq_left rfl]
      have := hq'.1.2
      omega
    rw [ite_eq_right hip, ite_eq_right hiq]
    have h1 : i ∈ boundaryX A ↔ i ∈ boundaryX B := by
      constructor
      · intro hm
        by_contra hm'
        have : i ∈ boundaryX A \ boundaryX B := Finset.mem_sdiff.mpr ⟨hm, hm'⟩
        rw [hq, Finset.mem_singleton] at this
        exact hiq this
      · intro hm
        by_contra hm'
        have : i ∈ boundaryX B \ boundaryX A := Finset.mem_sdiff.mpr ⟨hm, hm'⟩
        rw [hp, Finset.mem_singleton] at this
        exact hip this
    rw [memX A rfl, memX B hspan.symm] at h1
    simp only [hi', true_and] at h1
    omega

/-- `lem:losses` with exactly two losses: what remains of it. -/
def TwoLossesStatement (N : ℕ) : Prop :=
  FirstMarkBelow N → ∀ (F G : Diagram) (h : IsNonrotationPair F G), span F = N →
    (∃ B : Diagram, (B = G ∨ B = rotate G) ∧ (losses F B).card = 2) →
    OrientedConclusion F G h.left

/-- **`lem:losses` reduces to exactly two losses.** -/
theorem losses_of_two {N : ℕ} (h2 : TwoLossesStatement N) : LossesStatement N := by
  rintro hF F G h hN ⟨B, hB, hle⟩
  refine h2 hF F G h hN ⟨B, hB, le_antisymm hle ?_⟩
  rcases hB with rfl | rfl
  · exact two_le_card_losses h.left h.right h.coequal h.not_same
  refine two_le_card_losses h.left (isConnectedSkew_rotate h.right)
    (h.coequal.trans (cellSchur_rotate G).symm) fun ⟨v, hv⟩ => h.not_turn ⟨-v, ?_⟩
  have := congrArg SkewGluing.rotate hv
  rwa [SkewGluing.rotate_rotate, rotate_translate_eq] at this

end SkewExistenceAyb.Induction
