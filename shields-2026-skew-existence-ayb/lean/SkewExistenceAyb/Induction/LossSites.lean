/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Losses

/-!
# `app:edits`: the labeled sites of the losses

For coequal connected diagrams the losses and the gains are equally many, and their positions have
equal sums (equal areas).  With two losses this is the relation `y - x = w - z` between the four
labeled sites of `subsec:terminal-products`.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words

variable {A B : Diagram}

/-- The area as a weighted sum of the two support labels. -/
theorem card_eq_sum_support (hA : IsConnectedSkew A) :
    (A.card : ℤ) = ∑ i ∈ Finset.range (span A + 1), ((span A : ℤ) - i) *
      (support (wordX A) (wordY A) .Y i + support (wordX A) (wordY A) .X i - 1) := by
  rw [card_eq_sum_wordHeight hA, Finset.sum_range_succ]
  simp only [sub_self, zero_mul, add_zero]
  have h : ∀ N : ℕ, ∀ c : ℕ → ℤ, ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1), c i
      = ∑ i ∈ Finset.range N, ((N : ℤ) - i) * c i := by
    intro N c
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => c i),
        Finset.sum_range_succ (fun i : ℕ => (((N + 1 : ℕ) : ℤ) - i) * c i), ← add_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by push_cast; ring
      · push_cast; ring
  unfold wordHeight
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [support]; ring

/-- **The losses and the gains of a coequal pair are equally many, with equal position sums.** -/
theorem losses_balance (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) :
    (losses A B).card = (losses B A).card ∧
      ∑ v ∈ losses A B, v.2 = ∑ v ∈ losses B A, v.2 := by
  obtain ⟨hspan, hcard, hcX, hcY⟩ := coequal_invariants hA hB h
  have hc : (losses A B).card = (losses B A).card := by
    rw [card_losses hA hB hspan, card_losses hB hA hspan.symm,
      Finset.card_sdiff_comm hcY, Finset.card_sdiff_comm hcX.symm]
  refine ⟨hc, ?_⟩
  have hcA := closedWord_wordX_wordY hA
  have hcB : ClosedWord (span A) (wordX B) (wordY B) := hspan ▸ closedWord_wordX_wordY hB
  set N := span A with hN
  set grid := ({.X, .Y} : Finset Label) ×ˢ Finset.range (N + 1) with hgrid
  have eAB : losses A B = grid.filter fun v =>
      support (wordX A) (wordY A) v.1 v.2 = 1 ∧ support (wordX B) (wordY B) v.1 v.2 = 0 := rfl
  have eBA : losses B A = grid.filter fun v =>
      support (wordX B) (wordY B) v.1 v.2 = 1 ∧ support (wordX A) (wordY A) v.1 v.2 = 0 := by
    unfold losses; rw [← hspan]
  have pair : ∀ (f : ℕ → ℤ), ∑ v ∈ grid, f v.2 *
        (support (wordX A) (wordY A) v.1 v.2 - support (wordX B) (wordY B) v.1 v.2)
      = ∑ v ∈ losses A B, f v.2 - ∑ v ∈ losses B A, f v.2 := by
    intro f
    rw [eAB, eBA, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' : v.2 ≤ N := by
      rw [hgrid, Finset.mem_product, Finset.mem_range] at hv; omega
    rcases support_binary hcA v.1 hv' with a | a <;>
      rcases support_binary hcB v.1 hv' with b | b <;> simp [a, b]
  have area : ∑ v ∈ grid, ((N : ℤ) - v.2) *
      (support (wordX A) (wordY A) v.1 v.2 - support (wordX B) (wordY B) v.1 v.2) = 0 := by
    have eA := card_eq_sum_support hA
    have eB := card_eq_sum_support hB
    rw [← hN] at eA
    rw [← hspan, ← hcard] at eB
    have := eA.symm.trans eB
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    rw [hgrid, Finset.sum_product_right]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    rw [Finset.sum_pair (by decide)]
    ring
  rw [pair (fun i => (N : ℤ) - i), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_const, hc] at area
  have : ((∑ v ∈ losses A B, v.2 : ℕ) : ℤ) = ((∑ v ∈ losses B A, v.2 : ℕ) : ℤ) := by
    push_cast
    omega
  exact_mod_cast this

/-- **The four labeled sites of a two-loss pair**: two lost, two gained, with equal position
sums. -/
theorem exists_four_sites (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) (h2 : (losses A B).card = 2) :
    ∃ x w y z : Label × ℕ, x ≠ w ∧ y ≠ z ∧ losses A B = {x, w} ∧ losses B A = {y, z} ∧
      x.2 + w.2 = y.2 + z.2 := by
  obtain ⟨hc, hs⟩ := losses_balance hA hB h
  obtain ⟨x, w, hxw, e1⟩ := Finset.card_eq_two.mp h2
  obtain ⟨y, z, hyz, e2⟩ := Finset.card_eq_two.mp (hc ▸ h2)
  rw [e1, e2, Finset.sum_pair hxw, Finset.sum_pair hyz] at hs
  exact ⟨x, w, y, z, hxw, hyz, e1, e2, hs⟩

end SkewExistenceAyb.Induction
