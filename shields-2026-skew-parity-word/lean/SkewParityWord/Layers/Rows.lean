/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Intervals

/-!
# Row count and area of a state in terms of its displacements

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`), the parts of the proof of `prop:rank-cut` that read the native row count and
the occupied area of the shortened state off its displacements `e_i`: the native row count
`r` is the number of even `e_i`, and the occupied area is `∑ ⌊e_i / 2⌋`, the number of
even-length intervals.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-! ## An alternating sum -/

theorem sum_neg_one_pow_range (n : ℕ) : ∑ j ∈ range n, (-1 : ℤ) ^ j = (n % 2 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have : (n + 1) % 2 = 1 := by omega
      simp [h, this, Even.neg_one_pow (Nat.even_iff.2 h)]
    · have : (n + 1) % 2 = 0 := by omega
      simp [h, this, Odd.neg_one_pow (Nat.odd_iff.2 h)]

/-- The number of odd values among `e i`, `i ∈ S`, as an alternating sum of the sizes of the
sets `{i ∈ S : e i ≥ j}`. -/
theorem card_odd_eq_alt (S : Finset ℕ) (e : ℕ → ℕ) (M : ℕ) (he : ∀ i ∈ S, e i ≤ M) :
    ((S.filter fun i ↦ e i % 2 = 1).card : ℤ) =
      ∑ j ∈ range M, (-1 : ℤ) ^ j * (S.filter fun i ↦ j + 1 ≤ e i).card := by
  have h1 : ∀ j, ((S.filter fun i ↦ j + 1 ≤ e i).card : ℤ) =
      ∑ i ∈ S, if j + 1 ≤ e i then (1 : ℤ) else 0 := by
    intro j
    rw [Finset.card_filter]
    push_cast
    rfl
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ i ∈ S, (∑ j ∈ range M, (-1 : ℤ) ^ j * if j + 1 ≤ e i then (1 : ℤ) else 0) =
      (e i % 2 : ℕ) := by
    intro i hi
    rw [← sum_neg_one_pow_range]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext j
    have := he i hi
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.sum_congr rfl h2, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rcases Nat.mod_two_eq_zero_or_one (e i) with h | h <;> simp [h] <;> omega


/-! ## The native row count and the area from the displacements -/

/-- The native row count `r` is the number of even displacements `d_i`, `0 ≤ i ≤ N`. -/
theorem FlagPair.card_eq_even_disp (F : FlagPair N r) :
    r = ((range (N + 1)).filter fun i ↦ F.disp i % 2 = 0).card := by
  refine F.hX.symm.trans ?_
  symm
  apply Finset.card_bij (fun i _ ↦ i + F.disp i / 2)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have : 2 * i + F.disp i ∈ F.target := by
      rw [F.target_eq_image_disp]
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi.1, rfl⟩
    rw [FlagPair.mem_target] at this
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · have e : (2 * i + F.disp i) / 2 = i + F.disp i / 2 := by omega
      rwa [e] at h
    · omega
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    exact F.cfg_disp.inj (by omega) (by omega) (by omega)
  · intro x hx
    have : 2 * x ∈ F.target := by
      rw [FlagPair.mem_target]
      exact Or.inl ⟨by omega, by simpa using hx⟩
    rw [F.target_eq_image_disp] at this
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 this
    refine ⟨i, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨hi, by omega⟩

/-- The occupied area is the number of even-length intervals, `n = ∑ ⌊d_i / 2⌋`.

**Differs from the paper's route.**  The paper reads the area off `eq:bidegree`; here it is computed
from the sums of `⌊b / 2⌋` over the target, split along the row ends and the row starts. -/
theorem FlagPair.area_eq (F : FlagPair N r) :
    F.area = ∑ i ∈ range (N + 1), F.disp i / 2 := by
  classical
  have hx := fun (s : Finset ℕ) (h : s.card = r) (f : ℕ → ℕ) ↦
    (Finset.sum_image (f := f) (s := Finset.univ) (g := s.orderEmbOfFin h)
      (fun a _ b _ hab ↦ (s.orderEmbOfFin h).injective hab))
  have hX : ∑ i : Fin r, F.x i = ∑ t ∈ F.X, t := by
    have := hx F.X F.hX id
    rw [Finset.image_orderEmbOfFin_univ] at this
    simpa [FlagPair.x] using this.symm
  have hY : ∑ i : Fin r, F.y i = ∑ t ∈ F.Y, t := by
    have := hx F.Y F.hY id
    rw [Finset.image_orderEmbOfFin_univ] at this
    simpa [FlagPair.y] using this.symm
  have hweak : ∀ i, F.y i ≤ F.x i := F.weak
  have harea : F.area + ∑ i : Fin r, F.y i = ∑ i : Fin r, F.x i := by
    unfold FlagPair.area
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hweak i)
  -- sum of `⌊b/2⌋` over the target
  have htarget : ∑ b ∈ F.target, b / 2 = ∑ t ∈ F.X, t + ∑ j ∈ range (N + 1) \ F.Y, j := by
    rw [FlagPair.target_eq_tgt]
    unfold tgt
    rw [Finset.sum_union (tgt_disjoint F.X F.Y),
      Finset.sum_image (fun a _ b _ h ↦ by omega),
      Finset.sum_image (fun a _ b _ h ↦ by omega)]
    congr 1
    · exact Finset.sum_congr rfl fun t _ ↦ by omega
    · exact Finset.sum_congr rfl fun t _ ↦ by omega
  have htarget2 : ∑ b ∈ F.target, b / 2 = ∑ i ∈ range (N + 1), (i + F.disp i / 2) := by
    rw [F.target_eq_image_disp, Finset.sum_image]
    · exact Finset.sum_congr rfl fun i _ ↦ by omega
    · intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      exact F.cfg_disp.inj (by omega) (by omega) hij
  have hsd : ∑ j ∈ range (N + 1) \ F.Y, j + ∑ j ∈ F.Y, j = ∑ j ∈ range (N + 1), j :=
    Finset.sum_sdiff F.hYI
  rw [Finset.sum_add_distrib] at htarget2
  omega

end SkewParityWord
