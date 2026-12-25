/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FirstGrid.Sites
import SkewExistenceAyb.FirstGrid.AgeList

/-!
# The clipped age list from `eq:polarized` (`subsec:tie-measure`)

At equal totals the two equations of `eq:clipped-tie` are `eq:tie-square` at the sampled grid
sites, once the positive grades and the old terms cancel.

* `residue`: the part of `eq:tie-square` other than the leading profile.
* `clipped_period`: the singular period of the list of grade `v` through the age `R`, the last
  landing included, given that `residue` vanishes at the permitted splits.
* `clipped_witness`: these hypotheses are satisfiable with a nonzero profile (and `X = 0`).
-/

namespace SkewExistenceAyb.FirstGrid

open Finset SkewExistenceAyb.Offsets

variable {K : Type*} [Field K]

/-- The positive grades of `eq:tie-square` minus its old terms, at the grid sites `x`, `y`. -/
def residue (X Y : ℕ → ℕ → K) (n a v x y : ℕ) : K :=
  ∑ g ∈ range v,
      (zEntry Y (n - x : ℕ) ((n : ℤ) + (g + 1 : ℕ) - (n - x : ℕ))
          * (X (n - y) (a + y + (v - (g + 1)))
            - X (n - (x + y + (g + 1))) (a + (x + y + (g + 1)) + (v - (g + 1))))
        + zEntry Y (n - y : ℕ) ((n : ℤ) + (g + 1 : ℕ) - (n - y : ℕ))
          * (X (n - x) (a + x + (v - (g + 1)))
            - X (n - (x + y + (g + 1))) (a + (x + y + (g + 1)) + (v - (g + 1)))))
    - (SiteArrays.oldTerm X Y n a v x y + SiteArrays.oldTerm X Y n a v y x)

/-- **The singular period from the clipped age list.**  `G` is the sampling step, `n = J G`, and
`A i` is the leading profile at the age `i`.  Where the residue of `eq:tie-square` vanishes at
the permitted splits, the list of grade `v` returns to its first value at every age through
`R`. -/
theorem clipped_period [NeZero (2 : K)] {d n a N v G J p per R l : ℕ} {X Y : ℕ → ℕ → K}
    (h : SiteArrays d n a N X Y) (X_below : ∀ x r, x + r < n → X x r = 0) (dG : d ∣ G)
    (nJ : n = J * G) (off : ¬d ∣ a + v) (room : R * G + v ≤ n)
    (grade : ∀ g ≤ v, ∀ s, (∃ k, k ≤ J ∧ s = n - k * G) ∨ (∃ k, k ≤ R ∧ s = a + v + k * G) →
      zEntry Y ((n : ℤ) + g - s) s ≠ 0 → d ∣ g ∧ d ∣ s)
    {A : ℤ → K} (sample : ∀ i ≤ J, A i = zEntry Y (n - i * G : ℕ) (i * G : ℕ))
    (list : AgeList A (fun _ => (0 : K)) per p J R l)
    (square : ∀ i j : ℕ, i < R → j < R → i + j ≤ R →
      (i = 0 ∨ j = 0 ∨ Permitted p J l i j) → residue X Y n a v (i * G) (j * G) = 0)
    {i : ℕ} (iR : i ≤ R) : X (n - i * G) (a + i * G + v) = X n (a + v) := by
  set T : ℕ → K := fun k => X (n - k * G) (a + k * G + v) with hT
  have RJ : R < J := list.high
  have mono : ∀ k m : ℕ, k ≤ m → k * G ≤ m * G := fun k m c => Nat.mul_le_mul_right G c
  have eq : ∀ i j : ℕ, i < R → j < R → i + j ≤ R → (i = 0 ∨ j = 0 ∨ Permitted p J l i j) →
      A i * (T j - T (i + j)) + A j * (T i - T (i + j)) = 0 := by
    intro i j iR jR ij ok
    have sum : i * G + j * G + v ≤ n := by
      have := mono _ _ ij
      rw [Nat.add_mul] at this
      omega
    have iJ : i ≤ J := by omega
    have jJ : j ≤ J := by omega
    have e := h.tie_square X_below (v := v) (x := i * G) (y := j * G) (dvd_mul_of_dvd_right dG i)
      (dvd_mul_of_dvd_right dG j) sum off (fun g gv s hs => grade g gv s <| by
        rcases hs with rfl | rfl | rfl
        · exact Or.inl ⟨i, iJ, rfl⟩
        · exact Or.inl ⟨j, jJ, rfl⟩
        · exact Or.inr ⟨i + j, ij, by rw [Nat.add_mul]; omega⟩)
    rw [sum_range_succ'] at e
    have z := square i j iR jR ij ok
    unfold residue at z
    have lead : ∀ k ≤ J, zEntry Y (n - k * G : ℕ) ((n : ℤ) + (0 : ℕ) - (n - k * G : ℕ)) = A k := by
      intro k kJ
      have := mono _ _ kJ
      rw [sample k kJ]
      congr 1
      omega
    rw [lead i iJ, lead j jJ] at e
    simp only [Nat.sub_zero, Nat.add_zero] at e
    rw [← Nat.add_mul] at e z
    simp only [hT]
    linear_combination e - z
  have a0 : A 0 = 0 := by
    have o := list.odd 0
    rw [neg_zero] at o
    have two : (2 : K) * A 0 = 0 := by linear_combination o
    exact (mul_eq_zero.1 two).resolve_left two_ne_zero
  have R0 : 0 < R := by
    have := list.long
    have := list.low
    have := list.wide
    have := Nat.le_of_dvd (by have := list.high; have := list.l_pos; omega)
      (list.d_p.trans list.p_J)
    omega
  have w : AgeList A (fun k => T k - T 0) per p J R l :=
    { list with
      zero := sub_self _
      diagonal := fun k kR => by
        have e := eq k 0 kR R0 (by omega) (Or.inr (Or.inl rfl))
        rw [Nat.cast_zero, a0, Nat.add_zero, zero_mul, add_zero] at e
        linear_combination -e
      split := fun i j _ _ iR jR ij ok => by
        have e := eq i j iR jR ij (Or.inr (Or.inr ok))
        linear_combination -e }
  have := w.eq_zero iR
  rw [sub_eq_zero] at this
  simpa [hT] using this

/-- The sampled profile `0, 1, -1` of period `3`. -/
private def wave (x : ℤ) : ℚ := if x % 3 = 1 then 1 else if x % 3 = 2 then -1 else 0

/-- The same profile on the grid of step `3` and total `27`. -/
private def waveY (x y : ℕ) : ℚ := if x + y = 27 ∧ 3 ∣ y then wave ((y / 3 : ℕ) : ℤ) else 0

/-- **The hypotheses of `clipped_period` are satisfiable** with a nonzero profile: `d = G = 3`,
`J = 9`, `R = 8`, `a = v = l = 1`, `X = 0`. -/
theorem clipped_witness : ∃ A : ℤ → ℚ,
    SiteArrays 3 27 1 28 (fun _ _ => (0 : ℚ)) waveY ∧ AgeList A (fun _ => (0 : ℚ)) 3 3 9 8 1 ∧
      (∀ i : ℕ, i ≤ 9 → A i = zEntry waveY (27 - i * 3 : ℕ) (i * 3 : ℕ)) ∧
      ∀ i j : ℕ, residue (fun _ _ => (0 : ℚ)) waveY 27 1 1 (i * 3) (j * 3) = 0 := by
  have skew : ∀ i j, waveY i j = -waveY j i := by
    intro i j
    unfold waveY wave
    by_cases c : i + j = 27 ∧ 3 ∣ j
    · have c' : j + i = 27 ∧ 3 ∣ i := by omega
      rw [ite_eq_left c, ite_eq_left c']
      rcases (by omega : (j / 3) % 3 = 0 ∧ (i / 3) % 3 = 0 ∨ (j / 3) % 3 = 1 ∧ (i / 3) % 3 = 2
        ∨ (j / 3) % 3 = 2 ∧ (i / 3) % 3 = 1) with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
      all_goals
        have p' : ((j / 3 : ℕ) : ℤ) % 3 = ((j / 3 % 3 : ℕ) : ℤ) := by omega
        have q' : ((i / 3 : ℕ) : ℤ) % 3 = ((i / 3 % 3 : ℕ) : ℤ) := by omega
        rw [p', q', p, q]
        norm_num
    · have c' : ¬(j + i = 27 ∧ 3 ∣ i) := by omega
      rw [ite_eq_right c, ite_eq_right c', neg_zero]
  have per : ∀ x, wave (x + 3) = wave x := fun x => by
    unfold wave
    rw [Int.add_emod_right]
  have supp : ∀ x y, waveY x y ≠ 0 → x + y = 27 ∧ 3 ∣ y := by
    intro x y ne
    by_contra c
    exact ne (ite_eq_right c)
  have list : AgeList wave (fun _ => (0 : ℚ)) 3 3 9 8 1 := by
    refine ⟨one_pos, le_rfl, dvd_rfl, by norm_num, le_rfl, le_rfl, by norm_num, fun x => ?_,
      per, fun q hq => ?_, by norm_num [wave], fun c _ hc => ?_, rfl,
      fun _ _ => mul_zero _, fun _ _ _ _ _ _ _ _ => by ring⟩
    · unfold wave
      rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with c | c | c
      · rw [c, show (-x) % 3 = 0 by omega]
        norm_num
      · rw [c, show (-x) % 3 = 2 by omega]
        norm_num
      · rw [c, show (-x) % 3 = 1 by omega]
        norm_num
    · have v := hq 1
      rw [show wave 1 = 1 by norm_num [wave]] at v
      unfold wave at v
      split_ifs at v with a b
      · change (3 : ℤ) ∣ q
        omega
      · norm_num at v
      · norm_num at v
    · exact hc 1 (by norm_num [wave])
  refine ⟨wave, ?_, list, fun i hi => ?_, fun i j => ?_⟩
  · exact ⟨⟨fun _ _ => neg_zero.symm, skew, fun _ _ _ _ _ _ => by simp [EquationsEarly.polTerm],
      fun x y c => ite_eq_right fun d => by omega⟩, by norm_num, by norm_num, by norm_num,
      by norm_num, fun _ => rfl, fun _ _ _ c => absurd rfl c⟩
  · unfold zEntry waveY
    rw [ite_eq_left ⟨by omega, by omega⟩, Int.toNat_natCast, Int.toNat_natCast,
      ite_eq_left ⟨by omega, dvd_mul_left 3 i⟩, Nat.mul_div_cancel i three_pos]
  · simp [residue, SiteArrays.oldTerm]

end SkewExistenceAyb.FirstGrid
