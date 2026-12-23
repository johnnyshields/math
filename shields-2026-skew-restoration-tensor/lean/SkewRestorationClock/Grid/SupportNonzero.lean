/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/SupportNonzero.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.JtInjective

/-!
# A strip signal is nonzero on its support

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): the
nonvanishing `a_0 b_0 ≠ 0` of the two port entries of a row strip.

Let `u` be a series with `u_0 = 1`, supported in degrees `≤ m` on `C ∪ {0}`, such that `H u`
vanishes on a set `I` of positions with `|I| = |C|` and no more elements of `C` than of `I` above any
threshold.  Then `u_k ≠ 0` for `k ∈ C` (`coeff_ne_zero_of_mem`), and `(H u)_k ≠ 0` for `k ∉ I`,
`k ≤ m` (`coeff_value_ne_zero_of_notMem`).  If `u_k = 0` then `u` is a nonzero vector in the kernel
of the Jacobi--Trudi selection on `I` and `{0} ∪ (C ∖ {k})`, which is dominated; if
`(H u)_k = 0` the selection on `I ∪ {k}` and `{0} ∪ C` is dominated.  Both contradict
`jt_injective_of_dom`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators PowerSeries

/-- The coefficient of `H u` as a sum over the selected positions. -/
theorem coeff_mul_jt_eq (u : LambdaField⟦X⟧) (m i : ℕ) (hi : i ≤ m) (T : Finset ℕ)
    (hT : ∀ c ∈ T, c ≤ m) (hu : ∀ c, c ≤ m → c ∉ T → coeff c u = 0) :
    coeff i (jtSeries * u) =
      ∑ c ∈ T, algebraMap Lambda LambdaField (hh ((i : ℤ) - c)) * coeff c u := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a u * coeff b jtSeries) i]
  have h1 : ∑ k ∈ Finset.range (i + 1), coeff k u * coeff (i - k) jtSeries =
      ∑ k ∈ Finset.range (m + 1), algebraMap Lambda LambdaField (hh ((i : ℤ) - k)) * coeff k u := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : i + 1 ≤ m + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ i := by simpa [Nat.lt_succ_iff] using hk
      rw [mul_comm, jtSeries, coeff_mk]
      congr 3
      push_cast [Nat.cast_sub hk']
      rfl
    · intro k _ hk
      have : i < k := by simpa using hk
      rw [hh_of_neg (by omega), map_zero, zero_mul]
  have h2 : ∑ c ∈ T, algebraMap Lambda LambdaField (hh ((i : ℤ) - c)) * coeff c u =
      ∑ k ∈ Finset.range (m + 1), algebraMap Lambda LambdaField (hh ((i : ℤ) - k)) * coeff k u := by
    refine Finset.sum_subset (fun c hc => by simpa [Nat.lt_succ_iff] using hT c hc) ?_
    intro c hc hcT
    rw [hu c (by simpa [Nat.lt_succ_iff] using hc) hcT, mul_zero]
  rw [h1, h2]

variable {u : LambdaField⟦X⟧} {m : ℕ} {C I : Finset ℕ}

/-- **A strip signal is nonzero on the columns.** -/
theorem coeff_ne_zero_of_mem (hu0 : coeff 0 u = 1)
    (hsupp : ∀ i, i ≤ m → i ≠ 0 → i ∉ C → coeff i u = 0)
    (hvan : ∀ i ∈ I, coeff i (jtSeries * u) = 0) (hCm : ∀ c ∈ C, c ≤ m)
    (hIm : ∀ i ∈ I, i ≤ m) (h0 : 0 ∉ C) (hcard : C.card = I.card)
    (hdom : ∀ t : ℕ, (C.filter (t ≤ ·)).card ≤ (I.filter (t ≤ ·)).card) {k : ℕ} (hk : k ∈ C) :
    coeff k u ≠ 0 := by
  intro hk0
  set T : Finset ℕ := insert 0 (C.erase k) with hTdef
  have h0k : 0 ∉ C.erase k := fun h => h0 (Finset.mem_of_mem_erase h)
  have hTcard : T.card = C.card := by
    rw [hTdef, Finset.card_insert_of_notMem h0k, Finset.card_erase_of_mem hk]
    have := Finset.card_pos.mpr ⟨k, hk⟩
    omega
  have hTm : ∀ c ∈ T, c ≤ m := by
    intro c hc
    rw [hTdef, Finset.mem_insert] at hc
    rcases hc with rfl | hc
    · exact Nat.zero_le _
    · exact hCm c (Finset.mem_of_mem_erase hc)
  have hTu : ∀ c, c ≤ m → c ∉ T → coeff c u = 0 := by
    intro c hc hcT
    by_cases hck : c = k
    · rw [hck]; exact hk0
    · have hc0 : c ≠ 0 := fun h => hcT (by rw [hTdef]; simp [h])
      have : c ∉ C := fun h => hcT (by rw [hTdef]; simp [hck, h])
      exact hsupp c hc hc0 this
  have key := jt_injective_of_dom (S := I) (T := T) (by rw [hTcard, hcard])
    (fun t => by
      by_cases ht : t = 0
      · subst ht
        rw [Finset.filter_true_of_mem (fun x _ => Nat.zero_le x),
          Finset.filter_true_of_mem (fun x _ => Nat.zero_le x), hTcard, hcard]
      · refine le_trans (Finset.card_le_card ?_) (hdom t)
        intro x hx
        simp only [Finset.mem_filter, hTdef, Finset.mem_insert] at hx ⊢
        rcases hx with ⟨rfl | hx, htx⟩
        · omega
        · exact ⟨Finset.mem_of_mem_erase hx, htx⟩)
    (fun c => coeff c u)
    (fun i hi => by
      rw [← coeff_mul_jt_eq u m i (hIm i hi) T hTm hTu]
      exact hvan i hi) 0 (by rw [hTdef]; simp)
  rw [hu0] at key
  exact one_ne_zero key

/-- **The value signal is nonzero off the rows.** -/
theorem coeff_value_ne_zero_of_notMem (hu0 : coeff 0 u = 1)
    (hsupp : ∀ i, i ≤ m → i ≠ 0 → i ∉ C → coeff i u = 0)
    (hvan : ∀ i ∈ I, coeff i (jtSeries * u) = 0) (hCm : ∀ c ∈ C, c ≤ m)
    (hIm : ∀ i ∈ I, i ≤ m) (h0 : 0 ∉ C) (hcard : C.card = I.card)
    (hdom : ∀ t : ℕ, (C.filter (t ≤ ·)).card ≤ (I.filter (t ≤ ·)).card) {k : ℕ} (hkm : k ≤ m)
    (hk : k ∉ I) : coeff k (jtSeries * u) ≠ 0 := by
  intro hk0
  set T : Finset ℕ := insert 0 C with hTdef
  set S : Finset ℕ := insert k I with hSdef
  have hTcard : T.card = C.card + 1 := Finset.card_insert_of_notMem h0
  have hScard : S.card = I.card + 1 := Finset.card_insert_of_notMem hk
  have hTm : ∀ c ∈ T, c ≤ m := by
    intro c hc
    rw [hTdef, Finset.mem_insert] at hc
    rcases hc with rfl | hc
    · exact Nat.zero_le _
    · exact hCm c hc
  have hSm : ∀ i ∈ S, i ≤ m := by
    intro i hi
    rw [hSdef, Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact hkm
    · exact hIm i hi
  have hTu : ∀ c, c ≤ m → c ∉ T → coeff c u = 0 := by
    intro c hc hcT
    have hc0 : c ≠ 0 := fun h => hcT (by rw [hTdef]; simp [h])
    have : c ∉ C := fun h => hcT (by rw [hTdef]; simp [h])
    exact hsupp c hc hc0 this
  have key := jt_injective_of_dom (S := S) (T := T) (by rw [hTcard, hScard, hcard])
    (fun t => by
      by_cases ht : t = 0
      · subst ht
        rw [Finset.filter_true_of_mem (fun x _ => Nat.zero_le x),
          Finset.filter_true_of_mem (fun x _ => Nat.zero_le x), hTcard, hScard, hcard]
      · refine le_trans (le_trans (Finset.card_le_card ?_) (hdom t)) (Finset.card_le_card ?_)
        · intro x hx
          simp only [Finset.mem_filter, hTdef, Finset.mem_insert] at hx ⊢
          rcases hx with ⟨rfl | hx, htx⟩
          · omega
          · exact ⟨hx, htx⟩
        · intro x hx
          simp only [Finset.mem_filter, hSdef, Finset.mem_insert] at hx ⊢
          exact ⟨Or.inr hx.1, hx.2⟩)
    (fun c => coeff c u)
    (fun i hi => by
      rw [← coeff_mul_jt_eq u m i (hSm i hi) T hTm hTu]
      rw [hSdef, Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · exact hk0
      · exact hvan i hi) 0 (by rw [hTdef]; simp)
  rw [hu0] at key
  exact one_ne_zero key

end SkewRestorationClock.Grid
