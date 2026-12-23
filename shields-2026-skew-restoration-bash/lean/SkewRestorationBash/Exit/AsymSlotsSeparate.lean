/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize

/-!
# The two omitted slots separate at a genuine pin

Let \(h\) be the full positive diagonal height of a connected board \(U\) of span \(w\).  The cap
that deletes the true column zero and the row \(s'\) has least terminal output
\(c_- = 1 + \max\{k < s' : h(k) = 1\}\), and the reflected cap that deletes the reflected column
\(t'\) has \(c_+ = w - \min\{k \ge t' : h(k) = 1\}\).  If \(c_- + c_+ > w\), the minimum \(k_0\)
lies in \([t', s')\), so \(t' < s'\), and deleting row \(s'\) and column \(t'\) leaves nonnegative
prefix charge \(h(k) - \mathbf 1_{t' \le k < s'}\) on \([0, w)\).
-/

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)

/-- The slots of the two actual caps separate at the pin `k₀`. -/
theorem asym_slots_separate {h : ℕ → ℤ} {w s' t' kmax k0 : ℕ}
    (hmax : IsGreatest {k : ℕ | k < s' ∧ h k = 1} kmax)
    (hmin : IsLeast {k : ℕ | t' ≤ k ∧ h k = 1} k0)
    (hsum : (w : ℤ) < ((1 + kmax : ℕ) : ℤ) + ((w : ℤ) - (k0 : ℤ)))
    (hpos : ∀ k, k < w → 1 ≤ h k) :
    t' ≤ k0 ∧ k0 < s' ∧ t' < s' ∧
      ∀ k, k < w → 0 ≤ h k - (if t' ≤ k ∧ k < s' then 1 else 0) := by
  have h1 : t' ≤ k0 := hmin.1.1
  have h2 : kmax < s' := hmax.1.1
  have h3 : k0 < s' := by push_cast at hsum; omega
  refine ⟨h1, h3, lt_of_le_of_lt h1 h3, fun k hk => ?_⟩
  have := hpos k hk
  split_ifs <;> omega

section Height

variable {n : ℕ}

/-- The original full positive diagonal height of a beta board: the number of column flags at
positions at most `k`, minus the number of row flags at positions at most `k`. -/
noncomputable def heightU (U : BetaDiagram (n + 1)) (k : ℕ) : ℤ :=
  ((Finset.univ.filter fun i : Fin (n + 1) => U.col i - U.col (Fin.last n) ≤ (k : ℤ)).card : ℤ) -
    ((Finset.univ.filter fun i : Fin (n + 1) => U.row i - U.col (Fin.last n) ≤ (k : ℤ)).card : ℤ)

/-- A connected board has positive height strictly below its largest label. -/
theorem heightU_pos {U : BetaDiagram (n + 1)} (hU : U.Connected) {k : ℕ}
    (hk : (k : ℤ) < U.row 0 - U.col (Fin.last n)) : 1 ≤ heightU U k := by
  classical
  set A := Finset.univ.filter fun i : Fin (n + 1) => U.row i - U.col (Fin.last n) ≤ (k : ℤ) with hA
  set B := Finset.univ.filter fun i : Fin (n + 1) => U.col i - U.col (Fin.last n) ≤ (k : ℤ) with hB
  have hA1 : ∀ i ∈ A, 1 ≤ i.val := by
    intro i hi
    rw [hA, Finset.mem_filter] at hi
    by_contra h0
    have : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst this
    omega
  let g : Fin (n + 1) → Fin (n + 1) := fun i => ⟨i.val - 1, by omega⟩
  have hginj : Set.InjOn g (A : Set (Fin (n + 1))) := by
    intro a ha b hb hab
    have h1 := hA1 a ha
    have h2 := hA1 b hb
    have : a.val - 1 = b.val - 1 := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hsub : insert (Fin.last n) (A.image g) ⊆ B := by
    intro x hx
    rw [hB, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa using (by omega : (0 : ℤ) ≤ k)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have h1 := hA1 i hi
      have hiA := (Finset.mem_filter.mp hi).2
      have hc := hU.2 (g i) (by simp only [g]; have := i.isLt; omega)
      have hrow : (⟨(g i).val + 1, by simp only [g]; have := i.isLt; omega⟩ : Fin (n + 1)) = i :=
        Fin.ext (by simp only [g]; omega)
      rw [hrow] at hc
      omega
  have hnot : Fin.last n ∉ A.image g := by
    intro h
    obtain ⟨i, hi, hgi⟩ := Finset.mem_image.mp h
    have := congrArg Fin.val hgi
    simp only [g, Fin.val_last] at this
    have := i.isLt
    have := hA1 i hi
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hginj] at hcard
  change 1 ≤ (B.card : ℤ) - (A.card : ℤ)
  omega

end Height

section Orders

/-- If the product of two series vanishes through degree `w`, their least outputs sum to more than
`w`. -/
theorem least_outputs_sum_gt {K : Type*} [CommRing K] [NoZeroDivisors K] {a b : PowerSeries K}
    {ca cb w : ℕ} (ha0 : ∀ k < ca, PowerSeries.coeff k a = 0) (ha : PowerSeries.coeff ca a ≠ 0)
    (hb0 : ∀ k < cb, PowerSeries.coeff k b = 0) (hb : PowerSeries.coeff cb b ≠ 0)
    (hz : ∀ k ≤ w, PowerSeries.coeff k (a * b) = 0) : w < ca + cb := by
  by_contra h
  have h1 := hz (ca + cb) (by omega)
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (ca, cb)] at h1
  · exact mul_ne_zero ha hb h1
  · intro x hx hne
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rcases lt_trichotomy x.1 ca with h2 | h2 | h2
    · rw [ha0 _ h2, zero_mul]
    · have : x.2 ≠ cb := fun h3 => hne (Prod.ext h2 h3)
      have : x.2 < cb := by omega
      rw [hb0 _ this, mul_zero]
    · have : x.2 < cb := by omega
      rw [hb0 _ this, mul_zero]
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : (ca, cb).1 + (ca, cb).2 = ca + cb)) h'

end Orders

section MinorCharge

/-- The prefix charge of the cap minor that deletes the terminal row and the column `kmax + 1` is
nonnegative: deleting the cap's terminal row and its first output column leaves a weakly feasible
square board. Here `h k - 1_{k < s'}` is the charge of the cap and `kmax` is the last zero-charge
cut. -/
theorem asym_minor_charge_nonneg {h : ℕ → ℤ} {w s' kmax : ℕ}
    (hmax : IsGreatest {k : ℕ | k < s' ∧ h k = 1} kmax) (hpos : ∀ k, k < w → 1 ≤ h k) :
    ∀ k, k < w →
      0 ≤ h k - (if k < s' then 1 else 0) - (if kmax + 1 ≤ k then 1 else 0) := by
  intro k hk
  have hp := hpos k hk
  by_cases h1 : k < s'
  · by_cases h2 : kmax + 1 ≤ k
    · have : h k ≠ 1 := fun h3 => by
        have := hmax.2 ⟨h1, h3⟩
        omega
      rw [if_pos h1, if_pos h2]
      omega
    · rw [if_pos h1, if_neg h2]
      omega
  · have h2 : kmax + 1 ≤ k := by
      have := hmax.1.1
      omega
    rw [if_neg h1, if_pos h2]
    omega

end MinorCharge

end SkewRestorationBash
