/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryRemoteZeroGraph

/-!
# From specialized zero defects to original rational defects

In a nonspanning regular head the two actual flag lists are unchanged when
the raw matrix is specialized. Equality of complete specialized inverses
therefore returns both original flags and hence the complete original
inverse, including all lower crossings.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K L : Type*} [Field K] [Field L] {w : ℕ}
local notation "Mat" S => Matrix (Fin (w + 1)) (Fin (w + 1)) S

private theorem remote_normalized_inverse_injective {S : Type*} [Field S] (G : (Mat S)ˣ) :
    Function.Injective (normalizedInverse G) := by
  intro A B h
  have hm := congrArg (fun P : Mat S => (G : Mat S) * P * (↑G⁻¹ : Mat S)) h
  have hUndo (P : Mat S) : (G : Mat S) * normalizedInverse G P * (↑G⁻¹ : Mat S) = P := by
    unfold normalizedInverse
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  simpa only [hUndo] using hm

/-- Read equality of original rational zero defects from equality at the
actual pole. Every unknown board has both explicit inverse laws on the
specialized physical raw and precisely its original full flag lists.
Known occurrences need no specialized board, only their zero defect. -/
theorem ordinary_remote_rational_lift_of_weak_flags {M : ℕ}
    {raw : Mat K} {raw₀ : Mat L}
    (A : ℕ → OrdinaryGapBoard raw) (A₀ : ℕ → OrdinaryGapBoard raw₀)
    (Z : OrdinaryGapBoard raw) (Z₀ : OrdinaryGapBoard raw₀)
    (G : (Mat K)ˣ) (G₀ : (Mat L)ˣ) (known : ℕ → Prop)
    (X : ℕ → Mat K) (X₀ : ℕ → Mat L)
    (hKnown : ∀ i, 0 < i → i < M → known i → X i = 0 ∧ X₀ i = 0)
    (hFlags : ∀ i, 0 < i → i < M → ¬ known i →
      (A i).rows = (A₀ i).rows ∧ (A i).cols = (A₀ i).cols)
    (hZFlags : Z.rows = Z₀.rows ∧ Z.cols = Z₀.cols)
    (hOrig : ∀ i, 0 < i → i < M → ¬ known i →
      X i = normalizedInverse G (A i).physicalInverse - normalizedInverse G Z.physicalInverse)
    (hSpec : ∀ i, 0 < i → i < M → ¬ known i →
      X₀ i = normalizedInverse G₀ (A₀ i).physicalInverse -
        normalizedInverse G₀ Z₀.physicalInverse) :
    ∀ i j, 0 < i → i < M → 0 < j → j < M → X₀ i = X₀ j → X i = X j := by
  classical
  have hZero (i : ℕ) (hi : 0 < i) (hiM : i < M) (hn : ¬ known i) (he : X₀ i = 0) : X i = 0 := by
    have hc := (hSpec i hi hiM hn).symm.trans he
    have hP := remote_normalized_inverse_injective G₀ (sub_eq_zero.mp hc)
    have hF := ordinary_board_flags_eq_of_inverse_eq (A₀ i) Z₀ hP
    have hr := (hFlags i hi hiM hn).1.trans (hF.1.trans hZFlags.1.symm)
    have hcol := (hFlags i hi hiM hn).2.trans (hF.2.trans hZFlags.2.symm)
    exact (hOrig i hi hiM hn).trans
      (sub_eq_zero.mpr (normalized_inverse_eq_of_board_flags (A i) Z G hr hcol))
  intro i j hi hiM hj hjM he
  by_cases hki : known i
  · by_cases hkj : known j
    · exact (hKnown i hi hiM hki).1.trans (hKnown j hj hjM hkj).1.symm
    · exact (hKnown i hi hiM hki).1.trans
        (hZero j hj hjM hkj (he.symm.trans (hKnown i hi hiM hki).2)).symm
  · by_cases hkj : known j
    · exact (hZero i hi hiM hki (he.trans (hKnown j hj hjM hkj).2)).trans
        (hKnown j hj hjM hkj).1.symm
    · rw [hSpec i hi hiM hki, hSpec j hj hjM hkj] at he
      have hInv := remote_normalized_inverse_injective G₀ (sub_left_injective he)
      obtain ⟨hr₀, hc₀⟩ := ordinary_board_flags_eq_of_inverse_eq (A₀ i) (A₀ j) hInv
      have hr := (hFlags i hi hiM hki).1.trans (hr₀.trans (hFlags j hj hjM hkj).1.symm)
      have hc := (hFlags i hi hiM hki).2.trans (hc₀.trans (hFlags j hj hjM hkj).2.symm)
      rw [hOrig i hi hiM hki, hOrig j hj hjM hkj,
        normalized_inverse_eq_of_board_flags (A i) (A j) G hr hc]

/-- The actual EZZ graph yields full rational periodicity once its pole values
are read through the specialized invertible boards. The lift is an exact
comparison on the actual weak flags, not a new periodicity premise. -/
theorem ordinary_remote_full_rational_period {M a : ℕ}
    (δ : ℕ → L) (X₀ : ℕ → Mat L) (X : ℕ → Mat K) (P V : Mat L)
    (ha : 0 < a) (haM : a < M) (hAs : δ a ≠ 0)
    (hReflect : ∀ t, 0 < t → t < M → δ (M - t) = -δ t)
    (hKnown : ∀ t, 0 < t → t < M → δ t ≠ 0 → X₀ t = 0 ∧ X t = 0)
    (hCorner : ∀ j, 0 < j → j < M → P * X₀ j * V = 0)
    (hEZZ : ∀ i j, 0 < i → i < j → j < M → δ (j - i) ≠ 0 →
      δ (j - i) • (X₀ j - X₀ i) + δ j • (P * X₀ i) + δ i • (X₀ j * V) = 0)
    (hLift : ∀ i j, 0 < i → i < M → 0 < j → j < M → X₀ i = X₀ j → X i = X j) :
    ∃ g, 0 < g ∧ g ∣ M ∧
      (∀ t, 0 < t → t < M → ¬ g ∣ t → δ t = 0) ∧ X a = 0 ∧
      ∀ i j, 0 < i → i < M → 0 < j → j < M → i % g = j % g → X i = X j := by
  obtain ⟨g, hg, hgM, hDiv, _, hPeriod⟩ := ordinary_remote_zero_graph_period δ X₀ P V ha haM hAs
    hReflect (fun t ht htM he => (hKnown t ht htM he).1) hCorner hEZZ
  refine ⟨g, hg, hgM, ?_, (hKnown a ha haM hAs).2, ?_⟩
  · intro t ht htM hn
    by_contra he
    exact hn (hDiv t ht htM he)
  · intro i j hi hiM hj hjM he
    exact hLift i j hi hiM hj hjM (hPeriod i j hi hiM hj hjM he)

end SkewRestorationBash
