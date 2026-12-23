-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/CutoffRegroup.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/CutoffRegroup.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/CutoffRegroup.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckAllJ
import SkewRibbonRecognition.Children.StationaryPrefix
import SkewRibbonRecognition.Comparison.LandingGradientJ

/-!
# Regrouping the two-orientation cutoff sum into the prefix form

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("the first term of
`ph:second-cutoffs` is `∑_D C(a,D)[z^{D+a-2}]f(H)`"): the cutoff equation of the chart carries the
indicator `[k < a] - [M < j + a]` of the two coarse orientations.  For an array antisymmetric
under the half-turn `(j, k) ↦ (M - k, M - j)` (the neutralized `κ(G_k C_{M-j} - C_k G_{M-j})`)
the two orientations contribute equally, and the sum is `2 ∑_D C(a,D) F_{D+a}`.

* `cutoff_regroup`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset SkewRibbonRecognition.Comparison

variable {K : Type*} [CommRing K]

theorem sum_reflect_orientation (A : ℤ → ℤ → K) (M a : ℤ) (F : ℤ → K)
    (hanti : ∀ j k, 0 ≤ j → j ≤ M → 0 ≤ k → k ≤ M → A j k = -A (M - k) (M - j)) :
    ∑ j ∈ Icc (0 : ℤ) M, ∑ k ∈ Icc (0 : ℤ) M, A j k * (if j + a ≤ M then F (j - k + a) else 0)
      = -∑ j ∈ Icc (0 : ℤ) M, ∑ k ∈ Icc (0 : ℤ) M, A j k * (if a ≤ k then F (j - k + a) else 0) := by
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun p => (M - p.2, M - p.1)) (fun p => (M - p.2, M - p.1))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  · intro p hp
    ext <;> simp
  · intro p hp
    ext <;> simp
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    simp only
    rw [hanti p.1 p.2 h1 h2 h3 h4]
    have e : (M - p.2) - (M - p.1) + a = p.1 - p.2 + a := by ring
    have c : (p.1 + a ≤ M) ↔ (a ≤ M - p.1 - 0) := by omega
    by_cases hc : p.1 + a ≤ M
    · rw [if_pos hc, if_pos (by omega), e]; ring
    · rw [if_neg hc, if_neg (by omega)]; ring

/-- **The two-orientation cutoff sum is twice the prefix sum.** -/
theorem cutoff_regroup (A : ℤ → ℤ → K) (M a : ℕ) (F : ℤ → K)
    (hneg : ∀ j k, j < 0 → A j k = 0) (hAM : ∀ j k, (M : ℤ) < k → A j k = 0)
    (hrow0 : ∀ k, A 0 k = 0) (hcolM : ∀ j, A j M = 0)
    (hanti : ∀ j k : ℤ, 0 ≤ j → j ≤ (M : ℤ) → 0 ≤ k → k ≤ (M : ℤ) →
      A j k = -A ((M : ℤ) - k) ((M : ℤ) - j)) :
    ∑ j ∈ Icc 1 M, ∑ k ∈ range M,
      A j k * (((if k < a then 1 else 0) - (if M < j + a then 1 else 0)) * F ((j : ℤ) + a - k))
    = 2 * ∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D * F (D + a) := by
  have hreg := keyed_crossing_regroup A (M : ℤ) (a : ℤ) hneg hAM (fun D => F (D + a))
  have hrefl := sum_reflect_orientation A (M : ℤ) (a : ℤ) F hanti
  set g : ℤ → ℤ → K := fun j k => A j k * (if j + a ≤ M then F (j - k + a) else 0)
    - A j k * (if (a : ℤ) ≤ k then F (j - k + a) else 0) with hg
  have hconv : ∑ j ∈ Icc 1 M, ∑ k ∈ range M,
      A j k * (((if k < a then 1 else 0) - (if M < j + a then 1 else 0)) * F ((j : ℤ) + a - k))
      = ∑ j ∈ Icc (0 : ℤ) M, ∑ k ∈ Icc (0 : ℤ) M, g j k := by
    rw [LineTail.sum_Icc_zero (fun j : ℤ => ∑ k ∈ Icc (0 : ℤ) M, g j k) M
      (by simp [hg, hrow0])]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    have := LineTail.sum_Icc_int (fun k : ℤ => g (j : ℤ) k) 0 M (by simp [hg, hcolM])
    simp only [Nat.cast_zero] at this
    rw [this]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    simp only [hg]
    have e : (j : ℤ) + a - k = j - k + a := by ring
    rw [e]
    by_cases h1 : k < a <;> by_cases h2 : M < j + a
    · have hA : ¬ ((j : ℤ) + a ≤ M) := by omega
      have hB : ¬ ((a : ℤ) ≤ k) := by omega
      simp [h1, h2, hA, hB]
    · have hA : ((j : ℤ) + a ≤ M) := by omega
      have hB : ¬ ((a : ℤ) ≤ k) := by omega
      simp [h1, h2, hA, hB]
    · have hA : ¬ ((j : ℤ) + a ≤ M) := by omega
      have hB : ((a : ℤ) ≤ k) := by omega
      simp [h1, h2, hA, hB]
    · have hA : ((j : ℤ) + a ≤ M) := by omega
      have hB : ((a : ℤ) ≤ k) := by omega
      simp [h1, h2, hA, hB]
  rw [hconv, show ∑ j ∈ Icc (0 : ℤ) M, ∑ k ∈ Icc (0 : ℤ) M, g j k =
    ∑ j ∈ Icc (0 : ℤ) M, ∑ k ∈ Icc (0 : ℤ) M, A j k * (if j + a ≤ M then F (j - k + a) else 0)
    - ∑ j ∈ Icc (0 : ℤ) M, ∑ k ∈ Icc (0 : ℤ) M, A j k * (if (a : ℤ) ≤ k then F (j - k + a) else 0)
    from by simp only [hg, Finset.sum_sub_distrib]]
  rw [hrefl]
  have h2 : ∑ j ∈ Icc (0 : ℤ) M, ∑ k ∈ Icc (0 : ℤ) M,
      A j k * (if (a : ℤ) ≤ k then F (j - k + a) else 0) =
      -∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D * F (D + a) := hreg
  rw [h2]
  ring

/-- **The clock coefficient of `J_b` vanishes for an antisymmetric array.**  `C(b, 1-b) = 0`
(over a `ℚ`-algebra, so `2` is cancellable), hence `J_b` computed with the clock letter equals
`J_b` computed from the positive letters only. -/
theorem keyedPrefix_clock_eq_zero {K' : Type*} [Field K'] [CharZero K'] (A : ℤ → ℤ → K')
    (M b : ℤ) (hb : 1 ≤ b) (hAM : ∀ j k, M < k → A j k = 0) (hcolM : ∀ j, A j M = 0)
    (hneg : ∀ j k, j < 0 → A j k = 0)
    (hanti : ∀ j k : ℤ, 0 ≤ j → j ≤ M → 0 ≤ k → k ≤ M → A j k = -A (M - k) (M - j)) :
    keyedPrefix A M b (1 - b) = 0 := by
  unfold keyedPrefix
  rw [neg_eq_zero]
  have hsub : ∑ k ∈ Icc (max b 0) (M - (1 - b)), A (k + (1 - b)) k =
      ∑ k ∈ Icc b (M - 1), A (k + (1 - b)) k := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk hk'
      simp only [Finset.mem_Icc] at hk hk'
      by_cases h : k = M
      · subst h; exact hcolM _
      · exact hAM _ _ (by omega)
  rw [hsub]
  set S := ∑ k ∈ Icc b (M - 1), A (k + (1 - b)) k with hS
  have hrefl : S = -S := by
    conv_lhs => rw [hS]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun k => M + b - 1 - k) (fun k => M + b - 1 - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; ring
    · intro k hk; ring
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [hanti (k + (1 - b)) k (by omega) (by omega) (by omega) (by omega)]
      have e1 : M - k = (M + b - 1 - k) + (1 - b) := by ring
      have e2 : M - (k + (1 - b)) = M + b - 1 - k := by ring
      rw [e1, e2]
  have h2 : (2 : K') * S = 0 := by linear_combination hrefl
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- `J_b` with the clock letter equals `J_b` from the positive letters, for an antisymmetric
array. -/
theorem jPrefix_drop_clock {K' : Type*} [Field K'] [CharZero K'] (A : ℤ → ℤ → K')
    (M b : ℕ) (hb : 1 ≤ b) (H : ℕ → K')
    (hAM : ∀ j k, (M : ℤ) < k → A j k = 0) (hcolM : ∀ j, A j M = 0)
    (hneg : ∀ j k, j < 0 → A j k = 0)
    (hanti : ∀ j k : ℤ, 0 ≤ j → j ≤ (M : ℤ) → 0 ≤ k → k ≤ (M : ℤ) →
      A j k = -A ((M : ℤ) - k) ((M : ℤ) - j)) :
    jPrefix A M H b = ∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (b : ℤ) D *
      (if 1 ≤ D + b - 1 then H (D + b - 1).toNat else 0) := by
  unfold jPrefix
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases h0 : D + b - 1 = 0
  · have hD : D = 1 - b := by omega
    rw [hD, keyedPrefix_clock_eq_zero A M b (by exact_mod_cast hb) hAM hcolM hneg hanti]
    simp
  · by_cases h1 : 0 ≤ D + b - 1
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

/-- **`jacobiForm` is twice `J_b`.** -/
theorem jacobiForm_eq_two_jPrefix {K' : Type*} [Field K'] [CharZero K'] (A : ℤ → ℤ → K')
    (M b : ℕ) (hb : 1 ≤ b) (H : ℕ → K')
    (hneg : ∀ j k, j < 0 → A j k = 0) (hAM : ∀ j k, (M : ℤ) < k → A j k = 0)
    (hrow0 : ∀ k, A 0 k = 0) (hcolM : ∀ j, A j M = 0)
    (hanti : ∀ j k : ℤ, 0 ≤ j → j ≤ (M : ℤ) → 0 ≤ k → k ≤ (M : ℤ) →
      A j k = -A ((M : ℤ) - k) ((M : ℤ) - j)) :
    jacobiForm (fun j k : ℕ => A j k) (fun l : ℤ => if 1 ≤ l then H l.toNat else 0) M b
      = 2 * jPrefix A M H b := by
  rw [jPrefix_drop_clock A M b hb H hAM hcolM hneg hanti]
  have h := cutoff_regroup A M b (fun n => if 1 ≤ n - 1 then H (n - 1).toNat else 0) hneg hAM hrow0
    hcolM hanti
  unfold jacobiForm
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  beta_reduce
  have e : (j : ℤ) + b - k - 1 = j - k + b - 1 := by ring
  have c : ((M : ℤ) - b < j) ↔ M < j + b := by omega
  have e2 : (j : ℤ) + b - k - 1 = (j : ℤ) - k + b - 1 := e
  simp only [e2, c]

end SkewRibbonRecognition
