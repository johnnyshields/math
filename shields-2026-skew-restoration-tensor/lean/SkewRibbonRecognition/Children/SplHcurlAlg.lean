-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplHcurlAlg.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplHcurlAlg.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplHcurlAlg.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.StationaryPrefix
import SkewRibbonRecognition.Children.StationaryPrefixId
import SkewRibbonRecognition.Children.SplProductEq

/-!
# The keyed crossing of an outer-product array, as the cutoff sums of the product equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`, "finite multiplication
identifies the cutoff equations with the coefficients of degrees `M, …, 2M-2` of
`G [H̄^p C]_{<M} - G' [H̄^p C']_{<M}`".  For the outer-product array `A(j,k) = G_k C_{M-j}` on the
box `[0, M]²` and the shifted letters `f(d) = h_{d+a-1}`, the keyed crossing
`∑_{j,k} A(j,k) [a ≤ k] f(j - k)` is `∑_{E ∈ [a, M)} G_E ∑_{m+i = M+a-1-E} h_m C_i`, the
coefficient of `z^{M+a-1}` in `G [H C]_{<M}` (`outer_regroup`); with `keyed_crossing_regroup` the
prefix form follows (`keyed_outer_eq`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset Polynomial SkewRibbonRecognition.Comparison

variable {K : Type*} [Field K]

/-- The outer-product array `G_k C_{M-j}` on the box `[0, M]²`. -/
def outerArr (M : ℕ) (G C : K[X]) : ℤ → ℤ → K := fun j k =>
  if 0 ≤ j ∧ j ≤ M ∧ 0 ≤ k ∧ k ≤ M then G.coeff k.toNat * C.coeff (M - j).toNat else 0

/-- The shifted letters `f(d) = h_{d+a-1}`, zero below. -/
def hshift (a : ℕ) (h : ℕ → K) : ℤ → K := fun d => if 0 ≤ d + a - 1 then h (d + a - 1).toNat else 0

theorem sum_Icc_zero_nat (f : ℤ → K) (M : ℕ) :
    ∑ k ∈ Icc (0 : ℤ) M, f k = ∑ n ∈ range (M + 1), f n := by
  refine Finset.sum_nbij' (fun k => k.toNat) (fun n => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
  · intro n hn; simp only [mem_Icc, mem_range] at hn ⊢; omega
  · intro k hk; simp only [mem_Icc] at hk; omega
  · intro n hn; simp
  · intro k hk; simp only [mem_Icc] at hk
    rw [Int.toNat_of_nonneg hk.1]

/-- The inner sum over the row index. -/
theorem outer_inner (M : ℕ) (C : K[X]) (h : ℕ → K) {a n : ℕ} (ha : 1 ≤ a) (hn : a ≤ n)
    (hnM : n < M) :
    ∑ m ∈ range (M + 1), C.coeff (M - m) * hshift a h ((m : ℤ) - n) =
      ∑ y ∈ antidiagonal (M + a - 1 - n), h y.1 * C.coeff y.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsplit : ∑ m ∈ range (M + 1), C.coeff (M - m) * hshift a h ((m : ℤ) - n) =
      ∑ m ∈ Ico (n + 1 - a) (M + 1), C.coeff (M - m) * hshift a h ((m : ℤ) - n) := by
    symm
    refine Finset.sum_subset (fun m hm => ?_) (fun m hm hm' => ?_)
    · simp only [mem_Ico, mem_range] at hm ⊢; omega
    · simp only [mem_Ico, mem_range, not_and, not_lt] at hm hm'
      have : ¬ (0 ≤ (m : ℤ) - n + a - 1) := by
        have := hm'; omega
      simp only [hshift, if_neg this, mul_zero]
  rw [hsplit, Finset.sum_Ico_eq_sum_range]
  have e : M + 1 - (n + 1 - a) = M + a - 1 - n + 1 := by omega
  rw [e]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := mem_range.mp hp
  have e1 : (((n + 1 - a + p : ℕ) : ℤ) - n + a - 1) = (p : ℤ) := by omega
  have e2 : M - (n + 1 - a + p) = M + a - 1 - n - p := by omega
  simp only [hshift]
  rw [e1, if_pos (by omega), e2]
  simp only [Int.toNat_natCast]
  ring

/-- **The keyed crossing of the outer-product array.** -/
theorem outer_regroup (M : ℕ) (G C : K[X]) (h : ℕ → K) (hG : ∀ k, M ≤ k → G.coeff k = 0)
    {a : ℕ} (ha : 1 ≤ a) (haM : a ≤ M) :
    ∑ j ∈ Icc (0 : ℤ) M, ∑ k ∈ Icc (0 : ℤ) M,
        outerArr M G C j k * (if (a : ℤ) ≤ k then hshift a h (j - k) else 0) =
      ∑ E ∈ Ico a M, G.coeff E * ∑ y ∈ antidiagonal (M + a - 1 - E), h y.1 * C.coeff y.2 := by
  rw [Finset.sum_comm, sum_Icc_zero_nat]
  have key : ∀ n ∈ range (M + 1), ∑ j ∈ Icc (0 : ℤ) M, outerArr M G C j n *
        (if (a : ℤ) ≤ n then hshift a h (j - n) else 0) =
      if a ≤ n ∧ n < M then G.coeff n *
        ∑ y ∈ antidiagonal (M + a - 1 - n), h y.1 * C.coeff y.2 else 0 := by
    intro n hn
    have hnM : n ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hn)
    rw [sum_Icc_zero_nat (fun j => outerArr M G C j n * (if (a : ℤ) ≤ n then hshift a h (j - n)
      else 0)) M]
    by_cases hna : a ≤ n
    · by_cases hnM' : n < M
      · rw [if_pos ⟨hna, hnM'⟩, ← outer_inner M C h ha hna hnM', Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' := Nat.lt_succ_iff.mp (mem_range.mp hm)
        simp only [outerArr]
        rw [if_pos ⟨by omega, by omega, by omega, by omega⟩, if_pos (by exact_mod_cast hna)]
        have e : ((M : ℤ) - m).toNat = M - m := by omega
        rw [e, Int.toNat_natCast]
        ring
      · have hnM2 : n = M := by omega
        rw [if_neg (by omega)]
        refine Finset.sum_eq_zero fun m hm => ?_
        simp only [outerArr]
        subst hnM2
        split_ifs <;> simp [hG n le_rfl]
    · rw [if_neg (by omega)]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [if_neg (by exact_mod_cast hna), mul_zero]
  rw [Finset.sum_congr rfl key, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [mem_filter, mem_range, mem_Ico]
  omega

/-- **The prefix form of the keyed crossing of the outer-product array.** -/
theorem keyed_outer_eq (M : ℕ) (G C : K[X]) (h : ℕ → K) (hG : ∀ k, M ≤ k → G.coeff k = 0)
    {a : ℕ} (ha : 1 ≤ a) (haM : a ≤ M) :
    ∑ D ∈ boxDist (M : ℤ), keyedPrefix (outerArr M G C) (M : ℤ) (a : ℤ) D * hshift a h D =
      -∑ E ∈ Ico a M, G.coeff E * ∑ y ∈ antidiagonal (M + a - 1 - E), h y.1 * C.coeff y.2 := by
  have hreg := keyed_crossing_regroup (outerArr M G C) (M : ℤ) (a : ℤ)
    (fun j k hj => by simp [outerArr, not_le.mpr hj])
    (fun j k hk => by simp only [outerArr]; rw [if_neg (by omega)])
    (hshift a h)
  rw [outer_regroup M G C h hG ha haM] at hreg
  linear_combination hreg

theorem keyedPrefix_sub (A B : ℤ → ℤ → K) (M a D : ℤ) :
    keyedPrefix (fun j k => A j k - B j k) M a D = keyedPrefix A M a D - keyedPrefix B M a D := by
  unfold keyedPrefix
  rw [Finset.sum_sub_distrib]; ring

/-- **`hcurl` from the keyed cutoff sum of the difference array.**  If the keyed cutoff sum of the
difference of the outer-product arrays of `(G, C)` and `(G', C')` against the shifted letters
vanishes, the two truncated products agree in the degree `M + a - 1`. -/
theorem hcurl_of_keyed (M : ℕ) (G C G' C' : K[X]) (h : ℕ → K)
    (hG : ∀ k, M ≤ k → G.coeff k = 0) (hG' : ∀ k, M ≤ k → G'.coeff k = 0) {a : ℕ} (ha : 1 ≤ a)
    (haM : a ≤ M)
    (hkey : ∑ D ∈ boxDist (M : ℤ), keyedPrefix (fun j k => outerArr M G C j k -
      outerArr M G' C' j k) (M : ℤ) (a : ℤ) D * hshift a h D = 0) :
    ∑ E ∈ Ico a M, G.coeff E * ∑ y ∈ antidiagonal (M + a - 1 - E), h y.1 * C.coeff y.2 =
      ∑ E ∈ Ico a M, G'.coeff E * ∑ y ∈ antidiagonal (M + a - 1 - E), h y.1 * C'.coeff y.2 := by
  simp only [keyedPrefix_sub, sub_mul, Finset.sum_sub_distrib] at hkey
  rw [keyed_outer_eq M G C h hG ha haM, keyed_outer_eq M G' C' h hG' ha haM] at hkey
  linear_combination -hkey

/-- **`adjDiff` is the difference of the outer-product arrays of `(G, C)` and `(C, G)`.** -/
theorem adjDiff_eq_outerArr_sub (κ : K) (M : ℕ) (G C : K[X]) (j k : ℤ) :
    adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k) j k =
      κ * (outerArr M G C j k - outerArr M C G j k) := by
  unfold adjDiff outerArr
  split_ifs <;> ring

/-- **`hcurl` for the half-turn pair.**  The keyed cutoff sum of `adjDiff κ M G C` against the
shifted letters vanishing gives `hcurl` for the data `(G, C)` against `(C, G)`. -/
theorem hcurl_of_adjDiff (κ : K) (hκ : κ ≠ 0) (M : ℕ) (G C : K[X]) (h : ℕ → K)
    (hG : ∀ k, M ≤ k → G.coeff k = 0) (hC : ∀ k, M ≤ k → C.coeff k = 0) {a : ℕ} (ha : 1 ≤ a)
    (haM : a ≤ M)
    (hkey : ∑ D ∈ boxDist (M : ℤ), keyedPrefix
      (adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k)) (M : ℤ) (a : ℤ) D *
        hshift a h D = 0) :
    ∑ E ∈ Ico a M, G.coeff E * ∑ y ∈ antidiagonal (M + a - 1 - E), h y.1 * C.coeff y.2 =
      ∑ E ∈ Ico a M, C.coeff E * ∑ y ∈ antidiagonal (M + a - 1 - E), h y.1 * G.coeff y.2 := by
  refine hcurl_of_keyed M G C C G h hG hC ha haM ?_
  have e : (adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k)) =
      fun j k => κ * (outerArr M G C j k - outerArr M C G j k) := by
    funext j k; exact adjDiff_eq_outerArr_sub κ M G C j k
  rw [e] at hkey
  have e2 : ∀ D, keyedPrefix (fun j k => κ * (outerArr M G C j k - outerArr M C G j k))
      (M : ℤ) (a : ℤ) D = κ * keyedPrefix (fun j k => outerArr M G C j k - outerArr M C G j k)
      (M : ℤ) (a : ℤ) D := by
    intro D; unfold keyedPrefix
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp only [e2, mul_assoc, ← Finset.mul_sum] at hkey
  exact (mul_eq_zero.mp hkey).resolve_left hκ

end SkewRibbonRecognition
