-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/StationaryPrefixId.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/StationaryPrefixId.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/StationaryPrefixId.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.StationaryPrefix

/-!
# `J_b` is the top coefficient of `G[HC]_{<M} - C[HG]_{<M}`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: after the top coarse
letter is neutralized, the keyed adjugate difference is `Δ𝒜(j,k) = κ(G_k C_{M-j} - C_k G_{M-j})`,
and "`J_b = -κ [z^{M+b-1}] D`, where `D = G[HC]_{<M} - C[HG]_{<M}`".

* `adjDiff`: the keyed array `κ(G_k C_{M-j} - C_k G_{M-j})` on the box `[0, M]²`.
* `jPrefix_adjDiff`: for `G, C` vanishing beyond `M` and `1 ≤ b ≤ M`,
  `J_b = -κ (sq G C H - sq C G H)` with `n = M + b - 1`, hence `-κ · sqLow`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset SkewRibbonRecognition.Comparison

variable {R : Type*} [CommRing R]

/-- The keyed adjugate difference of the neutralized coarse pair. -/
def adjDiff (κ : R) (M : ℕ) (g c : ℕ → R) : ℤ → ℤ → R := fun j k =>
  if 0 ≤ j ∧ j ≤ M ∧ 0 ≤ k ∧ k ≤ M then
    κ * (g k.toNat * c (M - j).toNat - c k.toNat * g (M - j).toNat) else 0

theorem jPrefix_adjDiff (κ : R) (M b : ℕ) (hb : 1 ≤ b) (hbM : b ≤ M) (g c H : ℕ → R)
    (hg : ∀ k, M < k → g k = 0) (hc : ∀ k, M < k → c k = 0) :
    jPrefix (adjDiff κ M g c) M H b =
      -κ * (sq b (M + b - 1) g c H - sq b (M + b - 1) c g H) := by
  classical
  set n := M + b - 1 with hn
  have hsq : sq b n g c H - sq b n c g H =
      ∑ p ∈ range (n + 1) ×ˢ range (n + 1),
        (if b ≤ p.1 ∧ p.1 + p.2 ≤ n then (g p.1 * c p.2 - c p.1 * g p.2) * H (n - p.1 - p.2)
          else 0) := by
    unfold sq
    rw [← Finset.sum_sub_distrib, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : b ≤ i ∧ i + j ≤ n
    · rw [if_pos h, if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h, if_neg h]; ring
  rw [hsq, Finset.mul_sum]
  unfold jPrefix keyedPrefix
  simp only [boxDist]
  have hmax : max (b : ℤ) 0 = b := max_eq_left (by omega)
  simp only [hmax]
  simp only [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_sigma' (Finset.Icc (-(M : ℤ)) M) (fun D => Finset.Icc (b : ℤ) ((M : ℤ) - D))
    (fun D k => -((adjDiff κ M g c) (k + D) k * (if 0 ≤ D + b - 1 then H (D + b - 1).toNat else 0)))]
  have hnz : ∀ (D k : ℤ), -((adjDiff κ M g c) (k + D) k *
      (if 0 ≤ D + b - 1 then H (D + b - 1).toNat else 0)) ≠ 0 →
      (0 ≤ k + D ∧ k + D ≤ M ∧ 0 ≤ k ∧ k ≤ M) ∧ 0 ≤ D + b - 1 := by
    intro D k hne
    constructor
    · by_contra hA
      apply hne
      simp only [adjDiff, if_neg hA, zero_mul, neg_zero]
    · by_contra hH
      apply hne
      simp only [if_neg hH, mul_zero, neg_zero]
  have hval : ∀ (D k : ℤ), (0 ≤ k + D ∧ k + D ≤ M ∧ 0 ≤ k ∧ k ≤ M) → 0 ≤ D + b - 1 →
      (b : ℤ) ≤ k →
      -((adjDiff κ M g c) (k + D) k * (if 0 ≤ D + b - 1 then H (D + b - 1).toNat else 0)) =
        -(κ * if b ≤ k.toNat ∧ k.toNat + ((M : ℤ) - k - D).toNat ≤ n then
          (g k.toNat * c ((M : ℤ) - k - D).toNat - c k.toNat * g ((M : ℤ) - k - D).toNat) *
            H (n - k.toNat - ((M : ℤ) - k - D).toNat) else 0) := by
    intro D k hA hH hbk
    have hcond : b ≤ k.toNat ∧ k.toNat + ((M : ℤ) - k - D).toNat ≤ n := by omega
    rw [if_pos hcond, if_pos hH]
    have e1 : ((M : ℤ) - (k + D)).toNat = ((M : ℤ) - k - D).toNat := by congr 1; ring
    have e2 : (D + b - 1).toNat = n - k.toNat - ((M : ℤ) - k - D).toNat := by omega
    simp only [adjDiff, if_pos hA, e1, e2]
    ring
  refine Finset.sum_bij_ne_zero (fun x _ _ => (x.2.toNat, ((M : ℤ) - x.2 - x.1).toNat)) ?_ ?_ ?_ ?_
  · rintro ⟨D, k⟩ hx hne
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
    obtain ⟨hA, hH⟩ := hnz D k hne
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨D, k⟩ hx hne ⟨D', k'⟩ hx' hne' h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx hx'
    simp only [Prod.mk.injEq] at h
    obtain ⟨hA, hH⟩ := hnz D k hne
    obtain ⟨hA', hH'⟩ := hnz D' k' hne'
    obtain ⟨h1, h2⟩ := h
    have : k = k' := by omega
    subst this
    have : D = D' := by omega
    subst this; rfl
  · rintro ⟨i, j⟩ hp hne
    simp only [Finset.mem_product, Finset.mem_range] at hp
    by_cases hcond : b ≤ i ∧ i + j ≤ n
    · have hi : i ≤ M := by
        by_contra h'
        have h' : M < i := not_le.mp h'
        apply hne; rw [if_pos hcond, hg i h', hc i h']; simp
      have hj : j ≤ M := by
        by_contra h'
        have h' : M < j := not_le.mp h'
        apply hne; rw [if_pos hcond, hg j h', hc j h']; simp
      refine ⟨⟨(M : ℤ) - i - j, (i : ℤ)⟩, ?_, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc]; omega
      · have hA : 0 ≤ (i : ℤ) + ((M : ℤ) - i - j) ∧ (i : ℤ) + ((M : ℤ) - i - j) ≤ M ∧ 0 ≤ (i : ℤ) ∧
            (i : ℤ) ≤ M := by omega
        have hH : 0 ≤ ((M : ℤ) - i - j) + b - 1 := by omega
        rw [hval _ _ hA hH (by omega)]
        have e1 : (i : ℤ).toNat = i := by simp
        have e2 : ((M : ℤ) - i - ((M : ℤ) - i - j)).toNat = j := by
          have : (M : ℤ) - i - ((M : ℤ) - i - j) = j := by ring
          rw [this]; simp
        rw [e1, e2, if_pos hcond]
        rwa [if_pos hcond] at hne
      · simp only [Prod.mk.injEq]
        constructor
        · simp
        · have : (M : ℤ) - i - ((M : ℤ) - i - j) = j := by ring
          rw [this]; simp
    · exfalso; apply hne; rw [if_neg hcond]; simp
  · rintro ⟨D, k⟩ hx hne
    obtain ⟨hA, hH⟩ := hnz D k hne
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
    exact hval D k hA hH (by omega)

/-- **`J_b` is `-κ` times the top coefficient of `G[HC]_{<M} - C[HG]_{<M}`.** -/
theorem jPrefix_adjDiff_coeff (κ : R) (M b : ℕ) (hb : 1 ≤ b) (hbM : b ≤ M) (G C Hs : PowerSeries R)
    (hg : ∀ k, M < k → PowerSeries.coeff k G = 0) (hc : ∀ k, M < k → PowerSeries.coeff k C = 0) :
    jPrefix (adjDiff κ M (fun k => PowerSeries.coeff k G) (fun k => PowerSeries.coeff k C)) M
        (fun l => PowerSeries.coeff l Hs) b =
      -κ * PowerSeries.coeff (M + b - 1) (G * trunc M (Hs * C) - C * trunc M (Hs * G)) := by
  rw [jPrefix_adjDiff κ M b hb hbM _ _ _ hg hc, finite_mul_identity M b hb hbM, sq_sub_sq]

end SkewRibbonRecognition
