-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplMatrixPowersGeneral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplMatrixPowersGeneral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplMatrixPowersGeneral.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplMatrixPowersChart
import SkewRibbonRecognition.Children.SplHcurlAlg
import SkewRibbonRecognition.Cofaces.MixedHAFromRaw
import SkewRibbonRecognition.Cofaces.MixedHkeyQ1

/-!
# `ph:matrix-powers` for a general pair of coframe pairs

No half-turn is assumed.  For polynomials `G, C` (right and left coframes of the first profile) and
`G', C'` (of the second), all vanishing from `M` on and with constant term `1`, the neutral
difference array is `adjArr2 κ M G C G' C' = κ (outer(G, C) - outer(G', C'))` on the box.  Given the
class product `hGC`, the `q = 1` identity for that array at every cutoff pair (`hQ1`) and the
clock-substituted entries (`hE`), the crossed-assignment dichotomy
`(G = G' ∧ A = A') ∨ (G = A' ∧ A = G')`, `A = [H̄^p C]_{<M}`, `A' = [H̄^p C']_{<M}`, holds
(`matrixPowers_general`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial Finset

variable {K : Type*} [Field K]

/-- The neutral difference array of two pairs of coframes, indexed by naturals. -/
noncomputable def adjArr2 (κ : K) (M : ℕ) (G C G' C' : K[X]) (j k : ℕ) : K :=
  κ * (outerArr M G C (j : ℤ) (k : ℤ) - outerArr M G' C' (j : ℤ) (k : ℤ))

theorem outerArr_nat (M : ℕ) (G C : K[X]) {j k : ℕ} (hj : j ≤ M) (hk : k ≤ M) :
    outerArr M G C (j : ℤ) (k : ℤ) = G.coeff k * C.coeff (M - j) := by
  unfold outerArr
  rw [if_pos ⟨by omega, by exact_mod_cast hj, by omega, by exact_mod_cast hk⟩]
  have e : (((M : ℤ) - (j : ℤ)).toNat) = M - j := by omega
  simp only [Int.toNat_natCast, e]

theorem boxArr_adjArr2 (κ : K) (M : ℕ) (G C G' C' : K[X]) (hG : ∀ k, M ≤ k → G.coeff k = 0)
    (hC : ∀ k, M ≤ k → C.coeff k = 0) (hG' : ∀ k, M ≤ k → G'.coeff k = 0)
    (hC' : ∀ k, M ≤ k → C'.coeff k = 0) :
    boxArr M (adjArr2 κ M G C G' C') =
      fun j k => κ * (outerArr M G C j k - outerArr M G' C' j k) := by
  funext j k
  unfold boxArr
  by_cases hbox : 1 ≤ j ∧ j ≤ M ∧ 0 ≤ k ∧ k < M
  · rw [if_pos hbox]
    unfold adjArr2
    have e1 : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
    have e2 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
    rw [e1, e2]
  · rw [if_neg hbox]
    have hz : outerArr M G C j k - outerArr M G' C' j k = 0 := by
      unfold outerArr
      split_ifs with h1
      · obtain ⟨a1, a2, a3, a4⟩ := h1
        rcases (show j = 0 ∨ k = M by omega) with h0 | h0
        · subst h0
          have e : ((M : ℤ) - 0).toNat = M := by simp
          rw [e, hC M le_rfl, hC' M le_rfl]; simp
        · subst h0
          have e : ((M : ℤ)).toNat = M := by simp
          rw [e, hG M le_rfl, hG' M le_rfl]; simp
      · simp
    rw [hz, mul_zero]

/-- **`ph:matrix-powers`, general pair.** -/
theorem matrixPowers_general (M : ℕ) (hM1 : 1 ≤ M) (κ : K) (hκ : κ ≠ 0) (G C G' C' : K[X])
    (hG : ∀ k, M ≤ k → G.coeff k = 0) (hC : ∀ k, M ≤ k → C.coeff k = 0)
    (hG' : ∀ k, M ≤ k → G'.coeff k = 0) (hC' : ∀ k, M ≤ k → C'.coeff k = 0)
    (hG0 : G.coeff 0 = 1) (hC0 : C.coeff 0 = 1) (hG0' : G'.coeff 0 = 1) (hC0' : C'.coeff 0 = 1)
    (hGC : ∀ t, t < M → (G * C).coeff t = (G' * C').coeff t)
    (e₀ e₁ : ℕ → K) (c : K) (hc0 : c ≠ 0) (rho : ℕ → K) (hρ0 : rho 0 ≠ 0)
    (hE : Q1Entries e₀ e₁ c rho)
    (hQ1 : ∀ a b, a ≤ M → b ≤ M → Q1Raw M (adjArr2 κ M G C G' C') e₀ e₁ a b) :
    (G = G' ∧ tprod M (fun k => rho k / rho 0) C = tprod M (fun k => rho k / rho 0) C') ∨
    (G = tprod M (fun k => rho k / rho 0) C' ∧ tprod M (fun k => rho k / rho 0) C = G') := by
  have hAdj : ∀ j k : ℕ, 1 ≤ j → j ≤ M → k < M →
      adjArr2 κ M G C G' C' j k =
        κ * (G.coeff k * C.coeff (M - j) - G'.coeff k * C'.coeff (M - j)) := by
    intro j k hj1 hjM hk
    unfold adjArr2
    rw [outerArr_nat M G C hjM hk.le, outerArr_nat M G' C' hjM hk.le]
  have hLM : adjArr2 κ M G C G' C' M 0 = 0 := by
    rw [hAdj M 0 (by omega) le_rfl (by omega), Nat.sub_self, hG0, hC0, hG0', hC0']; ring
  refine matrixPowers_of_chart M hM1 κ hκ rho hρ0 G C G' C' hG hG' (by rw [hG0, hG0'])
    (by rw [hC0, hC0']) (fun D => adjArr2 κ M G C G' C' D 0)
    (fun D => adjArr2 κ M G C G' C' M (M - D))
    (fun D hD0 hDM => by
      rw [hAdj D 0 hD0 hDM.le (by omega), hG0, hG0']; ring)
    (fun D hD0 hDM => by
      rw [hAdj M (M - D) (by omega) le_rfl (by omega), Nat.sub_self, hC0, hC0']; ring)
    (fun d hd1 hdM =>
      hA_of_raw M (adjArr2 κ M G C G' C') e₀ e₁ c hc0 rho hE hLM d hd1 hdM
        (hQ1 _ _ (by omega) (by omega)) (hQ1 _ _ (by omega) (by omega)))
    hGC
    (fun a'' ha1 haM => ?_)
  have hk0 := hkey_of_q1 M (adjArr2 κ M G C G' C') e₀ e₁ c hc0 rho hE (hQ1 a'' M (by omega) le_rfl)
  rw [boxArr_adjArr2 κ M G C G' C' hG hC hG' hC'] at hk0
  have e2 : ∀ D : ℤ, Comparison.keyedPrefix (fun j k => κ * (outerArr M G C j k - outerArr M G' C' j k))
      (M : ℤ) (a'' : ℤ) D =
      κ * Comparison.keyedPrefix (fun j k => outerArr M G C j k - outerArr M G' C' j k) (M : ℤ) (a'' : ℤ) D := by
    intro D; unfold Comparison.keyedPrefix
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e2, mul_assoc, ← Finset.mul_sum] at hk0
  have hk1 := (mul_eq_zero.mp hk0).resolve_left hκ
  have hsc : ∀ D : ℤ, hshift a'' (fun k => rho k / rho 0) D = hshift a'' rho D / rho 0 := by
    intro D; unfold hshift; split_ifs <;> simp
  refine hcurl_of_keyed M G C G' C' (fun k => rho k / rho 0) hG hG' ha1 (by omega) ?_
  simp only [hsc]
  have h' := congrArg (· / rho 0) hk1
  simpa [Finset.sum_div, mul_div_assoc] using h'

end SkewRibbonRecognition
