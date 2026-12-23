/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.SplMatrixPowersChart
import SkewRibbonRecognition.Children.SplHcurlAlg
import SkewRibbonRecognition.Cofaces.MixedHAFromRaw
import SkewRibbonRecognition.Cofaces.MixedHkeyQ1

/-!
# `ph:matrix-powers` at the neutral letters, as pure algebra

The neutral difference array is `A = adjDiff κ M G C` with `G`, `C` the coframes of the coarse
profile and its half-turn (constant terms `1`, vanishing from `M` on).  Given the `q = 1`
identity for that array at every cutoff pair (`hQ1`) and the clock-substituted entries
(`hE : Q1Entries`), the crossed-assignment dichotomy holds for `(G, C)` against `(C, G)`
(`matrixPowers_neutral`).  Nothing here refers to a landing: the landing enters only through
`hQ1`, `hE`, and the identification of `G`, `C`.

Half-turn special case `(G', C') = (C, G)`; the chain uses the general
`matrixPowers_general` (`SplMatrixPowersGeneral.lean`), which assumes no half-turn.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial Finset

variable {K : Type*} [Field K]

/-- The array `adjDiff κ M G C` indexed by naturals. -/
noncomputable def adjArr (κ : K) (M : ℕ) (G C : K[X]) (j k : ℕ) : K :=
  adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k) (j : ℤ) (k : ℤ)

theorem boxArr_adjArr (κ : K) (M : ℕ) (G C : K[X]) (hG : ∀ k, M ≤ k → G.coeff k = 0)
    (hC : ∀ k, M ≤ k → C.coeff k = 0) :
    boxArr M (adjArr κ M G C) = adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k) := by
  funext j k
  unfold boxArr adjArr
  by_cases hbox : 1 ≤ j ∧ j ≤ M ∧ 0 ≤ k ∧ k < M
  · rw [if_pos hbox]
    have e1 : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
    have e2 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
    rw [e1, e2]
  · rw [if_neg hbox]
    unfold adjDiff
    split_ifs with hb
    · obtain ⟨h1, h2, h3, h4⟩ := hb
      rcases (show j = 0 ∨ k = M by omega) with h0 | h0
      · subst h0
        have e : ((M : ℤ) - 0).toNat = M := by simp
        beta_reduce
        rw [e, hG M le_rfl, hC M le_rfl]; simp
      · subst h0
        have e : ((M : ℤ)).toNat = M := by simp
        beta_reduce
        rw [e, hG M le_rfl, hC M le_rfl]; simp
    · rfl

/-- **`ph:matrix-powers` at the neutral letters.** -/
theorem matrixPowers_neutral (M : ℕ) (hM1 : 1 ≤ M) (κ : K) (hκ : κ ≠ 0) (G C : K[X])
    (hG : ∀ k, M ≤ k → G.coeff k = 0) (hC : ∀ k, M ≤ k → C.coeff k = 0)
    (hG0 : G.coeff 0 = 1) (hC0 : C.coeff 0 = 1)
    (e₀ e₁ : ℕ → K) (c : K) (hc0 : c ≠ 0) (rho : ℕ → K) (hρ0 : rho 0 ≠ 0)
    (hE : Q1Entries e₀ e₁ c rho)
    (hQ1 : ∀ a b, a ≤ M → b ≤ M → Q1Raw M (adjArr κ M G C) e₀ e₁ a b) :
    (G = C ∧ tprod M (fun k => rho k / rho 0) C = tprod M (fun k => rho k / rho 0) G) ∨
    (G = tprod M (fun k => rho k / rho 0) G ∧ tprod M (fun k => rho k / rho 0) C = C) := by
  have hAdj : ∀ j k : ℕ, 1 ≤ j → j ≤ M → k < M →
      adjArr κ M G C j k = κ * (G.coeff k * C.coeff (M - j) - C.coeff k * G.coeff (M - j)) := by
    intro j k hj1 hjM hk
    unfold adjArr adjDiff
    rw [if_pos ⟨by omega, by exact_mod_cast hjM, by omega, by exact_mod_cast hk.le⟩]
    have e : (((M : ℤ) - (j : ℤ)).toNat) = M - j := by omega
    simp only [Int.toNat_natCast, e]
  have hLM : adjArr κ M G C M 0 = 0 := by
    rw [hAdj M 0 (by omega) le_rfl (by omega), Nat.sub_self, hG0, hC0]; ring
  refine matrixPowers_of_chart M hM1 κ hκ rho hρ0 G C C G hG hC (by rw [hG0, hC0])
    (by rw [hC0, hG0]) (fun D => adjArr κ M G C D 0) (fun D => adjArr κ M G C M (M - D))
    (fun D hD0 hDM => by
      rw [hAdj D 0 hD0 hDM.le (by omega), hG0, hC0]; ring)
    (fun D hD0 hDM => by
      rw [hAdj M (M - D) (by omega) le_rfl (by omega), Nat.sub_self, hG0, hC0]; ring)
    (fun d hd1 hdM =>
      hA_of_raw M (adjArr κ M G C) e₀ e₁ c hc0 rho hE hLM d hd1 hdM (hQ1 _ _ (by omega) (by omega))
        (hQ1 _ _ (by omega) (by omega)))
    (fun t' _ => by rw [mul_comm])
    (fun a'' ha1 haM => ?_)
  have hk0 := hkey_of_q1 M (adjArr κ M G C) e₀ e₁ c hc0 rho hE (hQ1 a'' M (by omega) le_rfl)
  rw [boxArr_adjArr κ M G C hG hC] at hk0
  refine hcurl_of_adjDiff κ hκ M G C (fun k => rho k / rho 0) hG hC ha1 (by omega) ?_
  have hsc : ∀ D : ℤ, hshift a'' (fun k => rho k / rho 0) D = hshift a'' rho D / rho 0 := by
    intro D; unfold hshift; split_ifs <;> simp
  simp only [hsc]
  have h' := congrArg (· / rho 0) hk0
  simpa [Finset.sum_div, mul_div_assoc] using h'

end SkewRibbonRecognition
