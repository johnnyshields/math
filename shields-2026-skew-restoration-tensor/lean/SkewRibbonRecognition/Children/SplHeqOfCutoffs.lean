-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplHeqOfCutoffs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplHeqOfCutoffs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplHeqOfCutoffs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SecondCutoffs

/-!
# The clipped-operator equation from the second cutoffs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`, `ph:second-cutoffs`:
for neutralized coframes `G`, `C` of degree below `M` and the keyed array
`A = κ(G_k C_{M-j} - C_k G_{M-j})`, the second cutoff equations (`1 ≤ a ≤ M-1`) and the terminal
one say that, with `T = G[z f C]_{<M} - C[z f G]_{<M}` and `D = G[Hs C]_{<M} - C[Hs G]_{<M}`,
the coefficient of `z^n` of `T + z D r` vanishes for every `n < 2M` (`heq_of_cutoffs`).
The coefficients below `M` use the vanishing of `D` up to degree `M`; at `n = M + a - 1` the
equation is the `a`-th cutoff, since the first term is `-κ⁻¹` times the first sum and the second is
`-κ⁻¹` times the sum of `J_b r_{a-1-b}` (`J_b = -κ [z^{M+b-1}] D`); at `n = 2M - 1` the first term
has degree above that of `T`, and the second is the terminal sum.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Polynomial Finset SkewRibbonRecognition.Comparison

variable {E : Type*} [Field E]

theorem coeff_coe_mul_trunc_low (P : E[X]) (w : E⟦X⟧) (M n : ℕ) (hn : n < M) :
    PowerSeries.coeff n ((P : E⟦X⟧) * ((PowerSeries.trunc M w : E[X]) : E⟦X⟧))
      = PowerSeries.coeff n ((P : E⟦X⟧) * w) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos (by omega)]

theorem clippedOp_coeff_low (M : ℕ) (G C : E[X]) (u : E⟦X⟧) (n : ℕ) (hn : n < M) :
    PowerSeries.coeff n ((SkewCoframeRigidity.clippedOp M G C u : E[X]) : E⟦X⟧) = 0 := by
  unfold SkewCoframeRigidity.clippedOp
  rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, map_sub,
    coeff_coe_mul_trunc_low _ _ _ _ hn, coeff_coe_mul_trunc_low _ _ _ _ hn]
  have : (G : E⟦X⟧) * (u * (C : E⟦X⟧)) = (C : E⟦X⟧) * (u * (G : E⟦X⟧)) := by ring
  rw [this, sub_self]

theorem clippedOp_coeff_top (M : ℕ) (hM : 1 ≤ M) (G C : E[X]) (hG : ∀ k, M ≤ k → G.coeff k = 0)
    (hC : ∀ k, M ≤ k → C.coeff k = 0) (u : E⟦X⟧) :
    (SkewCoframeRigidity.clippedOp M G C u).coeff (2 * M - 1) = 0 := by
  have hdeg : ∀ (P : E[X]) (w : E⟦X⟧), (∀ k, M ≤ k → P.coeff k = 0) →
      (P * PowerSeries.trunc M w).coeff (2 * M - 1) = 0 := by
    intro P w hP
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : P.natDegree ≤ M - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk; exact hP k (by omega)
    have h2 : (PowerSeries.trunc M w).natDegree ≤ M - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [PowerSeries.coeff_trunc, if_neg (by omega)]
    have := Polynomial.natDegree_mul_le (p := P) (q := PowerSeries.trunc M w)
    omega
  unfold SkewCoframeRigidity.clippedOp
  rw [Polynomial.coeff_sub, hdeg G _ hG, hdeg C _ hC, sub_zero]

theorem coeff_Dd_mul_r (Dd : E[X]) (r : E⟦X⟧) (M a : ℕ) (ha1 : 1 ≤ a) (haM : a ≤ M)
    (hD0 : ∀ i ≤ M, Dd.coeff i = 0) :
    PowerSeries.coeff (M + a - 2) ((Dd : E⟦X⟧) * r)
      = ∑ b ∈ Finset.Icc 2 (a - 1), Dd.coeff (M + b - 1) * PowerSeries.coeff (a - 1 - b) r := by
  classical
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e : (M + a - 2).succ = M + a - 1 := by omega
  rw [e]
  set g : ℕ → E := fun i => Dd.coeff i * PowerSeries.coeff (M + a - 2 - i) r with hg
  have hcoe : ∀ i, PowerSeries.coeff i (Dd : E⟦X⟧) = Dd.coeff i := fun i => Polynomial.coeff_coe _ _
  simp only [hcoe]
  have himg : ∑ b ∈ Finset.Icc 2 (a - 1), Dd.coeff (M + b - 1) * PowerSeries.coeff (a - 1 - b) r
      = ∑ i ∈ (Finset.Icc 2 (a - 1)).image (fun b => M + b - 1), g i := by
    rw [Finset.sum_image (fun x _ y _ h => by omega)]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_Icc] at hb
    have e2 : M + a - 2 - (M + b - 1) = a - 1 - b := by omega
    simp only [hg, e2]
  rw [himg]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range] at hi ⊢
    obtain ⟨b, hb, rfl⟩ := hi
    obtain ⟨hb1, hb2⟩ := hb
    omega
  · intro i hi hni
    simp only [Finset.mem_range] at hi
    by_cases hle : i ≤ M
    · simp only [hg, hD0 i hle, zero_mul]
    · exfalso
      apply hni
      simp only [Finset.mem_image, Finset.mem_Icc]
      exact ⟨i - M + 1, ⟨by omega, by omega⟩, by omega⟩

theorem coeff_Dd_mul_r_low (Dd : E[X]) (r : E⟦X⟧) (M m : ℕ) (hm : m ≤ M)
    (hD0 : ∀ i ≤ M, Dd.coeff i = 0) : PowerSeries.coeff m ((Dd : E⟦X⟧) * r) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [Polynomial.coeff_coe, hD0 _ (by omega), zero_mul]

/-- **The clipped-operator equation from the second cutoffs.** -/
theorem heq_of_cutoffs (M : ℕ) (hM : 1 ≤ M) (G C : E[X]) (hG : ∀ k, M ≤ k → G.coeff k = 0)
    (hC : ∀ k, M ≤ k → C.coeff k = 0) (κ : E) (hκ : κ ≠ 0) (Hs f r : E⟦X⟧)
    (hD0 : ∀ n ≤ M, (SkewCoframeRigidity.clippedOp M G C Hs).coeff n = 0)
    (hcut : ∀ a : ℕ, 1 ≤ a → a ≤ M - 1 →
      (∑ D ∈ boxDist (M : ℤ), keyedPrefix
          (adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k)) (M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 2 then PowerSeries.coeff (D + a - 2).toNat f else 0))
        + ∑ b ∈ Finset.Icc 2 (a - 1),
          jPrefix (adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k)) M
            (fun l => PowerSeries.coeff l Hs) b * PowerSeries.coeff (a - 1 - b) r = 0)
    (hterm : ∑ b ∈ Finset.Icc 2 (M - 1),
          jPrefix (adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k)) M
            (fun l => PowerSeries.coeff l Hs) b * PowerSeries.coeff (M - 1 - b) r = 0) :
    ∀ n < 2 * M, PowerSeries.coeff n
        ((SkewCoframeRigidity.clippedOp M G C (PowerSeries.X * f) : E[X]) : E⟦X⟧)
      + PowerSeries.coeff n (PowerSeries.X *
        ((SkewCoframeRigidity.clippedOp M G C Hs : E[X]) : E⟦X⟧) * r) = 0 := by
  classical
  intro n hn
  set Dd := SkewCoframeRigidity.clippedOp M G C Hs with hDd
  set A := adjDiff κ M (fun k => G.coeff k) (fun k => C.coeff k) with hA
  have hg' : ∀ k, M < k → G.coeff k = 0 := fun k hk => hG k hk.le
  have hc' : ∀ k, M < k → C.coeff k = 0 := fun k hk => hC k hk.le
  have hX : ∀ m, PowerSeries.coeff (m + 1) (PowerSeries.X * (Dd : E⟦X⟧) * r)
      = PowerSeries.coeff m ((Dd : E⟦X⟧) * r) := by
    intro m; rw [mul_assoc, PowerSeries.coeff_succ_X_mul]
  have hX0 : PowerSeries.coeff 0 (PowerSeries.X * (Dd : E⟦X⟧) * r) = 0 := by
    rw [mul_assoc, PowerSeries.coeff_zero_X_mul]
  rcases lt_or_ge n M with hnM | hnM
  · rw [clippedOp_coeff_low M G C _ n hnM, zero_add]
    rcases n with _ | m
    · exact hX0
    · rw [hX]; exact coeff_Dd_mul_r_low Dd r M m (by omega) hD0
  · obtain ⟨a, hna, ha1, haM⟩ : ∃ a, n = M + a - 1 ∧ 1 ≤ a ∧ a ≤ M :=
      ⟨n - M + 1, by omega, by omega, by omega⟩
    have hn2 : n = (M + a - 2) + 1 := by omega
    have hsecond : PowerSeries.coeff n (PowerSeries.X * (Dd : E⟦X⟧) * r)
        = -κ⁻¹ * ∑ b ∈ Finset.Icc 2 (a - 1),
          jPrefix A M (fun l => PowerSeries.coeff l Hs) b * PowerSeries.coeff (a - 1 - b) r := by
      rw [hn2, hX, coeff_Dd_mul_r Dd r M a ha1 haM hD0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_Icc] at hb
      have hJ := jPrefix_clippedOp κ M b (by omega) (by omega) G C hg' hc' Hs
      rw [← hA] at hJ
      rw [hJ, Polynomial.coeff_coe]
      field_simp
      rw [hDd]
      ring
    by_cases haM1 : a ≤ M - 1
    · have hF2 := jPrefix_clippedOp_X_mul κ M a ha1 haM G C hg' hc' f
      have hS1 : (∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 2 then PowerSeries.coeff (D + a - 2).toNat f else 0))
          = jPrefix A M (fun l => if l = 0 then 0 else PowerSeries.coeff (l - 1) f) a := by
        unfold jPrefix
        refine Finset.sum_congr rfl fun D _ => ?_
        congr 1
        dsimp only
        by_cases h0 : 0 ≤ D + a - 2
        · rw [if_pos h0, if_pos (by omega)]
          have : (D + a - 1).toNat ≠ 0 := by
            intro h'
            have := Int.toNat_eq_zero.mp h'
            linarith
          rw [if_neg this]
          obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
          have e1 : D + (a : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; linarith
          rw [hk, e1]
          simp
        · rw [if_neg h0]
          by_cases h1 : 0 ≤ D + a - 1
          · rw [if_pos h1]
            have : (D + a - 1).toNat = 0 := by omega
            rw [if_pos this]
          · rw [if_neg h1]
      have hc := hcut a ha1 haM1
      rw [← hA] at hF2
      rw [hS1, hF2] at hc
      rw [hsecond, hna]
      have hT : PowerSeries.coeff (M + a - 1) ((SkewCoframeRigidity.clippedOp M G C (PowerSeries.X * f) : E[X]) : E⟦X⟧)
          = -κ⁻¹ * (-κ * PowerSeries.coeff (M + a - 1)
            ((SkewCoframeRigidity.clippedOp M G C (PowerSeries.X * f) : E[X]) : E⟦X⟧)) := by
        field_simp
      rw [hT]
      linear_combination (-κ⁻¹) * hc
    · have haeq : a = M := by omega
      have hn' : n = 2 * M - 1 := by omega
      rw [hsecond, hn', Polynomial.coeff_coe, clippedOp_coeff_top M hM G C hG hC _]
      subst haeq
      rw [hterm]
      simp

end SkewRibbonRecognition
