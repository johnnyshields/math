-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed3Den.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed3Den.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed3Den.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed3Numer
import SkewRibbonRecognition.Comparison.DenominatorCrossing

/-!
# The omitted column of a denominator pulse at a mixed finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, proof of `ph:finite-block` at a mixed
finer: "a denominator pulse lies beyond the source exactly for `k ≥ a` and gives the complete
omitted-column residual".

* `mixed_omitted_residual`: for `a ≤ k`, the raised entries at the omitted column
  `(k + M - a) r + j` against the baseline row `(jx, σ)` of the inverse of the actual baseline give
  the coefficient `[u^{jx - k + a}] Θ_{j - δ}` of the mixed residual `Θ = ℓ ℋ_{B₀ - d}`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {Kc K : Type*} [Field Kc] [Algebra ℚ Kc] [CommRing K] {k' : ℕ}
  {m : Type*}

/-- The residual of the omitted column read through the mixed record: for `a ≤ k`, the raised
entries at the column `(k + M - a) r + j` against the baseline row `(jx, σ)` give the coefficient
`[u^{jx - k + a}] Θ_{j - δ}`. -/
theorem mixed_omitted_residual (H : Kc⟦X⟧) (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v) (hvr : v < r)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jx kk : ℕ) (hjx : jx ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ) (a jp : ℕ) (haM : a ≤ M) (hak : a ≤ kk)
    (hj0 : 0 ≤ (jp : ℤ) - δ) :
    ∑ p : FixIdx M v B₀, mixedRowX (alphabet H) r M v B₀ C₀ σ jx p
        * hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (kk * r + ((M - a) * r + jp))
      = coeffZ ((jx : ℤ) + a - kk) (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ))
          (fun c => (C₀ c : ℤ)) σ ((jp : ℤ) - δ)) := by
  classical
  set h := alphabet H with hh
  set d' : ℤ := (jp : ℤ) - δ with hd'
  have hr : (0 : ℤ) < r := by omega
  have hneg : ∀ m, m < 0 → h m = 0 := fun m hm => alphabet_neg H hm
  have hMa : ((M - a : ℕ) : ℤ) = M - a := by omega
  -- the raised entries as letters
  have hidx : ∀ x : ℕ, hEntry H (Q + x) (kk * r + ((M - a) * r + jp))
      = h ((x : ℤ) - ((kk : ℤ) - a) * r - d') := by
    intro x
    rw [hEntry_eq_alphabet]
    congr 1
    push_cast [hMa]
    rw [hQ, hd']
    ring
  simp only [hidx]
  simp only [mixedRowX]
  set L := mixedEll h r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ with hL
  set f : ℕ → Fin k' → Kc := fun p₁ b =>
    (if p₁ ≤ jx then coeff (jx - p₁) (L b) else 0)
      * h (((p₁ * r + B₀ b : ℕ) : ℤ) - ((kk : ℤ) - a) * r - d') with hf
  -- the sum over the retained blocks is the sum over all blocks
  have hS1 : ∑ p : FixIdx M v B₀,
      (if p.1.1.val ≤ jx then coeff (jx - p.1.1.val) (L p.1.2) else 0)
        * h (((p.1.1.val * r + B₀ p.1.2 : ℕ) : ℤ) - ((kk : ℤ) - a) * r - d')
      = ∑ b : Fin k', ∑ p₁ ∈ Finset.range (M + 1), f p₁ b := by
    rw [Finset.sum_comm]
    rw [← Fin.sum_univ_eq_sum_range (fun p₁ => ∑ b : Fin k', f p₁ b)]
    rw [← Fintype.sum_prod_type' (fun (p₁ : Fin (M + 1)) (b : Fin k') => f p₁ b)]
    rw [← Fintype.sum_subtype_add_sum_subtype (Retained M v B₀)]
    have hdrop : ∑ q : {q : Fin (M + 1) × Fin k' // ¬Retained M v B₀ q}, f q.1.1.val q.1.2 = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hq := q.2
      simp only [Retained, not_or, not_lt, not_le] at hq
      simp only [hf]
      split_ifs with hle
      · have : jx = M := by have := q.1.1.isLt; omega
        rw [show jx - q.1.1.val = 0 by omega, mixedEll_coeff_zero_of_high H M r v B₀ C₀ σ hB hC
          hσ hlo hDu hD q.1.2 hq.2, zero_mul]
      · rw [zero_mul]
    rw [hdrop, add_zero]
  rw [hS1]
  unfold coeffZ mixedTheta
  by_cases hn : (jx : ℤ) + a - kk < 0
  · -- the coefficient lies below zero: every letter has a negative index
    rw [ite_eq_left hn]
    have hfz : ∀ b, ∀ p₁ ∈ Finset.range (M + 1), f p₁ b = 0 := by
      intro b p₁ _
      simp only [hf]
      split_ifs with hle
      · rw [hneg _ ?_, mul_zero]
        have h1 : ((p₁ : ℤ) - kk + a) * r ≤ -r := by
          have : (p₁ : ℤ) - kk + a ≤ -1 := by omega
          nlinarith
        have := hB b
        push_cast
        nlinarith
      · rw [zero_mul]
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero (hfz b)
  · rw [ite_eq_right hn]
    set n := ((jx : ℤ) + a - kk).toNat with hndef
    have hnn : (n : ℤ) = (jx : ℤ) + a - kk := by omega
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    -- restrict the blocks to `k - a ≤ p₁ ≤ j_x`
    have hsub : Finset.Ico (kk - a) (jx + 1) ⊆ Finset.range (M + 1) := by
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub (fun p₁ _ hp => ?_)]
    · rw [Finset.sum_Ico_eq_sum_range, show jx + 1 - (kk - a) = n + 1 by omega, coeff_mul,
        ← Finset.Nat.sum_antidiagonal_swap]
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l i => coeff i (L b) *
          coeff l (respSeries h r ((B₀ b : ℤ) - d')))]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      simp only [hf, respSeries, coeff_mk]
      rw [ite_eq_left (by omega), show jx - (kk - a + l) = n - l by omega]
      congr 2
      push_cast [show kk - a + l = (kk - a) + l from rfl, Nat.cast_sub hak]
      ring
    · simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hp
      simp only [hf]
      rcases hp with hp | hp
      · split_ifs
        · rw [hneg _ ?_, mul_zero]
          have h1 : ((p₁ : ℤ) - kk + a) * r ≤ -r := by
            have : (p₁ : ℤ) - kk + a ≤ -1 := by omega
            nlinarith
          have := hB b
          push_cast
          nlinarith
        · rw [zero_mul]
      · rw [ite_eq_right (by omega), zero_mul]


theorem coeffZ_neg {R : Type*} [CommRing R] (n : ℤ) (f : R⟦X⟧) :
    coeffZ n (-f) = -coeffZ n f := by
  unfold coeffZ; split_ifs <;> simp

/-- **The mixed one-wave crossing of a denominator pulse.**  A denominator pulse
`z^{(M - a) r + j}` at an available outside column `j > v` whose phase is a native column varies the
mixed entry at the coarse block `jj` and the coarse column `ky k₀` by `[a ≤ k] F_{jj - k + a, G_j}`,
`F_{G_j} = -Θ_{j - δ}` (`mixedFG`). -/
theorem mixed_den_one [Fintype m] [DecidableEq m] (ev : Kc →+* K) (d : Derivation ℚ Kc Kc)
    (P G H : Kc⟦X⟧) (hGH : G * H = P) (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v) (hvr : v < r) (ht : t < r)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀) (ky : m → ℕ)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a jp : ℕ)
    (haM : a ≤ M) (hj0 : 0 ≤ (jp : ℤ) - δ) (hjv : v < jp)
    (hjc : ∃ c, jp = C₀ c ∨ (jp = r + C₀ c ∧ C₀ c ≤ v))
    (hP : ∀ n, d (coeff n P) = 0)
    (hG : ∀ n, d (coeff n G) = if n = (M - a) * r + jp then 1 else 0) (k₀ : m)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ n', coeff n' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hneutral : ∀ N, ky k₀ * r ≤ N → ev (coeff (N - ky k₀ * r) P) = 0)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jj : ℕ) (hjj : jj ≤ M) :
    ev (d (∑ p : FixIdx M v B₀, mixedRowX (alphabet H) r M v B₀ C₀ σ jj p *
        rawRaised H G (ky k₀ * r) (fun k => ky k * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) k₀
          (Q + (p.1.1.val * r + B₀ p.1.2))))
      = if a ≤ ky k₀ then
          ev (coeffZ ((jj : ℤ) + a - ky k₀) (mixedFG (alphabet H) r (fun b => (B₀ b : ℤ))
            (fun c => (C₀ c : ℤ)) σ δ jp)) else 0 := by
  classical
  rw [mixed_pulse_one_gen ev d P G H hGH 0 ((M - a) * r + jp) 0 1
    (fun n => by rw [hP n]; simp) hG _ _ hinj (ky k₀ * r) k₀ hcoarse hY hneutral
    (mixedRowX (alphabet H) r M v B₀ C₀ σ jj) (fun p => p.1.1.val * r + B₀ p.1.2) Q]
  by_cases hk : a ≤ ky k₀
  · rw [ite_eq_left hk]
    have hnm := den_col_not_mem M r v t B₀ C₀ hC ht hlo ky hky k₀ a jp haM hjv hk
    have hres := mixed_omitted_residual H M r v B₀ C₀ σ hB hC hσ hvr hlo hDu hD jj (ky k₀) hjj Q δ
      hQ a jp haM hk hj0
    simp only [hnm, ite_false, map_one, one_mul, map_zero, zero_sub]
    unfold mixedFG
    rw [coeffZ_neg, map_neg, ← hres, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [map_mul, mul_neg, ite_self]
    ring
  · rw [ite_eq_right hk]
    have hm := den_col_mem M r v t B₀ C₀ hlo ky k₀ a jp haM hk hjc
    simp only [hm, ite_true, sub_zero, ite_self, mul_zero, Finset.sum_const_zero, map_zero]

end SkewRibbonRecognition.Comparison
