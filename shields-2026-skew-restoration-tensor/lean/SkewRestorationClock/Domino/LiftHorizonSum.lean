/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LiftHorizonSum.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.PeriodSumAny
import SkewRestorationClock.Domino.PeriodSumAll

/-!
# `lem:lift-horizon`: the paired projection identity through degree `2p + w`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`): "The paired projection identity and its mixed derivative act
equally through that degree."

The cyclic argument of `lem:period-sum` (`cyc_period_sum`) is carried out through an arbitrary
degree `N ≤ 3p` instead of `2p`: `cyc_period_sum_to`.  The finite strip signals enter only through
the comparison `U = a û`, which is available through degree `2p - 1` for every strip
(`AnyStrip.U_eq`).  `SignalsThrough N` states that comparison through degree `N - 1`; it holds for
`N = 2p` and fails at degree `2p + w` when `w` is a prohibited output.  `period_sum_inputs_to`
is the identity on every input `z^k`, including `k = 0`, through degree `N - 1`, given
`SignalsThrough N`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix Finset

section Cyclic

variable {K : Type*} [Field K] {p : ℕ}

/-- The variations `∂𝓗 = 𝓗 z^k` of the series of the letters exist through any finite degree. -/
theorem hder_jtSeries_to (N : ℕ) :
    ∀ k, 1 ≤ k → ∃ D : SkewRestorationClock.Ribbon.DerOn LambdaField,
      IsVariation D N jtSeries ((X : PowerSeries LambdaField) ^ k) := by
  intro k hk
  by_cases h : k ≤ N
  · exact SkewRestorationClock.Ribbon.exists_variation N k hk h
  · refine ⟨0, fun n hn => ?_⟩
    rw [coeff_serD, coeff_mul_X_pow', ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]
    simp

/-- **`eq:period-sum` through degree `N - 1`, up to the scalar.** -/
theorem cyc_period_sum_defect_to (D : Derivation ℤ K K) {H f : K⟦X⟧}
    (hH : constantCoeff H ≠ 0) {N : ℕ} (hN : N ≤ 3 * p)
    (hvar : ∀ n, n < 3 * p → coeff n (serD D H) = coeff n (H * f))
    {L₁ L₂ L₃ L₄ : Matrix (Fin p) (Fin p) K⟦X⟧}
    {û₁ û₂ û₃ û₄ : K⟦X⟧} {a₁ a₂ a₃ a₄ : K}
    (hs₁ : IsCycSignal L₁ H û₁) (hs₂ : IsCycSignal L₂ H û₂)
    (hs₃ : IsCycSignal L₃ H û₃) (hs₄ : IsCycSignal L₄ H û₄)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (ha₄ : a₄ ≠ 0)
    (hu₁ : constantCoeff (û₁) ≠ 0) (hu₂ : constantCoeff (û₂) ≠ 0)
    (hu₃ : constantCoeff (û₃) ≠ 0) (hu₄ : constantCoeff (û₄) ≠ 0)
    (hW : ∀ n, n < N → coeff n (H * ((C a₁ * û₁) * (C a₂ * û₂))) =
      coeff n (H * ((C a₃ * û₃) * (C a₄ * û₄))))
    {n : ℕ} (hn : n < N) :
    coeff n ((cycApply (cycProj L₁ H (û₁)) f +
        cycApply (cycProj L₂ H (û₂)) f) -
      (cycApply (cycProj L₃ H (û₃)) f +
        cycApply (cycProj L₄ H (û₄)) f)) =
      coeff n (C (a₁⁻¹ * D a₁ + a₂⁻¹ * D a₂ - a₃⁻¹ * D a₃ - a₄⁻¹ * D a₄)) := by
  have hc : ∀ {a : K} {û : K⟦X⟧}, a ≠ 0 → constantCoeff û ≠ 0 →
      constantCoeff (C a * û) ≠ 0 := fun ha hu => by
    rw [map_mul, constantCoeff_C]; exact mul_ne_zero ha hu
  have hlog := logvar_sum_congr D hH (hc ha₁ hu₁) (hc ha₂ hu₂) (hc ha₃ hu₃) (hc ha₄ hu₄)
    (m := N - 1) (fun n hn => hW n (by omega)) (n := n) (by omega)
  rw [logvar_scalar_mul D ha₁ hu₁, logvar_scalar_mul D ha₂ hu₂, logvar_scalar_mul D ha₃ hu₃,
    logvar_scalar_mul D ha₄ hu₄] at hlog
  simp only [map_add] at hlog
  have hn3 : n < 3 * p := by omega
  rw [cyc_partial_log_series_mod D 3 hvar hs₁ hn3, cyc_partial_log_series_mod D 3 hvar hs₂ hn3,
    cyc_partial_log_series_mod D 3 hvar hs₃ hn3, cyc_partial_log_series_mod D 3 hvar hs₄ hn3]
    at hlog
  simp only [map_add, map_sub, map_neg, map_mul] at hlog ⊢
  linear_combination -hlog

/-- Modulo `t²`, a `K⟦t⟧`-linear map that sends each `z^k`, `k ≥ 1`, to a constant through degree
`N - 1 ≥ p` is zero on every `z^k`, `k ≥ 1`. -/
theorem defect_const_eq_zero_to (hp : 0 < p) (D : Matrix (Fin p) (Fin p) K⟦X⟧) (c : ℕ → K)
    {N : ℕ} (hpN : p < N)
    (h : ∀ k, 1 ≤ k → ∀ n, n < N →
      coeff n (cycApply D (X ^ k)) = coeff n (C (c k))) :
    ∀ k, 1 ≤ k → c k = 0 := by
  intro k hk
  have h1 := h k hk 0 (by omega)
  have h2 := h (k + p) (by omega) p hpN
  have hshift : phaseVec p (X ^ (k + p) : K⟦X⟧) = (X : K⟦X⟧) • phaseVec p (X ^ k : K⟦X⟧) := by
    funext i
    simp only [phaseVec, Pi.smul_apply, smul_eq_mul]
    rw [show (X ^ (k + p) : K⟦X⟧) = X ^ p * X ^ k by ring, phase_X_pow_mul _ i.2]
  have key : ∀ j, coeff j (phase p (cycApply D (X ^ (k + p))) 0) =
      coeff j (X * phase p (cycApply D (X ^ k)) 0) := by
    intro j
    have := congrFun (phaseVec_cycApply D (X ^ (k + p))) ⟨0, hp⟩
    have h' := congrFun (phaseVec_cycApply D (X ^ k)) ⟨0, hp⟩
    simp only [phaseVec] at this h'
    rw [this, h', hshift, Matrix.mulVec_smul]
    rfl
  have e1 := key 1
  rw [coeff_phase, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_phase] at e1
  simp only [zero_add, one_mul, Nat.zero_mul, add_zero] at e1
  have h4 : coeff p (C (c (k + p)) : K⟦X⟧) = 0 := by
    rw [coeff_C]; simp [hp.ne']
  have h1' : coeff 0 (cycApply D (X ^ k)) = c k := by rw [h1, coeff_C]; simp
  rw [h2, h4, h1'] at e1
  exact e1.symm

/-- **`eq:period-sum` on positive inputs through degree `N - 1`**, for `p < N ≤ 3p`. -/
theorem cyc_period_sum_to (hp : 0 < p) {H : K⟦X⟧} (hH : constantCoeff H ≠ 0)
    {N : ℕ} (hpN : p < N) (hN : N ≤ 3 * p)
    (hder : ∀ k, 1 ≤ k → ∃ D : Derivation ℤ K K, IsVariation D (3 * p) H (X ^ k))
    {L₁ L₂ L₃ L₄ : Matrix (Fin p) (Fin p) K⟦X⟧}
    {û₁ û₂ û₃ û₄ : K⟦X⟧} {a₁ a₂ a₃ a₄ : K}
    (hs₁ : IsCycSignal L₁ H û₁) (hs₂ : IsCycSignal L₂ H û₂)
    (hs₃ : IsCycSignal L₃ H û₃) (hs₄ : IsCycSignal L₄ H û₄)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (ha₄ : a₄ ≠ 0)
    (hu₁ : constantCoeff (û₁) ≠ 0) (hu₂ : constantCoeff (û₂) ≠ 0)
    (hu₃ : constantCoeff (û₃) ≠ 0) (hu₄ : constantCoeff (û₄) ≠ 0)
    (hW : ∀ n, n < N → coeff n (H * ((C a₁ * û₁) * (C a₂ * û₂))) =
      coeff n (H * ((C a₃ * û₃) * (C a₄ * û₄))))
    {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n < N) :
    coeff n ((cycApply (cycProj L₁ H (û₁)) (X ^ k) +
        cycApply (cycProj L₂ H (û₂)) (X ^ k)) -
      (cycApply (cycProj L₃ H (û₃)) (X ^ k) +
        cycApply (cycProj L₄ H (û₄)) (X ^ k))) = 0 := by
  choose! Dk hDk using hder
  set Dm : Matrix (Fin p) (Fin p) K⟦X⟧ :=
    (cycProj L₁ H (û₁) + cycProj L₂ H (û₂)) -
      (cycProj L₃ H (û₃) + cycProj L₄ H (û₄)) with hDm
  have hDmeq : ∀ k, cycApply Dm (X ^ k) =
      (cycApply (cycProj L₁ H (û₁)) (X ^ k) +
        cycApply (cycProj L₂ H (û₂)) (X ^ k)) -
      (cycApply (cycProj L₃ H (û₃)) (X ^ k) +
        cycApply (cycProj L₄ H (û₄)) (X ^ k)) := by
    intro k
    rw [hDm, cycApply_sub, cycApply_add, cycApply_add]
  let c : ℕ → K := fun k => a₁⁻¹ * Dk k a₁ + a₂⁻¹ * Dk k a₂ - a₃⁻¹ * Dk k a₃ - a₄⁻¹ * Dk k a₄
  have hc : ∀ k, 1 ≤ k → ∀ n, n < N → coeff n (cycApply Dm (X ^ k)) = coeff n (C (c k)) := by
    intro k hk n hn
    rw [hDmeq]
    exact cyc_period_sum_defect_to (Dk k) hH hN (hDk k hk) hs₁ hs₂ hs₃ hs₄ ha₁ ha₂ ha₃ ha₄
      hu₁ hu₂ hu₃ hu₄ hW hn
  have hz := defect_const_eq_zero_to hp Dm c hpN hc k hk
  rw [← hDmeq, hc k hk n hn, hz]
  simp

end Cyclic

section Strips

variable {p : ℕ}

/-- **The strip signals persist through degree `N - 1`**: the finite signal `U` of each of the four
strips is `a` times the cyclic signal `û` through that degree.  Through degree `2p - 1` this is
`AnyStrip.U_eq`. -/
def SignalsThrough (N : ℕ) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : Prop :=
  ∀ S ∈ [S₁, S₂, S₃, S₄], ∀ n, n < N → coeff n S.U = S.a * coeff n S.û

/-- **The paired projection identity on positive inputs, through degree `N - 1`.** -/
theorem period_sum_any_to (hp : 0 < p) {N : ℕ} (hpN : p < N) (hN : N ≤ 3 * p)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) (hS : SignalsThrough N S₁ S₂ S₃ S₄)
    (hW : ∀ n, n < N → coeff n (jtSeries * (S₁.U * S₂.U)) = coeff n (jtSeries * (S₃.U * S₄.U)))
    {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n < N) :
    coeff n ((cycApply (cycProj S₁.L jtSeries S₁.û) (X ^ k) +
        cycApply (cycProj S₂.L jtSeries S₂.û) (X ^ k)) -
      (cycApply (cycProj S₃.L jtSeries S₃.û) (X ^ k) +
        cycApply (cycProj S₄.L jtSeries S₄.û) (X ^ k))) = 0 := by
  have hc : ∀ S ∈ [S₁, S₂, S₃, S₄], ∀ n, n < N → coeff n S.U = coeff n (C S.a * S.û) :=
    fun S hS' n hn => by rw [hS S hS' n hn, coeff_C_mul]
  have e1 := fun n hn => hc S₁ (by simp) n hn
  have e2 := fun n hn => hc S₂ (by simp) n hn
  have e3 := fun n hn => hc S₃ (by simp) n hn
  have e4 := fun n hn => hc S₄ (by simp) n hn
  have hW' : ∀ n, n < N → coeff n (jtSeries * ((C S₁.a * S₁.û) * (C S₂.a * S₂.û))) =
      coeff n (jtSeries * ((C S₃.a * S₃.û) * (C S₄.a * S₄.û))) := by
    intro n hn
    have a12 := coeff_mul_congr_lt (N := N) e1 e2
    have a34 := coeff_mul_congr_lt (N := N) e3 e4
    have l := coeff_mul_congr_lt (N := N) (f := jtSeries) (f' := jtSeries)
      (fun _ _ => rfl) a12 n hn
    have r := coeff_mul_congr_lt (N := N) (f := jtSeries) (f' := jtSeries)
      (fun _ _ => rfl) a34 n hn
    rw [← l, ← r]
    exact hW n hn
  exact cyc_period_sum_to hp (by simp [constantCoeff_jtSeries]) hpN hN
    (hder_jtSeries_to (3 * p)) S₁.isCycSignal S₂.isCycSignal S₃.isCycSignal S₄.isCycSignal
    (S₁.a_ne hp) (S₂.a_ne hp) (S₃.a_ne hp) (S₄.a_ne hp) (S₁.û_const_ne hp) (S₂.û_const_ne hp)
    (S₃.û_const_ne hp) (S₄.û_const_ne hp) hW' hk hn

/-- **The paired projection identity on every input, through degree `N - 1`**, for `2p ≤ N ≤ 3p`:
for `k = 0` the degrees below `p` come from the input `z^p` and the others from the scalar
property of `P 1`. -/
theorem period_sum_inputs_to (hp : 0 < p) {N : ℕ} (hpN : 2 * p ≤ N) (hN : N ≤ 3 * p)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) (hS : SignalsThrough N S₁ S₂ S₃ S₄)
    (hW : ∀ n, n < N → coeff n (jtSeries * (S₁.U * S₂.U)) = coeff n (jtSeries * (S₃.U * S₄.U)))
    (k : ℕ) {n : ℕ} (hn : n < N) :
    coeff n ((cycApply (cycProj S₁.L jtSeries S₁.û) (X ^ k) +
        cycApply (cycProj S₂.L jtSeries S₂.û) (X ^ k)) -
      (cycApply (cycProj S₃.L jtSeries S₃.û) (X ^ k) +
        cycApply (cycProj S₄.L jtSeries S₄.û) (X ^ k))) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero]
    set Δ1 := (cycApply (cycProj S₁.L jtSeries S₁.û) 1 + cycApply (cycProj S₂.L jtSeries S₂.û) 1) -
      (cycApply (cycProj S₃.L jtSeries S₃.û) 1 + cycApply (cycProj S₄.L jtSeries S₄.û) 1) with hΔ
    by_cases hnp : n < p
    · have h := period_sum_any_to hp (by omega) hN S₁ S₂ S₃ S₄ hS hW (k := p) hp (n := n + p)
        (by omega)
      rw [cycApply_X_pow_eq hp, cycApply_X_pow_eq hp, cycApply_X_pow_eq hp,
        cycApply_X_pow_eq hp] at h
      have h' : coeff (n + p) (X ^ p * Δ1 : LambdaField⟦X⟧) = 0 := by
        rw [hΔ]; simpa [mul_add, mul_sub] using h
      rw [coeff_X_pow_mul] at h'
      exact h'
    · rw [hΔ, S₁.cycApply_one hp, S₂.cycApply_one hp, S₃.cycApply_one hp, S₄.cycApply_one hp]
      have hn0 : n ≠ 0 := by omega
      cases S₁.isInp <;> cases S₂.isInp <;> cases S₃.isInp <;> cases S₄.isInp <;>
        simp [coeff_one, hn0]
  · exact period_sum_any_to hp (by omega) hN S₁ S₂ S₃ S₄ hS hW hk hn

end Strips

end SkewRestorationClock.Domino
