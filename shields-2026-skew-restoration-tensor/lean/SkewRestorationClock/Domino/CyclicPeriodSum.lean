/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CyclicPeriodSum.lean (neutral strip)
import SkewRestorationClock.Domino.CyclicMotion
import SkewRestorationClock.Domino.PeriodSum

/-!
# `eq:period-sum` modulo `t^2` over `𝒜`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`, `eq:period-sum`).

Four strips (source, turned source, mate, turned mate) share the heat `𝓗`; strip `k` has the
padded inverse `L_k` of the phase-selected square, the restored seat `s_k` and the coefficient
`a_k ≠ 0` of the restored seat, and the signal `u_k = a_k û_k`, `û_k = cycSig L_k 𝓗 s_k`.  If
`𝓗 u_1 u_2` and `𝓗 u_3 u_4` agree through degree `2p - 1` (that is, modulo `t²`), then for each
direction `f` with `∂𝓗 = 𝓗 f`,
`(P_1 + P_2 - P_3 - P_4) f` is, through degree `2p - 1`, the constant series
`Σ ± ∂a_k / a_k` (`cyc_period_sum_defect`).  Because the operators are `K⟦t⟧`-linear, the constant
vanishes on every positive input (`cyc_period_sum`): `(P_1 + P_2) z^k = (Q_1 + Q_2) z^k` modulo
`t²` for `k ≥ 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix Finset

variable {K : Type*} [Field K] {p : ℕ}

/-- `P f` in `𝒜`: the series with phase vector `P · phase f`. -/
noncomputable def cycApply (P : Matrix (Fin p) (Fin p) K⟦X⟧) (f : K⟦X⟧) : K⟦X⟧ :=
  ofPhases p (P *ᵥ phaseVec p f)

theorem phaseVec_cycApply (P : Matrix (Fin p) (Fin p) K⟦X⟧) (f : K⟦X⟧) :
    phaseVec p (cycApply P f) = P *ᵥ phaseVec p f := by
  funext j
  exact phase_ofPhases _ j

/-- `û⁻¹ ∂û = -P f` as series in `𝒜`. -/
theorem cyc_partial_log_series (hp : 0 < p) (D : Derivation ℤ K K)
    {L : Matrix (Fin p) (Fin p) K⟦X⟧} {C I : Finset (Fin p)} {H f : K⟦X⟧}
    (hL : IsPaddedInverse (phaseMat p H) L C I) (hHf : serD D H = H * f) (s : Fin p) :
    (cycSig L H s)⁻¹ * serD D (cycSig L H s) =
      -cycApply (cycProj L H (cycSig L H s)) f := by
  have h := cyc_partial_log D hL hHf s
  have h2 := congrArg (ofPhases p) h
  rw [ofPhases_phaseVec hp, mul_comm] at h2
  rw [h2]
  unfold cycApply
  have : ofPhases p (-(cycProj L H (cycSig L H s) *ᵥ phaseVec p f)) =
      -ofPhases p (cycProj L H (cycSig L H s) *ᵥ phaseVec p f) := by
    ext d
    simp [ofPhases]
    split_ifs <;> simp
  exact this

/-- `û⁻¹ ∂û = -P f` through degree `J p - 1` for a variation known through that degree. -/
theorem cyc_partial_log_series_mod (D : Derivation ℤ K K)
    {L : Matrix (Fin p) (Fin p) K⟦X⟧} {H f : K⟦X⟧} (J : ℕ)
    (hvar : ∀ n, n < J * p → coeff n (serD D H) = coeff n (H * f)) {û : K⟦X⟧}
    (hsig : IsCycSignal L H û) {n : ℕ}
    (hn : n < J * p) :
    coeff n ((û)⁻¹ * serD D (û)) =
      coeff n (-cycApply (cycProj L H (û)) f) := by
  obtain ⟨ρ, hρ, h⟩ := cyc_partial_log_mod D J hvar hsig
  have hp : 0 < p := by
    by_contra h0
    have : p = 0 := by omega
    subst this
    simp at hn
  set i : Fin p := ⟨n % p, Nat.mod_lt _ hp⟩ with hi
  set j := n / p with hj
  have hn' : j * p + (i : ℕ) = n := by
    simp only [hi, hj]; rw [mul_comm]; exact Nat.div_add_mod n p
  have hjJ : j < J := by
    by_contra hc
    have : J * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
    omega
  have e1 := congrFun h i
  have e2 : coeff j (phaseVec p (serD D (û) * (û)⁻¹) i) =
      coeff n (serD D (û) * (û)⁻¹) := by
    simp only [phaseVec, coeff_phase, hn']
  have e3 : coeff j (-(cycProj L H (û) *ᵥ phaseVec p f) i) =
      coeff n (-cycApply (cycProj L H (û)) f) := by
    have := congrFun (phaseVec_cycApply (cycProj L H (û)) f) i
    simp only [phaseVec] at this
    simp only [map_neg] at this ⊢
    rw [← this, coeff_phase, hn']
  have e4 : coeff j (ρ i) = 0 := (PowerSeries.X_pow_dvd_iff.mp (hρ i)) j hjJ
  rw [mul_comm, ← e2, e1, ← e3]
  simp [e4]

theorem serD_C (D : Derivation ℤ K K) (a : K) : serD D (C a) = C (D a) := by
  ext n
  rw [coeff_serD, coeff_C, coeff_C]
  split_ifs
  · rfl
  · exact map_zero D

/-- The log-variation of `a û` is that of `û` plus the scalar `∂a / a`. -/
theorem logvar_scalar_mul (D : Derivation ℤ K K) {a : K} (ha : a ≠ 0) {û : K⟦X⟧}
    (hû : constantCoeff û ≠ 0) :
    (C a * û)⁻¹ * serD D (C a * û) = û⁻¹ * serD D û + C (a⁻¹ * D a) := by
  have hC : constantCoeff (C a : K⟦X⟧) ≠ 0 := by simpa using ha
  rw [log_deriv_mul D hC hû, serD_C, PowerSeries.C_inv, ← map_mul, add_comm]

/-- **`eq:period-sum` modulo `t²`, up to the scalar.**  Through degree `2p - 1`,
`(P₁ + P₂) f - (P₃ + P₄) f` is the constant `Σ ± ∂a_k / a_k`. -/
theorem cyc_period_sum_defect (hp : 0 < p) (D : Derivation ℤ K K) {H f : K⟦X⟧}
    (hH : constantCoeff H ≠ 0) (hvar : ∀ n, n < 2 * p → coeff n (serD D H) = coeff n (H * f))
    {L₁ L₂ L₃ L₄ : Matrix (Fin p) (Fin p) K⟦X⟧}
    {û₁ û₂ û₃ û₄ : K⟦X⟧} {a₁ a₂ a₃ a₄ : K}
    (hs₁ : IsCycSignal L₁ H û₁) (hs₂ : IsCycSignal L₂ H û₂)
    (hs₃ : IsCycSignal L₃ H û₃) (hs₄ : IsCycSignal L₄ H û₄)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (ha₄ : a₄ ≠ 0)
    (hu₁ : constantCoeff (û₁) ≠ 0) (hu₂ : constantCoeff (û₂) ≠ 0)
    (hu₃ : constantCoeff (û₃) ≠ 0) (hu₄ : constantCoeff (û₄) ≠ 0)
    (hW : ∀ n, n < 2 * p → coeff n (H * ((C a₁ * û₁) * (C a₂ * û₂))) =
      coeff n (H * ((C a₃ * û₃) * (C a₄ * û₄))))
    {n : ℕ} (hn : n < 2 * p) :
    coeff n ((cycApply (cycProj L₁ H (û₁)) f +
        cycApply (cycProj L₂ H (û₂)) f) -
      (cycApply (cycProj L₃ H (û₃)) f +
        cycApply (cycProj L₄ H (û₄)) f)) =
      coeff n (C (a₁⁻¹ * D a₁ + a₂⁻¹ * D a₂ - a₃⁻¹ * D a₃ - a₄⁻¹ * D a₄)) := by
  have hc : ∀ {a : K} {û : K⟦X⟧}, a ≠ 0 → constantCoeff û ≠ 0 →
      constantCoeff (C a * û) ≠ 0 := fun ha hu => by
    rw [map_mul, constantCoeff_C]; exact mul_ne_zero ha hu
  have hlog := logvar_sum_congr D hH (hc ha₁ hu₁) (hc ha₂ hu₂) (hc ha₃ hu₃) (hc ha₄ hu₄)
    (m := 2 * p - 1) (fun n hn => hW n (by omega)) (n := n) (by omega)
  rw [logvar_scalar_mul D ha₁ hu₁, logvar_scalar_mul D ha₂ hu₂, logvar_scalar_mul D ha₃ hu₃,
    logvar_scalar_mul D ha₄ hu₄] at hlog
  simp only [map_add] at hlog
  rw [cyc_partial_log_series_mod D 2 hvar hs₁ hn, cyc_partial_log_series_mod D 2 hvar hs₂ hn,
    cyc_partial_log_series_mod D 2 hvar hs₃ hn, cyc_partial_log_series_mod D 2 hvar hs₄ hn]
    at hlog
  simp only [map_add, map_sub, map_neg, map_mul] at hlog ⊢
  linear_combination -hlog

theorem cycApply_add (A B : Matrix (Fin p) (Fin p) K⟦X⟧) (f : K⟦X⟧) :
    cycApply (A + B) f = cycApply A f + cycApply B f := by
  unfold cycApply
  rw [Matrix.add_mulVec]
  ext d
  simp [ofPhases]
  split_ifs <;> simp

theorem cycApply_sub (A B : Matrix (Fin p) (Fin p) K⟦X⟧) (f : K⟦X⟧) :
    cycApply (A - B) f = cycApply A f - cycApply B f := by
  unfold cycApply
  rw [Matrix.sub_mulVec]
  ext d
  simp [ofPhases]
  split_ifs <;> simp

/-- Modulo `t²`, a `K⟦t⟧`-linear map that sends each `z^k`, `k ≥ 1`, to a constant is zero on
every `z^k`, `k ≥ 1`. -/
theorem defect_const_eq_zero_mod (hp : 0 < p) (D : Matrix (Fin p) (Fin p) K⟦X⟧) (c : ℕ → K)
    (h : ∀ k, 1 ≤ k → ∀ n, n < 2 * p →
      coeff n (cycApply D (X ^ k)) = coeff n (C (c k))) :
    ∀ k, 1 ≤ k → c k = 0 := by
  intro k hk
  have h1 := h k hk 0 (by omega)
  have h2 := h (k + p) (by omega) p (by omega)
  have h3 := h (k + p) (by omega) 0 (by omega)
  -- phase zero of `D z^{k+p}` is `t` times that of `D z^k`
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

/-- **`eq:period-sum` modulo `t²` on positive inputs.**  For four strips of one heat with a common
paired product modulo `t²`, `(P₁ + P₂) z^k = (P₃ + P₄) z^k` through degree `2p - 1` for every
`k ≥ 1`, provided the derivations `∂𝓗 = 𝓗 z^k` exist.  The `t`-linearity removes the scalar. -/
theorem cyc_period_sum (hp : 0 < p) {H : K⟦X⟧} (hH : constantCoeff H ≠ 0)
    (hder : ∀ k, 1 ≤ k → ∃ D : Derivation ℤ K K, IsVariation D (2 * p) H (X ^ k))
    {L₁ L₂ L₃ L₄ : Matrix (Fin p) (Fin p) K⟦X⟧}
    {û₁ û₂ û₃ û₄ : K⟦X⟧} {a₁ a₂ a₃ a₄ : K}
    (hs₁ : IsCycSignal L₁ H û₁) (hs₂ : IsCycSignal L₂ H û₂)
    (hs₃ : IsCycSignal L₃ H û₃) (hs₄ : IsCycSignal L₄ H û₄)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (ha₄ : a₄ ≠ 0)
    (hu₁ : constantCoeff (û₁) ≠ 0) (hu₂ : constantCoeff (û₂) ≠ 0)
    (hu₃ : constantCoeff (û₃) ≠ 0) (hu₄ : constantCoeff (û₄) ≠ 0)
    (hW : ∀ n, n < 2 * p → coeff n (H * ((C a₁ * û₁) * (C a₂ * û₂))) =
      coeff n (H * ((C a₃ * û₃) * (C a₄ * û₄))))
    {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n < 2 * p) :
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
  have hc : ∀ k, 1 ≤ k → ∀ n, n < 2 * p → coeff n (cycApply Dm (X ^ k)) = coeff n (C (c k)) := by
    intro k hk n hn
    rw [hDmeq]
    exact cyc_period_sum_defect hp (Dk k) hH (hDk k hk) hs₁ hs₂ hs₃ hs₄ ha₁ ha₂ ha₃ ha₄
      hu₁ hu₂ hu₃ hu₄ hW hn
  have hz := defect_const_eq_zero_mod hp Dm c hc k hk
  rw [← hDmeq, hc k hk n hn, hz]
  simp

end SkewRestorationClock.Domino
