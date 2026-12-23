-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualMain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualMain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs5DualMain.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs5DualCore

/-!
# `ph:structured-dual` on profiles

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:structured-dual` (`app:endpoints`).

For a profile `P` with antitransposed profile `P†` (the coframes of `P†` being the images under
`𝓘` of the numerators of `P`), at a width `0 < w < S` satisfying the two open mate implications,
`𝒢_Q(P†) = (-1)^{w+1} ι(𝒢_Q(P))` with `Q = S - w` (`globalScalar_dual`).  The proof expands the
global scalar as `[z^{S+Q}] H C R` in the raw normalization, replaces the coframes of `P†` by `𝓘`
of the parts of `H R`, `H C` below `S`, and uses the mate implications to kill the two tail sums.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Endpoints Matrix

theorem Hs_eq_lambdaSeries : Hs = lambdaSeries := (lambdaSeries_eq).symm

theorem Hhat_mul_Hs : invol lambdaInvol Hs * Hs = 1 := by
  rw [Hs_eq_lambdaSeries]; exact invol_lambdaSeries_mul

theorem coeff_tailPart_lt {N j : ℕ} (f : PowerSeries FL) (h : j < N) :
    PowerSeries.coeff j (tailPart N f) = 0 := by
  simp [tailPart, h]

theorem coeff_tailPart_ge {N j : ℕ} (f : PowerSeries FL) (h : N ≤ j) :
    PowerSeries.coeff j (tailPart N f) = PowerSeries.coeff j f := by
  simp [tailPart, not_lt.mpr h]

section Rho

variable {n n' : ℕ} (P : Profile n) (P' : Profile n')

theorem coeff_RR_ge {m : ℕ} (hm : ∀ l, (P.zeta l).toNat < m) :
    PowerSeries.coeff m (RR P : PowerSeries FL) = 0 := by
  have := coeff_polySum_mul (fun l => phi (rawR P l)) (fun l => (P.zeta l).toNat) 1 m
  rw [mul_one] at this
  unfold RR
  rw [this]
  refine Finset.sum_eq_zero fun l _ => ?_
  have : ¬ (m - (P.zeta l).toNat = 0) := by have := hm l; omega
  simp [PowerSeries.coeff_one, this]

/-- The constant `ρ = κ† / ι(κ)` is `(-1)^{S+1}`. -/
theorem rho_eq
    (hRR : (rightCoframe fracLetters P' : PowerSeries FL) =
      invol lambdaInvol (numeratorOfProfile fracLetters P : PowerSeries FL))
    (hS : P'.xi 0 = P.xi 0) (hsch : P'.schur = schurInvolution P.schur) :
    kap P' * (lambdaInvol (kap P))⁻¹ = (-1) ^ ((P.xi 0).toNat + 1) := by
  set N := (P.xi 0).toNat with hN
  set ρ := kap P' * (lambdaInvol (kap P))⁻¹ with hρ
  have E1 := RR_transport P P' hRR
  rw [← hρ] at E1
  have hN' : (P'.xi 0).toNat = N := by rw [hS]
  -- the top coefficient of `H R†`
  have h1 : PowerSeries.coeff N ((RR P' : PowerSeries FL) * Hs) = phi P'.schur := by
    rw [← hN']; exact coeff_UR_top P'
  have hHH : invol lambdaInvol (invol lambdaInvol Hs) = Hs := invol_invol Hs
  set Hh := invol lambdaInvol Hs with hHh
  have h2 : PowerSeries.coeff N ((RR P' : PowerSeries FL) * Hs) =
      ρ * ((-1) ^ N * lambdaInvol (PowerSeries.coeff N
        (lowPart N ((RR P : PowerSeries FL) * Hs) * Hh))) := by
    have eq : (PowerSeries.C ρ * invol lambdaInvol (lowPart (P.xi 0).toNat
        ((RR P : PowerSeries FL) * Hs))) * Hs =
        PowerSeries.C ρ * invol lambdaInvol (lowPart N ((RR P : PowerSeries FL) * Hs) * Hh) := by
      rw [map_mul (invol lambdaInvol), hHH]; ring
    rw [E1, eq, PowerSeries.coeff_C_mul, coeff_invol]
  -- the coefficient of `N_R Ĥ`
  have hHm : Hh * Hs = 1 := Hhat_mul_Hs
  have h3 : lowPart N ((RR P : PowerSeries FL) * Hs) * Hh =
      (RR P : PowerSeries FL) - tailPart N ((RR P : PowerSeries FL) * Hs) * Hh := by
    have e : lowPart N ((RR P : PowerSeries FL) * Hs) =
        (RR P : PowerSeries FL) * Hs - tailPart N ((RR P : PowerSeries FL) * Hs) :=
      eq_sub_of_add_eq (lowPart_add_tailPart N _)
    rw [e]
    linear_combination (RR P : PowerSeries FL) * hHm
  have h4 : PowerSeries.coeff N (RR P : PowerSeries FL) = 0 := by
    refine coeff_RR_ge P fun l => ?_
    have := zeta_lt_xi_zero P l
    have := dualSeries_zeta_nonneg P l
    omega
  have h5 : PowerSeries.coeff N (tailPart N ((RR P : PowerSeries FL) * Hs) * Hh) =
      phi P.schur := by
    rw [mul_comm, coeff_mul_of_order _ _ N (fun j hj => coeff_tailPart_lt _ hj),
      coeff_tailPart_ge _ le_rfl]
    have : PowerSeries.coeff 0 Hh = 1 := by
      rw [hHh, coeff_invol]
      simp [coeff_Hs, SkewGluing.hh]
    rw [this, one_mul, ← coeff_UR_top P]
  have h6 : PowerSeries.coeff N (lowPart N ((RR P : PowerSeries FL) * Hs) * Hh) =
      - phi P.schur := by
    rw [h3, map_sub, h4, h5, zero_sub]
  rw [h6, h1, hsch, map_neg, ← lambdaInvol_algebraMap] at h2
  have hne : lambdaInvol (phi P.schur) ≠ 0 := by
    intro h
    have := congrArg lambdaInvol h
    rw [lambdaInvol_invol, map_zero] at this
    exact schur_ne_zero P ((IsFractionRing.injective Lambda FL) (by rw [map_zero]; exact this))
  have hs2 : ((-1 : FL) ^ (N + 1)) * ((-1) ^ (N + 1)) = 1 := by rw [← mul_pow]; simp
  have h7 : ρ * (-1) ^ (N + 1) = 1 := by
    have : lambdaInvol (phi P.schur) * (ρ * (-1) ^ (N + 1) - 1) = 0 := by
      rw [pow_succ] at *
      linear_combination -h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hne
    · linear_combination h
  calc ρ = ρ * ((-1) ^ (N + 1) * (-1) ^ (N + 1)) := by rw [hs2, mul_one]
    _ = (ρ * (-1) ^ (N + 1)) * (-1) ^ (N + 1) := by ring
    _ = (-1) ^ (N + 1) := by rw [h7, one_mul]

end Rho

section Main

variable {n n' : ℕ} (P : Profile n) (P' : Profile n')

theorem coeff_RR_mul (f : PowerSeries FL) (m : ℕ) :
    PowerSeries.coeff m ((RR P : PowerSeries FL) * f) =
      ∑ l, phi (rawR P l) * (if (P.zeta l).toNat ≤ m then
        PowerSeries.coeff (m - (P.zeta l).toNat) f else 0) := by
  unfold RR
  exact coeff_polySum_mul _ _ f m

theorem coeff_CC_mul (f : PowerSeries FL) (m : ℕ) :
    PowerSeries.coeff m ((CC P : PowerSeries FL) * f) =
      ∑ k, phi (rawC P k) * (if (P.xi 0 - P.xi k).toNat ≤ m then
        PowerSeries.coeff (m - (P.xi 0 - P.xi k).toNat) f else 0) := by
  unfold CC
  exact coeff_polySum_mul _ _ f m

theorem phi_G_eq_RR_CC {w : ℕ} (hwS : (w : ℤ) < P.xi 0) :
    phi (globalScalar P (P.xi 0 - w)) =
      PowerSeries.coeff (P.xi 0 + (P.xi 0 - w)).toNat
        ((RR P : PowerSeries FL) * ((CC P : PowerSeries FL) * Hs)) := by
  rw [phi_globalScalar_left P (by omega), coeff_RR_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 := zeta_lt_xi_zero P l
  have h2 := dualSeries_zeta_nonneg P l
  rw [ite_eq_left (by omega)]
  congr 3
  omega

theorem phi_G_eq_CC_RR {w : ℕ} (hwS : (w : ℤ) < P.xi 0) :
    phi (globalScalar P (P.xi 0 - w)) =
      PowerSeries.coeff (P.xi 0 + (P.xi 0 - w)).toNat
        ((CC P : PowerSeries FL) * ((RR P : PowerSeries FL) * Hs)) := by
  rw [phi_globalScalar_right P (by omega), coeff_CC_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := xi_le_xi_zero P k
  have h2 := xi_pos P k
  rw [ite_eq_left (by omega)]
  congr 3
  omega

/-- **`ph:structured-dual` on profiles, positive width.**  Let `P†` be a profile of the same span
whose right coframes (of `P†` and of its rotation) are the images under `𝓘` of the numerators of
`P` (of its rotation), with `s_{P†} = ι(s_P)`.  If the open mate implications hold at the width
`0 < w < S`, then `𝒢_Q(P†) = (-1)^{w+1} ι(𝒢_Q(P))` for `Q = S - w`. -/
theorem globalScalar_dual (w : ℕ) (hw0 : 0 < w) (hwS : (w : ℤ) < P.xi 0)
    (hS : P'.xi 0 = P.xi 0) (hsch : P'.schur = schurInvolution P.schur)
    (hRR : (rightCoframe fracLetters P' : PowerSeries FL) =
      invol lambdaInvol (numeratorOfProfile fracLetters P : PowerSeries FL))
    (hRRrot : (rightCoframe fracLetters P'.rotate : PowerSeries FL) =
      invol lambdaInvol (numeratorOfProfile fracLetters P.rotate : PowerSeries FL))
    (hX : ∀ k, 0 < P.xi k → P.xi k < w → ∃ k', P.xi k' = (P.xi 0 - w) + P.xi k)
    (hY : ∀ l, P.xi 0 - w < P.zeta l → ∃ l', P.zeta l' = P.zeta l - (P.xi 0 - w)) :
    globalScalar P' (P.xi 0 - w) = (-1) ^ (w + 1) * schurInvolution (globalScalar P (P.xi 0 - w)) := by
  classical
  set S := P.xi 0 with hSdef
  set N := S.toNat with hNdef
  set m := (S + (S - w)).toNat with hmdef
  have hSpos := xi_pos P 0
  have hm : m = 2 * N - w := by omega
  have hmN : m < N + N := by omega
  have hNm : N ≤ m := by omega
  set a : PowerSeries FL := (RR P : PowerSeries FL) * Hs with ha
  set b : PowerSeries FL := (CC P : PowerSeries FL) * Hs with hb
  set Tr := tailPart N a with hTr
  set Tl := tailPart N b with hTl
  set Hh := invol lambdaInvol Hs with hHh
  have hHm : Hh * Hs = 1 := Hhat_mul_Hs
  have hHH : invol lambdaInvol Hh = Hs := invol_invol Hs
  -- the two transported raw vectors
  have E1 := RR_transport P P' hRR
  have E2 := RR_transport P.rotate P'.rotate hRRrot
  have hxr : P.rotate.xi 0 = P.xi 0 := by
    rw [Profile.xi_rotate, Fin.rev_zero, P.zeta_last]; simp
  rw [RR_rotate, RR_rotate, kap_rotate, kap_rotate, hxr] at E2
  have hρ := rho_eq P P' hRR hS hsch
  have hρρ : (kap P' * (lambdaInvol (kap P))⁻¹) * (kap P' * (lambdaInvol (kap P))⁻¹) = 1 := by
    rw [hρ, ← mul_pow]; simp
  -- the tails
  have hTr0 : ∀ j < N, PowerSeries.coeff j Tr = 0 := fun j hj => coeff_tailPart_lt _ hj
  have hTl0 : ∀ j < N, PowerSeries.coeff j Tl = 0 := fun j hj => coeff_tailPart_lt _ hj
  have hRT : ∀ l, PowerSeries.coeff (m - (P.zeta l).toNat) Tl =
      PowerSeries.coeff (m - (P.zeta l).toNat) b := fun l => by
    have h1 := zeta_lt_xi_zero P l
    have h2 := dualSeries_zeta_nonneg P l
    by_cases hj : N ≤ m - (P.zeta l).toNat
    · exact coeff_tailPart_ge _ hj
    · rw [coeff_tailPart_lt _ (by omega)]
      have hQl : P.xi 0 - w < P.zeta l := by omega
      obtain ⟨l', hl'⟩ := hY l hQl
      have hne : l' ≠ Fin.last n := by
        intro h; rw [h, P.zeta_last] at hl'; omega
      have := coeff_UL_ne P hne
      have e : (P.xi 0 - P.zeta l').toNat = m - (P.zeta l).toNat := by omega
      rw [e] at this
      exact this.symm
  have hCT : ∀ k, PowerSeries.coeff (m - (P.xi 0 - P.xi k).toNat) Tr =
      PowerSeries.coeff (m - (P.xi 0 - P.xi k).toNat) a := fun k => by
    have h1 := xi_le_xi_zero P k
    have h2 := xi_pos P k
    by_cases hj : N ≤ m - (P.xi 0 - P.xi k).toNat
    · exact coeff_tailPart_ge _ hj
    · rw [coeff_tailPart_lt _ (by omega)]
      obtain ⟨k', hk'⟩ := hX k h2 (by omega)
      have hne : k' ≠ 0 := by
        intro h; rw [h] at hk'; omega
      have := coeff_UR_ne P hne
      have e : (P.xi k').toNat = m - (P.xi 0 - P.xi k).toNat := by omega
      rw [e] at this
      exact this.symm
  have cRT : PowerSeries.coeff m ((RR P : PowerSeries FL) * Tl) =
      phi (globalScalar P (S - w)) := by
    rw [phi_G_eq_RR_CC P hwS, coeff_RR_mul, coeff_RR_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    split_ifs
    · exact hRT l
    · rfl
  have cCT : PowerSeries.coeff m ((CC P : PowerSeries FL) * Tr) =
      phi (globalScalar P (S - w)) := by
    rw [phi_G_eq_CC_RR P hwS, coeff_CC_mul, coeff_CC_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    split_ifs
    · exact hCT k
    · rfl
  have cTT : PowerSeries.coeff m (Tr * Tl * Hh) = 0 := by
    have hd : (PowerSeries.X : PowerSeries FL) ^ (N + N) ∣ Tr * Tl * Hh := by
      refine Dvd.dvd.mul_right ?_ _
      rw [pow_add]
      exact mul_dvd_mul (PowerSeries.X_pow_dvd_iff.mpr hTr0) (PowerSeries.X_pow_dvd_iff.mpr hTl0)
    exact PowerSeries.X_pow_dvd_iff.mp hd m hmN
  have hexp : (a - Tr) * (b - Tl) * Hh = (RR P : PowerSeries FL) * ((CC P : PowerSeries FL) * Hs)
      - (RR P : PowerSeries FL) * Tl - (CC P : PowerSeries FL) * Tr + Tr * Tl * Hh := by
    simp only [ha, hb]
    linear_combination ((RR P : PowerSeries FL) * ((CC P : PowerSeries FL) * Hs)
      - (RR P : PowerSeries FL) * Tl - (CC P : PowerSeries FL) * Tr) * hHm
  have hcoef : PowerSeries.coeff m ((a - Tr) * (b - Tl) * Hh) = - phi (globalScalar P (S - w)) := by
    rw [hexp, map_add, map_sub, map_sub, ← phi_G_eq_RR_CC P hwS, cRT, cCT, cTT]
    ring
  -- the transported scalar
  have hNR : lowPart N a = a - Tr := eq_sub_of_add_eq (lowPart_add_tailPart N a)
  have hNL : lowPart N b = b - Tl := eq_sub_of_add_eq (lowPart_add_tailPart N b)
  have hP' := phi_G_eq_RR_CC P' (w := w) (by rw [hS]; exact hwS)
  rw [hS] at hP'
  have hprod : (RR P' : PowerSeries FL) * ((CC P' : PowerSeries FL) * Hs) =
      invol lambdaInvol ((a - Tr) * (b - Tl) * Hh) := by
    rw [E1, E2, hNR, hNL, map_mul (invol lambdaInvol), map_mul (invol lambdaInvol), hHH]
    set ρ := kap P' * (lambdaInvol (kap P))⁻¹ with hρdef
    have hCC : (PowerSeries.C ρ : PowerSeries FL) * PowerSeries.C ρ = 1 := by
      rw [← map_mul, hρρ, map_one]
    linear_combination (invol lambdaInvol (a - Tr) * invol lambdaInvol (b - Tl) * Hs) * hCC
  have hfin : phi (globalScalar P' (S - w)) = (-1) ^ (w + 1) * phi (schurInvolution (globalScalar P (S - w))) := by
    have hlam : phi (schurInvolution (globalScalar P (S - w))) =
        lambdaInvol (phi (globalScalar P (S - w))) := (lambdaInvol_algebraMap _).symm
    rw [hP', hprod, coeff_invol, hcoef, map_neg, hlam]
    obtain ⟨k, hk⟩ : ∃ k, m = w + 2 * k := ⟨N - w, by omega⟩
    rw [← hmdef, hk, pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_succ]
    ring
  have hmap : phi ((-1) ^ (w + 1) * schurInvolution (globalScalar P (S - w))) =
      (-1) ^ (w + 1) * phi (schurInvolution (globalScalar P (S - w))) := by
    simp [phi]
  exact (IsFractionRing.injective Lambda FL) (hfin.trans hmap.symm)

end Main

end SkewRibbonRecognition
