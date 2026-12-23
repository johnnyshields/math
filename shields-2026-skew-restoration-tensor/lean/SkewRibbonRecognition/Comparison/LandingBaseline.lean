-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingBaseline.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingBaseline.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingBaseline.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingCurrent
import SkewRibbonRecognition.Comparison.LandingCurrents
import SkewRibbonRecognition.Comparison.LandingWaves
import SkewRibbonRecognition.Comparison.LandingBaselineCore
import SkewRibbonRecognition.Comparison.LandingBaselineEval

/-!
# The whole baseline at a landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-baseline`.

On the whole chart `(landingBaseP, landingBaseG)` of an ordinary landing, with every returned
coefficient `R_ℓ` present, the keyed effective current at the point `ε = 1`
(`keyed_field_current` with the evaluation `evalOne`) is the full no-wave comparison
`∑_{j,k} ΔA(j, k) (W K_Q U)_{j,k} = 0`, and each compression entry is minus the returned
coefficients read against the row record `T = L_β` (`actualCompress_returned`):
`landing_full_baseline`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}


section Wrapper

variable {K : Type*} [Field K] [CharZero K] {k' : ℕ}

/-- `keyed_field_current` for two coarse profiles of possibly different recorded length: equal
Schur functions force equal length. -/
theorem keyed_field_current_two {n n' nE nU : ℕ} (H G P : K⟦X⟧) (hP : G * H = P)
    (h0 : PowerSeries.coeff 0 H ≠ 0) (ψ : GradedRing →+* K) (V : Profile n) (V' : Profile n')
    (hs : V.schur = V'.schur) (PE : Profile nE) (PU : Profile nU) (Q : ℕ)
    (hT : raisedTrace PE Q = raisedTrace PU Q) (hsEU : PE.schur = PU.schur)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hst : s < r)
    (xN yN : Fin (n + 1) → ℕ) (xN' yN' : Fin (n' + 1) → ℕ) (hxN : ∀ i, (xN i : ℤ) = V.xi i)
    (hyN : ∀ l, (yN l : ℤ) = V.zeta l) (hxN' : ∀ i, (xN' i : ℤ) = V'.xi i)
    (hyN' : ∀ l, (yN' l : ℤ) = V'.zeta l) (hxM : ∀ i, xN i ≤ M) (hxM' : ∀ i, xN' i ≤ M)
    (eR eC : Fin (nE + 1) ≃ Fin (n + 1) ⊕ FixIdx M v B₀)
    (hER : ∀ i, ((Sum.elim (fun i => xN i * r + s) (fun p : FixIdx M v B₀ =>
      p.1.1.val * r + B₀ p.1.2) (eR i) : ℕ) : ℤ) = PE.xi i)
    (hEC : ∀ j, ((Sum.elim (fun l => yN l * r + t) (fun q : FixIdx M v B₀ =>
      q.1.1.val * r + C₀ q.1.2) (eC j) : ℕ) : ℤ) = PE.zeta j)
    (eR' eC' : Fin (nU + 1) ≃ Fin (n' + 1) ⊕ FixIdx M v B₀)
    (hER' : ∀ i, ((Sum.elim (fun i => xN' i * r + s) (fun p : FixIdx M v B₀ =>
      p.1.1.val * r + B₀ p.1.2) (eR' i) : ℕ) : ℤ) = PU.xi i)
    (hEC' : ∀ j, ((Sum.elim (fun l => yN' l * r + t) (fun q : FixIdx M v B₀ =>
      q.1.1.val * r + C₀ q.1.2) (eC' j) : ℕ) : ℤ) = PU.zeta j)
    (hinj : Function.Injective (colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hinj' : Function.Injective (colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (yN k₀ * r) (yN k * r + t) = if k = k₀ then 1 else 0)
    (hcoarse' : ∀ k₀ k, shiftCoeff G (yN' k₀ * r) (yN' k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ k₀ m', PowerSeries.coeff m' G ≠ 0 → ∃ z, colVal (fun l => yN l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN k₀ * r + m')
    (hY' : ∀ k₀ m', PowerSeries.coeff m' G ≠ 0 → ∃ z, colVal (fun l => yN' l * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = yN' k₀ * r + m')
    (hfix : ∀ k₀ (p : FixIdx M v B₀), yN k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      PowerSeries.coeff (p.1.1.val * r + B₀ p.1.2 - yN k₀ * r) P = 0)
    (hfix' : ∀ k₀ (p : FixIdx M v B₀), yN' k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      PowerSeries.coeff (p.1.1.val * r + B₀ p.1.2 - yN' k₀ * r) P = 0)
    (hlet : ∀ x y : ℕ, y ≤ x → x ≤ M →
      PowerSeries.coeff ((x - y) * r + s) P = ψ (coherentLetter ((x : ℤ) - y)))
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (hS : ψ (coherentMatrix V).det ≠ 0)
    {m : Type*} [Fintype m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hky : Function.Injective ky) (hjxV : ∀ i, ∃ j, jx j = xN i)
    (hkyV : ∀ l, ∃ k, ky k = yN l) (hjxV' : ∀ i, ∃ j, jx j = xN' i)
    (hkyV' : ∀ l, ∃ k, ky k = yN' l) :
    ∑ j, ∑ k, ψ (absAdj V (jx j) (ky k) - absAdj V' (jx j) (ky k)) *
      actualCompress H M r v s t B₀ C₀ jx ky Q j k = 0 := by
  obtain rfl := rows_eq_of_schur_eq hs
  exact keyed_field_current H G P hP h0 ψ V V' hs PE PU Q hT hsEU M r v s t B₀ C₀ hst xN yN xN' yN'
    hxN hyN hxN' hyN' hxM hxM' eR eC hER hEC eR' eC' hER' hEC' hinj hinj' hcoarse hcoarse' hY hY'
    hfix hfix' hlet hD hS jx ky hjx hky hjxV hkyV hjxV' hkyV'

end Wrapper

section Whole

local notation "F" => CoordField (LandingCoords L)

set_option maxHeartbeats 1000000 in
-- one declaration carries the keyed current, the unit transfers and the support bookkeeping
open Polynomial in
/-- **`ph:ordinary-baseline` at an ordinary landing.**  With the first factors `V`, `V'` of equal
span `M` and equal whole functions, the full no-wave comparison of the whole chart, the returned
coefficients present at `ε = 1`:
`∑_{j,k} ΔA(j, k) (-∑_{ℓ = 1}^{M} R_ℓ T_{j + M + τ - k - ℓ}) = 0`, where `ΔA` is the keyed
difference of the absolute adjugates of the coherent coarse factors evaluated at
`ρ = R_0 = P'_s`, `x_ℓ = R_ℓ`, `T = L_β` is the row record of the whole alphabet at the native row `β = s - δ + τ r`, and the terms
are those with `0 ≤ k + ℓ - M - τ ≤ j`. -/
theorem landing_full_baseline (o : OriginalMark L) (hcurE : CurrentEq L) (hc : L.μ.case = .a)
    {s t : ℕ} (hph : L.μ.HasPhases s t) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hBinj : Function.Injective B₀)
    (hCinj : Function.Injective C₀)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E r ↔ ∃ b, B₀ b = x)
    (hCset : ∀ y, y ∈ (FoldSupplied.nativeColSet L.μ.E r).erase t ↔ ∃ c, C₀ c = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hδ : 0 < L.δ) (Q : ℕ) (hQ : (Q : ℤ) = L.Q)
    (β τ : ℕ) (hβ : β < r) (hQβ : Q + β = (L.M + τ) * r + s) (hsβ : s ≠ β)
    {m : Type*} [Fintype m] (jx ky : m → ℕ) (hjx : Function.Injective jx)
    (hjx1 : ∀ j, 1 ≤ jx j) (hjxM : ∀ j, jx j ≤ L.M) (hky : Function.Injective ky)
    (hkyM : ∀ k, ky k + 1 ≤ L.M) (hjxV : ∀ x ∈ betaX L.V, ∃ j, (jx j : ℤ) = x)
    (hkyV : ∀ y ∈ betaY L.V, ∃ k, (ky k : ℤ) = y) (hjxV' : ∀ x ∈ betaX L.V', ∃ j, (jx j : ℤ) = x)
    (hkyV' : ∀ y ∈ betaY L.V', ∃ k, (ky k : ℤ) = y) :
    ∑ j, ∑ k, evalOne (landingEv L s) (absAdj (cellProfile L.V).2 (jx j) (ky k) -
        absAdj (cellProfile L.V').2 (jx j) (ky k)) *
      (-∑ ℓ ∈ Finset.Icc 1 L.M, landingR L ℓ *
        (if L.M + τ ≤ ℓ + ky k ∧ ℓ + ky k - (L.M + τ) ≤ jx j then
          PowerSeries.coeff (jx j - (ℓ + ky k - (L.M + τ)))
            (rowRecordAt (landingBaseAlphabet L s t) r s (fun b => (B₀ b : ℤ))
              (fun c => (C₀ c : ℤ)) (β : ℤ)) else 0)) = 0 := by
  classical
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  have hph' := hph
  obtain ⟨hs1, hsv, ht0, htv⟩ := hasPhases_bounds hph
  have hr1 := (period_span L.legal).1
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hN := span_landing (L := L)
  have hvr : v < r := by omega
  have hsvn : s ≤ v := by omega
  have htvn : t ≤ v := by omega
  have hr0 : 0 < r := by omega
  have hE : IsConnectedSkew L.μ.E := L.legal.1.1
  have hrspan : (r : ℤ) ≤ span L.μ.E := by omega
  have hV := L.connV
  have hV' := L.connV'
  have hM' : span L.V' = L.M := L.span_eq.symm
  obtain ⟨hB, hC, hCt, hsB, hBX, hBX1, hCY, hCY1, hrt⟩ :=
    ordinary_flags_of_lists L.legal hph' hc hr hv B₀ C₀ hρ hκ
  have hsX : ((s : ℕ) : ℤ) ∉ betaX L.μ.E := ordinary_s_not_mem_betaX L.legal hph' hc
  have hrsX : ((r + s : ℕ) : ℤ) ∈ betaX L.μ.E := by
    push_cast; rw [hr]; exact ordinary_rs_mem_betaX L.legal hph' hc
  -- the sources
  obtain ⟨hinj, eR, eC, hER, hEC⟩ := ordinary_source_listing hc hph hr hv B₀ C₀ hBinj hCinj
    hBset hCset hlo hV rfl
  obtain ⟨hinj', eR', eC', hER', hEC'⟩ := ordinary_source_listing hc hph hr hv B₀ C₀ hBinj
    hCinj hBset hCset hlo hV' hM'
  set V := (cellProfile L.V).2
  set V' := (cellProfile L.V').2
  have hs : V.schur = V'.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew hV, cellSchur_of_isConnectedSkew hV'] at this
  have hsEU : (cellProfile L.E).2.schur = (cellProfile L.U).2.schur := by
    have := cellSchur_compose_eq L.legal hV hV' L.schur_eq
    rwa [cellSchur_of_isConnectedSkew (L.legal.isConnectedSkew_compose hV),
      cellSchur_of_isConnectedSkew (L.legal.isConnectedSkew_compose hV')] at this
  have hT : raisedTrace (cellProfile L.E).2 Q = raisedTrace (cellProfile L.U).2 Q := by
    have := hcurE
    unfold CurrentEq diagramRaisedTrace at this
    rwa [← hQ] at this
  -- the whole chart
  set Pn : (F)[X] := landingNeutralP L with hPn
  set P : (F)[X] := landingBaseP L s with hPdef
  set G : (F)[X] := landingBaseG L s t with hGdef
  set Ginv := landingBaseGinv (L := L) s t with hGinvdef
  set rs : (F)[X] := returnedShift L.M r s (landingR L) with hrsdef
  have hrtoNat : L.μ.period.toNat = r := by omega
  have hPeq : P = Pn + rs := by
    have := landingBaseP_eq_neutral L s hmix
    rwa [hrtoNat] at this
  have hGi : Ginv * (G : F⟦X⟧) = 1 := landingBaseGinv_mul (L := L) s t
  set H : F⟦X⟧ := (P : F⟦X⟧) * Ginv with hHdef
  have hGP : (G : F⟦X⟧) * H = (P : F⟦X⟧) := by
    rw [hHdef, mul_left_comm, mul_comm (G : F⟦X⟧), hGi, mul_one]
  have hPeq' : (P : F⟦X⟧) = (Pn : F⟦X⟧) + (rs : F⟦X⟧) := by rw [hPeq, Polynomial.coe_add]
  have hPc : ∀ n, PowerSeries.coeff n (P : F⟦X⟧) =
      (landingNeutralP L).coeff n + (returnedShift L.M r s (landingR L)).coeff n := fun n => by
    rw [hPeq', map_add, Polynomial.coeff_coe, Polynomial.coeff_coe]
  -- the fixed units
  obtain ⟨hDu₀, hD₀⟩ := ordinary_fixed_units hc hph s L.M r v hr hv B₀ C₀ hBinj hCinj hρ hκ hlo
  set Hn : F⟦X⟧ := (Pn : F⟦X⟧) * Ginv with hHndef
  have hHH : ∀ n, n < r → PowerSeries.coeff n H = PowerSeries.coeff n Hn := fun n hn => by
    have : H = Hn + (rs : F⟦X⟧) * Ginv := by rw [hHdef, hHndef, hPeq', add_mul]
    rw [this, map_add, coeff_mul_lt_of_coeff_lt (rs : F⟦X⟧) Ginv (N := s + r) (n := n)
      (fun i hi => by rw [hrsdef]; exact coeff_returnedShift_lt L.M r s _ hi) (by omega), add_zero]
  have hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det := fixedBlock_isUnit_congr H Hn r B₀ C₀ hB hHH hDu₀
  have hD : IsUnit (actualFixed H L.M r v B₀ C₀).det := by
    rw [actualFixed_det_congr H Hn L.M r v B₀ C₀ hB hHH]; exact hD₀
  -- the neutral facts at an arbitrary candidate list
  have hQM : (Q : ℤ) = L.M * r + L.δ := by
    have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
      MarkedInner.span_compose L.connV L.legal
    have : L.Q = (span L.E : ℤ) - L.w := rfl
    have hMM : (L.M : ℤ) = span L.V := rfl
    have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
    rw [hQ, this, hN', hMM.symm, hδ, hr]; ring
  have hfixP : ∀ (y : ℕ) (q : FixIdx L.M v B₀), y * r ≤ q.1.1.val * r + B₀ q.1.2 →
      PowerSeries.coeff (q.1.1.val * r + B₀ q.1.2 - y * r) (P : F⟦X⟧) = 0 := by
    intro y q hq
    have hb := hB q.1.2
    have hge : y ≤ q.1.1.val := by
      by_contra hh
      have : (q.1.1.val + 1) * r ≤ y * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul] at this; omega
    obtain ⟨d, hd⟩ : ∃ d, q.1.1.val = y + d := ⟨q.1.1.val - y, by omega⟩
    have he : q.1.1.val * r + B₀ q.1.2 - y * r = d * r + B₀ q.1.2 := by
      rw [hd, add_mul]; omega
    rw [hPc, neutral_hnull r v L.M hr hv hvr B₀ hB hBX hBX1 (fun _ : Unit => y) () q hq, he,
      coeff_returnedShift_block L hr0 (by omega) L.M d _ hb (hsB _), add_zero]
  have hletd : ∀ d : ℕ, d ≤ L.M →
      PowerSeries.coeff (d * r + s) (P : F⟦X⟧) =
        evalOne (landingEv L s) (coherentLetter (d : ℤ)) := by
    intro d hdM
    rw [hPc]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [zero_mul, zero_add, coeff_landingNeutralP_low L (by omega) hsX,
        coeff_returnedShift_of_not L.M r s _ fun j hj h => by
          have := (Finset.mem_Icc.mp hj).1
          have : 0 < j * r := Nat.mul_pos (by omega) hr0
          omega]
      simp only [Nat.cast_zero, coherentLetter, lt_self_iff_false, dite_false, dite_true,
        evalOne_C, landingEv_rho, add_zero]
    · have hP0 : (landingNeutralP L).coeff (d * r + s) = 0 := by
        refine coeff_landingNeutralP_eq_zero _ ?_ (by omega) (by omega)
        rcases Nat.lt_or_ge d 2 with h2 | h2
        · left
          rw [show d = 1 by omega, one_mul]
          exact hrsX
        · right
          have : 2 * r ≤ d * r := Nat.mul_le_mul_right r h2
          have : ((2 * r : ℕ) : ℤ) ≤ ((d * r : ℕ) : ℤ) := by exact_mod_cast this
          push_cast at this ⊢
          omega
      rw [hP0, show d * r + s = s + d * r by ring,
        coeff_returnedShift_at L.M r s _ hr0 (Finset.mem_Icc.mpr ⟨hd, hdM⟩), zero_add]
      have hd0 : ¬ ((d : ℤ) < 0) := by omega
      have hd1 : ¬ ((d : ℤ) = 0) := by omega
      simp only [coherentLetter, hd0, hd1, dite_false, map_mul, evalOne_X, evalOne_C, one_mul]
      exact (landingEv_x L s ⟨d, hd⟩).symm
  have hlet : ∀ x y : ℕ, y ≤ x → x ≤ L.M → PowerSeries.coeff ((x - y) * r + s) (P : F⟦X⟧) =
      evalOne (landingEv L s) (coherentLetter ((x : ℤ) - y)) := by
    intro x y hyx hxM
    have := hletd (x - y) (by omega)
    rw [show (((x - y : ℕ)) : ℤ) = (x : ℤ) - y by omega] at this
    exact this
  have hcoarseV : ∀ (D : Diagram), IsConnectedSkew D → ∀ k₀ k,
      shiftCoeff (G : F⟦X⟧) (natZeta (cellProfile D).2 k₀ * r) (natZeta (cellProfile D).2 k * r + t)
        = if k = k₀ then 1 else 0 := fun D _ k₀ k =>
    neutral_hcoarse s t r v hmix hr hv hvr htvn hrt _ (natZeta_injective _) k₀ k
  have hYV : ∀ D : Diagram, IsConnectedSkew D → span D = L.M → ∀ k₀ m',
      PowerSeries.coeff m' (G : F⟦X⟧) ≠ 0 →
      ∃ z, colVal (fun l => natZeta (cellProfile D).2 l * r + t)
        (fun q : FixIdx L.M v B₀ => q.1.1.val * r + C₀ q.1.2) z
          = natZeta (cellProfile D).2 k₀ * r + m' := fun D hD hDM k₀ m' h =>
    neutral_hY s t r v L.M hmix hr hv hvr B₀ C₀ hlo hCY hCY1 _
      (fun l => hDM ▸ natZeta_lt hD l) k₀ m' (by rwa [Polynomial.coeff_coe] at h)
  have hS : evalOne (landingEv L s) (coherentMatrix V).det ≠ 0 :=
    evalOne_det_ne_zero (landingEv L s) (landingEv_injective L s) V
  have h0 : PowerSeries.coeff 0 H ≠ 0 := by
    intro h
    have hG := congrArg PowerSeries.constantCoeff hGi
    rw [map_mul, map_one] at hG
    have hrs0 : (returnedShift L.M r s (landingR L)).coeff 0 = 0 := by
      have := coeff_returnedShift_lt L.M r s (landingR L) (n := 0) (by omega)
      rwa [Polynomial.coeff_coe] at this
    have hP0 : PowerSeries.constantCoeff (P : F⟦X⟧) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hPc,
        coeff_landingNeutralP_low L (s := 0) (by omega)
          (fun h0 => by have := ((mem_betaX_iff_Xw hE 0).mp (by exact_mod_cast h0)).1; omega),
        hrs0, add_zero]
      exact landingX_ne_zero _
    have h1 : PowerSeries.coeff 0 H =
        PowerSeries.constantCoeff (P : F⟦X⟧) * PowerSeries.constantCoeff Ginv := by
      rw [hHdef, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    rw [h1] at h
    rcases mul_eq_zero.mp h with h2 | h2
    · exact hP0 h2
    · rw [h2, zero_mul] at hG; exact absurd hG zero_ne_one
  have hK := keyed_field_current_two H (G : F⟦X⟧) (P : F⟦X⟧) hGP h0 (evalOne (landingEv L s)) V V'
    hs
    (cellProfile L.E).2 (cellProfile L.U).2 Q hT hsEU L.M r v s t B₀ C₀ (by omega)
    (natXi V) (natZeta V) (natXi V') (natZeta V') (natXi_eq V) (natZeta_eq V) (natXi_eq V')
    (natZeta_eq V') (natXi_le hV) (fun i => hM' ▸ natXi_le hV' i) eR eC hER hEC eR' eC' hER' hEC'
    hinj hinj' (hcoarseV L.V hV) (hcoarseV L.V' hV') (hYV L.V hV rfl) (hYV L.V' hV' hM')
    (fun k₀ q hq => hfixP _ q hq) (fun k₀ q hq => hfixP _ q hq) hlet hD hS jx ky hjx hky
    (fun i => by
      obtain ⟨j, hj⟩ := hjxV _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq V i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hkyV _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq V l).symm⟩)
    (fun i => by
      obtain ⟨j, hj⟩ := hjxV' _ (Endpoints.mem_betaX_iff.mpr ⟨i, rfl⟩)
      exact ⟨j, by exact_mod_cast hj.trans (natXi_eq V' i).symm⟩)
    (fun l => by
      obtain ⟨k, hk⟩ := hkyV' _ (Endpoints.mem_betaY_iff.mpr ⟨l, rfl⟩)
      exact ⟨k, by exact_mod_cast hk.trans (natZeta_eq V' l).symm⟩)
  have hal : landingBaseAlphabet L s t = alphabet H := landingBaseAlphabet_eq L s t
  have hvN : L.μ.width < span L.μ.E := by omega
  rw [hal]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_) hK
  congr 1
  symm
  refine actualCompress_returned H (G : F⟦X⟧) (Pn : F⟦X⟧) (landingR L) L.M r v s t B₀ C₀ hr0 hB hC
    hsvn hvr hlo hBinj (by rw [← hPeq']; exact hGP) hDu hD jx ky hjxM hkyM Q β τ hβ hQβ hsβ
    (colVal_injective L.M r v t B₀ C₀ hC (by omega) hCt hCinj ky hky) k
    (fun k₁ => neutral_hcoarse s t r v hmix hr hv hvr htvn hrt ky hky k k₁)
    (fun n' hn => neutral_hY s t r v L.M hmix hr hv hvr B₀ C₀ hlo hCY hCY1 ky hkyM k n'
      (by rwa [Polynomial.coeff_coe] at hn))
    (fun q hq => by rw [← hPeq']; exact hfixP _ q hq)
    (fun j' hq => by
      rw [Polynomial.coeff_coe]
      refine coeff_landingNeutralP_eq_zero _ (Or.inr ?_) (by omega) hvN
      have h1 := hjx1 j'
      have h2 := hkyM k
      have hQ' := hQM
      have hle : ((Q + (jx j' * r + s) - ky k * r : ℕ) : ℤ) =
          (Q : ℤ) + (jx j' * r + s) - ky k * r := by
        push_cast [Nat.cast_sub hq]; ring
      rw [hle, hQ', hN]
      have : ((2 : ℕ) : ℤ) ≤ ((L.M + jx j' - ky k : ℕ) : ℤ) := by
        have : 2 ≤ L.M + jx j' - ky k := by omega
        exact_mod_cast this
      have h3 : ((L.M + jx j' - ky k : ℕ) : ℤ) = L.M + jx j' - ky k := by
        push_cast [Nat.cast_sub (by omega : ky k ≤ L.M + jx j')]; ring
      rw [h3] at this
      have h4 : (0 : ℤ) ≤ r := by positivity
      nlinarith)
    (fun q hq => by
      rw [Polynomial.coeff_coe]
      exact neutral_hneutral r v L.M Q L.δ hQM hr hv hvr B₀
        (landing_hraise L o r v hr hv B₀ hB hBX) ky hkyM k q hq) j

end Whole

end SkewRibbonRecognition.Comparison
