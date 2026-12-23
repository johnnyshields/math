-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosRecordFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosRecordFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosRecordFinal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosAssemble3
import SkewRibbonRecognition.Completion.PosSeed
import SkewRibbonRecognition.Completion.PosLowValues
import SkewRibbonRecognition.Completion.PosRecordProp

/-!
# The record identity of a positive self-reflecting finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width" (`rt:self-global-records`, `rt:self-positive-scalar`): `PosRecordIdentity`.  The
global scalar of each board is `θ² 𝒢_Q = D² Φ_0^{2(m-1)} (seed + relP)` (`pos_scalar_formula`, and for
`s = v` `pos_scalar_formula_sel`) with the weights `c_{ij} = ψ(a_i b_j)`,
`e_i = Φ_0 ψ(s_V) ψ(a_i + b_i)`, a common nonzero factor and a common seed; equal scalars and equal
Schur functions therefore give `relP = 0` for the differences (`pos_relP_delta`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section posFinal

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

/-- The native block determinant is nonzero. -/
theorem pos_D_ne (V : Diagram) :
    (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V) (eCM μ t V) rfl
      (eCM_card hl hc hph hW V)).det ≠ 0 := by
  have hNeq : natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V) =
      jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) := by
    unfold natN
    congr 1
    exact hΛ_eq_Hl
  rw [← hNeq]
  exact nat_det_ne (ordinaryNativeData hl hc hph hW) hΛ (fun _ hn => hΛ_of_neg hn) (span V) rfl
    (eCM_card hl hc hph hW V) (ordinary_B_ne_zero hl hc hph hW) (ordinary_C_ne_zero hl hc hph hW)

/-- The native block determinant depends on `V` only through `span V`. -/
theorem pos_D_congr {V V' : Diagram} (h : span V = span V') :
    (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V) (eCM μ t V) rfl
      (eCM_card hl hc hph hW V)).det =
    (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V') (eCM μ t V') rfl
      (eCM_card hl hc hph hW V')).det := by
  rw [det_jtMat, det_jtMat]
  have h1 : eIM μ V = eIM μ V' := by unfold eIM; rw [h]
  have h2 : eCM μ t V = eCM μ t V' := by unfold eCM; rw [h]
  rw [h1, h2]

end posFinal

set_option maxHeartbeats 6400000 in
-- two instances of the scalar formula and the Schur-function comparison
/-- **The record identity.** -/
theorem posRecordIdentity : PosRecordIdentity := by
  classical
  intro L hRef hW hc hvw hG s t hph Lv hLv g q hrec
  have hl := L.legal
  obtain ⟨hper, hsp⟩ := period_span hl
  have hrn : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hspan3 := L.span_ge
  have hspanE : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
    MarkedInner.span_compose L.connV L.legal
  have hτ : (2 * (L.μ.width : ℤ) - L.w) < L.μ.width := by omega
  have hQV : L.Q = (span L.V : ℤ) * L.μ.period.toNat + (2 * (L.μ.width : ℤ) - L.w) - L.μ.width := by
    unfold LandingData.Q LandingData.S
    rw [hspanE, hrn]; ring
  have hQV' : L.Q = (span L.V' : ℤ) * L.μ.period.toNat + (2 * (L.μ.width : ℤ) - L.w) -
      L.μ.width := by
    rw [hQV, ← L.span_eq]
  -- the nonvanishing of `Φ_0`
  have hq0 : q s.toNat 0 ≠ 0 := by
    obtain ⟨⟨ρ0, hρ0, hq0'⟩, -⟩ := posLowValues L hRef hW hc hph Lv g q hrec
    have htY : t ∈ betaY L.μ.W := by
      rw [pivot_betaY_W hl hc hph hW]; exact Finset.mem_insert_self _ _
    have hBne := (pos_cofactor_ne_zero hl hc hph hW htY).1
    have hAne : cellSchur L.μ.W ≠ 0 := (pos_A_prime hl hc hph hW).ne_zero
    have hBK : algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W s t) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).2 hBne
    have hAK : algebraMap Lambda (FractionRing Lambda) (cellSchur L.μ.W) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).2 hAne
    rw [hq0']
    exact mul_ne_zero (by simpa using hρ0) (div_ne_zero hAK hBK)
  have hLvV : 2 * span L.V + 1 ≤ Lv := hLv
  have hLvV' : 2 * span L.V' + 1 ≤ Lv := by rw [← L.span_eq]; exact hLv
  have hLv2V : span L.V + 2 ≤ Lv := by omega
  have hLv2V' : span L.V' + 2 ≤ Lv := by rw [← L.span_eq]; exact hLv2V
  have hGG : algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (L.μ.compose L.V) L.Q) =
      algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (L.μ.compose L.V') L.Q) :=
    congrArg _ hG
  have hrowsEq : numRows L.V = numRows L.V' :=
    numRows_eq_of_cellSchur_eq L.connV L.connV' L.schur_eq
  have hnn : (cellProfile L.V).1 = (cellProfile L.V').1 := by
    have h1 := card_betaX_succ (V := L.V)
    have h2 := card_betaX_succ (V := L.V')
    rw [card_betaX_eq_numRows L.connV] at h1
    rw [card_betaX_eq_numRows L.connV'] at h2
    omega
  have hD := pos_D_congr hl hc hph hW (V := L.V) (V' := L.V') L.span_eq
  have hD0 := pos_D_ne hl hc hph hW (t := t) L.V
  have hΦ0 := pow_ne_zero (2 * (cellProfile L.V).1) hq0
  rcases (show s < L.μ.width ∨ s = L.μ.width by omega) with hsvlt | hseq
  · obtain ⟨ZN, hZNmem, hZNsupp, hZNrows⟩ := pos_cap_exists hl hc hph hW
    refine ⟨cellSchur L.V, 1, ZN, cellSchur_mem_lowLetters L.connV, (lowLetters _).one_mem,
      by simp, hZNmem, hZNsupp, ?_⟩
    simp only [map_one, div_one]
    set Zp : ℕ → FractionRing Lambda := fun k => algebraMap Lambda (FractionRing Lambda) (ZN k) /
      algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W L.μ.width t) with hZp
    have hZsupp : ∀ k, Zp k ≠ 0 → k ∈ posC0 L.μ t ∧ k < L.μ.width := fun k hk =>
      hZNsupp k (fun h0 => hk (by simp [hZp, h0]))
    obtain ⟨hθ, hF⟩ := pos_scalar_formula hl hc hph hW L.connV hRef hsvlt hLvV hrec hq0 Zp
      hZsupp hZNrows hLv2V hτ L.Q hQV
    obtain ⟨-, hF'⟩ := pos_scalar_formula hl hc hph hW L.connV' hRef hsvlt hLvV' hrec hq0 Zp
      hZsupp hZNrows hLv2V' hτ L.Q hQV'
    set θ := ∑ k ∈ range L.μ.width, Zp k * Hl (fun n : ℕ => hΛK (n : ℤ)) ((L.μ.width : ℤ) - k)
      with hθdef
    have hS0eq : posS0 L.μ.period.toNat (span L.V') L.μ.width Zp (fun n : ℕ => hΛK (n : ℤ)) L.Q
        (eIM L.μ L.V') (eCM L.μ t L.V') =
        posS0 L.μ.period.toNat (span L.V) L.μ.width Zp (fun n : ℕ => hΛK (n : ℤ)) L.Q
        (eIM L.μ L.V) (eCM L.μ t L.V) := by
      have h1 : eIM L.μ L.V' = eIM L.μ L.V := by unfold eIM; rw [L.span_eq]
      have h2 : eCM L.μ t L.V' = eCM L.μ t L.V := by unfold eCM; rw [L.span_eq]
      rw [h1, h2, L.span_eq]
    rw [← hD, ← hnn, ← L.schur_eq, hS0eq] at hF'
    rw [← L.span_eq] at hF'
    have hκ : (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM L.μ L.V) (eCM L.μ t L.V) rfl
        (eCM_card hl hc hph hW L.V)).det ^ 2 * q s.toNat 0 ^ (2 * (cellProfile L.V).1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hD0) hΦ0
    have key := pos_relP_delta (L.μ.period.toNat) L.μ.width t.toNat
      (2 * (L.μ.width : ℤ) - L.w) (posB0 L.μ) (posC0 L.μ t) Zp (span L.V)
      (fun i j => psiOf (chartPhi (posPhi q s.toNat))
        (diagramAdj L.V ((span L.V : ℤ) - i) 0 * diagramAdj L.V (span L.V) j))
      (fun i j => psiOf (chartPhi (posPhi q s.toNat))
        (diagramAdj L.V' ((span L.V : ℤ) - i) 0 * diagramAdj L.V' (span L.V) j))
      (fun i => q s.toNat 0 * psiOf (chartPhi (posPhi q s.toNat)) (cellSchur L.V) *
        psiOf (chartPhi (posPhi q s.toNat))
          (diagramAdj L.V ((span L.V : ℤ) - i) 0 + diagramAdj L.V (span L.V) i))
      (fun i => q s.toNat 0 * psiOf (chartPhi (posPhi q s.toNat)) (cellSchur L.V) *
        psiOf (chartPhi (posPhi q s.toNat))
          (diagramAdj L.V' ((span L.V : ℤ) - i) 0 + diagramAdj L.V' (span L.V) i))
      q g _ _ (θ ^ 2) _ (q s.toNat 0 ^ 2 * psiOf (chartPhi (posPhi q s.toNat)) (cellSchur L.V) ^ 2 *
        posS0 L.μ.period.toNat (span L.V) L.μ.width Zp (fun n : ℕ => hΛK (n : ℤ)) L.Q
          (eIM L.μ L.V) (eCM L.μ t L.V)) hκ hGG
      (by rw [mul_comm, hF]; ring) (by rw [mul_comm, hF']; ring)
    convert key using 2
    · funext i j
      simp only [posDeltaAB, map_sub]
    · funext i
      simp only [posDeltaSum, map_sub, mul_sub]
  · refine ⟨cellSchur L.V, 1, fun _ => 0, cellSchur_mem_lowLetters L.connV,
      (lowLetters _).one_mem, by simp, fun k => Subalgebra.zero_mem _, fun k hk => absurd rfl hk, ?_⟩
    simp only [map_one, div_one, map_zero, zero_div]
    have hF := pos_scalar_formula_sel hl hc hph hW L.connV hRef hseq hLvV hrec hq0 hLv2V hτ L.Q hQV
    have hF' := pos_scalar_formula_sel hl hc hph hW L.connV' hRef hseq hLvV' hrec hq0 hLv2V' hτ
      L.Q hQV'
    rw [← hD, ← hnn] at hF'
    rw [← L.span_eq] at hF'
    have hκ : (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM L.μ L.V) (eCM L.μ t L.V) rfl
        (eCM_card hl hc hph hW L.V)).det ^ 2 * q s.toNat 0 ^ (2 * (cellProfile L.V).1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hD0) hΦ0
    have hsum := mul_left_cancel₀ hκ (hF.symm.trans (hGG.trans hF'))
    unfold relP
    simp only [capP, zero_mul, Finset.sum_const_zero, sub_zero, zero_mul, Finset.sum_const_zero]
    simp only [mul_zero, Finset.sum_const_zero, sub_zero]
    simp only [posDeltaAB, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsum, sub_self]

end SkewRibbonRecognition
