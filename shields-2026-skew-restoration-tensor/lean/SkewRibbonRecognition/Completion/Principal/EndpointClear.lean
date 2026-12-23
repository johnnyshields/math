-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Principal/EndpointClear.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Principal/EndpointClear.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Principal/EndpointClear.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTotalClear
import SkewRibbonRecognition.Completion.SourceReductionChannelScalar
import SkewRibbonRecognition.Completion.SourceReductionChannelPeel
import SkewRibbonRecognition.Completion.SourceReductionNativeChannelClear
import SkewRibbonRecognition.Completion.SourceReductionEndRecords
import SkewRibbonRecognition.Completion.SourceReductionEndNative
import SkewRibbonRecognition.Completion.SourceReductionChannelFlags

/-!
# Endpoint Clear

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:principal-star`.
The global scalar clearing identities at the selected and mixed endpoint cases.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section principalDiagonal

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- `det 𝖱 = (-1)^{n₀ Σ x} (BC)^{-Σ x}`: the diagonal factor depends on the port set only through
the sum of its coordinates. -/
theorem det_natR_closed (h : ℤ → K) (Bp Bm Cp Cm : Finset ℤ) (xs : n → ℕ) :
    (natR h Bp Bm Cp Cm xs).det =
      (-1) ^ ((∑ a, xs a) * (Bp.card + Bm.card)) *
        ((jtDet h Bp Cp * jtDet h Bm Cm)⁻¹) ^ (∑ a, xs a) := by
  unfold natR
  rw [det_diagonal]
  unfold nativeRho
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    Finset.sum_mul]

/-- `det 𝖲 = (-1)^{n₀ Σ y} (BC)^{Σ y}`. -/
theorem det_natS_closed (h : ℤ → K) (Bp Bm Cp Cm : Finset ℤ) (ys : n → ℕ) :
    (natS h Bp Bm Cp Cm ys).det =
      (-1) ^ ((∑ b, ys b) * (Cp.card + Cm.card)) *
        (jtDet h Bp Cp * jtDet h Bm Cm) ^ (∑ b, ys b) := by
  unfold natS
  rw [det_diagonal]
  unfold nativeSigma
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    Finset.sum_mul]

end principalDiagonal

/-- The clearing multiplier `det N² A^{2(m-1)}` as a function of the common data only: the coarse
span `M` and the coarse row count `m`. -/
noncomputable def principalSelMult (μ : MarkedInner) (s t : ℤ) (M m : ℕ) : FractionRing Lambda :=
  (jtDet hΛ (cutBp μ) (cutCp μ t) ^ (M + 1) * jtDet hΛ (cutBm μ) (cutCm μ) ^ M) ^ 2 *
    algebraMap Lambda (FractionRing Lambda)
      (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0) ^ (2 * (m - 1))

/-- The scalar `K₀ = det N η^{m-1} det 𝖱 det 𝖲` as a function of the common data only: the span
`M`, the row count `m`, and the coordinate sums `Σ X`, `Σ Y`. -/
noncomputable def principalSelK0 (μ : MarkedInner) (s t : ℤ) (M m SX SY : ℕ) :
    FractionRing Lambda :=
  (jtDet hΛ (cutBp μ) (cutCp μ t) ^ (M + 1) * jtDet hΛ (cutBm μ) (cutCm μ) ^ M) *
    eEta (μ := μ) (s := s) (t := t) ^ (m - 1) *
    (((-1) ^ (SX * ((cutBp μ).card + (cutBm μ).card)) *
        ((jtDet hΛ (cutBp μ) (cutCp μ t) * jtDet hΛ (cutBm μ) (cutCm μ))⁻¹) ^ SX) *
      ((-1) ^ (SY * ((cutCp μ t).card + (cutCm μ).card)) *
        (jtDet hΛ (cutBp μ) (cutCp μ t) * jtDet hΛ (cutBm μ) (cutCm μ)) ^ SY))

section principalSelected

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW in
/-- The selected left record is the main left seed: the one-port factor is the constant `1` and
`σ₀ = 1`. -/
theorem eLeftVecSel_eq (y0 : Fin (betaX V).card)
    (a : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    eLeftVecSel hl hc hph hW y0 a = eLm1 hl hc hph hW (V := V) y0 () a := by
  have hσ : nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0 = 1 := by
    simp [nativeSigma]
  unfold eLeftVecSel eLm1
  rw [hσ, inv_one]

include hl hc hph hW in
/-- The selected right record is the main right seed scaled by `ρ_M⁻¹`. -/
theorem eRightVecSel_eq (x0 : Fin (betaX V).card)
    (b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    eRightVecSel hl hc hph hW x0 b =
      (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹ *
        eRm1 hl hc hph hW (V := V) x0 b () := by
  have hsm : ∀ c : FractionRing Lambda,
      (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
        if x = x0 then c else 0 : Matrix (Fin (betaX V).card) Unit (FractionRing Lambda)) =
      c • (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
        if x = x0 then (1 : FractionRing Lambda) else 0) := by
    intro c
    ext x u
    by_cases h : x = x0 <;> simp [h]
  unfold eRightVecSel eRm1
  rw [hsm (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹]
  simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

include hl hc hph hW hV in
/-- **`e_globalScalar_records` at the selected endpoints** (`s = v`, `t = 0`): only the two
selected coarse records, the main channel. -/
theorem e_globalScalar_sel (hs : s = μ.width) (hzero : t = 0) (Q : ℤ)
    (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (x0 : Fin (betaX V).card) (hx0 : portXs V x0 = span V) :
    algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      eK0 hl hc hph hW (V := V) ^ 2 *
        ∑ i, ∑ j, eLeftVecSel hl hc hph hW y0 i * eRaised hl hc hph hW (V := V) Q i j *
          eRightVecSel hl hc hph hW x0 j := by
  refine e_globalScalar_vectors hl hc hph hW hV Q (Sum.inr x0) (Sum.inr y0) ?_ ?_ _ _
    (eLeft_adj_sel hl hc hph hW hV hzero y0 hy0) (eRight_adj_sel hl hc hph hW hV hs x0 hx0)
  · have hE : IsConnectedSkew (μ.compose V) := hl.isConnectedSkew_compose hV
    have h1 := Comparison.span_eq_xi_zero hE
    have h2 := MarkedInner.span_compose hV hl
    rw [← h1, h2]
    simp [eRows, hx0, hs, mul_comm]
  · rw [(cellProfile (μ.compose V)).2.zeta_last]
    simp [eCols, hy0, hzero]

include hl hc hph hW hV in
/-- The selected sandwich as the scalar `ρ_M⁻¹` times the main-seed sandwich `eLm1 · K_Q · eRm1`. -/
theorem e_globalScalar_sel_main (hs : s = μ.width) (hzero : t = 0) (Q : ℤ)
    (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (x0 : Fin (betaX V).card) (hx0 : portXs V x0 = span V) :
    algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      eK0 hl hc hph hW (V := V) ^ 2 *
        (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹ *
        (eLm1 hl hc hph hW (V := V) y0 * eRaised hl hc hph hW (V := V) Q *
          eRm1 hl hc hph hW (V := V) x0) () () := by
  rw [e_globalScalar_sel hl hc hph hW hV hs hzero Q y0 hy0 x0 hx0]
  simp only [eLeftVecSel_eq hl hc hph hW, eRightVecSel_eq hl hc hph hW]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

set_option maxHeartbeats 1600000 in
include hl hc hph hW hV in
/-- **The common clearing multiplier at the selected endpoints.**  `det N² A^{2(m-1)}` times the
global scalar is `(-1)^{M(|B₊|+|B₋|)} K₀²` times the image of the cleared main channel `eMainX`. -/
theorem e_total_clear_sel (hs : s = μ.width) (hzero : t = 0) (Q : ℤ)
    (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (x0 : Fin (betaX V).card) (hx0 : portXs V x0 = span V) :
    algebraMap Lambda (FractionRing Lambda)
        ((nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det ^ 2 *
          insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0 ^
            (2 * (Fintype.card (Fin (betaX V).card) - 1))) *
      algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
    eK0 hl hc hph hW (V := V) ^ 2 *
      (-1 : FractionRing Lambda) ^ (span V * ((cutBp μ).card + (cutBm μ).card)) *
      algebraMap Lambda (FractionRing Lambda) (eMainX hl hc hph hW V Q y0 x0) := by
  classical
  rw [e_globalScalar_sel_main hl hc hph hW hV hs hzero Q y0 hy0 x0 hx0]
  set f := algebraMap Lambda (FractionRing Lambda) with hf
  have hBF : jtDet hΛ (cutBp μ) (cutCp μ t) ≠ 0 := eHB hl hc hph hW
  have hCF : jtDet hΛ (cutBm μ) (cutCm μ) ≠ 0 := eHC hl hc hph hW
  have hBC : f (eBC μ t) = jtDet hΛ (cutBp μ) (cutCp μ t) * jtDet hΛ (cutBm μ) (cutCm μ) := by
    unfold eBC; rw [map_mul, jtDet_hΛ_eq, jtDet_hΛ_eq]
  have hρ : (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹ =
      (-1) ^ (span V * ((cutBp μ).card + (cutBm μ).card)) * f (eBC μ t) ^ (span V) := by
    unfold nativeRho
    rw [hBC, mul_inv, inv_pow, inv_inv]
    congr 1
    rw [← inv_pow]; simp
  have hmm := e_main_scalarFree hl hc hph hW hV Q y0 x0
  rw [hρ, hmm]
  simp only [map_mul, map_pow]
  ring

include hl hc hph hW in
/-- `det N = B^{M+1} C^M`, exactly (the native determinant, not only its top form). -/
theorem eNatN_det_closed :
    (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
        (eCM_card hl hc hph hW V)).det =
      jtDet hΛ (cutBp μ) (cutCp μ t) ^ (span V + 1) * jtDet hΛ (cutBm μ) (cutCm μ) ^ span V := by
  unfold natN
  rw [det_jtMat, native_det (ordinaryNativeData hl hc hph hW) hΛ (fun _ hn => hΛ_of_neg hn)
    (span V)]

include hl hc hph hW in
/-- The `Λ`-valued native determinant maps to the determinant of the `𝔽`-valued native matrix. -/
theorem e_algebraMap_natDet :
    algebraMap Lambda (FractionRing Lambda)
        (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det =
      (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
        (eCM_card hl hc hph hW V)).det := by
  rw [eNatN_eq hl hc hph hW (V := V)]
  exact RingHom.map_det _ _

include hl hc hph hW in
/-- `K₀` depends on the source only through `M`, `m`, `Σ X`, `Σ Y`. -/
theorem eK0_closed :
    eK0 hl hc hph hW (V := V) =
      principalSelK0 μ s t (span V) (betaX V).card (∑ a, portXs V a) (∑ b, portYs V b) := by
  unfold eK0 principalSelK0
  rw [eNatN_det_closed hl hc hph hW (V := V),
    det_natR_closed hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V),
    det_natS_closed hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V)]
  simp only [Fintype.card_fin]
  ring

end principalSelected

end SkewRibbonRecognition

namespace SkewRibbonRecognition
open Matrix Finset SkewGluing Comparison

section
variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)
set_option quotPrecheck false
local notation "F" => FractionRing Lambda
local notation "φ" => algebraMap Lambda F
local notation "B₊" => cutBp μ
local notation "C₊" => cutCp μ t
local notation "B₋" => cutBm μ
local notation "C₋" => cutCm μ
local notation "η" => eEta (μ := μ) (s := s) (t := t)
local notation "𝔹" => jtDet hh B₊ C₊
local notation "𝔸" => insG hh μ.period B₊ B₋ C₊ C₋ s t 0
local notation "𝕖" => η * Matrix.det (natT hΛ μ.period B₊ B₋ C₊ C₋ (portXs V) (portYs V) s t)
local notation "D" => (coarseGm μ.period B₊ B₋ C₊ C₋ s t (portXs V) (portYs V)).det
local notation "N" => (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det
local notation "ε" => ((-1 : Lambda) ^ (((B₊).filter (· < s)).card + ((C₊).filter (· < t)).card))
local notation "τ" => ((-1 : Lambda) ^ (span V * ((B₊).card + (B₋).card)))
local notation "𝓗" => (ordinaryNativeData hl hc hph hW).hcp
local notation "m" => Fintype.card (Fin (betaX V).card)
local notation "ρ" => nativeRho hΛ B₊ B₋ C₊ C₋ (span V)
local notation "K₀" => eK0 hl hc hph hW (V := V)
local notation "𝒢" => diagramGlobalScalar (μ.compose V)
local notation "LM" => eLm1 hl hc hph hW (V := V)
local notation "RM" => eRm1 hl hc hph hW (V := V)
local notation "LN" => eLn hl hc hph hW (V := V)
local notation "RN" => eRn hl hc hph hW (V := V)
local notation "𝒦" => eRaised hl hc hph hW (V := V)

private theorem mixed_rho_inv : ρ⁻¹ = φ τ * φ (eBC μ t) ^ span V := by
  unfold nativeRho eBC
  rw [map_mul, ← jtDet_hΛ_eq, ← jtDet_hΛ_eq, mul_inv, neg_one_pow_inv, ← inv_pow, inv_inv]
  simp

include hl hc hph hW in
private theorem mixed_eta_clear (y : Fin (betaX V).card) :
    𝕖 * (φ 𝔸 ^ (m-1) * φ 𝔹) = φ ε * φ D := by
  have ha : φ 𝔸 ≠ 0 := by rw [← insG_hΛ_eq]; exact eHA hl hc hph hW
  have h := eEta_detT_clear μ.period B₊ B₋ C₊ C₋ s t (portXs V) (portYs V)
    (fun e => ha (by rw [e,map_zero])) (eHB hl hc hph hW)
  have hm : m = (m-1)+1 := by simp only [Fintype.card_fin]; have := Fin.pos y; omega
  rw [hm, pow_succ, jtDet_hΛ_eq] at h
  simp only [map_pow, map_neg, map_one]
  apply mul_left_cancel₀ ha
  linear_combination h

include hl hc hph hW in
private theorem mixed_left_vector (y : Fin (betaX V).card) (i : Fin (B₊).card)
    (p : Fin (eIM μ V).card) (a : Fin (eIM μ V).card ⊕ Fin (betaX V).card) :
    eLeftVec hl hc hph hW y i p a = ((onePortU hΛ 𝓗 t i) • LM y + 𝕖 • LN p) () a := by
  have hσ : nativeSigma hΛ B₊ B₋ C₊ C₋ 0 = 1 := by simp [nativeSigma]
  have hsm (c : F) : (Matrix.of fun (_ : Unit) (j : Fin (betaX V).card) =>
      if j = y then c else 0) = c • (Matrix.of fun (_ : Unit) (j : Fin (betaX V).card) =>
      if j = y then (1 : F) else 0) := by ext u j; by_cases h : j = y <;> simp [h]
  unfold eLeftVec eLm1 eLn
  rw [hσ, inv_one, mul_one, hsm (onePortU hΛ 𝓗 t i)]
  simp only [Matrix.smul_mul]

include hl hc hph hW in
private theorem mixed_right_vector (x : Fin (betaX V).card) (i : Fin (B₊).card)
    (q : Fin (eIM μ V).card) (a : Fin (eIM μ V).card ⊕ Fin (betaX V).card) :
    eRightVec hl hc hph hW x i q a =
      (((onePortL hΛ 𝓗 s i * ρ⁻¹) • RM x + 𝕖 • RN q) a ()) := by
  have hsm (c : F) : (Matrix.of fun (j : Fin (betaX V).card) (_ : Unit) =>
      if j = x then c else 0) = c • (Matrix.of fun (j : Fin (betaX V).card) (_ : Unit) =>
      if j = x then (1 : F) else 0) := by ext j u; by_cases h : j = x <;> simp [h]
  unfold eRightVec eRm1 eRn
  rw [hsm (onePortL hΛ 𝓗 s i * ρ⁻¹)]
  simp only [Matrix.mul_smul]

set_option maxHeartbeats 3200000 in
include hl hc hph hW hV in
/-- Only the left endpoint is native. Its seed is retained; the native right seed is zero. -/
theorem e_total_clear_left_only (hs : s = μ.width) (Q : ℤ)
    (y : Fin (betaX V).card) (hy : portYs V y = 0) (i : Fin B₊.card) (p : Fin (eIM μ V).card)
    (hp : (p : ℕ) = i) (hf : (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) p = 0)
    (x : Fin (betaX V).card) (hx : portXs V x = span V) :
    φ (𝔹 * N ^ 2 * 𝔸 ^ (2*(m-1))) * φ (𝒢 Q) = K₀ ^ 2 *
      φ (τ * (onePortUNum 𝓗 t i * eMainX hl hc hph hW V Q y x +
        ε * D * eNatLeftX hl hc hph hW (V := V) Q x p)) := by
  classical
  have ha : eRows (μ := μ) (s := s) V (Sum.inr x) = (cellProfile (μ.compose V)).2.xi 0 := by
    rw [← span_eq_cellProfile_xi (hl.isConnectedSkew_compose hV), MarkedInner.span_compose hV hl]
    simp [eRows, hx, hs, mul_comm]
  have hv := e_globalScalar_vectors hl hc hph hW hV Q (Sum.inr x) (Sum.inl p) ha
    (eCols_flag_zeta hl hc hph hW p hf) _ _ (eLeft_adj hl hc hph hW hV y hy i p hp hf)
    (eRight_adj_sel hl hc hph hW hV hs x hx)
  simp only [mixed_left_vector hl hc hph hW, eRightVecSel_eq hl hc hph hW] at hv
  change φ (𝒢 Q) = K₀ ^ 2 * ∑ a, ∑ b,
    ((onePortU hΛ 𝓗 t i) • LM y + 𝕖 • LN p) () a * 𝒦 Q a b *
      (ρ⁻¹ • RM x) b () at hv
  rw [sum_bilinear_matrix] at hv
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul] at hv
  have hB : 𝔹 ≠ 0 := fun e => eHB hl hc hph hW (by rw [jtDet_hΛ_eq, e, map_zero])
  have hU := onePortU_clear 𝓗 hB t i
  have hE := mixed_eta_clear hl hc hph hW y
  have hmm := e_main_scalarFree hl hc hph hW hV Q y x
  have hnm := e_native_left_clear hl hc hph hW hV Q x p
  change φ (eNatLeftX hl hc hph hW (V := V) Q x p) = φ 𝔸 ^ (m-1) * φ (eBC μ t) ^ span V *
    φ N ^ 2 * (LN p * 𝒦 Q * RM x) () () at hnm
  rw [hv, mixed_rho_inv (V := V)]
  simp only [map_mul, map_add, map_pow]
  simp only [map_pow] at hE
  rw [← hU, hmm, hnm, ← hE]
  simp only [two_mul, pow_add]
  ring

set_option maxHeartbeats 3200000 in
include hl hc hph hW hV in
/-- Only the right endpoint is native. The left seed contributes no term. -/
theorem e_total_clear_right_only (ht : t = 0) (Q : ℤ)
    (y : Fin (betaX V).card) (hy : portYs V y = 0) (x : Fin (betaX V).card)
    (hx : portXs V x = span V) (i : Fin (B₊).card) (q : Fin (eIM μ V).card)
    (hq : (q : ℕ) = (chainUnion (nativeBlock μ.period B₊ B₋) (2 * span V)).card + i)
    (hf : (eIM μ V).orderEmbOfFin rfl q = μ.period * (span V : ℤ) + μ.width) :
    φ (𝔹 * N ^ 2 * 𝔸 ^ (2*(m-1))) * φ (𝒢 Q) = K₀ ^ 2 *
      φ (τ * onePortLNum 𝓗 s i * eMainX hl hc hph hW V Q y x +
        ε * D * eNatRightX hl hc hph hW (V := V) Q y q) := by
  classical
  have hb : eCols (μ := μ) (s := s) (t := t) V hl hc hph hW (Sum.inr y) =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _) := by rw [cellProfile_zeta_last]; simp [eCols,hy,ht]
  have hv := e_globalScalar_vectors hl hc hph hW hV Q (Sum.inl q) (Sum.inr y)
    (eRows_flag_xi (s := s) hl hV q hf) hb _ _ (eLeft_adj_sel hl hc hph hW hV ht y hy)
    (eRight_adj hl hc hph hW hV x hx i q hq hf)
  simp only [eLeftVecSel_eq hl hc hph hW, mixed_right_vector hl hc hph hW] at hv
  rw [sum_bilinear_matrix] at hv
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hv
  have hB : 𝔹 ≠ 0 := fun e => eHB hl hc hph hW (by rw [jtDet_hΛ_eq, e, map_zero])
  have hL := onePortL_clear 𝓗 hB s i
  have hE := mixed_eta_clear hl hc hph hW y
  have hmm := e_main_scalarFree hl hc hph hW hV Q y x
  have hmn := e_native_right_clear hl hc hph hW hV Q y q
  change φ (eNatRightX hl hc hph hW (V := V) Q y q) = φ 𝔸 ^ (m-1) * φ N ^ 2 *
    (LM y * 𝒦 Q * RN q) () () at hmn
  rw [hv, mixed_rho_inv (V := V)]
  simp only [map_mul, map_add, map_pow]
  simp only [map_pow] at hE
  rw [← hL, hmm, hmn, ← hE]
  simp only [two_mul, pow_add]
  ring

end
end SkewRibbonRecognition
