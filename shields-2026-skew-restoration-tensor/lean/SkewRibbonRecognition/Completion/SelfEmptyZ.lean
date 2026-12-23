-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyZ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyZ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyZ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyMain
import SkewRibbonRecognition.Completion.SelfEmptyAdj

/-!
# The global scalar of the empty finer through the adjugate of `Z`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer": with
`Z = H - P N⁻¹ Q₀ = η R T S` the Schur complement of the native block over the coarse ports, the
scalars `η`, `ρ_x`, `σ_y` and `det R det S` drop out and

`𝒢_Q(E) = (det N)² ∑_{x,y} (adj Z)_{y₀ x} ker(x, y) (adj Z)_{y x₀}`  (`e_globalScalar_adjZ`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section ind

variable {m F : Type*} [Fintype m] [DecidableEq m] [Field F]

theorem ind_row_mul (c : F) (y0 : m) (A : Matrix m m F) (x : m) :
    ((Matrix.of fun (_ : Unit) (y : m) => if y = y0 then c else 0) * A) () x = c * A y0 x := by
  simp [Matrix.mul_apply]

theorem ind_col_mul (c : F) (x0 : m) (A : Matrix m m F) (y : m) :
    (A * (Matrix.of fun (x : m) (_ : Unit) => if x = x0 then c else 0)) y () = A y x0 * c := by
  simp [Matrix.mul_apply]

end ind

theorem scalar_comb {F : Type*} [CommRing F] (K a b k d z1 z2 : F) (e1 : K * a = d * z1)
    (e2 : K * b = d * z2) : K ^ 2 * (a * k * b) = d ^ 2 * (z1 * k * z2) := by
  linear_combination (k * K * b) * e1 + (k * d * z1) * e2

section chain

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.HasPhases 0 0)
  {V : Diagram}

/-- The Schur complement `Z = H - P N⁻¹ Q₀` of the native block over the coarse ports. -/
noncomputable def eZ : Matrix (Fin (betaX V).card) (Fin (betaX V).card) (FractionRing Lambda) :=
  schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V) rfl
      (eCM_cardH hl hc hph V))
    (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) 0)
    (natP hΛ μ.period (cutCp μ 0) (cutCm μ) (span V) (eCM_cardH hl hc hph V) (portXs V) 0)
    (natH hΛ μ.period (portXs V) (portYs V) 0 0)

/-- **The global scalar through the adjugate of `Z`.** -/
theorem e_globalScalar_adjZ (hW : μ.W = ∅) (hV : IsConnectedSkew V) (Q : ℤ)
    (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (x0 : Fin (betaX V).card) (hx0 : portXs V x0 = span V) :
    algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V) rfl
          (eCM_cardH hl hc hph V)).det ^ 2 *
        ∑ x, ∑ y, adjugate (eZ hl hc hph (V := V)) y0 x *
          eKernelH hl hc hph (V := V) (eRaisedH hl hc hph (V := V) Q) x y *
          adjugate (eZ hl hc hph (V := V)) y x0 := by
  rw [e_globalScalar_kernelH hl hc hph hW hV Q y0 hy0 x0 hx0]
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := eHypsH hl hc hph
  have hZ := nat_schur (ordinaryNativeDataH hl hc hph) hs0 hs hsp ht0 ht htp hΛ
    (fun _ hn => hΛ_of_neg hn) (span V) (portXs V) (portYs V) (portXs_le hV) (portYs_le hV) rfl
    (eCM_cardH hl hc hph V) (eHBH hl hc hph) (eHCH hl hc hph) (eHAH hl hc hph)
  have hRdet : (natR hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (portXs V)).det ≠ 0 :=
    natR_det_ne (ordinaryNativeDataH hl hc hph) hΛ (eHBH hl hc hph) (eHCH hl hc hph) _
  have hSdet : (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (portYs V)).det ≠ 0 :=
    natS_det_ne (ordinaryNativeDataH hl hc hph) hΛ (eHBH hl hc hph) (eHCH hl hc hph) _
  set Nn := natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V) rfl
    (eCM_cardH hl hc hph V) with hNn
  set Rm := natR hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (portXs V) with hRm
  set Sm := natS hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (portYs V) with hSm
  set Tm := natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (portXs V) (portYs V) 0 0
    with hTm
  have hZ' : eZ hl hc hph (V := V) = eEta (μ := μ) (s := 0) (t := 0) • (Rm * Tm * Sm) := hZ
  have hL := K0_adj_left Rm Tm Sm _ (eEta (μ := μ) (s := 0) (t := 0)) Nn.det hRdet hSdet hZ'
  have hR := K0_adj_right Rm Tm Sm _ (eEta (μ := μ) (s := 0) (t := 0)) Nn.det hRdet hSdet hZ'
  have hσ := nativeSigma_ne_zero hΛ (eHBH hl hc hph) (eHCH hl hc hph) 0
  have hρ := nativeRho_ne_zero hΛ (eHBH hl hc hph) (eHCH hl hc hph) (span V)
  have hα : ∀ x, eK0H hl hc hph (V := V) *
      ((Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
        if y = y0 then (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) 0)⁻¹ else 0) *
        adjugate Tm * Rm⁻¹) () x = Nn.det * adjugate (eZ hl hc hph (V := V)) y0 x := by
    intro x
    rw [Matrix.mul_assoc, ind_row_mul]
    have h1 := congrFun (congrFun hL y0) x
    simp only [Matrix.smul_apply, smul_eq_mul] at h1
    have h2 : (Sm * adjugate (eZ hl hc hph (V := V))) y0 x =
        nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) 0 *
          adjugate (eZ hl hc hph (V := V)) y0 x := by
      rw [hSm]; unfold natS
      rw [Matrix.diagonal_mul, hy0]
    rw [h2] at h1
    show _ * (_ * _) = _
    rw [← mul_assoc, mul_comm _ (_⁻¹), mul_assoc, h1]
    field_simp
  have hβ : ∀ y, eK0H hl hc hph (V := V) *
      ((Sm⁻¹ * (adjugate Tm * (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
        if x = x0 then (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V))⁻¹
        else 0))) y ()) = Nn.det * adjugate (eZ hl hc hph (V := V)) y x0 := by
    intro y
    set E : Matrix (Fin (betaX V).card) Unit (FractionRing Lambda) :=
      Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
        if x = x0 then (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V))⁻¹
        else 0 with hE
    rw [← Matrix.mul_assoc]
    have h1 := congrArg (fun A => A * E) hR
    simp only [Matrix.smul_mul] at h1
    have h2 := congrFun (congrFun h1 y) ()
    simp only [Matrix.smul_apply, smul_eq_mul] at h2
    have h4 : (adjugate (eZ hl hc hph (V := V)) * Rm * E) y () =
        (adjugate (eZ hl hc hph (V := V)) * Rm) y x0 *
          (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V))⁻¹ :=
      ind_col_mul _ x0 _ y
    rw [h4] at h2
    have h3 : (adjugate (eZ hl hc hph (V := V)) * Rm) y x0 =
        adjugate (eZ hl hc hph (V := V)) y x0 *
          nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V) := by
      rw [hRm]; unfold natR
      rw [Matrix.mul_diagonal, hx0]
    rw [h3] at h2
    have h5 : eK0H hl hc hph (V := V) * ((Sm⁻¹ * adjugate Tm * E) y ()) =
        Nn.det * (adjugate (eZ hl hc hph (V := V)) y x0 *
          nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V) *
          (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ 0) (cutCm μ) (span V))⁻¹) := h2
    rw [h5]
    field_simp
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e1 := hα x
  have e2 := hβ y
  exact scalar_comb _ _ _ _ _ _ _ e1 e2

end chain

end SkewRibbonRecognition
