-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMainClear.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMainClear.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMainClear.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionSandwichClear
import SkewRibbonRecognition.Completion.SourceReductionMainChannelFinal
import SkewRibbonRecognition.Completion.SourceReductionBridgeERecords

/-!
# The main channel of the actual source, cleared to `Λ`

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("The normalized mask
budget"): the diagonal factors `𝖱⁻¹`, `𝖲⁻¹` of the actual source are `(-1)^{x n₀} (BC)^{x}` and
`(-1)^{y n₀} (BC)^{-y}`, so with the extra factor `(BC)^M` the main channel entry
`(adj 𝖳 · 𝖱⁻¹ · 𝒦 · 𝖲⁻¹ · adj 𝖳)(y₀, x₀)` is, up to `A^{2(m-1)}`, the image of the cleared double
sum over the coarse port pairs (`e_main_clear`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section diagInv

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

theorem neg_one_pow_inv (k : ℕ) : (((-1 : K) ^ k)⁻¹) = (-1) ^ k := by
  rcases neg_one_pow_eq_or K k with h | h <;> simp [h]

/-- The inverse of the diagonal factor `𝖱`. -/
theorem natR_inv_explicit {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
    (h : ℤ → K) (hB : jtDet h Bp Cp ≠ 0)
    (hC : jtDet h Bm Cm ≠ 0) (xs : n → ℕ) :
    (natR h Bp Bm Cp Cm xs)⁻¹ =
      diagonal fun a => (-1) ^ (xs a * (Bp.card + Bm.card)) *
        (jtDet h Bp Cp * jtDet h Bm Cm) ^ xs a := by
  rw [natR_inv d h hB hC]
  congr 1
  ext a
  unfold nativeRho
  rw [mul_inv, neg_one_pow_inv, inv_pow, inv_inv]

/-- The inverse of the diagonal factor `𝖲`. -/
theorem natS_inv_explicit {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
    (h : ℤ → K) (hB : jtDet h Bp Cp ≠ 0)
    (hC : jtDet h Bm Cm ≠ 0) (ys : n → ℕ) :
    (natS h Bp Bm Cp Cm ys)⁻¹ =
      diagonal fun b => (-1) ^ (ys b * (Cp.card + Cm.card)) *
        ((jtDet h Bp Cp * jtDet h Bm Cm)⁻¹) ^ ys b := by
  rw [natS_inv d h hB hC]
  congr 1
  ext b
  unfold nativeSigma
  rw [mul_inv, neg_one_pow_inv, inv_pow]

end diagInv

section mainClear

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

/-- The product `B C` of the marked and private deletion determinants, over `Λ`. -/
noncomputable def eBC (μ : MarkedInner) (t : ℤ) : Lambda :=
  jtDet hh (cutBp μ) (cutCp μ t) * jtDet hh (cutBm μ) (cutCm μ)

/-- The cleared left diagonal weight `(-1)^{x n₀} (BC)^x`. -/
noncomputable def eRl (μ : MarkedInner) (t : ℤ) (V : Diagram) (a : Fin (betaX V).card) : Lambda :=
  (-1) ^ (portXs V a * ((cutBp μ).card + (cutBm μ).card)) * eBC μ t ^ portXs V a

/-- The cleared right diagonal weight `(-1)^{y n₀} (BC)^{M-y}`. -/
noncomputable def eSl (μ : MarkedInner) (t : ℤ) (V : Diagram) (b : Fin (betaX V).card) : Lambda :=
  (-1) ^ (portYs V b * ((cutCp μ t).card + (cutCm μ).card)) * eBC μ t ^ (span V - portYs V b)

include hl hc hph hW hV in
/-- **The main channel, cleared.**  The image of the cleared double sum over the coarse port pairs is
`(BC)^M A^{2(m-1)}` times the main channel entry. -/
theorem e_main_clear (Q : ℤ) (y0 x0 : Fin (betaX V).card) :
    algebraMap Lambda (FractionRing Lambda)
        (∑ x, ∑ y, eRl μ t V x * eSl μ t V y *
          (adjugate (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
            (portXs V) (portYs V))) y0 x *
          (adjugate (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
            (portXs V) (portYs V))) y x0 * eKernelNum hl hc hph hW (V := V) Q x y) =
      algebraMap Lambda (FractionRing Lambda) (eBC μ t) ^ (span V) *
        algebraMap Lambda (FractionRing Lambda)
          (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0) ^
            (2 * (Fintype.card (Fin (betaX V).card) - 1)) *
        (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
            (portYs V) s t) *
          (natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
          Matrix.of (fun x y => algebraMap Lambda (FractionRing Lambda)
            (eKernelNum hl hc hph hW (V := V) Q x y)) *
          (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
          adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
            (portYs V) s t)) y0 x0 := by
  classical
  set f := algebraMap Lambda (FractionRing Lambda) with hf
  have hd := ordinaryNativeData hl hc hph hW
  have hB := eHB hl hc hph hW
  have hC := eHC hl hc hph hW
  have hBC : jtDet hΛ (cutBp μ) (cutCp μ t) * jtDet hΛ (cutBm μ) (cutCm μ) = f (eBC μ t) := by
    unfold eBC; rw [map_mul, jtDet_hΛ_eq, jtDet_hΛ_eq]
  have hBCne : f (eBC μ t) ≠ 0 := by rw [← hBC]; exact mul_ne_zero hB hC
  have hAne : f (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0) ≠ 0 := by
    rw [← insG_hΛ_eq]; exact eHA hl hc hph hW
  have h1 := sandwich_clear
    (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (portXs V) (portYs V))
    (Matrix.of fun x y => eKernelNum hl hc hph hW (V := V) Q x y)
    (eRl μ t V) (eSl μ t V)
    (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0) hAne y0 x0
  rw [natT_eq, natR_inv_explicit hd hΛ hB hC, natS_inv_explicit hd hΛ hB hC, hBC]
  simp only [Matrix.of_apply] at h1
  rw [h1]
  have hR : (diagonal fun i => f (eRl μ t V i)) =
      diagonal fun a => (-1 : FractionRing Lambda) ^ (portXs V a * ((cutBp μ).card + (cutBm μ).card)) *
        f (eBC μ t) ^ portXs V a := by
    congr 1; ext a; unfold eRl; simp [map_mul, map_pow]
  have hS : (diagonal fun i => f (eSl μ t V i)) =
      f (eBC μ t) ^ (span V) • diagonal fun b =>
        (-1 : FractionRing Lambda) ^ (portYs V b * ((cutCp μ t).card + (cutCm μ).card)) *
          (f (eBC μ t))⁻¹ ^ portYs V b := by
    rw [← Matrix.diagonal_smul]
    congr 1; ext b
    have hy := portYs_le hV b
    unfold eSl
    simp only [map_mul, map_pow, map_neg, map_one, Pi.smul_apply, smul_eq_mul]
    rw [pow_sub₀ _ hBCne hy, inv_pow]
    ring
  have hK : (Matrix.of fun x y => eKernelNum hl hc hph hW (V := V) Q x y).map f =
      Matrix.of fun x y => f (eKernelNum hl hc hph hW (V := V) Q x y) := by ext; rfl
  rw [hR, hS, hK]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  ring

end mainClear

end SkewRibbonRecognition
