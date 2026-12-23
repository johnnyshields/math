-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionNativeBlocks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionNativeBlocks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionNativeBlocks.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionNativeTop
import SkewRibbonRecognition.Completion.SourceReductionNativeSplit

/-!
# The marked and private blocks of the leading form of the native matrix

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "Its critical paths stay in marked blocks, so their local inverse denominators are
powers of the `A`-unit `B`.  The private determinants cancel in these marked-to-marked Cramer
ratios."  For the native matrix `N` of the lists `I_M`, `C_M`:

* `det_nTop_marked`: the marked block of the leading form has determinant `B^{M+1}`;
* `det_nTop_private`: its private block has determinant `C^M`;
* `ztop_adjugate_native_BC`: the leading form, at the exact weight of the Cramer bound, of an
  adjugate entry between two marked positions is `C^M` times the adjugate entry of the marked
  block, whose determinant is `B^{M+1}`.  The inverse entry is therefore the marked-block
  inverse entry, with denominator `B^{M+1}` and no private determinant.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing

section nativeBlocks

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm) (hr : 0 < r)
  (M : ℕ) {k : ℕ} (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
  (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)

theorem jtDet_empty : jtDet hh (∅ : Finset ℤ) ∅ = 1 := by
  rw [jtDet_eq hh (k := 0) (by simp) (by simp)]
  simp [jtDetK]

/-- The leading form of a diagonal block of a matrix with equal row and column potentials is the
block itself when the determinant has weight zero. -/
theorem det_topMat_block (q : Fin k → Prop) [DecidablePred q]
    (N : Matrix (Fin k) (Fin k) Lambda) (ρ : Fin k → ℤ)
    (hN : ∀ a b, ZDeg (pivW r v) (ρ a - ρ b) (N a b)) :
    (blockOf q (topMat (pivW r v) ρ ρ N)).det = (blockOf q N).det := by
  have h1 := ztop_det (w := pivW r v) (blockOf q N) (fun a : {a // q a} => ρ a)
    (fun a : {a // q a} => ρ a) (fun a b => hN a b)
  have hz : ∑ a : {a // q a}, ρ a - ∑ a : {a // q a}, ρ a = 0 := sub_self _
  rw [hz] at h1
  have h2 : ZDeg (pivW r v) 0 (blockOf q N).det := by
    have := ZDeg.det (w := pivW r v) (blockOf q N) (fun a : {a // q a} => ρ a)
      (fun a : {a // q a} => ρ a) (fun a b => hN a b)
    rwa [hz] at this
  rw [ztop_zero_self h2] at h1
  rw [h1]
  rfl

include d hr in
theorem nRho_eq_nGamma (a : Fin k) :
    nRho (v := v) M hI a = nGamma (v := v) M hC a := pot_orderEmb_eq d hr (2 * M + 1) hI hC a

include d hr in
/-- **The marked block of the leading form has determinant `B^{M+1}`.** -/
theorem det_nTop_marked   :
    (blockOf (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)
        (nTop (v := v) M hI hC)).det = jtDet hh Bp Cp ^ (M + 1) := by
  have hγ : nGamma (v := v) M hC = nRho (v := v) M hI :=
    funext fun a => (nRho_eq_nGamma d hr M hI hC a).symm
  have e1 : nTop (v := v) M hI hC =
      topMat (pivW r v) (nRho (v := v) M hI) (nRho (v := v) M hI)
        (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
          (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC) := by
    unfold nTop; rw [hγ]
  rw [e1, det_topMat_block (r := r) (v := v) _ _ _ (fun a b => by
    have := entry_zdeg (r := r) (v := v) hr d.hv0 d.hv
      ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI a)
      ((chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC b)
    have hb := nRho_eq_nGamma d hr M hI hC b
    simp only [nRho, nGamma, nRow, nCol] at hb ⊢
    rw [hb]; exact this)]
  rw [det_block_eq_jtDet hh
    ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI)
    ((chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC)
    (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)
    (blockOf (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)
      (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
        (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC)) (fun a b => rfl)]
  have hset : (univ.filter (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)).image
      ((chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC) =
      chainUnion (nativeBlock r Cp ∅) (2 * M + 1) := by
    rw [← image_marked (Sp := Cp) (Sm := Cm) hr d.hv d.hv0 d.hp' d.hm' M hC]
    congr 1
    ext a
    have := nRho_eq_nGamma d hr M hI hC a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, NMarked, nRho, nGamma, nRow,
      nCol] at this ⊢
    rw [this]
  rw [hset, show (univ.filter (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)).image
      ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI) =
      chainUnion (nativeBlock r Bp ∅) (2 * M + 1) from
    image_marked (Sp := Bp) (Sm := Bm) hr d.hv d.hv0 d.hp d.hm M hI]
  rw [det_native hh (fun n hn => hh_of_neg hn) d.hv d.hv0 d.hp (by simp) d.hp' (by simp) d.hcp
    (by simp) M, jtDet_empty, one_pow, mul_one]

include d hr in
/-- **The private block of the leading form has determinant `C^M`.** -/
theorem det_nTop_private :
    (blockOfNot (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)
        (nTop (v := v) M hI hC)).det = jtDet hh Bm Cm ^ M := by
  have hγ : nGamma (v := v) M hC = nRho (v := v) M hI :=
    funext fun a => (nRho_eq_nGamma d hr M hI hC a).symm
  have e1 : nTop (v := v) M hI hC =
      topMat (pivW r v) (nRho (v := v) M hI) (nRho (v := v) M hI)
        (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
          (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC) := by
    unfold nTop; rw [hγ]
  have e2 : (blockOfNot (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)
        (nTop (v := v) M hI hC)).det =
      (blockOf (fun a => ¬ NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI a)
        (nTop (v := v) M hI hC)).det := rfl
  rw [e2, e1, det_topMat_block (r := r) (v := v) _ _ _ (fun a b => by
    have := entry_zdeg (r := r) (v := v) hr d.hv0 d.hv
      ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI a)
      ((chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC b)
    have hb := nRho_eq_nGamma d hr M hI hC b
    simp only [nRho, nGamma, nRow, nCol] at hb ⊢
    rw [hb]; exact this)]
  rw [det_block_eq_jtDet hh
    ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI)
    ((chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC)
    (fun a => ¬ NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI a)
    (blockOf (fun a => ¬ NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI a)
      (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
        (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC)) (fun a b => rfl)]
  have hset : (univ.filter fun a => ¬ NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI a).image
      ((chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC) =
      chainUnion (nativeBlock r ∅ Cm) (2 * M + 1) := by
    have hfc : (univ.filter fun a => ¬ NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI a) =
        (univ.filter fun a : Fin k => ¬ (pot r v
          ((chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC a) % 2 = 0)) := by
      refine Finset.filter_congr fun a _ => ?_
      have := nRho_eq_nGamma d hr M hI hC a
      simp only [NMarked, nRho, nGamma, nRow, nCol] at this ⊢
      rw [this]
    rw [hfc]
    exact image_private (Sp := Cp) (Sm := Cm) hr d.hv d.hv0 d.hp' d.hm' M hC
  rw [hset, show (univ.filter fun a => ¬ NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI a).image
      ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI) =
      chainUnion (nativeBlock r ∅ Bm) (2 * M + 1) from
    image_private (Sp := Bp) (Sm := Bm) hr d.hv d.hv0 d.hp d.hm M hI]
  rw [det_native hh (fun n hn => hh_of_neg hn) d.hv d.hv0 (by simp) d.hm (by simp) d.hm'
    rfl d.hcm M, jtDet_empty, one_pow, one_mul]

include d hr in
/-- **A marked-to-marked adjugate entry of the native matrix, at its exact Cramer weight.**  The
leading form is `C^M` times the adjugate entry of the marked block, whose determinant is
`B^{M+1}`: the private determinant occurs only as the factor `C^M`, and the denominators of the
inverse entry are the powers of `B` of the marked block alone. -/
theorem ztop_adjugate_native_BC {c i : Fin k}
    (hc : NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI c)
    (hi : NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI i) :
    ztop (pivW r v)
      (∑ a, nRho (v := v) M hI a - ∑ b, nGamma (v := v) M hC b - nRho (v := v) M hI i +
        nGamma (v := v) M hC c)
      ((Matrix.adjugate (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
        (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC)) c i) =
      jtDet hh Bm Cm ^ M *
        (Matrix.adjugate (blockOf (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)
          (nTop (v := v) M hI hC))) ⟨c, hc⟩ ⟨i, hi⟩ := by
  rw [ztop_adjugate_native d hr M hI hC hc hi, det_nTop_private d hr M hI hC]

end nativeBlocks

end SkewRibbonRecognition
