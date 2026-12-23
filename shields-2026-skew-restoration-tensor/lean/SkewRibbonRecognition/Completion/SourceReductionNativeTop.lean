-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionNativeTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionNativeTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionNativeTop.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTopAdj
import SkewRibbonRecognition.Completion.SourceReductionPotPos
import SkewRibbonRecognition.Completion.SourceReductionMaskNative
import SkewRibbonRecognition.Completion.SourceReductionTopEntry

/-!
# The leading form of the native matrix splits into marked and private parts

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "Its critical paths stay in marked blocks ... The private determinants cancel in these
marked-to-marked Cramer ratios."  A pivot letter has even weight and the potential of a marked
vertex is even, that of a private vertex odd, so an entry between a marked and a private vertex
has an odd cost and no leading form.  For the native matrix `N` of the lists `I_M`, `C_M`, whose
`a`-th row and `a`-th column have the same potential (`pot_orderEmb_eq`), the leading-form matrix
`topMat` is therefore block diagonal for the predicate "the position is marked", and

* `ztop_det_native`: the leading form of `det N` is the product of the determinants of the marked
  and the private blocks of `topMat`;
* `ztop_adjugate_native`: the leading form, at the exact weight of the Cramer bound, of an adjugate
  entry between two marked positions is the determinant of the private block of `topMat` times the
  adjugate entry of its marked block.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing

section nativeTop

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm) (hr : 0 < r)
  (M : ℕ) {k : ℕ} (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
  (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)

/-- The native rows and columns. -/
noncomputable abbrev nRow (a : Fin k) : ℤ :=
  (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI a

/-- The native columns. -/
noncomputable abbrev nCol (a : Fin k) : ℤ :=
  (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC a

/-- The position `a` is marked: its potential is even. -/
def NMarked (a : Fin k) : Prop := pot r v (nRow (Bp := Bp) (Bm := Bm) (r := r) M hI a) % 2 = 0

noncomputable instance (a : Fin k) : Decidable (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI a) :=
  inferInstanceAs (Decidable (_ % 2 = 0))

/-- The potentials of the native matrix. -/
noncomputable abbrev nRho (a : Fin k) : ℤ := pot r v (nRow (Bp := Bp) (Bm := Bm) (r := r) M hI a)

/-- The potentials of the native matrix. -/
noncomputable abbrev nGamma (a : Fin k) : ℤ := pot r v (nCol (Cp := Cp) (Cm := Cm) (r := r) M hC a)

/-- The leading-form matrix of the native matrix. -/
noncomputable abbrev nTop : Matrix (Fin k) (Fin k) Lambda :=
  topMat (pivW r v) (nRho (v := v) M hI) (nGamma (v := v) M hC)
    (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
      (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC)

include d hr in
theorem nTop_blockDiag (a b : Fin k)
    (hab : NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI a ↔
      ¬ NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI b) :
    nTop (v := v) M hI hC a b = 0 := by
  have hpos := pot_orderEmb_eq d hr (2 * M + 1) hI hC b
  have h1 : (pot r v (nRow (Bp := Bp) (Bm := Bm) (r := r) M hI a) -
      pot r v (nCol (Cp := Cp) (Cm := Cm) (r := r) M hC b)) % 2 = 1 := by
    have hab' : (pot r v (nRow (Bp := Bp) (Bm := Bm) (r := r) M hI a) % 2 = 0) ↔
        ¬ (pot r v (nRow (Bp := Bp) (Bm := Bm) (r := r) M hI b) % 2 = 0) := hab
    have hpos' : pot r v (nRow (Bp := Bp) (Bm := Bm) (r := r) M hI b) =
        pot r v (nCol (Cp := Cp) (Cm := Cm) (r := r) M hC b) := hpos
    rw [← hpos']
    omega
  exact topEntry_odd r v _ _ h1

include d hr in
/-- **The leading form of `det N`.** -/
theorem ztop_det_native :
    ztop (pivW r v) (∑ a, nRho (v := v) M hI a - ∑ b, nGamma (v := v) M hC b)
      (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
        (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC).det =
      (blockOf (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)
          (nTop (v := v) M hI hC)).det *
        (blockOfNot (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)
          (nTop (v := v) M hI hC)).det := by
  refine (ztop_det (w := pivW r v) (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
    (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC) (nRho (v := v) M hI)
    (nGamma (v := v) M hC) (fun a b => entry_zdeg hr d.hv0 d.hv _ _)).trans ?_
  exact det_eq_of_blockDiag _ _ (nTop_blockDiag d hr M hI hC)

include d hr in
/-- **The leading form of a marked-to-marked adjugate entry.** -/
theorem ztop_adjugate_native {c i : Fin k}
    (hc : NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI c)
    (hi : NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI i) :
    ztop (pivW r v)
      (∑ a, nRho (v := v) M hI a - ∑ b, nGamma (v := v) M hC b - nRho (v := v) M hI i +
        nGamma (v := v) M hC c)
      ((Matrix.adjugate (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
        (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC)) c i) =
      (blockOfNot (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)
          (nTop (v := v) M hI hC)).det *
        (Matrix.adjugate (blockOf (NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI)
          (nTop (v := v) M hI hC))) ⟨c, hc⟩ ⟨i, hi⟩ := by
  refine (ztop_adjugate_entry (w := pivW r v) (nativeNΛ (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
    (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hI hC) (nRho (v := v) M hI)
    (nGamma (v := v) M hC) (fun a b => entry_zdeg hr d.hv0 d.hv _ _) c i).trans ?_
  exact adjugate_blockDiag _ _ (nTop_blockDiag d hr M hI hC) hc hi

end nativeTop

end SkewRibbonRecognition
