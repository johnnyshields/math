/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionParityTop
import SkewRibbonRecognition.Completion.SourceReductionKernelSource

/-!
# The leading form of the bordered matrix

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The actual source
blocks and endpoint records" and "The normalized mask budget"): the bordered matrix
`𝐌 = (h_{ℓ a - ℓ' b})` of the native lists and the ports has the potentials `pot` of its labels,
the ports of even potential `2 X_x`, `2 Y_y`.  Its entries have even pivot weight at most the cost,
so by `ztop_adjugate_parity` the part of exact weight of an adjugate entry between two even
vertices (the marked native vertices and all the ports) is the determinant of the odd block times
the adjugate entry of the even block of its leading form; the odd block is the private block of the
native matrix, with determinant `C^M` (`ztop_adjugate_bordered`).  The adjugate entries of the
even block of the leading form are the "marked leading-form cofactors" that the exact records
`leftRecord_c`, `rightRecord_c` of the source express through the cofactors of `T = JT_f(V)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section borderedTop

variable {r v s t : ℤ} {k : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
  {Bp Bm Cp Cm : Finset ℤ}

/-- The row labels of the bordered matrix of the lists and ports. -/
noncomputable def bRows (I : Finset ℤ) (hI : I.card = k) (r s : ℤ) (xs : m → ℕ) :
    Fin k ⊕ m → ℤ :=
  Sum.elim (fun i => I.orderEmbOfFin hI i) (fun x => r * (xs x : ℤ) + s)

/-- The column labels of the bordered matrix of the lists and ports. -/
noncomputable def bCols (C : Finset ℤ) (hC : C.card = k) (r t : ℤ) (ys : m → ℕ) :
    Fin k ⊕ m → ℤ :=
  Sum.elim (fun j => C.orderEmbOfFin hC j) (fun y => r * (ys y : ℤ) + t)

/-- The bordered matrix over `Λ`. -/
noncomputable def bMat (rl cl : Fin k ⊕ m → ℤ) : Matrix (Fin k ⊕ m) (Fin k ⊕ m) Lambda :=
  Matrix.of fun a b => hh (rl a - cl b)

variable (d : NativeData r v Bp Bm Cp Cm) (hr : 0 < r) (M : ℕ)
  {hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k}
  {hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k}
  (xs ys : m → ℕ) (hs0 : 0 ≤ s) (hs : s ≤ v) (ht0 : 0 ≤ t) (ht : t ≤ v)

/-- The row potentials of the bordered matrix. -/
noncomputable abbrev bRho (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (xs : m → ℕ) (s : ℤ) : Fin k ⊕ m → ℤ :=
  fun a => pot r v (bRows (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)) hI r s xs a)

/-- The column potentials of the bordered matrix. -/
noncomputable abbrev bGamma (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (ys : m → ℕ) (t : ℤ) : Fin k ⊕ m → ℤ :=
  fun a => pot r v (bCols (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hC r t ys a)

include d hr hs0 hs ht0 ht in
theorem bMat_parity (a : Fin k ⊕ m) :
    bRho (v := v) M hI xs s a % 2 = bGamma (v := v) M hC ys t a % 2 := by
  have hpos := pot_orderEmb_eq d hr (2 * M + 1) hI hC
  rcases a with i | x
  · simp only [bRho, bGamma, bRows, bCols, Sum.elim_inl]
    rw [hpos i]
  · simp only [bRho, bGamma, bRows, bCols, Sum.elim_inr]
    rw [pot_port hr d.hv hs0 hs, pot_port hr d.hv ht0 ht]
    omega

include d hr in
theorem bMat_graded (a b : Fin k ⊕ m) :
    ZDeg (pivW r v) (bRho (v := v) M hI xs s a - bGamma (v := v) M hC ys t b)
      (bMat (bRows (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)) hI r s xs)
        (bCols (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hC r t ys) a b) := by
  exact entry_zdeg hr d.hv0 d.hv _ _

end borderedTop

section borderedMain

variable {r v s t : ℤ} {k : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
  {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm) (hr : 0 < r) (M : ℕ)
  {hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k}
  {hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k}
  (xs ys : m → ℕ) (hs0 : 0 ≤ s) (hs : s ≤ v) (ht0 : 0 ≤ t) (ht : t ≤ v)

include d hr hs0 hs ht0 ht in
/-- **The odd block of the leading form of the bordered matrix is the private block of the native
matrix**, of determinant `C^M`. -/
theorem det_bordered_odd :
    (blockOfNot (EvenAt (bRho (v := v) M hI xs s))
      (topMat (pivW r v) (bRho (v := v) M hI xs s) (bGamma (v := v) M hC ys t)
        (bMat (bRows (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)) hI r s xs)
          (bCols (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hC r t ys)))).det =
      jtDet hh Bm Cm ^ M := by
  have hpar : ∀ x : m, EvenAt (bRho (v := v) M hI xs s) (Sum.inr x) := by
    intro x
    simp only [EvenAt, bRho, bRows, Sum.elim_inr]
    rw [pot_port hr d.hv hs0 hs]; omega
  have hbij : Function.Bijective
      (fun i : {i : Fin k // ¬ NMarked (r := r) (v := v) (Bp := Bp) (Bm := Bm) M hI i} =>
        (⟨Sum.inl i.1, i.2⟩ : {a : Fin k ⊕ m // ¬ EvenAt (bRho (v := v) M hI xs s) a})) := by
    constructor
    · intro i j h
      exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
    · rintro ⟨a, ha⟩
      rcases a with i | x
      · exact ⟨⟨i, ha⟩, rfl⟩
      · exact absurd (hpar x) ha
  let e := Equiv.ofBijective _ hbij
  rw [← Matrix.det_submatrix_equiv_self e]
  rw [← det_nTop_private d hr M hI hC]
  congr 1

include d hr hs0 hs ht0 ht in
/-- **The marked leading-form cofactors of the bordered matrix.**  For two even vertices `b`, `c`
of the bordered matrix (marked native vertices or ports), the part of exact weight of the
adjugate entry `(b, c)` is `C^M` times the adjugate entry of the even block of the leading form. -/
theorem ztop_adjugate_bordered {b c : Fin k ⊕ m}
    (hb : EvenAt (bRho (v := v) M hI xs s) b) (hc : EvenAt (bRho (v := v) M hI xs s) c) :
    ztop (pivW r v)
      (∑ a, bRho (v := v) M hI xs s a - ∑ a, bGamma (v := v) M hC ys t a -
        bRho (v := v) M hI xs s c + bGamma (v := v) M hC ys t b)
      ((Matrix.adjugate (bMat (bRows (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)) hI r s xs)
        (bCols (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hC r t ys))) b c) =
      jtDet hh Bm Cm ^ M *
        (Matrix.adjugate (blockOf (EvenAt (bRho (v := v) M hI xs s))
          (topMat (pivW r v) (bRho (v := v) M hI xs s) (bGamma (v := v) M hC ys t)
            (bMat (bRows (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)) hI r s xs)
              (bCols (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) hC r t ys)))))
          ⟨b, hb⟩ ⟨c, hc⟩ := by
  rw [ztop_adjugate_parity _ (bRho (v := v) M hI xs s) (bGamma (v := v) M hC ys t)
    (fun a b => bMat_graded d hr M xs ys a b) (fun a b => EvenW.hh _)
    (bMat_parity d hr M xs ys hs0 hs ht0 ht) hb hc]
  rw [det_bordered_odd d hr M xs ys hs0 hs ht0 ht]

end borderedMain

end SkewRibbonRecognition
