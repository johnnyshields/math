/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleRawAffine

/-!
# Responses of a context at its first column

The physical raws are the variables `h_i` (`i ≥ 1`) of `Λ = ℚ[h_1, h_2, …]` with `h_0 = 1` and
`h_i = 0` for `i < 0`.  A board is a pair of complete lists; its whole `s` is the determinant of
`(h_{x - y})` over the sorted lists.  The corner splice puts the second board after the first, and
the response of a head `B` in the context `K` is `Ψ_K(B) = (-1)^{r(K)} s_{K⋆B} / (κ_K s_B)`; a genuine
unit has response `-χ_K` and absence has response `0`.  Distinct cases of head are distinguished
when `χ_K ≠ 0`.
-/

namespace SkewRestorationBash

namespace Faithful

open MvPolynomial

/-- `h_d`: zero below `0`, one at `0`, the variable `h_d` above. -/
noncomputable def rawE : ℤ → MvPolynomial ℕ ℚ := fun d =>
  if d < 0 then 0 else if d = 0 then 1 else X d.toNat

/-- The whole of a board of complete lists: the determinant of `(h_{x-y})` over the sorted lists
(zero when the lists have different sizes). -/
noncomputable def whole (X Y : Finset ℤ) : MvPolynomial ℕ ℚ :=
  if h : X.card = Y.card then
    (PeriodBand.rawMatrix rawE (X.orderEmbOfFin rfl) (Y.orderEmbOfFin h.symm)).det
  else 0

/-- The row list of the corner splice `A ⋆ B` at the seam `NA`. -/
def spliceRows (XA XB : Finset ℤ) (NA : ℤ) : Finset ℤ :=
  XA.erase NA ∪ XB.image (fun x => NA + x)

/-- The column list of the corner splice `A ⋆ B` at the seam `NA`. -/
def spliceCols (YA YB : Finset ℤ) (NA : ℤ) : Finset ℤ :=
  YA ∪ (YB.erase 0).image (fun y => NA + y)

/-- The response of a positive head `B` in the context `K`, with `κ` the signed top coefficient
of `K`'s whole and `r` its rank, in the field of fractions. -/
noncomputable def responsePos (sK κK sKB sB : MvPolynomial ℕ ℚ) (r : ℕ) :
    FractionRing (MvPolynomial ℕ ℚ) :=
  (-1) ^ r * (algebraMap _ _ sKB) / (algebraMap _ _ κK * algebraMap _ _ sB)

/-- Absence versus a genuine unit: the responses `0` and `-χ_K` differ when `χ_K ≠ 0`, that is when
`s_K` and the signed top coefficient `κ_K` of `K` are nonzero (the paper asserts `κ_K ≠ 0` for a
true window and `∂_{h_S} s_B = (-1)^{r(B)-1} κ_B ≠ 0`). -/
theorem response_absence_ne_unit {F : Type*} [Field F] (sK κK : F) (hs : sK ≠ 0) (hκ : κK ≠ 0) :
    (0 : F) ≠ -(sK / κK) := by
  intro h
  have : sK / κK = 0 := neg_eq_zero.mp h.symm
  rcases div_eq_zero_iff.mp this with h1 | h1
  · exact hs h1
  · exact hκ h1

end Faithful

end SkewRestorationBash
