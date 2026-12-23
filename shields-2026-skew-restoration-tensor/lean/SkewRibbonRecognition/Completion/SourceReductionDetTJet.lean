-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionDetTJet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionDetTJet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionDetTJet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionCoarseJet

/-!
# The determinant `det 𝖳` and the scalar `e = η det 𝖳` as weight jets

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star`: the cleared coarse
matrix `coarseGm` has determinant a jet of weight `∑ 2 xs - ∑ 2 ys` (`coarseGm_det_jet`), and
`det 𝖳 = A⁻ᵐ det coarseGm` (`natT_det_clear`), so `e = η det 𝖳` has the cleared form
`e · A^m · B = ± A · det coarseGm` (`eEta_detT_clear`) with `A = G_0`, `B = jtDet Bp Cp`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section detTJet

variable {m : Type*} [Fintype m] [DecidableEq m]
  {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Bp) (ht0 : 0 ≤ t) (ht : t ≤ v) (htp : t ∉ Cp)
  (xs ys : m → ℕ)

include d hs0 hs hsp ht0 ht htp in
/-- **The cleared coarse determinant is a jet** of weight `∑ 2 xs - ∑ 2 ys`. -/
theorem coarseGm_det_jet {L0 e : ℤ} (hL : 0 < L0) (he1 : v < e) (n : ℕ+)
    (hn : (n : ℤ) = r * L0 + e) :
    Jet (pivW r v) (dh n) (∑ a, 2 * (xs a : ℤ) - ∑ b, 2 * (ys b : ℤ)) (2 * L0 + 2)
      (coarseGm r Bp Bm Cp Cm s t xs ys).det :=
  Jet.det _ (fun a => 2 * (xs a : ℤ)) (fun b => 2 * (ys b : ℤ))
    (fun a b => coarseGm_jet d hs0 hs hsp ht0 ht htp xs ys hL he1 n hn a b)

/-- **`det 𝖳` cleared:** `A^m det 𝖳 = det coarseGm` over the fraction ring. -/
theorem natT_det_clear (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (s t : ℤ) (xs ys : m → ℕ)
    (hA : insG hh r Bp Bm Cp Cm s t 0 ≠ 0) :
    algebraMap Lambda (FractionRing Lambda) (insG hh r Bp Bm Cp Cm s t 0) ^ Fintype.card m *
        (natT hΛ r Bp Bm Cp Cm xs ys s t).det =
      algebraMap Lambda (FractionRing Lambda) (coarseGm r Bp Bm Cp Cm s t xs ys).det := by
  have hA' : algebraMap Lambda (FractionRing Lambda) (insG hh r Bp Bm Cp Cm s t 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2 hA
  rw [natT_eq, Matrix.det_smul, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hA'),
    one_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- **`e = η det 𝖳` cleared:** `e · A^m · B = (-1)^k · A · det coarseGm`, `A = G_0`,
`B = jtDet Bp Cp`, `k = α_s + α_t`. -/
theorem eEta_detT_clear (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (s t : ℤ) (xs ys : m → ℕ)
    (hA : insG hh r Bp Bm Cp Cm s t 0 ≠ 0) (hB : jtDet hΛ Bp Cp ≠ 0) :
    nativeEta hΛ r Bp Bm Cp Cm s t * (natT hΛ r Bp Bm Cp Cm xs ys s t).det *
        (algebraMap Lambda (FractionRing Lambda) (insG hh r Bp Bm Cp Cm s t 0) ^ Fintype.card m *
          jtDet hΛ Bp Cp) =
      (-1) ^ ((Bp.filter (· < s)).card + (Cp.filter (· < t)).card) *
        (algebraMap Lambda (FractionRing Lambda) (insG hh r Bp Bm Cp Cm s t 0) *
          algebraMap Lambda (FractionRing Lambda) (coarseGm r Bp Bm Cp Cm s t xs ys).det) := by
  have h := natT_det_clear (m := m) r Bp Bm Cp Cm s t xs ys hA
  unfold nativeEta
  rw [insG_hΛ_eq, ← h]
  field_simp

end detTJet

end SkewRibbonRecognition
