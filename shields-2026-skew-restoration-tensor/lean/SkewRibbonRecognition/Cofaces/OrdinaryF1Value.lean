-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1Value.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1Value.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1Value.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryF1Eval
import SkewRibbonRecognition.Cofaces.LandingF1Ord
import SkewRibbonRecognition.Cofaces.LandingFirstOrd
import SkewRibbonRecognition.Cofaces.OrdinaryLandingRows

/-!
# The ordinary first response at a numerator input, evaluated at a point of a field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`, `ph:ordinary-zero`): at a numerator
input `p` of an ordinary landing with `p - δ` a private row, the first response is
`-cf_{p-δ} / cf_{r+s}` for the left coframe of `J` over the wave-free alphabet.  Written as
`pp / qq` with polynomials in the coordinates, it satisfies, at every point of a field with
`G'(0) ≠ 0` and invertible rotated proper matrix,
`-cf_{p-δ}(point) · ev qq = ev pp · cf_{r+s}(point)`.

* `cfR`, `cfR_map`: the left coframe over a commutative ring and its compatibility with ring maps
  into fields.
* `landingF₁_inl_ordinary_eval`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix
open scoped Matrix

section Gen

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The left coframe of a profile over a commutative ring of letters. -/
noncomputable def cfR (hR : ℤ → R) (P : Profile n) (x : ℤ) : R :=
  open Classical in
  if x = P.xi 0 then 1
  else if hx : ∃ j : Fin n, P.xi j.succ = x then
    -(((jtK hR (properRows P.rotate) (properCols P.rotate))⁻¹ *ᵥ
      fun i => hR (properRows P.rotate i)) (Fin.rev hx.choose))
  else 0

/-- **The left coframe over a ring commutes with ring maps into fields**, when the rotated proper
matrix is invertible. -/
theorem cfR_map {F : Type*} [Field F] (ψ : R →+* F) (hR : ℤ → R) (P : Profile n)
    (hdet : IsUnit (jtK hR (properRows P.rotate) (properCols P.rotate)).det) (x : ℤ) :
    ψ (cfR hR P x) = cfK (fun m => ψ (hR m)) P x := by
  classical
  set T := jtK hR (properRows P.rotate) (properCols P.rotate) with hT
  set b : Fin n → R := fun i => hR (properRows P.rotate i) with hb
  set y : Fin n → R := T⁻¹ *ᵥ b with hy
  set T' := jtK (fun m => ψ (hR m)) (properRows P.rotate) (properCols P.rotate) with hT'
  have hTT' : T' = ψ.mapMatrix T := by ext i j; simp [hT', hT, jtK]
  have hdet' : IsUnit T'.det := by
    rw [hTT', ← RingHom.map_det]; exact hdet.map ψ
  have hTy : T *ᵥ y = b := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hsol : T' *ᵥ (fun j => ψ (y j)) = fun i => ψ (b i) := by
    funext i
    have := congrFun hTy i
    have h2 := congrArg ψ this
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul] at h2 ⊢
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hT', hT, jtK]
  have hyψ : (fun j => ψ (y j)) = T'⁻¹ *ᵥ fun i => ψ (b i) := by
    rw [← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet', Matrix.one_mulVec]
  unfold cfR cfK
  by_cases h0 : x = P.xi 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    by_cases hx : ∃ j : Fin n, P.xi j.succ = x
    · rw [dif_pos hx, dif_pos hx, map_neg]
      unfold cofaceGK
      congr 1
      have := congrFun hyψ (Fin.rev hx.choose)
      simp only [hy] at this
      exact this
    · rw [dif_neg hx, dif_neg hx, map_zero]

end Gen

section Landing

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- **The ordinary response at a numerator input commutes with evaluation.** -/
theorem landingF₁_inl_ordinary_eval (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hxX : p.val - L.δ ∈ betaX L.μ.E) {K : Type*} [Field K]
    (ev : MvPolynomial (LandingCoords L) ℚ →+* K)
    (hG : (chartBaseG L (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat).coeff 0 ≠ 0)
    (hdetK : (jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
      (properRows (cellProfile L.μ.E).2.rotate)
      (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0)
    (pp qq : MvPolynomial (LandingCoords L) ℚ)
    (hpq : landingF₁ L s.toNat t.toNat σ (.inl p) =
      algebraMap _ (CoordField (LandingCoords L)) pp /
        algebraMap _ (CoordField (LandingCoords L)) qq) (hq : qq ≠ 0) :
    -cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
        (cellProfile L.μ.E).2 (p.val - L.δ) * ev qq =
      ev pp * cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
        (cellProfile L.μ.E).2 (L.μ.period + s) := by
  classical
  obtain ⟨R, _, f, φ, ι, hR, hf, e1, e2, hfR, hφR, hunit, -⟩ :=
    letter_localization s.toNat t.toNat ev hG
  set P := (cellProfile L.μ.E).2 with hP
  have hφ' : (fun m => φ (hR m)) = pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat :=
    funext hφR
  have hf' : (fun m => f (hR m)) = landingBaseAlphabet L s.toNat t.toNat := funext hfR
  have hdetR : IsUnit (jtK hR (properRows P.rotate) (properCols P.rotate)).det := by
    refine hunit _ ?_
    rw [RingHom.map_det]
    have : φ.mapMatrix (jtK hR (properRows P.rotate) (properCols P.rotate)) =
        jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
          (properRows P.rotate) (properCols P.rotate) := by
      ext i j; simp [jtK, ← hφR]
    rw [this]; exact hdetK
  have hA := cfR_map f hR P hdetR (p.val - L.δ)
  have hB := cfR_map f hR P hdetR (L.μ.period + s)
  have hA' := cfR_map φ hR P hdetR (p.val - L.δ)
  have hB' := cfR_map φ hR P hdetR (L.μ.period + s)
  rw [hf'] at hA hB
  rw [hφ'] at hA' hB'
  have hF := landingF₁_inl_ordinary hc hW hph σ p hb1 hb2
  rw [if_pos hxX] at hF
  have hBne := base_cfK_ne_zero hc hW hph (rowSucc_mem_betaX hc hph hW)
  have hqne : algebraMap (MvPolynomial (LandingCoords L) ℚ) (CoordField (LandingCoords L)) qq ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (LandingCoords L) ℚ) _)).mpr hq
  rw [hF] at hpq
  have key : -(f (cfR hR P (p.val - L.δ))) *
      algebraMap (MvPolynomial (LandingCoords L) ℚ) (CoordField (LandingCoords L)) qq =
      algebraMap (MvPolynomial (LandingCoords L) ℚ) (CoordField (LandingCoords L)) pp *
        f (cfR hR P (L.μ.period + s)) := by
    rw [hA, hB]
    rw [div_eq_div_iff hBne hqne] at hpq
    linear_combination hpq
  have keyR : -(cfR hR P (p.val - L.δ)) * ι qq = ι pp * cfR hR P (L.μ.period + s) := by
    apply hf
    simp only [map_mul, map_neg]
    have h1 : f (ι qq) = algebraMap _ _ qq := by rw [← e1]; rfl
    have h2 : f (ι pp) = algebraMap _ _ pp := by rw [← e1]; rfl
    rw [h1, h2]
    exact key
  have := congrArg φ keyR
  simp only [map_mul, map_neg] at this
  have h3 : φ (ι qq) = ev qq := by rw [← e2]; rfl
  have h4 : φ (ι pp) = ev pp := by rw [← e2]; rfl
  rw [h3, h4, hA', hB'] at this
  exact this

end Landing

end SkewRibbonRecognition
