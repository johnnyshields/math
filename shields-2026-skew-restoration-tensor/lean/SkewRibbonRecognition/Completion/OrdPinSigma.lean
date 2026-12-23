-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinSigma.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinSigma.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinSigma.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinFactor
import SkewRibbonRecognition.Completion.OrdPinPhiPos

/-!
# The coordinate homomorphism of the antitranspose, in factored form

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: each generator image
`phiGen c` is a rational sign times `x_{σ c} · x_{c0}^{-e c}` (and `x_{c0}^{-1}` at the clock
slot), with `σ` injective.  This is the form to which `factorAeval_injective` applies.

* `phiSigma`, `phiExp`, `phiSign`, `phiSigma_injective`, `phiGen_eq`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

section Embed

variable {ι : Type*} [DecidableEq ι] (c0 : ι) (e : ι → ℕ)

theorem scalEmb_scalInv : scalEmb c0 (scalInv c0) =
    (algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) (X c0))⁻¹ := by
  have h := congrArg (scalEmb c0) (scalInv_mul c0)
  rw [map_mul, scalEmb_algebraMap, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem scalEmb_scalHom_X (i : ι) : scalEmb c0 (scalHom c0 e (X i)) =
    if i = c0 then (algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) (X c0))⁻¹
    else algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) (X i) *
      ((algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) (X c0))⁻¹) ^ e i := by
  rw [scalHom_X]
  split_ifs with h
  · exact scalEmb_scalInv c0
  · rw [map_mul, scalEmb_algebraMap, map_pow, scalEmb_scalInv]

end Embed

section Sigma

open Classical

variable {L : LandingData}

/-- The target coordinate of `phiGen c`. -/
noncomputable def phiSigma (hW : L.μ.W.Nonempty) (s t : ℕ) :
    LandingCoords (L.anti hW) → LandingCoords L
  | .inl (.inl p) => .inl (.inr (antiPtoG hW p))
  | .inl (.inr g) => .inl (.inl (antiGtoP hW g))
  | .inr (.inl (a, .inl p)) => .inr (.inl (a, .inr (antiPtoG hW p)))
  | .inr (.inl (a, .inr g)) => .inr (.inl (a, .inl (antiGtoP hW g)))
  | .inr (.inr (.inl (.inl k))) =>
      if k = t then .inr (.inr (.inl (.inl s))) else .inr (.inr (.inl (.inr k)))
  | .inr (.inr (.inl (.inr k))) =>
      if k = s then .inr (.inr (.inl (.inr t))) else .inr (.inr (.inl (.inl k)))
  | .inr (.inr (.inr m)) => .inr (.inr (.inr m))

/-- The power of `x_{c0}^{-1}` attached to a target coordinate. -/
noncomputable def phiExp (L : LandingData) (t : ℕ) : LandingCoords L → ℕ := fun c =>
  if c = .inr (.inr (.inl (.inr t))) ∨ c = .inr (.inr (.inr 0)) then 0 else 1

/-- The rational sign of `phiGen c`. -/
noncomputable def phiSign (hW : L.μ.W.Nonempty) (s t : ℕ) : LandingCoords (L.anti hW) → ℚ :=
  fun c =>
    let ε : ℤ → ℚ := fun a => (-1) ^ ((a - s).natAbs)
    match c with
    | .inl (.inl p) => ε p.val
    | .inl (.inr g) => ε g.val
    | .inr (.inl (a, .inl p)) => ε (((L.M : ℤ) - a.val) * L.μ.period.toNat + p.val)
    | .inr (.inl (a, .inr g)) => ε (((L.M : ℤ) - a.val) * L.μ.period.toNat + g.val)
    | .inr (.inr (.inl (.inl k))) => if k = t then ε t else ε k
    | .inr (.inr (.inl (.inr k))) => if k = s then 1 else ε k
    | .inr (.inr (.inr m)) => if m = 0 then 1 else (-1) ^ (m * L.μ.period.toNat)

theorem phiSign_ne_zero (hW : L.μ.W.Nonempty) (s t : ℕ) (c : LandingCoords (L.anti hW)) :
    phiSign hW s t c ≠ 0 := by
  rcases c with ((p | g) | ⟨a, p | g⟩ | ((k | k) | m)) <;>
    simp only [phiSign] <;> (try split_ifs) <;> simp

theorem phiSigma_injective (hW : L.μ.W.Nonempty) (s t : ℕ) :
    Function.Injective (phiSigma hW s t) := by
  intro c d h
  rcases c with ((p | g) | ⟨a, p | g⟩ | ((k | k) | m)) <;>
  rcases d with ((p' | g') | ⟨a', p' | g'⟩ | ((k' | k') | m')) <;>
    simp only [phiSigma] at h <;> (try split_ifs at h) <;>
    first
    | (exfalso; revert h; simp; done)
    | skip
  all_goals first
    | (simp_all [(antiPtoG_injective hW).eq_iff, (antiGtoP_injective hW).eq_iff]; done)
    | (exfalso; have h2 := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2; cases h2)
    | (obtain ⟨rfl, h2⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
       have := antiPtoG_injective hW (Sum.inr.inj h2); subst this; rfl)
    | (obtain ⟨rfl, h2⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
       have := antiGtoP_injective hW (Sum.inl.inj h2); subst this; rfl)
    | skip
  all_goals first
    | (simp_all [(antiPtoG_injective hW).eq_iff, (antiGtoP_injective hW).eq_iff]; done)
    | exact Prod.ext (Prod.mk.inj h).1 (Sum.inr.inj (Prod.mk.inj h).2 ▸ rfl)
    | skip

private theorem alg_neg_pow {F : Type*} [Field F] [Algebra ℚ F] (n : ℕ) :
    algebraMap ℚ F ((-1 : ℚ) ^ n) = (-1) ^ n := by
  rw [map_pow, map_neg, map_one]

theorem phiGen_eq (hW : L.μ.W.Nonempty) (s t : ℕ) (c : LandingCoords (L.anti hW)) :
    phiGen hW s t c = algebraMap ℚ (CoordField (LandingCoords L)) (phiSign hW s t c) *
      scalEmb (.inr (.inr (.inl (.inl s))) : LandingCoords L)
        (scalHom (.inr (.inr (.inl (.inl s))) : LandingCoords L) (phiExp L t)
          (X (phiSigma hW s t c))) := by
  rw [scalEmb_scalHom_X]
  rcases c with ((p | g) | ⟨a, p | g⟩ | ((k | k) | m))
  all_goals try (simp [phiGen, phiSign, phiSigma, phiExp, landingX, coordElt, div_eq_mul_inv, mul_assoc]; done)
  · by_cases hk : k = t <;>
      simp [hk, phiGen, phiSign, phiSigma, phiExp, landingX, coordElt, div_eq_mul_inv, mul_assoc]
  · by_cases hk : k = s <;>
      simp [hk, phiGen, phiSign, phiSigma, phiExp, landingX, coordElt, div_eq_mul_inv, mul_assoc]
  · by_cases hm : m = 0 <;>
      simp [hm, phiGen, phiSign, phiSigma, phiExp, landingX, coordElt, div_eq_mul_inv, mul_assoc]

end Sigma

end SkewRibbonRecognition.Comparison
