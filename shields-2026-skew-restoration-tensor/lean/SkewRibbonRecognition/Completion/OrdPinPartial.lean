-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinPartial.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinPartial.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinPartial.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinChain
import SkewRibbonRecognition.Completion.OrdPinLift

/-!
# An outside derivative of the antitranspose, transported by `φ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: `φ` sends the outside
denominator coordinate `x_{g'}` of `L.anti` to `ε x_{p'} / R_0`, with `p'` the outside numerator
coordinate of `L` at the same position, and sends every other coordinate to something with
vanishing `∂_{p'}`.  Hence `∂_{p'} (φ f) = (ε / R_0) φ(∂_{g'} f)`.

* `D_phiGen`, `phi_partial_outside`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Classical

noncomputable local instance (priority := 2000) oreAlgPart {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

theorem D_negpow (D : Derivation ℚ (CoordField (LandingCoords L)) (CoordField (LandingCoords L)))
    (n : ℕ) : D ((-1 : CoordField (LandingCoords L)) ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih]
    have : D (-1 : CoordField (LandingCoords L)) = 0 := by
      rw [Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
    simp [this]

theorem D_term (hD : True) (p' : OutsideP L.μ.E L.μ.width) (e : CoordField (LandingCoords L))
    (he : partialField (landingPC L p') e = 0) (j : LandingCoords L) (R0 : CoordField (LandingCoords L))
    (hR : partialField (landingPC L p') R0 = 0) :
    partialField (landingPC L p') (e * landingX L j / R0) =
      e / R0 * (if landingPC L p' = j then 1 else 0) := by
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_inv, hR, he]
  unfold landingX
  rw [partialField_coordElt]
  simp only [smul_eq_mul, smul_zero, mul_zero, zero_add, add_zero]
  ring

/-- Every coordinate of `L.anti` goes to something whose `∂_{p'}` is `ε / R_0` at the matching
outside denominator coordinate and `0` elsewhere. -/
theorem D_phiGen (hW : L.μ.W.Nonempty) (s t : ℕ) (g' : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width)
    (c : LandingCoords (L.anti hW)) :
    partialField (landingPC L (antiGtoP hW g')) (phiGen hW s t c) =
      if c = landingGC (L.anti hW) g' then
        (-1) ^ ((g'.val - (s : ℤ)).natAbs) / landingX L (.inr (.inr (.inl (.inl s)))) else 0 := by
  have hR : partialField (landingPC L (antiGtoP hW g')) (landingX L (.inr (.inr (.inl (.inl s))))) = 0 := by
    unfold landingX; rw [partialField_coordElt]; simp [landingPC]
  have he : ∀ n : ℕ, partialField (landingPC L (antiGtoP hW g'))
      ((-1 : CoordField (LandingCoords L)) ^ n) = 0 := fun n => D_negpow _ n
  have hne : ∀ (e : CoordField (LandingCoords L)), partialField (landingPC L (antiGtoP hW g')) e = 0 →
      ∀ j : LandingCoords L, landingPC L (antiGtoP hW g') ≠ j →
      partialField (landingPC L (antiGtoP hW g')) (e * landingX L j / landingX L (.inr (.inr (.inl (.inl s))))) = 0 := by
    intro e he' j hj
    rw [D_term trivial _ e he' j _ hR, if_neg hj, mul_zero]
  rcases c with ((p | g) | ⟨a, p | g⟩ | ((k | k) | m))
  · rw [if_neg (by simp [landingGC])]
    simp only [phiGen]
    exact hne _ (he _) _ (by simp [landingPC])
  · simp only [phiGen]
    by_cases hg : g = g'
    · subst hg
      rw [if_pos (by simp [landingGC]), D_term trivial _ _ (he _) _ _ hR,
        if_pos (by simp [landingPC])]
      simp
    · rw [if_neg (by simp [landingGC, hg])]
      rw [D_term trivial _ _ (he _) _ _ hR, if_neg, mul_zero]
      intro h
      apply hg
      have := congrArg (fun z => match z with | .inl (.inl q) => q.val | _ => 0) h
      simp [landingPC] at h
      exact antiGtoP_injective hW (Subtype.ext (by simpa [antiGtoP] using congrArg Subtype.val h.symm))
  · rw [if_neg (by simp [landingGC])]
    simp only [phiGen]
    exact hne _ (he _) _ (by simp [landingPC])
  · rw [if_neg (by simp [landingGC])]
    simp only [phiGen]
    exact hne _ (he _) _ (by simp [landingPC])
  · rw [if_neg (by simp [landingGC])]
    simp only [phiGen]
    split_ifs
    · rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hR, he]; simp
    · exact hne _ (he _) _ (by simp [landingPC])
  · rw [if_neg (by simp [landingGC])]
    simp only [phiGen]
    split_ifs
    · unfold landingX; rw [partialField_coordElt]; simp [landingPC]
    · exact hne _ (he _) _ (by simp [landingPC])
  · rw [if_neg (by simp [landingGC])]
    simp only [phiGen]
    split_ifs
    · unfold landingX; rw [partialField_coordElt]; simp [landingPC]
    · exact hne _ (he _) _ (by simp [landingPC])

/-- **`∂_{p'} (φ f) = (ε / R_0) · φ (∂_{g'} f)`.** -/
theorem phi_partial_outside (hW : L.μ.W.Nonempty) (s t : ℕ)
    (g' : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width) (f : CoordField (LandingCoords (L.anti hW))) :
    partialField (landingPC L (antiGtoP hW g')) (phiAnti hW s t f) =
      ((-1) ^ ((g'.val - (s : ℤ)).natAbs) / landingX L (.inr (.inr (.inl (.inl s))))) *
        phiAnti hW s t (partialField (landingGC (L.anti hW) g') f) := by
  obtain ⟨S, hS⟩ := chain_rule (phiAnti hW s t) (partialField (landingPC L (antiGtoP hW g'))) f
  have hT := hS (insert (landingGC (L.anti hW) g') S) (Finset.subset_insert _ _)
  rw [hT]
  simp only [phi_coordElt, D_phiGen]
  rw [Finset.sum_eq_single_of_mem (landingGC (L.anti hW) g') (Finset.mem_insert_self _ _)]
  · rw [if_pos rfl]; ring
  · intro c _ hc; rw [if_neg hc, mul_zero]

end SkewRibbonRecognition.Comparison
