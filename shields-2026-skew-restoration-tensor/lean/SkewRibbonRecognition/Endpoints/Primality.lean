-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/Primality.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/Primality.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/Primality.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The primality step of the endpoint splice

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

From `κ_B s_S = κ_D s_T`, with `s_S` and `s_T` irreducible elements of the unique factorization
domain `Λ`, neither dividing the corner on the opposite side, the two Schur functions are
associates.  A skew Schur function of a connected diagram is irreducible
(`SkewGluing.barekatIrreducibility`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

/-- Cross-multiplication with irreducible, non-dividing sides gives associates. -/
theorem associated_of_cross_mul {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {kB kD s t : R} (hs : Irreducible s) (ht : Irreducible t)
    (hcross : kB * s = kD * t) (hsD : ¬ s ∣ kD) (htB : ¬ t ∣ kB) : Associated s t := by
  have hsp : Prime s := hs.prime
  have htp : Prime t := ht.prime
  have h1 : s ∣ kD * t := ⟨kB, by rw [← hcross]; ring⟩
  have h2 : t ∣ kB * s := ⟨kD, by rw [hcross]; ring⟩
  have hst : s ∣ t := (hsp.dvd_or_dvd h1).resolve_left hsD
  have hts : t ∣ s := (htp.dvd_or_dvd h2).resolve_left htB
  exact associated_of_dvd_dvd hst hts

end SkewRibbonRecognition.Endpoints
