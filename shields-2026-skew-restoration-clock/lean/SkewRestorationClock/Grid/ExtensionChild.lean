/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.CoarseIndependent
import SkewRestorationClock.Grid.Extension

/-!
# `lem:extension` for a coarse child with independent letters

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`).  `lem_extension_of_child` is `lem_extension_core` with the flags `Y_c`, `X_c`
the supports of the words of a profile `P` of the coarse child and the coarse letters
`c = coarseLetters φ`, `φ : Λ → K` injective (independence of the `c_j`).  The cardinality of the
flags and the nonsingularity of the coarse square are then proved (`card_zetaFlags`,
`card_xiFlags`, `coarseNonsingular_of_injective`) and no longer hypotheses; what remains is
`StripShape`, the consequences of `lem:strip` for the trial.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators PowerSeries

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- **`lem:extension` for a coarse child of independent letters.** -/
theorem lem_extension_of_child {p : ℕ} (hp : p ≠ 0) {a l w s t : ℕ} (ha : 0 < a) (ht : t < p)
    (hs : s < p) (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (he : (a + l) * p + w ≤ m) (hcut : IsCut L ((a + l) * p + w + 1)) {uT : K⟦X⟧}
    (hT0 : constantCoeff uT = 1) {τ₁ τ₂ : Bool} {n : ℕ} (P : Profile n) {φ : Lambda →+* K}
    (hφ : Function.Injective φ) {lc : K⟦X⟧} {a₀ b₀ : K} (hlc : constantCoeff lc = 1)
    (hsh : StripShape H uT (holeAt C I) p s t a l w τ₁ τ₂ (zetaFlags P) (xiFlags P)
      (coarseLetters φ) lc a₀ b₀)
    (hbelow : GriddedBelow p (a * p) (unitU m L H * uT⁻¹)) :
    GriddedBelow p ((a + l) * p + w + 1) (unitU m L H * uT⁻¹) :=
  lem_extension_core hp ha ht hs hL h0 he hcut hT0
    ((card_zetaFlags P).trans (card_xiFlags P).symm) (coarseNonsingular_of_injective P hφ) hlc
    hsh hbelow

end SkewRestorationClock.Grid
