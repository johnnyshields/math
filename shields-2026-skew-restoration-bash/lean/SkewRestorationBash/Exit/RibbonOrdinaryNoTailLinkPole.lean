/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkLower

/-!
# The gauge-conjugated window inverse as regular part plus pole

For a live window the normalized inverse is the image of a lower-field matrix `Bt` (the
conjugated minor inverse) plus the corner coefficient \(D_{bt}\) times the image of a lower-field
tensor `Tt` (the conjugated embedded tensor of the pole column and row).
-/

open scoped Matrix

namespace SkewRestorationBash

section Pole

variable {ι s L K : Type*} [DecidableEq ι] [Fintype ι] [Fintype s] [DecidableEq s]
  [Field L] [Field K]

/-- The pole split of the gauge-conjugated window inverse. -/
theorem live_window_pole_split (f : L →+* K) (Glow : (Matrix ι ι L)ˣ) (G : (Matrix ι ι K)ˣ)
    (hG : G = Units.map f.mapMatrix.toMonoidHom Glow)
    (rows cols : s ↪ ι) (A D : Matrix s s K)
    (hAD : A * D = 1) (hDA : D * A = 1) (top bot : s) (hc : D bot top ≠ 0)
    (Mlow : Matrix {i // i ≠ top} {j // j ≠ bot} L) (hM : Mlow.map f = minorOf A top bot)
    (acol : {i // i ≠ top} → L) (hacol : ∀ i, f (acol i) = A i bot)
    (arow : {j // j ≠ bot} → L) (harow : ∀ j, f (arow j) = A top j) :
    ∃ (Nlow : Matrix {j // j ≠ bot} {i // i ≠ top} L) (u v : s → L),
      u bot = 1 ∧ v top = 1 ∧
      (∀ j, f (u j) = poleCol top bot A (minorInverse D top bot) j) ∧
      (∀ i, f (v i) = poleRow top bot A (minorInverse D top bot) i) ∧
      Nlow.map f = minorInverse D top bot ∧
      normalizedInverse G (embeddedNegativeInverse rows cols D) =
        (normalizedInverse Glow
          (embeddedNegativeInverse (rowsWithout rows top) (colsWithout cols bot) Nlow)).map f +
          D bot top •
            (normalizedInverse Glow
              (embeddedNegativeInverse rows cols (Matrix.vecMulVec u v))).map f := by
  obtain ⟨Nlow, u, v, hu, hv, hfu, hfv, hN, hsplit⟩ := embed_split f rows cols A D hAD hDA top bot hc Mlow hM acol
    hacol arow harow
  refine ⟨Nlow, u, v, hu, hv, hfu, hfv, hN, ?_⟩
  rw [hsplit, normalizedInverse_add, normalizedInverse_smul, hG, normalizedInverse_map,
    normalizedInverse_map]

end Pole

end SkewRestorationBash
