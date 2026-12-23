-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/StationaryPrefix.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/StationaryPrefix.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/StationaryPrefix.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.Crossing
import SkewRibbonRecognition.Children.FiniteMultiplication

/-!
# The ungraded prefixes `C(a, D)` and `J_b` of the stationary packet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: "use the ungraded
complete prefixes `C(a,D) = -∑_{j-k=D, k≥a} Δ𝒜(j,k)`, `J_b = ∑_D C(b,D) H_{D+b-1}`".

* `jPrefix`: `J_b` from a keyed array and a letter sequence.
* `jPrefix_one_of_...` are not stated here; the identification of `J_b` with the top coefficient
  of `D = G[HC]_{<M} - C[HG]_{<M}` is the next module.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewRibbonRecognition.Comparison

variable {R : Type*} [CommRing R]

/-- `J_b = ∑_D C(b, D) H_{D+b-1}`, the letters being extended by zero below degree zero. -/
def jPrefix (A : ℤ → ℤ → R) (M : ℕ) (H : ℕ → R) (b : ℕ) : R :=
  ∑ D ∈ boxDist (M : ℤ),
    keyedPrefix A (M : ℤ) (b : ℤ) D * (if 0 ≤ D + b - 1 then H (D + b - 1).toNat else 0)

theorem jPrefix_congr (A A' : ℤ → ℤ → R) (M : ℕ) (H : ℕ → R) (b : ℕ)
    (h : ∀ j k, A j k = A' j k) : jPrefix A M H b = jPrefix A' M H b := by
  unfold jPrefix keyedPrefix
  simp only [h]

theorem jPrefix_zero (M : ℕ) (H : ℕ → R) (b : ℕ) : jPrefix (fun _ _ => (0 : R)) M H b = 0 := by
  unfold jPrefix keyedPrefix
  simp

end SkewRibbonRecognition
