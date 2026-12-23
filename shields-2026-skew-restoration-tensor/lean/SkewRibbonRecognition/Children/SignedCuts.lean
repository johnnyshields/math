-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SignedCuts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SignedCuts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SignedCuts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.Defs

/-!
# The cut children of the signed terminal comparison

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "The signed terminal comparison"
(`app:boundary`, `ge:terminal-signed`): the complete child cuts `ge:eq:signed-cuts` and their two
word comparisons `ge:eq:signed-W`, `ge:eq:signed-G`.

For a connected inner `J` of span `N`, a head `h ≤ N`, `L = N - h`, a deleted column `j` and a
deleted row `ℓ`, the children `S`, `T` are connected of span `h` with closed words
`X_S = X_J ∩ (0, h]`, `Y_S = (Y_J ∩ [0, h]) \ {j}`, `X_T = ((X_J ∩ [L, N]) \ {ℓ}) - L`,
`Y_T = (Y_J ∩ [L, N)) - L` (`SignedCuts`).  The equality `s_S = s_T` is not part of the cut data.

* `signed_G`: on `L ≤ x ≤ h`, `X_T(x - L) - X_S(x) = -[x = ℓ]` and `Y_T(x - L) - Y_S(x) = [x = j]`.
* `signed_W`: with `D = h - v = r - L` and the two-copy comparisons of the ordinary finer
  `X_J(x + r) - X_J(x) = [x = s]`, `Y_J(x + r) - Y_J(x) = -[x = t]` on `[0, v]`, and `ℓ ≤ v < r ≤ j`,
  on `0 ≤ x ≤ v`, `X_T(x + D) - X_S(x) = [x = s]` and `Y_T(x + D) - Y_S(x) = -[x = t]`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- **`ge:eq:signed-cuts`.**  `S` and `T` are the children of `J` at head `h`, cut at the deleted
column `j` of `S` and the deleted row `ℓ` of `T`, with `L = N_J - h`. -/
structure SignedCuts (J : Diagram) (h L j ℓ : ℕ) (S T : Diagram) : Prop where
  connS : IsConnectedSkew S
  connT : IsConnectedSkew T
  span_L : L + h = span J
  spanS : span S = h
  spanT : span T = h
  cutXS : ∀ x ≤ h, closedX S x = closedX J x
  cutYS : ∀ x ≤ h, closedY S x = closedY J x - if x = j then 1 else 0
  cutXT : ∀ x ≤ h, closedX T x = closedX J (x + L) - if x + L = ℓ then 1 else 0
  cutYT : ∀ x ≤ h, closedY T x = closedY J (x + L)

namespace SignedCuts

variable {J S T : Diagram} {h L j ℓ : ℕ}

/-- **`ge:eq:signed-G`.**  The comparison on the shared window `[L, h]`. -/
theorem signed_G (hc : SignedCuts J h L j ℓ S T) {x : ℕ} (hLx : L ≤ x) (hxh : x ≤ h) :
    closedX T (x - L) - closedX S x = -(if x = ℓ then 1 else 0) ∧
      closedY T (x - L) - closedY S x = if x = j then 1 else 0 := by
  have e : x - L + L = x := by omega
  refine ⟨?_, ?_⟩
  · rw [hc.cutXT _ (by omega), hc.cutXS _ hxh, e]; ring
  · rw [hc.cutYT _ (by omega), hc.cutYS _ hxh, e]; ring

/-- **`ge:eq:signed-W`.**  The comparison on the first window `[0, v]`, from the two-copy
comparisons of `J`. -/
theorem signed_W (hc : SignedCuts J h L j ℓ S T) {r v s t : ℕ} (hLr : L ≤ r) (hhv : r + v ≤ h + L)
    (hvr : v < r) (hℓ : ℓ ≤ v) (hj : r ≤ j)
    (hJX : ∀ x ≤ v, closedX J (x + r) - closedX J x = if x = s then 1 else 0)
    (hJY : ∀ x ≤ v, closedY J (x + r) - closedY J x = -(if x = t then 1 else 0))
    {x : ℕ} (hx : x ≤ v) :
    closedX T (x + (r - L)) - closedX S x = (if x = s then 1 else 0) ∧
      closedY T (x + (r - L)) - closedY S x = -(if x = t then 1 else 0) := by
  have e : x + (r - L) + L = x + r := by omega
  refine ⟨?_, ?_⟩
  · rw [hc.cutXT _ (by omega), hc.cutXS _ (by omega), e, if_neg (by omega), sub_zero]
    exact hJX x hx
  · rw [hc.cutYT _ (by omega), hc.cutYS _ (by omega), e, if_neg (by omega), sub_zero]
    exact hJY x hx

end SignedCuts

end SkewRibbonRecognition
