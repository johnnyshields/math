-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChartBaseOrdLt.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChartBaseOrdLt.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChartBaseOrdLt.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartBaseOrd

/-!
# The coframe depends only on the letters strictly below the top row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`: the coordinates of the
coframe of a profile use only the letters `h_m` with `m < ξ_0`, because every proper row lies
strictly below the top row and every column is nonnegative.

* `cofaceGK_congr_lt`, `cfK_congr_lt`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section CongrLt

variable {K : Type*} [Field K] (hk hk' : ℤ → K) {n : ℕ}

theorem cofaceGK_congr_lt (Q : Profile n) (h : ∀ m < Q.xi 0, hk m = hk' m) (j : Fin n) :
    cofaceGK hk Q j = cofaceGK hk' Q j := by
  have hb : ∀ i : Fin n, properRows Q i < Q.xi 0 := fun i =>
    Q.xi_strictAnti (Fin.succ_pos i)
  have hc : ∀ j : Fin n, 0 ≤ properCols Q j := fun j => by
    simp only [properCols]
    have := Q.zeta_strictAnti.antitone (Fin.le_last j.castSucc)
    rw [Profile.zeta_last] at this; exact this
  have e1 : jtK hk (properRows Q) (properCols Q) = jtK hk' (properRows Q) (properCols Q) := by
    ext i j; simp only [jtK, Matrix.of_apply]
    exact h _ (by have := hb i; have := hc j; omega)
  have e2 : (fun i => hk (properRows Q i)) = fun i => hk' (properRows Q i) := by
    funext i; exact h _ (hb i)
  unfold cofaceGK
  rw [e1, e2]

theorem cfK_congr_lt (P : Profile n) (h : ∀ m < P.xi 0, hk m = hk' m) (x : ℤ) :
    cfK hk P x = cfK hk' P x := by
  have hQ0 : P.rotate.xi 0 = P.xi 0 := by
    rw [Profile.xi_rotate]; simp [Profile.zeta_last]
  unfold cfK
  by_cases hx : x = P.xi 0
  · rw [if_pos hx, if_pos hx]
  · rw [if_neg hx, if_neg hx]
    by_cases hex : ∃ j : Fin n, P.xi j.succ = x
    · rw [dif_pos hex, dif_pos hex]
      exact cofaceGK_congr_lt hk hk' P.rotate (fun m hm => h m (by rw [← hQ0]; exact hm)) _
    · rw [dif_neg hex, dif_neg hex]

end CongrLt

end SkewRibbonRecognition
