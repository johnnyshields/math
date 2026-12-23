/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/TildeAtExp.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.StripTwist
import SkewRestorationClock.Domino.TildeGeneric
import SkewRestorationClock.Domino.ParityAlgebra

/-!
# `Ã = 1 - S A S` at `exp z`, and `ExpParity`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Collective generation on the pitch cycle»
(`sec:shifts`, `lem:order-two`): "At `𝓗 = exp z` inversion substitutes `-z`; the image and kernel
descriptions give `Ã = 1 - SAS` for `S_ii = (-1)^i`", and `eq:parity`.

`projConst_twist`: every entry of the `t = 0` projection of a strip evaluates at `exp z` to some
`r`, and its image under the heat inversion evaluates to `(-1)^{i+j} r`.  With `tilde_generic`
(`Ã + ι(A) = 1`) this proves `TildeAtExp`, hence `ExpParity`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

variable {p : ℕ}

theorem projConst_good (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) : Good (projConst S) := by
  rw [projConst_eq_toep]
  cases S with
  | inp S =>
    exact projA_good S.hLf S.h0 S.hL (a := S.a) (S.a_ne hp)
      (fun k hk => (AnyStrip.U_eq hp (.inp S) k (by omega))) (S.û_const_ne hp)
  | out S =>
    exact projA_good S.hLf S.h0 S.hL (a := S.a) (S.a_ne hp)
      (fun k hk => (AnyStrip.U_eq hp (.out S) k (by omega))) (S.û_const_ne hp)

/-- **The projection of a strip at `exp z`, before and after heat inversion.** -/
theorem projConst_twist (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) (i j : Fin p) :
    ∃ r, Evaluates (projConst S i j) r ∧
      Evaluates (invertHeatField (projConst S i j)) ((-1) ^ ((i : ℕ) + j) * r) := by
  obtain ⟨r, hr⟩ := (projConst_good hp S).2 i j
  exact ⟨r, hr, hr.invertHeat_of_twist _ ((projConst_good hp S).1 i j)⟩

/-- **`Ã = 1 - S A S` at `exp z`.** -/
theorem tildeAtExp : TildeAtExp := by
  intro p r PF PG χ χ' S T hC hSig i j _ _
  have hp : 0 < p := by have := hC.p_gt; omega
  obtain ⟨a, ha, hb⟩ := projConst_twist hp S i j
  have hT := congrFun (congrFun (tilde_generic hC hSig) i) j
  have hT' : projConst T i j = (if i = j then 1 else 0) - invertHeatField (projConst S i j) := by
    rw [Matrix.add_apply, Matrix.map_apply, Matrix.one_apply] at hT
    exact eq_sub_of_add_eq hT
  refine ⟨a, (if i = j then 1 else 0) - (-1) ^ ((i : ℕ) + j) * a, ha, ?_, rfl⟩
  rw [hT']
  refine Evaluates.sub ?_ hb
  by_cases h : i = j
  · simpa [h] using Evaluates.one
  · simpa [h] using Evaluates.zero

theorem expParity : ExpParity := expParity_of_tilde tildeAtExp

end SkewRestorationClock.Domino
