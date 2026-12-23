/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryNeutral.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryBand
import SkewRestorationClock.Domino.CeilReach

/-!
# The neutral lists repeat at pitch `q` on the gaps

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two actual caps» (`lem:smaller`):
"In the neutral period an upper entry crossing a `q`-boundary vanishes unless simultaneous ...
Apply the northeast rank tests of `sec:clock`, unchanged by the lower gauges.  In a gap no earlier
upper row enters and no upper row leaves for a later block, so both flag sets repeat literally."

For a strip `S` with head data `w` and regular individual levels of `indOp S S₁ S₂` (all levels
`-a`, `a < p`), the neutral lists `C`, `I` of its padded inverse satisfy, for a gap index
`i` (`w % q < i % q`) with `i + q < p`: `i ∈ C ↔ i + q ∈ C` and `i ∈ I ↔ i + q ∈ I`.

* `indOp_const_gauges`: `constM (indOp S S₁ S₂) = A L₀ B` with `A`, `B` lower triangular units;
* `neutral_gap_flags`: the statement above.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The gauges of `constM (indOp S S₁ S₂)` are lower triangular units. -/
theorem indOp_const_gauges (hp : 0 < p) (S S₁ S₂ : AnyStrip LambdaField p jtSeries) :
    LowerUnit (toep p (S.û)⁻¹) ∧
      LowerUnit (toep p (jtSeries * S.û) * toep p (normW S₁ S₂)⁻¹) := by
  have hA : LowerUnit (toep p (S.û)⁻¹) := by
    refine ⟨fun a c h => isLower_toep _ a c h, fun a => ?_⟩
    rw [toep_diag, PowerSeries.constantCoeff_inv]
    exact inv_ne_zero (S.û_const_ne hp)
  have hB : LowerUnit (toep p (jtSeries * S.û) * toep p (normW S₁ S₂)⁻¹) := by
    rw [← toep_mul]
    refine ⟨fun a c h => isLower_toep _ a c h, fun a => ?_⟩
    rw [toep_diag, map_mul, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_jtSeries, one_mul]
    exact mul_ne_zero (S.û_const_ne hp) (inv_ne_zero (normW_const_ne hp S₁ S₂))
  exact ⟨hA, hB⟩

/-- **The gap band structure of an individual operator of a strip with head data.** -/
theorem indOp_gap_structure {q w : ℕ} (hq : 0 < q) (hqp : q ∣ p) (hw : w < p)
    {S S₁ S₂ : AnyStrip LambdaField p jtSeries} (hhead : HeadData w S)
    (hreg : ∀ a, a < p → RegularLevel q w (indOp S S₁ S₂) (-(a : ℤ))) :
    GapIsolated q (w % q) (constM (indOp S S₁ S₂)) ∧
      GapShift q (w % q) (constM (indOp S S₁ S₂)) := by
  have hN := constM_indOp S S₁ S₂
  have hcutN : ∀ x y : Fin p, (x : ℕ) ≤ w → w < (y : ℕ) → constM (indOp S S₁ S₂) x y = 0 := by
    intro x y hx hy
    rw [hN]
    exact cut_gauge (isLower_toep _) (by
      rw [← toep_mul]; exact isLower_toep _) (fun x y hx hy => L0_cut_zero hhead hx hy) x y hx hy
  exact gap_of_regular hq hqp hw hreg hcutN

/-- **The neutral lists repeat at pitch `q` on the gaps.** -/
theorem neutral_gap_flags {q w : ℕ} (hq : 0 < q) (hqp : q ∣ p) (hw : w < p)
    {S S₁ S₂ : AnyStrip LambdaField p jtSeries} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p jtSeries) S.L C I) (hhead : HeadData w S)
    (hreg : ∀ a, a < p → RegularLevel q w (indOp S S₁ S₂) (-(a : ℤ)))
    (i : Fin p) (hi : w % q < (i : ℕ) % q) (hin : (i : ℕ) + q < p) :
    (i ∈ C ↔ (⟨(i : ℕ) + q, hin⟩ : Fin p) ∈ C) ∧ (i ∈ I ↔ (⟨(i : ℕ) + q, hin⟩ : Fin p) ∈ I) := by
  have hp : 0 < p := by have := i.2; omega
  obtain ⟨hA, hB⟩ := indOp_const_gauges hp S S₁ S₂
  have hN := constM_indOp S S₁ S₂
  obtain ⟨hGI, hGS⟩ := indOp_gap_structure hq hqp hw hhead hreg
  have hLc := IsPaddedInverse.constM hL
  have hMl : ∀ j c : Fin p, j < c → constM (phaseMat p jtSeries) j c = 0 :=
    fun j c h => isLower_constM_phaseMat jtSeries j c h
  rw [mem_iff_not_rowInPrev hLc hMl hA hB i, mem_iff_not_rowInPrev hLc hMl hA hB ⟨_, hin⟩,
    mem_I_iff_not_colInNext hLc hMl hA hB i, mem_I_iff_not_colInNext hLc hMl hA hB ⟨_, hin⟩,
    ← hN]
  exact ⟨not_iff_not.mpr (rowInPrev_shift_iff hq hqp hGI hGS i hi hin),
    not_iff_not.mpr (colInNext_shift_iff hq hqp hGI hGS i hi hin)⟩

end SkewRestorationClock.Domino
