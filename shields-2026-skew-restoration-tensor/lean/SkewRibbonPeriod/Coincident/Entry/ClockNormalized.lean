-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/ClockNormalized.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/ClockNormalized.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/ClockNormalized.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.ObserverZero
import SkewRibbonPeriod.Empty.ExitOne
import SkewRibbonPeriod.Coincident.Entry.Defs

/-!
# The clock equation on the normalized function of the source

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:coincident-reader`, the unmasked scalar: "The full gradient gives
`δ_{Bg} Q_S / κ(S) = K_c`, `𝔇_{Bg}(λ) Q_S / κ(S) = -B_c + (r g - λ) K_c`").

A clock equation `eq:all-coincident-clocks` on a connected source `S` is one of three whole zeros
of the normalized function `f_S = Q_S / κ(S) = h_N - w A_S⁻¹ b` of the profile of `S`, in the
fraction field: `𝔇_{Bg}(r g) f_S = 0`, `𝔇_{Bg}(-r g) f_S = 0` or `δ_{Bg} f_S = 0`
(`ClockEquation.normalized`).  Through `eq:gradient-product` these are the observers
`eq:whole-observers` read on the endpoint coframes `R_S`, `L_S`.

**Differs from the paper's route.**  The paper identifies the left-hand sides with the contact
currents `K_c`, `B_c` of the two splices; that identification, which uses the literal marked slots
`eq:literal-mark-slots` to match the source coframes with the splice contact coframes, is not
covered here.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response

variable {S : Diagram} {B g r : ℕ}

/-- **The clock on the normalized function.**  A clock equation on a connected source is one of
the three zeros of the normalized function of its profile. -/
theorem ClockEquation.normalized (hS : IsConnectedSkew S) (hB : 0 < B * g)
    (h : ClockEquation S B g r) :
    ∃ (n : ℕ) (P : Profile n) (v : ℤ × ℤ), S = translate v P.cells ∧
      (fracDer (clockDer (B * g) ((r * g : ℕ) : ℚ))
          (srcF (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)) = 0 ∨
        fracDer (clockDer (B * g) (-((r * g : ℕ) : ℚ)))
          (srcF (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)) = 0 ∨
        fracDer (Response.hallDer (B * g))
          (srcF (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)) = 0) := by
  obtain ⟨n, P, v, rfl⟩ := hS.exists_profile
  refine ⟨n, P, v, rfl, ?_⟩
  have hs : cellSchur (translate v P.cells) = (jtMatrix P.xi P.zeta).det := by
    rw [cellSchur_translate, cellSchur_cells, ← boardDet_profile P]
    unfold boardDet boardMat jtMatrix
    simp only [hh_eq_complete]
  have hne : ∀ k, P.zeta k < P.xi k := fun k => by
    have := P.xi_sub_zeta k; have := P.r_pos k; omega
  have hκ := kappa_ne_zero_profile P
  unfold ClockEquation at h
  rw [hs] at h
  rcases h with h | h | h
  · exact Or.inl (clock_srcF_eq_zero P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti P.zeta_last
      hne (s := B * g) hB ((r * g : ℕ) : ℚ) (P.xi_pos 0) h hκ)
  · exact Or.inr (Or.inl (clock_srcF_eq_zero P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti
      P.zeta_last hne (s := B * g) hB (-((r * g : ℕ) : ℚ)) (P.xi_pos 0) h hκ))
  · exact Or.inr (Or.inr (hall_srcF_eq_zero P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti
      P.zeta_last hne (s := B * g) hB (P.xi_pos 0) h hκ))

end SkewRibbonPeriod
