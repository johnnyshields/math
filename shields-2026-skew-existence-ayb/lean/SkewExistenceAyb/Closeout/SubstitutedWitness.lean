/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Closeout.SubstitutedAlignment
import SkewExistenceAyb.Prefix.Witness

/-!
# Non-vacuity of proper alignment in substituted coordinates

At `θ = 1` the substituted lists are the raw ones, so the coequal pair of span `11` of
`Prefix/Witness.lean` satisfies every hypothesis of `proper_alignment_substituted`.
-/

namespace SkewExistenceAyb.Closeout

open Finset SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff X)
open SkewExistenceAyb.Slab (subst)

theorem subst_one (Y : ℕ → ℕ → HField) (a b : ℕ) : subst 1 Y a b = Y a b := by
  unfold SkewExistenceAyb.Slab.subst
  simp only [mul_one, PowerSeries.coeff_X_pow, mul_ite, mul_zero]
  rw [sum_eq_single a, sum_eq_single b]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · exact fun h => absurd (self_mem_range_succ b) h
  · intro i _ hi
    simp [Ne.symm hi]
  · exact fun h => absurd (self_mem_range_succ a) h

theorem substRx_one {F G : Diagram} {N : ℕ} (h : Coequal F G N) : substRx 1 h = h.rx := by
  funext i j
  exact subst_one _ _ _

/-- All hypotheses of `proper_alignment_substituted` hold together (at `θ = 1`, `b = 2`, with an
item of width `5 > b + c`). -/
theorem substituted_hypotheses_consistent :
    ∃ (N a l e b c d n : ℕ) (θ : PowerSeries HField) (F G A : Diagram) (h : Coequal F G N)
      (B : ZMod d → HField) (g : ℕ → ZMod b → HField) (D : ℕ → ℕ),
      PowerSeries.constantCoeff θ = 1 ∧ h.ReachLE e ∧
        Gauged.LeadingCycle (substRx θ h) N e b c d B ∧
        Gauged.FullLists (substRx θ h) N e b c g ∧ Growth g e c d n D ∧ (N : ZMod b) = c ∧
        ItemOf F a l A ∧ IsPositiveItem (wordX F) (wordY F) a (a + l) ∧ b + c < l ∧ 1 < b := by
  obtain ⟨N, a, l, e, b, c, d, n, F, G, A, h, B, g, D, H, L, Gr, hN, hA, hpos, hl, hb⟩ :=
    AlignmentWitness.hypotheses_consistent
  refine ⟨N, a, l, e, b, c, d, n, 1, F, G, A, h, B, g, D, map_one _, H.reach, ?_, ?_, Gr, hN,
    hA, hpos, hl, hb⟩
  · rw [substRx_one]
    exact ⟨H.lt_step, H.step_dvd, H.pos, H.span_eq, H.values, H.blank, H.odd, H.least⟩
  · rw [substRx_one]
    exact L

end SkewExistenceAyb.Closeout
