/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.BalancedOffsetCountsCap
import SkewRestorationBash.Exit.OneTailPlacedRotate

/-!
# Placed copies in a late private window are placed copies in the early window of the half-turn

A placed copy of a prime `π` of span `B` at the corner `(k, k + B)` of a reading is a placed copy at
`(N + 1 - (k + B), N + 1 - k)` of its half-turn (`placedPrime_rotate`).  So the number of starts in
a window `[a, a + w' - B]` is at most the number of starts in `[N + 1 - (a + w'), N + 1 - a - B]`
of the half-turn.  For the last private window of a reading with `N + 1 = M p + w`, this is the
first private window `[w + 1, p - 1 - B]` of the half-turn.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

/-- The span of a placed prime is the span of its Schur function. -/
theorem placed_span_eq {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    {U : Diagram} (hU : IsConnectedSkew U)
    (hπ : SkewGluing.cellSchur U = CornerGluing.cellSchur D hD.1) :
    span U = CornerGluing.span D := by
  have h1 := CornerGluing.polynomialSpan_cellSchur hD
  have h2 := CornerGluing.polynomialSpan_cellSchur hU
  have h3 : CornerGluing.cellSchur U hU.1 = CornerGluing.cellSchur D hD.1 :=
    (SkewRibbonPeriod.cellSchur_eq_corner hU).symm.trans hπ
  rw [h3, h1] at h2
  exact h2.symm

/-- **The count of placed starts reflects.** -/
theorem privatePlacedCount_rotate_le {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} {N : ℕ} (R R' : NoTailRead N)
    (hR' : R'.diagram = rotate R.diagram) (hc : IsConnectedSkew R.diagram)
    (hspan : span R.diagram = N + 1) (a w' : ℕ) :
    privatePlacedCount R (CornerGluing.cellSchur D hD.1) a (a + w' - CornerGluing.span D) ≤
      privatePlacedCount R' (CornerGluing.cellSchur D hD.1) (N + 1 - (a + w'))
        (N + 1 - a - CornerGluing.span D) := by
  classical
  unfold privatePlacedCount
  have hend : ∀ (k : ℕ) (hkN : k < N + 1) (j : Fin (N + 1)),
      OrdinaryPlacedPrivatePrime R ⟨k, hkN⟩ j (CornerGluing.cellSchur D hD.1) →
      j.val = k + CornerGluing.span D := by
    intro k hkN j hpl
    obtain ⟨U, hU, hπ, hj, -⟩ := hpl
    rw [hj, placed_span_eq (hD := hD) hU hπ]
  refine Finset.card_le_card_of_injOn (fun k => N + 1 - (k + CornerGluing.span D)) ?_ ?_
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hk ⊢
    obtain ⟨⟨hk1, hk2⟩, hkN, j, hk0, hpl⟩ := hk
    have hjk := hend k hkN j hpl
    have hjN := j.isLt
    have hr := placedPrime_rotate R R' hR' hc hspan ⟨k, hkN⟩ j (CornerGluing.cellSchur D hD.1)
      hk0 (by omega) hpl
    have hk' : N + 1 - (k + CornerGluing.span D) < N + 1 := by omega
    have e : (⟨N + 1 - (k + CornerGluing.span D), hk'⟩ : Fin (N + 1)) =
        ⟨N + 1 - j.val, by omega⟩ := Fin.ext (by simp only; omega)
    refine ⟨⟨by omega, by omega⟩, hk', ⟨N + 1 - k, by omega⟩, by omega, ?_⟩
    rw [e]
    exact hr
  · intro k1 hk1 k2 hk2 h
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hk1 hk2
    obtain ⟨⟨h11, h12⟩, hk1N, j1, hk10, hpl1⟩ := hk1
    obtain ⟨⟨h21, h22⟩, hk2N, j2, hk20, hpl2⟩ := hk2
    have e1 := hend k1 hk1N j1 hpl1
    have e2 := hend k2 hk2N j2 hpl2
    have := j1.isLt
    have := j2.isLt
    simp only at h
    omega

end SkewRestorationBash
