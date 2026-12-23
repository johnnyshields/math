/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SlotFlags
import SkewRestorationBash.SlotHterm
import SkewRestorationBash.PivotCount

/-!
# The native cuts of a row probe in an embedded window

The genuine cuts of the literal row probe before every positive grid and just after every marked band
(`OrdinaryRibbonGridCuts`), read on the embedded flag lists of a profile of the probe.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- A physical square cut of a probe is a square cut of the embedded proper flags of its profile. -/
theorem probe_cut_embedded {ω : MarkedInner} {M r d : ℕ} (Q : CornerGluing.Profile r)
    (hQ : ∃ v, Q.cells = translate v (nativeRowProbe ω M))
    (R' C' : Fin (r + 1) ↪ Fin (d + 1))
    (hR' : ∀ i, ((R' i).val : ℤ) = Q.xi i) (hC' : ∀ i, ((C' i).val : ℤ) = Q.zeta i) {L : ℕ}
    (h : HasPhysicalSquareCutBefore (nativeRowProbe ω M) L) :
    HasSquareCutBefore (fun i : Fin r => (R' i.succ).val) (fun i : Fin r => (C' i.castSucc).val) L := by
  obtain ⟨v, hv⟩ := hQ
  let Q' : SkewGluing.Profile r := ⟨Q.r, Q.g, Q.r_pos, Q.g_lt_castSucc, Q.g_lt_succ⟩
  have hQ' : Q'.cells = Q.cells := rfl
  have hD : nativeRowProbe ω M = translate (-v) Q'.cells := by
    rw [hQ', hv, translate_translate, neg_add_cancel, translate_zero]
  have hcp := cellProfile_of_eq_translate hD
  unfold HasPhysicalSquareCutBefore at h
  rw [hcp] at h
  intro i
  have hi := h i
  simp only [SkewCoframeRigidity.Coframe.rowPos, SkewCoframeRigidity.Coframe.colPos,
    SkewAreaInduction.profileBetaDiagram] at hi
  have hz : Q'.zeta (Fin.last r) = 0 := Q'.zeta_last
  rw [hz, sub_zero, sub_zero] at hi
  have e1 : (R' i.succ).val = (Q'.xi i.succ).toNat := by
    have := hR' i.succ
    rw [← Int.toNat_natCast (R' i.succ).val, this]; rfl
  have e2 : (C' i.castSucc).val = (Q'.zeta i.castSucc).toNat := by
    have := hC' i.castSucc
    rw [← Int.toNat_natCast (C' i.castSucc).val, this]; rfl
  show (R' i.succ).val < L ↔ (C' i.castSucc).val < L
  rw [e1, e2]
  exact hi

end SkewRestorationBash
