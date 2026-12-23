/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastLegalityHeights
import SkewRestorationBash.Exit.AsymMateProduct
import SkewRestorationBash.Exit.AsymSlotsSeparate
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOpposite

/-!
# The extremal singletons of the mark against a connected spanning zero board

Let \(W\) be the connected mark and \(Z\) its spanning zero board, with row \(s\) and column \(t\)
deleted.  The last singleton of \(W\) before \(s\) lies strictly before the first singleton of
\(W\) at or after \(t\): when \(t \le s\), a singleton in \([t, s-1]\) would be a pinch of \(Z\).

The paper (`rs:spanning-zero`): "The sets are nonempty at the original extremal singletons.  If
\(t>s\), the maximum is strictly below the minimum.  If \(t\le s\), the source \(Z\) being connected
says there is no singleton \(H_W(k)=1\) in \([t,s-1]\), again placing the maximum strictly below
the minimum."

Sorry-free.
-/

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewRibbonPeriod (betaX betaY)
open SkewGluing SkewAreaInduction

/-- The charge of a board at the first position is one. -/
theorem heightU_zero {n : ℕ} (U : BetaDiagram (n + 1)) : heightU U 0 = 1 := by
  have hstep := height_step (Xpos U) (Ypos U) 0
  have hneg := height_neg U (l := (-1 : ℤ)) (by omega)
  have hY : (0 : ℤ) ∈ Ypos U := zero_mem_Ypos U
  have hX : (0 : ℤ) ∉ Xpos U := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    have h1 := U.col_strictAnti.antitone (Fin.le_last i)
    have h2 := U.row_nonempty i
    omega
  unfold SkewRibbonPeriod.indicator at hstep
  rw [ite_eq_left hY, ite_eq_right hX, show (0 : ℤ) - 1 = -1 by norm_num, hneg] at hstep
  have e : heightU U 0 = SkewRibbonPeriod.height (Xpos U) (Ypos U) ((0 : ℕ) : ℤ) := heightU_eq U 0
  rw [e]
  simpa using hstep

/-- **The extremal singletons of the mark.** -/
theorem source_extremal_singletons {Wd Z : Diagram} {w s t : ℕ} (hW : IsConnectedSkew Wd)
    (hZ : IsConnectedSkew Z) (hWw : span Wd = w) (hZw : span Z = w)
    (hr : ordinaryFullRows Z = (ordinaryFullRows Wd).erase (s : ℤ))
    (hc : ordinaryFullCols Z = (ordinaryFullCols Wd).erase (t : ℤ))
    (hs : (s : ℤ) ∈ betaX Wd) (ht : (t : ℤ) ∈ betaY Wd) (hs0 : 0 < s) (hsw : s < w) (htw : t < w) :
    ∃ kmax k0 : ℕ,
      IsGreatest {k : ℕ | k < s ∧ heightU (profileBetaDiagram (cellProfile Wd).2) k = 1} kmax ∧
      IsLeast {k : ℕ | t ≤ k ∧ heightU (profileBetaDiagram (cellProfile Wd).2) k = 1} k0 ∧
      kmax < k0 := by
  classical
  set U := profileBetaDiagram (cellProfile Wd).2 with hUdef
  set UZ := profileBetaDiagram (cellProfile Z).2 with hUZdef
  have hU : U.Connected := profileBetaDiagram_connected _
  have hUZ : UZ.Connected := profileBetaDiagram_connected _
  have hwU : (w : ℤ) = U.row 0 - U.col (Fin.last _) := by
    have h1 : (span Wd : ℤ) = (cellProfile Wd).2.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hW
    have h2 : U.col (Fin.last _) = 0 := Profile.zeta_last _
    rw [h2, sub_zero, ← hWw]
    exact h1
  have hwZ : (w : ℤ) = UZ.row 0 - UZ.col (Fin.last _) := by
    have h1 : (span Z : ℤ) = (cellProfile Z).2.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hZ
    have h2 : UZ.col (Fin.last _) = 0 := Profile.zeta_last _
    rw [h2, sub_zero, ← hZw]
    exact h1
  have eX : Xpos UZ = (Xpos U).erase (s : ℤ) := by
    rw [hUZdef, hUdef, Xpos_profile, Xpos_profile, asym_betaX_eq_fullRows hZ, hr,
      asym_betaX_eq_fullRows hW]
  have eY : Ypos UZ = (Ypos U).erase (t : ℤ) := by
    rw [hUZdef, hUdef, Ypos_profile, Ypos_profile, asym_betaY_eq_fullCols hZ, hc,
      asym_betaY_eq_fullCols hW]
  have hsX : (s : ℤ) ∈ Xpos U := by rw [hUdef, Xpos_profile]; exact hs
  have htY : (t : ℤ) ∈ Ypos U := by rw [hUdef, Ypos_profile]; exact ht
  have hrel : ∀ k : ℕ, heightU UZ k = heightU U k + (if s ≤ k then 1 else 0) -
      (if t ≤ k then 1 else 0) := by
    intro k
    rw [heightU_eq, heightU_eq, eX, eY, height_erase_erase _ _ hsX htY]
    have e1 : ((s : ℤ) ≤ (k : ℤ)) ↔ s ≤ k := by exact_mod_cast Iff.rfl
    have e2 : ((t : ℤ) ≤ (k : ℤ)) ↔ t ≤ k := by exact_mod_cast Iff.rfl
    by_cases h1 : s ≤ k <;> by_cases h2 : t ≤ k <;>
      simp [h1, h2, e1, e2]
  have hposZ : ∀ k : ℕ, k < w → 1 ≤ heightU UZ k := fun k hk =>
    heightU_pos hUZ (by rw [← hwZ]; exact_mod_cast hk)
  -- the extremal singletons
  have hex0 : ∃ k, t ≤ k ∧ heightU U k = 1 := ⟨w - 1, by omega, heightU_pred_top U hwU (by omega)⟩
  refine ⟨Nat.findGreatest (fun k => k < s ∧ heightU U k = 1) s, Nat.find hex0, ?_, ?_, ?_⟩
  · have h0 : (fun k => k < s ∧ heightU U k = 1) 0 := ⟨by omega, heightU_zero U⟩
    refine ⟨Nat.findGreatest_spec (P := fun k => k < s ∧ heightU U k = 1) (Nat.zero_le s) h0, ?_⟩
    intro k hk
    exact Nat.le_findGreatest hk.1.le hk
  · exact ⟨Nat.find_spec hex0, fun k hk => Nat.find_min' hex0 hk⟩
  · have hmax := Nat.findGreatest_spec (P := fun k => k < s ∧ heightU U k = 1) (Nat.zero_le s)
      (show (fun k => k < s ∧ heightU U k = 1) 0 from ⟨by omega, heightU_zero U⟩)
    have hmin := Nat.find_spec hex0
    by_contra hnot
    have hk0 : Nat.find hex0 ≤ Nat.findGreatest (fun k => k < s ∧ heightU U k = 1) s :=
      not_lt.mp hnot
    have h1 := hposZ (Nat.find hex0) (by have := hmax.1; omega)
    rw [hrel, hmin.2, ite_eq_right (by have := hmax.1; omega), ite_eq_left hmin.1] at h1
    omega

end SkewRestorationBash
