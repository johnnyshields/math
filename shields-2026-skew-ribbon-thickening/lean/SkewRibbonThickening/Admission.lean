/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.Profile
import SkewGluing.RowInvariants

/-!
# Admission of arbitrary mates

Formalizes `lem:admission` in `shields-2026-skew-ribbon-thickening.tex`.
Irreducibility excludes disconnected and empty mates; whole equality then
recovers the row count and permits actual profile deflation. Sorry-free.
-/

namespace SkewRibbonThickening

open SkewGluing

private def fromLowering {n : ℕ} (P : SkewClassInflation.Profile n) : Profile n where
  r := P.r
  g := P.g
  r_pos := P.r_pos
  g_lt_castSucc := P.g_lt_castSucc
  g_lt_succ := P.g_lt_succ

variable {n : ℕ}

/-- A mate of any uniformly thickened diagram comes from a unique deflated profile.
The arbitrary actual skew mate is not assumed connected, nor assigned a row count in advance. -/
theorem existsUnique_thickening_mate (P : Profile n) (w : ℕ) {D : Diagram} (hD : IsSkew D)
    (h : cellSchur D = (thickening w P).schur) :
    ∃! R : Profile n, R.schur = P.schur ∧ ∃ v, D = translate v (thickening w R).cells := by
  have hc : IsConnectedSkew D :=
    isConnectedSkew_of_cellSchur_eq (thickening w P).isConnectedSkew_cells hD
      (h.trans (cellSchur_cells _).symm)
  obtain ⟨v, hv⟩ := hc.exists_translate_cells
  rw [cellSchur_of_isConnectedSkew hc] at h
  generalize hQ : cellProfile D = S at h hv
  rcases S with ⟨m, Q⟩
  have hm : m = n := (Profile.rows_eq_of_schur_eq h).1
  subst m
  have hm' : SkewClassInflation.profileSchur (loweringProfile Q) =
      SkewClassInflation.profileSchur
        (SkewClassInflation.Profile.inflate w (loweringProfile P)) := by
    rw [← loweringProfile_thickening, SkewClassInflation.profileSchur_eq_inherited,
      SkewClassInflation.profileSchur_eq_inherited]
    exact h
  obtain ⟨R₀, hr, hs⟩ := SkewClassInflation.mate_deflation _ _ w hm'
  let R := fromLowering R₀
  have hr' : thickening w R = Q := congrArg fromLowering hr
  have hs' : R.schur = P.schur := by
    rw [SkewClassInflation.profileSchur_eq_inherited,
      SkewClassInflation.profileSchur_eq_inherited] at hs
    exact hs
  refine ⟨R, ⟨hs', v, by simpa only [hr'] using hv⟩, ?_⟩
  intro E hE
  obtain ⟨u, hu⟩ := hE.2
  have h₁ := cellProfile_of_eq_translate hu
  have h₂ := cellProfile_of_eq_translate hv
  have he := h₁.symm.trans h₂
  exact thickening_injective w ((eq_of_heq (Sigma.mk.inj he).2).trans hr'.symm)

/-- Equal ribbon functions recover the zero-gap condition within a fixed row count. -/
theorem gap_zero_of_ribbon_schur_eq {P Q : Profile n} (hP : ∀ j, P.g j = 0)
    (h : Q.schur = P.schur) (j : Fin n) : Q.g j = 0 := by
  have hg := Profile.gaps_eq_of_schur_eq h
  have hmem : Q.g j ∈ Q.gapMultiset := Profile.mem_gapMultiset.mpr ⟨j, rfl⟩
  rw [hg] at hmem
  obtain ⟨i, hi⟩ := Profile.mem_gapMultiset.mp hmem
  exact hi.symm.trans (hP i)

/-- The deflated mate in `lem:admission` is a ribbon, with literal translated reconstruction. -/
theorem existsUnique_ribbon_mate (r : Fin (n + 1) → ℕ) (hr : ∀ i, 0 < r i)
    (w : ℕ) {D : Diagram} (hD : IsSkew D)
    (h : cellSchur D = (thickening w (ribbonProfile r hr)).schur) :
    ∃! R : Profile n, (∀ j, R.g j = 0) ∧ R.schur = (ribbonProfile r hr).schur ∧
      ∃ v, D = translate v (thickening w R).cells := by
  obtain ⟨R, hR, huniq⟩ := existsUnique_thickening_mate (ribbonProfile r hr) w hD h
  exact ⟨R, ⟨gap_zero_of_ribbon_schur_eq (fun _ => rfl) hR.1, hR⟩,
    fun E hE => huniq E hE.2⟩

end SkewRibbonThickening
