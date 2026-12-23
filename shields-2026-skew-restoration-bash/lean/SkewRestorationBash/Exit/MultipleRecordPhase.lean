/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePhase
import SkewRestorationBash.PureCellSynchronization

/-!
# The phases of the extreme flags of an actual record

An actual record of the selected chain places a high component `Y` of the mate at the flags
`s, ..., e` of the profile of the mate.  Its least column is the flag `ζ_e` and its largest row is
the flag `ξ_{s+1}`.  By the phase theorem the least column is a multiple of `p` and, since the span
of `Y` is `t p + w`, the largest row is `w` past a multiple of `p`.  These are the two deleted flags
of a link between consecutive records and the two ends of a cap.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- **Phases of an actual record.**  `ζ_e ≡ 0` and `ξ_{s+1} ≡ w` modulo the period. -/
theorem actual_record_phases {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H Y : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D))
    (hh : η.period.toNat ≤ span Y) {x : ℕ × ℕ} (hrec : ActualCellRecord H x Y) :
    ∃ s e : Fin (cellProfile H).1,
      IsBlock ((cellProfile H).2.xi ∘ Fin.succ) ((cellProfile H).2.zeta ∘ Fin.castSucc) s e ∧
      x = (s.val + 1, e.val - s.val + 1) ∧
      zN (cellProfile H).2 e.val % (η.period.toNat : ℤ) = 0 ∧
      xN (cellProfile H).2 (s.val + 1) % (η.period.toNat : ℤ) = (η.width : ℤ) := by
  obtain ⟨hYm, s, e, G, v, hb, hx, hYv, hmin, hgX, hgZ⟩ := hrec
  obtain ⟨j, hj⟩ := mate_high_component_grid_phase hη hq hD hD2 hH hwhole hYm hh
  obtain ⟨Z, -, -, hsp⟩ := mate_high_component hη hD hD2 hH hwhole hYm hh
  have hp : (0 : ℤ) < (η.period.toNat : ℤ) := by
    have := Int.toNat_of_nonneg hη.period_pos.le
    have := hη.period_pos
    omega
  have hz : zN (cellProfile H).2 e.val = j * (η.period.toNat : ℤ) := hmin.symm.trans hj
  have hspan : (span Y : ℤ) = G.xi 0 := by
    rw [hYv, span_translate]
    exact G.span_cells
  have hx0 := hgX 0
  have hw : η.width < η.period.toNat := by
    have h1 := Int.toNat_of_nonneg hη.period_pos.le
    have h2 : (η.widthZ : ℤ) < η.period := hη.2.2.1.2
    have h3 : η.widthZ = (η.width : ℤ) := rfl
    omega
  refine ⟨s, e, hb, hx, ?_, ?_⟩
  · rw [hz]; exact Int.mul_emod_left _ _
  · have h5 := hx0
    simp only [Fin.val_zero, add_zero] at h5
    have h6 : (span Y : ℤ) = (span Z : ℤ) * (η.period.toNat : ℤ) + (η.width : ℤ) := by
      exact_mod_cast hsp
    rw [hspan] at h6
    have : xN (cellProfile H).2 (s.val + 1) =
        (η.width : ℤ) + ((span Z : ℤ) + j) * (η.period.toNat : ℤ) := by
      linarith
    rw [this, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by positivity)
      (by exact_mod_cast hw : ((η.width : ℕ) : ℤ) < ((η.period.toNat : ℕ) : ℤ))

/-- The phase of a flag read through `xN` / `zN` is the phase of the profile entry. -/
theorem xN_eq_xi {m : ℕ} (P : SkewGluing.Profile m) {a : ℕ} (h : a < m + 1) :
    xN P a = P.xi ⟨a, h⟩ := by
  unfold xN; rw [dif_pos h]

theorem zN_eq_zeta {m : ℕ} (P : SkewGluing.Profile m) {a : ℕ} (h : a < m + 1) :
    zN P a = P.zeta ⟨a, h⟩ := by
  unfold zN; rw [dif_pos h]

end SkewRestorationBash
