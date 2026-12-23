/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCellSetup.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopSetting

/-!
# The cell start at the earliest start, from the setting

`cellStart_of_setting`: in the setting of `lem:windows` and `sec:cell` (`K`, its windows and flags, every
large component a cell), a start of a cell at the grid index `k`, in the plain or the turned read, gives
`CellStartY` of the mate board at `k p` (the producers `cellStartY_of_posComp`,
`cellStartY_turn_of_posComp`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem cellStart_of_setting {r kk p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k) :
    CellStartY p w (k * p) (castBoard P₂ hspan) ∨
      CellStartY p w (k * p) (antiT (castBoard P₂ hspan)) := by
  classical
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hM] at hM2
  rw [hwid] at hwp
  have hp0 : 0 < p := by omega
  have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = M * p + w := hspan.trans hsp
  have hmsp : 2 * p + w ≤ Prof.span P₂ := by
    have := Nat.mul_le_mul_right p hM2
    omega
  obtain ⟨⟨cw, cwT⟩, ⟨cp, cpT⟩⟩ := mate_cuts_wp (⟨hχ, hper⟩ : IsProperLegalOfPitch χ p) hch hwid P₁ P₂
    0 (SkewGluing.translate_zero).symm hS hspan.symm (by omega)
  -- a cell component starts a cell in each read
  have hcomp : ∀ a l, LargeComp P₂ p w a l → l = 1 ∧
      IsPosComp (profRows P₂, profCols P₂) (a * p) (a * p + (p + w)) :=
    fun a l h => largeComp_cell hp0 hcells h
  have startP : ∀ a, LargeComp P₂ p w a 1 → CellStartY p w (a * p) (castBoard P₂ hspan) := by
    intro a h
    obtain ⟨-, hpc⟩ := hcomp a 1 h
    have hlt : a * p + (p + w) ≤ Prof.span P₂ := by
      obtain ⟨A, B, hc, -, hA, hB⟩ := h
      have := rows_lt_span P₂ (posComp_b hc).1
      have e : (a + 1) * p = a * p + p := by ring
      omega
    obtain ⟨hKc, hKr⟩ := hKwin _ hpc
    obtain ⟨HC, HI, HCT, HIT⟩ := comp_flags_of_setting P₂ K hsK hmsp hwp hini hterm hKc hKr
    exact cellStartY_cast_plain P₂ hspan (cellStartY_of_posComp P₂ (by omega) hlt hpc rfl hwp cw cp
      cpT HC HI HCT HIT)
  have startT : ∀ a, LargeComp P₂ p w a 1 → a + 1 = M - k →
      CellStartY p w (k * p) (antiT (castBoard P₂ hspan)) := by
    intro a h hak
    obtain ⟨-, hpc⟩ := hcomp a 1 h
    have hlt : a * p + (p + w) ≤ Prof.span P₂ := by
      obtain ⟨A, B, hc, -, hA, hB⟩ := h
      have := rows_lt_span P₂ (posComp_b hc).1
      have e : (a + 1) * p = a * p + p := by ring
      omega
    obtain ⟨hKc, hKr⟩ := hKwin _ hpc
    obtain ⟨HC, HI, HCT, HIT⟩ := comp_flags_of_setting P₂ K hsK hmsp hwp hini hterm hKc hKr
    have ht := cellStartY_turn_of_posComp P₂ (by omega) hlt hpc rfl hwp cwT cp cpT HC HI HCT HIT
    have e : Prof.span P₂ - (a * p + (p + w)) = k * p := by
      have : (a + 1) * p = (M - k) * p := by rw [hak]
      have h2 : (M - k) * p = M * p - k * p := Nat.sub_mul _ _ _
      have h3 := Nat.mul_le_mul_right p (show k ≤ M by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rw [e] at ht
    exact cellStartY_cast_turn P₂ hspan ht
  rcases hattain with ⟨l, hl⟩ | ⟨a, l, hl, hal⟩
  · obtain ⟨rfl, -⟩ := hcomp k l hl
    exact Or.inl (startP k hl)
  · obtain ⟨rfl, -⟩ := hcomp a l hl
    exact Or.inr (startT a hl hal)

end SkewRestorationClock.Cell
