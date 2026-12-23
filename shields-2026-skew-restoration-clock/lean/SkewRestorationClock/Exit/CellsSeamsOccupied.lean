/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsPlacedChild

/-!
# Seam words at the grids of a high child

The seam position `jp` is the first position of the head interval.  When a high child starts at
`jp` it is the child's first position, where the mate has the column flag and no row flag; when
a child starts at the previous grid it is the position `p` of the child's window.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos)

/-- At the first position of a placed block, the mate has the column flag and no row flag. -/
theorem cells_placed_start {H : Diagram} (hH : IsConnectedSkew H) {n : ℕ}
    (hspan : span H = n + 1) {c S : ℕ} (hc0 : 0 < c)
    (hP : PlacedPositiveComponent (chartBeta H) c (c + S)) :
    Xw H (c : ℤ) = 0 ∧ Yw H (c : ℤ) = 1 := by
  obtain ⟨m, E, he, en, hS, h1, h2, e, hr, hc⟩ := hP
  have hSE : SkewCoframeRigidity.Coframe.span E = S := by omega
  subst hSE
  have hfl := cells_placed_flags E h1 (by simpa [Nat.add_assoc] using h2) e hr hc 0 (Nat.zero_le _)
  simp only [Nat.add_zero] at hfl
  have hl : E.col (Fin.last m) = 0 := en
  have hrow0 : E.row 0 = (SkewCoframeRigidity.Coframe.span E : ℤ) :=
    SkewCoframeRigidity.Coframe.row_zero_eq E hl
  have hspB : SkewCoframeRigidity.Coframe.span (chartBeta H) = span H := by
    apply Int.ofNat_injective
    exact (SkewCoframeRigidity.Coframe.row_zero_eq (chartBeta H)
      (cellProfile H).2.zeta_last).symm.trans (SkewRibbonPeriod.span_eq_xi_zero hH).symm
  have hSn : c + SkewCoframeRigidity.Coframe.span E ≤ n := by
    have h0 := hr 0
    have h3 := SkewCoframeRigidity.Coframe.rowPos_lt_span (chartBeta H) (e 0).val
    rw [hspB, hspan] at h3
    omega
  have hHT := cells_top_of_span hH hspan
  have hpos : 0 < SkewCoframeRigidity.Coframe.span E := by
    have h5 := E.row_nonempty 0
    have h6 : E.col (Fin.last m) ≤ E.col 0 := E.col_strictAnti.antitone (Fin.zero_le _)
    omega
  have bH := cells_beta_flags_iff_words hH hHT (k := c) hc0 (by omega)
  have hspH : c ≤ span H := by omega
  constructor
  · have hno : ¬ ∃ i, E.row i = ((0 : ℕ) : ℤ) := by
      rintro ⟨i, hi⟩
      have h5 := E.row_nonempty i
      have h6 : E.col (Fin.last m) ≤ E.col i := E.col_strictAnti.antitone (Fin.le_last _)
      omega
    have hb := Xw_bit hH (k := (c : ℤ)) (by positivity) (by exact_mod_cast hspH)
    rcases hb with h | h
    · exact h
    · exact absurd (hfl.1.mp (bH.1.mpr h)) hno
  · exact bH.2.mp (hfl.2.mpr ⟨Fin.last m, by simpa using hl⟩)

/-- Seam words at grids with no high child at the grid or the previous one. -/
def CellsSeamsFree (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → 0 < ω.widthZ → ∀ s t, ω.HasPhases s t →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D → ¬ CellsStartsAt H ω (j - 1) → ¬ CellsStartsAt H ω j →
        (0 ∉ holesB ω.case s t → Xw H ((j : ℤ) * ω.period) = Xw ω.E ω.period) ∧
        (0 ∉ holesA ω.case s t → Yw H ((j : ℤ) * ω.period) = Yw ω.E ω.period)

/-- The seam words at one interior grid, given the free-grid case. -/
theorem cellsSeamsAt_of_free {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    {ω : MarkedInner} (hω : CellsMarkData H χ ω) (hw : 0 < ω.widthZ) {s t : ℤ}
    (hph : ω.HasPhases s t) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k < span χ.D)
    (hfree : ¬ CellsStartsAt H ω (k - 1) → ¬ CellsStartsAt H ω k →
      (0 ∉ holesB ω.case s t → Xw H ((k : ℤ) * ω.period) = Xw ω.E ω.period) ∧
      (0 ∉ holesA ω.case s t → Yw H ((k : ℤ) * ω.period) = Yw ω.E ω.period)) :
    (0 ∉ holesB ω.case s t → Xw H ((k : ℤ) * ω.period) = Xw ω.E ω.period) ∧
    (0 ∉ holesA ω.case s t → Yw H ((k : ℤ) * ω.period) = Yw ω.E ω.period) := by
  by_cases hocc : CellsStartsAt H ω (k - 1) ∨ CellsStartsAt H ω k
  swap
  · exact hfree (fun h => hocc (Or.inl h)) (fun h => hocc (Or.inr h))
  have hωl := hω.1
  have hpZ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hωl.period_pos.le
  have hwZ : ω.widthZ = (ω.width : ℤ) := rfl
  obtain ⟨hχ, -, -, -, -⟩ := id hset
  have hq : 2 ≤ ω.period := by
    obtain ⟨hproper, -, -⟩ := id hχ
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by exact_mod_cast hproper.two_le_period
    rw [hproper.period_toNat] at hnat
    have : ω.period = χ.ω.period := hω.2.1
    rw [this]; exact hnat
  have hWne : ω.W.Nonempty := by
    by_contra hne
    have hW0 : ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have : ω.width = 0 := by simp [MarkedInner.width, span, contents, hW0]
    omega
  obtain ⟨hphase⟩ : Nonempty (ω.IsPhases s t) := by
    rcases hph with ⟨hW0, -, -⟩ | ⟨-, hp⟩
    · exact absurd hW0 hWne.ne_empty
    · exact ⟨hp⟩
  have hjp : ((k : ℤ) * ω.period) = ((k * ω.period.toNat : ℕ) : ℤ) := by
    push_cast; rw [hpZ]
  have hp2 : 2 ≤ ω.period.toNat := by omega
  have hspan : span H = (span H - 1) + 1 := by
    have := span_pos hset.2.1; omega
  rw [hjp]
  rcases hocc with hst | hst
  · -- a child starts at the previous grid: the seam is position p of its window
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hst
    have hc := cellsWindowWords_of_child (cellsPlacedIsChild n) F H χ hset ω hω
      (k' * ω.period.toNat) hst ω.period.toNat (by omega) (by omega)
    have e : (k' + 1) * ω.period.toNat = k' * ω.period.toNat + ω.period.toNat := by ring
    rw [e]
    rw [hpZ] at hc
    exact ⟨fun _ => hc.1, fun _ => hc.2⟩
  · -- a child starts at this grid: the seam is its first position
    have hc0 : 0 < k * ω.period.toNat := Nat.mul_pos (by omega) (by omega)
    have hs0 := cells_placed_start hset.2.1 hspan hc0 hst
    have hper := cells_mark_periodic ⟨hωl, hWne⟩ hphase hq (x := 0) le_rfl (by omega)
    simp only [add_zero] at hper
    refine ⟨fun hh => ?_, fun hh => ?_⟩
    · rw [hs0.1, hper.1 hh, Xw_zero]
    · rw [hs0.2, hper.2 hh, Yw_zero]


/-- The interior seam words at positive width follow from the free grids; the grids of a high
child are proved. -/
theorem cellsSeamsInteriorPos_of_free {n : ℕ} (hF : CellsSeamsFree n) :
    CellsSeamsInteriorPos n := by
  intro F H χ hset ω hω hcen hw s t hph j hj0 hj
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0.le).symm⟩
  have hk1 : 1 ≤ k := by omega
  have hkM : k < span χ.D := by exact_mod_cast hj
  exact cellsSeamsAt_of_free hset hω hw hph hk1 hkM
    (fun h1 h2 => hF F H χ hset ω hω hcen hw s t hph k hk1 hkM h1 h2)

/-- The word of every position of the head interval `[jp, jp + w]` at a free grid, the seam
position included. -/
def CellsFreeHeadWords (n : ℕ) : Prop :=
  CellsHeadsFree n ∧ CellsSeamsFree n

/-- The pure-cell chart obligation from the words on the head intervals of free grids alone:
every other word is proved. -/
theorem topologyChartExitAt_cells_of_free_grids {n : ℕ} (hJ : JointPackage n)
    (h : CellsFreeHeadWords n) : TopologyChartExitAt (n + 1) .cells :=
  topologyChartExitAt_cells_of_free_heads hJ h.1 (cellsSeamsInteriorPos_of_free h.2)

end SkewRestorationClock
