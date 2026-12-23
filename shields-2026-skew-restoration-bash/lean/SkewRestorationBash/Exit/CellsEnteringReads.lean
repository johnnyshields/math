/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEnterFull
import SkewRestorationBash.Exit.CellsKerEntry
import SkewRestorationBash.Exit.CellsThreeBandProof
import SkewRestorationBash.CentralOccupiedGrid
import SkewRestorationBash.Exit.CellsTerminalKill

/-!
# The cut and the window row of a read at a bounding grid

A read of the setting at the grid `t` that precedes a free run is free at `t`, or it holds the
end of the child that started at `(t - 1) p`: a child that started at `t p` would occupy the
first grid of the run.  In the first case the normalized whole inverse of the read has the
physical square cut at `t p` and its row `(t - 1) p` on the window of `t` is zero.  In the second
case the stencil of the occupied child (`actual_grid_cell_stencil`) is the only entry across
`t p` from a row before it: the row `(t - 1) p`, on the columns up to `t p + w`, equal to
`-χ⁻¹` times the gap row of the cell product.  Either way the read has the cut with the
exceptional row and the row proportional to the gap row, which are the inputs `cH`, `rH` (and the
three analogues) of `cells_entering_matrix`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField topQuotientOf)

/-- The row before the cut is before the cut. -/
theorem pred_mul_lt {t p : ℕ} (ht1 : 1 ≤ t) (hp : 0 < p) : (t - 1) * p < t * p :=
  Nat.mul_lt_mul_of_pos_right (by omega) hp

/-- **A read free at the grid `t`: the cut with exceptional row, and the window row zero.** -/
theorem free_read_exc {D : Diagram} {n p w t : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (ht1 : 1 ≤ t) (hp : 0 < p)
    (htw : t * p + 0 + (w + 1) ≤ n + 1) (hq : (t - 1) * p < n + 1)
    (hcut : ∀ c ∈ ({1 * p, t * p, (1 + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore D c) (ρ : Fin (w + 1) → CohField) :
    CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} ((t - 1) * p) (t * p) w
        (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized ∧
      ∃ κ : CohField, ∀ l : Fin (w + 1),
        (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized ⟨(t - 1) * p, hq⟩
          (strideWindow htw l) = κ * ρ l := by
  have hC := whole_cap_cutLower hT hcut
  refine ⟨fun x z c hc hxc hcz hne => absurd (hC x z ⟨c, hc, hxc, hcz⟩) hne, 0, fun l => ?_⟩
  rw [zero_mul]
  refine hC _ _ ⟨t * p, by simp, pred_mul_lt ht1 hp, ?_⟩
  simp only [strideWindow]; omega

/-- **A read holding the end of the child that started at `(t - 1) p`: the cut with exceptional row,
and the window row proportional to the gap row of the cell product.**  The cuts at the first grid
and at `(1 + t) p + w + 1` are physical square cuts of the read. -/
theorem ending_read_exc {η : MarkedInner} (hη : η.IsLegal) {D : Diagram} {n t : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (ht1 : 1 ≤ t)
    {hw : (t - 1) * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := (t - 1) * η.period.toNat) (l := η.period.toNat) hT hw)
    (htw : t * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hq : (t - 1) * η.period.toNat < n + 1)
    (hcut : ∀ c ∈ ({1 * η.period.toNat, (1 + t) * η.period.toNat + η.width + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore D c) :
    CutLowerExc {1 * η.period.toNat, t * η.period.toNat,
        (1 + t) * η.period.toNat + η.width + 1} ((t - 1) * η.period.toNat) (t * η.period.toNat)
        η.width (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized ∧
      ∃ κ : CohField, ∀ l : Fin (η.width + 1),
        (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized ⟨(t - 1) * η.period.toNat, hq⟩
          (strideWindow htw l) = κ * gapRow η.width (centralNativeCellProduct η) l := by
  have hpc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hp : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hwp : η.width < η.period.toNat := by
    have h : (η.width : ℤ) < η.period := hη.2.2.1.2
    omega
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have e : (k + 1 - 1) * η.period.toNat + η.period.toNat = (k + 1) * η.period.toNat := by
    simp [Nat.succ_mul]
  have hstencil := actual_grid_cell_stencil A.cell (le_refl _) (by omega) (by omega)
  have hC := whole_cap_cutLower hT hcut
  refine ⟨?_, -(topQuotientOf physicalLetters (chartBeta η.E))⁻¹, fun l => ?_⟩
  · intro x z c hc hxc hcz hne
    by_cases hct : c = (k + 1) * η.period.toNat
    · subst hct
      have h1 := hstencil x z (by omega) (by omega)
      rw [h1] at hne
      unfold gridStencil at hne
      simp only [Matrix.of_apply] at hne
      by_contra hcon
      apply hne
      refine ite_eq_right_iff.mpr fun ⟨hx, hz⟩ => ?_
      exact absurd ⟨hx, rfl, by omega⟩ hcon
    · have hc' : c ∈ ({1 * η.period.toNat, (1 + (k + 1)) * η.period.toNat + η.width + 1} :
          Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
        tauto
      exact absurd (hC x z ⟨c, hc', hxc, hcz⟩) hne
  · exact occupied_window_row A.cell (le_refl _) (by omega) (by omega) hp (by omega) (by omega)
      htw hq l

/-- **The cut and the window row of a read at the grid `t`.**  The cut at `t p` with the exceptional
row `(t - 1) p`, and the window row of that row proportional to the gap row of the cell product
`T`.  `free_read_exc` and `ending_read_exc` establish it for the two kinds of read at a bounding
grid. -/
def ReadExc (T : PowerSeries CohField) {D : Diagram} {n : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w t : ℕ)
    (htw : t * p + 0 + (w + 1) ≤ n + 1) (hq : (t - 1) * p < n + 1) : Prop :=
  CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} ((t - 1) * p) (t * p) w
      (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized ∧
    ∃ κ : CohField, ∀ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized ⟨(t - 1) * p, hq⟩
        (strideWindow htw l) = κ * gapRow w T l

theorem free_read_readExc {D : Diagram} {n p w t : ℕ} (T : PowerSeries CohField)
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (ht1 : 1 ≤ t) (hp : 0 < p)
    (htw : t * p + 0 + (w + 1) ≤ n + 1) (hq : (t - 1) * p < n + 1)
    (hcut : ∀ c ∈ ({1 * p, t * p, (1 + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore D c) : ReadExc T hT p w t htw hq :=
  free_read_exc hT ht1 hp htw hq hcut (gapRow w T)

theorem ending_read_readExc {η : MarkedInner} (hη : η.IsLegal) {D : Diagram} {n t : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (ht1 : 1 ≤ t)
    {hw : (t - 1) * η.period.toNat + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := (t - 1) * η.period.toNat) (l := η.period.toNat) hT hw)
    (htw : t * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hq : (t - 1) * η.period.toNat < n + 1)
    (hcut : ∀ c ∈ ({1 * η.period.toNat, (1 + t) * η.period.toNat + η.width + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore D c) :
    ReadExc (centralNativeCellProduct η) hT η.period.toNat η.width t htw hq :=
  ending_read_exc hη hT ht1 A htw hq hcut

/-- **The entering matrix equation at a bounding grid `t ≥ 2`, from the four reads.**  Each of the
four reads has the cut and the window row (`ReadExc`, one of `free_read_readExc`,
`ending_read_readExc`); the defect row is the gap row of the cell product.  The predecessor
statements `hpredN`, `hpredO`, `hFt`, `hFrt` on the tangents, the first-grid facts `hcal`, `hΔ`, and
the terminal kill of the node `X = headWin H (1 + t) - headWin F (1 + t)` are the remaining
hypotheses; the terminal kill gives the last-column input of `cells_entering_matrix` for every
shift. -/
theorem cells_entering_matrix_of_reads {F H : Diagram} {n p w t L : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (ht : 2 ≤ t) (hs : 1 * p + 0 + (w + 1) ≤ n + 1)
    (htw : t * p + 0 + (w + 1) ≤ n + 1) (hm : (1 + t) * p + 0 + (w + 1) ≤ n + 1)
    (hq : (t - 1) * p < n + 1) (T : PowerSeries CohField) (hT0 : PowerSeries.coeff 0 T = 1)
    (eH : ReadExc T hHT p w t htw hq) (eHr : ReadExc T hHrT p w t htw hq)
    (eF : ReadExc T hFT p w t htw hq) (eFr : ReadExc T hFrT p w t htw hq)
    (hpredN : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHT p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        headWin hFT p w t *ᵥ tdVec w d' hd' (gapRow w T))
    (hpredO : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHrT p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        headWin hFrT p w t *ᵥ tdVec w d' hd' (gapRow w T))
    (d : ℕ) (hd : d < w + 1) (S : ℕ) (N O : H8NativeRead w)
    (hρK : ∀ j, gapRow w T j ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) i j ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N.zeroModel - O.zeroModel) i j ∈ centralOtherRaws S)
    (hFt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFT p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        N.zeroModel *ᵥ tdVec w d' hd' (gapRow w T))
    (hFrt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFrT p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        O.zeroModel *ᵥ tdVec w d' hd' (gapRow w T))
    (hFm : headWin hFT p w (1 + t) = N.zeroModel) (hFrm : headWin hFrT p w (1 + t) = O.zeroModel)
    (hcal : ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd (gapRow w T)) i) < 1)
    (hΔ : ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ
      tdVec w d hd (gapRow w T)) i) < 1)
    (h0w : (N.zeroModel - O.zeroModel) 0 (Fin.last w) = 0)
    (hsupp : ∀ a : Fin (w + 1), a.val + L < w → (N.zeroModel - O.zeroModel) a (Fin.last w) = 0)
    (hkill : TerminalKill L (headWin hHT p w (1 + t) - headWin hFT p w (1 + t))) :
    (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) *
      ((ordinaryStrideShift CohField (w + 1) d -
          gapRow w T ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N.zeroModel - O.zeroModel) +
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd (gapRow w T))) = 0 := by
  obtain ⟨cH, κH, rH⟩ := eH
  obtain ⟨cHr, κHr, rHr⟩ := eHr
  obtain ⟨cF, κF, rF⟩ := eF
  obtain ⟨cFr, κFr, rFr⟩ := eFr
  refine cells_entering_matrix hF hH hwhole hFT hFrT hHT hHrT hp ht
    (pred_mul_lt (by omega) hp) hs htw hm cH cHr cF cFr (gapRow w T) (gapRow_last T hT0)
    κH κHr κF κFr rH rHr rF rFr hpredN hpredO d hd S N O hρK hXK hD0K hFt hFrt hFm hFrm hcal hΔ ?_
  exact kill_Kd_last_col _ _ hkill h0w hsupp (gapRow w T) d hd

end SkewRestorationBash
