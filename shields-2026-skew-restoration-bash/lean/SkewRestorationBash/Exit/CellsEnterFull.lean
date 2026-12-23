/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsD0Facts
import SkewRestorationBash.Exit.CellsSpanningZero
import SkewRestorationBash.Exit.CellsEnterFinal
import SkewRestorationBash.Exit.TerminalUColumn
import SkewRestorationBash.Exit.CellsFirstHeadResidue

/-!
# The entering equation as a full matrix equation

`cells_entering_exact` holds on a vector `v` whose window row sums vanish.  With a defect row `ρ`,
`ρ_w = 1`, each of the four reads has row `c₀` on the window proportional to `ρ` (the stencil row of an
occupied read, `occupied_window_row`; zero for a read free at the window, `free_window_row_zero`), so
every tangent `t_{d'}`, `d' < w`, satisfies the hypotheses (`row_sum_td_zero`).  The last column of
`K_d = T' D_0 + Ω` vanishes for `d ≥ L`; the equation needs only that `X` kills `K_d e_w` (`Kd_last_col_zero`, the terminal last-column theorem with the three
facts of `D_0`).  A matrix vanishing on every `t_{d'}` and on `e_w` is zero (`matrix_zero_of_td`), so
`X K_d = 0` as a matrix (`cells_entering_matrix`).  The predecessor agreement `hpredN`, `hpredO` is taken
on the tangents only.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Full

variable {w : ℕ}

theorem matrix_zero_of_td (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (ρ : Fin (w + 1) → CohField)
    (hker : ∀ d' (hd' : d' < w + 1), d' < w → M *ᵥ tdVec w d' hd' ρ = 0)
    (hlast : M *ᵥ Pi.single (Fin.last w) 1 = 0) : M = 0 := by
  ext i j
  by_cases hj : j = Fin.last w
  · subst hj
    have := congrFun hlast i
    simpa [Matrix.mulVec_single_one] using this
  · have hjw : j.val < w := by
      have := j.isLt
      have : j.val ≠ w := fun h => hj (Fin.ext (by simpa using h))
      omega
    have h1 := congrFun (hker j.val j.isLt hjw) i
    have h2 : M i (Fin.last w) = 0 := by
      simpa [Matrix.mulVec_single_one] using congrFun hlast i
    have hsingle : (Pi.single j (1 : CohField) : Fin (w + 1) → CohField) =
        tdVec w j.val j.isLt ρ + ρ ⟨j.val, j.isLt⟩ • Pi.single (Fin.last w) 1 := by
      unfold tdVec
      simp only [sub_add_cancel]
    have hj' : (⟨j.val, j.isLt⟩ : Fin (w + 1)) = j := Fin.ext rfl
    have := congrFun (congrArg (fun u => M *ᵥ u) hsingle) i
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h1, Matrix.mulVec_single_one] at this
    simpa [h2, hj'] using this

/-- **The last column of `K_d` vanishes for `d ≥ L`.**  `K_d = T' D_0 + Ω` with `Ω` the multiplier of
`D_0 t_d`; the three facts of `D_0` give the vanishing through the terminal last-column theorem. -/
theorem Kd_last_col_zero (N O : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse) :
    ∃ L ≤ w, ∀ (d : ℕ) (hd : d < w + 1), L ≤ d → ∀ ρ : Fin (w + 1) → CohField,
      ((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N.zeroModel - O.zeroModel) +
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)) *ᵥ
          (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) = 0 := by
  obtain ⟨h0w, ⟨L, hLw, hsupp⟩, hΨ⟩ := D0_facts_of_turn N O hg0 hh0 hturn
  refine ⟨L, hLw, fun d hd hLd ρ => ?_⟩
  ext i
  rw [Matrix.mulVec_single_one]
  have := terminal_U_last_col_zero_of_reflection O.gauge N.gauge
    (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
    (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
    (N.zeroModel - O.zeroModel) L hLw h0w hsupp hΨ ρ ⟨d, hd⟩ hLd i
  simpa [tdVec, connMat, terminalMult] using this

/-- A row proportional to a defect row `ρ` with `ρ_w = 1` annihilates every tangent `t_d`. -/
theorem row_sum_td_zero {w : ℕ} (ρ : Fin (w + 1) → CohField) (hρw : ρ (Fin.last w) = 1)
    (row : Fin (w + 1) → CohField) (κ : CohField) (hrow : ∀ l, row l = κ * ρ l)
    (d : ℕ) (hd : d < w + 1) :
    ∑ l : Fin (w + 1), row l * tdVec w d hd ρ l = 0 := by
  have : ∀ l, row l * tdVec w d hd ρ l = κ * (ρ l * tdVec w d hd ρ l) := fun l => by
    rw [hrow l]; ring
  simp only [this]
  rw [← Finset.mul_sum]
  have h2 : ∑ l : Fin (w + 1), ρ l * tdVec w d hd ρ l = 0 := by
    have hs : ∑ l : Fin (w + 1), ρ l * tdVec w d hd ρ l =
        ρ ⟨d, hd⟩ - ρ ⟨d, hd⟩ * ρ (Fin.last w) := by
      unfold tdVec
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      simp [Pi.single_apply, mul_comm]
    rw [hs, hρw]; ring
  rw [h2, mul_zero]

/-- The tangent `t_d` has entries in any subfield containing the entries of `ρ`. -/
theorem tdVec_mem {w : ℕ} (K : Subfield CohField) (ρ : Fin (w + 1) → CohField)
    (hρ : ∀ j, ρ j ∈ K) (d : ℕ) (hd : d < w + 1) : ∀ j, tdVec w d hd ρ j ∈ K := by
  intro j
  unfold tdVec
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine K.sub_mem ?_ (K.mul_mem (hρ _) ?_)
  · rw [Pi.single_apply]; split_ifs
    · exact K.one_mem
    · exact K.zero_mem
  · rw [Pi.single_apply]; split_ifs
    · exact K.one_mem
    · exact K.zero_mem

end Full

theorem cells_entering_matrix {F H : Diagram} {n p w t c₀ : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (ht : 2 ≤ t) (hc₀ : c₀ < t * p)
    (hs : 1 * p + 0 + (w + 1) ≤ n + 1) (htw : t * p + 0 + (w + 1) ≤ n + 1)
    (hm : (1 + t) * p + 0 + (w + 1) ≤ n + 1)
    (cH : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized)
    (cHr : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized)
    (cF : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized)
    (cFr : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized)
    (ρ : Fin (w + 1) → CohField) (hρw : ρ (Fin.last w) = 1)
    (κH κHr κF κFr : CohField)
    (rH : ∀ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized ⟨c₀, by omega⟩
        (strideWindow htw l) = κH * ρ l)
    (rHr : ∀ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized ⟨c₀, by omega⟩
        (strideWindow htw l) = κHr * ρ l)
    (rF : ∀ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized ⟨c₀, by omega⟩
        (strideWindow htw l) = κF * ρ l)
    (rFr : ∀ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized ⟨c₀, by omega⟩
        (strideWindow htw l) = κFr * ρ l)
    (hpredN : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHT p w t *ᵥ tdVec w d' hd' ρ = headWin hFT p w t *ᵥ tdVec w d' hd' ρ)
    (hpredO : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHrT p w t *ᵥ tdVec w d' hd' ρ = headWin hFrT p w t *ᵥ tdVec w d' hd' ρ)
    (d : ℕ) (hd : d < w + 1) (S : ℕ) (N O : H8NativeRead w)
    (hρK : ∀ j, ρ j ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) i j ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N.zeroModel - O.zeroModel) i j ∈ centralOtherRaws S)
    (hFt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFT p w t *ᵥ tdVec w d' hd' ρ = N.zeroModel *ᵥ tdVec w d' hd' ρ)
    (hFrt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFrT p w t *ᵥ tdVec w d' hd' ρ = O.zeroModel *ᵥ tdVec w d' hd' ρ)
    (hFm : headWin hFT p w (1 + t) = N.zeroModel) (hFrm : headWin hFrT p w (1 + t) = O.zeroModel)
    (hcal : ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd ρ) i) < 1)
    (hΔ : ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ tdVec w d hd ρ) i) < 1)
    (hlast : (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) *ᵥ
        (((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N.zeroModel - O.zeroModel) + connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)) *ᵥ
        (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) = 0) :
    (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) *
      ((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N.zeroModel - O.zeroModel) + connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)) = 0 := by
  refine matrix_zero_of_td _ ρ (fun d' hd' hlt => ?_) ?_
  · have := cells_entering_exact hF hH hwhole hFT hFrT hHT hHrT hp ht hc₀ hs htw hm cH cHr cF cFr
      (tdVec w d' hd' ρ)
      (row_sum_td_zero ρ hρw _ κH rH d' hd') (row_sum_td_zero ρ hρw _ κHr rHr d' hd')
      (row_sum_td_zero ρ hρw _ κF rF d' hd') (row_sum_td_zero ρ hρw _ κFr rFr d' hd')
      (hpredN d' hd' hlt) (hpredO d' hd' hlt) d hd S N O ρ (hρK _) hXK hD0K
      (tdVec_mem _ ρ hρK d' hd') (hFt d' hd' hlt) (hFrt d' hd' hlt) hFm hFrm hcal hΔ
    simp only at this
    simpa only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_add] using this
  · rw [← Matrix.mulVec_mulVec]; exact hlast

/-- **The window row of an occupied read is proportional to the gap row.**  A placed cell starting at
`q` whose terminal input sits at the window's last column, `q + S = g + w`, has the stencil row
`-χ⁻¹ [z^{w-l}] T` on the window columns `g + l`. -/
theorem occupied_window_row {n q S l p g w : ℕ} {hw : q + (S + 1) ≤ n + 1}
    {B : PhysicalCoframeCap n} {T : PowerSeries CohField} {χ : CohField}
    (C : ActualGridCell (l := l) (p := p) hw B T χ)
    (hl : l ≤ p) (hlw : l ≤ S + 1) (hSl : S - l < p) (hlpos : 0 < l)
    (hqg : q + l ≤ g) (hSg : q + S = g + w) (hgw : g + (w + 1) ≤ n + 1) (hq : q < n + 1)
    (j : Fin (w + 1)) :
    B.normalized ⟨q, hq⟩ (strideWindow hgw j) = (-χ⁻¹) * gapRow w T j := by
  have h := actual_grid_cell_stencil C hl hlw hSl ⟨q, hq⟩ (strideWindow hgw j)
    (by simp only; omega) (by simp only [strideWindow]; omega)
  rw [h, gapRow_apply]
  unfold gridStencil
  simp only [Matrix.of_apply, strideWindow]
  have hj := j.isLt
  have hle : g + j.val ≤ q + S := by omega
  simp [hle, show q + S - (g + j.val) = w - j.val by omega]

/-- A read free at the window has zero row there, hence a multiple `0 · ρ`. -/
theorem free_window_row_zero {n c₀ g w : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField)
    (hgw : g + (w + 1) ≤ n + 1) (hc₀ : c₀ < n + 1)
    (hcut : ∀ z : Fin (n + 1), g ≤ z.val → Q ⟨c₀, hc₀⟩ z = 0) (ρ : Fin (w + 1) → CohField)
    (j : Fin (w + 1)) :
    Q ⟨c₀, hc₀⟩ (strideWindow hgw j) = 0 * ρ j := by
  rw [zero_mul]
  exact hcut _ (by simp only [strideWindow]; omega)

end SkewRestorationBash
