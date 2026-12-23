/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFirstGridMate

/-!
# The tangent statement of a free first head

`FreeHeadTangentNative S hT N T p` states, for the head window `Q = headWin hT p w 1` of a read at the
first grid, that `(Q - N.zeroModel) t_d` has `centralInfinity`-valuation below one for every tangent
`t_d`, `d < w`, of the defect row `gapRow w T`.  Equivalently, `Q` is the native zero model plus a
column times `ρ`, modulo the maximal ideal at `χ = ∞`.

This is the rank-one statement of a free first head: the paper's ``Thus by
\cref{rs:terminal-high-blocks} and the actual long-end spectra, \(X^-=X=u\rho\)''
(`rs:terminal-first-defect`) together with ``\cref{subsec:terminal-high-blocks-h4} gives exactly the
reference zero operator plus \(X^\sigma\)''.  Only the last column of the head window is known from
the coframe shape of the first free grid (`first_free_grid_coframe_shift`); the columns `d < w` are the
content of this statement.  It is a hypothesis here.

From it the first-grid inputs `hΔ` and `hcal` of a run follow
(`first_grid_diff_lt_one_of_tangent`, `first_grid_cal_lt_one_of_tangent`).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The tangent statement of a first head against a native zero model.** -/
def FreeHeadTangentNative {D : Diagram} {n : ℕ}
    (S : ℕ) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {w : ℕ} (N : H8NativeRead w)
    (T : PowerSeries CohField) (p : ℕ) : Prop :=
  ∀ d (hd : d < w + 1), d < w → ∀ i,
    centralInfinity S (((headWin hT p w 1 - N.zeroModel) *ᵥ tdVec w d hd (gapRow w T)) i) < 1

theorem tdVec_last {w : ℕ} (T : PowerSeries CohField) (hT : PowerSeries.coeff 0 T = 1)
    (hd : w < w + 1) : tdVec w w hd (gapRow w T) = 0 := by
  unfold tdVec
  have h : gapRow w T ⟨w, hd⟩ = 1 := gapRow_last (w := w) T hT
  rw [h, one_smul]
  have : (Pi.single (⟨w, hd⟩ : Fin (w + 1)) (1 : CohField) : Fin (w + 1) → CohField) =
      Pi.single (Fin.last w) 1 := rfl
  rw [this, sub_self]

theorem FreeHeadTangentNative.all {D : Diagram} {n : ℕ} {S : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {w : ℕ} {N : H8NativeRead w}
    {T : PowerSeries CohField} {p : ℕ} (h : FreeHeadTangentNative S hT N T p)
    (hT0 : PowerSeries.coeff 0 T = 1) (d : ℕ) (hd : d < w + 1) (i : Fin (w + 1)) :
    centralInfinity S (((headWin hT p w 1 - N.zeroModel) *ᵥ tdVec w d hd (gapRow w T)) i) < 1 := by
  by_cases hdw : d < w
  · exact h d hd hdw i
  · have : d = w := by omega
    subst this
    rw [tdVec_last T hT0 hd, Matrix.mulVec_zero, Pi.zero_apply]
    exact centralInfinity_zero_lt_one S

/-- **`hΔ` at the first grid, from the tangent statement for the mate and the source.** -/
theorem first_grid_diff_lt_one_of_tangent {F H : Diagram} {n p w S : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (N : H8NativeRead w)
    (T : PowerSeries CohField) (hT0 : PowerSeries.coeff 0 T = 1)
    (hH : FreeHeadTangentNative S hHT N T p) (hF : FreeHeadTangentNative S hFT N T p)
    (d : ℕ) (hd : d < w + 1) :
    ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ
      tdVec w d hd (gapRow w T)) i) < 1 := by
  intro i
  have e : (headWin hHT p w 1 - headWin hFT p w 1) *ᵥ tdVec w d hd (gapRow w T) =
      (headWin hHT p w 1 - N.zeroModel) *ᵥ tdVec w d hd (gapRow w T) -
        (headWin hFT p w 1 - N.zeroModel) *ᵥ tdVec w d hd (gapRow w T) := by
    rw [← Matrix.sub_mulVec]; congr 1; abel
  rw [e, Pi.sub_apply]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
    (max_lt (hH.all hT0 d hd i) (hF.all hT0 d hd i))

/-- **`hcal` at the first grid, from the tangent statement for the two source reads.** -/
theorem first_grid_cal_lt_one_of_tangent {F : Diagram} {n p w S : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (N O : H8NativeRead w)
    (T : PowerSeries CohField) (hT0 : PowerSeries.coeff 0 T = 1)
    (hF : FreeHeadTangentNative S hFT N T p) (hFr : FreeHeadTangentNative S hFrT O T p)
    (d : ℕ) (hd : d < w + 1) :
    ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd (gapRow w T)) i) < 1 := by
  intro i
  have e : ((N.zeroModel - O.zeroModel) - (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ
      tdVec w d hd (gapRow w T) =
      (headWin hFrT p w 1 - O.zeroModel) *ᵥ tdVec w d hd (gapRow w T) -
        (headWin hFT p w 1 - N.zeroModel) *ᵥ tdVec w d hd (gapRow w T) := by
    rw [← Matrix.sub_mulVec]; congr 1; abel
  rw [e, Pi.sub_apply]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
    (max_lt (hFr.all hT0 d hd i) (hF.all hT0 d hd i))

end SkewRestorationBash
