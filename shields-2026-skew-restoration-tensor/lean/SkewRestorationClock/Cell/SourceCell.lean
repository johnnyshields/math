/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceCell.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CopyWindow
import SkewRestorationClock.Cell.SourceHeads
import SkewRestorationClock.Cell.SourceStrip

/-!
# The head blocks of a board at a cell, from the child board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:cell-blocks`): "On the source a free neutral head and the terminal head act
alike on `R_0`."

For a read `R : CellRead H L C I g y p w W` of the cell `[g, y]` of a board `L` with the cut of the
proper cell inverse at `g + p`, and `LY` the child board of the cell:
* `initial_block_eq_of_cut`: the initial block of `properP` (board gauge) is that of `pCell`
  (cell gauge): the corrections of the gauge change `T(Q)` involve `Q_k`, `k ≥ p`, and the cross
  terms of `pCell` between the initial rows and the columns `≥ g + p` vanish under the cut;
* `child_heads_of_cellRead`: the initial head of `projOp LY` agrees off the first row with the head
  block of `projOp L` at `g` (`first_head_block`), and the terminal head of `projOp LY` acts on
  `R_0` as the head block of `projOp L` at `g + p` (`last_head_block`).

Scope.  These theorems concern a source border (a `BorderHeads` built from occurrences of the
prime in the source) of a strip `ω.compose R`.  For a row outer `R` the source has no occurrence of
a prime of span `≥ p` (`Strip.no_occurrence_row_strip`), so they are not instantiable for a row
source; they are algebraic reductions meant for composites `ω.compose A` whose cells are
components.  They are not results about the tied strip with a row source.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Words SkewRestorationClock.Strip Matrix Finset PowerSeries

variable {K : Type*} [Field K] {n : ℕ}

/-- Left multiplication by `T(Q)` on a row `g + i`, `i < p`, when `Q = 1 + O(z^p)`. -/
theorem toep_mul_row_low (Q : K⟦X⟧) (X : Matrix (Fin n) (Fin n) K) {g i p : ℕ} (hr : g + i < n)
    (hQ : ∀ k, 1 ≤ k → k < p → coeff k Q = 0) (hip : i < p)
    (hX : ∀ a : Fin n, (a : ℕ) ≤ g → ∀ c, X a c = 0) (c : Fin n) :
    (toep n Q * X) ⟨g + i, hr⟩ c = coeff 0 Q * X ⟨g + i, hr⟩ c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨g + i, hr⟩]
  · rw [toep_apply]; simp
  · intro k _ hk
    rw [toep_apply]
    by_cases h : (k : ℕ) ≤ g + i
    · have hne : (k : ℕ) ≠ g + i := fun e => hk (Fin.ext e)
      simp only [Fin.val_mk, if_pos h]
      by_cases hkg : (k : ℕ) ≤ g
      · rw [hX k hkg c, mul_zero]
      · rw [hQ _ (by omega) (by omega), zero_mul]
    · simp only [Fin.val_mk, if_neg h, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Right multiplication by `T(Q_i)` on a column `c`, when the entries of the row `a` beyond `c + p`
vanish. -/
theorem mul_toep_col_row (Qi : K⟦X⟧) (X : Matrix (Fin n) (Fin n) K) {c p : ℕ} (hc : c < n)
    (a : Fin n) (hQ : ∀ k, 1 ≤ k → k < p → coeff k Qi = 0)
    (hX : ∀ k : Fin n, c + p ≤ (k : ℕ) → X a k = 0) :
    (X * toep n Qi) a ⟨c, hc⟩ = X a ⟨c, hc⟩ * coeff 0 Qi := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨c, hc⟩]
  · rw [toep_apply]; simp
  · intro k _ hk
    rw [toep_apply]
    by_cases h : c ≤ (k : ℕ)
    · have hne : (k : ℕ) ≠ c := fun e => hk (Fin.ext e)
      simp only [Fin.val_mk, if_pos h]
      by_cases hkp : (k : ℕ) - c < p
      · rw [hQ _ (by omega) hkp, mul_zero]
      · rw [hX k (by omega), zero_mul]
    · simp only [Fin.val_mk, if_neg h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

variable [NeZero n]

/-- **The cell-gauge projection has the cut at `g + p`** when the proper cell inverse has it. -/
theorem pCell_cut {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {g y : Fin n} {p : ℕ}
    (hcut : ∀ x z : Fin n, (x : ℕ) < g + p → g + p ≤ (z : ℕ) → compInv L g y x z = 0)
    (x z : Fin n) (hx : (x : ℕ) < g + p) (hz : g + p ≤ (z : ℕ)) : pCell H L g y x z = 0 := by
  unfold pCell
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : (z : ℕ) ≤ (b : ℕ)
  · have : ((toep n (compU H L g y)⁻¹ * compInv L g y) x b) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [toep_apply]
      by_cases ha : (a : ℕ) ≤ (x : ℕ)
      · rw [hcut a b (by omega) (by omega), mul_zero]
      · simp [ha]
    rw [this, zero_mul]
  · rw [toep_apply]; simp [hb]

variable {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)} {g y : Fin n} {p w : ℕ}
  {W : K⟦X⟧}

/-- **With the cut at `g + p` the two gauges give the same initial block.** -/
theorem CellRead.initial_block_eq_of_cut (R : CellRead H L C I g y p w W)
    (hcut : ∀ x z : Fin n, (x : ℕ) < g + p → g + p ≤ (z : ℕ) → compInv L g y x z = 0)
    (hs : (g : ℕ) + w < n) : blk (properP H L g y) (g : ℕ) hs = blk (pCell H L g y) (g : ℕ) hs := by
  ext i j
  have hi := i.2
  have hj := j.2
  have hwp := R.hwp
  simp only [blk, Matrix.of_apply]
  have hA : constantCoeff (compU H L g y) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_compU_zero R.comp]; exact one_ne_zero
  have hU : constantCoeff (uSer H L) ≠ 0 := by rw [R.U1]; exact one_ne_zero
  have hQ' : ∀ k, 1 ≤ k → k < p → coeff k (compU H L g y * (uSer H L)⁻¹) = 0 := fun k h1 h2 => by
    rw [R.coeffQ h2, if_neg (by omega)]
  have hQ0 : coeff 0 (compU H L g y * (uSer H L)⁻¹) = 1 := by
    have := R.coeffQ (k := 0) (by omega)
    simpa using this
  have hQQ : (uSer H L * (compU H L g y)⁻¹) * (compU H L g y * (uSer H L)⁻¹) = 1 := by
    have h1 : (compU H L g y)⁻¹ * compU H L g y = 1 := PowerSeries.inv_mul_cancel _ hA
    have h2 : uSer H L * (uSer H L)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hU
    calc (uSer H L * (compU H L g y)⁻¹) * (compU H L g y * (uSer H L)⁻¹)
        = ((compU H L g y)⁻¹ * compU H L g y) * (uSer H L * (uSer H L)⁻¹) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hQc : constantCoeff (compU H L g y * (uSer H L)⁻¹) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hQ0]; exact one_ne_zero
  have hQi : uSer H L * (compU H L g y)⁻¹ = (compU H L g y * (uSer H L)⁻¹)⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one hQc).2 hQQ
  have hQi' : ∀ k, 1 ≤ k → k < p → coeff k (uSer H L * (compU H L g y)⁻¹) = 0 := fun k h1 h2 => by
    rw [hQi, coeff_inv_low _ (by rw [← coeff_zero_eq_constantCoeff_apply]; exact hQ0) hQ' h2,
      if_neg (by omega)]
  have hQi0 : coeff 0 (uSer H L * (compU H L g y)⁻¹) = 1 := by
    rw [hQi, coeff_inv_low _ (by rw [← coeff_zero_eq_constantCoeff_apply]; exact hQ0) hQ'
      (by omega), if_pos rfl]
  have hr : (g : ℕ) + i < n := by omega
  have hc : (g : ℕ) + j < n := by omega
  rw [properP_gauge R.comp, Matrix.mul_assoc]
  have hXrow : ∀ a : Fin n, (a : ℕ) ≤ g → ∀ c,
      (pCell H L g y * toep n (uSer H L * (compU H L g y)⁻¹)) a c = 0 := by
    intro a ha c
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [pCell_row_zero R.comp (Fin.le_def.mpr ha) k, zero_mul]
  have e1 := toep_mul_row_low (compU H L g y * (uSer H L)⁻¹)
    (pCell H L g y * toep n (uSer H L * (compU H L g y)⁻¹)) (g := g) (i := i) (p := p) hr hQ'
    (by omega) hXrow ⟨(g : ℕ) + j, hc⟩
  have e2 := mul_toep_col_row (uSer H L * (compU H L g y)⁻¹) (pCell H L g y) (c := (g : ℕ) + j)
    (p := p) hc ⟨(g : ℕ) + i, hr⟩ hQi'
    (fun k hk => pCell_cut hcut _ _ (by simp only; omega) (by omega))
  have e3 : (⟨(g : ℕ) + i, hr⟩ : Fin n) = ⟨(g : ℕ) + i, by omega⟩ := rfl
  rw [e1, hQ0, one_mul, e2, hQi0, mul_one]

/-- **The initial block of `pCell` is the initial block of the projection of the child board.** -/
theorem pCell_initial_block_eq_projOp_block {s : ℕ} {m : ℕ} {H : K⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    {g y : Fin (m + 1)} {w : ℕ} [NeZero (m + 1)] (h : CompData (toep (m + 1) H) L C I g y)
    (hy : (y : ℕ) = g + s) {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) K}
    (hLY : ∀ x z : Fin (s + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := z.2; omega⟩) (hs : (g : ℕ) + w < m + 1) (hws : w ≤ s) :
    blk (pCell H L g y) (g : ℕ) hs = Operators.blk (projOp s LY H) 0 0 (w + 1) := by
  ext i j
  have hi := i.2
  have hj := j.2
  simp only [blk, Matrix.of_apply, Operators.blk, Operators.ext]
  rw [dif_pos ⟨by omega, by omega⟩]
  have := pCell_sub_eq_projOp h hy hLY ⟨0 + i, by omega⟩ ⟨0 + j, by omega⟩
  rw [← this]
  congr 1 <;> exact Fin.ext (by simp only; omega)

/-- **The head blocks of the child board against those of the board.**  For a read of a cell with
the cut of the proper cell inverse at `g + p` and `LY` the child board: the initial head of
`projOp LY` agrees off the first row with the head block of `projOp L` at `g`, and the terminal head
of `projOp LY` acts on `R_0` as the head block of `projOp L` at `g + p`. -/
theorem child_heads_of_cellRead {m : ℕ} [NeZero (m + 1)] {H : K⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    {g y : Fin (m + 1)} {p w : ℕ} {W : K⟦X⟧} (R : CellRead H L C I g y p w W)
    (hcut : ∀ x z : Fin (m + 1), (x : ℕ) < g + p → g + p ≤ (z : ℕ) → compInv L g y x z = 0)
    (hs1 : (g : ℕ) + w < m + 1) (hs2 : (g : ℕ) + p + w < m + 1)
    {LY : Matrix (Fin (p + w + 1)) (Fin (p + w + 1)) K}
    (hLY : ∀ x z : Fin (p + w + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := R.hy; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := R.hy; have := z.2; omega⟩) :
    (∀ i j : Fin (w + 1), i ≠ 0 → Operators.blk (projOp (p + w) LY H) 0 0 (w + 1) i j =
      Operators.blk (projOp m L H) g g (w + 1) i j) ∧
    (∀ x : Fin (w + 1) → K, rhoRow w W ⬝ᵥ x = 0 →
      Operators.blk (projOp (p + w) LY H) p p (w + 1) *ᵥ x =
        Operators.blk (projOp m L H) (g + p) (g + p) (w + 1) *ᵥ x) := by
  have hbig : ∀ {a : ℕ} (ha : a + w < m + 1),
      blk (bigP H L) a ha = Operators.blk (projOp m L H) a a (w + 1) := fun ha => by
    rw [cblk_eq_blk, bigP_eq_projOp]
  refine ⟨fun i j hi => ?_, fun x hx => ?_⟩
  · have h1 := R.first_head_block hs1
    rw [hbig hs1, R.initial_block_eq_of_cut hcut hs1,
      pCell_initial_block_eq_projOp_block R.comp R.hy hLY hs1 (by omega)] at h1
    rw [h1]
    simp [Matrix.vecMulVec_apply, e0, hi]
  · have h2 := R.last_head_block hs2
    rw [hbig hs2, R.terminal_block_eq_of_cut hcut hs2,
      pCell_block_eq_projOp_block R.comp R.hy hLY hs2] at h2
    rw [h2, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, hx]
    simp

/-- `ρ` reads the coefficients of `W` through degree `w` only. -/
theorem rhoRow_congr {w : ℕ} {W W' : K⟦X⟧} (h : ∀ i, i ≤ w → coeff i W = coeff i W') :
    rhoRow w W = rhoRow w W' := by
  funext j
  simp only [rhoRow]
  exact h _ (by omega)

/-- **`hchild` and `hterm` of a strip source from a read of its cell.**  For the cell
`[ac p, ac p + p + w]` of the strip board `properPaddedInverse PF` (`1 ≤ ac`, `ac + 1 < M`), a read
`R` of the cell with the cut at `g + p`, and `LY` the child board: the initial head of the child
agrees off the first row with the neutral head `neutralHead ω R p ac`, and its terminal head acts as
`neutralHead ω R p ac` on `R_0` (for `ρ` of the mate's series `Wm`, which agrees with the strip's
below `p`).
Vacuous for a row source: it needs a source with occurrences
(`Strip.no_occurrence_row_strip`). -/
theorem child_heads_strip_of_cellRead {r : ℕ} {PF : Profile (r + 1)} {ω : MarkedInner}
    {s t p M : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    {R : Diagram} (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hPF : PF.cells = ω.compose R)
    (hspan : Prof.span PF = M * p + ω.width) {ac : ℕ} (hac1 : 1 ≤ ac) (hacM : ac + 1 < M)
    {C I : Finset (Fin (Prof.span PF + 1))} {g y : Fin (Prof.span PF + 1)} {Wc Wm : LambdaField⟦X⟧}
    (hg : (g : ℕ) = ac * p)
    (Rd : CellRead (jtSeries : LambdaField⟦X⟧) (Prof.properPaddedInverse PF) C I g y p ω.width Wc)
    (hcut : ∀ x z : Fin (Prof.span PF + 1), (x : ℕ) < g + p → g + p ≤ (z : ℕ) →
      compInv (Prof.properPaddedInverse PF) g y x z = 0)
    {LY : Matrix (Fin (p + ω.width + 1)) (Fin (p + ω.width + 1)) LambdaField}
    (hLY : ∀ x z : Fin (p + ω.width + 1), LY x z =
      compInv (Prof.properPaddedInverse PF) g y
        ⟨g + x, by have := y.2; have := Rd.hy; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := Rd.hy; have := z.2; omega⟩)
    (hW : ∀ i, i ≤ ω.width → coeff i Wc = coeff i Wm) :
    (∀ i j : Fin (ω.width + 1), i ≠ 0 →
      Operators.blk (projOp (p + ω.width) LY jtSeries) 0 0 (ω.width + 1) i j =
        neutralHead ω R p ac i j) ∧
    (∀ x : Fin (ω.width + 1) → LambdaField, rhoRow ω.width Wm ⬝ᵥ x = 0 →
      Operators.blk (projOp (p + ω.width) LY jtSeries) p p (ω.width + 1) *ᵥ x =
        neutralHead ω R p ac *ᵥ x) := by
  have hmp : (ac + 1) * p ≤ M * p := Nat.mul_le_mul_right p hacM.le
  have hsucc : (ac + 1) * p = ac * p + p := Nat.succ_mul ac p
  have hy := Rd.hy
  have hyn := y.2
  have hs1 : (g : ℕ) + ω.width < Prof.span PF + 1 := by omega
  have hs2 : (g : ℕ) + p + ω.width < Prof.span PF + 1 := by omega
  obtain ⟨ha, hb⟩ := child_heads_of_cellRead Rd hcut hs1 hs2 hLY
  have hN : ∀ a, neutralHead ω R p a = Operators.blk
      (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (a * p) (a * p)
      (ω.width + 1) := fun a => neutralHead_eq_blk PF hPF p a
  refine ⟨fun i j hi => ?_, fun x hx => ?_⟩
  · rw [ha i j hi, hN ac, ← hg]
  · rw [hb x (by rw [rhoRow_congr hW]; exact hx), hg, ← hsucc, ← hN (ac + 1)]
    rw [neutralHead_translate hω hp hf hph hR hspR hRrow (a := ac + 1) (a' := ac) (by omega)
      hacM hac1 (by omega)]

end SkewRestorationClock.Cell
