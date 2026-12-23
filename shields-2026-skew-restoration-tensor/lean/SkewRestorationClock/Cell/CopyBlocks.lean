/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyBlocks.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyHeads

/-!
# `eq:cell-blocks` for one read

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:cell-blocks`, `eq:cell-blocks`): `B_a^σ = A_σ + e r_σ`, `B_{a+1}^σ = T_σ + b_σ ρ`,
`r_σ = ℓ + b_{-σ}^♭`.

`CellRead` bundles the hypotheses on one read: the padded inverse `L` of a selection of the
Toeplitz square with `0` not a selected column and the last row not selected, a component `[g, y]`
of span `p + w` with the two outside cuts (`CompData`), the first-window equality
`U_A / U = 1 + z^p d (mod z^{p + w + 1})` in the read and in the turned read (`fw`, `fw'`), and the
common product `W = H U U'` through degree `p + w` (`hW`).  Then, with `χ = (L g y)⁻¹`,
`b = d / χ` for the turned `d` and `ℓ(j) = [z^{p+w-j}] W / χ`:

* `first_head_block`: the block of the projection on the first head of the cell is the block of
  the proper projection plus `e ⊗ (ℓ + G b')`;
* `last_head_block`: the block on the last head is the block of the proper projection plus
  `b ⊗ ρ`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {n : ℕ}

theorem toep_self (g : K⟦X⟧) (x : Fin n) : toep n g x x = constantCoeff g :=
  constM_phaseMat_diag g x

theorem isLower_toep' (g : K⟦X⟧) : IsLower (toep n g) := isLower_constM_phaseMat g

/-- The hypotheses on one read of a cell. -/
structure CellRead [NeZero n] (H : K⟦X⟧) (L : Matrix (Fin n) (Fin n) K) (C I : Finset (Fin n))
    (g y : Fin n) (p w : ℕ) (W : K⟦X⟧) : Prop where
  inv : IsPaddedInverse (toep n H) L C I
  zero_not_col : (0 : Fin n) ∉ C
  last_not_row : Fin.rev (0 : Fin n) ∉ I
  H0 : constantCoeff H ≠ 0
  comp : CompData (toep n H) L C I g y
  hy : (y : ℕ) = g + (p + w)
  hwp : w < p
  fw : ∀ k, 1 ≤ k → k < p → coeff k (compU H L g y * (uSer H L)⁻¹) = 0
  fw' : ∀ k, 1 ≤ k → k < p →
    coeff k (compU H (antiT L) y.rev g.rev * (uSer H (antiT L))⁻¹) = 0
  hW : ∀ k, k ≤ p + w → coeff k W = coeff k (H * uSer H L * uSer H (antiT L))

/-- The vector `d`: the coefficients `p, …, p + w` of `U_A / U`. -/
noncomputable def dSer [NeZero n] (H : K⟦X⟧) (L : Matrix (Fin n) (Fin n) K) (g y : Fin n)
    (p : ℕ) (k : ℕ) : K :=
  coeff (p + k) (compU H L g y * (uSer H L)⁻¹)

/-- `b = d / χ` with `χ = (L g y)⁻¹`. -/
noncomputable def bVec [NeZero n] (H : K⟦X⟧) (L : Matrix (Fin n) (Fin n) K) (g y : Fin n)
    (p w : ℕ) : Fin (w + 1) → K :=
  fun k => L g y * dSer H L g y p k

/-- `ℓ(j) = [z^{p + w - j}] W / χ`. -/
noncomputable def lVec (L : Matrix (Fin n) (Fin n) K) (g y : Fin n) (W : K⟦X⟧) (p w : ℕ) :
    Fin (w + 1) → K :=
  fun j => L g y * coeff (p + w - j) W

namespace CellRead

variable [NeZero n] {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
  {g y : Fin n} {p w : ℕ} {W : K⟦X⟧}

theorem U1 (R : CellRead H L C I g y p w W) : constantCoeff (uSer H L) = 1 :=
  constantCoeff_uSer R.inv R.zero_not_col

theorem U1' (R : CellRead H L C I g y p w W) : constantCoeff (uSer H (antiT L)) = 1 := by
  have hinv := R.inv.antiT
  rw [antiT_toep] at hinv
  refine constantCoeff_uSer hinv ?_
  intro hm
  obtain ⟨a, ha, hav⟩ := Finset.mem_map.mp hm
  apply R.last_not_row
  have : a = Fin.rev 0 := by
    rw [← hav]; simp [Fin.revPerm]
  rwa [this] at ha

theorem hAd (R : CellRead H L C I g y p w W) (x : Fin n) :
    toep n (uSer H L)⁻¹ x x ≠ 0 := by
  rw [toep_self, PowerSeries.constantCoeff_inv, R.U1]; simp

theorem hBd (R : CellRead H L C I g y p w W) (x : Fin n) :
    toep n (H * uSer H L) x x ≠ 0 := by
  rw [toep_self, map_mul, R.U1, mul_one]; exact R.H0

/-- The turned quotient `Q' = U_A' / U'`. -/
theorem coeffQ' (R : CellRead H L C I g y p w W) {k : ℕ} (hk : k < p) :
    coeff k (compU H (antiT L) y.rev g.rev * (uSer H (antiT L))⁻¹) = if k = 0 then 1 else 0 :=
  coeff_Q (compData_rev R.comp) R.U1' R.fw' hk

theorem coeffQ (R : CellRead H L C I g y p w W) {k : ℕ} (hk : k < p) :
    coeff k (compU H L g y * (uSer H L)⁻¹) = if k = 0 then 1 else 0 :=
  coeff_Q R.comp R.U1 R.fw hk

/-- The second factor: `L g y · coeff_m (Q' W)` at `m = y - z`. -/
theorem second_eq (R : CellRead H L C I g y p w W) {z : Fin n} (hz : z ∈ Icc g y) :
    ∑ z' ∈ Icc z y, L g z' * toep n (H * uSer H L) z' z =
      L g y * coeff ((y : ℕ) - z)
        ((compU H (antiT L) y.rev g.rev * (uSer H (antiT L))⁻¹) * W) := by
  rw [second_factor R.comp _ hz]
  congr 1
  have hU' : (uSer H (antiT L))⁻¹ * uSer H (antiT L) = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [R.U1']; exact one_ne_zero)
  have e : compU H (antiT L) y.rev g.rev * (H * uSer H L) =
      (compU H (antiT L) y.rev g.rev * (uSer H (antiT L))⁻¹) * (uSer H (antiT L) * (H * uSer H L)) := by
    linear_combination (-(compU H (antiT L) y.rev g.rev * (H * uSer H L))) * hU'
  rw [e]
  have hz2 := Fin.le_def.mp (Finset.mem_Icc.mp hz).2
  refine coeff_mul_congr_right _ _ _ (fun b hb => ?_)
  rw [R.hW b (by have := Fin.le_def.mp (Finset.mem_Icc.mp hz).1; have := R.hy; omega)]
  congr 1; ring

theorem bVec_turn_eq (R : CellRead H L C I g y p w W) :
    (L g y) • (fun k : Fin (w + 1) => dSer H (antiT L) y.rev g.rev p k) =
      bVec H (antiT L) y.rev g.rev p w := by
  funext k
  simp only [bVec, Pi.smul_apply, smul_eq_mul]
  rw [antiT_apply]
  simp

theorem hx_mem (R : CellRead H L C I g y p w W) {i : ℕ} (hi : i ≤ p + w) (hs : (g : ℕ) + i < n) :
    (⟨(g : ℕ) + i, hs⟩ : Fin n) ∈ Icc g y :=
  Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by have := R.hy; omega)⟩

/-- **`eq:cell-blocks`, first head.** -/
theorem first_head_block (R : CellRead H L C I g y p w W) (hs : (g : ℕ) + w < n) :
    blk (bigP H L) g hs = blk (properP H L g y) g hs +
      Matrix.vecMulVec (e0 w) (lVec L g y W p w +
        Operators.gram w W *ᵥ bVec H (antiT L) y.rev g.rev p w) := by
  ext i j
  have hi := i.2
  have hj := j.2
  have hy := R.hy
  have hwp := R.hwp
  simp only [blk, Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
  have hx := R.hx_mem (i := i) (by omega) (by omega)
  have hz := R.hx_mem (i := j) (by omega) (by omega)
  have hbr := block_rank_one R.comp (isLower_toep' (uSer H L)⁻¹) (isLower_toep' (H * uSer H L))
    R.hAd R.hBd hx hz
  unfold bigP properP
  rw [hbr, first_factor R.comp _ hx, R.second_eq hz]
  have hyj : (y : ℕ) - ((g : ℕ) + j) = p + (w - j) := by omega
  simp only [Nat.add_sub_cancel_left, hyj]
  rw [mul_comm (uSer H L)⁻¹, R.coeffQ (k := i) (by omega)]
  have hQ0 : coeff 0 (compU H (antiT L) y.rev g.rev * (uSer H (antiT L))⁻¹) = 1 := by
    have := R.coeffQ' (k := 0) (by omega)
    simpa using this
  have hQ : ∀ k, 1 ≤ k → k < p →
      coeff k (compU H (antiT L) y.rev g.rev * (uSer H (antiT L))⁻¹) = 0 := fun k hk1 hkp => by
    rw [R.coeffQ' hkp, if_neg (by omega)]
  rw [coeff_QW_first _ W hwp (by omega : (j : ℕ) ≤ w) hQ0 hQ, ← R.bVec_turn_eq]
  simp only [Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply]
  rw [gram_mulVec_eq W (fun k => dSer H (antiT L) y.rev g.rev p k) j]
  have hlv : lVec L g y W p w j = L g y * coeff (p + (w - j)) W := by
    simp only [lVec]
    rw [show p + w - (j : ℕ) = p + (w - j) by omega]
  rw [hlv]
  simp only [e0, Pi.single_apply, dSer, smul_eq_mul]
  by_cases hi0 : (i : ℕ) = 0
  · have : i = 0 := Fin.ext hi0
    subst this
    simp
    ring
  · have : i ≠ 0 := fun h => hi0 (by rw [h]; rfl)
    simp [this, hi0]

theorem mem_Icc_of {s : ℕ} (R : CellRead H L C I g y p w W) (h1 : (g : ℕ) ≤ s) (h2 : s ≤ y)
    (hs : s < n) : (⟨s, hs⟩ : Fin n) ∈ Icc g y :=
  Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr h1, Fin.mk_le_mk.mpr h2⟩

/-- **`eq:cell-blocks`, last head.** -/
theorem last_head_block (R : CellRead H L C I g y p w W) (hs : (g : ℕ) + p + w < n) :
    blk (bigP H L) (g + p) hs = blk (properP H L g y) (g + p) hs +
      Matrix.vecMulVec (bVec H L g y p w) (rhoRow w W) := by
  ext i j
  have hi := i.2
  have hj := j.2
  have hy := R.hy
  have hwp := R.hwp
  simp only [blk, Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
  have hx := R.mem_Icc_of (s := (g : ℕ) + p + i) (by omega) (by omega) (by omega)
  have hz := R.mem_Icc_of (s := (g : ℕ) + p + j) (by omega) (by omega) (by omega)
  have hbr := block_rank_one R.comp (isLower_toep' (uSer H L)⁻¹) (isLower_toep' (H * uSer H L))
    R.hAd R.hBd hx hz
  unfold bigP properP
  rw [hbr, first_factor R.comp _ hx, R.second_eq hz]
  have hyj : (y : ℕ) - ((g : ℕ) + p + j) = w - j := by omega
  simp only [Nat.add_assoc, Nat.add_sub_cancel_left] at hyj ⊢
  have hQ0 : coeff 0 (compU H (antiT L) y.rev g.rev * (uSer H (antiT L))⁻¹) = 1 := by
    have := R.coeffQ' (k := 0) (by omega)
    simpa using this
  have hQ : ∀ k, 1 ≤ k → k < p →
      coeff k (compU H (antiT L) y.rev g.rev * (uSer H (antiT L))⁻¹) = 0 := fun k hk1 hkp => by
    rw [R.coeffQ' hkp, if_neg (by omega)]
  rw [mul_comm (uSer H L)⁻¹, hyj, coeff_QW_last _ W (by omega : w - (j : ℕ) < p) hQ0 hQ]
  simp only [bVec, dSer, rhoRow]
  ring

end CellRead

end SkewRestorationClock.Cell
