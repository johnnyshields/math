/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CellFive.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.CellShape
import SkewRestorationClock.Cell.CellBlocksCross

/-!
# The child board of a cell of window length five

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

For a cell `[g, g + 4]` whose block selects the columns `g + 1, g + 2, g + 3` and the rows
`g + 1, g + 2, g + 3` after the removal of the column `g` and the row `g + 4`, the child board
(`compInv L g y` shifted by `g`) is the inverse of the unit lower triangular Toeplitz matrix of
`h_0 = 1, h_1, h_2`: `K0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators Matrix PowerSeries

variable {K : Type*} [Field K]

/-- The entries of the child board of a cell of window length five, on `ℕ × ℕ`. -/
def K0e (h1 h2 : K) (a b : ℕ) : K :=
  if a = 1 ∧ b = 1 then 1 else if a = 2 ∧ b = 1 then -h1 else if a = 2 ∧ b = 2 then 1
  else if a = 3 ∧ b = 1 then h1 ^ 2 - h2 else if a = 3 ∧ b = 2 then -h1
  else if a = 3 ∧ b = 3 then 1 else 0

/-- The child board of a cell of window length five. -/
noncomputable def K0 (H : K⟦X⟧) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of fun a b => K0e (coeff 1 H) (coeff 2 H) a b

theorem K0_sum3 (f : Fin 5 → K) : ∑ i ∈ ({1, 2, 3} : Finset (Fin 5)), f i = f 1 + f 2 + f 3 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem K0_inv (H : K⟦X⟧) (h0 : coeff 0 H = 1) :
    IsPaddedInverse (mulMat 4 H) (K0 H) ({1, 2, 3} : Finset (Fin 5)) {1, 2, 3} where
  row_eq_zero c hc i := by
    fin_cases c <;> first | (exfalso; apply hc; decide) | simp [K0, K0e]
  col_eq_zero c i hi := by
    fin_cases i <;> first | (exfalso; apply hi; decide) | simp [K0, K0e]
  left c hc c' hc' := by
    rw [K0_sum3]
    fin_cases c <;> fin_cases c' <;> first | (exfalso; revert hc hc'; decide) |
      simp [K0, K0e, mulMat, h0] <;> ring
  right i hi i' hi' := by
    rw [K0_sum3]
    fin_cases i <;> fin_cases i' <;> first | (exfalso; revert hi hi'; decide) |
      simp [K0, K0e, mulMat, h0] <;> ring

section Child

open SkewRestorationClock.Domino

variable {m : ℕ} {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
  {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}

theorem aux_le (hy : (y : ℕ) = g + 4) (a b : ℕ) (ha : a = b) (hb : b ≤ 4) : (g : ℕ) + a ≤ y := by
  omega

theorem aux_ne (hy : (y : ℕ) = g + 4) (a b : ℕ) (ha : a = b) (hb : b < 4) : (g : ℕ) + a ≠ y := by
  omega

theorem WinShape.child_C (W : WinShape L C I (g : ℕ)) (hy : (y : ℕ) = g + 4) (x : Fin 5) :
    (⟨(g : ℕ) + x, by have := y.2; omega⟩ : Fin (m + 1)) ∈ (C ∩ Finset.Icc g y).erase g ↔
      x ∈ ({1, 2, 3} : Finset (Fin 5)) := by
  fin_cases x
  · simp [Finset.mem_erase]
  · simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq, Fin.ext_iff]
    refine ⟨fun _ => by decide, fun _ => ⟨by simp, W.hC 1 (by omega) _ rfl, by simp,
      aux_le hy _ 1 rfl (by norm_num)⟩⟩
  · simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq, Fin.ext_iff]
    refine ⟨fun _ => by decide, fun _ => ⟨by simp, W.hC 2 (by omega) _ rfl, by simp,
      aux_le hy _ 2 rfl (by norm_num)⟩⟩
  · simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq, Fin.ext_iff]
    refine ⟨fun _ => by decide, fun _ => ⟨by simp, W.hC 3 (by omega) _ rfl, by simp,
      aux_le hy _ 3 rfl (by norm_num)⟩⟩
  · simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc]
    refine ⟨fun h => absurd h.2.1 (W.hC4 _ (by simp)), fun h => absurd h (by decide)⟩

theorem WinShape.child_I (W : WinShape L C I (g : ℕ)) (hy : (y : ℕ) = g + 4) (x : Fin 5) :
    (⟨(g : ℕ) + x, by have := y.2; omega⟩ : Fin (m + 1)) ∈ (I ∩ Finset.Icc g y).erase y ↔
      x ∈ ({1, 2, 3} : Finset (Fin 5)) := by
  fin_cases x
  · simp only [Finset.mem_erase, Finset.mem_inter]
    refine ⟨fun h => absurd h.2.1 (W.hI0 _ (by simp)), fun h => absurd h (by decide)⟩
  · simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq, Fin.ext_iff]
    refine ⟨fun _ => by decide, fun _ => ⟨aux_ne hy _ 1 rfl (by norm_num),
      W.hI 1 (by omega) (by omega) _ rfl, by simp, aux_le hy _ 1 rfl (by norm_num)⟩⟩
  · simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq, Fin.ext_iff]
    refine ⟨fun _ => by decide, fun _ => ⟨aux_ne hy _ 2 rfl (by norm_num),
      W.hI 2 (by omega) (by omega) _ rfl, by simp, aux_le hy _ 2 rfl (by norm_num)⟩⟩
  · simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, Fin.le_def, ne_eq, Fin.ext_iff]
    refine ⟨fun _ => by decide, fun _ => ⟨aux_ne hy _ 3 rfl (by norm_num),
      W.hI 3 (by omega) (by omega) _ rfl, by simp, aux_le hy _ 3 rfl (by norm_num)⟩⟩
  · simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_Icc, ne_eq]
    refine ⟨fun h => absurd (Fin.ext (by simp; omega)) h.1, fun h => absurd h (by decide)⟩

/-- **The child board of a cell of window length five is `K0`.** -/
theorem blockOf_K0 (hcomp : CompData (toep (m + 1) H) L C I g y) (hy : (y : ℕ) = g + 4)
    (h0 : coeff 0 H = 1) (W : WinShape L C I (g : ℕ)) :
    blockOf L g y (s := 4) hy = K0 H := by
  have hY := compInv_shift_inv hcomp hy (s := 4) (CY := {1, 2, 3}) (IY := {1, 2, 3})
    (fun x => (W.child_C hy x).symm) (fun x => (W.child_I hy x).symm)
  rw [toep_eq_mulMat_gen] at hY
  exact ((K0_inv H h0).unique hY).symm

theorem properP_eq_projOpOf (H : K⟦X⟧) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (g y : Fin (m + 1)) : properP H L g y = projOpOf (compInv L g y) H (uSer H L) := by
  unfold properP projOpOf
  rw [toep_eq_mulMat_gen, toep_eq_mulMat_gen]

theorem cellBlk_eq_blk_gen {w s : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hs : s + w < m + 1) :
    SkewRestorationClock.Cell.blk (w := w) P s hs = Operators.blk P s s (w + 1) := by
  ext i j
  simp only [SkewRestorationClock.Cell.blk, Matrix.of_apply, Operators.blk, Operators.ext]
  rw [dif_pos ⟨by have := i.2; omega, by have := j.2; omega⟩]

theorem K0e_zero_of_lt {h1 h2 : K} {a b : ℕ} (h : a < b) : K0e h1 h2 a b = 0 := by
  unfold K0e
  split_ifs <;> first | rfl | (exfalso; omega)

theorem ext_compInv (hy : (y : ℕ) = g + 4) (hb : blockOf L g y (s := 4) hy = K0 H) (k l : ℕ) :
    Operators.ext (compInv L g y) k l =
      if g ≤ k ∧ k ≤ g + 4 ∧ g ≤ l ∧ l ≤ g + 4 then
        K0e (coeff 1 H) (coeff 2 H) (k - g) (l - g) else 0 := by
  have hyl := y.2
  by_cases hw : (g : ℕ) ≤ k ∧ k ≤ g + 4 ∧ (g : ℕ) ≤ l ∧ l ≤ g + 4
  · rw [if_pos hw]
    have hk : k < m + 1 := by omega
    have hl : l < m + 1 := by omega
    unfold Operators.ext
    rw [dif_pos ⟨hk, hl⟩]
    have := congrFun (congrFun hb ⟨k - g, by omega⟩) ⟨l - g, by omega⟩
    simp only [blockOf, K0, Matrix.of_apply] at this
    have e1 : (⟨(g : ℕ) + (k - g), by omega⟩ : Fin (m + 1)) = ⟨k, hk⟩ := Fin.ext (by simp; omega)
    have e2 : (⟨(g : ℕ) + (l - g), by omega⟩ : Fin (m + 1)) = ⟨l, hl⟩ := Fin.ext (by simp; omega)
    rw [e1, e2] at this
    exact this
  · rw [if_neg hw]
    unfold Operators.ext
    by_cases hh : k < m + 1 ∧ l < m + 1
    · rw [dif_pos hh]
      by_cases hk : (g : ℕ) ≤ k ∧ k ≤ g + 4
      · exact blk_zero_right (s := 4) hy (fun h => hw ⟨hk.1, hk.2, h.1, h.2⟩) _
      · exact blk_zero_left (s := 4) hy hk _
    · rw [dif_neg hh]

theorem isCut_compInv (hy : (y : ℕ) = g + 4) (hb : blockOf L g y (s := 4) hy = K0 H) {d : ℕ}
    (hd : d = g ∨ d = g + 2 ∨ d = g + 3 ∨ d = g + 5) : IsCut (compInv L g y) d := by
  intro k l hk hl
  rw [ext_compInv hy hb]
  split_ifs with hw
  · rcases hd with rfl | rfl | rfl | rfl
    · omega
    · exact K0e_zero_of_lt (by omega)
    · exact K0e_zero_of_lt (by omega)
    · omega
  · rfl

theorem mulMat_one_entries (F : K⟦X⟧) :
    mulMat 1 F = !![coeff 0 F, 0; coeff 1 F, coeff 0 F] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mulMat]

theorem unit_inv_coeffs {U : K⟦X⟧} (hu0 : coeff 0 U = 1) (hu1 : coeff 1 U = -coeff 1 H)
    (h0 : coeff 0 H = 1) :
    coeff 0 U⁻¹ = 1 ∧ coeff 1 U⁻¹ = coeff 1 H ∧ coeff 0 (H * U) = 1 ∧ coeff 1 (H * U) = 0 := by
  have hc : constantCoeff U = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hu0
  have i0 : coeff 0 U⁻¹ = 1 := by
    rw [PowerSeries.coeff_inv]; simp [hc]
  refine ⟨i0, ?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_inv]
    simp [hc, Finset.Nat.antidiagonal_succ, i0, hu1]
  · rw [PowerSeries.coeff_mul]; simp [hu0, h0]
  · rw [PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, hu0, hu1, h0]

/-- **The proper heads of a cell of window length five.**  The head at the start of the cell is
`[[0, 0], [0, 1]]` and the head at `g + 3` is `[[1, 0], [h_1, 0]]`. -/
theorem properP_blocks (hy : (y : ℕ) = g + 4) (hb : blockOf L g y (s := 4) hy = K0 H)
    (h0 : coeff 0 H = 1) (hu0 : coeff 0 (uSer H L) = 1)
    (hu1 : coeff 1 (uSer H L) = -coeff 1 H) (hs1 : (g : ℕ) + 1 < m + 1)
    (hs2 : (g : ℕ) + 3 + 1 < m + 1) :
    SkewRestorationClock.Cell.blk (w := 1) (properP H L g y) g hs1 = !![0, 0; 0, 1] ∧
      SkewRestorationClock.Cell.blk (w := 1) (properP H L g y) (g + 3) hs2 =
        !![1, 0; coeff 1 H, 0] := by
  obtain ⟨i0, i1, v0, v1⟩ := unit_inv_coeffs (H := H) hu0 hu1 h0
  have hyl := y.2
  constructor
  · rw [cellBlk_eq_blk_gen, properP_eq_projOpOf, blk_projOpOf _ _ _ (by omega)
      (isCut_compInv hy hb (Or.inl rfl)) (isCut_compInv hy hb (Or.inr (Or.inl rfl)))]
    have hc : Operators.blk (compInv L g y) g g (1 + 1) = !![0, 0; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Operators.blk, ext_compInv hy hb, K0e, add_assoc, Nat.add_sub_cancel_left]
    rw [hc, mulMat_one_entries, mulMat_one_entries, i0, i1, v0, v1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [cellBlk_eq_blk_gen, properP_eq_projOpOf, blk_projOpOf _ _ _ (by omega)
      (isCut_compInv hy hb (Or.inr (Or.inr (Or.inl rfl))))
      (isCut_compInv hy hb (Or.inr (Or.inr (Or.inr (by omega)))))]
    have hc : Operators.blk (compInv L g y) (g + 3) (g + 3) (1 + 1) = !![1, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Operators.blk, ext_compInv hy hb, K0e, add_assoc, Nat.add_sub_cancel_left]
    rw [hc, mulMat_one_entries, mulMat_one_entries, i0, i1, v0, v1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `V = H U` vanishes at the selected rows. -/
theorem V_zero_of_row (hinv : IsPaddedInverse (mulMat m H) L C I) {k : ℕ} (hk : k < m + 1)
    (hI : (⟨k, hk⟩ : Fin (m + 1)) ∈ I) : coeff k (H * uSer H L) = 0 := by
  have := coeff_valueV_of_mem hinv hI
  rw [coeffVec_apply] at this
  rw [uSer_eq_unitU]
  exact this

/-- **The row `y` of the right identity**: `L[g, y] [z^4] (H U_A) = 1`. -/
theorem N4 (hcomp : CompData (toep (m + 1) H) L C I g y) (hy : (y : ℕ) = g + 4)
    (hyI : y ∈ I) : L g y * coeff 4 (H * compU H L g y) = 1 := by
  have hv : ∀ x, x < g → (fun c => L c y) x = 0 := fun x hx => hcomp.cutL x y hx hcomp.hgy
  have hsum := sum_toep_vec H (fun c => L c y) g hv (i := y) hcomp.hgy
  have h1 : ∑ x' : Fin (m + 1), toep (m + 1) H y x' * L x' y = 1 := by
    have := hcomp.inv.mul_apply_right y y
    rw [Matrix.mul_apply] at this
    rw [this, hcomp.inv.right y hyI y hyI]
    simp
  rw [h1] at hsum
  have e4 : (y : ℕ) - g = 4 := by omega
  rw [e4, PowerSeries.coeff_mul] at hsum
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun ab hab => ?_) hsum.symm
  have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have hb : (g : ℕ) + ab.2 ≤ y := by omega
  rw [coeff_vecSeries _ _ (by have := y.2; omega), coeff_compU hcomp hb]
  have hne := hcomp.ne
  field_simp

/-- **The second coordinate of `b` is `1`.**  `[z^4] (U_A / U) = χ`: `V = H U` vanishes at the
rows `1, 2, 4`, `U_A / U = 1 + O(z^3)` and `[z^4] H U_A = χ`. -/
theorem bVec_one {W : K⟦X⟧} (R : CellRead H L C I g y 3 1 W) (hm4 : 4 < m + 1)
    (h0 : coeff 0 H = 1) (hu : coeff 0 (uSer H L) = 1 ∧ coeff 1 (uSer H L) = -coeff 1 H ∧
      coeff 2 (uSer H L) = coeff 1 H ^ 2 - coeff 2 H)
    (hI4 : (⟨4, hm4⟩ : Fin (m + 1)) ∈ I) (hyI : y ∈ I) :
    bVec H L g y 3 1 1 = 1 := by
  have hy : (y : ℕ) = g + 4 := by have := R.hy; omega
  have hinv : IsPaddedInverse (mulMat m H) L C I := by
    have := R.inv; rwa [toep_eq_mulMat_gen] at this
  have hV4 : coeff 4 (H * uSer H L) = 0 := V_zero_of_row hinv hm4 hI4
  obtain ⟨-, -, v0, v1⟩ := unit_inv_coeffs (H := H) (U := uSer H L) hu.1 hu.2.1 h0
  have v2 : coeff 2 (H * uSer H L) = 0 := by
    rw [PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, hu.1, hu.2.1, hu.2.2, h0]
    ring
  have hUinv : (uSer H L)⁻¹ * uSer H L = 1 := PowerSeries.inv_mul_cancel _ (by
    rw [R.U1]; exact one_ne_zero)
  have hq : (compU H L g y * (uSer H L)⁻¹) * (H * uSer H L) = H * compU H L g y := by
    linear_combination (H * compU H L g y) * hUinv
  have h4 := congrArg (coeff 4) hq
  rw [PowerSeries.coeff_mul] at h4
  have q1 := R.fw 1 le_rfl (by norm_num)
  simp [Finset.Nat.antidiagonal_succ, hV4, v0, v1, v2, q1] at h4
  have hN := N4 R.comp hy hyI
  simp only [bVec, dSer]
  rw [show (3 + ((1 : Fin 2) : ℕ)) = 4 from rfl, h4, hN]

/-- **The heads of a cell of window length five.**  The proper heads are `[[0, 0], [0, 1]]` and
`[[1, 0], [h_1, 0]]`, the second rows of the heads of `bigP` at the start of the cell and at `g + 3`
are `(0, 1)`, and `W = 1 - h_1 z + …`. -/
theorem cell_facts {W : K⟦X⟧} (R : CellRead H L C I g y 3 1 W) (hm4 : 4 < m + 1)
    (h0 : coeff 0 H = 1)
    (hu : coeff 0 (uSer H L) = 1 ∧ coeff 1 (uSer H L) = -coeff 1 H ∧
      coeff 2 (uSer H L) = coeff 1 H ^ 2 - coeff 2 H)
    (hu' : coeff 0 (uSer H (antiT L)) = 1 ∧ coeff 1 (uSer H (antiT L)) = -coeff 1 H)
    (hI4 : (⟨4, hm4⟩ : Fin (m + 1)) ∈ I) (hyI : y ∈ I) (Wn : WinShape L C I (g : ℕ))
    (hs1 : (g : ℕ) + 1 < m + 1) (hs2 : (g : ℕ) + 3 + 1 < m + 1) :
    SkewRestorationClock.Cell.blk (w := 1) (properP H L g y) g hs1 = !![0, 0; 0, 1] ∧
      SkewRestorationClock.Cell.blk (w := 1) (properP H L g y) (g + 3) hs2 =
        !![1, 0; coeff 1 H, 0] ∧
      SkewRestorationClock.Cell.blk (w := 1) (bigP H L) g hs1 1 = ![0, 1] ∧
      SkewRestorationClock.Cell.blk (w := 1) (bigP H L) (g + 3) hs2 1 = ![0, 1] ∧
      coeff 0 W = 1 ∧ coeff 1 W = -coeff 1 H := by
  have hy : (y : ℕ) = g + 4 := by have := R.hy; omega
  have hb := blockOf_K0 R.comp hy h0 Wn
  obtain ⟨hA, hT⟩ := properP_blocks hy hb h0 hu.1 hu.2.1 hs1 hs2
  have hb1 := bVec_one R hm4 h0 hu hI4 hyI
  have hW0 : coeff 0 W = 1 := by
    rw [R.hW 0 (by norm_num)]
    simp [PowerSeries.coeff_mul, hu.1, hu'.1, h0]
  have hW1 : coeff 1 W = -coeff 1 H := by
    rw [R.hW 1 (by norm_num), PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, PowerSeries.coeff_mul, hu.1, hu'.1, hu.2.1, hu'.2, h0]
  refine ⟨hA, hT, ?_, ?_, hW0, hW1⟩
  · rw [R.first_head_block (w := 1) hs1, hA]
    funext j
    fin_cases j <;> simp [e0]
  · rw [R.last_head_block hs2, hT]
    funext j
    fin_cases j <;> simp [Matrix.vecMulVec_apply, hb1, rhoRow, hW0, hW1]

/-- **The right identity at the row `g + k`**: `L[g, y] [z^k] (H U_A) = [g + k = y]`. -/
theorem Nk (hcomp : CompData (toep (m + 1) H) L C I g y) (hy : (y : ℕ) = g + 4) {k : ℕ}
    (hk : k ≤ 4) (hI : (⟨(g : ℕ) + k, by have := y.2; omega⟩ : Fin (m + 1)) ∈ I) (hyI : y ∈ I) :
    L g y * coeff k (H * compU H L g y) = if k = 4 then 1 else 0 := by
  have hv : ∀ x, x < g → (fun c => L c y) x = 0 := fun x hx => hcomp.cutL x y hx hcomp.hgy
  have hgi : g ≤ (⟨(g : ℕ) + k, by have := y.2; omega⟩ : Fin (m + 1)) := Fin.le_def.mpr (by simp)
  have hsum := sum_toep_vec H (fun c => L c y) g hv hgi
  have h1 : ∑ x' : Fin (m + 1), toep (m + 1) H ⟨(g : ℕ) + k, by have := y.2; omega⟩ x' * L x' y =
      if k = 4 then 1 else 0 := by
    have := hcomp.inv.mul_apply_right ⟨(g : ℕ) + k, by have := y.2; omega⟩ y
    rw [Matrix.mul_apply] at this
    rw [this, hcomp.inv.right _ hI y hyI]
    by_cases h4 : k = 4
    · subst h4; simp [Fin.ext_iff, hy]
    · simp [h4, Fin.ext_iff, hy]
  rw [h1] at hsum
  have e4 : (g : ℕ) + k - g = k := by omega
  simp only [e4] at hsum
  rw [PowerSeries.coeff_mul] at hsum
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun ab hab => ?_) hsum.symm
  have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have hb : (g : ℕ) + ab.2 ≤ y := by omega
  rw [coeff_vecSeries _ _ (by have := y.2; omega), coeff_compU hcomp hb]
  have hne := hcomp.ne
  field_simp

/-- **The monic `χ` of a cell of window length five**:
`L[g, y]⁻¹ = h_4 - 2 h_1 h_3 + 3 h_1² h_2 - h_2² - h_1⁴`. -/
theorem Lgy_inv {W : K⟦X⟧} (R : CellRead H L C I g y 3 1 W) (h0 : coeff 0 H = 1)
    (hu : coeff 0 (uSer H L) = 1 ∧ coeff 1 (uSer H L) = -coeff 1 H ∧
      coeff 2 (uSer H L) = coeff 1 H ^ 2 - coeff 2 H)
    (Wn : WinShape L C I (g : ℕ)) (hy : (y : ℕ) = g + 4)
    (hI3 : (⟨(g : ℕ) + 3, by have := y.2; omega⟩ : Fin (m + 1)) ∈ I) (hyI : y ∈ I) :
    (L g y)⁻¹ = coeff 4 H - 2 * coeff 1 H * coeff 3 H + 3 * coeff 1 H ^ 2 * coeff 2 H -
      coeff 2 H ^ 2 - coeff 1 H ^ 4 := by
  have hinv : IsPaddedInverse (mulMat m H) L C I := by
    have := R.inv; rwa [toep_eq_mulMat_gen] at this
  have hne := R.comp.ne
  have hw := Wn.window h0 hinv
  have hu' : coeff 0 (unitU m L H) = 1 ∧ coeff 1 (unitU m L H) = -coeff 1 H ∧
      coeff 2 (unitU m L H) = coeff 1 H ^ 2 - coeff 2 H := by
    simpa only [uSer_eq_unitU] using hu
  have hag := compU_agree_of R.comp hy h0 ⟨hw.2.1, hw.2.2⟩ hinv hu'
  have c1 : coeff 1 (compU H L g y) = -coeff 1 H := by rw [hag 1 (by norm_num), hu.2.1]
  have c2 : coeff 2 (compU H L g y) = coeff 1 H ^ 2 - coeff 2 H := by
    rw [hag 2 (by norm_num), hu.2.2]
  have c0 := coeff_compU_zero R.comp
  have c4 : coeff 4 (compU H L g y) = 0 := by
    rw [coeff_compU R.comp (m := 4) (by omega)]
    have hyC : y ∉ C := Wn.hC4 y hy
    have : L ⟨(g : ℕ) + 4, by have := y.2; omega⟩ y = 0 := by
      have e : (⟨(g : ℕ) + 4, by have := y.2; omega⟩ : Fin (m + 1)) = y := Fin.ext (by simp; omega)
      rw [e]; exact hinv.row_eq_zero y hyC y
    rw [this, zero_div]
  have N3 := Nk R.comp hy (k := 3) (by norm_num) hI3 hyI
  have N4' := Nk R.comp hy (k := 4) (by norm_num) (by
    have e : (⟨(g : ℕ) + 4, by have := y.2; omega⟩ : Fin (m + 1)) = y := Fin.ext (by simp; omega)
    rw [e]; exact hyI) hyI
  simp only [if_neg (by norm_num : ¬ (3 = 4)), if_true] at N3 N4'
  rw [PowerSeries.coeff_mul] at N3 N4'
  simp [Finset.Nat.antidiagonal_succ, c0, c1, c2, c4, h0] at N3 N4'
  have hN3 : coeff 3 H + coeff 2 H * -coeff 1 H + coeff 1 H * (coeff 1 H ^ 2 - coeff 2 H) +
      coeff 3 (compU H L g y) = 0 := by
    rcases N3 with h | h
    · exact absurd h hne
    · linear_combination h
  rw [inv_eq_of_mul_eq_one_right N4']
  linear_combination hN3 * coeff 1 H

end Child

end SkewRestorationClock.Cell
