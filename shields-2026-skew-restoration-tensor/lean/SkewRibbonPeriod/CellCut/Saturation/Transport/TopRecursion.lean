-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopRecursion.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopRecursion.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/TopRecursion.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Coarsening
import SkewRibbonPeriod.CellCut.Saturation.Core.DegreeBound

/-!
# The last-block recursion of a physical cut

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the interval-cycle expansion `eq:cell-coarsenings`
of the physical cut `N_t` (`eq:physical-cut-sum`), organized by its last block.

For beta lists `x, y : ℕ → ℤ` the unmarked array is `U r c = h_{x_r - y_c}`, and the array marked
at row `i` replaces row `i` by the shifted entries `h_{x_i - y_c - L}` of the cut `t`.  With
`D n` the leading `n × n` determinant of `U` and `Cut n` the sum over `i < n` of the leading
determinants of the marked arrays, expanding along the last block `[j, n]` gives

`D (n+1) = ∑_j (-1)^{n-j} U_{j,n} ∏ U_{k+1,k} · D j`,
`Cut (n+1) = ∑_j (-1)^{n-j} U_{j,n} ∏ U_{k+1,k} · Cut j + ∑_j (-1)^{n-j} m_{j,n} ∏ U_{k+1,k} · D j`,

where `m_{j,n}` is the marked corner: the marked row must head its block, since its subdiagonal
entry has negative index.  For a board, `Cut s = physCut L X Y t`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

theorem leadDet_congr {R : Type*} [CommRing R] {a b : ℕ → ℕ → R} {n : ℕ}
    (h : ∀ r c, r < n → c < n → a r c = b r c) : leadDet a n = leadDet b n := by
  unfold leadDet
  congr 1
  ext r c
  exact h r c r.isLt c.isLt

/-- Expansion of a leading determinant along its last block, for an array that is Hessenberg in
the leading `(n+1) × (n+1)` corner. -/
theorem leadDet_succ_hess {R : Type*} [CommRing R] (a : ℕ → ℕ → R) (n : ℕ)
    (hH : ∀ r c, c + 1 < r → r ≤ n → a r c = 0) :
    leadDet a (n + 1) = ∑ j ∈ range (n + 1), (-1 : R) ^ (n - j) * a j n *
      (∏ k ∈ Ico j n, a (k + 1) k) * leadDet a j := by
  set a' : ℕ → ℕ → R := fun r c => if c + 1 < r then 0 else a r c with ha'
  have hcong : ∀ m, m ≤ n + 1 → leadDet a' m = leadDet a m := by
    intro m hm
    apply leadDet_congr
    intro r c hr hc
    simp only [ha']
    split_ifs with h
    · exact (hH r c h (by omega)).symm
    · rfl
  have hH' : ∀ i j, j + 1 < i → a' i j = 0 := by
    intro i j h; simp [ha', h]
  have := det_hessMat a' (fun r => a' r n) hH' n
  have hm : hessMat a' (fun r => a' r n) n = Matrix.of fun r c : Fin (n + 1) => a' r c := by
    ext r c
    simp only [hessMat, Matrix.of_apply]
    split_ifs with h
    · rw [h]
    · rfl
  rw [hm] at this
  rw [← hcong (n + 1) le_rfl]
  change leadDet a' (n + 1) = _ at this
  rw [this]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [hcong j (by omega)]
  have e1 : a' j n = a j n := by simp [ha', show ¬ n + 1 < j by omega]
  have e2 : ∀ k ∈ Ico j n, a' (k + 1) k = a (k + 1) k := by
    intro k _; simp [ha']
  rw [e1, Finset.prod_congr rfl e2]

section Arrays

variable (L : ℕ) (x y : ℕ → ℤ) (t : ℤ)

/-- The unmarked array `h_{x_r - y_c}`. -/
noncomputable def topU (r c : ℕ) : CompleteRing := complete (x r - y c)

open Classical in
/-- The marked corner `h_{x_i - y_c - L}` of the cut `t`. -/
noncomputable def topMk (i c : ℕ) : CompleteRing :=
  if y c < t ∧ t ≤ x i - L then complete (x i - y c - L) else 0

/-- The array marked at row `i`. -/
noncomputable def topArr (i r c : ℕ) : CompleteRing :=
  if r = i then topMk L x y t i c else topU x y r c

/-- The leading unmarked determinant. -/
noncomputable def topD (n : ℕ) : CompleteRing := leadDet (topU x y) n

/-- The leading marked sum. -/
noncomputable def topCut (n : ℕ) : CompleteRing :=
  ∑ i ∈ range n, leadDet (topArr L x y t i) n

/-- The subdiagonal product of the block `[j, n]`. -/
noncomputable def topSub (j n : ℕ) : CompleteRing := ∏ k ∈ Ico j n, topU x y (k + 1) k

end Arrays

section Recursion

variable {L : ℕ} {x y : ℕ → ℤ} {t : ℤ} {N : ℕ}

theorem topU_hess (hH : ∀ r c, c + 1 < r → r < N → x r < y c) (n : ℕ) (hn : n < N) :
    ∀ r c, c + 1 < r → r ≤ n → topU x y r c = 0 := by
  intro r c h hr
  exact complete_of_neg (by have := hH r c h (by omega); omega)

theorem topArr_hess (hH : ∀ r c, c + 1 < r → r < N → x r < y c) (i n : ℕ) (hn : n < N) :
    ∀ r c, c + 1 < r → r ≤ n → topArr L x y t i r c = 0 := by
  intro r c h hr
  have hx := hH r c h (by omega)
  unfold topArr topMk topU
  split_ifs with h1 h2
  · subst h1; exact complete_of_neg (by omega)
  · rfl
  · exact complete_of_neg (by omega)

theorem topD_succ (hH : ∀ r c, c + 1 < r → r < N → x r < y c) (n : ℕ) (hn : n < N) :
    topD x y (n + 1) = ∑ j ∈ range (n + 1),
      (-1 : CompleteRing) ^ (n - j) * (topU x y j n * topSub x y j n) * topD x y j := by
  unfold topD
  rw [leadDet_succ_hess _ n (topU_hess hH n hn)]
  apply Finset.sum_congr rfl
  intro j _
  unfold topSub
  ring

theorem leadDet_topArr_of_le (i n : ℕ) (h : n ≤ i) :
    leadDet (topArr L x y t i) n = topD x y n := by
  unfold topD
  apply leadDet_congr
  intro r c hr _
  simp [topArr, show r ≠ i by omega]

theorem topCut_succ (hH : ∀ r c, c + 1 < r → r < N → x r < y c)
    (hgap : ∀ k, k + 1 < N → x (k + 1) - y k < L) (n : ℕ) (hn : n < N) :
    topCut L x y t (n + 1) =
      ∑ j ∈ range (n + 1), (-1 : CompleteRing) ^ (n - j) *
          (topU x y j n * topSub x y j n) * topCut L x y t j +
        ∑ j ∈ range (n + 1), (-1 : CompleteRing) ^ (n - j) *
          (topMk L x y t j n * topSub x y j n) * topD x y j := by
  unfold topCut
  have hexp : ∀ i ∈ range (n + 1), leadDet (topArr L x y t i) (n + 1) =
      ∑ j ∈ range (n + 1), ((if i < j then (-1 : CompleteRing) ^ (n - j) *
          (topU x y j n * topSub x y j n) * leadDet (topArr L x y t i) j else 0) +
        (if i = j then (-1 : CompleteRing) ^ (n - j) *
          (topMk L x y t j n * topSub x y j n) * topD x y j else 0)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [leadDet_succ_hess _ n (topArr_hess hH i n hn)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hsub : ∀ k ∈ Ico j n, i < j → topArr L x y t i (k + 1) k = topU x y (k + 1) k := by
      intro k hk hij
      rw [Finset.mem_Ico] at hk
      simp [topArr, show k + 1 ≠ i by omega]
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [if_pos hij, if_neg (by omega), add_zero,
        Finset.prod_congr rfl (fun k hk => hsub k hk hij)]
      simp only [topArr, if_neg (show j ≠ i by omega), topSub]
      ring
    · subst hij
      rw [if_neg (lt_irrefl _), if_pos rfl, zero_add, leadDet_topArr_of_le i i le_rfl]
      have : ∏ k ∈ Ico i n, topArr L x y t i (k + 1) k = topSub x y i n := by
        unfold topSub
        apply Finset.prod_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        simp [topArr, show k + 1 ≠ i by omega]
      rw [this]
      simp only [topArr, ↓reduceIte]
      ring
    · rw [if_neg (by omega), if_neg (by omega), add_zero]
      have hz : topArr L x y t i i (i - 1) = 0 := by
        have hg := hgap (i - 1) (by omega)
        have e : i - 1 + 1 = i := by omega
        rw [e] at hg
        simp only [topArr, topMk, ↓reduceIte]
        split_ifs
        · exact complete_of_neg (by omega)
        · rfl
      have : ∏ k ∈ Ico j n, topArr L x y t i (k + 1) k = 0 := by
        apply Finset.prod_eq_zero (i := i - 1)
        · rw [Finset.mem_Ico]; omega
        · have e : i - 1 + 1 = i := by omega
          rw [e]; exact hz
      rw [this]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter, Finset.mul_sum]
    have hf : (range (n + 1)).filter (fun i => i < j) = range j := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf]
  · rw [Finset.sum_ite_eq' (range (n + 1)) j]
    rw [if_pos (Finset.mem_range.mpr hj)]

theorem topCut_eq_physCut {s : ℕ} (X Y : Fin s → ℤ) :
    topCut L (extX X) (extY Y) t s = physCut L X Y t := by
  rw [physCut_eq_sum_det]
  unfold topCut
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  unfold leadDet
  congr 1
  ext r c
  have hx : ∀ k : Fin s, extX X k = X k := fun k => by simp [extX, k.isLt]
  have hy : ∀ k : Fin s, extY Y k = Y k := fun k => by simp [extY, k.isLt]
  simp only [Matrix.of_apply, topArr, topMk, topU, Matrix.updateRow_apply, markRow, boardMat,
    hx, hy, Fin.val_inj]

end Recursion

end SkewRibbonPeriod
