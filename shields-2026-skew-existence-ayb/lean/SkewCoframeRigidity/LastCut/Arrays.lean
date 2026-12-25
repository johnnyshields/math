/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/LastCut/Arrays.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.RowCap.ShiftedSeparation

/-!
# Increasing flag arrays and the coframe equations

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The complete boundary solve»
(`sec:coframe-coordinates`, `sc:coframe-definition`) and «The first differing coframe coefficient»
(`sec:fixed-caps`, `sc:last-cut-difference`).

A proper matrix is read with its rows `x₀ < x₁ < …` and columns `0 < y₀ < y₁ < …` in increasing
order.  The coframe coefficients `g` solve the linear system `∑_j h_{x_i - y_j} g_j = -h_{x_i}`.
This module develops the array-level algebra: Cramer's formula for the coefficients, their
squared-index valuations by the sorted-diagonal argument, the restriction of the system to a
prefix cut, and the block formula for the first coefficient of a block (the row-cap ratios of
`sc:last-cut-difference`).

Sorry-free.
-/

namespace SkewCoframeRigidity.LastCut

open SkewCofactorIndependence SkewCoframeRigidity.RowCap Matrix

/-- The physical letter `h_k` in the physical fraction field: `h_0 = 1`, `h_k = 0` for `k < 0`. -/
noncomputable def hh (k : ℤ) : K := toFrac (complete k)

lemma hh_of_neg {k : ℤ} (hk : k < 0) : hh k = 0 := by
  simp [hh, complete_of_neg hk]

@[simp] lemma hh_zero : hh 0 = 1 := by simp [hh, complete_zero]

lemma hh_ne_zero {k : ℤ} (hk : 0 ≤ k) : hh k ≠ 0 :=
  toFrac_ne_zero.mpr ((complete_ne_zero_iff k).2 hk)

/-- The column list in which the `i`-th column is replaced by the zero column of the forcing
vector and moved to the front, as in the sorted-diagonal argument. -/
def yRepl (y : ℕ → ℤ) (i : ℕ) : ℕ → ℤ :=
  fun l => if l ≤ i then (if l = 0 then 0 else y (l - 1)) else y l

/-- The predecessor column list `0, y₀, y₁, …`. -/
def ypred (y : ℕ → ℤ) (k : ℕ) : ℤ := if k = 0 then 0 else y (k - 1)

lemma yRepl_of_le {y : ℕ → ℤ} {i l : ℕ} (h : l ≤ i) : yRepl y i l = ypred y l := by
  simp [yRepl, ypred, h]

lemma yRepl_of_gt {y : ℕ → ℤ} {i l : ℕ} (h : i < l) : yRepl y i l = y l := by
  simp [yRepl, not_le.mpr h]

/-- Increasing rows `x` and increasing columns `y`, weakly feasible (`y i ≤ x i`), on the first
`p` indices; the values outside `[0, p)` are not used. -/
structure Blk (p : ℕ) where
  /-- The rows. -/
  x : ℕ → ℤ
  /-- The columns. -/
  y : ℕ → ℤ
  x_lt : ∀ i j, i < j → j < p → x i < x j
  y_lt : ∀ i j, i < j → j < p → y i < y j
  feas : ∀ i, i < p → y i ≤ x i

/-- A proper matrix read in increasing order: the columns are also strictly positive, since the
zero column is the (moved) forcing column. -/
structure Arr (p : ℕ) extends Blk p where
  y_pos : ∀ j, j < p → 0 < y j

namespace Blk

variable {p : ℕ} (A : Blk p)

/-- The matrix `(h_{x_i - y_j})` of the coframe equations. -/
noncomputable def sys : Matrix (Fin p) (Fin p) K :=
  Matrix.of fun i j => hh (A.x i - A.y j)

/-- The forcing vector `(h_{x_i})`. -/
noncomputable def forcing : Fin p → K := fun i => hh (A.x i)

/-- The coefficient list `g` solves the coframe equations of the rows and columns. -/
def Solves (g : ℕ → K) : Prop :=
  ∀ i : Fin p, hh (A.x i) + ∑ j : Fin p, hh (A.x i - A.y j) * g j = 0

/-- The integer board of the rows and columns. -/
noncomputable def poly : Matrix (Fin p) (Fin p) CompleteRing :=
  board (fun i : Fin p => A.x i) (fun j : Fin p => A.y j)

lemma sys_eq_map : A.sys = A.poly.map toFrac := by
  ext i j
  simp [sys, poly, board, hh]

lemma det_sys : A.sys.det = toFrac A.poly.det := by
  rw [sys_eq_map, RingHom.map_det]
  rfl

lemma x_mono : StrictMono (fun i : Fin p => A.x i) :=
  fun i j h => A.x_lt i j h j.isLt

lemma y_mono : StrictMono (fun i : Fin p => A.y i) :=
  fun i j h => A.y_lt i j h j.isLt

lemma poly_det_ne_zero : A.poly.det ≠ 0 :=
  board_det_ne_zero A.x_mono A.y_mono (fun i => A.feas i i.isLt)

lemma det_sys_ne_zero : A.sys.det ≠ 0 := by
  rw [det_sys]
  exact toFrac_ne_zero.mpr A.poly_det_ne_zero

section SolvesLemmas

variable {A}

lemma Solves.mulVec {g : ℕ → K} (h : A.Solves g) :
    A.sys *ᵥ (fun j : Fin p => g j) = -A.forcing := by
  ext i
  have := h i
  simp only [Matrix.mulVec, dotProduct, sys, Matrix.of_apply, Pi.neg_apply, forcing]
  linear_combination this

/-- Cramer's rule for a solution of the coframe equations. -/
lemma Solves.cramer {g : ℕ → K} (h : A.Solves g) (i : Fin p) :
    A.sys.det * g i = -(A.sys.updateCol i A.forcing).det := by
  have h1 := congrArg (fun v => A.sys.adjugate *ᵥ v) h.mulVec
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_neg] at h1
  have h2 := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h2
  rw [h2, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]

lemma Solves.eq_div {g : ℕ → K} (h : A.Solves g) (i : Fin p) :
    g i = -(A.sys.updateCol i A.forcing).det / A.sys.det := by
  rw [eq_div_iff A.det_sys_ne_zero, mul_comm, ← h.cramer, mul_comm]

/-- A solution of the coframe equations is unique. -/
lemma Solves.unique {g g' : ℕ → K} (h : A.Solves g) (h' : A.Solves g') (i : Fin p) :
    g i = g' i := by
  have := Matrix.eq_zero_of_mulVec_eq_zero A.det_sys_ne_zero
    (v := fun j : Fin p => g j - g' j) (by
      have e : (fun j : Fin p => g j - g' j) =
          (fun j : Fin p => g j) - (fun j : Fin p => g' j) := rfl
      rw [e, Matrix.mulVec_sub, h.mulVec, h'.mulVec, sub_self])
  exact sub_eq_zero.mp (congrFun this i)

end SolvesLemmas

end Blk

/-! ### Cuts, prefixes and blocks -/

namespace Blk

variable {p : ℕ} (A : Blk p)

/-- Truncation to the first `v` indices. -/
def take (v : ℕ) (hv : v ≤ p) : Blk v where
  x := A.x
  y := A.y
  x_lt i j hij hj := A.x_lt i j hij (by omega)
  y_lt i j hij hj := A.y_lt i j hij (by omega)
  feas i hi := A.feas i (by omega)

/-- `v` is a cut: every row among the first `v` lies strictly left of every later column,
so the first `v` equations involve only the first `v` coefficients. -/
def Cut (v : ℕ) : Prop := ∀ i j, i < v → v ≤ j → j < p → A.x i < A.y j

section Restriction

variable {A}

/-- A solution of the whole system solves the system of a cut prefix. -/
lemma Solves.take {g : ℕ → K} (h : A.Solves g) {v : ℕ} (hv : v ≤ p) (hc : A.Cut v) :
    (A.take v hv).Solves g := by
  intro i
  have hi := h ⟨i.val, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_eq_sum_range (fun j => hh (A.x i - A.y j) * g j) p,
    ← Finset.sum_range_add_sum_Ico _ hv] at hi
  have h0 : ∑ j ∈ Finset.Ico v p, hh (A.x i - A.y j) * g j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [hh_of_neg (by have := hc i j i.isLt hj.1 hj.2; omega), zero_mul]
  rw [h0, add_zero] at hi
  rw [← Fin.sum_univ_eq_sum_range (fun j => hh (A.x i - A.y j) * g j) v] at hi
  exact hi

end Restriction

section Agreement

variable {A}

/-- The equations depend only on the entries below the length. -/
lemma Solves.of_agree {B : Blk p} (hx : ∀ i, i < p → A.x i = B.x i)
    (hy : ∀ i, i < p → A.y i = B.y i) {g : ℕ → K} (h : A.Solves g) : B.Solves g := by
  intro i
  have := h i
  rw [hx i i.isLt] at this
  have e : ∀ j : Fin p, hh (B.x i - A.y j) * g j = hh (B.x i - B.y j) * g j := by
    intro j
    rw [hy j j.isLt]
  simpa only [e] using this

/-- Two solutions of systems with the same first `v` rows and columns agree on the cut prefix. -/
lemma prefix_eq {q : ℕ} {B : Blk q} {g g' : ℕ → K} {v : ℕ} (hvp : v ≤ p) (hvq : v ≤ q)
    (hA : A.Cut v) (hB : B.Cut v) (hx : ∀ i, i < v → A.x i = B.x i)
    (hy : ∀ i, i < v → A.y i = B.y i) (h : A.Solves g) (h' : B.Solves g') {i : ℕ} (hi : i < v) :
    g i = g' i := by
  have h1 := h.take hvp hA
  have h2 := h'.take hvq hB
  have h3 : (B.take v hvq).Solves g := h1.of_agree (fun i hi => hx i hi) (fun i hi => hy i hi)
  exact h3.unique h2 ⟨i, hi⟩

end Agreement

/-- The shifted row-cap ratio `R_s = C_s / s_E` of a block, as the first-column replacement of
`(h_{x_i - y_j})` by `(h_{x_i + s})` over the determinant. -/
noncomputable def cap {q : ℕ} (E : Blk (q + 1)) (s : ℤ) : K :=
  (E.sys.updateCol 0 (fun l => hh (E.x l + s))).det / E.sys.det

/-- The prefix coefficients extended by the constant term: `1, g₀, g₁, …`. -/
noncomputable def gpred (g : ℕ → K) (i : ℕ) : K := if i = 0 then 1 else g (i - 1)

/-- For a general right-hand side, Cramer's rule reads the first coefficient. -/
lemma cramer_of_mulVec {n : ℕ} (H : Matrix (Fin n) (Fin n) K) {gb r : Fin n → K}
    (h : H *ᵥ gb = r) (i : Fin n) : H.det * gb i = (H.updateCol i r).det := by
  have h1 := congrArg (fun v => H.adjugate *ᵥ v) h
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have h2 := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [h2, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]

section Block

variable {A}

/-- The first coefficient of a block (`sc:last-cut-difference`): it is minus the sum, over the
constant term and the earlier coefficients `G_{y_i}`, of `G_{y_i}` times the row-cap ratio of
shift `b - y_i` of the block. -/
theorem Solves.block_first {g : ℕ → K} (h : A.Solves g) {v q : ℕ} (hvq : v + (q + 1) ≤ p)
    (hcut : A.Cut (v + (q + 1))) (E : Blk (q + 1)) (b : ℤ)
    (hx : ∀ l, l < q + 1 → A.x (v + l) = b + E.x l)
    (hy : ∀ l, l < q + 1 → A.y (v + l) = b + E.y l) :
    g v = -∑ i ∈ Finset.range (v + 1), gpred g i * E.cap (b - ypred A.y i) := by
  classical
  let gb : Fin (q + 1) → K := fun l => g (v + l)
  let f : ℕ → Fin (q + 1) → K := fun i l => hh (E.x l + (b - ypred A.y i))
  let r : Fin (q + 1) → K := -∑ i ∈ Finset.range (v + 1), gpred g i • f i
  have hmv : E.sys *ᵥ gb = r := by
    ext l
    have hl : v + l.val < p := by have := l.isLt; omega
    have h1 := h ⟨v + l, hl⟩
    simp only at h1
    rw [Fin.sum_univ_eq_sum_range (fun j => hh (A.x (v + l) - A.y j) * g j) p] at h1
    have hcz : ∑ j ∈ Finset.Ico (v + (q + 1)) p, hh (A.x (v + l) - A.y j) * g j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [hh_of_neg (by have := hcut (v + l) j (by have := l.isLt; omega) hj.1 hj.2; omega),
        zero_mul]
    rw [← Finset.sum_range_add_sum_Ico _ hvq, hcz, add_zero, Finset.sum_range_add] at h1
    have e1 : ∑ l' : Fin (q + 1), hh (E.x l - E.y l') * g (v + l') =
        ∑ l' ∈ Finset.range (q + 1), hh (A.x (v + l) - A.y (v + l')) * g (v + l') := by
      rw [← Fin.sum_univ_eq_sum_range (fun l' => hh (A.x (v + l) - A.y (v + l')) * g (v + l'))]
      apply Finset.sum_congr rfl
      intro l' _
      rw [hx l l.isLt, hy l' l'.isLt]
      congr 2
      ring
    have e2 : r l = -(hh (A.x (v + l)) +
        ∑ j ∈ Finset.range v, hh (A.x (v + l) - A.y j) * g j) := by
      simp only [r, f, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_range_succ', neg_inj, add_comm]
      congr 1
      · simp only [gpred, ypred, ite_true, one_mul, sub_zero]
        rw [hx l l.isLt]
        congr 1
        ring
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [gpred, ypred, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [hx l l.isLt, mul_comm]
        congr 2
        ring
    simp only [Matrix.mulVec, dotProduct, Blk.sys, Matrix.of_apply, gb]
    rw [e1, e2]
    linear_combination h1
  have hc := cramer_of_mulVec E.sys hmv 0
  have hdet := E.det_sys_ne_zero
  have hcr : (E.sys.updateCol 0 r).det =
      -∑ i ∈ Finset.range (v + 1), gpred g i * (E.sys.updateCol 0 (f i)).det := by
    have := congrFun (show E.sys.cramer r = -∑ i ∈ Finset.range (v + 1),
      gpred g i • E.sys.cramer (f i) by
        simp only [r, map_neg, map_sum, map_smul]) 0
    simpa only [Matrix.cramer_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using this
  rw [hcr] at hc
  have hgb : g v = gb 0 := by simp [gb]
  have h3 : gb 0 = -(∑ i ∈ Finset.range (v + 1), gpred g i * (E.sys.updateCol 0 (f i)).det) /
      E.sys.det := by
    rw [eq_div_iff hdet, mul_comm]
    exact hc
  rw [hgb, h3, neg_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [cap, f]
  ring

end Block

end Blk

namespace Arr

variable {p : ℕ} (A : Arr p)

/-! ### Sorted numerators -/

/-- The position `l` of the replaced column list is the column `σ l` of the original. -/
def replFun (i : Fin p) (l : Fin p) : Fin p :=
  ⟨if l.val = 0 then i.val else if l.val ≤ i.val then l.val - 1 else l.val, by
    have := l.isLt; have := i.isLt; split_ifs <;> omega⟩

lemma replFun_injective (i : Fin p) : Function.Injective (replFun i) := by
  intro a b h
  have := congrArg Fin.val h
  simp only [replFun] at this
  apply Fin.ext
  split_ifs at this <;> omega

/-- The cyclic permutation moving column `i` to the front. -/
noncomputable def replPerm (i : Fin p) : Equiv.Perm (Fin p) :=
  Equiv.ofBijective (replFun i) (Finite.injective_iff_bijective.mp (replFun_injective i))

lemma updateCol_submatrix (i : Fin p) :
    (A.sys.updateCol i A.forcing).submatrix id (replPerm i) =
      (board (fun l : Fin p => A.x l) (fun l : Fin p => yRepl A.y i l)).map toFrac := by
  ext k l
  simp only [Matrix.submatrix_apply, id, Matrix.map_apply, board, Matrix.of_apply]
  have hσ : (replPerm i l) = replFun i l := rfl
  by_cases hl : l.val = 0
  · have : replPerm i l = i := by
      rw [hσ]; exact Fin.ext (by simp [replFun, hl])
    rw [this, Matrix.updateCol_self]
    simp [Blk.forcing, hh, yRepl, hl]
  · have hne : replPerm i l ≠ i := by
      intro h
      have := congrArg Fin.val h
      simp only [hσ, replFun, hl] at this
      split_ifs at this <;> omega
    rw [Matrix.updateCol_ne hne]
    simp only [Blk.sys, Matrix.of_apply, hh]
    congr 3
    by_cases hli : l.val ≤ i.val
    · simp [hσ, replFun, yRepl, hl, hli]
    · simp [hσ, replFun, yRepl, hl, hli]

lemma det_updateCol_eq (i : Fin p) : ∃ s : ℤˣ,
    (A.sys.updateCol i A.forcing).det = ((s : ℤ) : K) *
      toFrac (board (fun l : Fin p => A.x l) (fun l : Fin p => yRepl A.y i l)).det := by
  have h := Matrix.det_permute' (replPerm i) (A.sys.updateCol i A.forcing)
  rw [updateCol_submatrix] at h
  have e := (RingHom.map_det toFrac (board (fun l : Fin p => A.x l)
    (fun l : Fin p => yRepl A.y i l))).symm
  change (Matrix.map _ toFrac).det = _ at e
  rw [e] at h
  refine ⟨Equiv.Perm.sign (replPerm i), ?_⟩
  have hs : ((Equiv.Perm.sign (replPerm i) : ℤˣ) : ℤ) ≠ 0 := Units.ne_zero _
  rcases Int.units_eq_one_or (Equiv.Perm.sign (replPerm i)) with h1 | h1
  · rw [h1] at h ⊢
    simp only [Units.val_one, Int.cast_one, one_mul] at h ⊢
    exact h.symm
  · rw [h1] at h ⊢
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h ⊢
    rw [h]
    ring

lemma ypred_lt {k l : ℕ} (hkl : k < l) (hl : l < p) : ypred A.y k < ypred A.y l := by
  unfold ypred
  by_cases hk : k = 0
  · have hl0 : l ≠ 0 := by omega
    simp only [hk, hl0, ite_true, ite_false]
    exact A.y_pos (l - 1) (by omega)
  · have hl0 : l ≠ 0 := by omega
    simp only [hk, hl0, ite_false]
    exact A.y_lt _ _ (by omega) (by omega)

lemma yRepl_lt (i : Fin p) {k l : ℕ} (hkl : k < l) (hl : l < p) :
    yRepl A.y i k < yRepl A.y i l := by
  by_cases hli : l ≤ i.val
  · rw [yRepl_of_le (by omega), yRepl_of_le hli]
    exact A.ypred_lt hkl hl
  · by_cases hki : k ≤ i.val
    · rw [yRepl_of_le hki, yRepl_of_gt (by omega)]
      unfold ypred
      split_ifs with h
      · exact A.y_pos _ hl
      · exact A.y_lt _ _ (by omega) hl
    · rw [yRepl_of_gt (by omega), yRepl_of_gt (by omega)]
      exact A.y_lt _ _ hkl hl

lemma yRepl_le (i : Fin p) {l : ℕ} (hl : l < p) : yRepl A.y i l ≤ A.x l := by
  by_cases hli : l ≤ i.val
  · rw [yRepl_of_le hli]
    unfold ypred
    split_ifs with h
    · exact (A.y_pos l hl).le.trans (A.feas l hl)
    · exact (A.y_lt (l - 1) l (by omega) hl).le.trans (A.feas l hl)
  · rw [yRepl_of_gt (by omega)]
    exact A.feas l hl

lemma numer_poly_ne_zero (i : Fin p) :
    (board (fun l : Fin p => A.x l) (fun l : Fin p => yRepl A.y i l)).det ≠ 0 :=
  board_det_ne_zero A.x_mono (fun _ l h => A.yRepl_lt i h l.isLt)
    (fun l => A.yRepl_le i l.isLt)

section SolvesLemmas2

variable {A}

/-- Every coefficient of a solution of the coframe equations is nonzero. -/
lemma Solves.ne_zero {g : ℕ → K} (h : A.Solves g) (i : Fin p) : g i ≠ 0 := by
  rw [h.eq_div i]
  obtain ⟨s, hs⟩ := Arr.det_updateCol_eq A i
  rw [hs]
  have h1 : (((s : ℤ) : K)) ≠ 0 := by
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h1
    (toFrac_ne_zero.mpr (Arr.numer_poly_ne_zero A i)))) A.det_sys_ne_zero

/-- The squared-index valuation of a coefficient (sorted-diagonal argument): the cost of the
numerator with the `i`-th column moved to the front, minus the cost of the proper corner. -/
theorem Solves.fracVal_coeff {g : ℕ → K} (h : A.Solves g) (i : Fin p) :
    fracVal (g i) = ((∑ k ∈ Finset.range (i.val + 1),
      ((((A.x k : ℤ) : ℝ) - (ypred A.y k : ℤ)) ^ 2 - (((A.x k : ℤ) : ℝ) - (A.y k : ℤ)) ^ 2) : ℝ) :
        WithTop ℝ) := by
  rw [h.eq_div i]
  obtain ⟨s, hs⟩ := Arr.det_updateCol_eq A i
  rw [hs, Blk.det_sys]
  have hN := Arr.numer_poly_ne_zero A i
  have hD := Blk.poly_det_ne_zero A.toBlk
  have key : ∀ N : CompleteRing, N ≠ 0 →
      fracVal (toFrac N / toFrac A.poly.det) =
        ((Base.leastWeight sqWeight N - Base.leastWeight sqWeight A.poly.det : ℝ) : WithTop ℝ) := by
    intro N hN'
    rw [fracVal_div _ _ hD, Base.monomialValuation_eq_coe hN', ← WithTop.coe_add]
    rfl
  have hsum : ∑ l : Fin p, (((A.x l : ℤ) : ℝ) - (yRepl A.y i l : ℤ)) ^ 2 -
      ∑ l : Fin p, (((A.x l : ℤ) : ℝ) - (A.y l : ℤ)) ^ 2 =
      ∑ k ∈ Finset.range (i.val + 1),
        ((((A.x k : ℤ) : ℝ) - (ypred A.y k : ℤ)) ^ 2 - (((A.x k : ℤ) : ℝ) - (A.y k : ℤ)) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun l => ((((A.x l : ℤ) : ℝ) - (yRepl A.y i l : ℤ)) ^ 2 -
      (((A.x l : ℤ) : ℝ) - (A.y l : ℤ)) ^ 2)) p]
    rw [← Finset.sum_range_add_sum_Ico _ (show i.val + 1 ≤ p by have := i.isLt; omega)]
    have h0 : ∑ l ∈ Finset.Ico (i.val + 1) p, ((((A.x l : ℤ) : ℝ) - (yRepl A.y i l : ℤ)) ^ 2 -
        (((A.x l : ℤ) : ℝ) - (A.y l : ℤ)) ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      rw [yRepl_of_gt (by simp at hl; omega)]
      ring
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro l hl
    rw [yRepl_of_le (by simp at hl; omega)]
  have hval : fracVal (toFrac (board (fun l : Fin p => A.x l)
      (fun l : Fin p => yRepl A.y i l)).det / toFrac A.poly.det) =
      ((∑ k ∈ Finset.range (i.val + 1),
      ((((A.x k : ℤ) : ℝ) - (ypred A.y k : ℤ)) ^ 2 - (((A.x k : ℤ) : ℝ) - (A.y k : ℤ)) ^ 2) : ℝ) :
        WithTop ℝ) := by
    rw [key _ hN, ← hsum]
    congr 1
    rw [board_cost A.x_mono (fun k l h => A.yRepl_lt i h l.isLt) (fun l => A.yRepl_le i l.isLt)]
    exact congrArg₂ _ rfl (board_cost A.x_mono A.y_mono (fun i => A.feas i i.isLt))
  rcases Int.units_eq_one_or s with h1 | h1
  · rw [h1]
    simp only [Units.val_one, Int.cast_one, one_mul, neg_div, fracVal_neg]
    exact hval
  · rw [h1]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg]
    exact hval

end SolvesLemmas2

end Arr

end SkewCoframeRigidity.LastCut
