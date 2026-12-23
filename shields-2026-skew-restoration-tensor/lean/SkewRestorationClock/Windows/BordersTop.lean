/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersTop.lean (border matching and window readout)
import SkewRestorationClock.Windows.BordersLocal
import SkewRestorationClock.Windows.BordersMonic
import SkewRestorationClock.Ribbon.ExtremeExpansion

/-!
# The border board is linear in its top letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): "Each factor is monic linear in `h_{k_i}` over the smaller letters, since that
letter occurs just at the extreme."

`toep ρ c = h_{ρ - c}` is the array of the Jacobi--Trudi boards.  For a window `W` of rows below `e`
and a window `W'` of columns above `a` of equal size `n`, the board bordered by the row `e` and the
column `a` has the sorted minor `(-1)^n det(W, W') h_{e-a} + R`, with `det(W, W')` and `R` in the
letters below `e - a` (`toep_border_decomp`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing MvPolynomial

/-- The array `h_{ρ - c}` of the Jacobi--Trudi boards. -/
noncomputable def toep (ρ c : ℕ) : Lambda := hh ((ρ : ℤ) - (c : ℤ))

theorem toep_lower (ρ c : ℕ) (h : ρ < c) : toep ρ c = 0 :=
  hh_of_neg (by omega)

/-- The letters of index at most `b`. -/
def LeSet (b : ℤ) : Set ℕ+ := {k | (k : ℤ) ≤ b}

theorem hh_mem_le (z b : ℤ) (h : z ≤ b) : hh z ∈ supported ℚ (LeSet b) := by
  by_cases hneg : z < 0
  · rw [hh_of_neg hneg]; exact Subalgebra.zero_mem _
  · simp only [hh, hneg, ite_false, hPos]
    split_ifs with h0
    · refine (X_mem_supported (R := ℚ)).2 ?_
      have hz : (((⟨z.toNat, h0⟩ : ℕ+) : ℕ) : ℤ) = z := by
        simp [Int.toNat_of_nonneg (not_lt.1 hneg)]
      change (((⟨z.toNat, h0⟩ : ℕ+) : ℕ) : ℤ) ≤ b
      rw [hz]
      exact h
    · exact Subalgebra.one_mem _

theorem strictMono_snoc {n : ℕ} (r : Fin n → ℕ) (e : ℕ) (hr : StrictMono r) (he : ∀ i, r i < e) :
    StrictMono (Fin.snoc (α := fun _ => ℕ) r e) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact absurd hij (by
      induction j using Fin.lastCases with
      | last => exact lt_irrefl _
      | cast j => exact not_lt.2 (Fin.le_last _))
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa using he i
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact hr (Fin.castSucc_lt_castSucc_iff.1 hij)

theorem strictMono_cons {n : ℕ} (c : Fin n → ℕ) (a : ℕ) (hc : StrictMono c) (ha : ∀ i, a < c i) :
    StrictMono (Fin.cons (α := fun _ => ℕ) a c) := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd hij (lt_irrefl _)
    | succ j => simpa using ha j
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd hij (by simp)
    | succ j =>
      simp only [Fin.cons_succ]
      exact hc (Fin.succ_lt_succ_iff.1 hij)

/-- The minor of a window bordered by a row `e` above and a column `a` below, through the sorted
enumerations. -/
theorem bd_border_eq_det {W W' : Finset ℕ} {n : ℕ} (hW : W.card = n) (hW' : W'.card = n)
    {e a : ℕ} (he : ∀ w ∈ W, w < e) (ha : ∀ w ∈ W', a < w) :
    bd toep (insert e W) (insert a W') =
      (Matrix.of fun (i j : Fin (n + 1)) =>
        toep (Fin.snoc (α := fun _ => ℕ) (W.orderEmbOfFin hW) e i)
          (Fin.cons (α := fun _ => ℕ) a (W'.orderEmbOfFin hW') j)).det := by
  classical
  have hrWlt : ∀ i, W.orderEmbOfFin hW i < e := fun i => he _ (Finset.orderEmbOfFin_mem W hW i)
  have hcWgt : ∀ i, a < W'.orderEmbOfFin hW' i := fun i =>
    ha _ (Finset.orderEmbOfFin_mem W' hW' i)
  have hrmono := strictMono_snoc (W.orderEmbOfFin hW) e (W.orderEmbOfFin hW).strictMono hrWlt
  have hcmono := strictMono_cons (W'.orderEmbOfFin hW') a (W'.orderEmbOfFin hW').strictMono hcWgt
  have himgr : Finset.univ.image (Fin.snoc (α := fun _ => ℕ) (W.orderEmbOfFin hW) e) =
      insert e W := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last => left; simp
      | cast j =>
        right
        simp only [Fin.snoc_castSucc]
        exact Finset.orderEmbOfFin_mem W hW j
    · rintro (rfl | hw)
      · exact ⟨Fin.last n, by simp⟩
      · have : w ∈ Set.range (W.orderEmbOfFin hW) := by
          rw [Finset.range_orderEmbOfFin]; exact hw
        obtain ⟨j, rfl⟩ := this
        exact ⟨Fin.castSucc j, by simp⟩
  have himgc : Finset.univ.image (Fin.cons (α := fun _ => ℕ) a (W'.orderEmbOfFin hW')) =
      insert a W' := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero => left; simp
      | succ j =>
        right
        simp only [Fin.cons_succ]
        exact Finset.orderEmbOfFin_mem W' hW' j
    · rintro (rfl | hw)
      · exact ⟨0, by simp⟩
      · have : w ∈ Set.range (W'.orderEmbOfFin hW') := by
          rw [Finset.range_orderEmbOfFin]; exact hw
        obtain ⟨j, rfl⟩ := this
        exact ⟨Fin.succ j, by simp⟩
  rw [← himgr, ← himgc, bd_of_enum toep _ _ hrmono hcmono]

/-- **The bordered window is linear in its top letter.** -/
theorem toep_border_decomp {W W' : Finset ℕ} {n : ℕ} (hW : W.card = n) (hW' : W'.card = n)
    {e a : ℕ} (he : ∀ w ∈ W, w < e) (ha : ∀ w ∈ W', a < w) (hae : a < e) (ℓ : ℕ+)
    (hℓe : (ℓ : ℕ) = e - a) :
    ∃ R : Lambda, R ∈ supported ℚ (LeSet (((e - a : ℕ) : ℤ) - 1)) ∧
      bd toep W W' ∈ supported ℚ (LeSet (((e - a : ℕ) : ℤ) - 1)) ∧
      bd toep (insert e W) (insert a W') = (-1) ^ n * bd toep W W' * X ℓ + R := by
  classical
  obtain rfl : ℓ = ⟨e - a, Nat.sub_pos_of_lt hae⟩ := PNat.eq (by simpa using hℓe)
  set rW : Fin n ↪o ℕ := W.orderEmbOfFin hW with hrW
  set cW : Fin n ↪o ℕ := W'.orderEmbOfFin hW' with hcW
  have hrWlt : ∀ i, rW i < e := fun i => he _ (Finset.orderEmbOfFin_mem W hW i)
  have hcWgt : ∀ i, a < cW i := fun i => ha _ (Finset.orderEmbOfFin_mem W' hW' i)
  set r : Fin (n + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) rW e with hr
  set c : Fin (n + 1) → ℕ := Fin.cons (α := fun _ => ℕ) a cW with hc
  have hrmono : StrictMono r := strictMono_snoc rW e rW.strictMono hrWlt
  have hcmono : StrictMono c := strictMono_cons cW a cW.strictMono hcWgt
  have himgr : Finset.univ.image r = insert e W := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last => left; simp [hr]
      | cast j =>
        right
        simp only [hr, Fin.snoc_castSucc]
        exact Finset.orderEmbOfFin_mem W hW j
    · rintro (rfl | hw)
      · exact ⟨Fin.last n, by simp [hr]⟩
      · have : w ∈ Set.range rW := by rw [hrW, Finset.range_orderEmbOfFin]; exact hw
        obtain ⟨j, rfl⟩ := this
        exact ⟨Fin.castSucc j, by simp [hr]⟩
  have himgc : Finset.univ.image c = insert a W' := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero => left; simp [hc]
      | succ j =>
        right
        simp only [hc, Fin.cons_succ]
        exact Finset.orderEmbOfFin_mem W' hW' j
    · rintro (rfl | hw)
      · exact ⟨0, by simp [hc]⟩
      · have : w ∈ Set.range cW := by rw [hcW, Finset.range_orderEmbOfFin]; exact hw
        obtain ⟨j, rfl⟩ := this
        exact ⟨Fin.succ j, by simp [hc]⟩
  have hbd : bd toep (insert e W) (insert a W') = (Ribbon.jtInc (fun i => (r i : ℤ))
      (fun j => (c j : ℤ))).det := by
    rw [← himgr, ← himgc, bd_of_enum toep r c hrmono hcmono]
    rfl
  have hℓ : (((⟨e - a, by omega⟩ : ℕ+) : ℕ+) : ℤ) = (r (Fin.last n) : ℤ) - (c 0 : ℤ) := by
    simp only [hr, hc, Fin.snoc_last, Fin.cons_zero]
    omega
  have hrz : StrictMono (fun i => (r i : ℤ)) := fun i j h => by
    change (r i : ℤ) < (r j : ℤ)
    exact_mod_cast hrmono h
  have hcz : StrictMono (fun i => (c i : ℤ)) := fun i j h => by
    change (c i : ℤ) < (c j : ℤ)
    exact_mod_cast hcmono h
  obtain ⟨R, hRv, hdet⟩ := Ribbon.det_jtInc_decomp (fun i => (r i : ℤ)) (fun j => (c j : ℤ)) hrz hcz
    ⟨e - a, by omega⟩ hℓ
  have hminor : ((Ribbon.jtInc (fun i => (r i : ℤ)) (fun j => (c j : ℤ))).submatrix
      (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove).det = bd toep W W' := by
    rw [bd_eq_det toep hW hW']
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, Ribbon.jtInc, Matrix.of_apply, Fin.succAbove_last,
      Fin.succAbove_zero, hr, hc, Fin.snoc_castSucc, Fin.cons_succ, toep]
    rfl
  rw [hminor] at hdet
  -- supports
  have hminor_mem : bd toep W W' ∈ supported ℚ (LeSet (((e - a : ℕ) : ℤ) - 1)) := by
    rw [bd_eq_det toep hW hW']
    refine det_mem_subalgebra _ _ fun i j => ?_
    simp only [Matrix.of_apply, toep]
    refine hh_mem_le _ _ ?_
    have h1 : (W.orderEmbOfFin hW) i < e := he _ (Finset.orderEmbOfFin_mem W hW i)
    have h2 : a < (W'.orderEmbOfFin hW') j := ha _ (Finset.orderEmbOfFin_mem W' hW' j)
    push_cast [Nat.cast_sub hae.le]
    omega
  have hfull_mem : (Ribbon.jtInc (fun i => (r i : ℤ)) (fun j => (c j : ℤ))).det ∈
      supported ℚ (LeSet ((e - a : ℕ) : ℤ)) := by
    refine det_mem_subalgebra _ _ fun i j => ?_
    simp only [Ribbon.jtInc, Matrix.of_apply]
    refine hh_mem_le _ _ ?_
    have h1 : r i ≤ e := by
      induction i using Fin.lastCases with
      | last => simp [hr]
      | cast i => simp only [hr, Fin.snoc_castSucc]; exact (hrWlt i).le
    have h2 : a ≤ c j := by
      induction j using Fin.cases with
      | zero => simp [hc]
      | succ j => simp only [hc, Fin.cons_succ]; exact (hcWgt j).le
    push_cast [Nat.cast_sub hae.le]
    omega
  refine ⟨R, ?_, hminor_mem, ?_⟩
  · have hRmem : R ∈ supported ℚ (LeSet ((e - a : ℕ) : ℤ)) := by
      have : R = (Ribbon.jtInc (fun i => (r i : ℤ)) (fun j => (c j : ℤ))).det -
          (-1) ^ n * bd toep W W' * X (⟨e - a, by omega⟩ : ℕ+) := by
        exact (sub_eq_of_eq_add' hdet).symm
      rw [this]
      refine Subalgebra.sub_mem _ hfull_mem ?_
      refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
      · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) n
      · refine supported_mono ?_ hminor_mem
        intro k hk
        simp only [LeSet, Set.mem_ofPred_eq] at hk ⊢
        omega
      · exact (X_mem_supported (R := ℚ)).2 (by
          change ((e - a : ℕ) : ℤ) ≤ ((e - a : ℕ) : ℤ)
          exact le_rfl)
    rw [mem_supported]
    intro k hk
    have h1 := (mem_supported.1 hRmem) hk
    have h2 : k ≠ (⟨e - a, by omega⟩ : ℕ+) := fun h => hRv (h ▸ Finset.mem_coe.1 hk)
    simp only [LeSet, Set.mem_ofPred_eq] at h1 ⊢
    have h3 : (k : ℕ) ≠ e - a := fun h => h2 (PNat.eq (by simpa using h))
    omega
  · rw [hbd, hdet]

end SkewRestorationClock.Windows
