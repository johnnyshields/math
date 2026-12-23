/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryFlags.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.NERank

/-!
# The northeast rank flags as span membership

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "On columns `≥ i`, adjoining row `i` to rows `< i` increases rank
exactly when `i` is a selected column of the original square ... Dually, on rows `≤ i`, adjoining
column `i` to columns `> i` detects a selected row."

`RowInPrev X i`: row `i` of the northeast rectangle (columns `≥ i`) is a combination of the rows
`< i`.  `ColInNext X i`: column `i` of the northeast rectangle (rows `≤ i`) is a combination of the
columns `> i`.

* `mem_iff_not_rowInPrev`: for a padded inverse `L` of a lower triangular `M` and lower triangular
  units `S`, `T`, the column `i` is selected iff `¬ RowInPrev (S L T) i`.
* `mem_I_iff_not_colInNext`: the selected rows, dually.
* `rowInPrev_mul_iff`, `colInNext_mul_iff`: lower triangular units on both sides change neither
  `RowInPrev` nor `ColInNext`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix SkewRestorationClock.Operators

variable {n : ℕ} {K : Type*} [Field K]

/-- Row `i` is a combination of the rows `< i` on the columns `≥ i`. -/
def RowInPrev (X : Matrix (Fin n) (Fin n) K) (i : Fin n) : Prop :=
  ∃ c : Fin n → K, (∀ x, i ≤ x → c x = 0) ∧ ∀ y, i ≤ y → ∑ x, c x * X x y = X i y

/-- Column `i` is a combination of the columns `> i` on the rows `≤ i`. -/
def ColInNext (X : Matrix (Fin n) (Fin n) K) (i : Fin n) : Prop :=
  ∃ c : Fin n → K, (∀ y, y ≤ i → c y = 0) ∧ ∀ x, x ≤ i → ∑ y, X x y * c y = X x i

/-- **Adjoining row `i` raises the rank of the northeast rectangle iff row `i` is not a
combination of the earlier rows.** -/
theorem rank_lt_iff_not_rowInPrev (X : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (neLT X i).rank < (neLE X i).rank ↔ ¬ RowInPrev X i := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  have hsub : Submodule.span K (Set.range (neLT X i).row) ≤
      Submodule.span K (Set.range (neLE X i).row) := by
    apply Submodule.span_mono
    rintro _ ⟨c, rfl⟩
    exact ⟨⟨c.1, c.2.le⟩, rfl⟩
  let v : {b // i ≤ b} → K := (neLE X i).row ⟨i, le_rfl⟩
  have hv : v ∈ Submodule.span K (Set.range (neLE X i).row) :=
    Submodule.subset_span ⟨⟨i, le_rfl⟩, rfl⟩
  constructor
  · intro hlt hrow
    obtain ⟨c, hc0, hc⟩ := hrow
    have hle : Submodule.span K (Set.range (neLE X i).row) ≤
        Submodule.span K (Set.range (neLT X i).row) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      by_cases hai : a.1 = i
      · have ha : a = ⟨i, le_rfl⟩ := Subtype.ext hai
        subst ha
        have : (neLE X i).row ⟨i, le_rfl⟩ =
            ∑ x : {x // x < i}, c x.1 • (neLT X i).row x := by
          ext b
          simp only [Matrix.row, neLE, submatrix_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, neLT]
          rw [← hc b.1 b.2]
          exact sum_subtype_of_zero (fun x : Fin n => x < i) (fun x => c x * X x b.1)
            (fun x hx => by rw [hc0 x (not_lt.mp hx), zero_mul])
        rw [SetLike.mem_coe, this]
        exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
      · have hlt' : a.1 < i := lt_of_le_of_ne a.2 hai
        exact Submodule.subset_span ⟨⟨a.1, hlt'⟩, rfl⟩
    have := Submodule.finrank_mono hle
    omega
  · intro hnot
    apply Submodule.finrank_lt_finrank_of_lt
    rw [SetLike.lt_iff_le_and_exists]
    refine ⟨hsub, v, hv, ?_⟩
    intro hmem
    apply hnot
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
    refine ⟨fun x => if h : x < i then c ⟨x, h⟩ else 0, fun x hx => by simp [not_lt.mpr hx],
      fun y hy => ?_⟩
    have := congrFun hc ⟨y, hy⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, neLT, submatrix_apply,
      v, neLE] at this
    have h2 : ∑ x : Fin n, (if h : x < i then c ⟨x, h⟩ else 0) * X x y =
        ∑ x : {x : Fin n // x < i}, c x * X x.1 y := by
      rw [sum_subtype_of_zero (fun x : Fin n => x < i)
        (fun x => (if h : x < i then c ⟨x, h⟩ else 0) * X x y) (fun x hx => by simp [hx])]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [x.2]
    rw [h2]; exact this

/-- **Lower triangular units do not change `RowInPrev`.** -/
theorem rowInPrev_mul_iff {S X T : Matrix (Fin n) (Fin n) K} (hS : LowerUnit S) (hT : LowerUnit T)
    (i : Fin n) : RowInPrev (S * X * T) i ↔ RowInPrev X i := by
  have e1 : (neLE (S * X * T) i).rank = (neLE X i).rank :=
    rank_ne_mul hS hT (fun a => a ≤ i) (fun b => i ≤ b) (fun a c ha hca => hca.trans ha)
      (fun b d hb hbd => hb.trans hbd)
  have e2 : (neLT (S * X * T) i).rank = (neLT X i).rank :=
    rank_ne_mul hS hT (fun a => a < i) (fun b => i ≤ b) (fun a c ha hca => lt_of_le_of_lt hca ha)
      (fun b d hb hbd => hb.trans hbd)
  have := rank_lt_iff_not_rowInPrev (S * X * T) i
  rw [e1, e2, rank_lt_iff_not_rowInPrev] at this
  exact not_iff_not.mp this.symm

/-- **The selected columns of a padded inverse, through the unknown lower triangular gauges.** -/
theorem mem_iff_not_rowInPrev {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    (h : IsPaddedInverse M L C I) (hM : ∀ j c : Fin n, j < c → M j c = 0)
    {S T : Matrix (Fin n) (Fin n) K} (hS : LowerUnit S) (hT : LowerUnit T) (i : Fin n) :
    i ∈ C ↔ ¬ RowInPrev (S * L * T) i := by
  rw [← rank_lt_iff_not_rowInPrev]
  exact mem_iff_rank_ne h hM hS hT i

/-- `ColInNext X i` is `RowInPrev` of the antidiagonal transpose at the reversed index. -/
theorem colInNext_iff_rowInPrev_antiT (X : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    ColInNext X i ↔ RowInPrev (antiT X) i.rev := by
  constructor
  · rintro ⟨c, hc0, hc⟩
    refine ⟨fun x => c x.rev, fun x hx => hc0 _ ?_, fun y hy => ?_⟩
    · simpa [Fin.rev_le_iff] using hx
    · have hy' : y.rev ≤ i := Fin.rev_le_iff.mp hy
      have := hc y.rev hy'
      simp only [antiT_apply, Fin.rev_rev]
      rw [← this]
      exact Fintype.sum_equiv Fin.revPerm _ _ (fun x => by simp [mul_comm])
  · rintro ⟨c, hc0, hc⟩
    refine ⟨fun y => c y.rev, fun y hy => hc0 _ ?_, fun x hx => ?_⟩
    · simpa [Fin.le_rev_iff] using hy
    · have hx' : i.rev ≤ x.rev := by simpa [Fin.rev_le_rev] using hx
      have := hc x.rev hx'
      simp only [antiT_apply, Fin.rev_rev] at this
      rw [← this]
      exact Fintype.sum_equiv Fin.revPerm _ _ (fun y => by simp [mul_comm])

theorem rank_lt_iff_not_colInNext (X : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (neLEgt X i).rank < (neLE X i).rank ↔ ¬ ColInNext X i := by
  rw [colInNext_iff_rowInPrev_antiT, ← rank_lt_iff_not_rowInPrev, rank_neLT_antiT,
    rank_neLE_antiT]

/-- **The selected rows of a padded inverse, through the unknown lower triangular gauges.** -/
theorem mem_I_iff_not_colInNext {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    (h : IsPaddedInverse M L C I) (hM : ∀ j c : Fin n, j < c → M j c = 0)
    {S T : Matrix (Fin n) (Fin n) K} (hS : LowerUnit S) (hT : LowerUnit T) (i : Fin n) :
    i ∈ I ↔ ¬ ColInNext (S * L * T) i := by
  rw [← rank_lt_iff_not_colInNext]
  exact mem_I_iff_rank_ne h hM hS hT i

/-- **Lower triangular units do not change `ColInNext`.** -/
theorem colInNext_mul_iff {S X T : Matrix (Fin n) (Fin n) K} (hS : LowerUnit S) (hT : LowerUnit T)
    (i : Fin n) : ColInNext (S * X * T) i ↔ ColInNext X i := by
  have e1 : (neLE (S * X * T) i).rank = (neLE X i).rank :=
    rank_ne_mul hS hT (fun a => a ≤ i) (fun b => i ≤ b) (fun a c ha hca => hca.trans ha)
      (fun b d hb hbd => hb.trans hbd)
  have e2 : (neLEgt (S * X * T) i).rank = (neLEgt X i).rank :=
    rank_ne_mul hS hT (fun a => a ≤ i) (fun b => i < b) (fun a c ha hca => hca.trans ha)
      (fun b d hb hbd => lt_of_lt_of_le hb hbd)
  have := rank_lt_iff_not_colInNext (S * X * T) i
  rw [e1, e2, rank_lt_iff_not_colInNext] at this
  exact not_iff_not.mp this.symm

end SkewRestorationClock.Domino
