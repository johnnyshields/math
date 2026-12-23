/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalSpectrumFlags
import SkewRestorationBash.Exit.TerminalSpectrumBoards
import SkewRestorationBash.NativePower

/-!
# Flags of an actual cap are the nonzero columns and rows of its embedded inverse

Recognition of `a24cap:upper-recognition` in its elementary form: the embedded negative inverse of
a cap is nonzero exactly on its retained output rows and retained input columns.  The
selector computations follow `UpperRecognition.lean`, whose lemmas are private.
-/

namespace SkewRestorationBash

open Finset

section Embedded

variable {ι I C K : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype C] [Field K]

-- TODO-COPIED from `UpperRecognition.lean` (`embedded_eq`), restated with local selectors.
theorem embedded_eq' (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) :
    embeddedNegativeInverse rows cols B =
      -((Matrix.submatrix (1 : Matrix ι ι K) cols id).transpose * B *
        Matrix.submatrix (1 : Matrix ι ι K) rows id) := rfl

theorem embedded_entry (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) (c : C) (r : I) :
    embeddedNegativeInverse rows cols B (cols c) (rows r) = -B c r := by
  rw [embedded_eq']
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, id]
  congr 1
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'
      simp [cols.injective.eq_iff, hc']
    · simp
  · intro r' _ hr'
    simp [rows.injective.eq_iff, hr']
  · simp

theorem embedded_zero_of_not_out (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) {x y : ι}
    (hx : x ∉ Set.range cols) : embeddedNegativeInverse rows cols B x y = 0 := by
  rw [embedded_eq']
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, id]
  have hx' : ∀ c, ¬ cols c = x := fun c h => hx ⟨c, h⟩
  simp [hx']

theorem embedded_zero_of_not_in (rows : I ↪ ι) (cols : C ↪ ι) (B : Matrix C I K) {x y : ι}
    (hy : y ∉ Set.range rows) : embeddedNegativeInverse rows cols B x y = 0 := by
  rw [embedded_eq']
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, id]
  have hy' : ∀ r, ¬ rows r = y := fun r h => hy ⟨r, h⟩
  simp [hy']

end Embedded

open SkewCoframeRigidity.Coframe (CohField)

/-- **Recognition of the flags of an actual cap.**  The nonzero columns of the embedded negative
inverse are exactly the retained input rows, and the nonzero rows are exactly the retained
output columns. -/
theorem cap_inFlags_outFlags {n : ℕ} (B : PhysicalCoframeCap n) :
    inFlags B.negativeInverse = B.rows ∧ outFlags B.negativeInverse = B.cols := by
  classical
  constructor
  · ext y
    rw [mem_inFlags]
    constructor
    · rintro ⟨x, hx⟩
      by_contra hy
      apply hx
      refine embedded_zero_of_not_in B.rowEmbedding B.colEmbedding B.inverse ?_
      rw [PhysicalCoframeCap.range_rowEmbedding]
      exact hy
    · intro hy
      by_contra hn
      push Not at hn
      let r : ↥B.rows := ⟨y, hy⟩
      have hcol : ∀ c : ↥B.cols, B.inverse c r = 0 := by
        intro c
        have h1 := embedded_entry B.rowEmbedding B.colEmbedding B.inverse c r
        have h2 : embeddedNegativeInverse B.rowEmbedding B.colEmbedding B.inverse
            (B.colEmbedding c) y = 0 := hn (B.colEmbedding c)
        have h3 : B.rowEmbedding r = y := rfl
        rw [h3] at h1
        rw [h2] at h1
        exact neg_eq_zero.mp h1.symm
      have h := congrFun (congrFun B.raw_mul_inverse r) r
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      have : ∑ c : ↥B.cols, ((physicalRawMatrix (n + 1)).submatrix (Subtype.val : ↥B.rows →
          Fin (n + 1)) (Subtype.val : ↥B.cols → Fin (n + 1))) r c * B.inverse c r = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [hcol c, mul_zero]
      rw [this] at h
      exact zero_ne_one h
  · ext x
    rw [mem_outFlags]
    constructor
    · rintro ⟨y, hy⟩
      by_contra hx
      apply hy
      refine embedded_zero_of_not_out B.rowEmbedding B.colEmbedding B.inverse ?_
      rw [PhysicalCoframeCap.range_colEmbedding]
      exact hx
    · intro hx
      by_contra hn
      push Not at hn
      let c : ↥B.cols := ⟨x, hx⟩
      have hrow : ∀ r : ↥B.rows, B.inverse c r = 0 := by
        intro r
        have h1 := embedded_entry B.rowEmbedding B.colEmbedding B.inverse c r
        have h2 : embeddedNegativeInverse B.rowEmbedding B.colEmbedding B.inverse x
            (B.rowEmbedding r) = 0 := hn (B.rowEmbedding r)
        have h3 : B.colEmbedding c = x := rfl
        rw [h3] at h1
        rw [h2] at h1
        exact neg_eq_zero.mp h1.symm
      have h := congrFun (congrFun B.inverse_mul_raw c) c
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      have : ∑ r : ↥B.rows, B.inverse c r * ((physicalRawMatrix (n + 1)).submatrix
          (Subtype.val : ↥B.rows → Fin (n + 1)) (Subtype.val : ↥B.cols → Fin (n + 1))) r c = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hrow r, zero_mul]
      rw [this] at h
      exact zero_ne_one h

/-- A cap has equally many retained rows and columns. -/
theorem cap_card_eq {n : ℕ} (B : PhysicalCoframeCap n) : B.rows.card = B.cols.card := by
  classical
  have h1 := congrArg Matrix.trace B.raw_mul_inverse
  have h2 := congrArg Matrix.trace B.inverse_mul_raw
  rw [Matrix.trace_mul_comm] at h1
  rw [h1] at h2
  simp only [Matrix.trace_one, Fintype.card_coe] at h2
  exact_mod_cast h2

/-- **`a12terminal:spectrum` for actual boards.**  If the embedded inverse of a cap `L` differs
from that of a cap `T` by a rank-one term `a r` with `r_w = 1` supported on the inputs of `T` and
the terminal coordinate, and `w` is not an input of `T`, then `L` is `T`, a row replacement
`D_i(T)`, or an addition `A_c(T)`. -/
theorem terminal_spectrum_of_caps {n : ℕ} (T L : PhysicalCoframeCap n)
    (a r : Fin (n + 1) → CohField)
    (hL : ∀ x y, L.negativeInverse x y = T.negativeInverse x y + a x * r y)
    (hr : r (Fin.last n) = 1) (hrs : ∀ y, r y ≠ 0 → y = Fin.last n ∨ y ∈ T.rows)
    (hTlast : Fin.last n ∉ T.rows) :
    (L.rows = T.rows ∧ L.cols = T.cols) ∨
    (∃ i ∈ T.rows, L.rows = insert (Fin.last n) (T.rows.erase i) ∧ L.cols = T.cols) ∨
    (∃ c ∉ T.cols, L.rows = insert (Fin.last n) T.rows ∧ L.cols = insert c T.cols) := by
  obtain ⟨hTi, hTo⟩ := cap_inFlags_outFlags T
  obtain ⟨hLi, hLo⟩ := cap_inFlags_outFlags L
  have h := terminal_spectrum_flags T.negativeInverse L.negativeInverse a r hL hr
    (fun y hy => by rw [hTi]; exact hrs y hy) (by rw [hTi]; exact hTlast)
    (by rw [hTi, hTo]; exact cap_card_eq T) (by rw [hLi, hLo]; exact cap_card_eq L)
  rw [hTi, hTo, hLi, hLo] at h
  exact h

/-- The weak area `Σ rows − Σ cols` of a cap, in integer coordinates. -/
def capArea {n : ℕ} (B : PhysicalCoframeCap n) : ℤ :=
  (∑ i ∈ B.rows, (i.val : ℤ)) - ∑ c ∈ B.cols, (c.val : ℤ)

/-- **`a12terminal:spectrum` with its rank and area table.**  Under the hypotheses of
`terminal_spectrum_of_caps`, `L` is `T` (same rank and area), a row replacement `D_i(T)` (same
rank, area `+ w − i`), or an addition `A_c(T)` (rank `+ 1`, area `+ w − c`). -/
theorem terminal_spectrum_table {n : ℕ} (T L : PhysicalCoframeCap n)
    (a r : Fin (n + 1) → CohField)
    (hL : ∀ x y, L.negativeInverse x y = T.negativeInverse x y + a x * r y)
    (hr : r (Fin.last n) = 1) (hrs : ∀ y, r y ≠ 0 → y = Fin.last n ∨ y ∈ T.rows)
    (hTlast : Fin.last n ∉ T.rows) :
    (L.rows = T.rows ∧ L.cols = T.cols ∧ L.rows.card = T.rows.card ∧
      capArea L = capArea T) ∨
    (∃ i ∈ T.rows, L.rows = insert (Fin.last n) (T.rows.erase i) ∧ L.cols = T.cols ∧
      L.rows.card = T.rows.card ∧ capArea L = capArea T + n - i.val) ∨
    (∃ c ∉ T.cols, L.rows = insert (Fin.last n) T.rows ∧ L.cols = insert c T.cols ∧
      L.rows.card = T.rows.card + 1 ∧ capArea L = capArea T + n - c.val) := by
  rcases terminal_spectrum_of_caps T L a r hL hr hrs hTlast with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩ |
      ⟨c, hc, h1, h2⟩
  · exact Or.inl ⟨h1, h2, by rw [h1], by unfold capArea; rw [h1, h2]⟩
  · right; left
    have hn : Fin.last n ∉ T.rows.erase i := fun h => hTlast (Finset.mem_of_mem_erase h)
    refine ⟨i, hi, h1, h2, ?_, ?_⟩
    · rw [h1, Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    · have hs := Finset.sum_erase_add T.rows (fun a : Fin (n + 1) => (a.val : ℤ)) hi
      unfold capArea
      rw [h1, h2, Finset.sum_insert hn]
      simp only [Fin.val_last]
      linarith
  · right; right
    refine ⟨c, hc, h1, h2, ?_, ?_⟩
    · rw [h1, Finset.card_insert_of_notMem hTlast]
    · unfold capArea
      rw [h1, h2, Finset.sum_insert hTlast, Finset.sum_insert hc]
      simp only [Fin.val_last]
      ring

/-- The candidate count for an actual cap: through the coordinate map `Fin (n + 1) → ℕ`, a cap
with neither flag set containing `w` has exactly `w + 2` candidate terminal boards. -/
theorem cap_candidates_card {n : ℕ} (T : PhysicalCoframeCap n) (hlr : Fin.last n ∉ T.rows)
    (hlc : Fin.last n ∉ T.cols) :
    (terminalCandidates n (T.rows.map Fin.valEmbedding)
      (T.cols.map Fin.valEmbedding)).card = n + 2 := by
  have hlt : ∀ x : Fin (n + 1), x ≠ Fin.last n → x.val < n := fun x hx => by
    have := x.isLt
    have h2 : x.val ≠ n := fun h => hx (Fin.ext (by simpa using h))
    omega
  refine terminalCandidates_card ?_ ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_range.mpr (hlt x fun h => hlr (h ▸ hx))
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_range.mpr (hlt x fun h => hlc (h ▸ hx))
  · rw [Finset.card_map, Finset.card_map]
    exact cap_card_eq T

end SkewRestorationBash
