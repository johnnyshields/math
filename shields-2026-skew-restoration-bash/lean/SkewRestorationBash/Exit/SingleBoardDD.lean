/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulPaper

/-!
# Board schur functions as minors of the raw matrix

The whole of a decreasing beta board is the determinant of the minor of `h(ρ_s - γ_t)` on the
identity selection, for the increasing sequences `ρ`, `γ` read off the reversed rows and columns.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand

/-- The increasing row sequence of a board, extended by `0`. -/
noncomputable def rowSeq {n : ℕ} (D : BetaDiagram (n + 1)) : ℕ → ℤ :=
  extList (fun i : Fin (n + 1) => D.row (Fin.rev i))

/-- The increasing column sequence of a board, extended by `0`. -/
noncomputable def colSeq {n : ℕ} (D : BetaDiagram (n + 1)) : ℕ → ℤ :=
  extList (fun i : Fin (n + 1) => D.col (Fin.rev i))

/-- The whole of a board is its full determinant on the increasing lists. -/
theorem schur_eq_DD {n : ℕ} (D : BetaDiagram (n + 1)) :
    D.schur = DD hh (rowSeq D) (colSeq D) (fun k => k) (fun k => k) (n + 1) := by
  unfold rowSeq colSeq
  rw [DD_extList]
  unfold BetaDiagram.schur BetaDiagram.matrix
  have : (Matrix.of fun i j => SkewCofactorIndependence.complete (D.row i - D.col j)) =
      (rawMatrix hh (fun i : Fin (n + 1) => D.row (Fin.rev i))
        (fun i : Fin (n + 1) => D.col (Fin.rev i))).submatrix Fin.revPerm Fin.revPerm := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.submatrix_apply, rawMatrix, Fin.revPerm_apply,
      Fin.rev_rev]
    exact Faithful.complete_eq_hh _
  rw [this, Matrix.det_submatrix_equiv_self]

theorem rowSeq_apply {n : ℕ} (D : BetaDiagram (n + 1)) (t : ℕ) (ht : t < n + 1) :
    rowSeq D t = D.row ⟨n - t, by omega⟩ := by
  unfold rowSeq extList
  rw [dif_pos ht]
  show D.row (Fin.rev ⟨t, ht⟩) = _
  congr 1
  apply Fin.ext
  simp [Fin.val_rev]

theorem colSeq_apply {n : ℕ} (D : BetaDiagram (n + 1)) (t : ℕ) (ht : t < n + 1) :
    colSeq D t = D.col ⟨n - t, by omega⟩ := by
  unfold colSeq extList
  rw [dif_pos ht]
  show D.col (Fin.rev ⟨t, ht⟩) = _
  congr 1
  apply Fin.ext
  simp [Fin.val_rev]

/-- The increasing row sequence of a splice: the lower rows of the prefix, then the shifted rows of
the head. -/
theorem rowSeq_splice {b k : ℕ} (B : BetaDiagram (b + 1)) (K : BetaDiagram (k + 1))
    (hB : IsNorm B) (hK : IsNorm K) (t : ℕ) (ht : t < b + k + 1) :
    rowSeq (splice B K hB hK) t = if t < k then rowSeq K t else K.row 0 + rowSeq B (t - k) := by
  rw [rowSeq_apply _ t ht]
  by_cases h : t < k
  · rw [if_pos h, rowSeq_apply K t (by omega)]
    change spliceRow B K _ = _
    rw [spliceRow_bot B K _ (by simp; omega)]
    congr 1
    apply Fin.ext; simp; omega
  · rw [if_neg h, rowSeq_apply B (t - k) (by omega)]
    change spliceRow B K _ = _
    rw [spliceRow_top B K _ (by simp; omega)]
    congr 2
    apply Fin.ext; simp; omega

/-- The increasing column sequence of a splice. -/
theorem colSeq_splice {b k : ℕ} (B : BetaDiagram (b + 1)) (K : BetaDiagram (k + 1))
    (hB : IsNorm B) (hK : IsNorm K) (t : ℕ) (ht : t < b + k + 1) :
    colSeq (splice B K hB hK) t =
      if t < k + 1 then colSeq K t else K.row 0 + colSeq B (t - k) := by
  rw [colSeq_apply _ t ht]
  by_cases h : t < k + 1
  · rw [if_pos h, colSeq_apply K t (by omega)]
    change spliceCol B K _ = _
    rw [spliceCol_bot B K _ (by simp; omega)]
    congr 1
    apply Fin.ext; simp; omega
  · rw [if_neg h, colSeq_apply B (t - k) (by omega)]
    change spliceCol B K _ = _
    rw [spliceCol_top B K _ (by simp; omega)]
    congr 2
    apply Fin.ext; simp; omega

/-- A minor depends on its sequences only through differences, and only on the selected values. -/
theorem DD_shift (h : ℤ → Lambda) (ρ γ ρ' γ' : ℕ → ℤ) (S T S' T' : ℕ → ℕ) (n : ℕ) (c : ℤ)
    (hρ : ∀ k < n, ρ (S k) = ρ' (S' k) + c) (hγ : ∀ k < n, γ (T k) = γ' (T' k) + c) :
    DD h ρ γ S T n = DD h ρ' γ' S' T' n := by
  unfold DD
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [rawMatrix, Matrix.of_apply]
  rw [hρ i i.isLt, hγ j j.isLt]
  congr 1; ring

/-- A selection of a board's sequences that reproduces another board's sequences up to a common
shift has the other board's whole as its determinant. -/
theorem DD_eq_schur {n m : ℕ} (H : BetaDiagram (n + 1)) (D : BetaDiagram (m + 1))
    (S T : ℕ → ℕ) (c : ℤ)
    (hρ : ∀ k < m + 1, rowSeq H (S k) = rowSeq D k + c)
    (hγ : ∀ k < m + 1, colSeq H (T k) = colSeq D k + c) :
    DD hh (rowSeq H) (colSeq H) S T (m + 1) = D.schur := by
  rw [schur_eq_DD D]
  exact DD_shift hh _ _ _ _ S T (fun k => k) (fun k => k) (m + 1) c hρ hγ

/-- Actual condensation for a board, with every minor written as a selection of its sequences. -/
theorem board_condensation {u q w : ℕ} (H : BetaDiagram (u + q + w + 1 + 1))
    (hb1 : ∀ i j, i < u → u + 1 ≤ j → j < u + q + w + 2 → rowSeq H i < colSeq H j)
    (hb2 : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + w + 2 → rowSeq H i < colSeq H j)
    (hL : DD hh (rowSeq H) (colSeq H) (fun k => k) (fun k => k + 1) u *
      DD hh (rowSeq H) (colSeq H) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) w ≠ 0) :
    H.schur * DD hh (rowSeq H) (colSeq H) (fun k => k + u) (fun k => k + (u + 2)) q =
      DD hh (rowSeq H) (colSeq H) (fun k => k) (fun k => if k < u + 1 then k else k + 1)
          (u + q + 1) *
        DD hh (rowSeq H) (colSeq H) (fun k => if k < q then k + u else k + u + 1)
          (fun k => k + u + 1) (q + w + 1) -
      DD hh (rowSeq H) (colSeq H) (fun k => k + u) (fun k => k + (u + 1)) (q + 1) *
        DD hh (rowSeq H) (colSeq H) (fun k => if k < u + q then k else k + 1)
          (fun k => if k < u + 1 then k else k + 1) (u + q + w + 1) := by
  rw [schur_eq_DD H]
  exact condensation_board hh (fun d hd => hh_of_neg hd) _ _ u q w hb1 hb2 hL

/-- The board with rows and columns `ρ(S k) - c`, `γ(T k) - c`, listed in decreasing order. -/
noncomputable def boardOfSel (ρ γ : ℕ → ℤ) (S T : ℕ → ℕ) (n : ℕ) (c : ℤ)
    (hr : ∀ a b, a < b → b < n + 1 → ρ (S a) < ρ (S b))
    (hc : ∀ a b, a < b → b < n + 1 → γ (T a) < γ (T b))
    (hrc : ∀ k, k < n + 1 → γ (T k) < ρ (S k)) : BetaDiagram (n + 1) where
  row i := ρ (S (n - i)) - c
  col i := γ (T (n - i)) - c
  row_strictAnti := fun i j hij => by
    have := hr (n - j) (n - i) (by have := Fin.lt_def.mp hij; omega) (by omega)
    show _ - c < _ - c
    omega
  col_strictAnti := fun i j hij => by
    have := hc (n - j) (n - i) (by have := Fin.lt_def.mp hij; omega) (by omega)
    show _ - c < _ - c
    omega
  row_nonempty := fun i => by
    have := hrc (n - i) (by omega)
    show _ - c < _ - c
    omega

/-- The whole of a board built from a selection is the selection's minor. -/
theorem boardOfSel_schur (ρ γ : ℕ → ℤ) (S T : ℕ → ℕ) (n : ℕ) (c : ℤ) hr hc hrc :
    (boardOfSel ρ γ S T n c hr hc hrc).schur = DD hh ρ γ S T (n + 1) := by
  rw [schur_eq_DD]
  refine DD_shift hh _ _ ρ γ _ _ S T (n + 1) (-c) (fun k hk => ?_) (fun k hk => ?_)
  · rw [rowSeq_apply _ k hk]
    show ρ (S (n - (n - k))) - c = ρ (S k) + -c
    rw [show n - (n - k) = k by omega]; ring
  · rw [colSeq_apply _ k hk]
    show γ (T (n - (n - k))) - c = γ (T k) + -c
    rw [show n - (n - k) = k by omega]; ring

theorem rowSeq_lt {n : ℕ} (D : BetaDiagram (n + 1)) {a b : ℕ} (hab : a < b) (hb : b < n + 1) :
    rowSeq D a < rowSeq D b := by
  rw [rowSeq_apply D a (by omega), rowSeq_apply D b hb]
  exact D.row_strictAnti (show (⟨n - b, by omega⟩ : Fin (n + 1)) < ⟨n - a, by omega⟩ from by
    simp only [Fin.mk_lt_mk]; omega)

theorem colSeq_lt {n : ℕ} (D : BetaDiagram (n + 1)) {a b : ℕ} (hab : a < b) (hb : b < n + 1) :
    colSeq D a < colSeq D b := by
  rw [colSeq_apply D a (by omega), colSeq_apply D b hb]
  exact D.col_strictAnti (show (⟨n - b, by omega⟩ : Fin (n + 1)) < ⟨n - a, by omega⟩ from by
    simp only [Fin.mk_lt_mk]; omega)

theorem colSeq_lt_rowSeq {n : ℕ} (D : BetaDiagram (n + 1)) {k : ℕ} (hk : k < n + 1) :
    colSeq D k < rowSeq D k := by
  rw [rowSeq_apply D k hk, colSeq_apply D k hk]
  exact D.row_nonempty _

/-- `board_condensation` for a board whose size is only propositionally `u + q + w + 2`. -/
theorem board_condensation' {u q w n : ℕ} (hn : n + 1 = u + q + w + 2) (H : BetaDiagram (n + 1))
    (hb1 : ∀ i j, i < u → u + 1 ≤ j → j < u + q + w + 2 → rowSeq H i < colSeq H j)
    (hb2 : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + w + 2 → rowSeq H i < colSeq H j)
    (hL : DD hh (rowSeq H) (colSeq H) (fun k => k) (fun k => k + 1) u *
      DD hh (rowSeq H) (colSeq H) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) w ≠ 0) :
    H.schur * DD hh (rowSeq H) (colSeq H) (fun k => k + u) (fun k => k + (u + 2)) q =
      DD hh (rowSeq H) (colSeq H) (fun k => k) (fun k => if k < u + 1 then k else k + 1)
          (u + q + 1) *
        DD hh (rowSeq H) (colSeq H) (fun k => if k < q then k + u else k + u + 1)
          (fun k => k + u + 1) (q + w + 1) -
      DD hh (rowSeq H) (colSeq H) (fun k => k + u) (fun k => k + (u + 1)) (q + 1) *
        DD hh (rowSeq H) (colSeq H) (fun k => if k < u + q then k else k + 1)
          (fun k => if k < u + 1 then k else k + 1) (u + q + w + 1) := by
  obtain rfl : n = u + q + w + 1 := by omega
  exact board_condensation H hb1 hb2 hL

end Bridge

end SkewRestorationBash
