/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleCondensationBoards
import SkewRestorationBash.Exit.SingleBoardDD
import SkewRestorationBash.Exit.SingleFaithfulBeta

/-!
# Actual condensation: the three minor diagrams, their spans, corners, splices and areas

A positive proper block `Y` of a connected normalized board `H` (`CondData`) cuts `H` into the
completed exterior windows `U`, `W` and the three minor diagrams `P`, `Q`, `Z` of the paper.  The
diagrams are read off the increasing row and column sequences of `H` (`rowSeq`, `colSeq`) and built
as boards from selections of them.  `condensation_theorem` proves the whole statement: the six
diagrams are connected, `s_P s_Q = κ_Y s_H + f s_Z`, the spans `N_P = S + α`, `N_Q = S + β`,
`N_Z = N`, the corners `κ_P = L_- κ_Y`, `κ_Q = κ_Y L_+`, `κ_H = L_- f L_+`, the identification
`P = U ⋆ Y`, `Q = Y ⋆ W`, `Z = U ⋆ Y ⋆ W` with the corner splice of normalized boards, and the
area equalities.  `condExampleData` is a block with a row before it, two rows in it and a row after
it, so every hypothesis is met.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Hprod PeriodBand


theorem rowSeq_boardOfSel (ρ γ : ℕ → ℤ) (S T : ℕ → ℕ) (n : ℕ) (c : ℤ) hr hc hrc (k : ℕ)
    (hk : k < n + 1) : rowSeq (boardOfSel ρ γ S T n c hr hc hrc) k = ρ (S k) - c := by
  rw [rowSeq_apply _ k hk]
  change ρ (S (n - (n - k))) - c = _
  rw [show n - (n - k) = k by omega]

theorem colSeq_boardOfSel (ρ γ : ℕ → ℤ) (S T : ℕ → ℕ) (n : ℕ) (c : ℤ) hr hc hrc (k : ℕ)
    (hk : k < n + 1) : colSeq (boardOfSel ρ γ S T n c hr hc hrc) k = γ (T k) - c := by
  rw [colSeq_apply _ k hk]
  change γ (T (n - (n - k))) - c = _
  rw [show n - (n - k) = k by omega]

theorem connected_of_seq {n : ℕ} (D : BetaDiagram (n + 1))
    (h : ∀ p, 1 ≤ p → p < n + 1 → colSeq D p ≤ rowSeq D (p - 1)) : D.Connected := by
  refine ⟨by omega, fun i hi => ?_⟩
  have := h (n - i.val) (by omega) (by omega)
  rw [colSeq_apply D _ (by omega), rowSeq_apply D _ (by omega)] at this
  have e1 : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp; omega)
  have e2 : (⟨n - (n - i.val - 1), by omega⟩ : Fin (n + 1)) = ⟨i.val + 1, hi⟩ :=
    Fin.ext (by simp; omega)
  rw [e1, e2] at this
  exact this

theorem seq_of_connected {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.Connected) {p : ℕ}
    (hp : 1 ≤ p) (hpn : p < n + 1) : colSeq D p ≤ rowSeq D (p - 1) := by
  rw [colSeq_apply D _ hpn, rowSeq_apply D _ (by omega)]
  have := hD.2 ⟨n - p, by omega⟩ (by simp; omega)
  have e2 : (⟨n - (p - 1), by omega⟩ : Fin (n + 1)) = ⟨(n - p) + 1, by simp; omega⟩ :=
    Fin.ext (by simp; omega)
  rw [e2]
  exact this

theorem colSeq_zero_of_norm {n : ℕ} (D : BetaDiagram (n + 1)) (hD : IsNorm D) : colSeq D 0 = 0 := by
  rw [colSeq_apply D 0 (by omega)]
  have : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
  rw [this]
  exact hD

theorem isNorm_of_seq {n : ℕ} (D : BetaDiagram (n + 1)) (h : colSeq D 0 = 0) : IsNorm D := by
  rw [colSeq_apply D 0 (by omega)] at h
  have : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
  rw [this] at h
  exact h

theorem largestLabel_eq_seq {n : ℕ} (D : BetaDiagram (n + 1)) :
    D.largestLabel = rowSeq D n - colSeq D 0 := by
  rw [rowSeq_apply D n (by omega), colSeq_apply D 0 (by omega)]
  unfold BetaDiagram.largestLabel
  have e1 : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp)
  have e2 : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
  rw [e1, e2]

theorem area_eq_seq {n : ℕ} (D : BetaDiagram (n + 1)) :
    D.area = ∑ k ∈ Finset.range (n + 1), rowSeq D k - ∑ k ∈ Finset.range (n + 1), colSeq D k := by
  unfold BetaDiagram.area
  have h1 : ∑ i : Fin (n + 1), D.row i = ∑ k ∈ Finset.range (n + 1), rowSeq D k := by
    rw [Finset.sum_range]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rowSeq_apply D i.val i.isLt]
    simp only [Fin.revPerm_apply]
    congr 1
    ext; simp [Fin.val_rev]
  have h2 : ∑ i : Fin (n + 1), D.col i = ∑ k ∈ Finset.range (n + 1), colSeq D k := by
    rw [Finset.sum_range]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [colSeq_apply D i.val i.isLt]
    simp only [Fin.revPerm_apply]
    congr 1
    ext; simp [Fin.val_rev]
  rw [h1, h2]


section Sums

open Finset

theorem sum_skew_cols (γ : ℕ → ℤ) (u q w : ℕ) :
    ∑ k ∈ range (u + q + w + 2), γ k =
      ∑ k ∈ range (u + 1), γ k + γ (u + 1) + ∑ j ∈ range q, γ (u + 2 + j) +
        ∑ j ∈ range w, γ (u + q + 2 + j) := by
  have e1 : u + q + w + 2 = (u + 1) + (q + w + 1) := by omega
  have A : ∑ k ∈ range ((u + 1) + (q + w + 1)), γ k =
      ∑ k ∈ range (u + 1), γ k + ∑ j ∈ range (q + w + 1), γ (u + 1 + j) := sum_range_add _ _ _
  have B : ∑ j ∈ range (q + w + 1), γ (u + 1 + j) =
      ∑ j ∈ range (q + w), γ (u + 1 + (j + 1)) + γ (u + 1 + 0) :=
    sum_range_succ' (fun j => γ (u + 1 + j)) _
  have C : ∑ j ∈ range (q + w), γ (u + 1 + (j + 1)) =
      ∑ j ∈ range q, γ (u + 1 + (j + 1)) + ∑ j ∈ range w, γ (u + 1 + (q + j + 1)) :=
    sum_range_add (fun j => γ (u + 1 + (j + 1))) q w
  have e2 : ∑ j ∈ range q, γ (u + 1 + (j + 1)) = ∑ j ∈ range q, γ (u + 2 + j) :=
    sum_congr rfl (fun j _ => by congr 1; omega)
  have e3 : ∑ j ∈ range w, γ (u + 1 + (q + j + 1)) = ∑ j ∈ range w, γ (u + q + 2 + j) :=
    sum_congr rfl (fun j _ => by congr 1; omega)
  rw [e1, A, B, C, e2, e3]
  simp only [add_zero]
  ring

theorem sum_skew_cols_P (γ : ℕ → ℤ) (u q : ℕ) :
    ∑ k ∈ range (u + q + 1), γ (if k < u + 1 then k else k + 1) =
      ∑ k ∈ range (u + 1), γ k + ∑ j ∈ range q, γ (u + 2 + j) := by
  have e1 : u + q + 1 = (u + 1) + q := by omega
  rw [e1, sum_range_add]
  congr 1
  · exact sum_congr rfl (fun k hk => by rw [ite_eq_left (mem_range.mp hk)])
  · exact sum_congr rfl (fun j _ => by rw [ite_eq_right (by omega)]; congr 1; omega)

theorem sum_skew_rows (ρ : ℕ → ℤ) (u q w : ℕ) :
    ∑ k ∈ range (u + q + w + 2), ρ k =
      ∑ k ∈ range (u + q), ρ k + ρ (u + q) + ∑ j ∈ range (w + 1), ρ (u + q + 1 + j) := by
  have e1 : u + q + w + 2 = (u + q) + (w + 2) := by omega
  rw [e1, sum_range_add, sum_range_succ']
  simp only [add_zero]
  have e2 : ∀ j, ρ (u + q + (j + 1)) = ρ (u + q + 1 + j) := fun j => by congr 1; omega
  rw [sum_congr rfl (fun j _ => e2 j)]
  ring

theorem sum_Q_rows (ρ : ℕ → ℤ) (u q w : ℕ) :
    ∑ k ∈ range (q + w + 1), ρ (if k < q then k + u else k + u + 1) =
      ∑ j ∈ range q, ρ (u + j) + ∑ j ∈ range (w + 1), ρ (u + q + 1 + j) := by
  have e1 : q + w + 1 = q + (w + 1) := by omega
  rw [e1, sum_range_add]
  congr 1
  · exact sum_congr rfl (fun k hk => by rw [ite_eq_left (mem_range.mp hk)]; congr 1; omega)
  · exact sum_congr rfl (fun j _ => by rw [ite_eq_right (by omega)]; congr 1; omega)

theorem sum_Q_cols (γ : ℕ → ℤ) (u q w : ℕ) :
    ∑ k ∈ range (q + w + 1), γ (k + u + 1) =
      γ (u + 1) + ∑ j ∈ range q, γ (u + 2 + j) + ∑ j ∈ range w, γ (u + q + 2 + j) := by
  have B : ∑ k ∈ range (q + w + 1), γ (k + u + 1) =
      ∑ j ∈ range (q + w), γ (j + 1 + u + 1) + γ (0 + u + 1) :=
    sum_range_succ' (fun k => γ (k + u + 1)) _
  have C : ∑ j ∈ range (q + w), γ (j + 1 + u + 1) =
      ∑ j ∈ range q, γ (j + 1 + u + 1) + ∑ j ∈ range w, γ (q + j + 1 + u + 1) :=
    sum_range_add (fun j => γ (j + 1 + u + 1)) q w
  have e2 : ∑ j ∈ range q, γ (j + 1 + u + 1) = ∑ j ∈ range q, γ (u + 2 + j) :=
    sum_congr rfl (fun j _ => by congr 1; omega)
  have e3 : ∑ j ∈ range w, γ (q + j + 1 + u + 1) = ∑ j ∈ range w, γ (u + q + 2 + j) :=
    sum_congr rfl (fun j _ => by congr 1; omega)
  rw [B, C, e2, e3]
  have : 0 + u + 1 = u + 1 := by omega
  rw [this]
  ring

theorem sum_Z_rows (ρ : ℕ → ℤ) (u q w : ℕ) :
    ∑ k ∈ range (u + q + w + 1), ρ (if k < u + q then k else k + 1) =
      ∑ k ∈ range (u + q), ρ k + ∑ j ∈ range (w + 1), ρ (u + q + 1 + j) := by
  have e1 : u + q + w + 1 = (u + q) + (w + 1) := by omega
  rw [e1, sum_range_add]
  congr 1
  · exact sum_congr rfl (fun k hk => by rw [ite_eq_left (mem_range.mp hk)])
  · exact sum_congr rfl (fun j _ => by rw [ite_eq_right (by omega)]; congr 1; omega)

theorem sum_Z_cols (γ : ℕ → ℤ) (u q w : ℕ) :
    ∑ k ∈ range (u + q + w + 1), γ (if k < u + 1 then k else k + 1) =
      ∑ k ∈ range (u + 1), γ k + ∑ j ∈ range q, γ (u + 2 + j) +
        ∑ j ∈ range w, γ (u + q + 2 + j) := by
  have e1 : u + q + w + 1 = (u + 1) + (q + w) := by omega
  rw [e1, sum_range_add]
  have C : ∑ j ∈ range (q + w), γ (u + 1 + j + 1) =
      ∑ j ∈ range q, γ (u + 1 + j + 1) + ∑ j ∈ range w, γ (u + 1 + (q + j) + 1) :=
    sum_range_add (fun j => γ (u + 1 + j + 1)) q w
  have e2 : ∑ j ∈ range q, γ (u + 1 + j + 1) = ∑ j ∈ range q, γ (u + 2 + j) :=
    sum_congr rfl (fun j _ => by congr 1; omega)
  have e3 : ∑ j ∈ range w, γ (u + 1 + (q + j) + 1) = ∑ j ∈ range w, γ (u + q + 2 + j) :=
    sum_congr rfl (fun j _ => by congr 1; omega)
  have h1 : ∑ x ∈ range (u + 1), γ (if x < u + 1 then x else x + 1) = ∑ k ∈ range (u + 1), γ k :=
    sum_congr rfl (fun k hk => by rw [ite_eq_left (mem_range.mp hk)])
  have h2 : ∑ x ∈ range (q + w), γ (if u + 1 + x < u + 1 then u + 1 + x else u + 1 + x + 1) =
      ∑ j ∈ range (q + w), γ (u + 1 + j + 1) :=
    sum_congr rfl (fun j _ => by rw [ite_eq_right (by omega)])
  rw [h1, h2, C, e2, e3]
  ring

theorem sum_rows_prefix (ρ : ℕ → ℤ) (u q : ℕ) :
    ∑ k ∈ range (u + q), ρ k = ∑ k ∈ range u, ρ k + ∑ j ∈ range q, ρ (u + j) :=
  sum_range_add ρ u q

theorem sum_W_rows (ρ : ℕ → ℤ) (u q w : ℕ) (x : ℤ) :
    ∑ i ∈ range (w + 1), (ρ (i + (u + q + 1)) - x) =
      ∑ j ∈ range (w + 1), ρ (u + q + 1 + j) - (w + 1) * x := by
  rw [sum_sub_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul]
  push_cast
  congr 1
  exact sum_congr rfl (fun j _ => by congr 1; omega)

theorem sum_W_cols (γ : ℕ → ℤ) (u q w : ℕ) (x : ℤ) :
    ∑ i ∈ range (w + 1), (if i = 0 then (0 : ℤ) else γ (u + q + 1 + i) - x) =
      ∑ j ∈ range w, γ (u + q + 2 + j) - w * x := by
  rw [sum_range_succ']
  simp only [Nat.add_one_ne_zero, ite_false, ite_true, add_zero]
  rw [sum_sub_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul]
  congr 1
  exact sum_congr rfl (fun j _ => by congr 1; omega)

theorem sum_U_rows (ρ : ℕ → ℤ) (u : ℕ) (y : ℤ) :
    ∑ k ∈ range (u + 1), (if k < u then ρ k else y) = ∑ k ∈ range u, ρ k + y := by
  rw [sum_range_succ]
  congr 1
  · exact sum_congr rfl (fun k hk => by rw [ite_eq_left (mem_range.mp hk)])
  · simp

end Sums

/-- The data of a positive proper block of a connected normalized board `H`: the block occupies
the `q + 1` rows `x_a, ..., x_b` and the columns `y_a, ..., y_b`, with `u` rows before it and `w`
rows after it, and the terminal row `N` is the last row.  `hb1`, `hb2` are the boundary
inequalities `x_{a-1} < y_a` and `x_b < y_{b+1}`, `hS` the positivity `y_a < x_a` and `hY` the
internal connected inequalities `y_{i+1} <= x_i`. -/
structure CondData (u q w : ℕ) where
  H : BetaDiagram (u + q + w + 1 + 1)
  conn : H.Connected
  norm : IsNorm H
  hb1 : ∀ i j, i < u → u + 1 ≤ j → j < u + q + w + 2 → rowSeq H i < colSeq H j
  hb2 : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + w + 2 → rowSeq H i < colSeq H j
  hS : colSeq H (u + 1) < rowSeq H u
  hY : ∀ p, 1 ≤ p → p ≤ q → colSeq H (u + 1 + p) ≤ rowSeq H (u + p - 1)

namespace CondData

variable {u q w : ℕ} (d : CondData u q w)

theorem ρlt {a b : ℕ} (hab : a < b) (hb : b < u + q + w + 2) :
    rowSeq d.H a < rowSeq d.H b := rowSeq_lt d.H hab hb

theorem γlt {a b : ℕ} (hab : a < b) (hb : b < u + q + w + 2) :
    colSeq d.H a < colSeq d.H b := colSeq_lt d.H hab hb

theorem γρ {k : ℕ} (hk : k < u + q + w + 2) : colSeq d.H k < rowSeq d.H k :=
  colSeq_lt_rowSeq d.H hk

theorem γ0 : colSeq d.H 0 = 0 := colSeq_zero_of_norm d.H d.norm

/-- `y_{k+1} <= x_{k+1}`: connectedness of `H`. -/
theorem γle {k : ℕ} (hk : k + 1 < u + q + w + 2) : colSeq d.H (k + 1) ≤ rowSeq d.H k := by
  have := seq_of_connected d.H d.conn (p := k + 1) (by omega) hk
  simpa using this

/-- The strict form `y_{k+1} < x_{k+1}` along the block. -/
theorem γρ_block {k : ℕ} (hk1 : u + 1 ≤ k) (hk2 : k ≤ u + q) :
    colSeq d.H (k + 1) < rowSeq d.H k := by
  have h := d.hY (k - u) (by omega) (by omega)
  rw [show u + 1 + (k - u) = k + 1 by omega, show u + (k - u) - 1 = k - 1 by omega] at h
  have := d.ρlt (show k - 1 < k by omega) (by omega)
  omega


theorem ρle {a b : ℕ} (hab : a ≤ b) (hb : b < u + q + w + 2) :
    rowSeq d.H a ≤ rowSeq d.H b := by
  rcases Nat.eq_or_lt_of_le hab with h | h
  · rw [h]
  · exact (d.ρlt h hb).le

/-- A board selected from the rows and columns of `H`. -/
noncomputable def selBoard (S T : ℕ → ℕ) (n : ℕ) (c : ℤ)
    (hS : ∀ a b, a < b → b < n + 1 → S a < S b) (hT : ∀ a b, a < b → b < n + 1 → T a < T b)
    (hSb : ∀ k, k < n + 1 → S k < u + q + w + 2) (hTb : ∀ k, k < n + 1 → T k < u + q + w + 2)
    (hrc : ∀ k, k < n + 1 → colSeq d.H (T k) < rowSeq d.H (S k)) : BetaDiagram (n + 1) :=
  boardOfSel (rowSeq d.H) (colSeq d.H) S T n c
    (fun a b hab hb => d.ρlt (hS a b hab hb) (hSb b hb))
    (fun a b hab hb => d.γlt (hT a b hab hb) (hTb b hb)) hrc

theorem selBoard_row (S T : ℕ → ℕ) (n : ℕ) (c : ℤ) hS hT hSb hTb hrc (k : ℕ) (hk : k < n + 1) :
    rowSeq (d.selBoard S T n c hS hT hSb hTb hrc) k = rowSeq d.H (S k) - c :=
  rowSeq_boardOfSel _ _ _ _ _ _ _ _ _ k hk

theorem selBoard_col (S T : ℕ → ℕ) (n : ℕ) (c : ℤ) hS hT hSb hTb hrc (k : ℕ) (hk : k < n + 1) :
    colSeq (d.selBoard S T n c hS hT hSb hTb hrc) k = colSeq d.H (T k) - c :=
  colSeq_boardOfSel _ _ _ _ _ _ _ _ _ k hk

theorem selBoard_schur (S T : ℕ → ℕ) (n : ℕ) (c : ℤ) hS hT hSb hTb hrc :
    (d.selBoard S T n c hS hT hSb hTb hrc).schur = DD hh (rowSeq d.H) (colSeq d.H) S T (n + 1) :=
  boardOfSel_schur _ _ _ _ _ _ _ _ _

/-- `P`: the rows `x_1, ..., x_b` and the columns `{0, y_1, ..., y_b} \ {y_a}`. -/
noncomputable def P : BetaDiagram (u + q + 1) :=
  d.selBoard (fun k => k) (fun k => if k < u + 1 then k else k + 1) (u + q) 0
    (fun a b hab _ => hab)
    (fun a b hab hb => by split_ifs <;> omega)
    (fun k hk => by omega) (fun k hk => by split_ifs <;> omega)
    (fun k hk => by
      by_cases h : k < u + 1
      · rw [ite_eq_left h]; exact d.γρ (by omega)
      · rw [ite_eq_right h]
        exact d.γρ_block (by omega) (by omega))

/-- `Y`: the block, the rows `x_a, ..., x_b` and the columns `y_a, ..., y_b`, translated by
`y_a`. -/
noncomputable def Y : BetaDiagram (q + 1) :=
  d.selBoard (fun k => k + u) (fun k => k + u + 1) q (colSeq d.H (u + 1))
    (fun a b hab _ => by omega) (fun a b hab _ => by omega)
    (fun k hk => by omega) (fun k hk => by omega)
    (fun k hk => by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simpa using d.hS
      · have := d.γρ_block (k := k + u) (by omega) (by omega)
        rwa [show k + u + 1 = k + u + 1 from rfl] at this)

/-- `Q`: the rows `{x_a, ..., x_m, N} \ {x_b}` and the columns `y_a, ..., y_m`, translated by
`y_a`. -/
noncomputable def Q : BetaDiagram (q + w + 1) :=
  d.selBoard (fun k => if k < q then k + u else k + u + 1) (fun k => k + u + 1) (q + w)
    (colSeq d.H (u + 1))
    (fun a b hab _ => by split_ifs <;> omega) (fun a b hab _ => by omega)
    (fun k hk => by split_ifs <;> omega) (fun k hk => by omega)
    (fun k hk => by
      by_cases h : k < q
      · rw [ite_eq_left h]
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; simpa using d.hS
        · exact d.γρ_block (k := k + u) (by omega) (by omega)
      · rw [ite_eq_right h]
        exact d.γρ (by omega))

/-- `Z`: the parent without the row `x_b` and the column `y_a`. -/
noncomputable def Z : BetaDiagram (u + q + w + 1) :=
  d.selBoard (fun k => if k < u + q then k else k + 1) (fun k => if k < u + 1 then k else k + 1)
    (u + q + w) 0
    (fun a b hab _ => by split_ifs <;> omega) (fun a b hab _ => by split_ifs <;> omega)
    (fun k hk => by split_ifs <;> omega) (fun k hk => by split_ifs <;> omega)
    (fun k hk => by
      by_cases h : k < u + 1
      · rw [ite_eq_left h]
        have h1 := d.γρ (k := k) (by omega)
        have h2 : rowSeq d.H k ≤ rowSeq d.H (if k < u + q then k else k + 1) :=
          d.ρle (by split_ifs <;> omega) (by split_ifs <;> omega)
        omega
      · rw [ite_eq_right h]
        by_cases h' : k < u + q
        · rw [ite_eq_left h']
          exact d.γρ_block (by omega) (by omega)
        · rw [ite_eq_right h']
          exact d.γρ (by omega))


/-- The completed lower exterior window `U`: the rows `x_1, ..., x_{a-1}` and the seam row `y_a`,
with the columns `0, y_1, ..., y_{a-1}`. -/
noncomputable def U : BetaDiagram (u + 1) :=
  boardOfSel (fun k => if k < u then rowSeq d.H k else colSeq d.H (u + 1)) (colSeq d.H)
    (fun k => k) (fun k => k) u 0
    (fun a b hab hb => by
      by_cases h : b < u
      · simp only [ite_eq_left (show a < u by omega), ite_eq_left h]
        exact d.ρlt hab (by omega)
      · simp only [ite_eq_left (show a < u by omega), ite_eq_right h]
        exact d.hb1 a (u + 1) (by omega) le_rfl (by omega))
    (fun a b hab hb => d.γlt hab (by omega))
    (fun k hk => by
      by_cases h : k < u
      · simp only [ite_eq_left h]
        exact d.γρ (by omega)
      · simp only [ite_eq_right h]
        exact d.γlt (by omega) (by omega))

/-- The completed upper exterior window `W`: the rows `x_{b+1} - x_b, ..., N - x_b` and the columns
`0, y_{b+1} - x_b, ..., y_m - x_b`. -/
noncomputable def W : BetaDiagram (w + 1) :=
  boardOfSel (rowSeq d.H)
    (fun k => if k = 0 then rowSeq d.H (u + q) else colSeq d.H (u + q + 1 + k))
    (fun k => k + (u + q + 1)) (fun k => k) w (rowSeq d.H (u + q))
    (fun a b hab hb => d.ρlt (by omega) (by omega))
    (fun a b hab hb => by
      by_cases h : a = 0
      · simp only [h, ite_true, ite_eq_right (show b ≠ 0 by omega)]
        exact d.hb2 (u + q) (u + q + 1 + b) (by omega) (by omega) (by omega)
      · simp only [ite_eq_right h, ite_eq_right (show b ≠ 0 by omega)]
        exact d.γlt (by omega) (by omega))
    (fun k hk => by
      by_cases h : k = 0
      · simp only [h, ite_true]
        exact d.ρlt (by omega) (by omega)
      · simp only [ite_eq_right h]
        have := d.γρ (k := k + (u + q + 1)) (by omega)
        rwa [show u + q + 1 + k = k + (u + q + 1) by omega])


theorem P_row {k : ℕ} (hk : k < u + q + 1) : rowSeq d.P k = rowSeq d.H k := by
  unfold P; rw [selBoard_row _ _ _ _ _ _ _ _ _ _ k hk]; simp

theorem P_col {k : ℕ} (hk : k < u + q + 1) :
    colSeq d.P k = colSeq d.H (if k < u + 1 then k else k + 1) := by
  unfold P; rw [selBoard_col _ _ _ _ _ _ _ _ _ _ k hk]; simp

theorem Y_row {k : ℕ} (hk : k < q + 1) :
    rowSeq d.Y k = rowSeq d.H (k + u) - colSeq d.H (u + 1) := by
  unfold Y; rw [selBoard_row _ _ _ _ _ _ _ _ _ _ k hk]

theorem Y_col {k : ℕ} (hk : k < q + 1) :
    colSeq d.Y k = colSeq d.H (k + u + 1) - colSeq d.H (u + 1) := by
  unfold Y; rw [selBoard_col _ _ _ _ _ _ _ _ _ _ k hk]

theorem Q_row {k : ℕ} (hk : k < q + w + 1) :
    rowSeq d.Q k = rowSeq d.H (if k < q then k + u else k + u + 1) - colSeq d.H (u + 1) := by
  unfold Q; rw [selBoard_row _ _ _ _ _ _ _ _ _ _ k hk]

theorem Q_col {k : ℕ} (hk : k < q + w + 1) :
    colSeq d.Q k = colSeq d.H (k + u + 1) - colSeq d.H (u + 1) := by
  unfold Q; rw [selBoard_col _ _ _ _ _ _ _ _ _ _ k hk]

theorem Z_row {k : ℕ} (hk : k < u + q + w + 1) :
    rowSeq d.Z k = rowSeq d.H (if k < u + q then k else k + 1) := by
  unfold Z; rw [selBoard_row _ _ _ _ _ _ _ _ _ _ k hk]; simp

theorem Z_col {k : ℕ} (hk : k < u + q + w + 1) :
    colSeq d.Z k = colSeq d.H (if k < u + 1 then k else k + 1) := by
  unfold Z; rw [selBoard_col _ _ _ _ _ _ _ _ _ _ k hk]; simp

theorem U_row {k : ℕ} (hk : k < u + 1) :
    rowSeq d.U k = if k < u then rowSeq d.H k else colSeq d.H (u + 1) := by
  unfold U; rw [rowSeq_boardOfSel _ _ _ _ _ _ _ _ _ k hk]; simp

theorem U_col {k : ℕ} (hk : k < u + 1) : colSeq d.U k = colSeq d.H k := by
  unfold U; rw [colSeq_boardOfSel _ _ _ _ _ _ _ _ _ k hk]; simp

theorem W_row {k : ℕ} (hk : k < w + 1) :
    rowSeq d.W k = rowSeq d.H (k + (u + q + 1)) - rowSeq d.H (u + q) := by
  unfold W; rw [rowSeq_boardOfSel _ _ _ _ _ _ _ _ _ k hk]

theorem W_col {k : ℕ} (hk : k < w + 1) :
    colSeq d.W k = if k = 0 then 0 else colSeq d.H (u + q + 1 + k) - rowSeq d.H (u + q) := by
  unfold W; rw [colSeq_boardOfSel _ _ _ _ _ _ _ _ _ k hk]
  by_cases h : k = 0
  · simp [h]
  · simp [h]


theorem P_norm : IsNorm d.P := isNorm_of_seq _ (by
  rw [d.P_col (by omega), ite_eq_left (by omega)]; exact d.γ0)

theorem Y_norm : IsNorm d.Y := isNorm_of_seq _ (by
  rw [d.Y_col (by omega)]; simp)

theorem Q_norm : IsNorm d.Q := isNorm_of_seq _ (by
  rw [d.Q_col (by omega)]; simp)

theorem Z_norm : IsNorm d.Z := isNorm_of_seq _ (by
  rw [d.Z_col (by omega), ite_eq_left (by omega)]; exact d.γ0)

theorem U_norm : IsNorm d.U := isNorm_of_seq _ (by
  rw [d.U_col (by omega)]; exact d.γ0)

theorem W_norm : IsNorm d.W := isNorm_of_seq _ (by
  rw [d.W_col (by omega)]; simp)

theorem P_conn : d.P.Connected := connected_of_seq _ (fun p hp1 hp2 => by
  rw [d.P_col hp2, d.P_row (by omega)]
  by_cases h : p < u + 1
  · rw [ite_eq_left h]
    simpa [show p - 1 + 1 = p by omega] using d.γle (k := p - 1) (by omega)
  · rw [ite_eq_right h]
    have := d.hY (p - u) (by omega) (by omega)
    rwa [show u + 1 + (p - u) = p + 1 by omega, show u + (p - u) - 1 = p - 1 by omega] at this)

theorem Y_conn : d.Y.Connected := connected_of_seq _ (fun p hp1 hp2 => by
  rw [d.Y_col hp2, d.Y_row (by omega)]
  have := d.hY p hp1 (by omega)
  rw [show u + 1 + p = p + u + 1 by omega, show u + p - 1 = p - 1 + u by omega] at this
  omega)

theorem Q_conn : d.Q.Connected := connected_of_seq _ (fun p hp1 hp2 => by
  rw [d.Q_col hp2, d.Q_row (by omega)]
  by_cases h : p - 1 < q
  · rw [ite_eq_left h]
    have := d.hY p hp1 (by omega)
    rw [show u + 1 + p = p + u + 1 by omega, show u + p - 1 = p - 1 + u by omega] at this
    omega
  · rw [ite_eq_right h]
    have := d.γle (k := p + u) (by omega)
    rw [show p - 1 + u + 1 = p + u by omega]
    omega)

theorem Z_conn : d.Z.Connected := connected_of_seq _ (fun p hp1 hp2 => by
  rw [d.Z_col hp2, d.Z_row (by omega)]
  by_cases h : p < u + 1
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    simpa [show p - 1 + 1 = p by omega] using d.γle (k := p - 1) (by omega)
  · rw [ite_eq_right h]
    by_cases h' : p - 1 < u + q
    · rw [ite_eq_left h']
      have := d.hY (p - u) (by omega) (by omega)
      rwa [show u + 1 + (p - u) = p + 1 by omega, show u + (p - u) - 1 = p - 1 by omega] at this
    · rw [ite_eq_right h', show p - 1 + 1 = p by omega]
      exact d.γle (k := p) (by omega))

theorem U_conn : d.U.Connected := connected_of_seq _ (fun p hp1 hp2 => by
  rw [d.U_col hp2, d.U_row (by omega), ite_eq_left (by omega)]
  simpa [show p - 1 + 1 = p by omega] using d.γle (k := p - 1) (by omega))

theorem W_conn : d.W.Connected := connected_of_seq _ (fun p hp1 hp2 => by
  rw [d.W_col hp2, d.W_row (by omega), ite_eq_right (by omega)]
  have := d.γle (k := u + q + p) (by omega)
  rw [show p - 1 + (u + q + 1) = u + q + p by omega, show u + q + 1 + p = u + q + p + 1 by omega]
  omega)

end CondData

/-- The proper corner of a board of `n + 1` rows: the determinant of the matrix of its first `n`
rows against its last `n` columns, the `κ_B = det A_B` of the paper. -/
noncomputable def kappa {n : ℕ} (D : BetaDiagram (n + 1)) :=
  DD hh (rowSeq D) (colSeq D) (fun k => k) (fun k => k + 1) n

theorem kappa_ne_zero {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.Connected) : kappa D ≠ 0 := by
  have h := Faithful.corner_ne_zero_of_incConnected (N := n)
    (fun i : Fin (n + 1) => rowSeq D i.val) (fun i : Fin (n + 1) => colSeq D i.val)
    (fun a b hab => rowSeq_lt D hab b.isLt) (fun a b hab => colSeq_lt D hab b.isLt)
    ⟨by omega, fun p hp => by
      have := seq_of_connected D hD (p := p.val) hp p.isLt
      simpa using this⟩
  unfold kappa DD
  have e : SkewGluing.hh = CornerGluing.hh := rfl
  rw [e]
  convert h using 2
  ext i j
  simp [rawMatrix]


namespace CondData

variable {u q w : ℕ} (d : CondData u q w)

/-- `L_-`: the complete proper determinant before the block. -/
noncomputable def Lminus := DD hh (rowSeq d.H) (colSeq d.H) (fun k => k) (fun k => k + 1) u

/-- `L_+`: the complete proper determinant after the block. -/
noncomputable def Lplus :=
  DD hh (rowSeq d.H) (colSeq d.H) (fun k => k + (u + q + 1)) (fun k => k + (u + q + 2)) w

theorem kappa_U : kappa d.U = d.Lminus := by
  unfold kappa Lminus
  refine DD_shift hh _ _ _ _ _ _ _ _ u 0 (fun k hk => ?_) (fun k hk => ?_)
  · rw [d.U_row (by omega), ite_eq_left hk]; ring
  · rw [d.U_col (by omega)]; ring

theorem kappa_W : kappa d.W = d.Lplus := by
  unfold kappa Lplus
  refine DD_shift hh _ _ _ _ _ _ _ _ w (-(rowSeq d.H (u + q))) (fun k hk => ?_) (fun k hk => ?_)
  · rw [d.W_row (by omega)]; ring
  · rw [d.W_col (by omega), ite_eq_right (by omega)]
    rw [show u + q + 1 + (k + 1) = k + (u + q + 2) by omega]; ring

theorem kappa_Y :
    kappa d.Y = DD hh (rowSeq d.H) (colSeq d.H) (fun k => k + u) (fun k => k + (u + 2)) q := by
  unfold kappa
  refine DD_shift hh _ _ _ _ _ _ _ _ q (-(colSeq d.H (u + 1))) (fun k hk => ?_) (fun k hk => ?_)
  · rw [d.Y_row (by omega)]; ring
  · rw [d.Y_col (by omega), show k + 1 + u + 1 = k + (u + 2) by omega]; ring

theorem schur_Y : d.Y.schur =
    DD hh (rowSeq d.H) (colSeq d.H) (fun k => k + u) (fun k => k + (u + 1)) (q + 1) := by
  unfold Y
  rw [selBoard_schur]
  exact DD_congr _ _ _ (fun k hk => rfl) (fun k hk => by omega)

theorem hz1 : ∀ i j, i < u → u + 1 ≤ j → j < u + q + w + 2 →
    hh (rowSeq d.H i - colSeq d.H j) = 0 :=
  fun i j hi hj hj' => hh_of_neg (by have := d.hb1 i j hi hj hj'; omega)

theorem hz2 : ∀ i j, i < u + q + 1 → u + q + 2 ≤ j → j < u + q + w + 2 →
    hh (rowSeq d.H i - colSeq d.H j) = 0 :=
  fun i j hi hj hj' => hh_of_neg (by have := d.hb2 i j hi hj hj'; omega)

theorem kappa_H : kappa d.H = d.Lminus * d.Y.schur * d.Lplus := by
  rw [d.schur_Y]
  exact corner_three_blocks hh (rowSeq d.H) (colSeq d.H) u q w d.hz1 d.hz2

theorem kappa_P : kappa d.P = d.Lminus * kappa d.Y := by
  have h1 : kappa d.P = DD hh (rowSeq d.H) (colSeq d.H) (fun k => k)
      (fun k => if k < u then k + 1 else k + 2) (u + q) := by
    unfold kappa
    refine DD_shift hh _ _ _ _ _ _ _ _ (u + q) 0 (fun k hk => ?_) (fun k hk => ?_)
    · rw [d.P_row (by omega)]; ring
    · rw [d.P_col (by omega)]
      by_cases h : k < u
      · rw [ite_eq_left (show k + 1 < u + 1 by omega), ite_eq_left h]; ring
      · rw [ite_eq_right (show ¬ k + 1 < u + 1 by omega), ite_eq_right h]; ring
  rw [h1, d.kappa_Y]
  unfold Lminus
  rw [DD_split hh (rowSeq d.H) (colSeq d.H) (fun k => k) (fun k => if k < u then k + 1 else k + 2)
    u q (fun i j hi hj hj' => by
      simp only [ite_eq_right (show ¬ j < u by omega)]
      exact d.hz1 i (j + 2) hi (by omega) (by omega))]
  congr 1
  · exact DD_congr _ _ _ (fun k hk => rfl) (fun k hk => by simp [hk])
  · exact DD_congr _ _ _ (fun k hk => by omega) (fun k hk => by
      simp only [show ¬ (u + k < u) by omega, ite_false]; omega)

theorem kappa_Q : kappa d.Q = kappa d.Y * d.Lplus := by
  have h1 : kappa d.Q = DD hh (rowSeq d.H) (colSeq d.H)
      (fun k => if k < q then k + u else k + u + 1) (fun k => k + (u + 2)) (q + w) := by
    unfold kappa
    refine DD_shift hh _ _ _ _ _ _ _ _ (q + w) (-(colSeq d.H (u + 1))) (fun k hk => ?_)
      (fun k hk => ?_)
    · rw [d.Q_row (by omega)]; ring
    · rw [d.Q_col (by omega), show k + 1 + u + 1 = k + (u + 2) by omega]; ring
  rw [h1, d.kappa_Y]
  unfold Lplus
  rw [DD_split hh (rowSeq d.H) (colSeq d.H) (fun k => if k < q then k + u else k + u + 1)
    (fun k => k + (u + 2)) q w (fun i j hi hj hj' => by
    have := d.hb2 (i + u) (j + (u + 2)) (by omega) (by omega) (by omega)
    simp only [ite_eq_left hi]
    exact hh_of_neg (by omega))]
  congr 1
  · exact DD_congr _ _ _ (fun k hk => by simp [hk]) (fun k hk => rfl)
  · exact DD_congr _ _ _ (fun k hk => by
      simp only [show ¬ (q + k < q) by omega, ite_false]; omega) (fun k hk => by omega)


theorem Lminus_Lplus_ne_zero : d.Lminus * d.Lplus ≠ 0 := by
  rw [← d.kappa_U, ← d.kappa_W]
  exact mul_ne_zero (kappa_ne_zero _ d.U_conn) (kappa_ne_zero _ d.W_conn)

/-- **Desnanot--Jacobi at the block**: `s_P s_Q = κ_Y s_H + f s_Z`. -/
theorem DJ : d.P.schur * d.Q.schur = kappa d.Y * d.H.schur + d.Y.schur * d.Z.schur := by
  have h := board_condensation d.H d.hb1 d.hb2 d.Lminus_Lplus_ne_zero
  have hP : d.P.schur = DD hh (rowSeq d.H) (colSeq d.H) (fun k => k)
      (fun k => if k < u + 1 then k else k + 1) (u + q + 1) := by
    unfold P; rw [selBoard_schur]
  have hQ : d.Q.schur = DD hh (rowSeq d.H) (colSeq d.H)
      (fun k => if k < q then k + u else k + u + 1) (fun k => k + u + 1) (q + w + 1) := by
    unfold Q; rw [selBoard_schur]
  have hZ : d.Z.schur = DD hh (rowSeq d.H) (colSeq d.H) (fun k => if k < u + q then k else k + 1)
      (fun k => if k < u + 1 then k else k + 1) (u + q + w + 1) := by
    unfold Z; rw [selBoard_schur]
  rw [hP, hQ, hZ, d.schur_Y, d.kappa_Y]
  linear_combination (-1 : _) * h

theorem U_span : d.U.largestLabel = colSeq d.H (u + 1) := by
  rw [largestLabel_eq_seq, d.U_row (by omega), ite_eq_right (by omega), d.U_col (by omega), d.γ0]
  ring

theorem Y_span : d.Y.largestLabel = rowSeq d.H (u + q) - colSeq d.H (u + 1) := by
  rw [largestLabel_eq_seq, d.Y_row (by omega), d.Y_col (by omega)]
  simp only [zero_add]
  rw [show q + u = u + q by omega]; ring

theorem W_span : d.W.largestLabel = rowSeq d.H (u + q + w + 1) - rowSeq d.H (u + q) := by
  rw [largestLabel_eq_seq, d.W_row (by omega), d.W_col (by omega), ite_eq_left rfl]
  rw [show w + (u + q + 1) = u + q + w + 1 by omega]; ring

theorem H_span : d.H.largestLabel = rowSeq d.H (u + q + w + 1) := by
  rw [largestLabel_eq_seq, d.γ0]
  exact sub_zero _

theorem P_span : d.P.largestLabel = d.Y.largestLabel + d.U.largestLabel := by
  rw [largestLabel_eq_seq, d.P_row (by omega), d.P_col (by omega), ite_eq_left (by omega), d.γ0,
    d.Y_span, d.U_span]
  ring

theorem Q_span : d.Q.largestLabel = d.Y.largestLabel + d.W.largestLabel := by
  rw [largestLabel_eq_seq, d.Q_row (by omega), d.Q_col (by omega), ite_eq_right (by omega),
    d.Y_span, d.W_span]
  have h0 : colSeq d.H (0 + u + 1) = colSeq d.H (u + 1) := by rw [Nat.zero_add]
  rw [h0, show q + w + u + 1 = u + q + w + 1 by omega]
  ring

theorem Z_span : d.Z.largestLabel = d.H.largestLabel := by
  rw [largestLabel_eq_seq, d.Z_row (by omega), d.Z_col (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), d.H_span, d.γ0]
  simp


theorem U_top : d.U.row 0 = colSeq d.H (u + 1) := by
  have := rowSeq_apply d.U u (by omega)
  rw [d.U_row (by omega), ite_eq_right (by omega)] at this
  simpa using this.symm

theorem Y_top : d.Y.row 0 = rowSeq d.H (u + q) - colSeq d.H (u + 1) := by
  have := rowSeq_apply d.Y q (by omega)
  rw [d.Y_row (by omega)] at this
  simp only [Nat.sub_self] at this
  rw [show q + u = u + q by omega] at this
  simpa using this.symm

/-- `P = U ⋆ Y`: the rows and columns of `P` are those of the splice of `Y` onto `U`. -/
theorem P_splice : ∀ t, t < u + q + 1 →
    rowSeq d.P t = rowSeq (splice d.Y d.U d.Y_norm d.U_norm) t ∧
      colSeq d.P t = colSeq (splice d.Y d.U d.Y_norm d.U_norm) t := by
  intro t ht
  refine ⟨?_, ?_⟩
  · rw [rowSeq_splice d.Y d.U d.Y_norm d.U_norm t (by omega), d.P_row ht]
    by_cases h : t < u
    · rw [ite_eq_left h, d.U_row (by omega), ite_eq_left h]
    · rw [ite_eq_right h, d.U_top, d.Y_row (by omega), show t - u + u = t by omega]; ring
  · rw [colSeq_splice d.Y d.U d.Y_norm d.U_norm t (by omega), d.P_col ht]
    by_cases h : t < u + 1
    · rw [ite_eq_left h, ite_eq_left h, d.U_col h]
    · rw [ite_eq_right h, ite_eq_right h, d.U_top, d.Y_col (by omega),
        show t - u + u + 1 = t + 1 by omega]; ring

/-- `Q = Y ⋆ W`. -/
theorem Q_splice : ∀ t, t < w + q + 1 →
    rowSeq d.Q t = rowSeq (splice d.W d.Y d.W_norm d.Y_norm) t ∧
      colSeq d.Q t = colSeq (splice d.W d.Y d.W_norm d.Y_norm) t := by
  intro t ht
  refine ⟨?_, ?_⟩
  · rw [rowSeq_splice d.W d.Y d.W_norm d.Y_norm t (by omega), d.Q_row (by omega)]
    by_cases h : t < q
    · rw [ite_eq_left h, ite_eq_left h, d.Y_row (by omega)]
    · rw [ite_eq_right h, ite_eq_right h, d.Y_top, d.W_row (by omega),
        show t - q + (u + q + 1) = t + u + 1 by omega]; ring
  · rw [colSeq_splice d.W d.Y d.W_norm d.Y_norm t (by omega), d.Q_col (by omega)]
    by_cases h : t < q + 1
    · rw [ite_eq_left h, d.Y_col (by omega)]
    · rw [ite_eq_right h, d.Y_top, d.W_col (by omega), ite_eq_right (by omega),
        show u + q + 1 + (t - q) = t + u + 1 by omega]; ring

/-- `Z = (U ⋆ Y) ⋆ W`. -/
theorem Z_splice : ∀ t, t < u + q + w + 1 →
    rowSeq d.Z t = rowSeq (splice d.W (splice d.Y d.U d.Y_norm d.U_norm) d.W_norm
        (splice_norm d.Y d.U d.Y_norm d.U_norm)) t ∧
      colSeq d.Z t = colSeq (splice d.W (splice d.Y d.U d.Y_norm d.U_norm) d.W_norm
        (splice_norm d.Y d.U d.Y_norm d.U_norm)) t := by
  intro t ht
  have hP0 : (splice d.Y d.U d.Y_norm d.U_norm).row 0 = rowSeq d.H (u + q) := by
    have h1 := rowSeq_apply (splice d.Y d.U d.Y_norm d.U_norm) (q + u) (by omega)
    simp only [Nat.sub_self] at h1
    have h2 := (d.P_splice (q + u) (by omega)).1
    have h3 := d.P_row (k := q + u) (by omega)
    have h4 : rowSeq d.H (q + u) = rowSeq d.H (u + q) := congrArg (rowSeq d.H) (Nat.add_comm q u)
    exact h1.symm.trans (h2.symm.trans (h3.trans h4))
  refine ⟨?_, ?_⟩
  · rw [rowSeq_splice d.W (splice d.Y d.U d.Y_norm d.U_norm) d.W_norm
      (splice_norm d.Y d.U d.Y_norm d.U_norm) t (by omega), d.Z_row (by omega)]
    by_cases h : t < u + q
    · rw [ite_eq_left h, ite_eq_left (by omega), ← (d.P_splice t (by omega)).1, d.P_row (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega), hP0, d.W_row (by omega),
        show t - (q + u) + (u + q + 1) = t + 1 by omega]; ring
  · rw [colSeq_splice d.W (splice d.Y d.U d.Y_norm d.U_norm) d.W_norm
      (splice_norm d.Y d.U d.Y_norm d.U_norm) t (by omega), d.Z_col (by omega)]
    by_cases h : t < q + u + 1
    · rw [ite_eq_left h, ← (d.P_splice t (by omega)).2, d.P_col (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega), hP0, d.W_col (by omega),
        ite_eq_right (by omega), show u + q + 1 + (t - (q + u)) = t + 1 by omega]; ring


open Finset in
theorem area_P : d.H.area - d.P.area = d.Y.largestLabel + d.W.area := by
  rw [area_eq_seq d.H, area_eq_seq d.P, area_eq_seq d.W, d.Y_span]
  have hHr : ∑ k ∈ range (u + q + w + 1 + 1), rowSeq d.H k =
      ∑ k ∈ range (u + q), rowSeq d.H k + rowSeq d.H (u + q) +
        ∑ j ∈ range (w + 1), rowSeq d.H (u + q + 1 + j) := sum_skew_rows _ u q w
  have hHc : ∑ k ∈ range (u + q + w + 1 + 1), colSeq d.H k =
      ∑ k ∈ range (u + 1), colSeq d.H k + colSeq d.H (u + 1) +
        ∑ j ∈ range q, colSeq d.H (u + 2 + j) + ∑ j ∈ range w, colSeq d.H (u + q + 2 + j) :=
    sum_skew_cols _ u q w
  have hPr : ∑ k ∈ range (u + q + 1), rowSeq d.P k =
      ∑ k ∈ range (u + q), rowSeq d.H k + rowSeq d.H (u + q) := by
    rw [sum_range_succ]
    congr 1
    · exact sum_congr rfl (fun k hk => d.P_row (by have := mem_range.mp hk; omega))
    · exact d.P_row (by omega)
  have hPc : ∑ k ∈ range (u + q + 1), colSeq d.P k =
      ∑ k ∈ range (u + 1), colSeq d.H k + ∑ j ∈ range q, colSeq d.H (u + 2 + j) := by
    rw [← sum_skew_cols_P]
    exact sum_congr rfl (fun k hk => d.P_col (mem_range.mp hk))
  have hWr : ∑ k ∈ range (w + 1), rowSeq d.W k =
      ∑ j ∈ range (w + 1), rowSeq d.H (u + q + 1 + j) - (w + 1) * rowSeq d.H (u + q) := by
    rw [← sum_W_rows]
    exact sum_congr rfl (fun k hk => d.W_row (mem_range.mp hk))
  have hWc : ∑ k ∈ range (w + 1), colSeq d.W k =
      ∑ j ∈ range w, colSeq d.H (u + q + 2 + j) - w * rowSeq d.H (u + q) := by
    rw [← sum_W_cols]
    exact sum_congr rfl (fun k hk => d.W_col (mem_range.mp hk))
  rw [hHr, hHc, hPr, hPc, hWr, hWc]
  ring

open Finset in
theorem area_Q : d.H.area - d.Q.area = d.Y.largestLabel + d.U.area := by
  rw [area_eq_seq d.H, area_eq_seq d.Q, area_eq_seq d.U, d.Y_span]
  have hHr : ∑ k ∈ range (u + q + w + 1 + 1), rowSeq d.H k =
      ∑ k ∈ range (u + q), rowSeq d.H k + rowSeq d.H (u + q) +
        ∑ j ∈ range (w + 1), rowSeq d.H (u + q + 1 + j) := sum_skew_rows _ u q w
  have hHc : ∑ k ∈ range (u + q + w + 1 + 1), colSeq d.H k =
      ∑ k ∈ range (u + 1), colSeq d.H k + colSeq d.H (u + 1) +
        ∑ j ∈ range q, colSeq d.H (u + 2 + j) + ∑ j ∈ range w, colSeq d.H (u + q + 2 + j) :=
    sum_skew_cols _ u q w
  have hpre := sum_rows_prefix (rowSeq d.H) u q
  have hQr : ∑ k ∈ range (q + w + 1), rowSeq d.Q k =
      ∑ j ∈ range q, rowSeq d.H (u + j) + ∑ j ∈ range (w + 1), rowSeq d.H (u + q + 1 + j) -
        (q + w + 1) * colSeq d.H (u + 1) := by
    rw [sum_congr rfl (fun k hk => d.Q_row (mem_range.mp hk)), sum_sub_distrib,
      sum_Q_rows (rowSeq d.H) u q w]
    simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  have hQc : ∑ k ∈ range (q + w + 1), colSeq d.Q k =
      colSeq d.H (u + 1) + ∑ j ∈ range q, colSeq d.H (u + 2 + j) +
        ∑ j ∈ range w, colSeq d.H (u + q + 2 + j) - (q + w + 1) * colSeq d.H (u + 1) := by
    rw [sum_congr rfl (fun k hk => d.Q_col (mem_range.mp hk)), sum_sub_distrib,
      sum_Q_cols (colSeq d.H) u q w]
    simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  have hUr : ∑ k ∈ range (u + 1), rowSeq d.U k =
      ∑ k ∈ range u, rowSeq d.H k + colSeq d.H (u + 1) := by
    rw [← sum_U_rows]
    exact sum_congr rfl (fun k hk => d.U_row (mem_range.mp hk))
  have hUc : ∑ k ∈ range (u + 1), colSeq d.U k = ∑ k ∈ range (u + 1), colSeq d.H k :=
    sum_congr rfl (fun k hk => d.U_col (mem_range.mp hk))
  rw [hHr, hHc, hQr, hQc, hUr, hUc, hpre]
  ring


open Finset in
theorem area_Z : d.H.area - d.Z.area = d.Y.largestLabel := by
  rw [area_eq_seq d.H, area_eq_seq d.Z, d.Y_span]
  have hHr : ∑ k ∈ range (u + q + w + 1 + 1), rowSeq d.H k =
      ∑ k ∈ range (u + q), rowSeq d.H k + rowSeq d.H (u + q) +
        ∑ j ∈ range (w + 1), rowSeq d.H (u + q + 1 + j) := sum_skew_rows _ u q w
  have hHc : ∑ k ∈ range (u + q + w + 1 + 1), colSeq d.H k =
      ∑ k ∈ range (u + 1), colSeq d.H k + colSeq d.H (u + 1) +
        ∑ j ∈ range q, colSeq d.H (u + 2 + j) + ∑ j ∈ range w, colSeq d.H (u + q + 2 + j) :=
    sum_skew_cols _ u q w
  have hZr : ∑ k ∈ range (u + q + w + 1), rowSeq d.Z k =
      ∑ k ∈ range (u + q), rowSeq d.H k + ∑ j ∈ range (w + 1), rowSeq d.H (u + q + 1 + j) := by
    rw [← sum_Z_rows]
    exact sum_congr rfl (fun k hk => d.Z_row (mem_range.mp hk))
  have hZc : ∑ k ∈ range (u + q + w + 1), colSeq d.Z k =
      ∑ k ∈ range (u + 1), colSeq d.H k + ∑ j ∈ range q, colSeq d.H (u + 2 + j) +
        ∑ j ∈ range w, colSeq d.H (u + q + 2 + j) := by
    rw [← sum_Z_cols]
    exact sum_congr rfl (fun k hk => d.Z_col (mem_range.mp hk))
  rw [hHr, hHc, hZr, hZc]
  ring

theorem span_pos : 0 < d.Y.largestLabel := by
  rw [d.Y_span]
  have h1 := d.hS
  have h2 := d.ρle (a := u) (b := u + q) (by omega) (by omega)
  omega


/-- **Actual condensation** (`hi:condensation`).  For a positive proper block `Y` of a connected
normalized board `H`, with the completed exterior windows `U`, `W` and the three minor diagrams
`P`, `Q`, `Z` of the paper: all of them are connected; `s_P s_Q = κ_Y s_H + f s_Z` with `f = s_Y`;
the spans are `N_P = S + α`, `N_Q = S + β`, `N_Z = N` with `α = y_a`, `S = x_b - y_a` and
`β = N - x_b`; the corners are `κ_P = L_- κ_Y`, `κ_Q = κ_Y L_+`, `κ_H = L_- f L_+`, with
`L_- = κ_U` and `L_+ = κ_W`; `P = U ⋆ Y`, `Q = Y ⋆ W` and `Z = U ⋆ Y ⋆ W` as splices of
normalized boards; and `n - |P| = S + |W|`, `n - |Q| = S + |U|`, `n - |Z| = S > 0` for `n = |H|`. -/
theorem condensation_theorem (d : CondData u q w) :
    (d.P.Connected ∧ d.Q.Connected ∧ d.Z.Connected ∧ d.Y.Connected ∧ d.U.Connected ∧
      d.W.Connected) ∧
    (d.P.schur * d.Q.schur = kappa d.Y * d.H.schur + d.Y.schur * d.Z.schur) ∧
    (d.U.largestLabel = colSeq d.H (u + 1) ∧
      d.Y.largestLabel = rowSeq d.H (u + q) - colSeq d.H (u + 1) ∧
      d.W.largestLabel = d.H.largestLabel - rowSeq d.H (u + q) ∧
      d.P.largestLabel = d.Y.largestLabel + d.U.largestLabel ∧
      d.Q.largestLabel = d.Y.largestLabel + d.W.largestLabel ∧
      d.Z.largestLabel = d.H.largestLabel) ∧
    (d.Lminus = kappa d.U ∧ d.Lplus = kappa d.W ∧ kappa d.P = d.Lminus * kappa d.Y ∧
      kappa d.Q = kappa d.Y * d.Lplus ∧ kappa d.H = d.Lminus * d.Y.schur * d.Lplus) ∧
    ((∀ t, t < u + q + 1 →
        rowSeq d.P t = rowSeq (splice d.Y d.U d.Y_norm d.U_norm) t ∧
          colSeq d.P t = colSeq (splice d.Y d.U d.Y_norm d.U_norm) t) ∧
      (∀ t, t < w + q + 1 →
        rowSeq d.Q t = rowSeq (splice d.W d.Y d.W_norm d.Y_norm) t ∧
          colSeq d.Q t = colSeq (splice d.W d.Y d.W_norm d.Y_norm) t) ∧
      (∀ t, t < u + q + w + 1 →
        rowSeq d.Z t = rowSeq (splice d.W (splice d.Y d.U d.Y_norm d.U_norm) d.W_norm
            (splice_norm d.Y d.U d.Y_norm d.U_norm)) t ∧
          colSeq d.Z t = colSeq (splice d.W (splice d.Y d.U d.Y_norm d.U_norm) d.W_norm
            (splice_norm d.Y d.U d.Y_norm d.U_norm)) t)) ∧
    (d.H.area - d.P.area = d.Y.largestLabel + d.W.area ∧
      d.H.area - d.Q.area = d.Y.largestLabel + d.U.area ∧
      d.H.area - d.Z.area = d.Y.largestLabel ∧ 0 < d.Y.largestLabel) := by
  refine ⟨⟨d.P_conn, d.Q_conn, d.Z_conn, d.Y_conn, d.U_conn, d.W_conn⟩, d.DJ,
    ⟨d.U_span, d.Y_span, ?_, d.P_span, d.Q_span, d.Z_span⟩,
    ⟨d.kappa_U.symm, d.kappa_W.symm, d.kappa_P, d.kappa_Q, d.kappa_H⟩,
    ⟨d.P_splice, d.Q_splice, d.Z_splice⟩, d.area_P, d.area_Q, d.area_Z, d.span_pos⟩
  rw [d.W_span, d.H_span]


/-- The board with rows `x = (2, 5, 6, 9, 10)` and columns `y = (0, 1, 3, 4, 8)` (increasing
reading). -/
def condExampleBoard : BetaDiagram 5 where
  row := ![10, 9, 6, 5, 2]
  col := ![8, 4, 3, 1, 0]
  row_strictAnti := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  col_strictAnti := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  row_nonempty := by
    intro i
    fin_cases i <;> simp

/-- **A block datum with one row before the block, two rows in it and one after.**  The block
`Y` has rows `(6, 9)` and columns `(3, 4)`: all hypotheses of `CondData` hold, so the theorem is
not vacuous. -/
def condExampleData : CondData 1 1 1 where
  H := condExampleBoard
  conn := by
    exact ⟨by omega, by decide⟩
  norm := by
    change condExampleBoard.col (Fin.last 4) = 0
    rfl
  hb1 := by
    intro i j hi hj hj'
    have : i = 0 := by omega
    subst this
    interval_cases j <;> decide
  hb2 := by
    intro i j hi hj hj'
    interval_cases i <;> interval_cases j <;> decide
  hS := by decide
  hY := by
    intro p hp1 hp2
    have : p = 1 := by omega
    subst this
    decide

/-- The instance of the condensation theorem: `s_P s_Q = κ_Y s_H + f s_Z` for these lists. -/
theorem condExampleData_condensation :
    condExampleData.P.schur * condExampleData.Q.schur =
      kappa condExampleData.Y * condExampleData.H.schur +
        condExampleData.Y.schur * condExampleData.Z.schur :=
  (condensation_theorem condExampleData).2.1

end CondData

end Bridge
end SkewRestorationBash
