-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/MixedUpperCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/MixedUpperCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/MixedUpperCore.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.CofactorSign
import SkewRibbonRecognition.Endpoints.MixedUpperSign

/-!
# The endpoint clause of the mixed-upper sign restriction

Formalizes `shields-2026-skew-ribbon-recognition.tex`, the last sentence of `ph:mixed-upper-sign`:
at a finer with `s = v`, `t = 0` an actual mixed upper is impossible.  Here the clause is proved for
the lower copy `W` of the finer, given as a profile, from the three facts its proof combines:

* the closed recurrences of the upper compiler on `0 ≤ x ≤ w` at shift `δ = v - w`;
* the singleton count `C - R = 1` on `[0, δ)`;
* the returned low equation `A_{w,0}(W) = A_{v,δ}(W)` between two signed cofactors.

Both ports of the cofactors are read off the recurrences and the caps: in type `(d)` the row `w`
is present, so the equation makes `δ` a column; in type `(c)` the column `δ` is present, so the
equation makes `w` a row.  Equal nonzero cofactors have equal cofactor parity
(`even_of_adjugate_eq`), and the parity of the two flag indices is the parity of the window counts
`|X ∩ [w, v)| + |Y ∩ [0, δ)|`, which the recurrences make odd (`mixed_sign_d_not_corner`,
`mixed_sign_c_not_corner`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Comparison Finset Matrix MvPolynomial

/-! ### Counting the flags above a value -/

section Count

/-- The flags of `S` strictly above `w`, with `w` and the top `v = w + δ` both flags, are the
flags in the window `[w, v)`. -/
theorem card_gt_eq_win (S : Finset ℕ) {w δ : ℕ} (hδ0 : 0 < δ) (hw : w ∈ S) (hv : w + δ ∈ S)
    (hle : ∀ k ∈ S, k ≤ w + δ) : ((S.filter (w < ·)).card : ℤ) = win S w δ := by
  rw [win_eq_card]
  have e : S.filter (w < ·) = insert (w + δ) ((S ∩ Ico w (w + δ)).erase w) := by
    ext k
    simp only [mem_filter, mem_insert, mem_erase, mem_inter, mem_Ico]
    constructor
    · rintro ⟨hk, hwk⟩
      by_cases h : k = w + δ
      · exact Or.inl h
      · exact Or.inr ⟨by omega, hk, by omega, by have := hle k hk; omega⟩
    · rintro (rfl | ⟨h1, h2, h3, h4⟩)
      · exact ⟨hv, by omega⟩
      · exact ⟨h2, by omega⟩
  rw [e, card_insert_of_notMem (by simp), card_erase_of_mem (by simp [hw]; omega)]
  have : 0 < (S ∩ Ico w (w + δ)).card := card_pos.mpr ⟨w, by simp [hw]; omega⟩
  omega

/-- The flags of `S` at most `δ`, with `0` and `δ` both flags, number one more than the window
`[0, δ)`. -/
theorem card_le_eq_win (S : Finset ℕ) {δ : ℕ} (hδ : δ ∈ S) :
    ((S.filter (· ≤ δ)).card : ℤ) = win S 0 δ + 1 := by
  rw [win_eq_card]
  have e : S.filter (· ≤ δ) = insert δ (S ∩ Ico 0 (0 + δ)) := by
    ext k
    simp only [mem_filter, mem_insert, mem_inter, mem_Ico]
    constructor
    · rintro ⟨hk, hkd⟩
      by_cases h : k = δ
      · exact Or.inl h
      · exact Or.inr ⟨hk, by omega, by omega⟩
    · rintro (rfl | ⟨h1, -, h3⟩)
      · exact ⟨hδ, le_rfl⟩
      · exact ⟨h1, by omega⟩
  rw [e, card_insert_of_notMem (by simp)]
  push_cast; ring

/-- The row index of a strictly decreasing list at the value `f r` is the number of values above
it. -/
theorem index_eq_card {m : ℕ} {f : Fin m → ℤ} (hf : StrictAnti f) (hf0 : ∀ i, 0 ≤ f i) (r : Fin m) :
    (r : ℕ) = ((univ.image fun i => (f i).toNat).filter ((f r).toNat < ·)).card := by
  have hinj : Function.Injective fun i => (f i).toNat := fun i j h => by
    have := hf0 i; have := hf0 j
    exact hf.injective (by simp only at h; omega)
  rw [filter_image, card_image_of_injective _ hinj]
  have e : (univ.filter fun i => (f r).toNat < (f i).toNat) = Iio r := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Iio]
    have := hf0 i; have := hf0 r
    constructor
    · intro h; exact hf.lt_iff_gt.mp (by omega)
    · intro h; have := hf h; omega
  rw [e, Fin.card_Iio]

end Count

/-! ### Nonzero cofactors and their parity -/

section Cofactors

variable {n : ℕ} (D : BetaDiagram (n + 1))

theorem adjugate_ne_zero (hD : D.Connected) (c r : Fin (n + 1)) : adjugate (fm D) c r ≠ 0 := by
  rw [adjugate_fin_succ_eq_det_submatrix, letterBoard_submatrix]
  intro h
  have hp := congrArg SkewCoframeRigidity.Unshifted.physBack h
  simp only [map_mul, map_pow, map_neg, map_one, physBack_det_letterBoard, map_zero] at hp
  have hu : StrictAnti fun k => D.row (r.succAbove k) :=
    D.row_strictAnti.comp_strictMono (Fin.strictMono_succAbove r)
  have hv : StrictAnti fun k => D.col (c.succAbove k) :=
    D.col_strictAnti.comp_strictMono (Fin.strictMono_succAbove c)
  rcases mul_eq_zero.mp hp with h1 | h1
  · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) h1
  · exact betaBoard_det_ne_zero _ _ hu hv (deletion_feasible D hD r c) h1

end Cofactors

/-! ### The endpoint clause on the lower copy -/

section Core

variable {n : ℕ} (P : Profile n)

/-- The row values of a profile, as natural numbers. -/
noncomputable def rowsN : Finset ℕ := univ.image fun i => (P.xi i).toNat

/-- The column values of a profile, as natural numbers. -/
noncomputable def colsN : Finset ℕ := univ.image fun i => (P.zeta i).toNat

theorem mem_rowsN {k : ℕ} : k ∈ rowsN P ↔ ∃ i, P.xi i = k := by
  simp only [rowsN, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, by have := P.xi_pos i; omega⟩
  · rintro ⟨i, hi⟩; exact ⟨i, by omega⟩

theorem mem_colsN {k : ℕ} : k ∈ colsN P ↔ ∃ i, P.zeta i = k := by
  simp only [colsN, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, by have := P.zeta_nonneg i; omega⟩
  · rintro ⟨i, hi⟩; exact ⟨i, by omega⟩

theorem card_colsN : (colsN P).card = n + 1 := by
  rw [colsN, card_image_of_injective _ fun i j h => P.zeta_strictAnti.injective (by
    have := P.zeta_nonneg i; have := P.zeta_nonneg j; omega)]
  simp

/-- **Equal cofactors at present flags have even window parity.**  For flags `w`, `v = w + δ`
(rows) and `0`, `δ` (columns) of a profile of span `v`, the returned low equation
`A_{w,0} = A_{v,δ}` forces `|X ∩ [w, v)| + |Y ∩ [0, δ)|` even. -/
theorem even_win_of_keyAdj_eq {w δ : ℕ} (hδ0 : 0 < δ) (hv : P.xi 0 = (w + δ : ℕ))
    (hw : w ∈ rowsN P) (hδ : δ ∈ colsN P)
    (heq : keyAdj (betaDiagramOf P) w 0 = keyAdj (betaDiagramOf P) (w + δ : ℕ) δ) :
    Even (win (rowsN P) w δ + win (colsN P) 0 δ) := by
  obtain ⟨rw, hrw⟩ := (mem_rowsN P).1 hw
  obtain ⟨cδ, hcδ⟩ := (mem_colsN P).1 hδ
  have hc0 : (betaDiagramOf P).col (Fin.last n) = 0 := P.zeta_last
  have e1 : keyAdj (betaDiagramOf P) w 0 = adjugate (fm (betaDiagramOf P)) (Fin.last n) rw := by
    rw [← keyAdj_apply]; congr 1 <;> [exact hrw.symm; exact hc0.symm]
  have e2 : keyAdj (betaDiagramOf P) (w + δ : ℕ) δ = adjugate (fm (betaDiagramOf P)) cδ 0 := by
    rw [← keyAdj_apply]; congr 1 <;> [exact hv.symm; exact hcδ.symm]
  have hev := even_of_adjugate_eq (betaDiagramOf P) (betaDiagramOf_connected P)
    (r := rw) (c := Fin.last n) (r' := 0) (c' := cδ) (by rw [← e1, ← e2, heq])
  -- the indices as counts of flags above
  have ir := index_eq_card P.xi_strictAnti (fun i => (P.xi_pos i).le) rw
  have ic := index_eq_card P.zeta_strictAnti P.zeta_nonneg cδ
  rw [hrw] at ir; rw [hcδ] at ic
  simp only [Int.toNat_natCast] at ir ic
  change (rw : ℕ) = ((rowsN P).filter (w < ·)).card at ir
  change (cδ : ℕ) = ((colsN P).filter (δ < ·)).card at ic
  have hle : ∀ k ∈ rowsN P, k ≤ w + δ := fun k hk => by
    obtain ⟨i, hi⟩ := (mem_rowsN P).1 hk
    have := P.xi_strictAnti.antitone (Fin.zero_le i); omega
  have hvr : w + δ ∈ rowsN P := (mem_rowsN P).2 ⟨0, by rw [hv]⟩
  have hX := card_gt_eq_win (rowsN P) hδ0 hw hvr hle
  have hY := card_le_eq_win (colsN P) hδ
  have hsplit := card_filter_add_card_filter_not (s := colsN P) (fun k => δ < k)
  simp only [not_lt] at hsplit
  rw [card_colsN] at hsplit
  obtain ⟨k, hk⟩ := hev
  simp only [Fin.val_last, Fin.val_zero, add_zero] at hk
  have hk' : ((rw : ℕ) : ℤ) + n + cδ = k + k := by exact_mod_cast hk
  have hir : ((rw : ℕ) : ℤ) = (((rowsN P).filter (w < ·)).card : ℤ) := by exact_mod_cast ir
  have hic : ((cδ : ℕ) : ℤ) = (((colsN P).filter (δ < ·)).card : ℤ) := by exact_mod_cast ic
  have hs : (((colsN P).filter (δ < ·)).card : ℤ) + (((colsN P).filter (· ≤ δ)).card : ℤ) =
      n + 1 := by exact_mod_cast hsplit
  refine ⟨(k : ℤ) - cδ, ?_⟩
  linarith

/-- A keyed cofactor of a profile is nonzero exactly at a present row and a present column. -/
theorem keyAdj_ne_zero_iff {j k : ℕ} :
    keyAdj (betaDiagramOf P) j k ≠ 0 ↔ j ∈ rowsN P ∧ k ∈ colsN P := by
  constructor
  · intro h
    by_contra hn
    rw [not_and_or] at hn
    rcases hn with hj | hk
    · exact h (keyAdj_of_row _ (fun r hr => hj ((mem_rowsN P).2 ⟨r, hr⟩)) _)
    · exact h (keyAdj_of_col _ _ (fun c hc => hk ((mem_colsN P).2 ⟨c, hc⟩)))
  · rintro ⟨hj, hk⟩
    obtain ⟨r, hr⟩ := (mem_rowsN P).1 hj
    obtain ⟨c, hc⟩ := (mem_colsN P).1 hk
    have e : keyAdj (betaDiagramOf P) j k = adjugate (fm (betaDiagramOf P)) c r := by
      rw [← keyAdj_apply]; congr 1 <;> [exact hr.symm; exact hc.symm]
    rw [e]; exact adjugate_ne_zero _ (betaDiagramOf_connected P) c r

theorem zero_mem_colsN : 0 ∈ colsN P := (mem_colsN P).2 ⟨Fin.last n, P.zeta_last⟩

/-- **`ph:mixed-upper-sign` at `s = v`, `t = 0`, type `(d)`.**  The compiler recurrences of a type
`(d)` upper with contacts `a < b ≤ w`, the singleton count and the returned low equation are
incompatible. -/
theorem mixed_upper_corner_d {w δ a b : ℕ} (hδ0 : 0 < δ) (hv : P.xi 0 = (w + δ : ℕ)) (hab : a < b)
    (hX : ∀ x ≤ w, x + δ ∈ rowsN P ↔ x ∈ rowsN P)
    (hY : ∀ x ≤ w, ind (colsN P) (x + δ) = ind (colsN P) x - contacts a b x)
    (hCR : win (colsN P) 0 δ = win (rowsN P) 0 δ + 1)
    (heq : keyAdj (betaDiagramOf P) w 0 = keyAdj (betaDiagramOf P) (w + δ : ℕ) δ) : False := by
  have hvr : w + δ ∈ rowsN P := (mem_rowsN P).2 ⟨0, by rw [hv]⟩
  have hw : w ∈ rowsN P := (hX w le_rfl).1 hvr
  have hne : keyAdj (betaDiagramOf P) (w + δ : ℕ) δ ≠ 0 := by
    rw [← heq]; exact (keyAdj_ne_zero_iff P).2 ⟨hw, zero_mem_colsN P⟩
  have hδ : δ ∈ colsN P := ((keyAdj_ne_zero_iff P).1 hne).2
  exact mixed_sign_d_not_corner (rowsN P) (colsN P) δ w a b w hab le_rfl hX hY hCR
    (by simpa using hδ) (even_win_of_keyAdj_eq P hδ0 hv hw hδ heq)

/-- **`ph:mixed-upper-sign` at `s = v`, `t = 0`, type `(c)`.** -/
theorem mixed_upper_corner_c {w δ a b : ℕ} (hδ0 : 0 < δ) (hv : P.xi 0 = (w + δ : ℕ)) (hab : a < b)
    (hbw : b ≤ w)
    (hX : ∀ x ≤ w, ind (rowsN P) (x + δ) = ind (rowsN P) x + contacts a b x)
    (hY : ∀ x ≤ w, x + δ ∈ colsN P ↔ x ∈ colsN P)
    (hCR : win (colsN P) 0 δ = win (rowsN P) 0 δ + 1)
    (heq : keyAdj (betaDiagramOf P) w 0 = keyAdj (betaDiagramOf P) (w + δ : ℕ) δ) : False := by
  have hvr : w + δ ∈ rowsN P := (mem_rowsN P).2 ⟨0, by rw [hv]⟩
  have hδ : δ ∈ colsN P := by simpa using (hY 0 (Nat.zero_le _)).2 (zero_mem_colsN P)
  have hne : keyAdj (betaDiagramOf P) w 0 ≠ 0 := by
    rw [heq]; exact (keyAdj_ne_zero_iff P).2 ⟨hvr, hδ⟩
  have hw : w ∈ rowsN P := ((keyAdj_ne_zero_iff P).1 hne).1
  exact mixed_sign_c_not_corner (rowsN P) (colsN P) δ w a b 0 hab hbw (Nat.zero_le _) hX hY hCR
    hw (even_win_of_keyAdj_eq P hδ0 hv hw hδ heq)

end Core

end SkewRibbonRecognition.Endpoints
