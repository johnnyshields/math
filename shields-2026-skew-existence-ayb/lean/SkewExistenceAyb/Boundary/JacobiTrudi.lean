/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.SortedTerm
import SkewExistenceAyb.Boundary.Words
import SkewGluing.CellSchur
import SkewGluing.CellProfile

/-!
# Jacobi--Trudi as a minor on the boundary supports

Formalizes `shields-2026-skew-existence-ayb.tex`, «The two boundary inputs» (`sec:inputs`):
`s_A = det T[X_A, Y_A]`, in increasing order on both axes, where `T_{ij} = h_{i-j}` and the
words are used for their supports on `[0, N]`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words

/-- The support of the word `X_A` on `[0, N]`. -/
def boundaryX (A : Diagram) : Finset ℕ :=
  (Finset.range (span A + 1)).filter fun k => wordX A k = 1

/-- The support of the word `Y_A` on `[0, N]`. -/
def boundaryY (A : Diagram) : Finset ℕ :=
  (Finset.range (span A + 1)).filter fun k => wordY A k = 1

/-- The supports of the two words listed increasingly, with `a = rows + 1` entries each, and the
Jacobi--Trudi minor on them. -/
structure Seats (A : Diagram) where
  /-- The number of rows less one. -/
  rows : ℕ
  /-- The support of `X_A`, increasing. -/
  x : Fin (rows + 1) → ℕ
  /-- The support of `Y_A`, increasing. -/
  y : Fin (rows + 1) → ℕ
  x_mono : StrictMono x
  y_mono : StrictMono y
  image_x : Finset.univ.image x = boundaryX A
  image_y : Finset.univ.image y = boundaryY A
  x_last : x (Fin.last rows) = span A
  y_zero : y 0 = 0
  /-- All sorted differences of the whole square are positive. -/
  y_lt_x : ∀ i, y i < x i
  /-- The sorted differences of the proper square are nonnegative. -/
  y_succ_le : ∀ i : Fin rows, y i.succ ≤ x i.castSucc
  /-- The area is the sum of the sorted differences. -/
  card_add : A.card + ∑ i, y i = ∑ i, x i
  /-- `s_A = det T[X_A, Y_A]`. -/
  schur_eq : cellSchur A = jtDet x y

private theorem lt_iff_lt_card {m : ℕ} {f : Fin m → ℤ} (hf : Antitone f) (k : ℤ) (i : Fin m) :
    k < f i ↔ (i : ℕ) < (Finset.univ.filter fun j => k < f j).card := by
  constructor
  · intro h
    have : Finset.Iic i ⊆ Finset.univ.filter fun j => k < f j := fun j hj => by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h.trans_le (hf (Finset.mem_Iic.mp hj))⟩
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hc
    have : (Finset.univ.filter fun j => k < f j) ⊆ Finset.Iio i := fun j hj => by
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra hij
      exact hc (hj.2.trans_le (hf (not_lt.mp hij)))
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    omega

private theorem card_filter_sub_one {m : ℕ} {f : Fin m → ℤ} (hf : Function.Injective f) (k : ℤ) :
    ((Finset.univ.filter fun j => k - 1 < f j).card : ℤ)
      - (Finset.univ.filter fun j => k < f j).card = if ∃ j, f j = k then 1 else 0 := by
  have hsplit : (Finset.univ.filter fun j => k - 1 < f j)
      = (Finset.univ.filter fun j => k < f j) ∪ (Finset.univ.filter fun j => f j = k) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun j => k < f j)
      (Finset.univ.filter fun j => f j = k) := by
    rw [Finset.disjoint_filter]; intros; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have : (Finset.univ.filter fun j => f j = k) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hi => hf (hi.trans hj.symm), fun hi => hi ▸ hj⟩
    rw [this]; simp
  · have : (Finset.univ.filter fun j => f j = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun j _ hj => h ⟨j, hj⟩
    rw [this]; simp

section ProfileWords

variable {n : ℕ} (P : Profile n)

private theorem xi_le_zero (i : Fin (n + 1)) : P.xi i ≤ P.xi 0 :=
  P.xi_strictAnti.antitone (Fin.zero_le i)

private theorem zeta_lt_xi (i : Fin (n + 1)) : P.zeta i < P.xi i := by
  have := P.xi_sub_zeta i
  have := P.r_pos i
  omega

private theorem mem_diagRows_cells (k r : ℤ) :
    r ∈ diagRows P.cells k ↔
      ∃ i : Fin (n + 1), (i : ℤ) = r ∧ P.zeta i ≤ k ∧ k < P.xi i := by
  rw [mem_diagRows, Profile.mem_cells]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  omega

private theorem contents_cells : contents P.cells = Finset.Ico 0 (P.xi 0) := by
  ext k
  rw [mem_contents, Finset.mem_Ico]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨i, -, h1, h2⟩ := (mem_diagRows_cells P k r).mp hr
    have := P.zeta_nonneg i
    have := xi_le_zero P i
    omega
  · rintro ⟨h0, hk⟩
    have hex : ∃ i : Fin (n + 1), P.zeta i ≤ k :=
      ⟨Fin.last n, by rw [P.zeta_last]; exact h0⟩
    classical
    let i := Fin.find (fun i => P.zeta i ≤ k) hex
    have hi : P.zeta i ≤ k := Fin.find_spec (p := fun i => P.zeta i ≤ k) hex
    have hxi : k < P.xi i := by
      rcases Fin.eq_zero_or_eq_succ i with h | ⟨j, h⟩
      · rw [h]; exact hk
      · have hlt : j.castSucc < i := by rw [h]; exact Fin.castSucc_lt_succ
        have h1 : ¬ P.zeta j.castSucc ≤ k := Fin.find_min (p := fun i => P.zeta i ≤ k) hex hlt
        have h2 := P.zeta_le_xi_succ j
        rw [h]; omega
    exact ⟨(i : ℤ), (mem_diagRows_cells P k _).mpr ⟨i, rfl, hi, hxi⟩⟩

private theorem span_cells : (span P.cells : ℤ) = P.xi 0 := by
  have := P.xi_pos 0
  rw [span, contents_cells, Int.card_Ico]
  omega

private theorem minContent_cells : minContent P.cells = 0 := by
  have hpos := P.xi_pos 0
  have hne : (contents P.cells).Nonempty := by
    rw [contents_cells]; exact ⟨0, by simp [hpos]⟩
  rw [minContent, dite_eq_left hne]
  refine le_antisymm (Finset.min'_le _ _ (by rw [contents_cells]; simp [hpos])) ?_
  refine Finset.le_min' _ _ _ fun k hk => ?_
  rw [contents_cells, Finset.mem_Ico] at hk
  exact hk.1

private theorem diagEnds_cells {k : ℤ} (hk : 0 ≤ k) (hk' : k < P.xi 0) :
    diagLo P.cells k = (Finset.univ.filter fun i => k < P.zeta i).card ∧
      diagHi P.cells k = (Finset.univ.filter fun i => k < P.xi i).card - 1 := by
  set c := (Finset.univ.filter fun i => k < P.zeta i).card with hc
  set d := (Finset.univ.filter fun i => k < P.xi i).card with hd
  have hset : diagRows P.cells k = Finset.Ico (c : ℤ) d := by
    ext r
    rw [mem_diagRows_cells, Finset.mem_Ico]
    constructor
    · rintro ⟨i, rfl, h1, h2⟩
      have a := (lt_iff_lt_card P.zeta_strictAnti.antitone k i)
      have b := (lt_iff_lt_card P.xi_strictAnti.antitone k i)
      rw [← hc] at a
      rw [← hd] at b
      omega
    · rintro ⟨h1, h2⟩
      have hdle : d ≤ n + 1 := by
        rw [hd]; exact (Finset.card_filter_le _ _).trans (by simp)
      have hr : r.toNat < n + 1 := by omega
      set i : Fin (n + 1) := ⟨r.toNat, hr⟩ with hi
      have a := (lt_iff_lt_card P.zeta_strictAnti.antitone k i)
      have b := (lt_iff_lt_card P.xi_strictAnti.antitone k i)
      rw [← hc] at a
      rw [← hd] at b
      have hiv : (i : ℕ) = r.toNat := rfl
      refine ⟨i, by omega, ?_, b.mpr (by omega)⟩
      by_contra hcon
      have := a.mp (not_le.mp hcon)
      omega
  have hne : (diagRows P.cells k).Nonempty := by
    rw [← mem_contents, contents_cells, Finset.mem_Ico]
    exact ⟨hk, hk'⟩
  have hcd : (c : ℤ) < d := by
    rw [hset, Finset.nonempty_Ico] at hne; exact hne
  constructor
  · rw [diagLo_eq hne]
    refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun r hr => ?_)
    · rw [hset, Finset.mem_Ico]; omega
    · rw [hset, Finset.mem_Ico] at hr; exact hr.1
  · rw [diagHi_eq hne]
    refine le_antisymm (Finset.max'_le _ _ _ fun r hr => ?_) (Finset.le_max' _ _ ?_)
    · rw [hset, Finset.mem_Ico] at hr; omega
    · rw [hset, Finset.mem_Ico]; omega

private theorem wordY_cells {k : ℕ} (hk : k ≤ span P.cells) :
    wordY P.cells k = 1 ↔ ∃ i, P.zeta i = k := by
  have hs := span_cells P
  have hconn := P.isConnectedSkew_cells
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa [wordY_zero] using ⟨Fin.last n, P.zeta_last⟩
  rcases hk.lt_or_eq with hlt | rfl
  · rw [wordY_internal hk0 hlt, minContent_cells, zero_add, bitA,
      (diagEnds_cells P (k := (k : ℤ) - 1) (by omega) (by omega)).1,
      (diagEnds_cells P (k := (k : ℤ)) (by omega) (by omega)).1,
      card_filter_sub_one P.zeta_strictAnti.injective]
    split_ifs with h <;> simp [h]
  · rw [wordY_span hconn]
    simp only [zero_ne_one, false_iff, not_exists]
    intro i hi
    have := zeta_lt_xi P i
    have := xi_le_zero P i
    omega

private theorem wordX_cells {k : ℕ} (hk : k ≤ span P.cells) :
    wordX P.cells k = 1 ↔ ∃ i, P.xi i = k := by
  have hs := span_cells P
  have hconn := P.isConnectedSkew_cells
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [wordX_zero]
    simp only [zero_ne_one, false_iff, not_exists]
    intro i hi
    have := P.xi_pos i
    omega
  rcases hk.lt_or_eq with hlt | rfl
  · have h1 := (diagEnds_cells P (k := (k : ℤ) - 1) (by omega) (by omega)).2
    have h2 := (diagEnds_cells P (k := (k : ℤ)) (by omega) (by omega)).2
    have h3 := card_filter_sub_one P.xi_strictAnti.injective (k : ℤ)
    have hb : wordX P.cells k = if ∃ i, P.xi i = k then 1 else 0 := by
      rw [wordX_internal hk0 hlt, minContent_cells, zero_add, bitB, h1, h2, ← h3]
      ring
    rw [hb]
    split_ifs with h <;> simp [h]
  · rw [wordX_span hconn]
    exact iff_of_true rfl ⟨0, hs.symm⟩

private theorem card_cells_add :
    P.cells.card + ∑ i, (P.zeta i).toNat = ∑ i, (P.xi i).toNat := by
  have h : P.cells.card = ∑ i : Fin (n + 1), P.r i := by
    have hmap : ∀ x ∈ P.cells, x.1 ∈ Finset.univ.image fun i : Fin (n + 1) => ((i : ℕ) : ℤ) := by
      rintro ⟨a, b⟩ hx
      obtain ⟨i, hi, -⟩ := Profile.mem_cells.mp hx
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    rw [Finset.card_eq_sum_card_fiberwise (fun x hx => hmap x hx),
      Finset.sum_image (fun i _ j _ e => Fin.ext (by exact_mod_cast e))]
    exact Finset.sum_congr rfl fun i _ => P.card_cells_row i
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := P.xi_sub_zeta i
  have := P.zeta_nonneg i
  omega

end ProfileWords

/-- **`s_A = det T[X_A, Y_A]`.**  Every connected skew diagram has its two boundary supports
listed increasingly, and its skew Schur function is the minor on them. -/
theorem nonempty_seats {A : Diagram} (hA : IsConnectedSkew A) : Nonempty (Seats A) := by
  obtain ⟨n, P, v, hv⟩ := hA.exists_profile
  have hc := P.isConnectedSkew_cells
  have hspan : span A = span P.cells := by rw [hv, span_translate]
  have hs := span_cells P
  have hX : ∀ k, k ≤ span P.cells → wordX A k = wordX P.cells k := fun k hk => by
    rw [hv]; exact wordX_translate hc _ hk
  have hY : ∀ k, k ≤ span P.cells → wordY A k = wordY P.cells k := fun k hk => by
    rw [hv]; exact wordY_translate hc _ hk
  have hxpos : ∀ i, ((P.xi i).toNat : ℤ) = P.xi i := fun i => by
    have := P.xi_pos i; omega
  have hzpos : ∀ i, ((P.zeta i).toNat : ℤ) = P.zeta i := fun i => by
    have := P.zeta_nonneg i; omega
  let x : Fin (n + 1) → ℕ := fun i => (P.xi i.rev).toNat
  let y : Fin (n + 1) → ℕ := fun i => (P.zeta i.rev).toNat
  have himage : ∀ (f : Fin (n + 1) → ℤ) (w : ℕ → ℤ), (∀ i, 0 ≤ f i ∧ f i ≤ P.xi 0) →
      (∀ k, k ≤ span P.cells → (w k = 1 ↔ ∃ i, f i = k)) →
      Finset.univ.image (fun i : Fin (n + 1) => (f i.rev).toNat)
        = (Finset.range (span P.cells + 1)).filter fun k => w k = 1 := by
    intro f w hf hw
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      have := hf i.rev
      have hle : (f i.rev).toNat ≤ span P.cells := by omega
      exact ⟨by omega, (hw _ hle).mpr ⟨i.rev, by omega⟩⟩
    · rintro ⟨hk, h1⟩
      obtain ⟨i, hi⟩ := (hw k (by omega)).mp h1
      exact ⟨i.rev, by rw [Fin.rev_rev, hi]; simp⟩
  refine ⟨{ rows := n, x := x, y := y, x_mono := ?_, y_mono := ?_, image_x := ?_,
            image_y := ?_, x_last := ?_, y_zero := ?_, y_lt_x := ?_, y_succ_le := ?_,
            card_add := ?_, schur_eq := ?_ }⟩
  · intro i j hij
    have := P.xi_strictAnti (Fin.rev_lt_rev.mpr hij)
    have := P.xi_pos j.rev
    have := P.xi_pos i.rev
    simp only [x]; omega
  · intro i j hij
    have := P.zeta_strictAnti (Fin.rev_lt_rev.mpr hij)
    have := P.zeta_nonneg j.rev
    have := P.zeta_nonneg i.rev
    simp only [y]; omega
  · rw [boundaryX, hspan]
    rw [himage P.xi (wordX P.cells) (fun i => ⟨(P.xi_pos i).le, xi_le_zero P i⟩)
      fun k hk => wordX_cells P hk]
    exact Finset.filter_congr fun k hk => by
      rw [hX k (by have := Finset.mem_range.mp hk; omega)]
  · rw [boundaryY, hspan]
    rw [himage P.zeta (wordY P.cells)
      (fun i => ⟨P.zeta_nonneg i, (zeta_lt_xi P i).le.trans (xi_le_zero P i)⟩)
      fun k hk => wordY_cells P hk]
    exact Finset.filter_congr fun k hk => by
      rw [hY k (by have := Finset.mem_range.mp hk; omega)]
  · have := P.xi_pos 0
    simp only [x, Fin.rev_last, hspan]; omega
  · simp only [y, Fin.rev_zero, P.zeta_last, Int.toNat_zero]
  · intro i
    have := zeta_lt_xi P i.rev
    have := P.zeta_nonneg i.rev
    simp only [x, y]; omega
  · intro i
    have := P.zeta_le_xi_succ i.rev
    have := P.zeta_nonneg i.rev.castSucc
    simp only [x, y, Fin.rev_succ, Fin.rev_castSucc]; omega
  · have hcard : A.card = P.cells.card := by
      rw [hv, SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective v)]
    have hx : ∑ i, x i = ∑ i, (P.xi i).toNat :=
      Equiv.sum_comp Fin.revPerm fun i => (P.xi i).toNat
    have hy : ∑ i, y i = ∑ i, (P.zeta i).toNat :=
      Equiv.sum_comp Fin.revPerm fun i => (P.zeta i).toNat
    rw [hcard, hx, hy]
    exact card_cells_add P
  · have : cellSchur A = P.schur := by
      rw [cellSchur_of_isConnectedSkew hA, hv, cellProfile_translate_cells]
    rw [this, jtDet, SkewGluing.schur_eq_det_jtMatrix]
    have e : (Matrix.of fun i j : Fin (n + 1) => hh ((x i : ℤ) - y j))
        = (jtMatrix P.xi P.zeta).submatrix Fin.revPerm Fin.revPerm := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, jtMatrix, Fin.revPerm_apply, x, y,
        hxpos, hzpos]
    rw [e, Matrix.det_submatrix_equiv_self]

namespace Seats

variable {A : Diagram} (S : Seats A)

/-- The rows of the proper square: row `N` deleted. -/
def properX (i : Fin S.rows) : ℕ := S.x i.castSucc

/-- The columns of the proper square: column `0` deleted. -/
def properY (i : Fin S.rows) : ℕ := S.y i.succ

theorem properX_mono : StrictMono S.properX := S.x_mono.comp Fin.strictMono_castSucc

theorem properY_mono : StrictMono S.properY := S.y_mono.comp (Fin.strictMono_succ)

theorem properY_le (i : Fin S.rows) : S.properY i ≤ S.properX i := S.y_succ_le i

/-- The determinant of the proper square. -/
noncomputable def properDet : Lambda := jtDet S.properX S.properY

/-- **The proper square has a nonzero determinant.** -/
theorem properDet_ne_zero : S.properDet ≠ 0 :=
  jtDet_ne_zero S.properX_mono S.properY_mono S.properY_le

theorem sorted_le (i : Fin (S.rows + 1)) : S.y i ≤ S.x i := (S.y_lt_x i).le

theorem cellSchur_ne_zero (S : Seats A) : cellSchur A ≠ 0 := by
  rw [S.schur_eq]; exact jtDet_ne_zero S.x_mono S.y_mono S.sorted_le

end Seats

end SkewExistenceAyb
