-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorSplits.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorSplits.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorSplits.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.TailCompare
import SkewRibbonPeriod.Aligned.Lift.NumeratorBand

/-!
# The endpoint coframes of a numerator are windows of its two ends

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "The left
endpoint numerator retains the upper source window and the lower window of `G_1`", and likewise
"for the consecutive and right endpoint numerators".

A chain numerator is the profile obtained from the proper matrix of the parent by keeping the rows
and columns between two occurrences, minus one row and one column.  Its lower coframe agrees
modulo `z^q` with that of the occurrence at its bottom end (or of the parent, for the last
numerator), because the two share their final stretch of rows and columns and every column before
it lies above the period; its upper coframe agrees with that of the occurrence at its top end (or
of the parent, for the first numerator) because the two share their first stretch.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response Polynomial

/-- **First numerator, lower end.**  Its lower coframe is that of the first occurrence. -/
theorem first_lowC_split {q VU : ℕ} {n : ℕ} (P : Profile n) {s' e' : Fin n}
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') (hq : q ≤ VU)
    (hVU : xN P ((s' : ℕ) + 1) - zN P e' = VU) (Pr : Profile e') (G : Profile (e' - s'))
    (h1 : ∀ i : Fin (e' + 1), Pr.xi i =
      xN P (Chain.skip (s' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e'))
    (h2 : ∀ i : Fin (e' + 1), Pr.zeta i =
      zN P (Chain.skip (e' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e'))
    (hG1 : ∀ i : Fin (e' - s' + 1), G.xi i = xN P ((s' : ℕ) + 1 + i) - zN P e')
    (hG2 : ∀ i : Fin (e' - s' + 1), G.zeta i = zN P ((s' : ℕ) + i) - zN P e') :
    TruncEq q (lowC Pr) (lowC G) := by
  have hle := hb'.le
  have he := e'.2
  have elast : Chain.skip ((e' : ℕ) + 1) 0 (e' : ℕ) = e' := by
    unfold Chain.skip; split_ifs <;> omega
  refine lowC_truncEq_of_suffix (m := e' - s') Pr G (by omega) le_rfl (fun i hi => ?_) ?_
    (fun i j hj hi => by omega) ?_ (fun j hj => by omega)
  · constructor
    · rw [h1, hG1, elast]
      simp only [Fin.val_mk]
      congr 2 <;> unfold Chain.skip <;> split_ifs <;> omega
    · rw [h2, hG2, elast]
      simp only [Fin.val_mk]
      congr 2 <;> unfold Chain.skip <;> split_ifs <;> omega
  · intro i j hj hi
    have hj' : (j : ℕ) < s' := by omega
    have hi' : (s' : ℕ) ≤ i := by omega
    simp only [Function.comp_apply]
    rw [h1, h2, elast]
    simp only [Fin.val_succ, Fin.val_castSucc]
    have := xN_lt_zN_of_sep P hb'.top (a := Chain.skip ((s' : ℕ) + 1) 0 ((i : ℕ) + 1))
      (b := Chain.skip ((e' : ℕ) + 1) 0 j) (by unfold Chain.skip; split_ifs <;> omega)
      (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega)
    omega
  · intro j hj
    have hj' : (j : ℕ) < s' := by omega
    rw [h2, elast]
    simp only [Fin.val_castSucc]
    have := xN_lt_zN_of_sep P hb'.top (a := (s' : ℕ) + 1) (b := Chain.skip ((e' : ℕ) + 1) 0 j)
      (by unfold Chain.skip; split_ifs <;> omega) (by omega) (by omega)
    have e3 : Chain.skip ((e' : ℕ) + 1) 0 j = j := by unfold Chain.skip; split_ifs <;> omega
    omega


theorem xN_eq_xi {n : ℕ} (P : Profile n) {a : ℕ} (h : a < n + 1) : xN P a = P.xi ⟨a, h⟩ := by
  unfold xN; rw [dif_pos h]

theorem zN_eq_zeta {n : ℕ} (P : Profile n) {a : ℕ} (h : a < n + 1) : zN P a = P.zeta ⟨a, h⟩ := by
  unfold zN; rw [dif_pos h]

theorem zN_last {n : ℕ} (P : Profile n) : zN P n = 0 := by
  rw [zN_eq_zeta P (by omega)]; exact P.zeta_last

theorem xN_anti {n : ℕ} (P : Profile n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    xN P b ≤ xN P a := by
  rcases eq_or_lt_of_le hab with rfl | h
  · exact le_rfl
  · exact (xN_lt P h hb).le

theorem zN_anti {n : ℕ} (P : Profile n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    zN P b ≤ zN P a := by
  rcases eq_or_lt_of_le hab with rfl | h
  · exact le_rfl
  · exact (zN_lt P h hb).le

/-- **First numerator, upper end.**  Its upper coframe is that of the parent. -/
theorem first_upC_split {q : ℕ} {n : ℕ} (P : Profile n) {s' e' : Fin n}
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e')
    (hxs : (q : ℤ) + xN P ((s' : ℕ) + 1) ≤ P.xi 0) (Pr : Profile e')
    (h1 : ∀ i : Fin (e' + 1), Pr.xi i =
      xN P (Chain.skip (s' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e'))
    (h2 : ∀ i : Fin (e' + 1), Pr.zeta i =
      zN P (Chain.skip (e' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e'))
    (hq : q ≤ xN P ((s' : ℕ) + 1) - zN P e')
    (hsep : SeparatedAt (Pr.xi ∘ Fin.succ) (Pr.zeta ∘ Fin.castSucc) s') :
    TruncEq q (upC Pr) (upC P) := by
  have hle := hb'.le
  have he := e'.2
  have elast : Chain.skip ((e' : ℕ) + 1) 0 (e' : ℕ) = e' := by
    unfold Chain.skip; split_ifs <;> omega
  have hx0 : xN P 0 = P.xi 0 := xN_eq_xi P (by omega)
  have e1 : Chain.skip ((s' : ℕ) + 1) 0 0 = 0 := by
    unfold Chain.skip; split_ifs <;> omega
  refine upC_truncEq_of_prefix (m := s') Pr P (by omega) (by omega) (fun i hi => ?_) hsep hb'.top
    (fun i hi => ?_) (fun i hi => ?_)
  · have hz : zN P (i : ℕ) = P.zeta ⟨i, by omega⟩ := zN_eq_zeta P _
    have hx : xN P ((i : ℕ) + 1) = P.xi ⟨(i : ℕ) + 1, by omega⟩ := xN_eq_xi P _
    constructor
    · have e2 : Chain.skip ((e' : ℕ) + 1) 0 i = i := by unfold Chain.skip; split_ifs <;> omega
      simp only [h1, h2, elast, Fin.val_zero, e1, e2]
      rw [← hx0, ← hz]; ring
    · have e2 : Chain.skip ((s' : ℕ) + 1) 0 (i + 1) = i + 1 := by
        unfold Chain.skip; split_ifs <;> omega
      simp only [h1, elast, Fin.val_zero, e1, e2]
      rw [← hx0, ← hx]; ring
  · simp only [h1, elast, Fin.val_succ, Fin.val_zero, e1]
    rw [hx0]
    have := xN_anti P (a := (s' : ℕ) + 1) (b := Chain.skip ((s' : ℕ) + 1) 0 ((i : ℕ) + 1))
      (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega)
    omega
  · have := xN_anti P (a := (s' : ℕ) + 1) (b := (i : ℕ) + 1) (by omega) (by omega)
    rw [xN_eq_xi P (by omega)] at this
    have e3 : P.xi i.succ = P.xi ⟨(i : ℕ) + 1, by omega⟩ := rfl
    omega


/-- The first numerator is separated at the start of the first occurrence. -/
theorem first_sep {n : ℕ} (P : Profile n) {s' e' : Fin n}
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') (Pr : Profile e')
    (h1 : ∀ i : Fin (e' + 1), Pr.xi i =
      xN P (Chain.skip (s' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e'))
    (h2 : ∀ i : Fin (e' + 1), Pr.zeta i =
      zN P (Chain.skip (e' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e')) :
    SeparatedAt (Pr.xi ∘ Fin.succ) (Pr.zeta ∘ Fin.castSucc) s' := by
  have hle := hb'.le
  have he := e'.2
  have elast : Chain.skip ((e' : ℕ) + 1) 0 (e' : ℕ) = e' := by
    unfold Chain.skip; split_ifs <;> omega
  intro i j hj hi
  simp only [Function.comp_apply]
  rw [h1, h2, elast]
  simp only [Fin.val_succ, Fin.val_castSucc]
  have := xN_lt_zN_of_sep P hb'.top (a := Chain.skip ((s' : ℕ) + 1) 0 ((i : ℕ) + 1))
    (b := Chain.skip ((e' : ℕ) + 1) 0 j) (by unfold Chain.skip; split_ifs <;> omega)
    (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega)
  omega

/-- **Middle numerator, lower end.**  Its lower coframe is that of the second occurrence. -/
theorem mid_lowC_split {q VU : ℕ} {n : ℕ} (P : Profile n) {s e s' e' : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') (hlt : (e : ℕ) < s')
    (hq : q ≤ VU) (hVU' : xN P ((s' : ℕ) + 1) - zN P e' = VU) (Pr : Profile (e' - s - 1))
    (G' : Profile (e' - s'))
    (h1 : ∀ i : Fin (e' - s - 1 + 1), Pr.xi i =
      xN P (Chain.skip (s' + 1) (s + 1) i) - zN P (Chain.skip e s (e' - s - 1)))
    (h2 : ∀ i : Fin (e' - s - 1 + 1), Pr.zeta i =
      zN P (Chain.skip e s i) - zN P (Chain.skip e s (e' - s - 1)))
    (hG1 : ∀ i : Fin (e' - s' + 1), G'.xi i = xN P ((s' : ℕ) + 1 + i) - zN P e')
    (hG2 : ∀ i : Fin (e' - s' + 1), G'.zeta i = zN P ((s' : ℕ) + i) - zN P e') :
    TruncEq q (lowC Pr) (lowC G') := by
  have hle := hb.le
  have hle' := hb'.le
  have he' := e'.2
  have elast : Chain.skip (e : ℕ) s (e' - s - 1) = e' := by
    unfold Chain.skip; split_ifs <;> omega
  have hsepA : SeparatedAt (Pr.xi ∘ Fin.succ) (Pr.zeta ∘ Fin.castSucc) ((e' - s - 1) - (e' - s')) := by
    intro i j hj hi
    simp only [Function.comp_apply]
    rw [h1, h2, elast]
    simp only [Fin.val_succ, Fin.val_castSucc]
    have := xN_lt_zN_of_sep P hb'.top (a := Chain.skip ((s' : ℕ) + 1) ((s : ℕ) + 1) ((i : ℕ) + 1))
      (b := Chain.skip (e : ℕ) s j) (by unfold Chain.skip; split_ifs <;> omega)
      (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega)
    omega
  refine lowC_truncEq_of_suffix (m := e' - s') Pr G' (by omega) le_rfl (fun i hi => ?_) hsepA
    (fun i j hj hi => by omega) ?_ (fun j hj => by omega)
  · constructor
    · rw [h1, hG1, elast]
      simp only [Fin.val_mk]
      congr 2 <;> unfold Chain.skip <;> split_ifs <;> omega
    · rw [h2, hG2, elast]
      simp only [Fin.val_mk]
      congr 2 <;> unfold Chain.skip <;> split_ifs <;> omega
  · intro j hj
    rw [h2, elast]
    simp only [Fin.val_castSucc]
    have := xN_lt_zN_of_sep P hb'.top (a := (s' : ℕ) + 1) (b := Chain.skip (e : ℕ) s j)
      (by unfold Chain.skip; split_ifs <;> omega) (by omega) (by omega)
    omega

/-- **Middle numerator, upper end.**  Its upper coframe is that of the first occurrence. -/
theorem mid_upC_split {q VU : ℕ} {n : ℕ} (P : Profile n) {s e s' e' : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') (hlt : (e : ℕ) < s')
    (hq : q ≤ VU) (hVU : xN P ((s : ℕ) + 1) - zN P e = VU) (Pr : Profile (e' - s - 1))
    (G : Profile (e - s))
    (h1 : ∀ i : Fin (e' - s - 1 + 1), Pr.xi i =
      xN P (Chain.skip (s' + 1) (s + 1) i) - zN P (Chain.skip e s (e' - s - 1)))
    (h2 : ∀ i : Fin (e' - s - 1 + 1), Pr.zeta i =
      zN P (Chain.skip e s i) - zN P (Chain.skip e s (e' - s - 1)))
    (hG1 : ∀ i : Fin (e - s + 1), G.xi i = xN P ((s : ℕ) + 1 + i) - zN P e)
    (hG2 : ∀ i : Fin (e - s + 1), G.zeta i = zN P ((s : ℕ) + i) - zN P e) :
    TruncEq q (upC Pr) (upC G) := by
  have hle := hb.le
  have hle' := hb'.le
  have he' := e'.2
  have elast : Chain.skip (e : ℕ) s (e' - s - 1) = e' := by
    unfold Chain.skip; split_ifs <;> omega
  have e1 : Chain.skip ((s' : ℕ) + 1) ((s : ℕ) + 1) 0 = (s : ℕ) + 1 := by
    unfold Chain.skip; split_ifs <;> omega
  refine upC_truncEq_of_prefix (m := e - s) Pr G (by omega) le_rfl (fun i hi => ?_) ?_
    (fun i j hj hi => by omega) ?_ (fun i hi => by omega)
  · constructor
    · simp only [h1, h2, hG1, hG2, elast, Fin.val_zero, e1]
      have e2 : Chain.skip (e : ℕ) s i = (s : ℕ) + i := by unfold Chain.skip; split_ifs <;> omega
      rw [e2]; ring
    · simp only [h1, hG1, elast, Fin.val_zero, e1]
      have e2 : Chain.skip ((s' : ℕ) + 1) ((s : ℕ) + 1) (i + 1) = (s : ℕ) + 1 + (i + 1) := by
        unfold Chain.skip; split_ifs <;> omega
      rw [e2]; ring
  · intro i j hj hi
    simp only [Function.comp_apply]
    rw [h1, h2, elast]
    simp only [Fin.val_succ, Fin.val_castSucc]
    have := xN_lt_zN_of_sep P hb.bot (a := Chain.skip ((s' : ℕ) + 1) ((s : ℕ) + 1) ((i : ℕ) + 1))
      (b := Chain.skip (e : ℕ) s j) (by unfold Chain.skip; split_ifs <;> omega)
      (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega)
    omega
  · intro i hi
    simp only [h1, elast, Fin.val_succ, Fin.val_zero, e1]
    have := xN_lt_zN_of_sep P hb.bot (a := Chain.skip ((s' : ℕ) + 1) ((s : ℕ) + 1) ((i : ℕ) + 1))
      (b := e) (by omega) (by unfold Chain.skip; split_ifs <;> omega)
      (by unfold Chain.skip; split_ifs <;> omega)
    omega


/-- **Last numerator, upper end.**  Its upper coframe is that of the last occurrence. -/
theorem last_upC_split {q VU : ℕ} {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hq : q ≤ VU) (hVU : xN P ((s : ℕ) + 1) - zN P e = VU) (Pr : Profile (n - s - 1))
    (G : Profile (e - s))
    (h1 : ∀ i : Fin (n - s - 1 + 1), Pr.xi i =
      xN P (Chain.skip (n + 1) (s + 1) i) - zN P (Chain.skip e s (n - s - 1)))
    (h2 : ∀ i : Fin (n - s - 1 + 1), Pr.zeta i =
      zN P (Chain.skip e s i) - zN P (Chain.skip e s (n - s - 1)))
    (hG1 : ∀ i : Fin (e - s + 1), G.xi i = xN P ((s : ℕ) + 1 + i) - zN P e)
    (hG2 : ∀ i : Fin (e - s + 1), G.zeta i = zN P ((s : ℕ) + i) - zN P e) :
    TruncEq q (upC Pr) (upC G) := by
  have hle := hb.le
  have he := e.2
  have elast : Chain.skip (e : ℕ) s (n - s - 1) = n := by
    unfold Chain.skip; split_ifs <;> omega
  have e1 : Chain.skip (n + 1) ((s : ℕ) + 1) 0 = (s : ℕ) + 1 := by
    unfold Chain.skip; split_ifs <;> omega
  refine upC_truncEq_of_prefix (m := e - s) Pr G (by omega) le_rfl (fun i hi => ?_) ?_
    (fun i j hj hi => by omega) ?_ (fun i hi => by omega)
  · constructor
    · simp only [h1, h2, hG1, hG2, elast, Fin.val_zero, e1]
      have e2 : Chain.skip (e : ℕ) s i = (s : ℕ) + i := by unfold Chain.skip; split_ifs <;> omega
      rw [e2]; ring
    · simp only [h1, hG1, elast, Fin.val_zero, e1]
      have e2 : Chain.skip (n + 1) ((s : ℕ) + 1) (i + 1) = (s : ℕ) + 1 + (i + 1) := by
        unfold Chain.skip; split_ifs <;> omega
      rw [e2]; ring
  · intro i j hj hi
    simp only [Function.comp_apply]
    rw [h1, h2, elast]
    simp only [Fin.val_succ, Fin.val_castSucc]
    have := xN_lt_zN_of_sep P hb.bot (a := Chain.skip (n + 1) ((s : ℕ) + 1) ((i : ℕ) + 1))
      (b := Chain.skip (e : ℕ) s j) (by unfold Chain.skip; split_ifs <;> omega)
      (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega)
    omega
  · intro i hi
    simp only [h1, elast, Fin.val_succ, Fin.val_zero, e1]
    have := xN_lt_zN_of_sep P hb.bot (a := Chain.skip (n + 1) ((s : ℕ) + 1) ((i : ℕ) + 1))
      (b := e) (by omega) (by unfold Chain.skip; split_ifs <;> omega)
      (by unfold Chain.skip; split_ifs <;> omega)
    omega

/-- **Last numerator, lower end.**  Its lower coframe is that of the parent, when the top label
of the numerator exceeds that of the last occurrence by at least the period. -/
theorem last_lowC_split {q VU TU : ℕ} {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hVT : VU + q ≤ TU) (hVU : xN P ((s : ℕ) + 1) - zN P e = VU)
    (hT : xN P ((s : ℕ) + 1) - zN P n = TU) (Pr : Profile (n - s - 1))
    (h1 : ∀ i : Fin (n - s - 1 + 1), Pr.xi i =
      xN P (Chain.skip (n + 1) (s + 1) i) - zN P (Chain.skip e s (n - s - 1)))
    (h2 : ∀ i : Fin (n - s - 1 + 1), Pr.zeta i =
      zN P (Chain.skip e s i) - zN P (Chain.skip e s (n - s - 1))) :
    TruncEq q (lowC Pr) (lowC P) := by
  have hle := hb.le
  have he := e.2
  have elast : Chain.skip (e : ℕ) s (n - s - 1) = n := by
    unfold Chain.skip; split_ifs <;> omega
  have hn0 : zN P n = 0 := zN_last P
  refine lowC_truncEq_of_suffix (m := n - e - 1) Pr P (by omega) (by omega) (fun i hi => ?_) ?_
    ?_ ?_ ?_
  · constructor
    · have hx : xN P ((e : ℕ) + i + 2) = P.xi ⟨n - (n - e - 1) + i + 1, by omega⟩ := by
        rw [xN_eq_xi P (by omega)]; congr 2; omega
      simp only [h1, elast, hn0, Fin.val_mk]
      rw [← hx]
      have e2 : Chain.skip (n + 1) ((s : ℕ) + 1) (n - s - 1 - (n - e - 1) + i + 1) =
          (e : ℕ) + i + 2 := by unfold Chain.skip; split_ifs <;> omega
      rw [e2]; ring
    · have hz : zN P ((e : ℕ) + 1 + i) = P.zeta ⟨n - (n - e - 1) + i, by omega⟩ := by
        rw [zN_eq_zeta P (by omega)]; congr 2; omega
      simp only [h2, elast, hn0, Fin.val_mk]
      rw [← hz]
      have e2 : Chain.skip (e : ℕ) s (n - s - 1 - (n - e - 1) + i) = (e : ℕ) + 1 + i := by
        unfold Chain.skip; split_ifs <;> omega
      rw [e2]; ring
  · intro i j hj hi
    simp only [Function.comp_apply]
    rw [h1, h2, elast]
    simp only [Fin.val_succ, Fin.val_castSucc]
    have := xN_lt_zN_of_sep P hb.bot (a := Chain.skip (n + 1) ((s : ℕ) + 1) ((i : ℕ) + 1))
      (b := Chain.skip (e : ℕ) s j) (by unfold Chain.skip; split_ifs <;> omega)
      (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega)
    omega
  · have : n - (n - e - 1) = (e : ℕ) + 1 := by omega
    rw [this]; exact hb.bot
  · intro j hj
    rw [h2, elast]
    simp only [Fin.val_castSucc]
    have := zN_lt P (a := (s : ℕ) + (j : ℕ)) (b := e) (by
      unfold Chain.skip at *; omega) (by omega)
    have e3 : Chain.skip (e : ℕ) s j = (s : ℕ) + j := by unfold Chain.skip; split_ifs <;> omega
    rw [e3, hn0]
    omega
  · intro j hj
    have h3 := zN_anti P (a := (j : ℕ)) (b := e) (by omega) (by omega)
    have h4 : zN P (j : ℕ) = P.zeta j.castSucc := zN_eq_zeta P (by omega)
    omega

end SkewRibbonPeriod
