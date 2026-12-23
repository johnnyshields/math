-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/WindowMatch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/WindowMatch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/WindowMatch.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.FourSumCoherent
import SkewRibbonPeriod.Empty.LabelCoframes
import SkewRibbonPeriod.Contacts.Leading.RigidityDet

/-!
# The window match at empty marks

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:empty-exit`, case `μ = 1`): "the normalized gradient identifies the annihilator
just obtained with minus their full balanced endpoint current … The contact theorem in
`thm:contact-rigidity` makes the windows equal literally."

Let the original parent have full row labels `rowsH` (top `N`) and column labels `colsH`
(bottom `0`), with the height data of a connected diagram.  Put `s = N - m`.  The first window `E`
has rows `{m} ∪ {x ∈ rowsH : x < m}` and columns `{y ∈ colsH : y ≤ m}`; the last window `F` has rows
`{x - s : x ∈ rowsH, x ≥ s}` and columns `{0} ∪ {y - s : y ∈ colsH, y > s}`.  If both are core
`(X, Y)` with restored sets `Z_E`, `Z_F` under the standing data of the contact theorem at the
contacts `r = m`, `t = 0`, then `𝓛_s f = 0` forces `Z_E = Z_F`.

* `contact_rigidity_ex`: `thm:contact-rigidity` together with the nonvanishing, at the chosen
  generator function, of the sorted boards of finitely many prescribed feasible pairs.
* `fourSum_eq_neg_balanced`: at the contact generators, the Witt sum of the parent is minus the
  balanced current of the restricted coframes, `R_E = R|_{≤ m}` and `L_F = L(· + s)|_{≥ 0}`.
* `window_match`: the conclusion `Z_E = Z_F`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts Response HahnSeries

section Rigidity

variable {X Y ZE ZF : Finset ℤ} {m r t : ℤ}

/-- **`thm:contact-rigidity` with prescribed boards nonvanishing.** -/
theorem contact_rigidity_ex (S : StandingF X Y ZE ZF m r t)
    (hint : ∀ z ∈ ZE \ ZF ∪ ZF \ ZE, t < z ∧ z < r)
    (Ex : Finset (Finset ℤ × Finset ℤ)) (hEx : ∀ q ∈ Ex, Feas q.1 q.2) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧ (∀ q ∈ Ex, sdet hr q.1 q.2 ≠ 0) ∧
      ∀ RE LE RF LF : ℤ → HahnSeries ℤ ℝ,
        ContactData (hSeries hr) (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) r t RE LE RF LF →
        (balanced (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t LF RE = 0
          ↔ ZE = ZF) := by
  have : Nonempty Unit := ⟨()⟩
  obtain ⟨hr, hneg, hExnz, H⟩ := contact_setup_family_ex (ι := Unit) (ZE := fun _ => ZE)
    (ZF := fun _ => ZF) (fun _ => S) (fun _ => hint) Ex hEx
  refine ⟨hr, hneg, hExnz, fun RE LE RF LF c => ?_⟩
  obtain ⟨A, G, εr, εt, -, -, hs, -⟩ := H (fun _ => RE) (fun _ => LE) (fun _ => RF)
    (fun _ => LF) (fun _ => c)
  exact (hs ()).balanced_eq_zero_iff

end Rigidity

/-- Feasibility of the proper board of a diagram with the height data, its top row `N` and its
bottom column `0` deleted. -/
theorem heights_proper_feas {rows cols : Finset ℤ} {N : ℤ} (H : Heights rows cols N)
    (hN : N ∈ rows) (h0 : 0 ∈ cols) : Feas (rows.erase N) (cols.erase 0) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [card_erase_of_mem hN, card_erase_of_mem h0, H.card_eq]
  · have e1 := cnt_erase' (S := rows) N x
    have e2 := cnt_erase' (S := cols) 0 x
    have hle := H.le x
    have hp := H.pos x
    have hN1 : 1 ≤ N := (H.X_sub N hN).1
    change cnt (cols.erase 0) x ≤ cnt (rows.erase N) x
    simp only [hN, h0, true_and] at e1 e2
    by_cases hx1 : 1 ≤ x
    · by_cases hxN : x ≤ N
      · have := hp hx1 hxN
        split_ifs at e1 e2 <;> omega
      · have c1 : cnt cols x = 0 := by
          unfold cnt; rw [card_eq_zero, filter_eq_empty_iff]
          intro y hy; have := (H.Y_sub y hy).2; omega
        split_ifs at e1 e2 <;> omega
    · split_ifs at e1 e2 <;> omega

section Match

/-- The rows of the first window. -/
def rowsE (rowsH : Finset ℤ) (m : ℤ) : Finset ℤ := insert m (rowsH.filter (· < m))

/-- The columns of the first window. -/
def colsE (colsH : Finset ℤ) (m : ℤ) : Finset ℤ := colsH.filter (· ≤ m)

/-- The rows of the last window. -/
def rowsF (rowsH : Finset ℤ) (s : ℤ) : Finset ℤ := (rowsH.filter (s ≤ ·)).image (· - s)

/-- The columns of the last window. -/
def colsF (colsH : Finset ℤ) (s : ℤ) : Finset ℤ :=
  insert 0 ((colsH.filter (s < ·)).image (· - s))

theorem hSeries_neg {hr : ℤ → ℝ} (hneg : ∀ k < 0, hr k = 0) {k : ℤ} (hk : k < 0) :
    hSeries hr k = 0 := by
  simp [hSeries, hk.ne, hneg k hk]

theorem insert_image_desc {S : Finset ℤ} {a : ℤ} (ha : a ∈ S) {n : ℕ}
    (h : (S.erase a).card = n) : insert a (univ.image (desc (S.erase a) h)) = S := by
  rw [image_desc, insert_erase ha]

/-- The restricted right coframe. -/
noncomputable def restR (R : ℤ → HahnSeries ℤ ℝ) (m : ℤ) : ℤ → HahnSeries ℤ ℝ :=
  fun y => if y ≤ m then R y else 0

/-- The shifted restricted left coframe. -/
noncomputable def restL (L : ℤ → HahnSeries ℤ ℝ) (s : ℤ) : ℤ → HahnSeries ℤ ℝ :=
  fun x => if 0 ≤ x then L (x + s) else 0

variable {rowsH colsH : Finset ℤ} {N : ℤ} {s : ℕ} (hr : ℤ → ℝ) (hneg : ∀ k < 0, hr k = 0)
  (hN : N ∈ rowsH) (h0 : 0 ∈ colsH) (hrowsH : ∀ x ∈ rowsH, x ≤ N)
  (hcolsH : ∀ y ∈ colsH, 0 ≤ y) (hs : 1 ≤ s) (hsN : (s : ℤ) < N)
  (hc : (colsH.erase 0).card = (rowsH.erase N).card)

/-- The parent's right coframe on labels. -/
noncomputable abbrev Rh (hc : (colsH.erase 0).card = (rowsH.erase N).card) :
    ℤ → HahnSeries ℤ ℝ :=
  coframeR (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) (hSeries hr)

/-- The parent's left coframe on labels. -/
noncomputable abbrev Lh (hc : (colsH.erase 0).card = (rowsH.erase N).card) :
    ℤ → HahnSeries ℤ ℝ :=
  coframeL (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N (hSeries hr)

omit hN in
theorem I_facts : Function.Injective (desc (rowsH.erase N) rfl) ∧
    ∀ i, desc (rowsH.erase N) rfl i ≠ N :=
  ⟨desc_injective rfl, fun i => (mem_erase.mp (desc_mem rfl i)).1⟩

theorem C_facts : Function.Injective (desc (colsH.erase 0) hc) ∧
    ∀ j, desc (colsH.erase 0) hc j ≠ 0 :=
  ⟨desc_injective hc, fun j => (mem_erase.mp (desc_mem hc j)).1⟩

include hneg h0 in
/-- The right window equations. -/
theorem restR_row (hdet : (lMat (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc)
      (hSeries hr)).det ≠ 0) {i : ℤ} (hi : i ∈ rowsE rowsH (N - s)) (him : i ≠ N - s) :
    rightImage (hSeries hr) (colsE colsH (N - s)) (restR (Rh hr hc) (N - s)) i = 0 := by
  classical
  rw [rowsE, mem_insert, mem_filter] at hi
  obtain ⟨hiH, hilt⟩ := hi.resolve_left him
  have hie : i ∈ rowsH.erase N := mem_erase.mpr ⟨by omega, hiH⟩
  obtain ⟨k, rfl⟩ := exists_desc_eq (rfl : (rowsH.erase N).card = _) hie
  have key := coframeR_row (hSeries hr) (C_facts hc).1 (C_facts hc).2 hdet k
  rw [insert_image_desc h0] at key
  rw [← key]
  unfold rightImage colsE
  rw [← sum_filter_add_sum_filter_not colsH (· ≤ N - s)]
  rw [sum_eq_zero (s := colsH.filter fun y => ¬ y ≤ N - s), add_zero]
  · refine sum_congr rfl fun y hy => ?_
    rw [mem_filter] at hy
    simp [restR, hy.2]
  · intro y hy
    rw [mem_filter] at hy
    rw [hSeries_neg hneg (by omega), zero_mul]

include hneg hN hs in
/-- The left window equations. -/
theorem restL_col (hdet : (lMat (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc)
      (hSeries hr)).det ≠ 0) {j : ℤ} (hj : j ∈ colsF colsH s) (hj0 : j ≠ 0) :
    leftImage (hSeries hr) (rowsF rowsH s) (restL (Lh hr hc) s) j = 0 := by
  classical
  rw [colsF, mem_insert] at hj
  obtain ⟨c, hc', rfl⟩ := mem_image.mp (hj.resolve_left hj0)
  rw [mem_filter] at hc'
  have hce : c ∈ colsH.erase 0 := mem_erase.mpr ⟨by omega, hc'.1⟩
  obtain ⟨k, rfl⟩ := exists_desc_eq hc hce
  have key := coframeL_col (hSeries hr) (I_facts (rowsH := rowsH) (N := N)).1
    (I_facts (rowsH := rowsH) (N := N)).2 hdet k
  rw [insert_image_desc hN] at key
  rw [← key]
  unfold leftImage rowsF
  rw [sum_image (fun a _ b _ e => by simpa using e)]
  rw [← sum_filter_add_sum_filter_not rowsH ((s : ℤ) ≤ ·)]
  rw [sum_eq_zero (s := rowsH.filter fun x => ¬ (s : ℤ) ≤ x), add_zero]
  · refine sum_congr rfl fun x hx => ?_
    rw [mem_filter] at hx
    simp only [restL, if_pos (by omega : (0 : ℤ) ≤ x - s), sub_add_cancel]
    congr 2; ring
  · intro x hx
    rw [mem_filter] at hx
    rw [hSeries_neg hneg (by omega), mul_zero]

include hN in
theorem restL_supp {x : ℤ} (hx : x ∉ rowsF rowsH s) : restL (Lh hr hc) s x = 0 := by
  unfold restL
  split_ifs with h
  · apply coframeL_supp
    rw [insert_image_desc hN]
    intro hm
    exact hx (mem_image.mpr ⟨x + s, mem_filter.mpr ⟨hm, by omega⟩, by ring⟩)
  · rfl

include h0 in
theorem restR_supp {y : ℤ} (hy : y ∉ colsE colsH (N - s)) :
    restR (Rh hr hc) (N - s) y = 0 := by
  unfold restR
  split_ifs with h
  · apply coframeR_supp
    rw [insert_image_desc h0]
    intro hm
    exact hy (mem_filter.mpr ⟨hm, h⟩)
  · rfl

include hneg hN h0 hrowsH hcolsH in
/-- **The Witt sum is minus the balanced current of the restricted coframes.** -/
theorem fourSum_eq_neg_balanced {rowsU colsU : Finset ℤ} (hRU : rowsF rowsH s ⊆ rowsU)
    (hCU : colsE colsH (N - s) ⊆ colsU) :
    fourSum (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N s (hSeries hr) =
      -balanced (hSeries hr) rowsU colsU (N - s) 0 (restL (Lh hr hc) s)
        (restR (Rh hr hc) (N - s)) := by
  classical
  rw [fourSum_eq_double _ s (I_facts (rowsH := rowsH) (N := N)).1
    (I_facts (rowsH := rowsH) (N := N)).2 (C_facts hc).1 (C_facts hc).2,
    insert_image_desc hN, insert_image_desc h0]
  unfold balanced
  -- restrict the balanced current to the supports
  rw [← sum_subset hRU (fun x _ hx => by
    rw [restL_supp hr hN hc hx]; simp)]
  rw [sum_congr rfl fun x _ => (sum_subset hCU (fun y _ hy => by
    rw [restR_supp hr h0 hc hy]; simp)).symm]
  unfold rowsF
  rw [sum_image (fun a _ b _ e => by simpa using e)]
  -- restrict the Witt sum
  rw [← sum_filter_add_sum_filter_not rowsH ((s : ℤ) ≤ ·)]
  rw [sum_eq_zero (s := rowsH.filter fun x => ¬ (s : ℤ) ≤ x), add_zero]
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_filter] at hx
    unfold colsE
    rw [← sum_filter_add_sum_filter_not colsH (· ≤ N - s)]
    rw [sum_eq_zero (s := colsH.filter fun y => ¬ y ≤ N - s), add_zero]
    · rw [← sum_neg_distrib]
      refine sum_congr rfl fun y hy => ?_
      rw [mem_filter] at hy
      simp only [restL, restR, if_pos (by omega : (0 : ℤ) ≤ x - s), if_pos hy.2, sub_add_cancel,
        lPsi]
      have e : x - y - (s : ℤ) = x - s - y := by ring
      rw [e]
      push_cast
      ring
    · intro y hy
      rw [mem_filter] at hy
      have := hrowsH x hx.1
      simp only [lPsi]
      rw [hSeries_neg hneg (by omega), mul_zero, mul_zero]
  · intro x hx
    rw [mem_filter] at hx
    refine sum_eq_zero fun y hy => ?_
    have := hcolsH y hy
    simp only [lPsi]
    rw [hSeries_neg hneg (by omega), mul_zero, mul_zero]

end Match

section Final

variable {X Y ZE ZF rowsH colsH : Finset ℤ} {N : ℤ} {s : ℕ}

/-- **The window match** (`prop:empty-exit`, `μ = 1`).  If the first and last windows of the
original parent are restorations `Z_E`, `Z_F` of one core under the standing data of the contact
theorem at `r = N - s`, `t = 0`, then the annihilator `𝓛_s f = 0` forces `Z_E = Z_F`. -/
theorem window_match (HH : Heights rowsH colsH N) (hN : N ∈ rowsH) (h0 : 0 ∈ colsH)
    (hs : 1 ≤ s) (hsN : (s : ℤ) < N) (hc : (colsH.erase 0).card = (rowsH.erase N).card)
    (S : StandingF X Y ZE ZF (N - s) (N - s) 0)
    (hint : ∀ z ∈ ZE \ ZF ∪ ZF \ ZE, 0 < z ∧ z < N - s)
    (hEr : X ∪ ZE = rowsE rowsH (N - s)) (hEc : Y ∪ ZE = colsE colsH (N - s))
    (hFr : X ∪ ZF = rowsF rowsH s) (hFc : Y ∪ ZF = colsF colsH s)
    (hW : wittK N s (srcF (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N) = 0) :
    ZE = ZF := by
  classical
  have hrowsH : ∀ x ∈ rowsH, x ≤ N := fun x hx => (HH.X_sub x hx).2
  have hcolsH : ∀ y ∈ colsH, 0 ≤ y := fun y hy => (HH.Y_sub y hy).1
  have SF : Standing X Y ZF (N - s) (N - s) 0 :=
    ⟨S.H, S.dXY, S.dF, S.t0, S.tr, S.rm, S.rmemF, S.tmemF⟩
  have fH := heights_proper_feas HH hN h0
  have fE := S.toStanding.proper_feas
  have fF := SF.proper_feas
  obtain ⟨hr, hneg, hExnz, H⟩ := contact_rigidity_ex S (fun z hz => hint z hz)
    {(rowsH.erase N, colsH.erase 0), ((X ∪ ZE).erase (N - s), (Y ∪ ZE).erase 0),
      ((X ∪ ZF).erase (N - s), (Y ∪ ZF).erase 0)}
    (by intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        exacts [fH, fE, fF])
  have dH : (lMat (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) (hSeries hr)).det ≠ 0 :=
    properDet_ne_zero hr hc (hExnz (rowsH.erase N, colsH.erase 0) (by simp))
  have dE := properDet_ne_zero hr fE.1
    (hExnz ((X ∪ ZE).erase (N - s), (Y ∪ ZE).erase 0) (by simp))
  have dF := properDet_ne_zero hr fF.1
    (hExnz ((X ∪ ZF).erase (N - s), (Y ∪ ZF).erase 0) (by simp))
  obtain ⟨LE, hLE1, hLEs, hLEc⟩ := exists_left_contact (hSeries hr)
    (rows := X ∪ ZE) (cols := Y ∪ ZE) S.rmem fE.1 dE
  obtain ⟨RF, hRF1, hRFs, hRFr⟩ := exists_right_contact (hSeries hr)
    (rows := X ∪ ZF) (cols := Y ∪ ZF) S.tmemF fF.1 dF
  have cd : ContactData (hSeries hr) (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) (N - s) 0
      (restR (Rh hr hc) (N - s)) LE RF (restL (Lh hr hc) s) := by
    refine ⟨S.rmem, S.rmemF, S.tmem, S.tmemF, ?_, hRFs, hLEs, ?_, ?_, hRFr, hLEc, ?_, ?_,
      hRF1, hLE1, ?_⟩
    · intro j hj; rw [hEc] at hj; exact restR_supp hr h0 hc hj
    · intro i hi; rw [hFr] at hi; exact restL_supp hr hN hc hi
    · intro i hi hir; rw [hEr] at hi; rw [hEc]; exact restR_row hr hneg h0 hc dH hi hir
    · intro j hj hjt; rw [hFc] at hj; rw [hFr]; exact restL_col hr hneg hN hs hc dH hj hjt
    · simp [restR, Rh, coframeR_zero, show (s : ℤ) ≤ N by omega]
    · simp only [restL, show (0 : ℤ) ≤ N - s by omega, if_true, sub_add_cancel]
      exact coframeL_N _
  have h4 := fourSum_hSeries_eq_zero _ _ N s hneg hs hW dH
  rw [fourSum_eq_neg_balanced hr hneg hN h0 hrowsH hcolsH hc
    (rowsU := RigidSetup.rows X ZE ZF) (colsU := RigidSetup.cols Y ZE ZF)
    (by rw [← hFr]; exact subset_union_right) (by rw [← hEc]; exact subset_union_left)] at h4
  exact (H _ LE RF _ cd).mp (neg_eq_zero.mp h4)

end Final

end SkewRibbonPeriod
