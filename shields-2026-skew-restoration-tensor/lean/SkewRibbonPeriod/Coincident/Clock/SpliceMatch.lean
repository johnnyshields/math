-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/SpliceMatch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/SpliceMatch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/SpliceMatch.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.SpliceBoard
import SkewRibbonPeriod.Coincident.Clock.SelfLimitEx

/-!
# The restricted coframes of a parent are contact coframes at arbitrary contacts

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The original right coframe through `n_0` is exactly
the row-`R_0` contact coframe of the first splice, normalized at global `0`: deleting that contact
leaves the identical square source-prefix system.  The original left coframe is the column-`C_0`
contact system of the other splice, normalized at its global top."

`window_match` of the empty exit reads the two windows of a parent at the contacts `(N - s, 0)`.
Here the contact row `r` of the first window is inserted among the rows of the parent below
`N - s` (it need not be a row of the parent), the contact row of the last window is the shift of an
actual row `r + s` of the parent, and the contact columns `t` of the two windows are an actual
column `t` of the parent (first window) and an inserted column (last window).  The coframes are
normalized by the nonzero entries at `t` and `r + s` (`Rh_ne_zero`, `Lh_ne_zero`).

* `splice_contact` gives, at the contact generators, the contact data of the two windows, a nonzero
  scalar `c`, and the identities of the clocked observers with `-c B` and `c K` of the contact
  currents of the windows.

**Differs from the paper's route.**  The windows are given as set equalities with the label sets of
the parent; matching them with the splices of the source is a separate step.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts Response HahnSeries

/-- The rows of the first window with contact row `r`: all rows of the parent up to `m`, and `r`. -/
def rowsEg (rowsH : Finset ℤ) (r m : ℤ) : Finset ℤ := insert r (rowsH.filter (· ≤ m))

/-- The columns of the last window with contact column `t`: the shifted columns of the parent at
least `s`, and `t`. -/
def colsFg (colsH : Finset ℤ) (s : ℤ) (t : ℤ) : Finset ℤ :=
  insert t ((colsH.filter (s ≤ ·)).image (· - s))

section Windows

variable {rowsH colsH : Finset ℤ} {N : ℤ} {s : ℕ} (hr : ℤ → ℝ) (hneg : ∀ k < 0, hr k = 0)
  (hN : N ∈ rowsH) (h0 : 0 ∈ colsH) (hs : 1 ≤ s)
  (hc : (colsH.erase 0).card = (rowsH.erase N).card)

include hneg h0 hs in
/-- The right window equations at the rows below `N - s`, with any contact row `r`. -/
theorem restR_row_g (hdet : (lMat (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc)
      (hSeries hr)).det ≠ 0) {r i : ℤ} (hi : i ∈ rowsEg rowsH r (N - s)) (him : i ≠ r) (hsN : (s : ℤ) < N) :
    rightImage (hSeries hr) (colsE colsH (N - s)) (restR (Rh hr hc) (N - s)) i = 0 := by
  classical
  rw [rowsEg, mem_insert, mem_filter] at hi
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
/-- The left window equations at the columns of the last window, with any contact column `t`. -/
theorem restL_col_g (hdet : (lMat (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc)
      (hSeries hr)).det ≠ 0) {t j : ℤ} (hj : j ∈ colsFg colsH s t) (hjt : j ≠ t) :
    leftImage (hSeries hr) (rowsF rowsH s) (restL (Lh hr hc) s) j = 0 := by
  classical
  rw [colsFg, mem_insert] at hj
  obtain ⟨c, hc', rfl⟩ := mem_image.mp (hj.resolve_left hjt)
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

end Windows

section Scaling

variable {K : Type*} [Field K] (h : ℤ → K)

theorem rightImage_scale (cols : Finset ℤ) (a : K) (R : ℤ → K) (i : ℤ) :
    rightImage h cols (fun j => a * R j) i = a * rightImage h cols R i := by
  unfold rightImage
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem leftImage_scale (rows : Finset ℤ) (a : K) (L : ℤ → K) (j : ℤ) :
    leftImage h rows (fun i => a * L i) j = a * leftImage h rows L j := by
  unfold leftImage
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem balanced_scale (rows cols : Finset ℤ) (r t : ℤ) (a b : K) (L R : ℤ → K) :
    balanced h rows cols r t (fun i => a * L i) (fun j => b * R j) =
      a * b * balanced h rows cols r t L R := by
  unfold balanced
  beta_reduce
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem pairing_scale (rows cols : Finset ℤ) (a b : K) (L R : ℤ → K) :
    pairing h rows cols (fun i => a * L i) (fun j => b * R j) =
      a * b * pairing h rows cols L R := by
  unfold pairing
  beta_reduce
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

end Scaling

section Splice

variable {X Y ZE ZF rowsH colsH : Finset ℤ} {N : ℤ} {s : ℕ} {m r t : ℤ}

/-- **The contact data of the two windows of a parent at arbitrary contacts.**  The windows are the
sets `rowsEg`, `colsE` (first) and `rowsF`, `colsFg` (last) of the parent's labels, with the
standing data of the contact theorem at `(m, r, t)`.  At the contact generators there are a nonzero
scalar `c` and contact data of the two windows whose balanced current vanishes exactly when the
restored sets agree, such that the clock-`lam` observer of the parent is `-c` times the balanced
current at `(t + lam, t)` and the Hall observer is `c` times the pairing. -/
theorem splice_contact (HH : Heights rowsH colsH N) (hN : N ∈ rowsH) (h0 : 0 ∈ colsH)
    (hs : 1 ≤ s) (hsN : (s : ℤ) < N) (hc : (colsH.erase 0).card = (rowsH.erase N).card)
    (S : StandingF X Y ZE ZF m r t) (hint : ∀ z ∈ ZE \ ZF ∪ ZF \ ZE, t < z ∧ z < r)
    (hρ : r + s ∈ rowsH) (hρN : r + s ≠ N) (ht : t ∈ colsH) (ht0 : t ≠ 0)
    (fL : Feas (rowsH.erase (r + s)) (colsH.erase 0)) (fR : Feas (rowsH.erase N) (colsH.erase t))
    (hEr : X ∪ ZE = rowsEg rowsH r (N - s)) (hEc : Y ∪ ZE = colsE colsH (N - s))
    (hFr : X ∪ ZF = rowsF rowsH s) (hFc : Y ∪ ZF = colsFg colsH s t) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
      (lMat (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) (hSeries hr)).det ≠ 0 ∧
      ∃ (c : HahnSeries ℤ ℝ) (RE LE RF LF : ℤ → HahnSeries ℤ ℝ), c ≠ 0 ∧
        ContactData (hSeries hr) (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) r t RE LE RF LF ∧
        (balanced (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t LF RE = 0
          ↔ ZE = ZF) ∧
        (∀ lam : ℤ, wSum (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N (hSeries hr)
            (fun z => ((z - s - lam : ℤ) : HahnSeries ℤ ℝ) * hSeries hr (z - s)) =
          -(c * balanced (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF)
            (t + lam) t LF RE)) ∧
        wSum (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N (hSeries hr)
            (fun z => hSeries hr (z - s)) =
          c * pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RE ∧
        pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RE ≠ 0 ∧
        ∀ q : ℤ, q ≠ 0 →
          balanced (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t LF RE -
            (q : HahnSeries ℤ ℝ) *
              pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RE ≠ 0 := by
  classical
  have hrowsH : ∀ x ∈ rowsH, x ≤ N := fun x hx => (HH.X_sub x hx).2
  have hcolsH : ∀ y ∈ colsH, 0 ≤ y := fun y hy => (HH.Y_sub y hy).1
  have SF : Standing X Y ZF m r t :=
    ⟨S.H, S.dXY, S.dF, S.t0, S.tr, S.rm, S.rmemF, S.tmemF⟩
  have fH := heights_proper_feas HH hN h0
  have fE := S.toStanding.proper_feas
  have fF := SF.proper_feas
  obtain ⟨hr, hneg, hExnz, Φ, hΦ, H⟩ := contact_self_limit_ex S (fun z hz => hint z hz)
    {(rowsH.erase N, colsH.erase 0), ((X ∪ ZE).erase r, (Y ∪ ZE).erase t),
      ((X ∪ ZF).erase r, (Y ∪ ZF).erase t), (rowsH.erase (r + s), colsH.erase 0),
      (rowsH.erase N, colsH.erase t)}
    (by intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        exacts [fH, fE, fF, fL, fR])
  have dH : (lMat (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) (hSeries hr)).det ≠ 0 :=
    properDet_ne_zero hr hc (hExnz (rowsH.erase N, colsH.erase 0) (by simp))
  have dE := properDet_ne_zero hr fE.1
    (hExnz ((X ∪ ZE).erase r, (Y ∪ ZE).erase t) (by simp))
  have dF := properDet_ne_zero hr fF.1
    (hExnz ((X ∪ ZF).erase r, (Y ∪ ZF).erase t) (by simp))
  have nL : Lh hr hc (r + s) ≠ 0 :=
    Lh_ne_zero hr hc hN dH hρ hρN (hExnz (rowsH.erase (r + s), colsH.erase 0) (by simp))
  have nR : Rh hr hc t ≠ 0 :=
    Rh_ne_zero hr hc h0 dH ht ht0 (hExnz (rowsH.erase N, colsH.erase t) (by simp))
  obtain ⟨LE, hLE1, hLEs, hLEc⟩ := exists_left_contact (hSeries hr)
    (rows := X ∪ ZE) (cols := Y ∪ ZE) S.rmem fE.1 dE
  obtain ⟨RF, hRF1, hRFs, hRFr⟩ := exists_right_contact (hSeries hr)
    (rows := X ∪ ZF) (cols := Y ∪ ZF) S.tmemF fF.1 dF
  have ht_le : t ≤ N - s := by
    have := S.tmem; rw [hEc, colsE, mem_filter] at this; exact this.2
  have hr0 : 0 ≤ r := by have := S.t0; have := S.tr; omega
  set RE : ℤ → HahnSeries ℤ ℝ := fun y => (Rh hr hc t)⁻¹ * restR (Rh hr hc) (N - s) y with hRE
  set LF : ℤ → HahnSeries ℤ ℝ := fun x => (Lh hr hc (r + s))⁻¹ * restL (Lh hr hc) s x with hLF
  have cd : ContactData (hSeries hr) (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) r t RE LE RF LF := by
    refine ⟨S.rmem, S.rmemF, S.tmem, S.tmemF, ?_, hRFs, hLEs, ?_, ?_, hRFr, hLEc, ?_, ?_,
      hRF1, hLE1, ?_⟩
    · intro j hj; rw [hEc] at hj
      simp only [hRE, restR_supp hr h0 hc hj, mul_zero]
    · intro i hi; rw [hFr] at hi
      simp only [hLF, restL_supp hr hN hc hi, mul_zero]
    · intro i hi hir; rw [hEr] at hi; rw [hEc]
      simp only [hRE]
      rw [rightImage_scale, restR_row_g hr hneg h0 hs hc dH hi hir hsN, mul_zero]
    · intro j hj hjt; rw [hFc] at hj; rw [hFr]
      simp only [hLF]
      rw [leftImage_scale, restL_col_g hr hneg hN hs hc dH hj hjt, mul_zero]
    · simp only [hRE, restR, if_pos ht_le]
      exact inv_mul_cancel₀ nR
    · simp only [hLF, restL, if_pos hr0]
      exact inv_mul_cancel₀ nL
  have hRs : restR (Rh hr hc) (N - s) = fun y => Rh hr hc t * RE y := by
    funext y; simp only [hRE]; rw [← mul_assoc, mul_inv_cancel₀ nR, one_mul]
  have hLs : restL (Lh hr hc) s = fun x => Lh hr hc (r + s) * LF x := by
    funext x; simp only [hLF]; rw [← mul_assoc, mul_inv_cancel₀ nL, one_mul]
  have hRU : rowsF rowsH s ⊆ RigidSetup.rows X ZE ZF := by
    rw [← hFr]; exact subset_union_right
  have hCU : colsE colsH (N - s) ⊆ RigidSetup.cols Y ZE ZF := by
    rw [← hEc]; exact subset_union_left
  obtain ⟨hlead, hcoef, hiff⟩ := H _ LE RF _ cd
  have hKne : pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RE
      ≠ 0 := by
    intro h0
    have := hlead.2.2
    rw [h0] at this
    simp at this
    exact hlead.1 this.symm
  refine ⟨hr, hneg, dH, Lh hr hc (r + s) * Rh hr hc t, RE, LE, RF, LF,
    mul_ne_zero nL nR, cd, hiff, fun lam => ?_, ?_, hKne, fun q hq h0 => ?_⟩
  · have := clockSum_eq_neg_balanced hr hneg hN h0 hrowsH hcolsH hc (lam + s) (t + lam) t
      (by ring) hRU hCU
    have e : (fun z : ℤ => ((z - s - lam : ℤ) : HahnSeries ℤ ℝ) * hSeries hr (z - s)) =
        fun z => ((z - (lam + s) : ℤ) : HahnSeries ℤ ℝ) * hSeries hr (z - s) := by
      funext z; congr 2; ring
    rw [e, this, hRs, hLs, balanced_scale]
  · rw [hallSum_eq_pairing hr hneg hN h0 hrowsH hcolsH hc hRU hCU, hRs, hLs, pairing_scale]
  · have h1 := congrArg (fun x => x.coeff (-((if r ∈ X then (0 : ℤ) else 1) +
      (if t ∈ Y then 0 else 1)))) h0
    simp only [coeff_sub, coeff_zero] at h1
    rw [hcoef _ (by omega), coeff_intCast_mul] at h1
    have hco : (pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RE).coeff
        (-((if r ∈ X then (0 : ℤ) else 1) + (if t ∈ Y then 0 else 1))) = Φ := by
      have h2 := hlead.2.1
      have h3 := hlead.2.2
      rw [HahnSeries.leadingCoeff_eq, h2] at h3
      exact h3
    rw [hco] at h1
    have : (q : ℝ) * Φ = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact hq (by exact_mod_cast h)
    · exact hΦ h

end Splice

end SkewRibbonPeriod
