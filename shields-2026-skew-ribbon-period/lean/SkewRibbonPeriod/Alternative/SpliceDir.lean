/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.CapSets
import SkewRibbonPeriod.Alternative.DirectionalEx
import SkewRibbonPeriod.Coincident.Clock.SpliceUnits

/-!
# The source scalar as a directional balanced current

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `prop:alternative-scalar`, ordinary case): "The entire source
scalar is therefore `L_source (X_diag M - M Y_diag - λ M) R_source = -B_{r,t}(Ê, F̂)`, up to the
common nonzero global/contact normalization", and the deduction from `lem:directional-contact`.

`splice_contact_dir` is `splice_contact` with the interior domain `Z_E Δ Z_F ⊂ (t, r)` replaced by
the directional domain `Z_E ∖ Z_F ⊂ (0, r)`, `Z_F ∖ Z_E ⊂ (t, m)` of `eq:directional-domain`.  The
contact row `r + s` of the last window may be the top row `N` of the parent, and the contact column
`t` of the first window may be the bottom column `0`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts Response HahnSeries

section Splice

variable {X Y ZE ZF rowsH colsH : Finset ℤ} {N : ℤ} {s : ℕ} {m r t : ℤ}

/-- **The clock observer of a parent is a directional balanced current of its two windows.**  The
windows are the sets `rowsEg`, `colsE` (first) and `rowsF`, `colsFg` (last) of the parent's labels
with the standing data of the contact theorem at `(m, r, t)`, and the restored sets satisfy the
directional domain.  At the contact generators there are a nonzero scalar `c` and contact data of
the two windows whose balanced current vanishes exactly when the restored sets agree, and the
clock-`lam` observer of the parent is `-c` times the balanced current at `(t + lam, t)`. -/
theorem splice_contact_dir (HH : Heights rowsH colsH N) (hN : N ∈ rowsH) (h0 : 0 ∈ colsH)
    (hs : 1 ≤ s) (hsN : (s : ℤ) < N) (hc : (colsH.erase 0).card = (rowsH.erase N).card)
    (S : StandingF X Y ZE ZF m r t)
    (hE : ∀ z ∈ ZE \ ZF, 0 < z ∧ z < r) (hF : ∀ z ∈ ZF \ ZE, t < z ∧ z < m)
    (hρ : r + s ∈ rowsH) (ht : t ∈ colsH)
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
            (t + lam) t LF RE)) := by
  classical
  have hrowsH : ∀ x ∈ rowsH, x ≤ N := fun x hx => (HH.X_sub x hx).2
  have hcolsH : ∀ y ∈ colsH, 0 ≤ y := fun y hy => (HH.Y_sub y hy).1
  have SF : Standing X Y ZF m r t :=
    ⟨S.H, S.dXY, S.dF, S.t0, S.tr, S.rm, S.rmemF, S.tmemF⟩
  have fH := heights_proper_feas HH hN h0
  have fE := S.toStanding.proper_feas
  have fF := SF.proper_feas
  have fL : Feas (rowsH.erase (r + s)) (colsH.erase 0) := feas_erase_row HH hρ h0
  have fR : Feas (rowsH.erase N) (colsH.erase t) := feas_erase_col HH hN ht
  obtain ⟨hr, hneg, hExnz, H⟩ := directional_contact_ex S hE hF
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
  have nL : Lh hr hc (r + s) ≠ 0 := by
    by_cases hρN : r + s = N
    · rw [hρN]
      rw [show Lh hr hc N = 1 from coframeL_N (I := desc (rowsH.erase N) rfl)
        (C := desc (colsH.erase 0) hc) (hSeries hr)]
      exact one_ne_zero
    · exact Lh_ne_zero hr hc hN dH hρ hρN
        (hExnz (rowsH.erase (r + s), colsH.erase 0) (by simp))
  have nR : Rh hr hc t ≠ 0 := by
    by_cases ht0 : t = 0
    · rw [ht0]
      rw [show Rh hr hc 0 = 1 from coframeR_zero (I := desc (rowsH.erase N) rfl)
        (C := desc (colsH.erase 0) hc) (hSeries hr)]
      exact one_ne_zero
    · exact Rh_ne_zero hr hc h0 dH ht ht0 (hExnz (rowsH.erase N, colsH.erase t) (by simp))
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
  refine ⟨hr, hneg, dH, Lh hr hc (r + s) * Rh hr hc t, RE, LE, RF, LF,
    mul_ne_zero nL nR, cd, H RE LE RF LF cd, fun lam => ?_⟩
  have := clockSum_eq_neg_balanced hr hneg hN h0 hrowsH hcolsH hc (lam + s) (t + lam) t
    (by ring) hRU hCU
  have e : (fun z : ℤ => ((z - s - lam : ℤ) : HahnSeries ℤ ℝ) * hSeries hr (z - s)) =
      fun z => ((z - (lam + s) : ℤ) : HahnSeries ℤ ℝ) * hSeries hr (z - s) := by
    funext z; congr 2; ring
  rw [e, this, hRs, hLs, balanced_scale]

end Splice

section Ordinary

open Alt

variable {X Y : Finset ℤ} {N c σ τ : ℤ} {s : ℕ}

/-- **`prop:alternative-scalar`, ordinary case, on the full beta lists.**  The clocked zero of the
normalized function of the source at the clock `λ = a + σ - τ` gives `Ê = F̂` literally: the
modified upper coface `Ê` (rows `{a + σ} ∪ (X ∩ [1, N - s])`, columns `Y ∩ [0, N - s]`) and the
modified lower coface `F̂` (the `s`-shifted rows and columns, with the extra column `τ`) have the
same full beta lists. -/
theorem Alt.AltOrd.ordinary (h : AltOrd X Y N (s : ℤ) c σ τ) (hc : (Y.erase 0).card = (X.erase N).card)
    (hDz : fracDer (clockDer s ((((N - s - c + σ - τ : ℤ)) : ℚ)))
      (srcF (desc (X.erase N) rfl) (desc (Y.erase 0) hc) N) = 0) :
    rowsEg X (N - s - c + σ) (N - s) = rowsF X s ∧ colsE Y (N - s) = colsFg Y s τ := by
  classical
  have hq := h.q_pos
  have hca := h.c_lt_a
  have hτr := h.τ_lt_r
  have hrl := h.r_le
  have hrp := h.r_pos
  have hτ0 := h.τ0
  have hc0 := h.c_nonneg
  set r : ℤ := N - s - c + σ with hr
  set A := rowsEg X r (N - s) with hA
  set C := colsE Y (N - s) with hC
  set F := rowsF X (s : ℤ) with hF
  set Cf := colsFg Y (s : ℤ) τ with hCf
  obtain ⟨hcore1, hcore2⟩ := h.core_eq
  rw [← hr, ← hA, ← hC, ← hF, ← hCf] at hcore1 hcore2
  have hCH := h.core_heights
  rw [← hA, ← hC] at hCH
  have hX1 : (A \ C) ∪ (A ∩ C) = A := sdiff_union_inter A C
  have hY1 : (C \ A) ∪ (A ∩ C) = C := by rw [inter_comm]; exact sdiff_union_inter C A
  have hX2 : (F \ Cf) ∪ (F ∩ Cf) = F := sdiff_union_inter F Cf
  have hY2 : (Cf \ F) ∪ (F ∩ Cf) = Cf := by rw [inter_comm]; exact sdiff_union_inter Cf F
  have hrA : r ∈ A := by rw [hA, mem_rowsEg]; exact Or.inl rfl
  have hrF : r ∈ F := by
    rw [hF, mem_rowsF']
    exact ⟨by omega, by rw [show r + (s : ℤ) = N - c + σ by rw [hr]; ring]; exact h.rq_X⟩
  have hτC : τ ∈ C := by rw [hC, mem_colsE]; exact ⟨h.τ_Y, by omega⟩
  have hτCf : τ ∈ Cf := by rw [hCf, mem_colsFg']; exact Or.inl rfl
  have hSt : StandingF (A \ C) (C \ A) (A ∩ C) (F ∩ Cf) (N - s) r τ := by
    refine ⟨⟨hCH, disjoint_sdiff_sdiff, disjoint_inter_symm A C, hτ0, hτr, hrl,
      by rw [hX1]; exact hrA, by rw [hY1]; exact hτC⟩, ?_, ?_, ?_⟩
    · rw [hcore1, hcore2]; exact disjoint_inter_symm F Cf
    · rw [hcore1, hX2]; exact hrF
    · rw [hcore2, hY2]; exact hτCf
  have hE := h.hE_dom
  have hFd := h.hF_dom
  rw [← hr, ← hA, ← hC, ← hF, ← hCf] at hE hFd
  have hsN : (s : ℤ) < N := by omega
  have hEr : (A \ C) ∪ (A ∩ C) = rowsEg X r (N - (s : ℤ)) := by rw [hX1]
  have hEc : (C \ A) ∪ (A ∩ C) = colsE Y (N - (s : ℤ)) := by rw [hY1]
  have hFr : (A \ C) ∪ (F ∩ Cf) = rowsF X (s : ℤ) := by rw [hcore1]; exact hX2
  have hFc : (C \ A) ∪ (F ∩ Cf) = colsFg Y (s : ℤ) τ := by rw [hcore2]; exact hY2
  obtain ⟨hr0, hneg, hdet, cc, RE, LE, RF, LF, hc0', cd, hiff, hclock⟩ :=
    splice_contact_dir h.H h.hN h.h0 (by omega) hsN hc hSt hE hFd
      (by rw [show r + (s : ℤ) = N - c + σ by rw [hr]; ring]; exact h.rq_X) h.τ_Y hEr hEc hFr hFc
  have hw := clock_wSum_eq_zero _ _ N hneg (show 1 ≤ s by omega) (N - s - c + σ - τ) hDz hdet
  have := hclock (N - s - c + σ - τ)
  rw [hw, eq_comm, neg_eq_zero] at this
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hc0'
  · have e : τ + (N - s - c + σ - τ) = r := by rw [hr]; ring
    rw [e] at h'
    have hZ := hiff.mp h'
    refine ⟨?_, ?_⟩
    · calc A = (A \ C) ∪ (A ∩ C) := hX1.symm
        _ = (F \ Cf) ∪ (F ∩ Cf) := by rw [hcore1, hZ]
        _ = F := hX2
    · calc C = (C \ A) ∪ (A ∩ C) := hY1.symm
        _ = (Cf \ F) ∪ (F ∩ Cf) := by rw [hcore2, hZ]
        _ = Cf := hY2

end Ordinary

end SkewRibbonPeriod
