/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardWindow.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardSeat
import SkewRestorationClock.Ribbon.WindowHH
import SkewRestorationClock.Ribbon.BoardExtreme

/-!
# The reduced relation between consecutive blocks of the color on a board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "Keep each selected opening column and closing
row, eliminating all other proper seats ... The entry from `x_{i-1}` to `x_i + b` ... is monic in
`h_{b+x_i-x_{i-1}}`."

`board_window` is `window_relation_hh` for the bordered system `(1, U)` of a board, between a left
seat (the column `0`, or the opening of a block of the color) and the seat of a later block of the
color, with no block of the color in between.  The gauge solves the bordered system (`board_solve`,
`ext_solve`), the bordered inverse is explicit (`ext_inv`), the blocks in between have determinants
of nonzero value at the pole (`bdet_pole`), and the extreme entry of the right block expands to `T⁻¹`
(`ext_entry_expansion`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries Matrix

section Window

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

theorem rv_lt_cv_of_blk (h0 : 0 ∉ C) {r s : Option C}
    (h : extBlk (compIdx e) r < extBlk (compIdx e) s) : rv e r < cv s := by
  cases r with
  | none =>
    cases s with
    | none => simp [extBlk] at h
    | some d => simpa [rv, cv] using cv_pos h0 d
  | some c =>
    cases s with
    | none => simp [extBlk] at h
    | some d => exact sorted_cut c d (by simpa [extBlk] using h)

/-- The gauge of the bordered system. -/
noncomputable def bGau (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    Option C → LambdaField := extU fun c => gauge L c

/-- The bordered inverse. -/
noncomputable def bLm (e : C ≃ I) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    Matrix (Option C) (Option C) LambdaField :=
  extInv (squareInv L e) fun c => gauge L c

theorem extMat_eq_hhMat (h0 : 0 ∉ C) (e : C ≃ I) :
    extMat (matΛ e) (gcol e) = hhMat (rv e) cv := by
  funext r c; rw [extMat_apply e h0, hhMat_apply]

theorem bSolve {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C) (e : C ≃ I) (r : Option C) :
    ∑ c, algebraMap Lambda LambdaField (hhMat (rv e) cv r c) * bGau L c = extF r := by
  rw [← extMat_eq_hhMat h0 e]
  exact ext_solve _ (matΛ e) (gcol e) (fun c => gauge L c) (fun r => by
    have := board_solve hL h0 e r
    simpa [gcol] using this) r

theorem bLM {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : 0 ∉ C) (e : C ≃ I) :
    (hhMat (rv e) cv).map (algebraMap Lambda LambdaField) * bLm e L = 1 := by
  rw [← extMat_eq_hhMat h0 e]
  refine ext_inv _ (matΛ e) (gcol e) (squareInv L e) (fun c => gauge L c) ?_ (fun r => by
    have := board_solve hL h0 e r
    simpa [gcol] using this)
  rw [map_matΛ]
  exact mul_eq_one_comm.mp (hL.squareInv_mul e)

theorem bLm_lower {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (e : C ≃ I) :
    ∀ c r, extBlk (compIdx e) c < extBlk (compIdx e) r → bLm e L c r = 0 :=
  extInv_lower _ _ _ (fun c r h => by
    simp only [squareInv, Matrix.of_apply]
    exact L_eq_zero_of_lt hL e (compIdx e) sorted_cut c r h)

theorem hhMat_reg (ι : LambdaField →+* LaurentSeries KK) {b : ℕ+} {c₀ : KK}
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b c₀ p) (p : Lambda) :
    Regular (ι (algebraMap Lambda LambdaField p)) := by
  rw [hι]; exact regular_of_expand b c₀ p

open Classical in
/-- **The reduced relation between two consecutive blocks of the color of a board.** -/
theorem board_window
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (h0 : 0 ∉ C)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p)
    (cl rl cκ rκ : Option C) (hSl : SeatProps e b cl rl) (hSκ : SeatProps e b cκ rκ)
    (hlt : extBlk (compIdx e) cl < extBlk (compIdx e) cκ) (hspan : rv e rκ = cv cκ + (b : ℕ))
    (hLl : bLm e L cl rl ≠ 0) (hext : ι (bLm e L cκ rκ) = HahnSeries.single (-1 : ℤ) (1 : KK))
    (hnon : ∀ k, (∃ c : C, compIdx e c = k) → extBlk (compIdx e) cl < k + 1 →
      k + 1 < extBlk (compIdx e) cκ → ¬ Associated s (bdet e k))
    {a : ℤ} (hupole : ∀ c', extBlk (compIdx e) c' < extBlk (compIdx e) cl →
      PoleLE (ι (bGau L c')) a) :
    ∃ s' g : LaurentSeries KK,
      (∃ σ : PowerSeries KK, s' = HahnSeries.ofPowerSeries ℤ KK σ ∧ 0 < PowerSeries.coeff 0 σ) ∧
      PoleLE g a ∧ s' * ι (bGau L cl) + HahnSeries.single (1 : ℤ) (1 : KK) * ι (bGau L cκ) = g := by
  set blk := extBlk (compIdx e) with hblk
  have hcutc : ∀ r s, blk r < blk s → cv r < cv s := fun r s h => cv_lt_of_blk h0 h
  have hcutr : ∀ r s, blk r < blk s → rv e r < rv e s := fun r s h => rv_lt_of_blk h0 he hweak h
  have hcut : ∀ r s, blk r < blk s → rv e r < cv s := fun r s h => rv_lt_cv_of_blk h0 h
  have hbκ := hSκ.hbk
  have hbl := hSl.hbk
  rw [← hblk] at hbκ hbl
  have hcvlt : cv cl < cv cκ := hcutc _ _ hlt
  have hbpos := b.pos
  obtain ⟨j, hjval⟩ : ∃ j : ℕ+, (j : ℕ) = rv e rκ - cv cl := ⟨⟨rv e rκ - cv cl, by omega⟩, rfl⟩
  have hjdef : (j : ℕ) + cv cl = rv e rκ := by omega
  have hbj : b < j := by
    rw [← PNat.coe_lt_coe]; omega
  have hjb : j ≠ b := hbj.ne'
  have hc₀ := expPoint_mem hs hbj
  have hrne : rl ≠ rκ := fun h => by
    have : blk rl = blk rκ := by rw [h]
    omega
  obtain ⟨τ, hτ⟩ := exists_window_equiv blk
    (Finset.univ.filter fun c => blk cl ≤ blk c ∧ blk c ≤ blk rκ) cl cκ rl rκ
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by omega⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, le_rfl⟩)
    (fun h => by subst h; omega) hrne hbl hbκ
  refine window_relation_hh (b := b) (j := j) hc₀ hjb ι hι blk (rv e) cv hcut hcutc hcutr
    (bGau L) extF (bSolve hL h0 e) (bLm e L) (bLM hL h0 e) (bLm_lower hL e)
    (Finset.univ.filter fun c => blk cl ≤ blk c ∧ blk c ≤ blk rκ) (fun c => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    cl cκ rl rκ rfl rfl hlt hbκ hbl hrne τ hτ hjdef hSl.hminc hSκ.hmaxr hSκ.hminc hspan
    hSl.hfree ?_ hLl hext ?_ ?_
  · -- the blocks in between
    intro k' hk1 hk2 hk3 hk4 hex
    obtain ⟨c', hc'⟩ := hex
    cases c' with
    | none =>
      exfalso
      have : k' = 0 := hc'.symm
      omega
    | some c =>
      have hk : compIdx e c + 1 = k' := hc'
      subst hk
      have hna := hnon (compIdx e c) ⟨c, rfl⟩ (by omega) (by omega)
      obtain ⟨g, hgreg, hg0, hg⟩ := bdet_pole he hweak hs hirr ι hι (compIdx e c) ⟨c, rfl⟩
      rw [← extMat_eq_hhMat h0 e, extMat_det_succ, ← coeff_expandHom_zero', ← hι]
      change (ι (algebraMap Lambda LambdaField (bdet e (compIdx e c)))).coeff 0 ≠ 0
      rw [hg, if_neg hna]
      simpa using hg0
  · have hrκ : rκ ≠ none := fun h => by
      have h1 : blk rκ = 0 := by rw [h]; rfl
      omega
    refine forcing_poleLE ι (hhMat_reg ι hι) blk (rv e) cv (bGau L) extF hupole rκ ?_
    cases rκ with
    | none => exact absurd rfl hrκ
    | some _ => rfl
  · intro x
    have hx := (τ x).2
    have hmem := Finset.mem_filter.mp hx
    have hne : (τ x).1 ≠ none := by
      intro h
      have h1 : blk (τ x).1 = 0 := by rw [h]; rfl
      have h2 := ((Finset.mem_filter.mp hmem.1).2).1
      have hrl : rl = none := by
        cases rl with
        | none => rfl
        | some c =>
          have : blk (some c) = compIdx e c + 1 := rfl
          omega
      exact hmem.2.1 (by rw [h, hrl])
    refine forcing_poleLE ι (hhMat_reg ι hι) blk (rv e) cv (bGau L) extF hupole _ ?_
    cases h : (τ x).1 with
    | none => exact absurd h hne
    | some _ => rfl

end Window

end SkewRestorationClock.Ribbon
