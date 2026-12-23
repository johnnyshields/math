/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsNoOcc.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsEqualCells

/-!
# A row strip has no occurrence of a prime of span `p + w`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:strip`: the closed word of a composite has height `heightB A j` at `j p + w`) and
«The whole cell and the first internal head» (`lem:cell-blocks`).

The weak height of the proper flags of a profile is its closed-word height minus one
(`hAt_eq_heightB`).  For `ω ∘ R` with a row outer `R` the height is one at every position `j p + w`
(`heightB_compose_head`, `heightB_row`), so every window of `p + w` consecutive positions contains a
zero of the weak height, and no positive component has span `p + w`
(`no_posComp_row_strip`).  Hence a profile whose cells are `ω ∘ R` carries no `ProfileOcc` of a
prime of span `p + w` (`no_occurrence_row_strip`): the cells of a source are not in its row strip.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid

variable {ω : MarkedInner} {s' t' p : ℕ}

/-- **The weak height of the proper flags is the closed-word height minus one.** -/
theorem hAt_eq_heightB {n : ℕ} (P : Profile n) (h0c : 0 ∉ profCols P) (h0r : 0 ∉ profRows P)
    {k : ℕ} (hk : k < Prof.span P) :
    hAt (profRows P, profCols P) (k + 1) = heightB P.cells k - 1 := by
  induction k with
  | zero =>
    rw [hAt_succ]
    simp [hAt, step, h0c, h0r, heightB, wordHeight, wordY_zero, wordX_zero]
  | succ k ih =>
    have ih := ih (by omega)
    rw [hAt_succ, ih]
    have hy : wordY P.cells (k + 1) = if (k + 1) ∈ profCols P then 1 else 0 := by
      have := wordY_cells_of_colAt P (k := k + 1) (by omega)
      rw [this]
      have e : ColAt P (k + 1) ↔ (k + 1) ∈ profCols P := (Windows.mem_profCols_iff P _).symm
      simp only [e]
    have hx : wordX P.cells (k + 1) = if (k + 1) ∈ profRows P then 1 else 0 := by
      have := wordX_cells_of_rowAt P (k := k + 1) (by omega) hk
      rw [this]
      have e : RowAt P (k + 1) ↔ (k + 1) ∈ profRows P := (Windows.mem_profRows_iff P _).symm
      simp only [e]
    have hh : heightB P.cells (k + 1) = heightB P.cells k + (wordY P.cells (k + 1) -
        wordX P.cells (k + 1)) := by
      unfold heightB wordHeight
      rw [Finset.sum_range_succ _ (k + 1)]
    rw [hh, hy, hx]
    simp only [step]
    ring

/-- **No positive component of the proper flags of a row strip has span `p + w`.** -/
theorem no_posComp_row_strip {n : ℕ} {PF : Profile n} {R : Diagram} {N : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hR : IsConnectedSkew R)
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hPF : PF.cells = ω.compose R) (h0c : 0 ∉ profCols PF) (h0r : 0 ∉ profRows PF) {a : ℕ}
    (hb : a + (p + ω.width) < Prof.span PF)
    (hc : IsPosComp (profRows PF, profCols PF) a (a + (p + ω.width))) : False := by
  have hw := width_lt_of_legal hω hp
  have hsp : Prof.span PF = N * p + ω.width := by
    have h1 : span PF.cells = Prof.span PF := Prof.span_cells
    rw [← h1, hPF, span_compose_nat hω hp hR, hspR]
  obtain ⟨-, h0a, hpos, -⟩ := hc
  -- a grid position `j p + w` in `[a, a + p - 1]`
  set v := a + p - 1 - ω.width with hv
  have hvd := Nat.div_add_mod v p
  have hvm := Nat.mod_lt v (show p > 0 by omega)
  set j := v / p with hj
  have hcomm : j * p = p * j := mul_comm _ _
  have hj1 : j * p + ω.width ≤ a + p - 1 := by omega
  have hj2 : a ≤ j * p + ω.width := by omega
  have hjN : j < N := by
    by_contra hcon
    have : N * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hjR : heightB PF.cells (j * p + ω.width) = 1 := by
    rw [hPF, heightB_compose_head hω hp hf hR (by omega) |>.trans (heightB_row hR hspR hRrow hjN)]
  have hz := hAt_eq_heightB PF h0c h0r (k := j * p + ω.width) (by omega)
  rw [hjR] at hz
  have := hpos (j * p + ω.width) hj2 (by omega)
  omega

/-- **A profile whose cells are a row strip carries no occurrence of a prime of span `p + w`.** -/
theorem no_occurrence_row_strip {n : ℕ} {PF : Profile n} {R : Diagram} {N : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hR : IsConnectedSkew R)
    (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hPF : PF.cells = ω.compose R) {f : Lambda} {s : ℕ} (hs : s = p + ω.width)
    (O : ProfileOcc PF f s) : False := by
  have hc := O.flags.comp 0 O.r_pos
  have e0 := O.e_eq 0 O.r_pos
  have hlt : O.e 0 < O.e O.r := O.flags.e_lt O.r_pos le_rfl
  have hel : O.e O.r = Prof.span PF := O.flags.e_last
  have h0c : 0 ∉ profCols PF := fun h => by
    have := O.flags.cols_pos 0 h; omega
  have h0r : 0 ∉ profRows PF := by
    intro h
    obtain ⟨j, hj⟩ := (Windows.mem_profRows_iff PF 0).1 h
    have := PF.xi_pos j.succ
    have h2 : ((Prof.properRow PF j : Fin _) : ℕ) = ((PF.xi j.succ).toNat) := rfl
    omega
  have hc' : IsPosComp (profRows PF, profCols PF) (O.a (0 + 1)) (O.a (0 + 1) + (p + ω.width)) := by
    rw [← hs, ← e0]; exact hc
  exact no_posComp_row_strip hω hp hf hR hspR hRrow hPF h0c h0r (by omega) hc'

end SkewRestorationClock.Strip
