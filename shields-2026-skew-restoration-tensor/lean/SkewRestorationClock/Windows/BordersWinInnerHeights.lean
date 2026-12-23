/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinInnerHeights.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinInnerSym

/-!
# The heights of the inner, and the end selections from the symmetric inner

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the cuts at `w + 1` and `M p` of the mate.

* `heightB_inner_width`, `heightB_inner_pred`: the inner `ω.E` of a legal mark has height one at
  `w` and at `p - 1` (the private slots of the mark are singletons).
* `heightB_ends_of_inner`: if `ω.E` is the inner of the mate (`InnerWords p M w PH.cells ω.E`),
  then `H_PH(w) = 1` and `H_PH(M p - 1) = 1`: no strip, no `OrientationAgree`, only the inner.
* `endSelAgree_of_innerWordsSym`: two profiles whose first and last `p` positions have the words of
  one diagram `K` have equal end selections to any `w < p`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Domino SkewRestorationClock.Strip

open scoped Classical

variable {n n' : ℕ}

/-- **The inner of a legal mark has height one at `w` and at `p - 1`.** -/
theorem heightB_inner_ends {ω : MarkedInner} {p : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) :
    heightB ω.E ω.width = 1 ∧ heightB ω.E (p - 1) = 1 := by
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hspE : span ω.E = p + ω.width := by
    have : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp] at this
    exact_mod_cast this
  have hq := hω.period_pos
  rw [hp] at hq
  have hw : (ω.width : ℤ) = ω.widthZ := rfl
  constructor
  · have h1 : hwd ω.E (ω.width : ℤ) = 1 := by
      rw [hwd_eq_height hE (by omega) (by omega), hw]
      change ω.hi ω.widthZ - ω.lo ω.widthZ + 1 = 1
      rw [hω.private_singletons.1, sub_self, zero_add]
    rw [← hwd_eq_heightB hE (by omega)]
    exact h1
  · have hp1 : ((p - 1 : ℕ) : ℤ) = ω.period - 1 := by rw [hp]; push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
    have h1 : hwd ω.E ((p - 1 : ℕ) : ℤ) = 1 := by
      rw [hwd_eq_height hE (by omega) (by omega), hp1]
      change ω.hi (ω.period - 1) - ω.lo (ω.period - 1) + 1 = 1
      rw [hω.private_singletons.2, sub_self, zero_add]
    rw [← hwd_eq_heightB hE (by omega)]
    exact h1

/-- **Both cuts of the mate from its inner**: `InnerWords p M w PH.cells ω.E` gives `H_PH(w) = 1` and
`H_PH(M p - 1) = 1`, with no hypothesis on a strip. -/
theorem heightB_ends_of_inner {PH : Profile n} {ω : MarkedInner} {p M : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hwp : ω.width < p) (hM : 1 ≤ M)
    (hsP : Prof.span PH = M * p + ω.width)
    (hP : InnerWords p M ω.width PH.cells ω.E) :
    heightB PH.cells ω.width = 1 ∧ heightB PH.cells (M * p - 1) = 1 := by
  obtain ⟨hw1, hp1⟩ := heightB_inner_ends hω hp
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hspE : span ω.E = p + ω.width := by
    have : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp] at this
    exact_mod_cast this
  have hc := Profile.isConnectedSkew_cells PH
  have hsc : span PH.cells = M * p + ω.width := by rw [Prof.span_cells]; exact hsP
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p hM
  constructor
  · rw [heightB_first_eq (B' := ω.E) (fun k hk => by
      have := hP.first (k := k) (by omega) (by omega)
      exact this), hw1]
  · have e := heightB_tail_eq (B := PH.cells) (B' := ω.E) hc hE (w := ω.width) (by omega)
      (by omega) (fun k hk => by
        have := hP.last hM (k := k) hk
        rw [hsc, hspE]
        exact this)
    rw [hsc, hspE, show M * p + ω.width - ω.width - 1 = M * p - 1 by omega,
      show p + ω.width - ω.width - 1 = p - 1 by omega] at e
    rw [e, hp1]

/-- **Equal end selections from the symmetric inner.** -/
theorem endSelAgree_of_innerWordsSym {PH : Profile n} {Q : Profile n'} {p w : ℕ} {K : Diagram}
    (hwp : w < p) (hwP : w < Prof.span PH) (hwQ : w < Prof.span Q)
    (hP : InnerWordsSym p PH.cells K) (hQ : InnerWordsSym p Q.cells K) :
    EndSelAgree PH Q w where
  col k h1 h2 := by
    have a := (hP.1 k (by omega)).2
    have b := (hQ.1 k (by omega)).2
    have hy : wordY PH.cells k = wordY Q.cells k := a.trans b.symm
    rw [wordY_cells_of_colAt PH h1, wordY_cells_of_colAt Q h1] at hy
    exact iff_of_ite_eq hy
  row k h1 h2 := by
    have a := (hP.1 k (by omega)).1
    have b := (hQ.1 k (by omega)).1
    have hx : wordX PH.cells k = wordX Q.cells k := a.trans b.symm
    rw [wordX_cells_of_rowAt PH h1 (by omega), wordX_cells_of_rowAt Q h1 (by omega)] at hx
    exact iff_of_ite_eq hx
  colR k h1 h2 := by
    have hx : wordX PH.cells (Prof.span PH - k) = wordX Q.cells (Prof.span Q - k) := by
      have hsP : span PH.cells = Prof.span PH := Prof.span_cells
      have hsQ : span Q.cells = Prof.span Q := Prof.span_cells
      have a' := (hP.2 k (by omega)).1
      have b' := (hQ.2 k (by omega)).1
      rw [hsP] at a'
      rw [hsQ] at b'
      exact a'.trans b'.symm
    rw [wordX_cells_of_rowAt PH (by omega) (by omega),
      wordX_cells_of_rowAt Q (by omega) (by omega)] at hx
    exact (rowAt_span_sub (by omega)).symm.trans ((iff_of_ite_eq hx).trans (rowAt_span_sub (by omega)))
  rowR k h1 h2 := by
    have hy : wordY PH.cells (Prof.span PH - k) = wordY Q.cells (Prof.span Q - k) := by
      have hsP : span PH.cells = Prof.span PH := Prof.span_cells
      have hsQ : span Q.cells = Prof.span Q := Prof.span_cells
      have a' := (hP.2 k (by omega)).2
      have b' := (hQ.2 k (by omega)).2
      rw [hsP] at a'
      rw [hsQ] at b'
      exact a'.trans b'.symm
    rw [wordY_cells_of_colAt PH (by omega), wordY_cells_of_colAt Q (by omega)] at hy
    exact (colAt_span_sub (by omega)).symm.trans ((iff_of_ite_eq hy).trans (colAt_span_sub (by omega)))

end SkewRestorationClock.Windows
