-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveResidualClosure.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveResidualClosure.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveResidualClosure.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveInnerPhase
import SkewRibbonPeriod.Aligned.LiftSection.PositiveLists
import SkewGluing.Coding.Ordinary

/-!
# Closure of the beta lists of the inner of a positive ordinary-(a) mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`): the facts about the lists
`ξ_E`, `ζ_E` of the inner `E` of a legal ordinary-(a) mark with coincident phases `(τ, τ)` that
let the native vector of the positive section solve every row of a row probe other than the
contact row.

With `q` the period and `w` the width (`0 < τ < w < q`):

* `q ∉ ξ_E` and `q ∈ ζ_E`, `w ∉ ζ_E`, and `ξ_E ⊆ [1, q + w]`;
* `y ∈ ξ_E`, `y > q`, `y ≢ τ (mod q)` implies `y - q ∈ ξ_E`;
* `r ∈ ζ_E`, `0 < r ≤ w`, `r ≠ τ` implies `r < w` and `r + q ∈ ζ_E`.

They are the offsets of the diagonals of `E` at the positions `[0, w - 1]` and `[q, q + w - 1]`
(`ord_offsets`), read on the bits `A_k = ℓ_{k-1} - ℓ_k`, `B_k = h_{k-1} - h_k`
(`scripts/check_positive_residual_rows.py`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

variable {η : MarkedInner}

theorem Xw_inner {k : ℤ} (h : η.IsLegalNonempty) (h1 : 1 ≤ k) (h2 : k < η.period + η.widthZ) :
    Xw η.E k = η.hi (k - 1) - η.hi k := by
  have hsp := h.span_eq
  unfold Xw
  rw [if_neg (by omega), if_neg (by omega)]
  unfold wordB bitB MarkedInner.hi
  have e : minContent η.E + (k - 1) = minContent η.E + k - 1 := by ring
  rw [e]

theorem Yw_inner {k : ℤ} (h : η.IsLegalNonempty) (h1 : 1 ≤ k) (h2 : k < η.period + η.widthZ) :
    Yw η.E k = η.lo (k - 1) - η.lo k := by
  have hsp := h.span_eq
  unfold Yw
  rw [if_neg (by omega), if_neg (by omega)]
  unfold wordA bitA MarkedInner.lo
  have e : minContent η.E + (k - 1) = minContent η.E + k - 1 := by ring
  rw [e]

/-- The list data of the inner of a positive ordinary-(a) mark at coincident phases. -/
structure PositiveClosure (XE YE : Finset ℤ) (q w τ : ℤ) : Prop where
  q_not_mem : q ∉ XE
  q_mem : q ∈ YE
  w_not_mem : w ∉ YE
  X_le : ∀ y ∈ XE, y ≤ q + w
  X_shift : ∀ y ∈ XE, q < y → y % q ≠ τ → y - q ∈ XE
  Y_shift : ∀ r ∈ YE, 0 < r → r ≤ w → r ≠ τ → r < w ∧ r + q ∈ YE

theorem positive_closure (h : η.IsLegalNonempty) (hc : η.case = .a) {τ : ℤ}
    (hph : η.IsPhases τ τ) :
    PositiveClosure (betaX η.E) (betaY η.E) η.period η.widthZ τ := by
  have hE := h.isConnectedSkew_E
  have hw := h.width_pos
  have hq := h.width_lt_period
  have hsp := h.span_eq
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hmix : ¬ η.case.IsMixed := by
    unfold AttachCase.IsMixed; rw [hc]; decide
  have hz : η.ordT = 0 := (ordT_eq_zero_iff hmix).2 hc
  have off : ∀ b : ℤ, 0 ≤ b → b ≤ η.widthZ - 1 →
      ((b < τ → η.lo (b + η.period) - η.rowShift - η.lo b = -1) ∧
        (τ ≤ b → η.lo (b + η.period) - η.rowShift - η.lo b = 0) ∧
        (τ ≤ b → η.hi (b + η.period) - η.rowShift - η.hi b = -1) ∧
        (b < τ → η.hi (b + η.period) - η.rowShift - η.hi b = 0)) := by
    intro b h0 h1
    have := (ord_offsets h hmix hph h0 h1).1 hz
    unfold dLo dHi at this
    exact this
  have bl := fun {a b : ℤ} (hb : b = a + 1) (h1 : 0 ≤ a) (h2 : b ≤ η.period + η.widthZ - 1) =>
    h.bit_lo' hb h1 h2
  have bh := fun {a b : ℤ} (hb : b = a + 1) (h1 : 0 ≤ a) (h2 : b ≤ η.period + η.widthZ - 1) =>
    h.bit_hi' hb h1 h2
  -- the position `q`
  have hq0 := off 0 le_rfl (by omega)
  have hz0 := h.lo_zero
  have hs1' := h.lo_pred_period_eq_hi
  have hpred : η.lo (η.period - 1) = η.hi (η.period - 1) := hs1'
  have bq1 := bl (a := η.period - 1) (b := η.period) (by omega) (by omega) (by omega)
  have bq2 := bh (a := η.period - 1) (b := η.period) (by omega) (by omega) (by omega)
  simp only [zero_add] at hq0
  obtain ⟨hq01, -, -, hq04⟩ := hq0
  have hlq : η.lo η.period - η.rowShift - η.lo 0 = -1 := hq01 (by omega)
  have hhq : η.hi η.period - η.rowShift - η.hi 0 = 0 := hq04 (by omega)
  have hXq : Xw η.E η.period = 0 := by
    rw [Xw_inner h (by omega) (by omega)]; omega
  have hYq : Yw η.E η.period = 1 := by
    rw [Yw_inner h (by omega) (by omega)]; omega
  -- the position `w`
  have hwd := (ord_data h hmix hph (a := η.widthZ) hw le_rfl).2.2.2.2.2.2.2 rfl
  obtain ⟨hwA, hwB, hwC⟩ := hwd.1 hz
  have hYw : Yw η.E η.widthZ = 0 := by
    rw [Yw_inner h hw (by omega)]; omega
  have hoffw := off (η.widthZ - 1) (by omega) le_rfl
  have hXw : Xw η.E η.widthZ = 1 := by
    rw [Xw_inner h hw (by omega)]
    have := hoffw.2.2.1 (by omega)
    have e : η.widthZ - 1 + η.period = η.widthZ - 1 + η.period := rfl
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    rw [mem_betaX_iff_Xw hE] at hm
    omega
  · rw [mem_betaY_iff_Yw hE]
    exact ⟨by omega, by omega, hYq⟩
  · intro hm
    rw [mem_betaY_iff_Yw hE] at hm
    omega
  · intro y hy
    rw [mem_betaX_iff_Xw hE] at hy
    omega
  · intro y hy hqy hmod
    rw [mem_betaX_iff_Xw hE] at hy ⊢
    obtain ⟨hy1, hy2, hy3⟩ := hy
    obtain ⟨a, rfl⟩ : ∃ a, y = a + η.period := ⟨y - η.period, by ring⟩
    rw [add_sub_cancel_right]
    have hne : a ≠ τ := by
      rintro rfl
      exact hmod (by rw [Int.add_emod_right]; exact Int.emod_eq_of_lt ht1 (by omega))
    have ha1 : 1 ≤ a := by omega
    have e : a - 1 + η.period = a + η.period - 1 := by ring
    rcases lt_or_eq_of_le (show a ≤ η.widthZ by omega) with hlt | heq
    · refine ⟨ha1, by omega, ?_⟩
      rw [Xw_inner h (by omega) (by omega)]
      rw [Xw_inner h (by omega) (by omega)] at hy3
      have o1 := off (a - 1) (by omega) (by omega)
      have o2 := off a (by omega) (by omega)
      rw [e] at o1
      have e2 : a + η.period - 1 = a + η.period - 1 := rfl
      rcases lt_or_gt_of_ne hne with hl | hg
      · have := o1.2.2.2 (by omega)
        have := o2.2.2.2 (by omega)
        omega
      · have := o1.2.2.1 (by omega)
        have := o2.2.2.1 (by omega)
        omega
    · subst heq
      exact ⟨ha1, by omega, hXw⟩
  · intro r hr hr0 hrw hrt
    have hYr := hr
    rw [mem_betaY_iff_Yw hE] at hYr
    obtain ⟨hr1, hr2, hr3⟩ := hYr
    have hlt : r < η.widthZ := by
      rcases lt_or_eq_of_le hrw with h' | h'
      · exact h'
      · exfalso; subst h'; rw [hYw] at hr3; omega
    refine ⟨hlt, ?_⟩
    rw [mem_betaY_iff_Yw hE]
    refine ⟨by omega, by omega, ?_⟩
    rw [Yw_inner h (by omega) (by omega)]
    rw [Yw_inner h hr0 (by omega)] at hr3
    have o1 := off (r - 1) (by omega) (by omega)
    have o2 := off r (by omega) (by omega)
    have e : r - 1 + η.period = r + η.period - 1 := by ring
    rw [e] at o1
    rcases lt_or_gt_of_ne hrt with hl | hg
    · have := o1.1 (by omega)
      have := o2.1 (by omega)
      omega
    · have := o1.2.1 (by omega)
      have := o2.2.1 (by omega)
      omega

end SkewRibbonPeriod
