-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Hat/Legal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Hat/Legal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Hat/Legal.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Hat.Marks

/-!
# Legality of the dual data

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:hat-dual`), the proof that `(E, Ŵ + e, v - e, (b))` satisfies I--IV.

* (I) the dual mark is maximal: every cell of `E` on a marked diagonal outside the dual mark lies
  on the lower boundary of `E`, and its translate by `v - e` leaves `E`;
* (II) the width and the period are unchanged;
* (III) `E ∖ W'` and `E ∖ (W' + v - e)` have rows given by the explicit tails, and are connected
  skew by the diagonal criterion;
* (IV) the hatted middle lies on the diagonals `[w + 1, q - 2]`, two contents away from every
  periodic hatted mark.

**Differs from the paper's route.**  The paper reads the middle and the two complements off the
tail picture; here every row interval is computed from the offsets of the original mark, and the
connected skew shape is obtained from the diagonal criterion `isConnectedSkew_of_rows`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Coincident.Hat

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner} {s t : ℤ}

theorem ite_t {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem pair_eq_cell (ω : MarkedInner) (i k : ℤ) :
    ((i, i + k) : ℤ × ℤ) = ω.cell (k - minContent ω.E) i := by
  unfold cell
  ext <;> simp

/-! ### Maximality (I) -/

theorem dual_isMaximal (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω)
    (hp : Phases ω s t) : (dual ω).IsMaximal := by
  have hnon := dual_isNonemptyMark h hc hf hp
  refine IsMaximalAtDisplacement.isMaximal h.isConnectedSkew_E hnon ?_
  intro W'' hW'' hlt hsk hcont hsub
  obtain ⟨z, hz, hzn⟩ := Finset.exists_of_ssubset hlt
  have hzE : z ∈ ω.E := Finset.mem_powerset.mp hW'' hz
  have hcz : content z ∈ contents (dual ω).W := by
    rw [← hcont]; exact content_mem_contents hz
  obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp hcz
  obtain ⟨a', r', rfl, b1, b2, -⟩ := dual_W_range h hc hy
  obtain ⟨a, r, rfl⟩ := ω.exists_cell z
  have haa : a = a' := by
    have := content_cell ω a r
    have := content_cell ω a' r'
    omega
  subst haa
  have hz2 : ω.cell a r + (dual ω).v ∈ ω.E := hsub (mem_translate.mpr (by simpa using hz))
  have e := cell_add_v (dual ω) a r
  rw [dual_period, dual_rowShift] at e
  simp only [dual_cell] at e
  rw [e] at hz2
  rw [h.mem_E] at hzE hz2
  rw [mem_dual_W h hc] at hzn
  have := (hp.lo_off a b1 b2)
  have hq := h.width_lt_period
  omega

/-! ### Removals (III) -/

theorem mem_sdiff_W_cell (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t)
    (a r : ℤ) :
    ω.cell a r ∈ ω.E \ (dual ω).W ↔
      t ≤ a ∧ a ≤ ω.period + ω.widthZ - 1 ∧ ω.lo a ≤ r ∧
        r ≤ (if a < ω.widthZ then ω.lo a else ω.hi a) := by
  have hq := h.width_lt_period
  have ht := hp.t_lt
  have ht1 := hp.t_pos
  rw [Finset.mem_sdiff, h.mem_E, mem_dual_W h hc]
  by_cases h0 : 0 ≤ a
  · by_cases h1 : a < ω.widthZ
    · have := hp.lo_off a h0 (by omega)
      have := h.lo_le_hi (a := a) h0 (by omega)
      simp only [h1, ↓reduceIte]
      omega
    · simp only [h1, ↓reduceIte]
      omega
  · omega

theorem dual_removal_lower (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t) :
    IsConnectedSkew (ω.E \ (dual ω).W) := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have ht := hp.t_lt
  have ht1 := hp.t_pos
  refine isConnectedSkew_of_rows _ (minContent ω.E + t) (minContent ω.E + ω.period + ω.widthZ - 1)
    (fun k => ω.lo (k - minContent ω.E))
    (fun k => if k - minContent ω.E < ω.widthZ then ω.lo (k - minContent ω.E)
      else ω.hi (k - minContent ω.E)) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k
    rw [pair_eq_cell, mem_sdiff_W_cell h hc hp]
    try dsimp only
    split_ifs <;> omega
  · intro k hk1 hk2
    try dsimp only
    split_ifs with hh
    · exact le_rfl
    · exact h.lo_le_hi (by omega) (by omega)
  · intro k hk1 hk2
    try dsimp only
    have e : k - 1 - minContent ω.E = k - minContent ω.E - 1 := by ring
    rw [e]
    exact h.bit_lo (a := k - minContent ω.E) (by omega) (by omega)
  · intro k hk1 hk2
    try dsimp only
    have e : k - 1 - minContent ω.E = k - minContent ω.E - 1 := by ring
    rw [e]
    by_cases ha : k - minContent ω.E < ω.widthZ
    · rw [ite_t ha, ite_t (by omega)]
      exact h.bit_lo (a := k - minContent ω.E) (by omega) (by omega)
    · by_cases hb : k - minContent ω.E = ω.widthZ
      · rw [ite_f ha, ite_t (by omega)]
        have h1 := h.bit_lo (a := k - minContent ω.E) (by omega) (by omega)
        have h2 := h.lo_w_eq_hi_w
        rw [hb] at h1 ⊢
        have e2 : ω.widthZ - 1 = ω.widthZ - 1 := rfl
        omega
      · rw [ite_f ha, ite_f (by omega)]
        exact h.bit_hi (a := k - minContent ω.E) (by omega) (by omega)
  · try dsimp only
    have e : minContent ω.E + t - minContent ω.E = t := by ring
    rw [e, ite_t (by omega)]
  · try dsimp only
    have e : minContent ω.E + ω.period + ω.widthZ - 1 - minContent ω.E =
        ω.period + ω.widthZ - 1 := by ring
    rw [e, ite_f (by omega)]
    exact h.lo_last

theorem mem_sdiff_U_cell (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t)
    (a r : ℤ) :
    ω.cell a r ∈ ω.E \ (dual ω).upper ↔
      0 ≤ a ∧ a ≤ ω.period + s - 1 ∧ (if a < ω.period then ω.lo a else ω.hi a) ≤ r ∧
        r ≤ ω.hi a := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hs := hp.s_lt
  have hs1 := hp.s_pos
  rw [Finset.mem_sdiff, h.mem_E]
  by_cases ha : a < ω.period
  · simp only [ha, ↓reduceIte]
    have := not_dual_upper_of_lt h hc (r := r) ha
    simp only [this, not_false_eq_true, and_true]
    omega
  · simp only [ha, ↓reduceIte]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + ω.period := ⟨a - ω.period, by ring⟩
    rw [mem_dual_upper, mem_dual_W h hc]
    by_cases hb : b ≤ ω.widthZ - 1
    · have := hp.hi_off b (by omega) hb
      have := h.lo_le_hi (a := b + ω.period) (by omega) (by omega)
      omega
    · omega

theorem dual_removal_upper (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t) :
    IsConnectedSkew (ω.E \ (dual ω).upper) := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hs := hp.s_lt
  have hs1 := hp.s_pos
  refine isConnectedSkew_of_rows _ (minContent ω.E) (minContent ω.E + ω.period + s - 1)
    (fun k => if k - minContent ω.E < ω.period then ω.lo (k - minContent ω.E)
      else ω.hi (k - minContent ω.E))
    (fun k => ω.hi (k - minContent ω.E)) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k
    rw [pair_eq_cell, mem_sdiff_U_cell h hc hp]
    try dsimp only
    split_ifs <;> omega
  · intro k hk1 hk2
    try dsimp only
    split_ifs with hh
    · exact h.lo_le_hi (by omega) (by omega)
    · exact le_rfl
  · intro k hk1 hk2
    try dsimp only
    have e : k - 1 - minContent ω.E = k - minContent ω.E - 1 := by ring
    rw [e]
    by_cases ha : k - minContent ω.E < ω.period
    · rw [ite_t ha, ite_t (by omega)]
      exact h.bit_lo (a := k - minContent ω.E) (by omega) (by omega)
    · by_cases hb : k - minContent ω.E = ω.period
      · rw [ite_f ha, ite_t (by omega)]
        have h1 := h.bit_hi (a := k - minContent ω.E) (by omega) (by omega)
        have h2 := h.lo_pred_period_eq_hi
        rw [hb] at h1 ⊢
        omega
      · rw [ite_f ha, ite_f (by omega)]
        exact h.bit_hi (a := k - minContent ω.E) (by omega) (by omega)
  · intro k hk1 hk2
    try dsimp only
    have e : k - 1 - minContent ω.E = k - minContent ω.E - 1 := by ring
    rw [e]
    exact h.bit_hi (a := k - minContent ω.E) (by omega) (by omega)
  · try dsimp only
    have e : minContent ω.E - minContent ω.E = 0 := by ring
    rw [e, ite_t (by omega)]
    exact h.lo_zero
  · try dsimp only
    rw [ite_f (by omega)]

theorem dual_removalsConnected (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t) :
    (dual ω).RemovalsConnected :=
  ⟨dual_removal_lower h hc hp, dual_removal_upper h hc hp⟩

/-! ### Hatted middle (IV) -/

theorem dual_hat_middle (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hp : Phases ω s t)
    {a r : ℤ} (hx : ω.cell a r ∈ (dual ω).middle) (hx' : ω.cell a (r + 1) ∈ (dual ω).middle) :
    ω.widthZ + 1 ≤ a ∧ a ≤ ω.period - 2 := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hs := hp.s_lt
  have ht := hp.t_lt
  have hE := ((mem_middle_dual ω).mp hx).1
  have hE' := ((mem_middle_dual ω).mp hx').1
  have hW := ((mem_middle_dual ω).mp hx).2.1
  have hW' := ((mem_middle_dual ω).mp hx').2.1
  have hU := ((mem_middle_dual ω).mp hx).2.2
  have hU' := ((mem_middle_dual ω).mp hx').2.2
  rw [h.mem_E] at hE hE'
  rw [mem_dual_W h hc] at hW hW'
  by_cases h1 : a ≤ ω.widthZ - 1
  · have := hp.lo_off a hE.1 h1
    omega
  by_cases h2 : a = ω.widthZ
  · have := h.lo_w_eq_hi_w
    subst h2
    omega
  by_cases h3 : a = ω.period - 1
  · have := h.lo_pred_period_eq_hi
    subst h3
    omega
  by_cases h4 : a < ω.period
  · omega
  · exfalso
    obtain ⟨b, rfl⟩ : ∃ b, a = b + ω.period := ⟨a - ω.period, by ring⟩
    rw [mem_dual_upper, mem_dual_W h hc] at hU
    have := hp.hi_off b (by omega) (by omega)
    omega

theorem dual_W_content (h : ω.IsLegalNonempty) (hc : ω.case = .a) {x : ℤ × ℤ}
    (hx : x ∈ (dual ω).W) :
    minContent ω.E ≤ content x ∧ content x ≤ minContent ω.E + ω.widthZ - 1 := by
  obtain ⟨a, r, rfl, b1, b2, -⟩ := dual_W_range h hc hx
  rw [content_cell]
  omega

theorem no_adjacent {c0 q w a xc yc k m : ℤ} (hwq : w < q) (hw : 0 ≤ w)
    (hx : xc - k * q = c0 + a) (ha1 : w + 1 ≤ a) (ha2 : a ≤ q - 2)
    (hy1 : c0 ≤ yc - m * q) (hy2 : yc - m * q ≤ c0 + w - 1)
    (hadj : yc = xc + 1 ∨ xc = yc + 1) : False := by
  have e : (k - m) * q = k * q - m * q := by ring
  rcases lt_trichotomy k m with hlt | heq | hgt
  · have h' : k - m ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_right h' (by omega : 0 ≤ q)
    omega
  · subst heq
    omega
  · have h' : 1 ≤ k - m := by omega
    have := mul_le_mul_of_nonneg_right h' (by omega : 0 ≤ q)
    omega

theorem dual_noHatAdjacency (h : ω.IsLegalNonempty) (hc : ω.case = .a)
    (hp : Phases ω s t) : (dual ω).NoHatAdjacency := by
  intro k m x hx y hy hadj
  obtain ⟨hx1, hx2⟩ := hx
  have hxm := mem_translate.mp hx1
  have hxm2 := mem_translate.mp hx2
  obtain ⟨a, r, hxa⟩ := ω.exists_cell (x - k • (dual ω).v)
  have hxa2 : x + eCell - k • (dual ω).v = ω.cell a (r + 1) := by
    rw [← cell_add_e, ← hxa]; abel
  rw [hxa] at hxm
  rw [hxa2] at hxm2
  obtain ⟨hlow, hhigh⟩ := dual_hat_middle h hc hp hxm hxm2
  have hxc : content x = content (ω.cell a r) + k * ω.period := by
    have : x = ω.cell a r + k • (dual ω).v := by rw [← hxa]; abel
    rw [this, content_add, content_smul]
    have : content (dual ω).v = ω.period := dual_period ω
    rw [this]
  rw [content_cell] at hxc
  have hywin : ∃ z, z ∈ translate (m • (dual ω).v) (dual ω).W ∧ content z = content y := by
    rcases hy with ⟨_, hy2⟩ | ⟨hy1, _⟩
    · exact ⟨y + eCell, hy2, content_eCell_add y⟩
    · exact ⟨y, hy1, rfl⟩
  obtain ⟨z, hz, hzc⟩ := hywin
  have hzW := dual_W_content h hc (mem_translate.mp hz)
  rw [content_sub, content_smul] at hzW
  have : content (dual ω).v = ω.period := dual_period ω
  rw [this] at hzW
  have hw := h.width_pos
  have hq := h.width_lt_period
  have := content_adj hadj
  exact no_adjacent (c0 := minContent ω.E) (q := ω.period) (w := ω.widthZ) (a := a)
    (xc := content x) (yc := content y) (k := k) (m := m) hq (by omega) (by omega) hlow hhigh
    (by omega) (by omega) this

/-! ### Legality -/

theorem dual_isNarrow (h : ω.IsLegalNonempty) (hf : FullSpanHat ω) : (dual ω).IsNarrow := by
  unfold MarkedInner.IsNarrow
  rw [dual_width hf, dual_period]
  exact ⟨by omega, h.width_lt_period⟩

/-- **`lem:hat-dual`, legality.**  For a legal case-(a) mark whose full hat is connected and has
the span of the mark, the data `(E, Ŵ + e, v - e, (b))` is a legal marked inner. -/
theorem dual_isLegal (h : ω.IsLegalNonempty) (hc : ω.case = .a) (hf : FullSpanHat ω) :
    (dual ω).IsLegal := by
  obtain ⟨s, t, hp⟩ := exists_phases_a h hc hf
  exact ⟨dual_isWellFormed h hc hf hp, dual_isMaximal h hc hf hp, dual_isNarrow h hf,
    dual_removalsConnected h hc hp, dual_noHatAdjacency h hc hp⟩

end SkewRibbonPeriod.Coincident.Hat
