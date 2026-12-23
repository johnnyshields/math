-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpZFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpZFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpZFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpPartition
import SkewRibbonRecognition.Cofaces.TwoCopyActual

/-!
# The rows of the extended system are the rows of `Z` other than the port

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: the fixed matrix
`D₂` of `Z = Row₂ ∘_μ J` has as rows the row flags `X_Z` other than the returned row `2r + s`, and
as columns the column flags `Y_Z` other than the returned column `t`.  These are exactly
`ampRows μ s` and `ampCols μ t t`, so a solution of the extended system solves `D₂ v = -b`.

* `ampRows_eq_betaX_twoCopy`: `e ∈ ampRows μ s ↔ e ∈ X_Z ∧ e ≠ 2r + s`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

private theorem ex_shift' (P : ℤ → Prop) (c e : ℤ) : (∃ i, P i ∧ c + i = e) ↔ P (e - c) := by
  constructor
  · rintro ⟨i, hi, rfl⟩; simpa using hi
  · intro h; exact ⟨e - c, h, by ring⟩

variable {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) {s t : ℤ}
  (hph : μ.IsPhases s t)
include hl hW hca hph

theorem ampRows_eq_betaX_twoCopy (e : ℤ) :
    e ∈ ampRows μ s ↔ (e ∈ betaX (twoCopy μ) ∧ e ≠ 2 * μ.period + s) := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, hXr, hcopy, hXs, hXN, -⟩ := ordWords hl hW hca hph
  have hXv := ordXw_width hl hW hca hph
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ (span μ.E : ℤ) ∧ Xw μ.E x = 1 :=
    mem_betaX_iff_Xw hJ
  have hN : (span μ.E : ℤ) = μ.period + μ.width := hsp
  have hXv' : (s < μ.width → Xw μ.E μ.width = 1) ∧ (¬ s < μ.width → Xw μ.E μ.width = 0) := by
    constructor <;> intro h <;> rw [hXv] <;> simp [h]
  have hcp : ∀ b : ℤ, 1 ≤ b → b < μ.width →
      (b = s → Xw μ.E (μ.period + b) = Xw μ.E b + 1) ∧
      (b ≠ s → Xw μ.E (μ.period + b) = Xw μ.E b) := fun b h1 h2 => by
    have := hcopy b h1 h2
    constructor <;> intro h <;> rw [this] <;> simp [h]
  rw [mem_betaX_twoCopy hl hW hca hph]
  unfold ampRows fixedRowsA fixedRows ampBp privX
  simp only [mem_ordBp, mem_ordBm, Finset.mem_union, Finset.mem_erase, Finset.mem_image,
    Finset.mem_filter, ex_shift', hX]
  by_cases hA : e < μ.period
  · omega
  by_cases hB : e = μ.period
  · have a1 : Xw μ.E e = 0 := by rw [hB]; exact hXr
    omega
  by_cases hC : e < μ.period + μ.width
  · have hb := hcp (e - μ.period) (by omega) (by omega)
    have e' : μ.period + (e - μ.period) = e := by ring
    rw [e'] at hb
    obtain ⟨h1, h2⟩ := hb
    by_cases hbs : e - μ.period = s
    · have := h1 hbs
      have : Xw μ.E (e - μ.period) = 0 := by rw [hbs]; exact hXs
      omega
    · have := h2 hbs
      omega
  by_cases hD : e = μ.period + μ.width
  · have a0 : Xw μ.E e = 1 := by rw [hD]; exact hXN
    have a1 : Xw μ.E (e - μ.period) = Xw μ.E μ.width := by
      rw [show e - μ.period = μ.width by omega]
    have := hXv'.1; have := hXv'.2
    omega
  by_cases hE : e < 2 * μ.period
  · omega
  by_cases hF : e - 2 * μ.period ≤ μ.width
  · by_cases hx0 : e - 2 * μ.period = 0
    · omega
    · have a2 : Xw μ.E (e - 2 * μ.period) = Xw μ.E (e - 2 * μ.period) := rfl
      by_cases hxs : e - 2 * μ.period = s
      · have : Xw μ.E (e - 2 * μ.period) = 0 := by rw [hxs]; exact hXs
        omega
      · omega
  · omega


theorem ampCols_eq_betaY_twoCopy (e : ℤ) :
    e ∈ ampCols μ t t ↔ (e ∈ betaY (twoCopy μ) ∧ e ≠ t) := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, hts, hv1, hvr, hsp, -, -, -, -, hYr, hcopy, hYt, hYv, -⟩ :=
    ordWords hl hW hca hph
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < (span μ.E : ℤ) ∧ Yw μ.E y = 1 :=
    mem_betaY_iff_Yw hJ
  have hY0 : Yw μ.E 0 = 1 := Yw_zero _
  have hcp : ∀ b : ℤ, 1 ≤ b → b < μ.width →
      (b = t → Yw μ.E (μ.period + b) = Yw μ.E b - 1) ∧
      (b ≠ t → Yw μ.E (μ.period + b) = Yw μ.E b) := fun b h1 h2 => by
    have := hcopy b h1 h2
    constructor <;> intro h <;> rw [this] <;> simp [h]
  have hYr' : (0 < t → Yw μ.E μ.period = 1) ∧ (¬ 0 < t → Yw μ.E μ.period = 0) := by
    constructor <;> intro h <;> rw [hYr] <;> simp [h]
  rw [mem_betaY_twoCopy hl hW hca hph]
  unfold ampCols fixedColsA ampCp privY
  simp only [mem_ordCp, mem_ordCm, Finset.mem_union, Finset.mem_erase, Finset.mem_image,
    Finset.mem_filter, ex_shift', hY, hsp]
  by_cases hA : e < 0
  · omega
  by_cases hB : e < μ.period
  · omega
  by_cases hC : e = μ.period
  · have hYe : (0 < t → Yw μ.E e = 1) ∧ (¬ 0 < t → Yw μ.E e = 0) := by rw [hC]; exact hYr'
    have := hYe.1; have := hYe.2
    have a0 : Yw μ.E (e - μ.period) = 1 := by rw [hC, sub_self]; exact hY0
    omega
  by_cases hD : e < μ.period + μ.width
  · have hb := hcp (e - μ.period) (by omega) (by omega)
    have e' : μ.period + (e - μ.period) = e := by ring
    rw [e'] at hb
    obtain ⟨h1, h2⟩ := hb
    by_cases hbt : e - μ.period = t
    · have := h1 hbt
      have a0 : Yw μ.E (e - μ.period) = 1 := by rw [hbt]; exact hYt
      omega
    · have := h2 hbt
      omega
  by_cases hE : e = μ.period + μ.width
  · have a0 : Yw μ.E (e - μ.period) = 0 := by
      rw [show e - μ.period = μ.width by omega]; exact hYv
    omega
  by_cases hF : e < 2 * μ.period
  · omega
  by_cases hG : e = 2 * μ.period
  · have a0 : Yw μ.E (e - 2 * μ.period) = 1 := by rw [hG, sub_self]; exact hY0
    omega
  · omega

end SkewRibbonRecognition
