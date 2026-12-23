-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkTopZ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkTopZ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryMarkTopZ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryMarkListsZ

/-!
# The top rows and columns of the two-copy diagram are those of the finer, one period down

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("the true high mark
solve"): the proper columns of `Z = Row₂ ∘_μ J` in `[2r, 2r + v]` are `2r + b` exactly when `r + b`
is a proper column of `J`, and the proper rows of `Z` in `[2r, 2r + v)` are `2r + b` exactly when
`r + b` is a proper row of `J`.  Hence the proper rows and columns of the half-turns at most `v`
agree.

* `colsZ_top`, `rowsZ_top`, `rowsZrot_le_v`, `colsZrot_le_v`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem rows_rot_prof {n : ℕ} (P : Profile n) (y : ℤ) :
    (∃ i, properRows P.rotate i = y) ↔ (∃ j, properCols P j = P.xi 0 - y) := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    simp only [properRows, Profile.xi_rotate, Fin.rev_succ] at hi
    simp only [properCols]
    omega
  · rintro ⟨j, hj⟩
    refine ⟨j.rev, ?_⟩
    simp only [properRows, Profile.xi_rotate, Fin.rev_succ, Fin.rev_rev]
    simp only [properCols] at hj
    omega

theorem cols_rot_prof {n : ℕ} (P : Profile n) (y : ℤ) :
    (∃ j, properCols P.rotate j = y) ↔ (∃ i, properRows P i = P.xi 0 - y) := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j.rev, ?_⟩
    simp only [properCols, Profile.zeta_rotate, Fin.rev_castSucc] at hj
    simp only [properRows]
    omega
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    simp only [properCols, Profile.zeta_rotate, Fin.rev_castSucc, Fin.rev_rev]
    simp only [properRows] at hi
    omega

theorem rows_rot_cell {D : Diagram} (hD : IsConnectedSkew D) (y : ℤ) :
    (∃ i, properRows (cellProfile (SkewGluing.rotate D)).2 i = y) ↔
      (∃ i, properRows (cellProfile D).2.rotate i = y) := by
  have key : ∀ Q : AnyProfile, Q = ⟨(cellProfile D).1, (cellProfile D).2.rotate⟩ →
      ((∃ i, properRows Q.2 i = y) ↔ (∃ i, properRows (cellProfile D).2.rotate i = y)) := by
    rintro _ rfl; exact Iff.rfl
  exact key _ (cellProfile_rotate hD)

theorem cols_rot_cell {D : Diagram} (hD : IsConnectedSkew D) (y : ℤ) :
    (∃ j, properCols (cellProfile (SkewGluing.rotate D)).2 j = y) ↔
      (∃ j, properCols (cellProfile D).2.rotate j = y) := by
  have key : ∀ Q : AnyProfile, Q = ⟨(cellProfile D).1, (cellProfile D).2.rotate⟩ →
      ((∃ j, properCols Q.2 j = y) ↔ (∃ j, properCols (cellProfile D).2.rotate j = y)) := by
    rintro _ rfl; exact Iff.rfl
  exact key _ (cellProfile_rotate hD)

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)
include hl hc hph hW

theorem colsZ_top (b : ℤ) (hb0 : 0 ≤ b) (hb : b ≤ μ.width) :
    (2 * μ.period + b ∈ betaY (twoCopy μ)) ↔ (μ.period + b ∈ betaY μ.E) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, hYr, hcopy, hYt, hYv, -⟩ :=
    ordWords hl hW hc hph
  rw [mem_betaY_twoCopy hl hW hc hph, mem_betaY_iff_Yw hJ]
  simp only [mem_ordCp, mem_ordCm]
  have hY0 : Yw μ.E 0 = 1 := Yw_zero _
  by_cases hbv : b = μ.width
  · subst hbv
    constructor
    · rintro (h | h | h | h | h | h)
      · omega
      · omega
      · omega
      · omega
      · have : Yw μ.E (2 * μ.period + μ.width - 2 * μ.period) = 1 := h.2.1
        rw [show 2 * μ.period + (μ.width : ℤ) - 2 * μ.period = μ.width by ring, hYv] at this
        omega
      · omega
    · rintro ⟨-, h2, -⟩; omega
  · have hb' : b < μ.width := lt_of_le_of_ne hb hbv
    constructor
    · rintro (h | h | h | h | h | h)
      · omega
      · omega
      · omega
      · omega
      · obtain ⟨-, h2, h3⟩ := h
        rw [show 2 * μ.period + b - 2 * μ.period = b by ring] at h2 h3
        refine ⟨by omega, by omega, ?_⟩
        rcases eq_or_lt_of_le hb0 with h0 | h0
        · subst h0
          rw [add_zero, hYr]
          have : (0:ℤ) < t := by omega
          simp [this]
        · rw [hcopy b (by omega) hb']; simp [h3, h2]
      · omega
    · rintro ⟨h1, h2, h3⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, ?_, ?_⟩))))
      · rw [show 2 * μ.period + b - 2 * μ.period = b by ring]
        rcases eq_or_lt_of_le hb0 with h0 | h0
        · subst h0; exact hY0
        · have := hcopy b (by omega) hb'
          by_cases hbt : b = t
          · subst hbt; rw [if_pos rfl] at this; omega
          · rw [if_neg hbt] at this; omega
      · rw [show 2 * μ.period + b - 2 * μ.period = b by ring]
        intro hbt
        rcases eq_or_lt_of_le hb0 with h0 | h0
        · subst h0; rw [add_zero, hYr] at h3
          have : ¬ (0 < t) := by omega
          simp [this] at h3
        · have := hcopy b (by omega) hb'
          subst hbt; rw [if_pos rfl] at this; omega


theorem rowsZ_top (b : ℤ) (hb0 : 0 ≤ b) (hb : b < μ.width) :
    (2 * μ.period + b ∈ betaX (twoCopy μ)) ↔ (μ.period + b ∈ betaX μ.E) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, hXr, hcopy, hXs, hXN, -⟩ := ordWords hl hW hc hph
  rw [mem_betaX_twoCopy hl hW hc hph, mem_betaX_iff_Xw hJ]
  simp only [mem_ordBp, mem_ordBm]
  rcases eq_or_lt_of_le hb0 with h0 | h0
  · subst h0
    rw [add_zero, add_zero]
    constructor
    · rintro (h | h | h | h | h | h)
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · rintro ⟨-, -, h3⟩
      rw [hXr] at h3; omega
  · have hc' := hcopy b (by omega) hb
    constructor
    · rintro (h | h | h | h | h | h)
      · omega
      · omega
      · omega
      · omega
      · obtain ⟨-, h3⟩ := h
        rw [show 2 * μ.period + b - 2 * μ.period = b by ring] at h3
        have hbs : b ≠ s := fun e => by rw [e, hXs] at h3; omega
        refine ⟨by omega, by omega, ?_⟩
        rw [hc', if_neg hbs]; omega
      · have hbs : b = s := by omega
        subst hbs
        refine ⟨by omega, by omega, ?_⟩
        rw [hc', if_pos rfl, hXs]; simp
    · rintro ⟨-, -, h3⟩
      by_cases hbs : b = s
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
      · rw [hc', if_neg hbs] at h3
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, ?_⟩))))
        rw [show 2 * μ.period + b - 2 * μ.period = b by ring]; omega

theorem rowsZrot_le_v (y : ℤ) (hy : y ≤ μ.width) :
    (∃ i, properRows (cellProfile (SkewGluing.rotate (twoCopy μ))).2 i = y) ↔
      (∃ i, properRows (cellProfile μ.rotate.E).2 i = y) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hZ := isConnectedSkew_twoCopy hl (μ := μ)
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  rw [rows_rot_cell hZ, MarkedInner.rotate_E, rows_rot_cell hJ, rows_rot_prof, rows_rot_prof,
    properCols_ex_iff, properCols_ex_iff, ← Endpoints.mem_betaY_iff, ← Endpoints.mem_betaY_iff,
    ← span_eq_xi_zero hJ, ← span_eq_xi_zero hZ, span_twoCopy hl, hsp]
  by_cases hy0 : y < 0
  · constructor
    · rintro ⟨h, -⟩
      have := ((mem_betaY_iff_Yw (isConnectedSkew_twoCopy hl) _).mp h).2.1
      rw [span_twoCopy hl] at this; omega
    · rintro ⟨h, -⟩
      have := ((mem_betaY_iff_Yw hJ _).mp h).2.1
      rw [hsp] at this; omega
  · have hc1 := colsZ_top hl hc hph hW (μ.width - y) (by omega) (by omega)
    have e1 : 2 * μ.period + μ.width - y = 2 * μ.period + (μ.width - y) := by ring
    have e2 : μ.period + μ.width - y = μ.period + (μ.width - y) := by ring
    rw [e1, e2, hc1]
    have : 0 < μ.period + (μ.width - y) := by omega
    have : 0 < 2 * μ.period + (μ.width - y) := by omega
    constructor
    · rintro ⟨h, -⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩; exact ⟨h, by omega⟩


theorem colsZrot_le_v (y : ℤ) (hy : y ≤ μ.width) :
    (∃ j, properCols (cellProfile (SkewGluing.rotate (twoCopy μ))).2 j = y) ↔
      (∃ j, properCols (cellProfile μ.rotate.E).2 j = y) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hZ := isConnectedSkew_twoCopy hl (μ := μ)
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  rw [cols_rot_cell hZ, MarkedInner.rotate_E, cols_rot_cell hJ, cols_rot_prof, cols_rot_prof,
    properRows_ex_iff, properRows_ex_iff, ← Endpoints.mem_betaX_iff, ← Endpoints.mem_betaX_iff,
    ← span_eq_xi_zero hJ, ← span_eq_xi_zero hZ, span_twoCopy hl, hsp]
  by_cases hy0 : y ≤ 0
  · constructor
    · rintro ⟨h, hne⟩
      have := ((mem_betaX_iff_Xw hZ _).mp h).2.1
      rw [span_twoCopy hl] at this; omega
    · rintro ⟨h, hne⟩
      have := ((mem_betaX_iff_Xw hJ _).mp h).2.1
      rw [hsp] at this; omega
  · have hc1 := rowsZ_top hl hc hph hW (μ.width - y) (by omega) (by omega)
    have e1 : 2 * μ.period + μ.width - y = 2 * μ.period + (μ.width - y) := by ring
    have e2 : μ.period + μ.width - y = μ.period + (μ.width - y) := by ring
    rw [e1, e2, hc1]
    constructor
    · rintro ⟨h, -⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩; exact ⟨h, by omega⟩

end SkewRibbonRecognition
