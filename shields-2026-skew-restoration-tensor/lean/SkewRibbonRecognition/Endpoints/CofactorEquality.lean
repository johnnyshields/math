-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CofactorEquality.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CofactorEquality.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CofactorEquality.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.CofactorLeftRecord
import SkewRibbonRecognition.Endpoints.CofactorDuality
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolveActual
import SkewRibbonRecognition.Cofaces.RowRecordBlock

/-!
# The endpoint cofactor equality and the support duality

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`), the case `s = v`, `t = 0`, `0 < w < v`,
`δ = v - w`.

The complete mark solves are
`L_w(0) = -A_{w,0}(W) / Γ` (`leftRecord_zero_cofactor`) and
`G'_δ = A_{v,δ}(W) / Γ` (`mark_solve_lists`), with `Γ = A_{v,0}(W) ≠ 0`.  Given the `n = 0`
case of `ph:row-value` at the actual letters, `L_w(0) = -G'_δ`, they give the cofactor equality
`A_{w,0}(W) = A_{v,δ}(W)`, and then, since every existing cofactor is nonzero and a cofactor at an
absent label is zero, `w ∈ X_J ↔ δ ∈ Y_J`.

* `rowRecordAt_zero_cofactor`: `[u⁰] L_w = -A_{w,0}(W) / A_{v,0}(W)` at every label `w ≤ v`,
  present as a native row or not.
* `endpoint_cofactor_eq`: the row value `[u⁰] L_w = -G'_δ` gives `A_{w,0}(W) = A_{v,δ}(W)`.
* `endpoint_duality`: the support equivalence `w ∈ X_J ↔ δ ∈ Y_J`.

The row value is a hypothesis here, stated on the actual letters `hF` and the actual coframe
coordinate `G'_δ` of `J` (zero when `δ` is no column).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison


section Flags

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)
include hl hc hph hW

/-- The row and column lists of the mark `W` against the proper lists of `J`. -/
theorem ordinary_mark_flags :
    (∀ y, 0 < y → ((∃ j, (cellProfile μ.E).2.zeta j = y) ↔
      ∃ j, properCols (cellProfile μ.E).2 j = y)) ∧
    (∀ y, (∃ i, (cellProfile μ.W).2.xi i = y) ↔
      y = s ∨ ((∃ i, properRows (cellProfile μ.E).2 i = y) ∧ y ≤ μ.width)) ∧
    (∀ y, (∃ j, (cellProfile μ.W).2.zeta j = y) ↔
      y = 0 ∨ ((∃ j, properCols (cellProfile μ.E).2 j = y) ∧ y ≤ μ.width)) ∧
    (∀ i, properRows (cellProfile μ.E).2 i ≠ s) := by
  classical
  have hph' : μ.HasPhases s t := Or.inr ⟨hW, hph⟩
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hWc := pivot_connected_W hl hc hph hW
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨-, hY1, -, -⟩ := ordinary_slots hl hc hph hW
  have hsX := ordinary_s_not_mem_betaX hl hph' hc
  have hxi0 : (cellProfile μ.E).2.xi 0 = μ.period + μ.width := by
    rw [← span_eq_xi_zero hJ, hspan]
  have hBX := pivot_betaX_W hl hc hph hW
  have hBY := pivot_betaY_W hl hc hph hW
  have hcol0 : ∀ y, 0 < y → ((∃ j, (cellProfile μ.E).2.zeta j = y) ↔
      ∃ j, properCols (cellProfile μ.E).2 j = y) := by
    intro y hy
    constructor
    · rintro ⟨j, hj⟩
      have hjl : j ≠ Fin.last _ := by rintro rfl; rw [Profile.zeta_last] at hj; omega
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
      exact ⟨k, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩
  have hX : ∀ y, (∃ i, (cellProfile μ.W).2.xi i = y) ↔
      y = s ∨ ((∃ i, properRows (cellProfile μ.E).2 i = y) ∧ y ≤ μ.width) := by
    intro y
    rw [← Endpoints.mem_betaX_iff, hBX, Finset.mem_insert, cutBp, Finset.mem_filter,
      Endpoints.mem_betaX_iff]
    refine or_congr_right (and_congr_left fun hy => ?_)
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr (show i ≠ 0 from by
        rintro rfl; rw [hxi0] at hi; omega)
      exact ⟨i', hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.succ, hi⟩
  have hY : ∀ y, (∃ j, (cellProfile μ.W).2.zeta j = y) ↔
      y = 0 ∨ ((∃ j, properCols (cellProfile μ.E).2 j = y) ∧ y ≤ μ.width) := by
    intro y
    rw [← Endpoints.mem_betaY_iff, hBY, Finset.mem_insert, cutCp, Finset.mem_filter,
      Endpoints.mem_betaY_iff]
    have htE : ∃ j, (cellProfile μ.E).2.zeta j = t := by
      rw [← Endpoints.mem_betaY_iff, mem_betaY_iff_Yw hJ]
      refine ⟨ht0, ?_, hY1⟩
      rw [hspan]; omega
    constructor
    · rintro (hyt | ⟨hy, hyv, hyt⟩)
      · rw [hyt]
        rcases ht0.lt_or_eq with h | h
        · exact Or.inr ⟨(hcol0 _ h).mp htE, by omega⟩
        · exact Or.inl h.symm
      · rcases ((mem_betaY_iff_Yw hJ y).mp (Endpoints.mem_betaY_iff.mpr hy)).1.lt_or_eq with h | h
        · exact Or.inr ⟨(hcol0 _ h).mp hy, hyv⟩
        · exact Or.inl h.symm
    · rintro (hy0 | ⟨hy, hyv⟩)
      · by_cases hyt : y = t
        · exact Or.inl hyt
        · exact Or.inr ⟨⟨Fin.last _, by rw [Profile.zeta_last, hy0]⟩, by omega, hyt⟩
      · by_cases hyt : y = t
        · exact Or.inl hyt
        · obtain ⟨j, hj⟩ := hy
          exact Or.inr ⟨⟨j.castSucc, hj⟩, hyv, hyt⟩
  have hs : ∀ i, properRows (cellProfile μ.E).2 i ≠ s := fun i hi =>
    hsX (Endpoints.mem_betaX_iff.mpr ⟨i.succ, hi⟩)
  exact ⟨hcol0, hX, hY, hs⟩

end Flags

section Endpoint

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) (hW : μ.W.Nonempty)
  (hph : μ.IsPhases (μ.width : ℤ) 0)
include hl hc hph hW

/-- The coframe coordinate `G'_δ` of `J`, and `0` when `δ` is no proper column. -/
noncomputable def coframeCoordOrZero (J : Diagram) (δ : ℤ) : FractionRing Lambda := by
  classical
  exact if h : ∃ j, properCols (cellProfile J).2 j = δ then cofaceG (cellProfile J).2 h.choose
    else 0

/-- **The order-zero left record at a label `w ≤ v`** is `-A_{w,0}(W) / A_{v,0}(W)`, whether or not
`w` is a native row (a non-row gives zero on both sides). -/
theorem rowRecordAt_zero_cofactor {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ 0)
    {w : ℤ} (hwv : w < μ.width) (hw0 : 0 < w) :
    PowerSeries.coeff 0 (rowRecordAt hF μ.period.toNat (μ.width : ℤ) B₀ C₀ w) =
      -algebraMap Lambda (FractionRing Lambda) (markCofactor μ.W w 0) /
        algebraMap Lambda (FractionRing Lambda) (markCofactor μ.W μ.width 0) := by
  classical
  have hph' : μ.HasPhases (μ.width : ℤ) 0 := Or.inr ⟨hW, hph⟩
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hA := (ordinary_mark_solve hl hc hph hW).1
  have hA' : algebraMap Lambda (FractionRing Lambda) (markCofactor μ.W μ.width 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr hA
  have hBX := pivot_betaX_W hl hc hph hW
  have hBY := pivot_betaY_W hl hc hph hW
  have hsX := ordinary_s_not_mem_betaX hl hph' hc
  have hXW : ∀ y, (∃ i, (cellProfile μ.W).2.xi i = y) ↔
      y = (μ.width : ℤ) ∨ (y ∈ betaX μ.E ∧ y ≤ μ.width) := fun y => by
    rw [← Endpoints.mem_betaX_iff, hBX, Finset.mem_insert, cutBp, Finset.mem_filter]
  have hYW : ∀ y, (∃ j, (cellProfile μ.W).2.zeta j = y) ↔
      y = 0 ∨ (y ∈ betaY μ.E ∧ y ≤ μ.width ∧ y ≠ 0) := fun y => by
    rw [← Endpoints.mem_betaY_iff, hBY, Finset.mem_insert, cutCp, Finset.mem_filter]
  have hB' : ∀ x, x ∈ Finset.univ.image B₀ ↔
      x ∈ betaX μ.E ∧ 0 < x ∧ x < (μ.period.toNat : ℤ) := fun x => by rw [hrz]; exact hB x
  have hC' : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < (μ.period.toNat : ℤ) ∧ y ≠ 0 := fun y => by rw [hrz]; exact hC y
  have h0 := ordinary_blockZero_det_ne_zero hl hW hc hph B₀ C₀ hBi hCi hB hC
  have key := fun b => leftRecord_zero_cofactor (k := k) (cellProfile μ.W).2 μ.period.toNat
    (μ.width : ℤ) (μ.width : ℤ) le_rfl (by omega) (betaX μ.E) (betaY μ.E) (fun x hx => betaX_pos hx) hsX hXW
    hYW B₀ C₀ hBi hB' hC' h0 hA b
  unfold rowRecordAt
  by_cases hex : ∃ b, B₀ b = w
  · rw [dif_pos hex, key]
    rw [if_pos (by rw [hex.choose_spec]; omega), hex.choose_spec]
    rfl
  · rw [dite_eq_right hex]
    have hwX : w ∉ betaX μ.E := fun h => hex (by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 ((hB w).2 ⟨h, hw0, by omega⟩)
      exact ⟨i, hi⟩)
    have : ¬ ∃ i, (cellProfile μ.W).2.xi i = w := fun h => by
      rcases (hXW w).1 h with h | ⟨h, -⟩
      · omega
      · exact hwX h
    have hz : markCofactor μ.W w 0 = 0 := keyedAdj_eq_zero_of_not_row _ this
    rw [hz]
    simp

/-- **The cofactor equality.**  The `n = 0` row value `[u⁰] L_w = -G'_δ` at the actual letters gives
`A_{w,0}(W) = A_{v,δ}(W)`. -/
theorem endpoint_cofactor_eq {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ 0)
    {w : ℤ} (hwv : w < μ.width) (hw0 : 0 < w)
    (hrow : PowerSeries.coeff 0 (rowRecordAt hF μ.period.toNat (μ.width : ℤ) B₀ C₀ w) =
      -coframeCoordOrZero μ.E ((μ.width : ℤ) - w)) :
    markCofactor μ.W w 0 = markCofactor μ.W μ.width ((μ.width : ℤ) - w) := by
  classical
  have hph' : μ.HasPhases (μ.width : ℤ) 0 := Or.inr ⟨hW, hph⟩
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hc hph
  have hA := (ordinary_mark_solve hl hc hph hW).1
  have hA' : algebraMap Lambda (FractionRing Lambda) (markCofactor μ.W μ.width 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).mpr hA
  have h1 := rowRecordAt_zero_cofactor hl hc hW hph B₀ C₀ hBi hCi hB hC hwv hw0
  rw [h1] at hrow
  have hG : coframeCoordOrZero μ.E ((μ.width : ℤ) - w) =
      algebraMap Lambda (FractionRing Lambda) (markCofactor μ.W μ.width ((μ.width : ℤ) - w)) /
        algebraMap Lambda (FractionRing Lambda) (markCofactor μ.W μ.width 0) := by
    unfold coframeCoordOrZero
    by_cases hj : ∃ j, properCols (cellProfile μ.E).2 j = (μ.width : ℤ) - w
    · rw [dif_pos hj]
      obtain ⟨-, hX, hY, hs⟩ := ordinary_mark_flags hl hc hph hW
      obtain ⟨-, hGm, -⟩ := mark_solve_lists (cellProfile μ.E).2 (cellProfile μ.W).2 hX hY hs hsv
      exact hGm hj.choose _ hj.choose_spec (by omega)
    · rw [dite_eq_right hj]
      obtain ⟨-, hX, hY, hs⟩ := ordinary_mark_flags hl hc hph hW
      have hz : markCofactor μ.W μ.width ((μ.width : ℤ) - w) = 0 := by
        refine keyedAdj_eq_zero_of_not_col _ fun hcol => ?_
        rcases (hY _).1 hcol with h | ⟨h, -⟩
        · omega
        · exact hj h
      rw [hz]
      simp
  rw [hG] at hrow
  have : algebraMap Lambda (FractionRing Lambda) (markCofactor μ.W w 0) =
      algebraMap Lambda (FractionRing Lambda) (markCofactor μ.W μ.width ((μ.width : ℤ) - w)) := by
    rw [neg_div] at hrow
    have := neg_inj.mp hrow
    rwa [div_left_inj' hA'] at this
  exact IsFractionRing.injective Lambda _ this

/-- **The endpoint duality.**  From the `n = 0` row value, `w ∈ X_J ↔ δ ∈ Y_J` for `δ = v - w`. -/
theorem endpoint_duality {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ 0)
    {w : ℤ} (hwv : w < μ.width) (hw0 : 0 < w)
    (hrow : PowerSeries.coeff 0 (rowRecordAt hF μ.period.toNat (μ.width : ℤ) B₀ C₀ w) =
      -coframeCoordOrZero μ.E ((μ.width : ℤ) - w)) :
    w ∈ betaX μ.E ↔ ((μ.width : ℤ) - w) ∈ betaY μ.E := by
  have hBX := pivot_betaX_W hl hc hph hW
  have hBY := pivot_betaY_W hl hc hph hW
  have heq := endpoint_cofactor_eq hl hc hW hph B₀ C₀ hBi hCi hB hC hwv hw0 hrow
  have hv : (μ.width : ℤ) ∈ betaX μ.W := by rw [hBX]; exact Finset.mem_insert_self _ _
  have h0 : (0 : ℤ) ∈ betaY μ.W := by rw [hBY]; exact Finset.mem_insert_self _ _
  have := mem_betaX_iff_mem_betaY_of_markCofactor_eq μ.W hv h0 heq
  rw [hBX, hBY, Finset.mem_insert, Finset.mem_insert, cutBp, cutCp, Finset.mem_filter,
    Finset.mem_filter] at this
  constructor
  · intro hw
    rcases this.1 (Or.inr ⟨hw, by omega⟩) with h | ⟨h, -⟩
    · omega
    · exact h
  · intro hd
    rcases this.2 (Or.inr ⟨hd, by omega, by omega⟩) with h | ⟨h, -⟩
    · omega
    · exact h

end Endpoint

end SkewRibbonRecognition
