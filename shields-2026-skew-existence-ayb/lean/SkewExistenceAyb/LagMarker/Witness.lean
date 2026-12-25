/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.Subst
import SkewExistenceAyb.Caps.Witness
import SkewExistenceAyb.Coefficient.LagWitness
import SkewExistenceAyb.Layers.WholeLayerAnchor

/-!
# Instances of the lag marker

A word of span `7` and its turn have `D = 2`, `ω = 1`, and satisfy every hypothesis of
`lag_marker_tests`, `lag_marker_unions` and, with the substitution `z ↦ z + z³`, of
`lag_marker_tests_subst` and `lag_marker_unions_subst`, at `s = 1`; no far border lies in range.
A word of span `6` and its turn, with `D = 2`, `ω = 0`, satisfy the hypotheses of
`lag_polynomial_union` at `δ = 1`, where the far border at `y = 3` is in range.
-/

namespace SkewExistenceAyb.LagMarker.Witness

open Finset SkewGluing SkewExistenceAyb SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers
  SkewExistenceAyb.Caps SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

/-- The hypotheses of `lag_marker_tests` and `lag_marker_unions` with `D = 2`, `ω = s = 1`. -/
theorem data : ∃ (F : Diagram) (h : Coequal F (SkewGluing.rotate F) 7),
    (∀ i < 2, uA h.left i = uA h.right i) ∧ uA h.left 2 ≠ uA h.right 2 ∧
    (∀ y, 2 + 1 < y → y ≤ 2 + 1 → y + (2 + 1) ≤ 7 →
      ent h.xM (y + 2) (7 - (y + (2 + 1))) = 0) ∧
    (∀ i j, 2 < i → i ≤ 2 + 1 → i ≤ j → j ≤ 7 → ent h.xM i (7 - j) = 0) ∧
    ent h.xM 2 (7 - (2 + 1)) ≠ 0 ∧ (∀ a < 7 - (2 + 1), ent h.xM 2 a = 0) ∧
    (∀ j, 0 < j → j ≤ 1 → substXY PowerSeries.X (ent h.xM) (2 + j) (7 - (2 + 1)) = 0) ∧
    ∀ j, 0 < j → j ≤ 1 → substXY PowerSeries.X (ent h.xM) 2 (7 - (2 + 1) + j) = 0 := by
  obtain ⟨F, E, transverse, response, -⟩ := Caps.Witness.data
  have h := E.pair
  obtain ⟨P, Zs, C⟩ := cap_input_words E.pair E.room E.lag E.heads E.turned
  obtain ⟨last, input⟩ := row_lag E.pair C.left C.capF C.capG E.room E.lag
  have low : ∀ i < 2, uA E.pair.left i = uA E.pair.right i := fun i hi => by
    rw [uA_agree E.pair.left C.left C.capF hi, uA_agree E.pair.right C.left C.capG hi]
  have visible : ∀ i j, 2 < i → i ≤ 2 + 1 → i ≤ j → j ≤ 7 → ent E.pair.xM i (7 - j) = 0 := by
    intro i j a b c d
    obtain rfl : i = 2 + 1 := by omega
    rcases c.eq_or_lt with q | q
    · rw [← q]
      exact response 1 one_pos le_rfl
    · exact rows_heads E.pair C.left C.capF C.capG E.room 1 le_rfl _ (by omega)
  have x0 : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries HField) = 0 :=
    PowerSeries.constantCoeff_X
  have x1 : coeff 1 (PowerSeries.X : PowerSeries HField) = 1 := PowerSeries.coeff_one_X
  have flat : ∀ t, 2 ≤ t → coeff t (PowerSeries.X : PowerSeries HField) = 0 := fun t ht => by
    rw [PowerSeries.coeff_X, ite_eq_right (by omega)]
  refine ⟨F, E.pair, low, E.lag, fun y a b => by omega, visible, input, last, ?_, ?_⟩
  · intro j j0 j1
    obtain rfl : j = 1 := by omega
    rw [vertical_entry E.pair (D := 2) (m := 2 + 1) (by omega) (by omega) (by omega) one_pos
      (by omega) low last (fun c a b => visible (2 + 1) c (by omega) le_rfl a b) x0 x1
      (fun t a _ => flat t a), flat 2 le_rfl, mul_zero, zero_mul, add_zero]
    exact response 1 one_pos le_rfl
  · intro j j0 j1
    obtain rfl : j = 1 := by omega
    rw [transverse_entry E.pair (D := 2) (m := 2 + 1) (by omega) (by omega) one_pos low last x0 x1
      (fun t a _ => flat t a), flat 2 le_rfl, mul_zero, zero_mul, add_zero]
    exact transverse 1 one_pos (by omega)

/-- The conclusions on the instance: the row `3` vanishes and the union of the heads is the
initial mask. -/
theorem conclusion : ∃ (F : Diagram) (h : Coequal F (SkewGluing.rotate F) 7),
    (∀ a ≤ 7, ent h.xM (2 + 1) a = 0) ∧
      labels F 2 1 ∪ labels (SkewGluing.rotate F) 2 1 = labels F 0 1 := by
  obtain ⟨F, h, low, ne, far, visible, input, last, vertical, transverse⟩ := data
  have x0 : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries HField) = 0 :=
    PowerSeries.constantCoeff_X
  have x1 : coeff 1 (PowerSeries.X : PowerSeries HField) = 1 := PowerSeries.coeff_one_X
  have t := lag_marker_tests h (D := 2) (J₀ := 1) (s := 1) two_pos one_lt_two one_lt_two low ne
    far visible input last x0 x1 vertical transverse
  have u := lag_marker_unions h (D := 2) (J₀ := 1) (s := 1) two_pos le_rfl one_lt_two low ne
    far visible input last x0 x1 vertical transverse
  exact ⟨F, h, (t.2 1 one_pos le_rfl).2.1, u.1⟩

/-- The hypotheses after substitution, with `z ↦ z + z³`, on the instance of span `7`. -/
theorem conclusion_subst : ∃ (F : Diagram) (h : Coequal F (SkewGluing.rotate F) 7)
    (φ : PowerSeries HField), coeff 3 φ = 1 ∧ coeff 2 φ = 0 ∧
      (∀ a ≤ 7, ent h.xM (2 + 1) a = 0) ∧
      labels F 2 1 ∪ labels (SkewGluing.rotate F) 2 1 = labels F 0 1 := by
  obtain ⟨F, h, low, ne, -, visible, input, last, vertical, transverse⟩ := data
  have x0 : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries HField) = 0 :=
    PowerSeries.constantCoeff_X
  have x1 : coeff 1 (PowerSeries.X : PowerSeries HField) = 1 := PowerSeries.coeff_one_X
  have t := lag_marker_tests h (D := 2) (J₀ := 1) (s := 1) two_pos one_lt_two one_lt_two low ne
    (fun y a b => by omega) visible input last x0 x1 vertical transverse
  have row3 : ∀ a ≤ 7, ent h.xM (2 + 1) a = 0 := (t.2 1 one_pos le_rfl).2.1
  set φ : PowerSeries HField := PowerSeries.X + PowerSeries.X ^ 3 with hφ
  have c : ∀ t, coeff t φ = (if t = 1 then 1 else 0) + if t = 3 then 1 else 0 := fun t => by
    rw [hφ, map_add, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  have p0 : PowerSeries.constantCoeff φ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, c]
    norm_num
  have p1 : coeff 1 φ = 1 := by rw [c]; norm_num
  have p2 : coeff 2 φ = 0 := by rw [c]; norm_num
  have flat : ∀ t, 2 ≤ t → t ≤ 1 + 1 → coeff t φ = 0 := fun t a b => by
    obtain rfl : t = 2 := by omega
    exact p2
  have row : ∀ i ≤ 1, ∀ a, substXY φ (ent h.xM) (2 + i) a
      = ∑ q ∈ range (a + 1), powC φ a q * ent h.xM (2 + i) q := fun i hi a =>
    substXY_row_flat h two_pos one_pos hi low p0 p1 flat a
  have vis : ∀ i j, 2 < i → i ≤ 2 + max 1 1 → i ≤ j → j ≤ 7 →
      substXY φ (ent h.xM) i (7 - j) = 0 := fun i j a b _ _ => by
    obtain rfl : i = 2 + 1 := by omega
    rw [row 1 le_rfl]
    refine sum_eq_zero fun q hq => ?_
    have := mem_range.mp hq
    rw [row3 q (by omega), mul_zero]
  have low0 : ∀ a ≤ 4, substXY φ (ent h.xM) 2 a = powC φ a a * ent h.xM 2 a := fun a ha => by
    rw [show (2 : ℕ) = 2 + 0 from rfl, row 0 (by omega), sum_range_succ, sum_eq_zero, zero_add]
    intro q hq
    have := mem_range.mp hq
    rw [show ent h.xM (2 + 0) q = 0 from last q (by omega), mul_zero]
  have inp : substXY φ (ent h.xM) 2 (7 - (2 + 1)) ≠ 0 := by
    rw [low0 _ (by omega), powC_self p0 p1, one_mul]
    exact input
  have lst : ∀ a < 7 - (2 + 1), substXY φ (ent h.xM) 2 a = 0 := fun a ha => by
    rw [low0 a (by omega), last a ha, mul_zero]
  have vert : ∀ j, 0 < j → j ≤ 1 → substXY φ (ent h.xM) (2 + j) (7 - (2 + 1)) = 0 :=
    fun j j0 j1 => by
      obtain rfl : j = 1 := by omega
      exact vis (2 + 1) 3 (by omega) (by omega) (by omega) (by omega)
  have trans : ∀ j, 0 < j → j ≤ 1 → substXY φ (ent h.xM) 2 (7 - (2 + 1) + j) = 0 :=
    fun j j0 j1 => by
      obtain rfl : j = 1 := by omega
      rw [transverse_entry h (D := 2) (m := 2 + 1) two_pos (by omega) one_pos low last p0 p1
        (fun t a b => by omega), p2, mul_zero, zero_mul, add_zero]
      have := transverse 1 one_pos le_rfl
      rwa [substXY_X] at this
  have u := lag_marker_unions_subst h (D := 2) (J₀ := 1) (s := 1) two_pos le_rfl one_lt_two low ne
    p0 p1 (fun i j a b => vis i j a (by omega)) inp lst (fun y a b => by omega) vert trans
  have r := lag_marker_tests_subst h (D := 2) (J₀ := 1) (s := 1) two_pos one_lt_two one_lt_two low
    ne p0 p1 vis inp lst (fun y a b => by omega) vert trans
  exact ⟨F, h, φ, by rw [c]; norm_num, p2, (r.2 1 one_pos le_rfl).2.1, u.1⟩

/-- The hypotheses of `lag_polynomial_union` with `ω < δ`, so that far borders are asked for. -/
theorem polynomial_instance : ∃ (F : Diagram) (N D J₀ δ : ℕ)
    (h : Coequal F (SkewGluing.rotate F) N), J₀ < δ ∧
      ∃ (e : ℕ) (W : Diagram) (hW : IsConnectedSkew W), span W = e - D + 1 ∧
        ∀ j ≤ δ, coeff (D + j) (uS h.right * (uS h.left)⁻¹)
          = coeff D (uS h.right * (uS h.left)⁻¹) * coeff j (uS hW * (uS h.left)⁻¹) := by
  obtain ⟨F, N, D, J₀, δ, h, hD, hJ, hδ, low, ne, far, visible, input, last, -⟩ :=
    Coefficient.lag_marker_instance
  have m : max J₀ δ = δ := max_eq_right hJ.le
  have x0 : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries HField) = 0 :=
    PowerSeries.constantCoeff_X
  have x1 : coeff 1 (PowerSeries.X : PowerSeries HField) = 1 := PowerSeries.coeff_one_X
  obtain ⟨e, W, hW, -, -, -, sW, -, -, -, -, -, eq⟩ := lag_polynomial_union h (J₀ := J₀) (δ := δ) hD
    (by omega) hδ low ne x0 x1
    (fun i c a b d f => by rw [substXY_X]; exact visible i c a (by omega) d f)
    (by rw [substXY_X]; exact input)
    (fun a ha => by rw [substXY_X]; exact last a ha)
    (fun y a b c => by rw [substXY_X]; exact far y a (by omega) c)
  exact ⟨F, N, D, J₀, δ, h, hJ, e, W, hW, sW, fun j hj => (eq j hj).1⟩

end SkewExistenceAyb.LagMarker.Witness
