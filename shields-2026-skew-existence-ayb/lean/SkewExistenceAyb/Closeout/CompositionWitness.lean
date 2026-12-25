/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Classification.TwoCorners
import SkewExistenceAyb.Boundary.Oriented
import SkewExistenceAyb.LagMarker.Witness
import SkewExistenceAyb.Induction.Statements

/-!
# A nonrotation pair with charts, and the vertical lag test

The two compositions `L ∘ L` and `L* ∘ L` with one mark, `L` the corner of three cells, satisfy
every hypothesis of `lem:port-quotient`, and every hypothesis of `lem:maximal`,
`lem:orientation` and `lem:losses` other than the induction hypothesis `FirstMarkBelow`.  The
second part instantiates `Coefficient.lag_marker_vertical` at `j = 1`.
-/

namespace SkewExistenceAyb.Closeout

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Classification
open PowerSeries (coeff)

/-- A nonrotation coequal pair of span `9` with proper legal charts carrying one mark, of period
`3`. -/
theorem corner_pair_instance :
    ∃ (F G : Diagram) (χ χ' : Chart) (f : ℕ), IsNonrotationPair F G ∧ span F = 9 ∧
      χ.IsProperLegal ∧ χ'.IsProperLegal ∧ χ'.ω = χ.ω ∧ χ.IsChartOf F ∧ χ'.IsChartOf G ∧
      χ.period = f ∧ f ≠ 0 ∧ (Induction.losses F G).card ≤ 2 := by
  have hL := isConnectedSkew_cornerL
  have hR := isConnectedSkew_rotate hL
  have leg := isLegal_cornerMark
  set F := cornerMark.compose cornerL with hF
  set G := cornerMark.compose (rotate cornerL) with hG
  have p1 : IsConnectedSkew F :=
    (isConnectedSkew_product (l := [cornerMark]) hL (by simpa using leg))
  have p2 : IsConnectedSkew G :=
    (isConnectedSkew_product (l := [cornerMark]) hR (by simpa using leg))
  have nodup := corners_distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nodup
  have rot : rotate F = cornerMark.rotate.compose (rotate cornerL) := by
    rw [hF]
    decide +kernel
  have ns : ¬ IsTranslate F G := fun h =>
    nodup.1.2.1 ((normalize_eq_iff p1.2.1).mpr h)
  have nt : ¬ IsTranslate (rotate F) G := fun h => by
    have e := (normalize_eq_iff (isConnectedSkew_rotate p1).2.1).mpr h
    rw [rot] at e
    exact nodup.2.2.1 e.symm
  have co : cellSchur F = cellSchur G :=
    (corners_cellSchur (rotate cornerL) (Or.inr rfl) cornerMark (Or.inl rfl)).symm
  have card : 2 ≤ cornerL.card := by decide +kernel
  have cardR : 2 ≤ (rotate cornerL).card := by decide +kernel
  have cardE : 2 ≤ cornerMark.E.card := by decide +kernel
  have per : cornerMark.period = ((3 : ℕ) : ℤ) := by decide +kernel
  exact ⟨F, G, ⟨cornerL, cornerMark⟩, ⟨rotate cornerL, cornerMark⟩, 3,
    ⟨p1, p2, co, ns, nt⟩, by decide +kernel, ⟨hL, card, cardE, leg⟩, ⟨hR, cardR, cardE, leg⟩,
    rfl, IsTranslate.refl _, IsTranslate.refl _, per, by omega, by rw [hF, hG]; decide +kernel⟩

/-- The hypotheses of `Coefficient.lag_marker_vertical` hold with `D = 2`, `J₀ = 1`, `j = 1`. -/
theorem lag_marker_vertical_instance :
    ∃ (F : Diagram) (h : Coequal F (SkewGluing.rotate F) 7),
      Coefficient.GaussIntegral (((2 : ℕ) : HField) * coeff (1 + 1) (PowerSeries.X)) := by
  obtain ⟨F, h, low, ne, -, visible, input, last, vertical, -⟩ := LagMarker.Witness.data
  refine ⟨F, h, LagMarker.lag_marker_vertical h (D := 2) (J₀ := 1) (j := 1) two_pos one_lt_two
    one_pos (by omega) low ne (fun i c a b d e => visible i c a (by simpa using b) d e) input last
    PowerSeries.constantCoeff_X PowerSeries.coeff_one_X (fun t a b => by omega)
    (vertical 1 one_pos le_rfl)⟩

end SkewExistenceAyb.Closeout
