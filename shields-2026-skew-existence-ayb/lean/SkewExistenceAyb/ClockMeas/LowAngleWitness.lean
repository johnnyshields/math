/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClockMeas.LowAngle
import SkewExistenceAyb.LagMarker.Witness
import SkewExistenceAyb.Layers.WholeLayerAnchor

/-!
# An instance of the low angle clearance

The hypotheses of `low_angle_clearance` hold for a word of span `7` against its turn, with
`D = b = 2`, `Ω = 1` and the identity substitution.
-/

namespace SkewExistenceAyb.ClockMeas

open SkewGluing SkewExistenceAyb SkewExistenceAyb.Coefficient SkewExistenceAyb.LagMarker

/-- All hypotheses of `low_angle_clearance` hold together, with distinct words at the lag. -/
theorem low_angle_witness : ∃ (F : Diagram) (h : Coequal F (rotate F) 7),
    (∀ i < 2, uA h.left i = uA h.right i) ∧ uA h.left 2 ≠ uA h.right 2 ∧
    (∀ p q, p + q < 7 - 1 + 2 → substXY PowerSeries.X (ent h.xM) p q ≠ 0 → 2 ∣ p ∧ 2 ∣ q) ∧
    substXY PowerSeries.X (ent h.xM) 2 (7 - (2 + 1)) ≠ 0 ∧
    (∀ a < 7 - (2 + 1), substXY PowerSeries.X (ent h.xM) 2 a = 0) := by
  obtain ⟨F, h, low, ne, -, -, input, last, vertical, transverse⟩ := LagMarker.Witness.data
  have v := vertical 1 one_pos le_rfl
  have t := transverse 1 one_pos le_rfl
  simp only [Layers.substXY_X] at v t ⊢
  refine ⟨F, h, low, ne, fun p q hpq nz => ?_, input, last⟩
  have rows : ∀ p q, p < 2 → q ≤ 7 → ent h.xM p q = 0 := fun p q hp hq =>
    rows_below_lag h two_pos low hp (by omega) q hq
  have diag : ∀ p, ent h.xM p p = 0 := fun p => by
    have two : (2 : HField) * ent h.xM p p = 0 := by linear_combination h.ent_skew p p
    exact (mul_eq_zero.1 two).resolve_left two_ne_zero
  have upper : ∀ p q, 2 ≤ p → p < q → p + q < 8 → ent h.xM p q ≠ 0 → p = 2 ∧ q = 4 := by
    intro p q hp pq s n
    have : p = 2 ∨ p = 3 := by omega
    rcases this with rfl | rfl
    · have : q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases this with rfl | rfl | rfl
      · exact absurd (last 3 (by omega)) n
      · exact ⟨rfl, rfl⟩
      · exact absurd t n
    · obtain rfl : q = 4 := by omega
      exact absurd v n
  have pb : p ≤ 7 := by omega
  have qb : q ≤ 7 := by omega
  have hp : 2 ≤ p := by
    by_contra c
    exact nz (rows p q (by omega) qb)
  have hq : 2 ≤ q := by
    by_contra c
    exact nz (by rw [h.ent_skew, rows q p (by omega) pb, neg_zero])
  rcases lt_trichotomy p q with c | rfl | c
  · obtain ⟨rfl, rfl⟩ := upper p q hp c (by omega) nz
    exact ⟨dvd_rfl, by decide⟩
  · exact absurd (diag p) nz
  · have n : ent h.xM q p ≠ 0 := fun z => nz (by rw [h.ent_skew, z, neg_zero])
    obtain ⟨rfl, rfl⟩ := upper q p hq c (by omega) n
    exact ⟨by decide, dvd_rfl⟩

end SkewExistenceAyb.ClockMeas
