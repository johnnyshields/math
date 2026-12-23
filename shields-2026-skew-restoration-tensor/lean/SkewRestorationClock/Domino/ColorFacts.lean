/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/ColorFacts.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.TransformBridge

/-!
# Order consequences for the colors

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals»): a difference is red if `d_{ij}` has nonpositive order and
blue if `b_{ij}` does.

`not_isRed_of_ordGe`: an entry of order at least `1` is not red (so the diagonal entries, of order
at least `p + 1` by `eq:skew`, are neither red nor blue: the colors avoid zero).
`red_blue_disjoint`: the colors are disjoint, by `eq:disjoint` (`d_{ij} b_{ij} = O(s²)`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {p : ℕ} {ζ : K'}

/-- An entry that is `O(s)` is not red. -/
theorem not_isRed_of_ordGe (D : Fin p → Fin p → K⟦X⟧) (i j : ℕ)
    (h : OrdGe 1 (tSeries p ζ D i j)) : ¬ IsRed p ζ D i j := by
  rw [isRed_iff_order]
  rintro ⟨hne, hle⟩
  have := (HahnSeries.le_order_iff_forall hne).mpr h
  omega

/-- The two colors are disjoint, by `eq:disjoint`. -/
theorem red_blue_disjoint (D B : Fin p → Fin p → K⟦X⟧) (i j : ℕ)
    (h : OrdGe 2 (tSeries p ζ D i j * tSeries p ζ B i j)) :
    ¬ (IsRed p ζ D i j ∧ IsRed p ζ B i j) := by
  rintro ⟨hD, hB⟩
  rw [isRed_iff_order] at hD hB
  obtain ⟨hD0, hDo⟩ := hD
  obtain ⟨hB0, hBo⟩ := hB
  have hne : tSeries p ζ D i j * tSeries p ζ B i j ≠ 0 := mul_ne_zero hD0 hB0
  have := (HahnSeries.le_order_iff_forall hne).mpr h
  rw [HahnSeries.order_mul hD0 hB0] at this
  omega

section Orders

variable {F : Type*} [Field F]

theorem ordGe_order {x : LaurentSeries F} (hx : x ≠ 0) : OrdGe x.order x :=
  (HahnSeries.le_order_iff_forall hx).mp le_rfl

/-- If `x` has order `o` and `x y = O(s^n)`, then `y = O(s^{n - o})`. -/
theorem ordGe_of_mul_order {x y : LaurentSeries F} (hx : x ≠ 0) {n : ℤ}
    (h : OrdGe n (x * y)) : OrdGe (n - x.order) y := by
  by_cases hy : y = 0
  · simp [hy, OrdGe]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have := (HahnSeries.le_order_iff_forall hxy).mpr h
  rw [HahnSeries.order_mul hx hy] at this
  exact (HahnSeries.le_order_iff_forall hy).mp (by omega)

/-- **The colored step.**  If `d_{ij}` is red, `b_{ik}` is blue, `eq:disjoint` holds at `ij` and
`ik`, and `eq:columns` holds to order `2`, then `jk` cannot be uncolored: one of `d_{jk}`, `b_{jk}`,
`d_{kj}`, `b_{kj}` has nonpositive order. -/
theorem colored_step (dij bij dik bik djk bjk dkj bkj : LaurentSeries F)
    (hd : dij ≠ 0) (hdo : dij.order ≤ 0) (hb : bik ≠ 0) (hbo : bik.order ≤ 0)
    (h1 : OrdGe 2 (dij * bij)) (h2 : OrdGe 2 (dik * bik))
    (hcol : OrdGe 2 (dij * bik + dik * bij - (dij * bjk + dik * bkj + bij * djk + bik * dkj)))
    (u1 : OrdGe 1 djk) (u2 : OrdGe 1 bjk) (u3 : OrdGe 1 dkj) (u4 : OrdGe 1 bkj) : False := by
  have hbij : OrdGe (2 - dij.order) bij := ordGe_of_mul_order hd h1
  have hdik : OrdGe (2 - bik.order) dik := ordGe_of_mul_order hb (by rwa [mul_comm] at h2)
  have hd' := ordGe_order hd
  have hb' := ordGe_order hb
  have T2 : OrdGe (dij.order + bik.order + 1) (dik * bij) :=
    (hdik.mul hbij).mono (by omega)
  have R1 : OrdGe (dij.order + bik.order + 1) (dij * bjk) :=
    (hd'.mul u2).mono (by omega)
  have R2 : OrdGe (dij.order + bik.order + 1) (dik * bkj) :=
    (hdik.mul u4).mono (by omega)
  have R3 : OrdGe (dij.order + bik.order + 1) (bij * djk) :=
    (hbij.mul u1).mono (by omega)
  have R4 : OrdGe (dij.order + bik.order + 1) (bik * dkj) :=
    (hb'.mul u3).mono (by omega)
  have hc : OrdGe (dij.order + bik.order + 1)
      (dij * bik + dik * bij - (dij * bjk + dik * bkj + bij * djk + bik * dkj)) :=
    hcol.mono (by omega)
  have hT1 : OrdGe (dij.order + bik.order + 1) (dij * bik) := by
    have e : dij * bik = (dij * bik + dik * bij - (dij * bjk + dik * bkj + bij * djk + bik * dkj))
        - dik * bij + (dij * bjk + dik * bkj + bij * djk + bik * dkj) := by ring
    rw [e]
    exact (hc.sub T2).add (((R1.add R2).add R3).add R4)
  have hne : dij * bik ≠ 0 := mul_ne_zero hd hb
  have := (HahnSeries.le_order_iff_forall hne).mpr hT1
  rw [HahnSeries.order_mul hd hb] at this
  omega

end Orders

/-- A position that is not red has order at least `1`. -/
theorem ordGe_one_of_not_isRed (D : Fin p → Fin p → K⟦X⟧) (i j : ℕ)
    (h : ¬ IsRed p ζ D i j) : OrdGe 1 (tSeries p ζ D i j) := by
  rw [isRed_iff_order] at h
  by_cases hx : tSeries p ζ D i j = 0
  · rw [hx]; exact OrdGe.zero 1
  · exact (HahnSeries.le_order_iff_forall hx).mp (by
      by_contra hc
      exact h ⟨hx, by omega⟩)

/-- **`eq:columns`, colored step.**  If `ij` is red for `D`, `ik` is blue (red for `B`),
`eq:disjoint` holds at `ij` and `ik`, and `eq:columns` holds to order `2`, then `jk` is colored in
one of the two directions. -/
theorem colored_step_isRed (D B : Fin p → Fin p → K⟦X⟧) (i j k : ℕ)
    (h1 : OrdGe 2 (tSeries p ζ D i j * tSeries p ζ B i j))
    (h2 : OrdGe 2 (tSeries p ζ D i k * tSeries p ζ B i k))
    (hcol : OrdGe 2 (tSeries p ζ D i j * tSeries p ζ B i k +
      tSeries p ζ D i k * tSeries p ζ B i j -
      (tSeries p ζ D i j * tSeries p ζ B j k + tSeries p ζ D i k * tSeries p ζ B k j +
        tSeries p ζ B i j * tSeries p ζ D j k + tSeries p ζ B i k * tSeries p ζ D k j)))
    (hr : IsRed p ζ D i j) (hb : IsRed p ζ B i k) :
    IsRed p ζ D j k ∨ IsRed p ζ B j k ∨ IsRed p ζ D k j ∨ IsRed p ζ B k j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2, c3, c4⟩ := hcon
  rw [isRed_iff_order] at hr hb
  exact colored_step _ _ _ _ _ _ _ _ hr.1 hr.2 hb.1 hb.2 h1 h2 hcol
    (ordGe_one_of_not_isRed D j k c1) (ordGe_one_of_not_isRed B j k c2)
    (ordGe_one_of_not_isRed D k j c3) (ordGe_one_of_not_isRed B k j c4)

end SkewRestorationClock.Domino
