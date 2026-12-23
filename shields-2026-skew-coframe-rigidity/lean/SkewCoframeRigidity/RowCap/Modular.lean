/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.RowCap.Lift
import SkewCoframeRigidity.RowCap.Inverse
import SkewCoframeRigidity.RowCap.Rotation

/-!
# Row-cap rigidity modulo polynomials

A polynomial difference of cap ratios must vanish. The exact inverse then
recovers both normalized lists. Reversing and transposing the native board
transfers the result to a cap at the opposite end (`sc:row-cap-modular`).
-/

namespace SkewCoframeRigidity.RowCap.Flags

open SkewCofactorIndependence MvPolynomial

variable {n m : ℕ} (J : Flags n) (L : Flags m)


theorem SameFlags.refl (J : Flags n) : J.SameFlags J := ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- Agreement of the lists implies equality of the exact observations. -/
theorem ratio_eq_of_sameFlags {c : ℤ} (h : J.SameFlags L) : J.ratio c = L.ratio c := by
  obtain ⟨e, hx, hy⟩ := h
  subst m
  have he : J = L := ext_xy hx hy
  rw [he]

/-- The cap ratio lies strictly above the polynomial bound at weight `c`. -/
theorem ratio_above_square {c : ℤ} (hc : 0 < c) :
    (((c : ℝ) ^ 2 : ℝ) : WithTop ℝ) < fracVal (J.ratio c) := by
  rw [J.fracVal_ratio hc, WithTop.coe_lt_coe]
  nlinarith [mul_pos (Int.cast_pos.mpr hc : (0 : ℝ) < c)
    (Int.cast_pos.mpr J.x_zero_pos : (0 : ℝ) < J.x 0)]

private theorem polynomial_of_div_homogeneous {g r p : CompleteRing} {a c : ℤ} (hg₀ : g ≠ 0)
    (hg : IsWeightedHomogeneous indexWeight g a) (hr : IsWeightedHomogeneous indexWeight r (a + c))
    (h : toFrac r / toFrac g = toFrac p) : IsWeightedHomogeneous indexWeight p c := by
  apply homogeneous_quotient hg₀ hg hr
  apply toFrac_injective
  rw [map_mul, mul_comm]
  exact (div_eq_iff (toFrac_ne_zero.mpr hg₀)).mp h

/-- A positive cap ratio is never a polynomial. -/
theorem ratio_not_polynomial {c : ℤ} (hc : 0 < c) : ¬ ∃ p : CompleteRing, J.ratio c = toFrac p := by
  rintro ⟨p, hp⟩
  have hpdeg := polynomial_of_div_homogeneous J.whole_ne_zero J.whole_index_homogeneous
    (J.cap_index_homogeneous c) hp
  have hp₀ : p ≠ 0 := by
    intro hz
    have he : J.ratio c = 0 := by simpa [hz] using hp
    exact (div_ne_zero (toFrac_ne_zero.mpr (J.cap_ne_zero hc))
      (toFrac_ne_zero.mpr J.whole_ne_zero)) he
  have hν := J.ratio_above_square hc
  rw [hp, fracVal_toFrac] at hν
  exact (not_lt_of_ge (monomialValuation_le_indexWeight_sq hp₀ hpdeg)) hν

/-- A polynomial difference of positive cap ratios can only be zero. -/
theorem ratio_eq_of_sub_eq_toFrac {c : ℤ} (hc : 0 < c) {p : CompleteRing}
    (h : J.ratio c - L.ratio c = toFrac p) : J.ratio c = L.ratio c := by
  let d := J.whole * L.whole
  let r := J.cap c * L.whole - J.whole * L.cap c
  have hd₀ : d ≠ 0 := mul_ne_zero J.whole_ne_zero L.whole_ne_zero
  have hd : IsWeightedHomogeneous indexWeight d (J.area + L.area) :=
    J.whole_index_homogeneous.mul L.whole_index_homogeneous
  have hr : IsWeightedHomogeneous indexWeight r (J.area + L.area + c) := by
    have h₁ := (J.cap_index_homogeneous c).mul L.whole_index_homogeneous
    have h₂ := J.whole_index_homogeneous.mul (L.cap_index_homogeneous c)
    rw [show J.area + c + L.area = J.area + L.area + c by ring] at h₁
    rw [← add_assoc] at h₂
    exact h₁.sub h₂
  have hcross : J.ratio c - L.ratio c = toFrac r / toFrac d := by
    simpa only [ratio, r, d, map_sub, map_mul] using
      (div_sub_div (toFrac (J.cap c)) (toFrac (L.cap c))
        (toFrac_ne_zero.mpr J.whole_ne_zero) (toFrac_ne_zero.mpr L.whole_ne_zero))
  have hpdeg := polynomial_of_div_homogeneous hd₀ hd hr (hcross.symm.trans h)
  have hp : p = 0 := by
    by_contra hp₀
    have hν := (lt_min (J.ratio_above_square hc) (L.ratio_above_square hc)).trans_le
      (fracVal_sub_ge (J.ratio c) (L.ratio c))
    rw [h, fracVal_toFrac] at hν
    exact (not_lt_of_ge (monomialValuation_le_indexWeight_sq hp₀ hpdeg)) hν
  exact sub_eq_zero.mp (by rw [h, hp, map_zero])

/-- Equality of positive cap ratios modulo polynomials is precisely equality of flags. -/
theorem ratio_sub_polynomial_iff_sameFlags {c : ℤ} (hc : 0 < c) :
    (∃ p : CompleteRing, J.ratio c - L.ratio c = toFrac p) ↔ J.SameFlags L := by
  constructor
  · rintro ⟨p, hp⟩
    exact J.ratio_injective L hc (J.ratio_eq_of_sub_eq_toFrac L hc hp)
  · intro h
    exact ⟨0, by rw [J.ratio_eq_of_sameFlags L h, sub_self, map_zero]⟩

private theorem dvd_iff_div_polynomial {g p : CompleteRing} (hg : g ≠ 0) :
    g ∣ p ↔ ∃ q : CompleteRing, toFrac p / toFrac g = toFrac q := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [hq, map_mul, mul_div_cancel_left₀ _ (toFrac_ne_zero.mpr hg)]
  · rintro ⟨q, hq⟩
    refine ⟨q, toFrac_injective ?_⟩
    rw [map_mul, mul_comm]
    exact (div_eq_iff (toFrac_ne_zero.mpr hg)).mp hq

/-- For a common own whole, divisibility of the cap difference is precisely equality of flags. -/
theorem dvd_cap_sub_iff_sameFlags {c : ℤ} (hc : 0 < c) (hw : J.whole = L.whole) :
    J.whole ∣ J.cap c - L.cap c ↔ J.SameFlags L := by
  rw [dvd_iff_div_polynomial J.whole_ne_zero, ← J.ratio_sub_polynomial_iff_sameFlags L hc]
  simp only [ratio, ← hw, div_sub_div_same, map_sub]

/-- The own whole cannot divide a genuine positive cap. -/
theorem not_dvd_cap {c : ℤ} (hc : 0 < c) : ¬ J.whole ∣ J.cap c :=
  fun h => J.ratio_not_polynomial hc ((dvd_iff_div_polynomial J.whole_ne_zero).mp h)

/-! ## The opposite end -/

theorem SameFlags.rotate {J : Flags n} {L : Flags m} (h : J.SameFlags L) :
    J.rotate.SameFlags L.rotate := by
  obtain ⟨e, hx, hy⟩ := h
  subst m
  have he : J = L := ext_xy hx hy
  rw [he]
  exact SameFlags.refl _

@[simp] theorem sameFlags_rotate_iff : J.rotate.SameFlags L.rotate ↔ J.SameFlags L := by
  constructor
  · intro h
    simpa only [rotate_rotate] using h.rotate
  · exact SameFlags.rotate

/-- The actual opposite cap extends the last native row by `c`. -/
def oppositeRows (c : ℤ) (i : Fin (n + 1)) : ℤ :=
  if i = Fin.last n then J.x i + c else J.x i

/-- The determinant obtained by extending the last native row. -/
noncomputable def oppositeCap (c : ℤ) : CompleteRing := (board (J.oppositeRows c) J.y).det

/-- The opposite cap divided by its own whole. -/
noncomputable def oppositeRatio (c : ℤ) : K := toFrac (J.oppositeCap c) / toFrac J.whole

@[simp] theorem rotate_cap (c : ℤ) : J.rotate.cap c = J.oppositeCap c := J.cap_rotate c

@[simp] theorem rotate_ratio (c : ℤ) : J.rotate.ratio c = J.oppositeRatio c := by
  rw [ratio, whole_rotate, rotate_cap, oppositeRatio]

/-- The opposite-end ratio is not polynomial. -/
theorem oppositeRatio_not_polynomial {c : ℤ} (hc : 0 < c) :
    ¬ ∃ p : CompleteRing, J.oppositeRatio c = toFrac p := by
  simpa only [rotate_ratio] using J.rotate.ratio_not_polynomial hc

/-- The polynomial-residue criterion also holds at the opposite end. -/
theorem oppositeRatio_sub_polynomial_iff_sameFlags {c : ℤ} (hc : 0 < c) :
    (∃ p : CompleteRing, J.oppositeRatio c - L.oppositeRatio c = toFrac p) ↔ J.SameFlags L := by
  simpa only [rotate_ratio, sameFlags_rotate_iff] using
    J.rotate.ratio_sub_polynomial_iff_sameFlags L.rotate hc

/-- The common-own-whole divisibility criterion also holds at the opposite end. -/
theorem dvd_oppositeCap_sub_iff_sameFlags {c : ℤ} (hc : 0 < c) (hw : J.whole = L.whole) :
    J.whole ∣ J.oppositeCap c - L.oppositeCap c ↔ J.SameFlags L := by
  simpa only [whole_rotate, rotate_cap, sameFlags_rotate_iff] using
    J.rotate.dvd_cap_sub_iff_sameFlags L.rotate hc (by simpa only [whole_rotate] using hw)

end SkewCoframeRigidity.RowCap.Flags
