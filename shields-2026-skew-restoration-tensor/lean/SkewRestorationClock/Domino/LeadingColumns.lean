/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LeadingColumns.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.LeadingColors
import SkewRestorationClock.Domino.Order

/-!
# The column laws of the two leading levels

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The two leading levels»): "When two red points differ by a blue step their
coefficients in the same column agree, and conversely, by `eq:columns` at this degree."

With `Zl(x, y)`, `Bl(x, y)` the leading coefficients (`leadCoeff`) of `Z`, `B₀` at their greatest
reaches `h`, `b`, and red, blue the supports of the two levels:

* `lead_red_step`: if `x - y` and `x - z` are red and blue and `y - z` is red, then the red
  coefficients in column `y`, `Z(x, y)` and `Z(z, y)`, agree (rows `x`, `z` differ by the blue step
  `x - z`).
* `lead_blue_step`: if `x - y` is red and `x - z`, `y - z` are blue, the blue coefficients
  `B(x, z)` and `B(y, z)` agree (rows `x`, `y` differ by the red step).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} {ζ : L} [NeZero p]
  {D B : Fin p → Fin p → K⟦X⟧} {h b : ℕ} {lam : Fin p → LaurentSeries L}
  (hζ : IsPrimitiveRoot ζ p) (hpL : (p : L) ≠ 0) (H : LeadHyp ζ D B h b lam) (hh : h < p)
  (hb : b < p)

include hζ hpL H hh hb

private theorem notB_of_Z {x : ZMod p} (hx : x ∈ levelSupport ζ (constMat D) p h) :
    x ∉ levelSupport ζ (constMat B) p b :=
  fun h' => Set.disjoint_left.mp (disjoint_levelSupport hζ H hpL hh hb) hx h'

omit hh hb in
theorem neg_levelSupport_B {x : ZMod p} (hx : x ∈ levelSupport ζ (constMat B) p b) :
    -x ∈ levelSupport ζ (constMat B) p b := by
  have h1 := (leadCoeff_ne_iff hζ hpL B b x 0).mpr (by simpa using hx)
  have h2 := leadCoeff_symm hζ B H.reachB H.lam_ord H.lam_ne H.skewB _ _ h1
  simpa using (leadCoeff_ne_iff hζ hpL B b 0 x).mp h2

omit hh hb in
theorem neg_levelSupport_D {x : ZMod p} (hx : x ∈ levelSupport ζ (constMat D) p h) :
    -x ∈ levelSupport ζ (constMat D) p h := by
  have h1 := (leadCoeff_ne_iff hζ hpL D h x 0).mpr (by simpa using hx)
  have h2 := leadCoeff_symm hζ D H.reachD H.lam_ord H.lam_ne H.skewD _ _ h1
  simpa using (leadCoeff_ne_iff hζ hpL D h 0 x).mp h2

/-- **Same column, rows differing by a blue step: the red coefficients agree.** -/
theorem lead_red_step {x y z : ZMod p} (h1 : x - y ∈ levelSupport ζ (constMat D) p h)
    (h2 : x - z ∈ levelSupport ζ (constMat B) p b)
    (h3 : y - z ∈ levelSupport ζ (constMat D) p h) :
    leadCoeff ζ D h x y = leadCoeff ζ D h z y := by
  have key := leadCoeff_columns hζ H x y z
  have c1 : leadCoeff ζ D h x z = 0 := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_levelSupport hζ H hpL hh hb)
      ((leadCoeff_ne_iff hζ hpL D h x z).mp hne) h2
  have c2 : leadCoeff ζ B b x y = 0 := by
    by_contra hne
    exact notB_of_Z hζ hpL H hh hb h1 ((leadCoeff_ne_iff hζ hpL B b x y).mp hne)
  have c3 : leadCoeff ζ B b y z = 0 := by
    by_contra hne
    exact notB_of_Z hζ hpL H hh hb h3 ((leadCoeff_ne_iff hζ hpL B b y z).mp hne)
  have c4 : leadCoeff ζ B b x z ≠ 0 :=
    (leadCoeff_ne_iff hζ hpL B b x z).mpr h2
  rw [c1, c2, c3] at key
  simp only [zero_mul, mul_zero, add_zero, zero_add] at key
  have : leadCoeff ζ B b x z * (leadCoeff ζ D h x y - leadCoeff ζ D h z y) = 0 := by
    linear_combination key
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left c4)

/-- **Same column, rows differing by a red step: the blue coefficients agree.** -/
theorem lead_blue_step {x y z : ZMod p} (h1 : x - y ∈ levelSupport ζ (constMat D) p h)
    (h2 : x - z ∈ levelSupport ζ (constMat B) p b)
    (h3 : y - z ∈ levelSupport ζ (constMat B) p b) :
    leadCoeff ζ B b x z = leadCoeff ζ B b y z := by
  have key := leadCoeff_columns hζ H x y z
  have c1 : leadCoeff ζ D h x z = 0 := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_levelSupport hζ H hpL hh hb)
      ((leadCoeff_ne_iff hζ hpL D h x z).mp hne) h2
  have c2 : leadCoeff ζ B b x y = 0 := by
    by_contra hne
    exact notB_of_Z hζ hpL H hh hb h1 ((leadCoeff_ne_iff hζ hpL B b x y).mp hne)
  have c3 : leadCoeff ζ D h z y = 0 := by
    by_contra hne
    have := (leadCoeff_ne_iff hζ hpL D h z y).mp hne
    have h4 := neg_levelSupport_B hζ hpL H h3
    rw [show -(y - z) = z - y by ring] at h4
    exact Set.disjoint_left.mp (disjoint_levelSupport hζ H hpL hh hb) this h4
  have c4 : leadCoeff ζ D h x y ≠ 0 :=
    (leadCoeff_ne_iff hζ hpL D h x y).mpr h1
  rw [c1, c2, c3] at key
  simp only [zero_mul, mul_zero, add_zero] at key
  have : leadCoeff ζ D h x y * (leadCoeff ζ B b x z - leadCoeff ζ B b y z) = 0 := by
    linear_combination key
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left c4)

/-- The Fourier coefficient of the level `a`: `f_a(u) = P_a(ζ^u)`. -/
noncomputable def levelCoeff (ζ : L) (D : Fin p → Fin p → K⟦X⟧) (a : ℕ) (u : ZMod p) : L :=
  Polynomial.aeval (ζ ^ u.val) (levelPoly (constMat D) p a)

omit hζ hpL H hh hb in
theorem leadCoeff_formula (hζ : IsPrimitiveRoot ζ p) (D : Fin p → Fin p → K⟦X⟧) (a : ℕ)
    (x y : ZMod p) :
    leadCoeff ζ D a x y = ζ ^ ((p - y.val % p) * a) * ((p : L)⁻¹ * levelCoeff ζ D a (x - y)) := by
  unfold leadCoeff levelCoeff
  rw [coeff_tSeries, tCoeff_neg_formula hζ, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

section Coeffs

variable (hζ : IsPrimitiveRoot ζ p) (hpL : (p : L) ≠ 0) (H : LeadHyp ζ D B h b lam) (hh : h < p)
  (hb : b < p)

include hζ hpL H hh hb

/-- **Red points differing by a blue step have equal coefficients.**  For `u` red, `v` blue and
`v - u` red, `f_h(u) = f_h(u - v)`. -/
theorem levelCoeff_red_step {u v : ZMod p} (hu : u ∈ levelSupport ζ (constMat D) p h)
    (hv : v ∈ levelSupport ζ (constMat B) p b)
    (huv : v - u ∈ levelSupport ζ (constMat D) p h) :
    levelCoeff ζ D h u = levelCoeff ζ D h (u - v) := by
  have e := lead_red_step hζ hpL H hh hb (x := u) (y := 0) (z := u - v) (by simpa using hu)
    (by simpa using hv) (by simpa using huv)
  rw [leadCoeff_formula hζ, leadCoeff_formula hζ] at e
  have hz : ζ ^ ((p - (0 : ZMod p).val % p) * h) ≠ 0 :=
    pow_ne_zero _ (hζ.ne_zero (Nat.pos_of_ne_zero (NeZero.ne p)).ne')
  simp only [sub_zero] at e
  exact mul_left_cancel₀ hz e |> mul_left_cancel₀ (inv_ne_zero hpL)

/-- **Blue points differing by a red step have equal coefficients.**  For `u` red, `v` blue and
`v - u` blue, `f_b(v) = f_b(v - u)`. -/
theorem levelCoeff_blue_step {u v : ZMod p} (hu : u ∈ levelSupport ζ (constMat D) p h)
    (hv : v ∈ levelSupport ζ (constMat B) p b)
    (huv : v - u ∈ levelSupport ζ (constMat B) p b) :
    levelCoeff ζ B b v = levelCoeff ζ B b (v - u) := by
  have e := lead_blue_step hζ hpL H hh hb (x := u) (y := 0) (z := u - v) (by simpa using hu)
    (by simpa using hv) (by simpa using huv)
  rw [leadCoeff_formula hζ, leadCoeff_formula hζ] at e
  have hz : ζ ^ ((p - (u - v).val % p) * b) ≠ 0 :=
    pow_ne_zero _ (hζ.ne_zero (Nat.pos_of_ne_zero (NeZero.ne p)).ne')
  have e1 : u - (u - v) = v := by ring
  have e2 : (0 : ZMod p) - (u - v) = v - u := by ring
  rw [e1, e2] at e
  exact mul_left_cancel₀ hz e |> mul_left_cancel₀ (inv_ne_zero hpL)

omit H hh hb in
/-- **`eq:twist` for a level, from the skew law with unit weights `ζ^{-iw}`.** -/
theorem levelCoeff_twist_gen {w : ℕ} (M : Fin p → Fin p → K⟦X⟧) (a : ℕ)
    (hsk : ∀ i j : Fin p, OrdGe ((p : ℤ) + 1)
      ((HahnSeries.C ((ζ ^ ((i : ℕ) * w))⁻¹) : LaurentSeries L) * tSeries p ζ M i j +
        (HahnSeries.C ((ζ ^ ((j : ℕ) * w))⁻¹) : LaurentSeries L) * tSeries p ζ M j i))
    (u : ZMod p) :
    levelCoeff ζ M a (-u) = -(ζ ^ (((a : ℤ) - w) * (u.val : ℤ)) * levelCoeff ζ M a u) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp.ne'
  have hz1 : ζ ^ p = 1 := hζ.pow_eq_one
  have hmod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % p) := fun m => pow_eq_pow_mod m hz1
  set f : ℤ → L := fun n => (p : L)⁻¹ * levelCoeff ζ M a (n : ZMod p) with hf
  set F : ℕ → ℕ → L := fun i j => leadCoeff ζ M a (i : ZMod p) (j : ZMod p) with hF
  have hform : ∀ i j : ℕ, F i j = (ζ ^ (j * a))⁻¹ * f ((i : ℤ) - j) := by
    intro i j
    simp only [hF, hf]
    rw [leadCoeff_formula hζ]
    push_cast
    congr 1
    rw [ZMod.val_natCast, Nat.mod_mod]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add]
    have e : p - j % p + j = p * (j / p + 1) := by
      have := Nat.mod_add_div j p
      have hj : j % p < p := Nat.mod_lt _ hp
      rw [mul_add, mul_one]; omega
    have : (p - j % p) * a + j * a = p * ((j / p + 1) * a) := by
      rw [← add_mul, e, mul_assoc]
    rw [this, pow_mul, hz1, one_pow]
  have hskew : ∀ i j : ℕ, (ζ ^ (i * w))⁻¹ * F i j + (ζ ^ (j * w))⁻¹ * F j i = 0 := by
    intro i j
    have hs := hsk (toFin (i : ZMod p)) (toFin (j : ZMod p)) (-(a : ℤ)) (by omega)
    rw [HahnSeries.coeff_add', Pi.add_apply, HahnSeries.C_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, sub_zero] at hs
    have e1 : ζ ^ ((toFin (i : ZMod p)).val * w) = ζ ^ (i * w) := by
      rw [hmod, hmod (i * w)]
      congr 1
      simp only [toFin, ZMod.val_natCast]
      exact Nat.mod_mul_mod i w p
    have e2 : ζ ^ ((toFin (j : ZMod p)).val * w) = ζ ^ (j * w) := by
      rw [hmod, hmod (j * w)]
      congr 1
      simp only [toFin, ZMod.val_natCast]
      exact Nat.mod_mul_mod j w p
    simp only [hF, leadCoeff]
    rw [e1, e2] at hs
    exact hs
  have := twist hζ0 a w f F hform hskew (u.val : ℤ)
  simp only [hf] at this
  have hcast : (((u.val : ℤ)) : ZMod p) = u := by simp
  rw [Int.cast_neg, hcast] at this
  have hp0 : (p : L)⁻¹ ≠ 0 := inv_ne_zero hpL
  apply mul_left_cancel₀ hp0
  rw [this]
  ring


omit H hh hb in
theorem levelCoeff_twist {w : ℕ}
    (H' : LeadHyp ζ D B h b
      (fun i : Fin p => (HahnSeries.C ((ζ ^ ((i : ℕ) * w))⁻¹) : LaurentSeries L)))
    (u : ZMod p) :
    levelCoeff ζ D h (-u) = -(ζ ^ (((h : ℤ) - w) * (u.val : ℤ)) * levelCoeff ζ D h u) :=
  levelCoeff_twist_gen hζ hpL D h H'.skewD u

omit H hh hb in
theorem levelCoeff_twist_B {w : ℕ}
    (H' : LeadHyp ζ D B h b
      (fun i : Fin p => (HahnSeries.C ((ζ ^ ((i : ℕ) * w))⁻¹) : LaurentSeries L)))
    (u : ZMod p) :
    levelCoeff ζ B b (-u) = -(ζ ^ (((b : ℤ) - w) * (u.val : ℤ)) * levelCoeff ζ B b u) :=
  levelCoeff_twist_gen hζ hpL B b H'.skewB u

end Coeffs

end SkewRestorationClock.Domino
