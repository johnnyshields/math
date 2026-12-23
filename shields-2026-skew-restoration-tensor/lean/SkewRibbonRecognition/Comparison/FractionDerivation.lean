-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/FractionDerivation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/FractionDerivation.lean
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/FractionDerivation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/FractionDerivation.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Extending a derivation to the fraction field

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, subsection "The whole source gradient"), the passage from the
partial derivatives of the polynomial ring to those of the normalized functions `f_S = s_S / κ`.

A `ℚ`-derivation of an integral domain `S` of characteristic zero extends uniquely to its fraction
field, by the quotient rule.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Classical

variable {S : Type*} [CommRing S] [IsDomain S] [Algebra ℚ S]

/-- Representation of an element of the fraction field as a quotient. -/
private theorem exists_rep (x : FractionRing S) :
    ∃ a b : S, b ≠ 0 ∧ x = algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := S) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

variable (D : Derivation ℚ S S)

/-- The quotient-rule value of a representation. -/
noncomputable def quotDer (a b : S) : FractionRing S :=
  (algebraMap S (FractionRing S) (D a) * algebraMap S (FractionRing S) b
    - algebraMap S (FractionRing S) a * algebraMap S (FractionRing S) (D b))
    / (algebraMap S (FractionRing S) b) ^ 2

theorem quotDer_congr {a b a' b' : S} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b
      = algebraMap S (FractionRing S) a' / algebraMap S (FractionRing S) b') :
    quotDer D a b = quotDer D a' b' := by
  have e : a * b' = a' * b := by
    have hb1 : algebraMap S (FractionRing S) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr hb
    have hb2 : algebraMap S (FractionRing S) b' ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr hb'
    rw [div_eq_div_iff hb1 hb2] at h
    exact IsFractionRing.injective S (FractionRing S) (by simpa using h)
  have e' := congrArg D e
  simp only [Derivation.leibniz, smul_eq_mul] at e'
  have e1 := congrArg (algebraMap S (FractionRing S)) e
  have e2 := congrArg (algebraMap S (FractionRing S)) e'
  simp only [map_mul, map_add] at e1 e2
  have hb1 : algebraMap S (FractionRing S) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr hb
  have hb2 : algebraMap S (FractionRing S) b' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr hb'
  unfold quotDer
  rw [div_eq_div_iff (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2)]
  generalize algebraMap S (FractionRing S) a = A at *
  generalize algebraMap S (FractionRing S) a' = A' at *
  generalize algebraMap S (FractionRing S) b = B at *
  generalize algebraMap S (FractionRing S) b' = B' at *
  generalize algebraMap S (FractionRing S) (D a) = dA at *
  generalize algebraMap S (FractionRing S) (D a') = dA' at *
  generalize algebraMap S (FractionRing S) (D b) = dB at *
  generalize algebraMap S (FractionRing S) (D b') = dB' at *
  linear_combination (B * B') * e2 - (dB * B' + dB' * B) * e1

/-- The extension of `D` to the fraction field, by the quotient rule. -/
noncomputable def fracFun (x : FractionRing S) : FractionRing S :=
  quotDer D (Classical.choose (exists_rep x)) (Classical.choose (Classical.choose_spec (exists_rep x)))

local notation "ι" => algebraMap S (FractionRing S)

theorem fracFun_div {a b : S} (hb : b ≠ 0) : fracFun D (ι a / ι b) = quotDer D a b := by
  have hx : ι a / ι b = ι a / ι b := rfl
  obtain ⟨h1, h2⟩ := Classical.choose_spec (Classical.choose_spec (exists_rep (ι a / ι b)))
  unfold fracFun
  exact quotDer_congr D h1 hb h2.symm

private theorem inj_ne {b : S} (hb : b ≠ 0) : ι b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr hb

theorem fracFun_add (x y : FractionRing S) : fracFun D (x + y) = fracFun D x + fracFun D y := by
  obtain ⟨a, b, hb, rfl⟩ := exists_rep x
  obtain ⟨c, d, hd, rfl⟩ := exists_rep y
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have e : ι a / ι b + ι c / ι d = ι (a * d + c * b) / ι (b * d) := by
    have := inj_ne hb; have := inj_ne hd
    simp only [map_add, map_mul]
    field_simp
  rw [e, fracFun_div D hbd, fracFun_div D hb, fracFun_div D hd]
  unfold quotDer
  have := inj_ne hb; have := inj_ne hd
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem fracFun_mul (x y : FractionRing S) :
    fracFun D (x * y) = x * fracFun D y + y * fracFun D x := by
  obtain ⟨a, b, hb, rfl⟩ := exists_rep x
  obtain ⟨c, d, hd, rfl⟩ := exists_rep y
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have e : ι a / ι b * (ι c / ι d) = ι (a * c) / ι (b * d) := by
    simp only [map_mul]
    rw [div_mul_div_comm]
  rw [e, fracFun_div D hbd, fracFun_div D hb, fracFun_div D hd]
  unfold quotDer
  have := inj_ne hb; have := inj_ne hd
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem fracFun_smul (q : ℚ) (x : FractionRing S) :
    fracFun D (q • x) = q • fracFun D x := by
  obtain ⟨a, b, hb, rfl⟩ := exists_rep x
  have hsm : ∀ z : FractionRing S, q • z = (q : FractionRing S) * z := fun z => by
    rw [Algebra.smul_def, eq_ratCast (algebraMap ℚ (FractionRing S)) q]
  have hq : ∀ y : S, ι (q • y) = (q : FractionRing S) * ι y := by
    intro y
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      eq_ratCast (algebraMap ℚ (FractionRing S)) q]
  have e : q • (ι a / ι b) = ι (q • a) / ι b := by
    rw [hq, hsm]; ring
  rw [e, fracFun_div D hb, fracFun_div D hb]
  unfold quotDer
  rw [Derivation.map_smul, hq, hq, hsm]
  have := inj_ne hb
  field_simp

/-- The extension of a derivation of a domain to its fraction field. -/
noncomputable def fracDer : Derivation ℚ (FractionRing S) (FractionRing S) :=
  Derivation.mk'
    { toFun := fracFun D
      map_add' := fracFun_add D
      map_smul' := fun q x => by simpa using fracFun_smul D q x }
    (fun x y => by simpa [smul_eq_mul] using fracFun_mul D x y)

theorem fracDer_algebraMap (a : S) : fracDer D (ι a) = ι (D a) := by
  have : ι a = ι a / ι (1 : S) := by simp
  change fracFun D (ι a) = _
  rw [this, fracFun_div D one_ne_zero]
  simp [quotDer]

end SkewRibbonRecognition.Comparison
