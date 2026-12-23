/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Letters.lean (letter derivations)
import SkewRestorationClock.Operators.Motion
import SkewRestorationClock.Operators.Diagram
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Derivations of the letters

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`: the variations `∂_f` of the letters).

The operator layer takes a derivation `D` of `K = Frac Λ`, `Λ = ℚ[h_1, h_2, …]`, with
`serD D H = z^k` (`∂_{h_k}`) or `D H = H f` on the proper letters (`∂_f`).

* `extendDer D`: the extension of a derivation of `Λ` to `Frac Λ` (quotient rule), through the
  ring map `a ↦ (a, D a)` into the dual numbers `K ⊕ K ε` and the universal property of the
  localization (`extendDer_algebraMap`).
* `letterDer k`: `∂_{h_k}` on `Λ`; `serD_letterDer`: `serD (extendDer (letterDer k)) H = z^k`,
  with `H = jtSeries`.
* `variationDer k m`: the derivation of `Λ` with `D h_n = h_{n-k}` for `k ≤ n < m` and `0`
  otherwise on the letters; `isVariation_variationDer`: `D h_n = [z^n](H z^k)` for `n < m`, that is
  `∂_f H = H f` on the proper letters for `f = z^k`.
* `exists_letter_derivation`, `exists_variation`: the hypotheses `hder`, `hvar` of the paired
  common values (`Ribbon.common_G`, `Ribbon.common_P_sum`) hold on `K = Frac Λ`, `H = jtSeries`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

/-- A `ℤ`-derivation of a commutative ring from an additive Leibniz map. -/
def derR {A : Type*} [CommRing A] (f : A →+ A)
    (hleib : ∀ x y, f (x * y) = x * f y + y * f x) : Derivation ℤ A A where
  toFun := f
  map_add' := map_add f
  map_smul' n x := by
    change f (n • x) = n • f x
    exact map_zsmul f n x
  map_one_eq_zero' := by
    have := hleib 1 1
    simpa using this
  leibniz' x y := by
    change f (x * y) = x • f y + y • f x
    simpa using hleib x y

/-- The type of `ℤ`-derivations of a field, with the instances of the operator layer. -/
abbrev DerOn (K : Type*) [Field K] : Type _ := Derivation ℤ K K

/-- A `ℤ`-derivation of a field from an additive Leibniz map. -/
def derF {K : Type*} [Field K] (f : K →+ K)
    (hleib : ∀ x y, f (x * y) = x * f y + y * f x) : Derivation ℤ K K where
  toFun := f
  map_add' := map_add f
  map_smul' n x := by
    change f (n • x) = n • f x
    exact map_zsmul f n x
  map_one_eq_zero' := by
    have := hleib 1 1
    simpa using this
  leibniz' x y := by
    change f (x * y) = x • f y + y • f x
    simpa using hleib x y

/-- The ring map `a ↦ (a, D a)` of `Λ` into the dual numbers over `K`. -/
noncomputable def dualMap (D : Derivation ℤ Lambda Lambda) :
    Lambda →+* TrivSqZeroExt LambdaField LambdaField where
  toFun a := TrivSqZeroExt.inl (algebraMap Lambda LambdaField a) +
    TrivSqZeroExt.inr (algebraMap Lambda LambdaField (D a))
  map_one' := by
    ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_add, add_zero]
      ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp

theorem dualMap_unit (D : Derivation ℤ Lambda Lambda) (y : nonZeroDivisors Lambda) :
    IsUnit (dualMap D y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simp only [dualMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  exact IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mpr
    (nonZeroDivisors.coe_ne_zero y))

/-- The extension of `a ↦ (a, D a)` to `Frac Λ`. -/
noncomputable def extendHom (D : Derivation ℤ Lambda Lambda) :
    LambdaField →+* TrivSqZeroExt LambdaField LambdaField :=
  IsLocalization.lift (M := nonZeroDivisors Lambda) (dualMap_unit D)

theorem extendHom_algebraMap (D : Derivation ℤ Lambda Lambda) (a : Lambda) :
    extendHom D (algebraMap Lambda LambdaField a) = dualMap D a :=
  IsLocalization.lift_eq _ a

theorem fst_extendHom (D : Derivation ℤ Lambda Lambda) (x : LambdaField) :
    (extendHom D x).fst = x := by
  have h : (TrivSqZeroExt.fstHom LambdaField LambdaField LambdaField).toRingHom.comp
      (extendHom D) = RingHom.id LambdaField := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors Lambda) (RingHom.ext fun a => ?_)
    simp [extendHom_algebraMap, dualMap]
  exact congrFun (congrArg DFunLike.coe h) x

/-- **The extension of a derivation of `Λ` to `Frac Λ`** (quotient rule). -/
noncomputable def extendDer (D : Derivation ℤ Lambda Lambda) : DerOn LambdaField :=
  derF
    { toFun := fun x => (extendHom D x).snd
      map_zero' := by simp
      map_add' := fun x y => by simp }
    (fun x y => by
      change (extendHom D (x * y)).snd = x * (extendHom D y).snd + y * (extendHom D x).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, fst_extendHom, fst_extendHom]
      simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring)

theorem extendDer_algebraMap (D : Derivation ℤ Lambda Lambda) (a : Lambda) :
    extendDer D (algebraMap Lambda LambdaField a) = algebraMap Lambda LambdaField (D a) := by
  change (extendHom D (algebraMap Lambda LambdaField a)).snd = _
  rw [extendHom_algebraMap]
  simp [dualMap]

/-- The derivation of `Λ` with prescribed values `g j` on the letters `h_j`. -/
noncomputable def letterBasedDer (g : ℕ+ → Lambda) : Derivation ℤ Lambda Lambda :=
  derR ((MvPolynomial.mkDerivation ℚ g : Derivation ℚ Lambda Lambda).toLinearMap.toAddMonoidHom)
    (fun x y => by
      change (MvPolynomial.mkDerivation ℚ g) (x * y) = _
      rw [Derivation.leibniz]; simp)

theorem letterBasedDer_X (g : ℕ+ → Lambda) (j : ℕ+) :
    letterBasedDer g (MvPolynomial.X j) = g j := by
  change MvPolynomial.mkDerivation ℚ g (MvPolynomial.X j) = g j
  exact MvPolynomial.mkDerivation_X ℚ g j

theorem letterBasedDer_one (g : ℕ+ → Lambda) : letterBasedDer g 1 = 0 :=
  Derivation.map_one_eq_zero _

theorem letterBasedDer_hPos (g : ℕ+ → Lambda) (n : ℕ) (hn : 0 < n) :
    letterBasedDer g (hPos n) = g (⟨n, hn⟩ : ℕ+) := by
  have h1 := hPos_pnat (⟨n, hn⟩ : ℕ+)
  have h2 := letterBasedDer_X g (⟨n, hn⟩ : ℕ+)
  exact (congrArg (letterBasedDer g) h1).trans h2

/-- `∂_{h_k}` on `Λ`. -/
noncomputable def letterDer (k : ℕ) : Derivation ℤ Lambda Lambda :=
  letterBasedDer fun j => if (j : ℕ) = k then 1 else 0

theorem letterDer_hPos (n k : ℕ) (hk : 0 < k) :
    letterDer k (hPos n) = if n = k then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hPos_zero, letterDer, letterBasedDer_one]
    simp [show (0 : ℕ) ≠ k by omega]
  · rw [letterDer, letterBasedDer_hPos _ n hn]
    rfl

theorem serD_letterDer (k : ℕ) (hk : 0 < k) :
    serD (extendDer (letterDer k)) jtSeries = (X : PowerSeries LambdaField) ^ k := by
  ext n
  rw [coeff_serD, coeff_X_pow]
  simp only [jtSeries, coeff_mk, hh_natCast]
  rw [extendDer_algebraMap, letterDer_hPos n k hk]
  split_ifs <;> simp

/-- The variation `∂_f` for `f = z^k` on the letters `h_n`, `n < m`: `D h_n = h_{n-k}`. -/
noncomputable def variationDer (k m : ℕ) : Derivation ℤ Lambda Lambda :=
  letterBasedDer fun j => if k ≤ (j : ℕ) ∧ (j : ℕ) < m then hPos ((j : ℕ) - k) else 0

theorem variationDer_hPos (k m n : ℕ) (hk : 0 < k) (hn : n < m) :
    variationDer k m (hPos n) = if k ≤ n then hPos (n - k) else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [hPos_zero, variationDer, letterBasedDer_one]
    simp [show ¬ k ≤ 0 by omega]
  · rw [variationDer, letterBasedDer_hPos _ n hn0]
    simp [hn]

theorem isVariation_variationDer (k m : ℕ) (hk : 0 < k) :
    IsVariation (extendDer (variationDer k m)) m jtSeries ((X : PowerSeries LambdaField) ^ k) := by
  intro n hn
  rw [coeff_serD, coeff_mul_X_pow']
  simp only [jtSeries, coeff_mk, hh_natCast]
  rw [extendDer_algebraMap, variationDer_hPos k m n hk hn]
  split_ifs <;> simp

/-- The derivations `∂_{h_k}`, `1 ≤ k ≤ m`, exist on `K = Frac Λ` with `serD D H = z^k`. -/
theorem exists_letter_derivation (m : ℕ) :
    ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerOn LambdaField,
      serD D jtSeries = (X : PowerSeries LambdaField) ^ k :=
  fun k hk _ => ⟨extendDer (letterDer k), serD_letterDer k hk⟩

/-- The variations `∂_f`, `f = z^k`, exist on `K = Frac Λ`. -/
theorem exists_variation (m : ℕ) :
    ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerOn LambdaField,
      IsVariation D m jtSeries ((X : PowerSeries LambdaField) ^ k) :=
  fun k hk _ => ⟨extendDer (variationDer k m), isVariation_variationDer k m hk⟩

end SkewRestorationClock.Ribbon
