/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PoleValuation.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Expansion

/-!
# The valuation at the pole coordinate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "At positive span use the monic `χ_C` as pole
coordinate."

For an irreducible `s = a h_b + r` (with `a`, `r` free of `h_b`, `a ≠ 0`) the expansion `ι` of
`Ribbon.Expansion` has `order (ι p) = multiplicity of s in p`.  The constant coefficient of `ι p` is
the value of `p` at `h_b = -r/a`; if it vanishes then `s ∣ p` by the Gauss lemma over
`Frac Λ_b`, `Λ_b = ℚ[h_n, n ≠ b]` (`not_dvd_coeff_ne_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open HahnSeries SkewGluing SkewRestorationClock.Operators

theorem splitB_rename (b : ℕ+) (q : MvPolynomial (Others b) ℚ) :
    splitB b (MvPolynomial.rename (Subtype.val : Others b → ℕ+) q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.rename_C]
    exact (splitB b).commutes a
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.rename_X, hp, splitB_X_ne b n.1 n.2]

theorem ofPowerSeries_coeff_zero (x : PowerSeries KK) :
    (HahnSeries.ofPowerSeries ℤ KK x).coeff 0 = PowerSeries.coeff 0 x := by
  simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) x 0

theorem ofPowerSeries_coeff_neg (x : PowerSeries KK) (i : ℤ) (hi : i < 0) :
    (HahnSeries.ofPowerSeries ℤ KK x).coeff i = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨n, hn⟩
  have : (0 : ℤ) ≤ i := by rw [← hn]; exact Int.natCast_nonneg n
  omega

/-- The constant coefficient of the expansion is the value at `h_b = -c`. -/
theorem expandHom_coeff_zero (b : ℕ+) (c : KK) (p : Lambda) :
    (expandHom b c p).coeff 0 = ((splitB b p).map (othersHom b)).eval (-c) := by
  rw [expandHom_apply]
  set Q : Polynomial KK := ((splitB b p).map (othersHom b)).comp (Polynomial.X - Polynomial.C c)
    with hQ
  change (HahnSeries.ofPowerSeries ℤ KK (Q : PowerSeries KK)).coeff 0 = _
  rw [ofPowerSeries_coeff_zero, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, hQ,
    Polynomial.eval_comp]
  simp

theorem expandHom_coeff_neg (b : ℕ+) (c : KK) (p : Lambda) (i : ℤ) (hi : i < 0) :
    (expandHom b c p).coeff i = 0 := by
  rw [expandHom_apply]
  exact ofPowerSeries_coeff_neg _ i hi

/-- **If the constant coefficient vanishes then the prime divides.**  Let
`s = a h_b + r` (`a`, `r` free of `h_b`, `a ≠ 0`) be irreducible, and `c = r / a` in `KK`.  If
`(expandHom b c p).coeff 0 = 0` then `s ∣ p`. -/
theorem dvd_of_coeff_zero (b : ℕ+) (a₀ r₀ : MvPolynomial (Others b) ℚ) (ha₀ : a₀ ≠ 0)
    (hs : Irreducible (MvPolynomial.rename (Subtype.val : Others b → ℕ+) a₀ * MvPolynomial.X b +
      MvPolynomial.rename (Subtype.val : Others b → ℕ+) r₀))
    (p : Lambda) (h0 : (expandHom b (othersHom b r₀ / othersHom b a₀) p).coeff 0 = 0) :
    MvPolynomial.rename (Subtype.val : Others b → ℕ+) a₀ * MvPolynomial.X b +
      MvPolynomial.rename (Subtype.val : Others b → ℕ+) r₀ ∣ p := by
  set s : Lambda := MvPolynomial.rename (Subtype.val : Others b → ℕ+) a₀ * MvPolynomial.X b +
      MvPolynomial.rename (Subtype.val : Others b → ℕ+) r₀ with hsdef
  set S : Polynomial (MvPolynomial (Others b) ℚ) := Polynomial.C a₀ * Polynomial.X +
    Polynomial.C r₀ with hS
  have hSs : splitB b s = S := by
    simp only [hsdef, hS, map_add, map_mul, splitB_rename, splitB_X_self]
  have hirr : Irreducible S := by
    rw [← hSs]
    exact (MulEquiv.irreducible_iff (splitB b).toMulEquiv).mpr hs
  have hdeg : S.natDegree ≠ 0 := by
    rw [hS, Polynomial.natDegree_linear ha₀]
    exact one_ne_zero
  have hprim : S.IsPrimitive := hirr.isPrimitive hdeg
  rw [expandHom_coeff_zero] at h0
  set φ := othersHom b with hφ
  set K0 := FractionRing (MvPolynomial (Others b) ℚ)
  let ψ : K0 →+* KK := IsFractionRing.lift (A := MvPolynomial (Others b) ℚ) (K := K0)
    (L := KK) (g := φ) (othersHom_injective b)
  have hψ : ∀ x, ψ (algebraMap _ K0 x) = φ x := fun x => IsFractionRing.lift_algebraMap _ x
  have hφa : φ a₀ ≠ 0 := (map_ne_zero_iff _ (othersHom_injective b)).mpr ha₀
  have ha' : algebraMap (MvPolynomial (Others b) ℚ) K0 a₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ K0)).mpr ha₀
  set x0 : K0 := -(algebraMap _ K0 r₀) / algebraMap _ K0 a₀ with hx0
  have hψx0 : ψ x0 = -(φ r₀ / φ a₀) := by
    rw [hx0, map_div₀, map_neg, hψ, hψ]; ring
  have hcomp : ψ.comp (algebraMap _ K0) = φ := RingHom.ext hψ
  have hroot : Polynomial.eval x0 ((splitB b p).map (algebraMap _ K0)) = 0 := by
    apply ψ.injective
    rw [map_zero, ← Polynomial.eval₂_at_apply ψ x0, ← Polynomial.eval_map, hψx0,
      Polynomial.map_map, hcomp]
    exact h0
  have hdvdK : S.map (algebraMap _ K0) ∣ (splitB b p).map (algebraMap _ K0) := by
    have h1 : (Polynomial.X - Polynomial.C x0) ∣ (splitB b p).map (algebraMap _ K0) :=
      Polynomial.dvd_iff_isRoot.mpr hroot
    have hax : algebraMap (MvPolynomial (Others b) ℚ) K0 a₀ * x0 =
        -(algebraMap (MvPolynomial (Others b) ℚ) K0 r₀) := by
      rw [hx0, mul_comm]; exact div_mul_cancel₀ _ ha'
    have h2 : S.map (algebraMap _ K0) = Polynomial.C (algebraMap _ K0 a₀) *
        (Polynomial.X - Polynomial.C x0) := by
      rw [hS]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      rw [mul_sub, ← Polynomial.C_mul, hax, map_neg]
      ring
    rw [h2, (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ ha')).mul_left_dvd]
    exact h1
  have hdvd : S ∣ splitB b p := hprim.dvd_of_fraction_map_dvd_fraction_map hdvdK
  rw [← hSs] at hdvd
  exact (map_dvd_iff (splitB b).toMulEquiv).mp hdvd

theorem order_mul_laurent {f g : LaurentSeries KK} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).order = f.order + g.order := by
  have hl : f.leadingCoeff * g.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (leadingCoeff_ne_zero.mpr hg)
  exact HahnSeries.order_mul_of_ne_zero hl

theorem order_pow_laurent {f : LaurentSeries KK} (hf : f ≠ 0) (k : ℕ) :
    (f ^ k).order = k * f.order := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, order_mul_laurent (pow_ne_zero _ hf) hf, ih]; push_cast; ring

/-- A series with no negative terms and nonzero constant term has order zero. -/
theorem order_eq_zero_of_coeff {f : LaurentSeries KK} (hneg : ∀ i : ℤ, i < 0 → f.coeff i = 0)
    (h0 : f.coeff 0 ≠ 0) : f.order = 0 := by
  have hf : f ≠ 0 := fun h => h0 (by rw [h]; simp)
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  push Not at hlt
  have := hneg _ hlt
  rw [← HahnSeries.leadingCoeff_eq] at this
  exact leadingCoeff_ne_zero.mpr hf this

/-- **The valuation at the prime**: if `p = s^k p'` with `s ∤ p'`, the expansion of `p` has order
exactly `k`. -/
theorem order_expandHom (b : ℕ+) (a₀ r₀ : MvPolynomial (Others b) ℚ) (ha₀ : a₀ ≠ 0)
    (hs : Irreducible (MvPolynomial.rename (Subtype.val : Others b → ℕ+) a₀ * MvPolynomial.X b +
      MvPolynomial.rename (Subtype.val : Others b → ℕ+) r₀))
    (k : ℕ) (p' : Lambda) (hp' : ¬ (MvPolynomial.rename (Subtype.val : Others b → ℕ+) a₀ *
      MvPolynomial.X b + MvPolynomial.rename (Subtype.val : Others b → ℕ+) r₀) ∣ p') :
    (expandHom b (othersHom b r₀ / othersHom b a₀)
      ((MvPolynomial.rename (Subtype.val : Others b → ℕ+) a₀ * MvPolynomial.X b +
        MvPolynomial.rename (Subtype.val : Others b → ℕ+) r₀) ^ k * p')).order = k := by
  set c := othersHom b r₀ / othersHom b a₀ with hc
  set s : Lambda := MvPolynomial.rename (Subtype.val : Others b → ℕ+) a₀ * MvPolynomial.X b +
      MvPolynomial.rename (Subtype.val : Others b → ℕ+) r₀ with hsdef
  have hla : othersHom b a₀ ≠ 0 := (map_ne_zero_iff _ (othersHom_injective b)).mpr ha₀
  have hsexp : expandHom b c s =
      HahnSeries.C (othersHom b a₀) * HahnSeries.single (1 : ℤ) (1 : KK) := by
    have hfa : expandHom b c (MvPolynomial.rename (Subtype.val : Others b → ℕ+) a₀) =
        HahnSeries.C (othersHom b a₀) := expandHom_rename b c a₀
    have hfr : expandHom b c (MvPolynomial.rename (Subtype.val : Others b → ℕ+) r₀) =
        HahnSeries.C (othersHom b r₀) := expandHom_rename b c r₀
    rw [hsdef, map_add, map_mul, hfa, hfr, expandHom_X_self, mul_sub, ← map_mul HahnSeries.C]
    have : othersHom b a₀ * c = othersHom b r₀ := by rw [hc]; field_simp
    rw [this]; ring
  have hs1 : expandHom b c s = HahnSeries.single (1 : ℤ) (othersHom b a₀) := by
    rw [hsexp, HahnSeries.C_mul_eq_smul]
    ext i
    simp [HahnSeries.coeff_single]
  have hs0 : expandHom b c s ≠ 0 := by
    rw [hs1]; exact fun h => hla (by simpa using congrArg (fun x : LaurentSeries KK => x.coeff 1) h)
  have hord1 : (expandHom b c s).order = 1 := by
    rw [hs1]; exact HahnSeries.order_single hla
  have hp'0 : (expandHom b c p').coeff 0 ≠ 0 := fun h => hp' (dvd_of_coeff_zero b a₀ r₀ ha₀ hs p' h)
  have hord0 : (expandHom b c p').order = 0 :=
    order_eq_zero_of_coeff (expandHom_coeff_neg b c p') hp'0
  have hp'ne : expandHom b c p' ≠ 0 := fun h => hp'0 (by rw [h]; simp)
  rw [map_mul, map_pow, order_mul_laurent (pow_ne_zero _ hs0) hp'ne, order_pow_laurent hs0, hord1,
    hord0]
  simp

/-- **Every nonzero polynomial has an expansion of order its multiplicity at the prime.** -/
theorem exists_order_expandHom (b : ℕ+) (a₀ r₀ : MvPolynomial (Others b) ℚ) (ha₀ : a₀ ≠ 0)
    (hs : Irreducible (MvPolynomial.rename (Subtype.val : Others b → ℕ+) a₀ * MvPolynomial.X b +
      MvPolynomial.rename (Subtype.val : Others b → ℕ+) r₀))
    (p : Lambda) (hp : p ≠ 0) :
    ∃ (k : ℕ) (p' : Lambda), p = (MvPolynomial.rename (Subtype.val : Others b → ℕ+) a₀ *
        MvPolynomial.X b + MvPolynomial.rename (Subtype.val : Others b → ℕ+) r₀) ^ k * p' ∧
      (expandHom b (othersHom b r₀ / othersHom b a₀) p).order = k := by
  obtain ⟨k, p', hdvd, hp'⟩ := WfDvdMonoid.max_power_factor hp hs
  exact ⟨k, p', hp', by rw [hp']; exact order_expandHom b a₀ r₀ ha₀ hs k p' hdvd⟩

/-- The expansion of `Expansion.exists_expansion`, with its restriction to `Λ` identified. -/
theorem exists_expansion_hom {F : Type*} [Field F] [Algebra Lambda F] [IsFractionRing Lambda F]
    (b : ℕ+) (c : KK) : ∃ ι : F →+* LaurentSeries KK,
      ∀ p : Lambda, ι (algebraMap Lambda F p) = expandHom b c p :=
  ⟨IsFractionRing.lift (A := Lambda) (K := F) (L := LaurentSeries KK) (g := expandHom b c)
    (expandHom_injective b c), fun p => IsFractionRing.lift_algebraMap _ p⟩

end SkewRestorationClock.Ribbon
