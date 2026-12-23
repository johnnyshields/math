/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2NormalLift.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Compensation.Comp2FSmall
import SkewRestorationClock.Grid.NormalEmbedding

/-!
# Differentiating the normal border identity and lifting it off the normal

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:free-action`): "Differentiate it logarithmically by `f°_{a,v}` ...  Testing
the low basis of `R_0` lifts the equality off the normal."

For `f = h_S + γ` with `γ` free of `h_S` and a derivation `D` of `Λ` with `D f` free of `h_S`:
the direction keeps the normal (`D f` small) exactly when `D f = 0` (`deriv_f_eq_zero_of_tangent`:
a small element free of `h_S` vanishes on the normal).  This is the content of "these directions fix
the monic of every corresponding chart": `D f = 0` is the input.  With it, a congruence modulo `f`
differentiates to a congruence (`FSmall.deriv`), and a congruence between elements free of `h_S` is an
equality (`eq_of_small_of_letterFree`).  `deriv_eq_of_congr` combines the two: for `x - y` small and
`D x - D y` free of `h_S`, `D x = D y`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid

/-- **Tangency is `D f = 0`.**  If `D f` is free of the pole letter and small at `f`, it is zero. -/
theorem deriv_f_eq_zero_of_tangent {S : ℕ+} {γ f : Lambda} (hf : Prime f) (hfγ : f = MvPolynomial.X S + γ)
    (hγ : S ∉ γ.vars) (D : Derivation ℤ Lambda Lambda) (hDf : S ∉ (D f).vars)
    (hT : FSmall f (algebraMap Lambda LambdaField (D f))) : D f = 0 := by
  have h0 := eq_zero_of_letterFree_of_fSmall hf hfγ hγ
    (x := algebraMap Lambda LambdaField (D f)) ⟨D f, 1, hDf, by simp, one_ne_zero, by simp⟩ hT
  exact (IsFractionRing.injective Lambda LambdaField) (by simpa using h0)

/-- A congruence modulo `f` between elements free of the pole letter is an equality. -/
theorem eq_of_small_of_letterFree {S : ℕ+} {γ f : Lambda} (hf : Prime f)
    (hfγ : f = MvPolynomial.X S + γ) (hγ : S ∉ γ.vars) {x y : LambdaField}
    (hfree : LetterFree S (x - y)) (hs : FSmall f (x - y)) : x = y :=
  sub_eq_zero.mp (eq_zero_of_letterFree_of_fSmall hf hfγ hγ hfree hs)

/-- **Differentiate a congruence and lift it.**  For `D f = 0`, `x - y` small gives `D x - D y`
small, and if `D x - D y` is free of `h_S` it vanishes. -/
theorem deriv_eq_of_congr {S : ℕ+} {γ f : Lambda} (hf : Prime f)
    (hfγ : f = MvPolynomial.X S + γ) (hγ : S ∉ γ.vars) (D : Derivation ℤ Lambda Lambda)
    (hD : D f = 0) {x y : LambdaField} (hxy : FSmall f (x - y))
    (hfree : LetterFree S (extendDer D x - extendDer D y)) : extendDer D x = extendDer D y := by
  have h := FSmall.deriv hf D hD hxy
  rw [map_sub] at h
  exact eq_of_small_of_letterFree hf hfγ hγ hfree h

/-- **A direction that moves the normal breaks the congruence.**  If `D f = 1`, the element `f` is
small but its derivative is not. -/
theorem not_fsmall_of_deriv_one {f : Lambda} (hf : Prime f) (D : Derivation ℤ Lambda Lambda) (hD : D f = 1) :
    FSmall f (algebraMap Lambda LambdaField f) ∧
      ¬ FSmall f (extendDer D (algebraMap Lambda LambdaField f)) := by
  refine ⟨fsmall_self hf, ?_⟩
  rw [extendDer_algebraMap, hD, map_one]
  rintro ⟨a, b, ha, hb, hab⟩
  have hinj := IsFractionRing.injective Lambda LambdaField
  have : b = a := hinj (by simpa using hab)
  exact hb (this ▸ ha)

/-- **A polynomial free of `h_S` divisible by `c h_S + r`, `c ≠ 0`, `c`, `r` free of `h_S`, is
zero.**  Specialize `h_S ↦ -r/c` into `Frac Λ`. -/
theorem eq_zero_of_mem_span_of_free_gen {S : ℕ+} {c r a : Lambda} (hc : c ≠ 0)
    (hcS : S ∉ c.vars) (hr : S ∉ r.vars) (ha : S ∉ a.vars)
    (hmem : a ∈ Ideal.span {c * MvPolynomial.X S + r}) : a = 0 := by
  classical
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨y, rfl⟩ := hmem
  have hinj := IsFractionRing.injective Lambda LambdaField
  have hc' : algebraMap Lambda LambdaField c ≠ 0 := fun h => hc (hinj (by rw [h, map_zero]))
  let g : ℕ+ → LambdaField := fun k =>
    if k = S then -(algebraMap Lambda LambdaField r / algebraMap Lambda LambdaField c)
    else algebraMap Lambda LambdaField (MvPolynomial.X k)
  let σ : Lambda →+* LambdaField := MvPolynomial.eval₂Hom (algebraMap ℚ LambdaField) g
  have hfix : ∀ p : Lambda, S ∉ p.vars → σ p = algebraMap Lambda LambdaField p := by
    intro p hp
    have key : ∀ q : Lambda, MvPolynomial.eval₂Hom (algebraMap ℚ LambdaField)
        (fun k => algebraMap Lambda LambdaField (MvPolynomial.X k)) q =
        algebraMap Lambda LambdaField q := by
      have hext : MvPolynomial.eval₂Hom (algebraMap ℚ LambdaField)
          (fun k => algebraMap Lambda LambdaField (MvPolynomial.X k)) = algebraMap Lambda LambdaField := by
        refine MvPolynomial.ringHom_ext (fun q => ?_) (fun i => ?_)
        · rw [MvPolynomial.eval₂Hom_C]
          exact (congrFun (congrArg DFunLike.coe (RingHom.ext_rat
            ((algebraMap Lambda LambdaField).comp MvPolynomial.C) (algebraMap ℚ LambdaField))) q).symm
        · simp
      intro q
      rw [hext]
    rw [← key p]
    exact MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => by
      have : i ≠ S := fun h => hp (h ▸ hi)
      simp [g, this]) rfl
  have hf : σ (c * MvPolynomial.X S + r) = 0 := by
    rw [map_add, map_mul, hfix c hcS, hfix r hr]
    simp only [σ, MvPolynomial.eval₂Hom_X', g, if_true]
    field_simp
    ring
  have h1 : algebraMap Lambda LambdaField ((c * MvPolynomial.X S + r) * y) = 0 := by
    rw [← hfix _ ha, map_mul, hf, zero_mul]
  exact hinj (by rw [h1, map_zero])

/-- **Lift for `f = c h_S + r`.**  A small element free of `h_S` is zero. -/
theorem eq_zero_of_letterFree_of_fSmall_gen {S : ℕ+} {c r f : Lambda} (hf : Prime f)
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {x : LambdaField} (hx : LetterFree S x) (hs : FSmall f x) : x = 0 := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hb₁0, e₁⟩ := hx
  obtain ⟨a₂, b₂, ha₂, hb₂, e₂⟩ := hs
  have hinj := IsFractionRing.injective Lambda LambdaField
  have e3 : a₁ * b₂ = a₂ * b₁ := by
    apply hinj
    simp only [map_mul]
    rw [← e₁, ← e₂]; ring
  have hmem : a₁ * b₂ ∈ Ideal.span {f} := by
    rw [e3]; exact Ideal.mul_mem_right _ _ ha₂
  have hprime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  have ha1 : a₁ ∈ Ideal.span {f} := (hprime.mem_or_mem hmem).resolve_right hb₂
  have h0 : a₁ = 0 := eq_zero_of_mem_span_of_free_gen hc hcS hr ha₁ (hfe ▸ ha1)
  rw [h0, map_zero] at e₁
  have hb : algebraMap Lambda LambdaField b₁ ≠ 0 :=
    fun h => hb₁0 (hinj (h.trans (map_zero _).symm))
  exact (mul_eq_zero.1 e₁).resolve_right hb

/-- The coefficient `c` of `h_S` is not divisible by `f = c h_S + r`. -/
theorem coeff_not_mem_span {S : ℕ+} {c r f : Lambda} (hfe : f = c * MvPolynomial.X S + r)
    (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars) : c ∉ Ideal.span {f} := fun h =>
  hc (eq_zero_of_mem_span_of_free_gen hc hcS hr hcS (hfe ▸ h))

/-- **Tangency from a fixed monic.**  For `f = c h_S + r` with `D (f / c) = 0` (the monic `χ = f/c`
is fixed along `D`), `D f = (D c / c) f` is small at `f`. -/
theorem fsmall_deriv_of_chi_fixed {S : ℕ+} {c r f : Lambda} (hf : Prime f)
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (D : Derivation ℤ Lambda Lambda)
    (hchi : extendDer D (algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c) = 0) :
    FSmall f (algebraMap Lambda LambdaField (D f)) := by
  have hinj := IsFractionRing.injective Lambda LambdaField
  have hc' : algebraMap Lambda LambdaField c ≠ 0 := fun h => hc (hinj (by rw [h, map_zero]))
  have hnm := coeff_not_mem_span hfe hc hcS hr
  set χ := algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c with hχ
  have hfχ : algebraMap Lambda LambdaField f = algebraMap Lambda LambdaField c * χ := by
    rw [hχ, mul_div_cancel₀ _ hc']
  have h1 := congrArg (extendDer D) hfχ
  rw [extendDer_algebraMap, derOn_mul, hchi, extendDer_algebraMap, mul_zero, zero_add] at h1
  have h2 : algebraMap Lambda LambdaField (D f) = algebraMap Lambda LambdaField f *
      (algebraMap Lambda LambdaField (D c) / algebraMap Lambda LambdaField c) := by
    rw [h1, hfχ]; field_simp
  rw [h2]
  exact FSmall.mul_reg_self hf ⟨D c, c, hnm, div_mul_cancel₀ _ hc'⟩

end SkewRestorationClock.Compensation
