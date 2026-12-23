/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/LowFree.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.LowField
import SkewRestorationClock.Grid.FieldCondition
import SkewRestorationClock.Ribbon.Letters
import SkewRestorationClock.Operators.EnterPaired

/-!
# The field of the letters free of `h_p, …, h_m`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`): "Use the derivative denoted by a dot with log input `z^p u`
over the low field."

`lowFree p m` is the subfield of `Frac Λ` of quotients of polynomials free of every letter `h_S`,
`p ≤ S ≤ m`.  `exists_variation_free`: there is a derivation `D` with `D 𝓗 = 𝓗 f` through
degree `m` that kills `lowFree p m`: it is the combination of the letter derivations `∂_{h_k}`,
`p ≤ k ≤ m`, with the coefficients of `𝓗 f`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewGluing
  SkewRestorationClock.Grid

/-- A derivation killing numerator and denominator kills the quotient. -/
theorem D_of_quot {K : Type*} [Field K] (D : Derivation ℤ K K) {x a b : K} (hxb : x * b = a)
    (hb : b ≠ 0) (Da : D a = 0) (Db : D b = 0) : D x = 0 := by
  have h1 := D.leibniz x b
  rw [hxb, Da, Db] at h1
  simp only [smul_eq_mul, mul_zero, zero_add] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left hb

/-- A letter derivation kills the quotients of polynomials free of its letter. -/
theorem letterDer_free {S : ℕ+} {x : LambdaField} (hx : LetterFree S x) :
    extendDer (letterDer (S : ℕ)) x = 0 := by
  obtain ⟨a, b, ha, hb, hb0, hxb⟩ := hx
  have hder : ∀ q : Lambda, S ∉ q.vars → letterDer (S : ℕ) q = 0 := by
    intro q hq
    have e : (MvPolynomial.mkDerivation ℚ
        (fun j : ℕ+ => if (j : ℕ) = (S : ℕ) then (1 : Lambda) else 0) :
        Derivation ℚ Lambda Lambda) = MvPolynomial.pderiv S := by
      unfold MvPolynomial.pderiv
      congr 1
      funext j
      simp [Pi.single_apply, PNat.coe_inj, eq_comm]
    change MvPolynomial.mkDerivation ℚ _ q = 0
    rw [e]
    exact MvPolynomial.pderiv_eq_zero_of_notMem_vars hq
  have hinj := IsFractionRing.injective Lambda LambdaField
  have hbne : algebraMap Lambda LambdaField b ≠ 0 :=
    fun h => hb0 (hinj (h.trans (map_zero _).symm))
  have e1 : extendDer (letterDer (S : ℕ)) (algebraMap Lambda LambdaField b) = 0 := by
    rw [extendDer_algebraMap, hder b hb, map_zero]
  have e2 : extendDer (letterDer (S : ℕ)) (algebraMap Lambda LambdaField a) = 0 := by
    rw [extendDer_algebraMap, hder a ha, map_zero]
  exact D_of_quot _ hxb hbne e2 e1

/-- Quotients of polynomials free of the letters `h_S`, `p ≤ S ≤ m`, form a subfield. -/
noncomputable def lowFree (p m : ℕ) : Subfield LambdaField where
  carrier := {x | ∀ S : ℕ+, p ≤ (S : ℕ) → (S : ℕ) ≤ m → LetterFree S x}
  mul_mem' := fun ha hb S h1 h2 => (ha S h1 h2).mul (hb S h1 h2)
  one_mem' := fun S _ _ => LetterFree.one
  add_mem' := fun ha hb S h1 h2 => (ha S h1 h2).add (hb S h1 h2)
  zero_mem' := fun S _ _ => LetterFree.zero
  neg_mem' := fun ha S h1 h2 => (ha S h1 h2).neg
  inv_mem' := by
    intro x hx S h1 h2
    by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact LetterFree.zero
    obtain ⟨a, b, ha, hb, hb0, e⟩ := hx S h1 h2
    have hinj := IsFractionRing.injective Lambda LambdaField
    have hbne : algebraMap Lambda LambdaField b ≠ 0 :=
      fun h => hb0 (hinj (h.trans (map_zero _).symm))
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, map_zero] at e
      exact h0 ((mul_eq_zero.mp e).resolve_right hbne)
    refine ⟨b, a, hb, ha, ha0, ?_⟩
    have hxne : algebraMap Lambda LambdaField a ≠ 0 :=
      fun h => ha0 (hinj (h.trans (map_zero _).symm))
    field_simp
    exact e.symm

/-- **The variation of `lem:two-starts`, killing the low field.**  For `f` of order at least `p`
there is a derivation `D` with `D 𝓗 = 𝓗 f` through degree `N - 1` that kills every quotient of
polynomials free of the letters `h_k`, `p ≤ k < N`. -/
theorem exists_variation_free (N p : ℕ) (f : LambdaField⟦X⟧) (hf : ∀ k, k < p → coeff k f = 0)
    (hp : 1 ≤ p) :
    ∃ D : DerOn LambdaField, IsVariation D N jtSeries f ∧
      ∀ x ∈ lowFree p (N - 1), D x = 0 := by
  classical
  have hf0 : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact hf 0 (by omega)
  have hc : ∀ k, k < p → coeff k (jtSeries * f) = 0 := by
    intro k hk
    rw [coeff_mul]
    exact Finset.sum_eq_zero fun ⟨a, c⟩ hac => by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hac
      rw [hf c (by simp only at this; omega), mul_zero]
  let Dk : ℕ → DerOn LambdaField := fun k => extendDer (letterDer k)
  let D : DerOn LambdaField :=
    ∑ k ∈ Finset.range N, (if 0 < k then coeff k (jtSeries * f) else 0) • Dk k
  have key : ∀ (s : Finset ℕ) (c : ℕ → LambdaField) (x : LambdaField),
      (∑ k ∈ s, c k • Dk k) x = ∑ k ∈ s, c k * Dk k x := by
    intro s c x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 : ∀ (D1 D2 : DerOn LambdaField) (y : LambdaField), (D1 + D2) y = D1 y + D2 y :=
        fun _ _ _ => rfl
      have h2 : ∀ (c : LambdaField) (D1 : DerOn LambdaField) (y : LambdaField),
          (c • D1) y = c * D1 y := fun _ _ _ => rfl
      rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, ih, h2]
  refine ⟨D, fun n hn => ?_, fun x hx => ?_⟩
  · have hDk : ∀ k, 0 < k → ∀ m, coeff m (serD (Dk k) jtSeries) = if m = k then 1 else 0 := by
      intro k hk m
      have := serD_letterDer k hk
      change coeff m (serD (extendDer (letterDer k)) jtSeries) = _
      rw [this, coeff_X_pow]
    rw [coeff_serD]
    have hsum : D (coeff n jtSeries) = ∑ k ∈ Finset.range N,
        (if 0 < k then coeff k (jtSeries * f) else 0) * Dk k (coeff n jtSeries) := key _ _ _
    rw [hsum]
    have hd : ∀ k, 0 < k → Dk k (coeff n jtSeries) = if n = k then 1 else 0 := by
      intro k hk
      have := hDk k hk n
      rw [coeff_serD] at this
      exact this
    rw [Finset.sum_eq_single n]
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp [coeff_zero_eq_constantCoeff_apply, hf0]
      · rw [if_pos h0, hd n h0, if_pos rfl, mul_one]
    · intro k _ hkn
      by_cases hk : 0 < k
      · rw [if_pos hk, hd k hk, if_neg (Ne.symm hkn), mul_zero]
      · rw [if_neg hk, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  · change (∑ k ∈ Finset.range N, (if 0 < k then coeff k (jtSeries * f) else 0) • Dk k) x = 0
    rw [key]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkN := Finset.mem_range.mp hk
    by_cases hk0 : 0 < k
    · by_cases hkp : k < p
      · rw [if_pos hk0, hc k hkp, zero_mul]
      · have := letterDer_free (S := ⟨k, hk0⟩) (hx ⟨k, hk0⟩ (by simp; omega) (by simp; omega))
        change extendDer (letterDer k) x = 0 at this
        rw [if_pos hk0]
        change _ * extendDer (letterDer k) x = 0
        rw [this, mul_zero]
    · rw [if_neg hk0, zero_mul]

end SkewRestorationClock.Cell
