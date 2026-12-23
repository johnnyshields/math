/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinVariation.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinTangent
import SkewRestorationClock.Grid.NormalEmbedding
import SkewRestorationClock.Cell.LowFree

/-!
# A variation of the driver with a small value at the prime

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): a direction `D` with `D 𝓗 = 𝓗 f°` whose value at the prime is small.

`varDer N g` is the derivation `∑_{0<k<N} [z^k] (𝓗 g) ∂_{h_k}` of `Frac Λ`; it has
`IsVariation (varDer N g) N jtSeries g` when `g(0) = 0` (`isVariation_varDer`) and, on `Λ`,
`varDer N g q = ∑_{k<N} [z^k](𝓗 g) · ∂_{h_k} q` (`varDer_algebraMap`).  Hence
`floc_varDer`: for `c ∈ Λ` and a prime `f` involving `h_S`, `varDer N g c` is integral at `f` when
the coefficients `[z^k](𝓗 g)`, `h_k` a letter of `c`, `k < N`, are quotients of polynomials free of
`h_S` (`LetterFree`).  `hD_of_variation`: with `f = c h_S + r`, `D χ = 0` for every variation, and
those coefficients free of `h_S`, there is `D : DerOn LambdaField` with `IsVariation D m jtSeries g`
and `FSmall f (D f)`.  The derivation takes values in `Frac Λ`: a `Λ`-valued `D` would need the
coefficients of `𝓗 g` in `Λ`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries

/-- The derivation `∑_{0<k<N} [z^k](𝓗 g) ∂_{h_k}` of `Frac Λ`. -/
noncomputable def varDer (N : ℕ) (g : LambdaField⟦X⟧) : DerOn LambdaField :=
  ∑ k ∈ Finset.range N, (if 0 < k then coeff k (jtSeries * g) else 0) • extendDer (letterDer k)

theorem varDer_apply (N : ℕ) (g : LambdaField⟦X⟧) (x : LambdaField) :
    varDer N g x = ∑ k ∈ Finset.range N,
      (if 0 < k then coeff k (jtSeries * g) else 0) * extendDer (letterDer k) x := by
  classical
  have key : ∀ (s : Finset ℕ) (c : ℕ → LambdaField) (x : LambdaField),
      (∑ k ∈ s, c k • extendDer (letterDer k)) x = ∑ k ∈ s, c k * extendDer (letterDer k) x := by
    intro s c x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 : ∀ (D1 D2 : DerOn LambdaField) (y : LambdaField), (D1 + D2) y = D1 y + D2 y :=
        fun _ _ _ => rfl
      have h2 : ∀ (c : LambdaField) (D1 : DerOn LambdaField) (y : LambdaField),
          (c • D1) y = c * D1 y := fun _ _ _ => rfl
      rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, ih, h2]
  exact key _ _ x

theorem varDer_algebraMap (N : ℕ) (g : LambdaField⟦X⟧) (q : Lambda) :
    varDer N g (algebraMap Lambda LambdaField q) = ∑ k ∈ Finset.range N,
      (if 0 < k then coeff k (jtSeries * g) else 0) *
        algebraMap Lambda LambdaField (letterDer k q) := by
  rw [varDer_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [extendDer_algebraMap]

theorem isVariation_varDer (N : ℕ) (g : LambdaField⟦X⟧) (hg0 : constantCoeff g = 0) :
    IsVariation (varDer N g) N jtSeries g := by
  classical
  intro n hn
  have hDk : ∀ k, 0 < k → ∀ m, coeff m (serD (extendDer (letterDer k)) jtSeries) =
      if m = k then 1 else 0 := by
    intro k hk m
    rw [serD_letterDer k hk, coeff_X_pow]
  rw [coeff_serD]
  have hsum := varDer_apply N g (coeff n jtSeries)
  rw [hsum]
  have hd : ∀ k, 0 < k → extendDer (letterDer k) (coeff n jtSeries) = if n = k then 1 else 0 := by
    intro k hk
    have := hDk k hk n
    rw [coeff_serD] at this
    exact this
  rw [Finset.sum_eq_single n]
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp [coeff_zero_eq_constantCoeff_apply, hg0]
    · rw [if_pos h0, hd n h0, if_pos rfl, mul_one]
  · intro k _ hkn
    by_cases hk : 0 < k
    · rw [if_pos hk, hd k hk, if_neg (Ne.symm hkn), mul_zero]
    · rw [if_neg hk, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr hn) h

theorem letterDer_eq_zero_of_notMem {k : ℕ} (hk : 0 < k) {q : Lambda}
    (hq : (⟨k, hk⟩ : ℕ+) ∉ q.vars) : letterDer k q = 0 := by
  have hx : LetterFree (⟨k, hk⟩ : ℕ+) (algebraMap Lambda LambdaField q) :=
    ⟨q, 1, hq, by rw [MvPolynomial.vars_one]; exact Finset.notMem_empty _, one_ne_zero, by simp⟩
  have h := Cell.letterDer_free (S := ⟨k, hk⟩) hx
  change extendDer (letterDer k) (algebraMap Lambda LambdaField q) = 0 at h
  rw [extendDer_algebraMap] at h
  exact (IsFractionRing.injective Lambda LambdaField) (by simpa using h)

theorem floc_of_letterFree {f : Lambda} {S : ℕ+} (hS : S ∈ f.vars) {x : LambdaField}
    (hx : LetterFree S x) : FLoc f x := by
  obtain ⟨a, b, -, hb, hb0, h⟩ := hx
  exact ⟨a, b, not_dvd_of_free hS hb hb0, h⟩

/-- **The value of `varDer` at a polynomial is integral at `f`** when the coefficients of `𝓗 g`
at the letters of the polynomial are free of `h_S`. -/
theorem floc_varDer {f : Lambda} (hf : Prime f) {S : ℕ+} (hS : S ∈ f.vars) (N : ℕ)
    (g : LambdaField⟦X⟧) (c : Lambda)
    (hfree : ∀ u ∈ c.vars, (u : ℕ) < N → LetterFree S (coeff (u : ℕ) (jtSeries * g))) :
    FLoc f (varDer N g (algebraMap Lambda LambdaField c)) := by
  rw [varDer_algebraMap]
  refine Subring.sum_mem (Sloc hf) fun k hk => ?_
  have hkN := Finset.mem_range.1 hk
  by_cases hk0 : 0 < k
  · rw [if_pos hk0]
    by_cases hv : (⟨k, hk0⟩ : ℕ+) ∈ c.vars
    · have h1 : LetterFree S (coeff k (jtSeries * g)) := hfree (⟨k, hk0⟩ : ℕ+) hv hkN
      exact FLoc.mul hf (floc_of_letterFree hS h1) (FLoc.algebraMap' hf _)
    · rw [letterDer_eq_zero_of_notMem hk0 hv, map_zero, mul_zero]
      exact FLoc.zero hf
  · rw [if_neg hk0, zero_mul]; exact FLoc.zero hf

/-- **`hD` for a prime linear in its top letter.**  Let `f = c h_S + r` be prime with `c ≠ 0`,
`S ∉ c.vars`, `S ∈ f.vars`, `g` a series with `g(0) = 0` whose `𝓗 g`-coefficients at the letters of
`c` (below `m`) are free of `h_S`, and suppose every variation `D H = H g` through degree `m` fixes
`f / ∂_S f`.  Then there is a derivation `D` of `Frac Λ` with `IsVariation D m jtSeries g` and
`FSmall f (D f)`. -/
theorem hD_of_variation {f c r : Lambda} (hf : Prime f) {S : ℕ+} (hfe : f = c * MvPolynomial.X S + r)
    (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars) (hS : S ∈ f.vars) (m : ℕ)
    (g : LambdaField⟦X⟧) (hg0 : constantCoeff g = 0)
    (hfree : ∀ u ∈ c.vars, (u : ℕ) < m → LetterFree S (coeff (u : ℕ) (jtSeries * g)))
    (hχ : ∀ D : DerOn LambdaField, IsVariation D m jtSeries g →
      D (algebraMap Lambda LambdaField f / algebraMap Lambda LambdaField c) = 0) :
    ∃ D : DerOn LambdaField, IsVariation D m jtSeries g ∧
      FSmall f (D (algebraMap Lambda LambdaField f)) := by
  have hd : MvPolynomial.pderiv S f = c := by
    rw [hfe, map_add, Derivation.leibniz, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hcS, MvPolynomial.pderiv_eq_zero_of_notMem_vars hr]
    simp
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  have hcn : c ∉ Ideal.span {f} := by
    refine not_dvd_of_free hS hcS hc
  have hV := isVariation_varDer m g hg0
  refine ⟨varDer m g, hV, ?_⟩
  refine fsmall_deriv_of_chi_zero hf (S := S) (by rw [hd]; exact hcn) _ ?_ ?_
  · rw [hd]; exact hχ _ hV
  · rw [hd]; exact floc_varDer hf hS m g c hfree

end SkewRestorationClock.Windows
