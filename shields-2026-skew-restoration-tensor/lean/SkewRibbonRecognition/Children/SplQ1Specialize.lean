-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplQ1Specialize.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplQ1Specialize.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplQ1Specialize.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.PieceSpecialize
import SkewRibbonRecognition.Cofaces.MixedHAFromRaw

/-!
# The `q = 1` identity specializes to any ring map of the returned letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`, on the model of
`piece_specialize`.  `Q1Raw M A e₀ e₁ a b` is the vanishing of a fixed expression `Q1Sum` in the
array `A` and the entry sequences `e₀, e₁`.  At the landing, `A = mixedArray L s` is the value at
the returned letters of the polynomial array `arrPoly`, and an entry sequence `n ↦ [u^n]ψ(x)` is
the value of `n ↦ repPoly L s x n`.  The returned letters being independent, the identity of the
landing is an identity of those polynomials, hence of their images under every ring map `ν`
(`q1Raw_specialize`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial PowerSeries Finset

/-- The expression of `Q1Raw` over an arbitrary commutative ring. -/
def Q1Sum {T : Type*} [CommRing T] (M : ℕ) (A : ℕ → ℕ → T) (e₀ e₁ : ℕ → T) (a b : ℕ) : T :=
  ∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k *
    ((if a ≤ k ∧ 0 ≤ (j : ℤ) + a - k - ((M - b : ℕ) : ℤ) - 2 + 1 then
        e₀ (((j : ℤ) + a - k - ((M - b : ℕ) : ℤ) - 2 + 1).toNat) else 0)
      + (if b ≤ k ∧ 0 ≤ (j : ℤ) + b - k - ((M - a : ℕ) : ℤ) - 2 + 1 then
        e₁ (((j : ℤ) + b - k - ((M - a : ℕ) : ℤ) - 2 + 1).toNat) else 0))

theorem q1Raw_iff_Q1Sum {K : Type*} [Field K] (M : ℕ) (A : ℕ → ℕ → K) (e₀ e₁ : ℕ → K)
    (a b : ℕ) : Q1Raw M A e₀ e₁ a b ↔ Q1Sum M A e₀ e₁ a b = 0 := Iff.rfl

theorem Q1Sum_map {T T' : Type*} [CommRing T] [CommRing T'] (φ : T →+* T') (M : ℕ)
    (A : ℕ → ℕ → T) (e₀ e₁ : ℕ → T) (a b : ℕ) :
    φ (Q1Sum M A e₀ e₁ a b) =
      Q1Sum M (fun j k => φ (A j k)) (fun n => φ (e₀ n)) (fun n => φ (e₁ n)) a b := by
  unfold Q1Sum
  simp only [map_sum, map_mul, map_add]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  split_ifs <;> simp

/-- `Q1Sum` reads the entry sequences only at indices below `M`, for cutoffs `a, b ≤ M`. -/
theorem Q1Sum_congr_lt {T : Type*} [CommRing T] (M : ℕ) (A : ℕ → ℕ → T) (e₀ e₁ e₀' e₁' : ℕ → T)
    (a b : ℕ) (haM : a ≤ M) (hbM : b ≤ M) (h0 : ∀ n < M, e₀ n = e₀' n)
    (h1 : ∀ n < M, e₁ n = e₁' n) :
    Q1Sum M A e₀ e₁ a b = Q1Sum M A e₀' e₁' a b := by
  unfold Q1Sum
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  have hj' := Finset.mem_Icc.mp hj
  have hk' := Finset.mem_range.mp hk
  congr 1
  congr 1
  · split_ifs with hc
    · exact h0 _ (by omega)
    · rfl
  · split_ifs with hc
    · exact h1 _ (by omega)
    · rfl

variable {L : LandingData}

/-- **The `q = 1` identity at the landing specializes under any ring map `ν`.**  If the landing
identity holds for the entry sequences `[u^n]ψ(x₀)`, `[u^n]ψ(x₁)`, then `Q1Sum` of the polynomial
array and the polynomial representatives vanishes under every ring map `ν` of the returned
letters. -/
theorem q1Raw_specialize (s : ℕ) (x₀ x₁ : CoordField (FineCoords L)) (a b : ℕ)
    (h0 : Q1Raw L.M (fun j k => mixedArray L s j k)
      (fun n => PowerSeries.coeff n (mixedTwistMap L s x₀))
      (fun n => PowerSeries.coeff n (mixedTwistMap L s x₁)) a b)
    {E : Type*} [CommRing E] (ν : MvPolynomial ℕ+ (CoordField (FineCoords L)) →+* E) :
    Q1Sum L.M (fun j k => ν (arrPoly L s j k)) (fun n => ν (repPoly L s x₀ n))
      (fun n => ν (repPoly L s x₁ n)) a b = 0 := by
  set φ := MvPolynomial.eval₂Hom (fineMap L) (returnedLetters L) with hφ
  have hinj : Function.Injective φ := returnedLetters_independent
  have key : φ (Q1Sum L.M (arrPoly L s) (fun n => repPoly L s x₀ n)
      (fun n => repPoly L s x₁ n) a b) = 0 := by
    rw [Q1Sum_map]
    have e1 : (fun j k => φ (arrPoly L s j k)) = fun j k => mixedArray L s j k := by
      funext j k; exact arrPoly_eval s j k
    have e2 : (fun n => φ (repPoly L s x₀ n)) =
        fun n => PowerSeries.coeff n (mixedTwistMap L s x₀) := by
      funext n; exact (repPoly_spec s x₀ n).2
    have e3 : (fun n => φ (repPoly L s x₁ n)) =
        fun n => PowerSeries.coeff n (mixedTwistMap L s x₁) := by
      funext n; exact (repPoly_spec s x₁ n).2
    rw [e1, e2, e3]
    exact h0
  have hz : Q1Sum L.M (arrPoly L s) (fun n => repPoly L s x₀ n)
      (fun n => repPoly L s x₁ n) a b = 0 := hinj (by rw [key, map_zero])
  have := congrArg ν hz
  rw [Q1Sum_map ν, map_zero] at this
  exact this

end SkewRibbonRecognition.Comparison
