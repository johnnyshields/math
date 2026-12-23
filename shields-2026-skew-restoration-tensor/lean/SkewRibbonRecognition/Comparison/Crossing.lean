-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/Crossing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/Crossing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/Crossing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.WaveSeparation
import SkewRibbonRecognition.Endpoints.FirstGradeStatement

/-!
# The keyed currents regrouped by distance

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:finite-block`, the live crossing and the passage to the
one- and two-wave currents).

A pulse of cutoff `a` at the outside input `i` meets the keyed entry `(j, k)` of the effective
current exactly for `k ≥ a`, with response `F_{j-k+a,i}`, so its contribution to
`∑_{j,k} Δ𝒜(j,k) (W K_Q U)_{j,k}` is `-∑_{j,k} Δ𝒜(j,k) [k ≥ a] F_{j-k+a,i}`.  Grouping the keyed
array by the distance `D = j - k` turns this into `∑_D C_{a,D} F_{D+a,i}` with the prefix sums
`C_{a,D} = -∑_{j-k=D, k≥a} Δ𝒜(j,k)` of `ph:first-grade`.

* `keyedPrefix`: the prefix sum `C_{a,D}` of a keyed array on the box `[0, M]²`.
* `keyed_crossing_regroup`: `∑_{j,k} Δ𝒜(j,k) [k ≥ a] f(j - k) = -∑_D C_{a,D} f(D)`.
* `keyedPrefix_gradeDiff`, `gradeDiff_support`: on the grade-`μ` adjugate difference of
  `ph:first-grade` the keyed prefix sums are its `prefixSum`, and the array vanishes at negative
  rows and at columns beyond the span.
* `finite_block_of_keyed`: `ph:killing` from the keyed one- and two-wave crossings, through the
  regrouping and `finite_block_of_currents`.

The live crossing itself, that a pulse of cutoff `a` changes the keyed entry `(j, k)` of the
effective current by `-[k ≥ a] F_{j-k+a,i}` on the actual chart, is the input `hone`, `htwo` of
`finite_block_of_keyed` and is not derived here.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open MvPolynomial

section Regroup

variable {R : Type*} [CommRing R]

/-- The prefix sum `C_{a,D} = -∑_{j-k=D, a≤k} Δ𝒜(j,k)` of a keyed array on the box `[0, M]²`. -/
def keyedPrefix (A : ℤ → ℤ → R) (M a D : ℤ) : R :=
  -∑ k ∈ Finset.Icc (max a 0) (M - D), A (k + D) k

/-- The distances of the box. -/
def boxDist (M : ℤ) : Finset ℤ := Finset.Icc (-M) M

/-- **Regrouping the keyed crossing by distance.**  For a keyed array vanishing at negative rows
and at columns beyond `M`, `∑_{j,k} Δ𝒜(j,k) [a ≤ k] f(j - k) = -∑_D C_{a,D} f(D)`. -/
theorem keyed_crossing_regroup (A : ℤ → ℤ → R) (M a : ℤ) (hA0 : ∀ j k, j < 0 → A j k = 0)
    (hAM : ∀ j k, M < k → A j k = 0) (f : ℤ → R) :
    ∑ j ∈ Finset.Icc 0 M, ∑ k ∈ Finset.Icc 0 M, A j k * (if a ≤ k then f (j - k) else 0)
      = -∑ D ∈ boxDist M, keyedPrefix A M a D * f D := by
  simp only [keyedPrefix, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ hp hne
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    have ha : a ≤ k := by by_contra h; simp [h] at hne
    simp only [Finset.mem_sigma, Finset.mem_Icc, boxDist]
    omega
  · rintro ⟨j, k⟩ - - ⟨j', k'⟩ - - he
    simp only [Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨h1, h2⟩ := he
    subst h2
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨D, k⟩ hp hne
    simp only [Finset.mem_sigma, Finset.mem_Icc, boxDist] at hp
    dsimp only at hp hne ⊢
    have hj : 0 ≤ k + D := by
      by_contra h; exact hne (by rw [hA0 _ _ (by omega), zero_mul])
    have hk : k ≤ M := by
      by_contra h; exact hne (by rw [hAM _ _ (by omega), zero_mul])
    refine ⟨⟨k + D, k⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc]; omega
    · dsimp only
      rw [ite_eq_left (by omega), show k + D - k = D by ring]; exact hne
    · simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; ring
  · rintro ⟨j, k⟩ hp hne
    have ha : a ≤ k := by by_contra h; simp [h] at hne
    simp only [ite_eq_left ha, show k + (j - k) = j by ring]

theorem keyedPrefix_map {S : Type*} [CommRing S] (φ : R →+* S) (A : ℤ → ℤ → R) (M a D : ℤ) :
    φ (keyedPrefix A M a D) = keyedPrefix (fun j k => φ (A j k)) M a D := by
  simp [keyedPrefix, map_neg, map_sum]

end Regroup

section FirstGrade

open Endpoints SkewGluing

/-- The keyed prefix sums of the grade-`μ` adjugate difference are the prefix sums of
`ph:first-grade` at every cutoff `a ≥ 0`. -/
theorem keyedPrefix_gradeDiff {n n' : ℕ} (μ : ℕ) (V : Profile n) (V' : Profile n') (M a D : ℤ)
    (ha : 0 ≤ a) : keyedPrefix (gradeDiff μ V V') M a D = prefixSum μ V V' M a D := by
  simp [keyedPrefix, prefixSum, max_eq_left ha]

theorem absAdj_of_neg_row {n : ℕ} (P : Profile n) {j : ℤ} (hj : j < 0) (k : ℤ) :
    absAdj P j k = 0 := by
  unfold absAdj
  rw [dite_eq_right_iff.mpr]
  rintro ⟨i, hi⟩
  have := P.xi_pos i
  omega

theorem absAdj_of_big_col {n : ℕ} (P : Profile n) {k : ℤ} (hk : P.xi 0 < k) (j : ℤ) :
    absAdj P j k = 0 := by
  unfold absAdj
  split_ifs with hx hy
  · exfalso
    obtain ⟨l, hl⟩ := hy
    have h1 := P.xi_sub_zeta l
    have h2 := P.r_pos l
    have h3 : P.xi l ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le l)
    omega
  · rfl
  · rfl

/-- The grade-`μ` adjugate difference of two profiles of span `M` vanishes at negative rows and
at columns beyond `M`, as `finite_block_of_keyed` requires. -/
theorem gradeDiff_support {n n' : ℕ} (μ : ℕ) (V : Profile n) (V' : Profile n') (M : ℤ)
    (hV : V.xi 0 = M) (hV' : V'.xi 0 = M) :
    (∀ j k, j < 0 → gradeDiff μ V V' j k = 0) ∧ (∀ j k, M < k → gradeDiff μ V V' j k = 0) := by
  refine ⟨fun j k hj => ?_, fun j k hk => ?_⟩
  · simp [gradeDiff, gradeAdj, absAdj_of_neg_row _ hj]
  · simp [gradeDiff, gradeAdj, absAdj_of_big_col V (hV ▸ hk), absAdj_of_big_col V' (hV' ▸ hk)]

end FirstGrade

variable {σ L K W : Type*} [Field L] [CommRing K] [Algebra L K] [AddCommMonoid W]

/-- The prefix sums of a keyed array whose entry `(j, k)` is weighted homogeneous of weight
`e (j - k)` are weighted homogeneous of weight `e D`. -/
theorem keyedPrefix_isWeightedHomogeneous (w : σ → W) (e : ℤ → W)
    (A : ℤ → ℤ → MvPolynomial σ L) (hA : ∀ j k, IsWeightedHomogeneous w (A j k) (e (j - k)))
    (M a D : ℤ) : IsWeightedHomogeneous w (keyedPrefix A M a D) (e D) := by
  unfold keyedPrefix
  refine (IsWeightedHomogeneous.sum _ _ _ fun k _ => ?_).neg
  have := hA (k + D) k
  rwa [show k + D - k = D by ring] at this

/-- **`ph:killing` from the keyed crossings.**  The keyed coarse array `Δ𝒜(j,k)` is the
evaluation at coarse letters, algebraically independent over the fine field `L`, of coarse
polynomials weighted homogeneous of weight `e (j - k)`, with `e` injective on the distances; it
vanishes at negative rows and at columns beyond `N`.  At the distance `d` of `ph:first-grade`, the
one-wave crossing at cutoff `a_0 = N - d` and the two-wave crossings, each summed over the keyed
array, give `ph:killing`. -/
theorem finite_block_of_keyed [IsDomain K] [Algebra ℚ L] {ιo : Type*} [Fintype ιo]
    [DecidableEq ιo] (der : ιo → Derivation ℚ L L) (xo : ιo → L)
    (hx : ∀ i j, der i (xo j) = if i = j then 1 else 0)
    (hcomm : ∀ i j f, der i (der j f) = der j (der i f))
    {x : σ → K} (hind : AlgebraicIndependent L x) (w : σ → W) (e : ℤ → W) (N : ℤ)
    (he : Set.InjOn e (boxDist N)) (A : ℤ → ℤ → MvPolynomial σ L)
    (hA : ∀ j k, IsWeightedHomogeneous w (A j k) (e (j - k)))
    (hA0 : ∀ j k, j < 0 → A j k = 0) (hAN : ∀ j k, N < k → A j k = 0)
    (d : ℤ) (hdT : d ∈ boxDist N) (hd : N - d ≤ d) (ha₀ : 1 ≤ N - d)
    (hC1 : keyedPrefix A N 1 d = keyedPrefix A N (N - d) d)
    (hC0 : aeval x (keyedPrefix A N (N - d) d) ≠ 0)
    (hCvan : ∀ a, N - d < a → keyedPrefix A N a d = 0) (F : ℤ → ιo → L)
    (hone : ∀ i, ∑ j ∈ Finset.Icc 0 N, ∑ k ∈ Finset.Icc 0 N, aeval x (A j k) *
      (if N - d ≤ k then algebraMap L K (F (j - k + (N - d)) i) else 0) = 0)
    (htwo : ∀ a b, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N → ∀ i i',
      ∑ j ∈ Finset.Icc 0 N, ∑ k ∈ Finset.Icc 0 N, aeval x (A j k) *
        ((if a ≤ k then algebraMap L K (der i' (F (j - k + a + b - N) i)) else 0)
          + (if b ≤ k then algebraMap L K (der i (F (j - k + a + b - N) i')) else 0)) = 0) :
    (∀ i, F N i = 0) ∧ (∀ n, 2 ≤ n → n < N → ∀ i j, der j (F n i) = 0) ∧
      (∀ i j, der j (F 1 i) = -der i (F 1 j)) ∧ (∀ i j k, der k (der j (F 1 i)) = 0) ∧
      (∀ i k, der k (F 1 i - ∑ j, der j (F 1 i) * xo j) = 0) ∧
      ∀ i, F 1 i = ∑ j, der j (F 1 i) * xo j + (F 1 i - ∑ j, der j (F 1 i) * xo j) := by
  classical
  have hA0' : ∀ j k, j < 0 → aeval x (A j k) = 0 := fun j k h => by rw [hA0 j k h, map_zero]
  have hAN' : ∀ j k, N < k → aeval x (A j k) = 0 := fun j k h => by rw [hAN j k h, map_zero]
  have hpre : ∀ a D, aeval x (keyedPrefix A N a D)
      = keyedPrefix (fun j k => aeval x (A j k)) N a D := fun a D =>
    keyedPrefix_map (aeval x).toRingHom A N a D
  refine finite_block_of_currents der xo hx hcomm hind w (boxDist N) e he (keyedPrefix A N)
    (fun a D _ => keyedPrefix_isWeightedHomogeneous w e A hA N a D) N d hdT hd ha₀ hC1 hC0 hCvan F
    (fun i => ?_) (fun a b h1 h2 h3 h4 i i' => ?_)
  · have h := keyed_crossing_regroup (fun j k => aeval x (A j k)) N (N - d) hA0' hAN'
      (fun D => algebraMap L K (F (D + (N - d)) i))
    simp only [hone i] at h
    simp only [hpre]
    exact neg_eq_zero.mp h.symm
  · have h1' := keyed_crossing_regroup (fun j k => aeval x (A j k)) N a hA0' hAN'
      (fun D => algebraMap L K (der i' (F (D + a + b - N) i)))
    have h2' := keyed_crossing_regroup (fun j k => aeval x (A j k)) N b hA0' hAN'
      (fun D => algebraMap L K (der i (F (D + a + b - N) i')))
    have h := htwo a b h1 h2 h3 h4 i i'
    simp only [mul_add, Finset.sum_add_distrib] at h
    rw [h1', h2', ← neg_add, neg_eq_zero, ← Finset.sum_add_distrib] at h
    simp only [hpre]
    exact h

end SkewRibbonRecognition.Comparison
