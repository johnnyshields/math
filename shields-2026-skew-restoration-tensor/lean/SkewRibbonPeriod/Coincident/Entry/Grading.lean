-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/Grading.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/Grading.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/Grading.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.ShiftedGradient
import SkewRibbonPeriod.Coincident.Chart.TopDegree

/-!
# The clocked derivation lowers the `g`-degree by `B`

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The operator lowers floor degree by `B`".

With the complete generator `h_j` of degree `⌊j / g⌋` (`gWeight`), the derivations `δ_{Bg}`,
`V_{Bg}` and `𝔇_{Bg}(λ)` send a `g`-homogeneous polynomial of degree `d` to a `g`-homogeneous
polynomial of degree `d - B`, since `h_j ↦ h_{j - Bg}` and `⌊(j - Bg) / g⌋ = ⌊j / g⌋ - B`
(`clockDer_isHomogeneous`).  Hence a clock equation `𝔇_{Bg}(λ) P = 0` holds for every homogeneous
component of `P` (`clockDer_component_eq_zero`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial SkewGluing

section Generic

variable {σ : Type*} {w : σ → ℤ} (D : Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ)) (B : ℤ)

theorem weight_single_add (i : σ) (k : ℕ) (s' : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.single i k + s') = k • w i + Finsupp.weight w s' := by
  rw [map_add]
  congr 1
  simp [Finsupp.weight_apply]

/-- A derivation sending each generator `X i` to a weighted homogeneous polynomial of degree
`w i - B` sends weighted homogeneous polynomials of degree `d` to degree `d - B`. -/
theorem derivation_isWeightedHomogeneous
    (hD : ∀ i, IsWeightedHomogeneous w (D (X i)) (w i - B)) {P : MvPolynomial σ ℚ} {d : ℤ}
    (hP : IsWeightedHomogeneous w P d) : IsWeightedHomogeneous w (D P) (d - B) := by
  have mono : ∀ (s : σ →₀ ℕ) (c : ℚ),
      IsWeightedHomogeneous w (D (monomial s c)) (Finsupp.weight w s - B) := by
    intro s c
    induction s using Finsupp.induction with
    | zero =>
      have : (monomial (0 : σ →₀ ℕ) c : MvPolynomial σ ℚ) = c • (1 : MvPolynomial σ ℚ) := by
        rw [monomial_zero', ← C_eq_smul_one]
      rw [this, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero]
      exact isWeightedHomogeneous_zero _ _ _
    | single_add i k s' hi hk ih =>
      have e : monomial (Finsupp.single i k + s') c = X i ^ k * monomial s' c := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      rw [e, Derivation.leibniz, Derivation.leibniz_pow, weight_single_add]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hX := isWeightedHomogeneous_X ℚ w i
      have hm : IsWeightedHomogeneous w (monomial s' c) (Finsupp.weight w s') :=
        isWeightedHomogeneous_monomial _ _ _ rfl
      refine IsWeightedHomogeneous.add ?_ ?_
      · have := (hX.pow (k' + 1)).mul ih
        simp only [smul_eq_mul]
        convert this using 1
        abel
      · have hc : IsWeightedHomogeneous w (((k' + 1 : ℕ)) : MvPolynomial σ ℚ) 0 := by
          rw [← map_natCast (C : ℚ →+* MvPolynomial σ ℚ)]
          exact isWeightedHomogeneous_C _ _
        have := hm.mul (hc.mul ((hX.pow k').mul (hD i)))
        simp only [smul_eq_mul, nsmul_eq_mul]
        convert this using 1
        · simp
        · push_cast
          simp only [nsmul_eq_mul]
          ring
  rw [MvPolynomial.as_sum P, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  have hs' : Finsupp.weight w s = d := hP (mem_support_iff.mp hs)
  rw [← hs']
  exact mono s _

/-- The weighted homogeneous component of a derivative: `comp_{d - B} (D P) = D (comp_d P)`. -/
theorem component_derivation
    (hD : ∀ i, IsWeightedHomogeneous w (D (X i)) (w i - B)) (P : MvPolynomial σ ℚ) (d : ℤ) :
    weightedHomogeneousComponent w (d - B) (D P) = D (weightedHomogeneousComponent w d P) := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  conv_rhs => rw [MvPolynomial.as_sum P]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hm : IsWeightedHomogeneous w (monomial s (P.coeff s)) (Finsupp.weight w s) :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  have hDm := derivation_isWeightedHomogeneous D B hD hm
  by_cases hs : Finsupp.weight w s = d
  · subst hs
    rw [weightedHomogeneousComponent_of_mem (by exact hDm) , if_pos rfl,
      weightedHomogeneousComponent_of_mem (by exact hm), if_pos rfl]
  · have h1 : weightedHomogeneousComponent w d (monomial s (P.coeff s)) = 0 := by
      rw [weightedHomogeneousComponent_of_mem (by exact hm), if_neg (Ne.symm hs)]
    have h2 : weightedHomogeneousComponent w (d - B) (D (monomial s (P.coeff s))) = 0 := by
      rw [weightedHomogeneousComponent_of_mem (by exact hDm), if_neg]
      intro h; apply hs; linarith
    rw [h1, h2, map_zero]

end Generic

section Clock

variable {g : ℕ}

theorem hh_isWeightedHomogeneous (n : ℤ) :
    IsWeightedHomogeneous (gWeight g) (hh n) (n / g) := by
  rcases lt_trichotomy n 0 with h | h | h
  · rw [hh_of_neg h]; exact isWeightedHomogeneous_zero _ _ _
  · subst h
    rw [hh_zero]
    simpa using isWeightedHomogeneous_one ℚ (gWeight g)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ+, ((k : ℕ) : ℤ) = n := ⟨⟨n.toNat, by omega⟩, by simp; omega⟩
    rw [hh_pnat]
    exact isWeightedHomogeneous_X ℚ (gWeight g) k

/-- The clocked derivation sends the generator `h_j` to a polynomial of `g`-degree `⌊j/g⌋ - B`. -/
theorem clockDer_X_isHomogeneous (hg : 0 < g) (B : ℕ) (lam : ℚ) (j : ℕ+) :
    IsWeightedHomogeneous (gWeight g) (Response.clockDer (B * g) lam (X j))
      (gWeight g j - B) := by
  have hdeg : (((j : ℕ) : ℤ) - ((B * g : ℕ) : ℤ)) / g = gWeight g j - B := by
    have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
    unfold gWeight
    push_cast
    rw [sub_eq_add_neg, ← neg_mul, Int.add_mul_ediv_right _ _ hg']
    ring
  have h1 := hh_isWeightedHomogeneous (g := g) (((j : ℕ) : ℤ) - ((B * g : ℕ) : ℤ))
  rw [hdeg] at h1
  have hc : IsWeightedHomogeneous (gWeight g)
      (C ((((((j : ℕ) : ℤ) - ((B * g : ℕ) : ℤ) : ℤ) : ℚ)) - lam) : MvPolynomial ℕ+ ℚ) 0 :=
    isWeightedHomogeneous_C _ _
  have := hc.mul h1
  simp only [Response.clockDer, Response.weightDer, Response.hallDer, Derivation.sub_apply,
    Derivation.smul_apply, mkDerivation_X]
  have e : ((((((j : ℕ) : ℤ) - ((B * g : ℕ) : ℤ) : ℤ)) : MvPolynomial ℕ+ ℚ) *
      hh (((j : ℕ) : ℤ) - ((B * g : ℕ) : ℤ)) -
      lam • hh (((j : ℕ) : ℤ) - ((B * g : ℕ) : ℤ))) =
      C ((((((j : ℕ) : ℤ) - ((B * g : ℕ) : ℤ) : ℤ) : ℚ)) - lam) *
        hh (((j : ℕ) : ℤ) - ((B * g : ℕ) : ℤ)) := by
    simp [sub_mul, smul_eq_C_mul]
  rw [e]
  simpa using this

theorem hallDer_X_isHomogeneous (hg : 0 < g) (B : ℕ) (j : ℕ+) :
    IsWeightedHomogeneous (gWeight g) (Response.hallDer (B * g) (X j)) (gWeight g j - B) := by
  have hdeg : (((j : ℕ) : ℤ) - ((B * g : ℕ) : ℤ)) / g = gWeight g j - B := by
    have hg' : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
    unfold gWeight
    push_cast
    rw [sub_eq_add_neg, ← neg_mul, Int.add_mul_ediv_right _ _ hg']
    ring
  have h1 := hh_isWeightedHomogeneous (g := g) (((j : ℕ) : ℤ) - ((B * g : ℕ) : ℤ))
  rw [hdeg] at h1
  simpa only [Response.hallDer, mkDerivation_X] using h1

/-- **The clocked derivation lowers the `g`-degree by `B`.** -/
theorem clockDer_isHomogeneous (hg : 0 < g) (B : ℕ) (lam : ℚ) {P : Lambda} {d : ℤ}
    (hP : IsWeightedHomogeneous (gWeight g) P d) :
    IsWeightedHomogeneous (gWeight g) (Response.clockDer (B * g) lam P) (d - B) :=
  derivation_isWeightedHomogeneous _ _ (clockDer_X_isHomogeneous hg B lam) hP

/-- **The Hall derivation lowers the `g`-degree by `B`.** -/
theorem hallDer_isHomogeneous (hg : 0 < g) (B : ℕ) {P : Lambda} {d : ℤ}
    (hP : IsWeightedHomogeneous (gWeight g) P d) :
    IsWeightedHomogeneous (gWeight g) (Response.hallDer (B * g) P) (d - B) :=
  derivation_isWeightedHomogeneous _ _ (hallDer_X_isHomogeneous hg B) hP

/-- A clock equation holds on every `g`-homogeneous component. -/
theorem clockDer_component_eq_zero (hg : 0 < g) (B : ℕ) (lam : ℚ) {P : Lambda}
    (h : Response.clockDer (B * g) lam P = 0) (d : ℤ) :
    Response.clockDer (B * g) lam (weightedHomogeneousComponent (gWeight g) d P) = 0 := by
  rw [← component_derivation _ _ (clockDer_X_isHomogeneous hg B lam) P d, h, map_zero]

/-- The Hall equation holds on every `g`-homogeneous component. -/
theorem hallDer_component_eq_zero (hg : 0 < g) (B : ℕ) {P : Lambda}
    (h : Response.hallDer (B * g) P = 0) (d : ℤ) :
    Response.hallDer (B * g) (weightedHomogeneousComponent (gWeight g) d P) = 0 := by
  rw [← component_derivation _ _ (hallDer_X_isHomogeneous hg B) P d, h, map_zero]

end Clock

end SkewRibbonPeriod
