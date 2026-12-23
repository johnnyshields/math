/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.UniqueEndChange
import SkewRestorationClock.Operators.UniqueEndPoles

/-!
# A color absent from every head is a `PoleExp`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`), the counts of starts of the colors of span `d`.

The block determinants `bdet e k` of a board are weighted-homogeneous (the weight of `h_n` is `n`),
so no block determinant is an associate of the inhomogeneous linear form `h_1 + 7`, and no head has
a start of this color (`start_h1_add_seven`).  `poleExp_h1_add_seven` builds a `PoleExp` with
`E.b = 1` and `E.s = h_1 + 7`.  Hence `∀ E : PoleExp, (E.b : ℕ) = 1 → HP.start E.s c = 1`
(`not_forall_start_one`) and the same with `∑ HT.start E.s x + 1 = ∑ H0.start E.s x`
(`not_forall_drop`) hold for no head.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon MvPolynomial

/-- The weight of the letter `h_n` is `n`. -/
def hWt : ℕ+ → ℕ := fun n => (n : ℕ)

theorem hh_homog (j : ℤ) : IsWeightedHomogeneous hWt (hh j) j.toNat := by
  unfold hh
  split_ifs with h
  · exact isWeightedHomogeneous_zero _ _ _
  · unfold hPos
    split_ifs with h0
    · have : IsWeightedHomogeneous hWt (X ⟨j.toNat, h0⟩ : Lambda) (hWt ⟨j.toNat, h0⟩) :=
        isWeightedHomogeneous_X ℚ hWt _
      exact this
    · have : j.toNat = 0 := by omega
      rw [this]
      exact isWeightedHomogeneous_one ℚ hWt

theorem det_homog {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι Lambda)
    (r c : ι → ℕ) (hM : ∀ i j, IsWeightedHomogeneous hWt (M i j) (r i - c j))
    (hz : ∀ i j, r i < c j → M i j = 0) :
    IsWeightedHomogeneous hWt M.det (∑ i, r i - ∑ i, c i) := by
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  by_cases h : ∀ i, c i ≤ r (σ i)
  · have hp : IsWeightedHomogeneous hWt (∏ i, M (σ i) i) (∑ i, (r (σ i) - c i)) :=
      IsWeightedHomogeneous.prod _ _ _ fun i _ => hM (σ i) i
    have hs : ∑ i, (r (σ i) - c i) = ∑ i, r i - ∑ i, c i := by
      rw [Finset.sum_tsub_distrib _ (fun i _ => h i), Equiv.sum_comp σ r]
    rw [hs] at hp
    have hmem := (mem_weightedHomogeneousSubmodule ℚ hWt _ _).2 hp
    exact (mem_weightedHomogeneousSubmodule ℚ hWt _ _).1
      (Submodule.smul_of_tower_mem _ (Equiv.Perm.sign σ) hmem)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have : ∏ i, M (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (hz _ _ hi)
    rw [this, smul_zero]
    exact isWeightedHomogeneous_zero _ _ _

theorem bdet_homog {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I) (k : ℕ) :
    ∃ N, IsWeightedHomogeneous hWt (bdet e k) N := by
  classical
  unfold bdet
  refine ⟨_, det_homog ((matΛ e).toSquareBlock (compIdx e) k)
    (fun i => ((e i.1 : Fin (m + 1)) : ℕ)) (fun i => ((i.1 : Fin (m + 1)) : ℕ)) ?_ ?_⟩
  · intro i j
    have h := hh_homog (((e i.1 : Fin (m + 1)) : ℤ) - ((j.1 : Fin (m + 1)) : ℤ))
    simp only [Matrix.toSquareBlock_def, matΛ_apply]
    have e1 : ((((e i.1 : Fin (m + 1)) : ℕ) : ℤ) - (((j.1 : Fin (m + 1)) : ℕ) : ℤ)).toNat =
        ((e i.1 : Fin (m + 1)) : ℕ) - ((j.1 : Fin (m + 1)) : ℕ) := by omega
    exact e1 ▸ h
  · intro i j hij
    simp only [Matrix.toSquareBlock_def, matΛ_apply]
    exact hh_of_neg (by omega)

theorem coeff_h1_add_seven_one :
    ((X 1 : Lambda) + C 7).coeff (Finsupp.single (1 : ℕ+) 1) = 1 := by
  have hne : ¬ ((0 : ℕ+ →₀ ℕ) = Finsupp.single 1 1) := fun h => by
    have := congrArg (fun f : ℕ+ →₀ ℕ => f 1) h
    simp at this
  simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne]

theorem coeff_h1_add_seven_zero :
    ((X 1 : Lambda) + C 7).coeff (0 : ℕ+ →₀ ℕ) = 7 := by
  have hne : ¬ (Finsupp.single (1 : ℕ+) 1 = (0 : ℕ+ →₀ ℕ)) := fun h => by
    have := congrArg (fun f : ℕ+ →₀ ℕ => f 1) h
    simp at this
  simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne]

theorem irreducible_h1_add_seven : Irreducible ((X 1 : Lambda) + C 7) := by
  apply irreducible_of_totalDegree_eq_one
  · rw [totalDegree_add_eq_left_of_totalDegree_lt (by simp [totalDegree_X, totalDegree_C])]
    simp [totalDegree_X]
  · intro x hx
    have := hx (Finsupp.single 1 1)
    rw [coeff_h1_add_seven_one] at this
    exact isUnit_of_dvd_one this

/-- No block determinant is an associate of the inhomogeneous form `h_1 + 7`. -/
theorem not_associated_h1_add_seven {m : ℕ} {C' I : Finset (Fin (m + 1))} (e : C' ≃ I) (k : ℕ) :
    ¬ Associated ((X 1 : Lambda) + C 7) (bdet e k) := by
  intro hass
  obtain ⟨N, hN⟩ := bdet_homog e k
  obtain ⟨κ, hκ, hq⟩ := assoc_const hass
  have h1 : IsWeightedHomogeneous hWt ((X 1 : Lambda) + C 7) N := by
    have e1 : (X 1 : Lambda) + C 7 = C κ⁻¹ * bdet e k := by
      rw [hq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hκ, C_1, one_mul]
    rw [e1]
    have := (isWeightedHomogeneous_C hWt (κ⁻¹)).mul hN
    simpa using this
  have a1 := h1 (d := Finsupp.single 1 1) (by rw [coeff_h1_add_seven_one]; exact one_ne_zero)
  have a0 := h1 (d := 0) (by rw [coeff_h1_add_seven_zero]; norm_num)
  simp [hWt, Finsupp.weight_apply] at a1 a0
  omega

/-- A `PoleExp` of span `1` whose color is `h_1 + 7`. -/
theorem poleExp_h1_add_seven : ∃ E : PoleExp, (E.b : ℕ) = 1 ∧ E.s = (X 1 : Lambda) + C 7 := by
  obtain ⟨ι, hι⟩ := exists_expansion_hom (F := LambdaField) (1 : ℕ+)
    (expPoint (C 1 : Lambda) (C 7))
  have lin : LinForm 1 ((X 1 : Lambda) + C 7) (C 1) (C 7) := by
    refine ⟨by simp, by simp, by simp, by simp, by simp, ?_⟩
    intro k hk
    have := MvPolynomial.vars_add_subset _ _ hk
    simp only [Finset.mem_union, vars_X, vars_C, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at this
    rw [this]
  exact ⟨⟨1, (X 1 : Lambda) + C 7, C 1, C 7, lin, irreducible_h1_add_seven, ι, hι⟩, rfl, rfl⟩

/-- No head has a start of the color `h_1 + 7`. -/
theorem start_h1_add_seven {w : ℕ} (H : HeadBoard w) (x : ℕ) :
    H.start ((X 1 : Lambda) + C 7) x = 0 := by
  have h : ¬ ColorStart H.e ((X 1 : Lambda) + C 7) x := by
    rintro ⟨k, P, hass, -⟩
    exact not_associated_h1_add_seven _ _ hass
  simp [HeadBoard.start, h]

/-- **`hPc` cannot hold for every `PoleExp` of span `1`.** -/
theorem not_forall_start_one {w : ℕ} (H : HeadBoard w) (c : ℕ) :
    ¬ ∀ E : PoleExp, (E.b : ℕ) = 1 → H.start E.s c = 1 := by
  intro h
  obtain ⟨E, hb, hs⟩ := poleExp_h1_add_seven
  have := h E hb
  rw [hs, start_h1_add_seven] at this
  exact zero_ne_one this

/-- **`hdrop` cannot hold for every `PoleExp` of span `1`.** -/
theorem not_forall_drop {w : ℕ} (HT H0 : HeadBoard w) :
    ¬ ∀ E : PoleExp, (E.b : ℕ) = 1 →
      ∑ x ∈ Finset.range (w + 1), HT.start E.s x + 1 =
        ∑ x ∈ Finset.range (w + 1), H0.start E.s x := by
  intro h
  obtain ⟨E, hb, hs⟩ := poleExp_h1_add_seven
  have := h E hb
  simp only [hs, start_h1_add_seven, Finset.sum_const_zero] at this
  omega

end SkewRestorationClock.Cell
