-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingGradient2Dup.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingGradient2Dup.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingGradient2Dup.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingGradientJ
import SkewRibbonRecognition.Comparison.LandingBaselineEval
import SkewRibbonRecognition.Endpoints.FirstGradeDiagonals

/-!
# Duplicate determinants of the coherent adjugate difference

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the full column-zero and
top-row Laplace expansions behind `J_1 = J_M = 0` and `ph:ordinary-baseline`.

For a profile `P` of span `M` (`P.xi 0 = M`), in the coherent letters `R_0 = ρ`, `R_ℓ = ε x_ℓ`:

* `sum_absAdj_col`: `∑_{j = 1}^{M} 𝒜_P(j, k) R_j = [k = 0] det`, the replacement of the column of
  `ζ = k` by the column of `ζ = 0`, which is a duplicate unless `k = 0`;
* `sum_absAdj_row`: `∑_{k = 0}^{M - 1} 𝒜_P(j, k) R_{M - k} = [j = M] det`, the replacement of the
  row of `ξ = j` by the top row, which is a duplicate unless `j = M`.

For two coequal profiles the determinants agree, so the difference of the adjugates satisfies both
duplicate relations with zero right side: `hcol_of_coequal`, `hrow_of_coequal`, in the form consumed
by `jacobi_sum_of_orientations` once evaluated at the returned coordinates.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing SkewRibbonRecognition.Endpoints Matrix Finset

section Duplicates

variable {n : ℕ}

/-- The column-zero Laplace expansion: the adjugate entries of the column with flag `k`, summed
against the first column of the coherent matrix, are `det` at `k = 0` and zero elsewhere. -/
theorem sum_absAdj_col (P : Profile n) (M : ℕ) (hM : ∀ i, P.xi i ≤ M) (k : ℤ) :
    ∑ j ∈ Finset.Icc 1 M, absAdj P (j : ℤ) k * coherentLetter (j : ℤ) =
      if k = 0 then (coherentMatrix P).det else 0 := by
  classical
  have hsub : (Finset.univ.image fun i => (P.xi i).toNat) ⊆ Finset.Icc 1 M := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    have h1 := P.xi_pos i
    have h2 := hM i
    rw [Finset.mem_Icc]
    omega
  have hinj : Function.Injective fun i : Fin (n + 1) => (P.xi i).toNat := fun a b h => by
    have h1 := P.xi_pos a
    have h2 := P.xi_pos b
    exact P.xi_strictAnti.injective (by simp only at h; omega)
  rw [← Finset.sum_subset hsub, Finset.sum_image fun a _ b _ h => hinj h]
  · by_cases hk : ∃ c, P.zeta c = k
    · obtain ⟨c, rfl⟩ := hk
      have e : ∀ i, absAdj P (((P.xi i).toNat : ℕ) : ℤ) (P.zeta c) *
          coherentLetter (((P.xi i).toNat : ℕ) : ℤ) =
          adjugate (coherentMatrix P) c i * coherentMatrix P i (Fin.last n) := by
        intro i
        have hp := P.xi_pos i
        have e1 : (((P.xi i).toNat : ℕ) : ℤ) = P.xi i := by omega
        rw [e1, absAdj_flags]
        simp only [coherentMatrix, Matrix.of_apply, P.zeta_last, sub_zero]
      rw [Finset.sum_congr rfl fun i _ => e i]
      have h2 : ∑ i, adjugate (coherentMatrix P) c i * coherentMatrix P i (Fin.last n) =
          (adjugate (coherentMatrix P) * coherentMatrix P) c (Fin.last n) := by
        simp [Matrix.mul_apply]
      rw [h2, Matrix.adjugate_mul]
      by_cases hc : c = Fin.last n
      · subst hc
        simp [P.zeta_last]
      · have : P.zeta c ≠ 0 := fun h => hc (P.zeta_strictAnti.injective (h.trans P.zeta_last.symm))
        simp [this, hc, Matrix.smul_apply]
    · have h0 : ¬ k = 0 := fun h => hk ⟨Fin.last n, by rw [P.zeta_last, h]⟩
      simp only [h0, ite_false]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [absAdj_eq_zero_of_col P _ (fun c hc => hk ⟨c, hc⟩), zero_mul]
  · intro j _ hj
    have : ∀ i, P.xi i ≠ (j : ℤ) := fun i hi =>
      hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by omega⟩)
    rw [absAdj_eq_zero_of_row P this, zero_mul]

/-- The top-row Laplace expansion: the adjugate entries of the row with flag `j`, summed against the
top row `R_{M - ζ}` of the coherent matrix, are `det` at `j = M` and zero elsewhere. -/
theorem sum_absAdj_row (P : Profile n) (M : ℕ) (hM : P.xi 0 = M) (j : ℤ) :
    ∑ k ∈ Finset.range M, absAdj P j (k : ℤ) * coherentLetter ((M : ℤ) - k) =
      if j = M then (coherentMatrix P).det else 0 := by
  classical
  have hz : ∀ c, 0 ≤ P.zeta c ∧ P.zeta c < M := fun c => by
    have h1 := P.zeta_nonneg c
    have h2 := P.xi_strictAnti.antitone (Fin.zero_le c)
    have h3 := P.xi_sub_zeta c
    have h4 := P.r_pos c
    constructor
    · exact h1
    · have : (0 : ℤ) < P.r c := by exact_mod_cast h4
      omega
  have hsub : (Finset.univ.image fun c => (P.zeta c).toNat) ⊆ Finset.range M := by
    intro k hk
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hk
    have := hz c
    rw [Finset.mem_range]
    omega
  have hinj : Function.Injective fun c : Fin (n + 1) => (P.zeta c).toNat := fun a b h => by
    have h1 := hz a
    have h2 := hz b
    exact P.zeta_strictAnti.injective (by simp only at h; omega)
  rw [← Finset.sum_subset hsub, Finset.sum_image fun a _ b _ h => hinj h]
  · by_cases hj : ∃ r, P.xi r = j
    · obtain ⟨r, rfl⟩ := hj
      have e : ∀ c, absAdj P (P.xi r) (((P.zeta c).toNat : ℕ) : ℤ) *
          coherentLetter ((M : ℤ) - (((P.zeta c).toNat : ℕ) : ℤ)) =
          coherentMatrix P 0 c * adjugate (coherentMatrix P) c r := by
        intro c
        have hp := hz c
        have e1 : (((P.zeta c).toNat : ℕ) : ℤ) = P.zeta c := by omega
        rw [e1, absAdj_flags, mul_comm]
        simp only [coherentMatrix, Matrix.of_apply, ← hM]
      rw [Finset.sum_congr rfl fun c _ => e c]
      have h2 : ∑ c, coherentMatrix P 0 c * adjugate (coherentMatrix P) c r =
          (coherentMatrix P * adjugate (coherentMatrix P)) 0 r := by
        simp [Matrix.mul_apply]
      rw [h2, Matrix.mul_adjugate]
      by_cases hr : r = 0
      · subst hr
        simp [hM]
      · have : P.xi r ≠ M := fun h => hr (P.xi_strictAnti.injective (h.trans hM.symm))
        simp [this, Ne.symm hr, Matrix.smul_apply]
    · have h0 : ¬ j = M := fun h => hj ⟨0, by rw [hM, h]⟩
      simp only [h0, ite_false]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [absAdj_eq_zero_of_row P (fun r hr => hj ⟨r, hr⟩), zero_mul]
  · intro k _ hk
    have : ∀ c, P.zeta c ≠ (k : ℤ) := fun c hc =>
      hk (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, by omega⟩)
    rw [absAdj_eq_zero_of_col P _ this, zero_mul]

end Duplicates

section Coequal

variable {n n' : ℕ}

/-- Coequal profiles of the same span have equal coherent determinants. -/
theorem det_coherent_eq' {V : Profile n} {V' : Profile n'} (h : V.schur = V'.schur) :
    (coherentMatrix V).det = (coherentMatrix V').det := by
  rw [det_coherentMatrix, det_coherentMatrix, cohSchur_eq_of_profile h]

/-- The column duplicate relation of the difference of the coherent adjugates of two coequal
profiles of span `M`, evaluated by any ring homomorphism. -/
theorem hcol_of_coequal {F : Type*} [CommRing F] (ev : GradedRing →+* F) (V : Profile n)
    (V' : Profile n') (M : ℕ) (hM : ∀ i, V.xi i ≤ M)
    (hM' : ∀ i, V'.xi i ≤ M) (k₀ : ℕ) (hk : k₀ ≠ 0) :
    ∑ j ∈ Finset.Icc 1 M, ev (absAdj V (j : ℤ) k₀ - absAdj V' (j : ℤ) k₀) *
      ev (coherentLetter (j : ℤ)) = 0 := by
  have h1 := sum_absAdj_col V M hM (k₀ : ℤ)
  have h2 := sum_absAdj_col V' M hM' (k₀ : ℤ)
  simp only [show ¬ ((k₀ : ℤ) = 0) by exact_mod_cast hk, ite_false] at h1 h2
  have : ∑ j ∈ Finset.Icc 1 M, (absAdj V (j : ℤ) k₀ - absAdj V' (j : ℤ) k₀) *
      coherentLetter (j : ℤ) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]
  have := congrArg ev this
  simpa [map_sum, map_mul, map_sub] using this

/-- The column duplicate relation at the column `k = 0`, where the two determinants cancel. -/
theorem hcol_zero_of_coequal {F : Type*} [CommRing F] (ev : GradedRing →+* F) (V : Profile n)
    (V' : Profile n') (h : V.schur = V'.schur) (M : ℕ) (hM : ∀ i, V.xi i ≤ M)
    (hM' : ∀ i, V'.xi i ≤ M) :
    ∑ j ∈ Finset.Icc 1 M,
      ev (absAdj V (j : ℤ) ((0 : ℕ) : ℤ) - absAdj V' (j : ℤ) ((0 : ℕ) : ℤ)) *
        ev (coherentLetter (j : ℤ)) = 0 := by
  have h1 := sum_absAdj_col V M hM ((0 : ℕ) : ℤ)
  have h2 := sum_absAdj_col V' M hM' ((0 : ℕ) : ℤ)
  simp only [Nat.cast_zero, ↓reduceIte] at h1 h2
  have : ∑ j ∈ Finset.Icc 1 M,
      (absAdj V (j : ℤ) ((0 : ℕ) : ℤ) - absAdj V' (j : ℤ) ((0 : ℕ) : ℤ)) *
        coherentLetter (j : ℤ) = 0 := by
    simp only [Nat.cast_zero, sub_mul, Finset.sum_sub_distrib, h1, h2, det_coherent_eq' h, sub_self]
  have := congrArg ev this
  simpa [map_sum, map_mul, map_sub] using this

/-- The row duplicate relation of the difference of the coherent adjugates of two coequal profiles
of span `M`, evaluated by any ring homomorphism. -/
theorem hrow_of_coequal {F : Type*} [CommRing F] (ev : GradedRing →+* F) (V : Profile n)
    (V' : Profile n') (h : V.schur = V'.schur) (M : ℕ) (hM : V.xi 0 = M) (hM' : V'.xi 0 = M)
    (j : ℤ) :
    ∑ k ∈ Finset.range M, ev (absAdj V j (k : ℤ) - absAdj V' j (k : ℤ)) *
      ev (coherentLetter ((M : ℤ) - k)) = 0 := by
  have h1 := sum_absAdj_row V M hM j
  have h2 := sum_absAdj_row V' M hM' j
  have : ∑ k ∈ Finset.range M, (absAdj V j (k : ℤ) - absAdj V' j (k : ℤ)) *
      coherentLetter ((M : ℤ) - k) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, h1, h2, det_coherent_eq' h, sub_self]
  have := congrArg ev this
  simpa [map_sum, map_mul, map_sub] using this

/-- Both duplicate relations at once, in the form consumed by `jacobi_sum_of_orientations`: the
difference array `a j k = ev (𝒜_V(j, k) - 𝒜_V'(j, k))` read against `R_ℓ = ev x_ℓ`
(`R_ℓ = 0` for `ℓ < 1`).  The two profiles are coequal of span `M`. -/
theorem dup_relations_of_coequal {F : Type*} [CommRing F] (ev : GradedRing →+* F) (V : Profile n)
    (V' : Profile n') (h : V.schur = V'.schur) (M : ℕ) (hM : V.xi 0 = M) (hM' : V'.xi 0 = M)
    (R : ℕ → F) (hR : ∀ ℓ : ℕ, 1 ≤ ℓ → ev (coherentLetter (ℓ : ℤ)) = R ℓ) :
    (∀ k₀ < M, ∑ j ∈ Finset.Icc 1 M,
      ev (absAdj V (j : ℤ) k₀ - absAdj V' (j : ℤ) k₀) *
        (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) j = 0) ∧
    (∀ j₀ ∈ Finset.Icc 1 M, ∑ k ∈ Finset.range M,
      ev (absAdj V (j₀ : ℤ) k - absAdj V' (j₀ : ℤ) k) *
        (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) ((M : ℤ) - k) = 0) := by
  have hxi : ∀ i, V.xi i ≤ M := fun i => hM ▸ V.xi_strictAnti.antitone (Fin.zero_le i)
  have hxi' : ∀ i, V'.xi i ≤ M := fun i => hM' ▸ V'.xi_strictAnti.antitone (Fin.zero_le i)
  refine ⟨fun k₀ _ => ?_, fun j₀ _ => ?_⟩
  · by_cases hk : k₀ = 0
    · subst hk
      rw [← hcol_zero_of_coequal ev V V' h M hxi hxi']
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      simp only [Nat.cast_zero, show (1 : ℤ) ≤ (j : ℤ) by exact_mod_cast hj1, ite_true,
        Int.toNat_natCast, ← hR j hj1]
    · rw [← hcol_of_coequal ev V V' M hxi hxi' k₀ hk]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      simp only [show (1 : ℤ) ≤ (j : ℤ) by exact_mod_cast hj1, ite_true,
        Int.toNat_natCast, ← hR j hj1]
  · rw [← hrow_of_coequal ev V V' h M hM hM' j₀]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have h1 : (1 : ℤ) ≤ (M : ℤ) - k := by omega
    have h2 : (((M : ℤ) - k).toNat : ℕ) = M - k := by omega
    have e : ev (coherentLetter ((M : ℤ) - k)) = R (M - k) := by
      have := hR (M - k) (by omega)
      rw [show (((M - k : ℕ)) : ℤ) = (M : ℤ) - k by omega] at this
      exact this
    simp only [h1, ite_true, h2, e]

end Coequal

end SkewRibbonRecognition.Comparison
