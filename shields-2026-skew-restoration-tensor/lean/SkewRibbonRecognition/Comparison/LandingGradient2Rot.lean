-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingGradient2Rot.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingGradient2Rot.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingGradient2Rot.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingGradient2Dup

/-!
# The half-turn of the coarse adjugate array

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, equation
`ph:ordinary-baseline` ("after summing the two coarse orientations").

The coherent matrix of the half-turn profile `P*` is the transpose of the coherent matrix of `P`
with both index lists reversed, so its absolute adjugate is the half-turn of the array of `P`
(`absAdj_rotate`): `𝒜_{P*}(j, k) = 𝒜_P(M - k, M - j)` with `M = ξ_0`.  Reading the baseline sum of
the half-turn landing in the original indices is the second orientation sum
(`orientationSum_rotate_reindex`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing SkewRibbonRecognition.Endpoints Matrix Finset

section Rotate

variable {n : ℕ}

theorem coherentMatrix_rotate (P : Profile n) :
    coherentMatrix P.rotate = ((coherentMatrix P).transpose).submatrix Fin.rev Fin.rev := by
  ext i j
  simp only [coherentMatrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    P.xi_rotate, P.zeta_rotate]
  congr 1
  ring

/-- The absolute adjugate of the half-turn profile is the half-turn of the array. -/
theorem absAdj_rotate (P : Profile n) (j k : ℤ) :
    absAdj P.rotate j k = absAdj P (P.xi 0 - k) (P.xi 0 - j) := by
  classical
  have hx : (∃ i, P.rotate.xi i = j) ↔ ∃ l, P.zeta l = P.xi 0 - j := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.rev, by rw [P.xi_rotate] at hi; omega⟩
    · rintro ⟨l, hl⟩
      exact ⟨l.rev, by rw [P.xi_rotate, Fin.rev_rev]; omega⟩
  have hy : (∃ l, P.rotate.zeta l = k) ↔ ∃ i, P.xi i = P.xi 0 - k := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.rev, by rw [P.zeta_rotate] at hi; omega⟩
    · rintro ⟨l, hl⟩
      exact ⟨l.rev, by rw [P.zeta_rotate, Fin.rev_rev]; omega⟩
  by_cases hb : (∃ i, P.rotate.xi i = j) ∧ ∃ l, P.rotate.zeta l = k
  · obtain ⟨h1, h2⟩ := hb
    have h1' := hx.mp h1
    have h2' := hy.mp h2
    unfold absAdj
    rw [dif_pos h1, dif_pos h2, dif_pos h2', dif_pos h1']
    have ca := h2.choose_spec
    have cb := h1.choose_spec
    have cc := h2'.choose_spec
    have cd := h1'.choose_spec
    rw [P.zeta_rotate] at ca
    rw [P.xi_rotate] at cb
    have e1 : h2.choose.rev = h2'.choose := P.xi_strictAnti.injective (by rw [cc]; omega)
    have e2 : h1.choose.rev = h1'.choose := P.zeta_strictAnti.injective (by rw [cd]; omega)
    have key : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) GradedRing,
        (A.submatrix Fin.rev Fin.rev).adjugate = (A.adjugate).submatrix Fin.rev Fin.rev :=
      fun A => Matrix.adjugate_submatrix_equiv_self Fin.revPerm A
    rw [coherentMatrix_rotate, key, ← Matrix.adjugate_transpose]
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply]
    rw [e1, e2]
  · have h0 : absAdj P.rotate j k = 0 := by
      unfold absAdj
      split_ifs with a b
      · exact absurd ⟨a, b⟩ hb
      all_goals rfl
    have h0' : absAdj P (P.xi 0 - k) (P.xi 0 - j) = 0 := by
      unfold absAdj
      split_ifs with a b
      · exact absurd ⟨hx.mpr b, hy.mpr a⟩ hb
      all_goals rfl
    rw [h0, h0']

end Rotate

section Reindex

variable {K : Type*} [CommRing K]

/-- The half-turn orientation sum read in the original indices: the baseline orientation sum of an
array `ar j k = a (M - k) (M - j)` is the second orientation sum of `a`. -/
theorem orientationSum_rotate_reindex (a ar : ℕ → ℕ → K) (R T : ℕ → K) (M τ : ℕ)
    (har : ∀ j k, 1 ≤ j → j ≤ M → k < M → ar j k = a (M - k) (M - j)) :
    orientationSum ar R T M τ false = orientationSum a R T M τ true := by
  unfold orientationSum
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (M - p.2, M - p.1)) (fun p => (M - p.2, M - p.1))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    ext <;> simp <;> omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    ext <;> simp <;> omega
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    obtain ⟨j, k⟩ := p
    simp only at h1 h2 h3 ⊢
    rw [har _ _ h1 h2 h3]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    congr 1
    by_cases c : ℓ + k ≤ j + M + τ ∧ M + τ ≤ ℓ + k
    · have c' : ℓ + (M - j) ≤ M - k + M + τ ∧ M - k + τ ≤ ℓ := by omega
      rw [if_pos (by simpa using c), if_pos (by simpa using c')]
      congr 1
      omega
    · have c' : ¬ (ℓ + (M - j) ≤ M - k + M + τ ∧ M - k + τ ≤ ℓ) := by omega
      rw [if_neg (by simpa using c), if_neg (by simpa using c')]

end Reindex


section Assembly

variable {K : Type*} [CommRing K]

/-- The baseline identity at a landing: the sum over `n` of `T_n` against the Jacobi current
`J_{M-n+1+τ}` of the difference array, with `R_0` read as zero. -/
def BaselineJ (a : ℕ → ℕ → K) (R T : ℕ → K) (M τ : ℕ) : Prop :=
  ∑ n ∈ Finset.range (M + 1), T n *
    jacobiForm a (fun l : ℤ => if 1 ≤ l then R l.toNat else 0) M (M - n + 1 + τ) = 0

/-- **`ph:ordinary-baseline`, from the two orientations.**  For two coequal profiles of span `M`
and any evaluation of the coherent letters, if the full comparison of the profiles and the full
comparison of their half-turns both vanish against the same returned coefficients `R` and the same
record `T`, then `∑_n T_n J_{M-n+1+τ} = 0`. -/
theorem baselineJ_of_rotation {n n' : ℕ} (V : Profile n) (V' : Profile n')
    (h : V.schur = V'.schur) (M τ : ℕ) (hτ : τ ≤ 1) (hM : V.xi 0 = M) (hM' : V'.xi 0 = M)
    {F : Type*} [CommRing F] (ev : GradedRing →+* F) (R T : ℕ → F)
    (hR : ∀ ℓ : ℕ, 1 ≤ ℓ → ev (coherentLetter (ℓ : ℤ)) = R ℓ)
    (E1 : orientationSum (fun j k : ℕ => ev (absAdj V (j : ℤ) k - absAdj V' (j : ℤ) k)) R T M τ
      false = 0)
    (E1r : orientationSum
      (fun j k : ℕ => ev (absAdj V.rotate (j : ℤ) k - absAdj V'.rotate (j : ℤ) k))
      R T M τ false = 0) :
    BaselineJ (fun j k : ℕ => ev (absAdj V (j : ℤ) k - absAdj V' (j : ℤ) k)) R T M τ := by
  have hre := orientationSum_rotate_reindex
    (fun j k : ℕ => ev (absAdj V (j : ℤ) k - absAdj V' (j : ℤ) k))
    (fun j k : ℕ => ev (absAdj V.rotate (j : ℤ) k - absAdj V'.rotate (j : ℤ) k)) R T M τ
    (fun j k h1 h2 h3 => by
      simp only [absAdj_rotate, hM, hM']
      rw [show ((M - k : ℕ) : ℤ) = (M : ℤ) - k by omega,
        show ((M - j : ℕ) : ℤ) = (M : ℤ) - j by omega])
  rw [hre] at E1r
  obtain ⟨hc, hrw⟩ := dup_relations_of_coequal ev V V' h M hM hM' R hR
  exact jacobi_sum_of_orientations _ R T M τ hτ hc hrw E1 E1r

end Assembly

end SkewRibbonRecognition.Comparison
