/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.TerminalChildren
import SkewRibbonRecognition.Cofaces.TransposeChild

/-!
# Actual antitranspose of an inserted-row coface

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`.

The antitransposed child in `ph:transpose` has the deleted-column flags, including the
head itself. The sign is read from the same coefficient as the transported child.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Endpoints

/-- The inserted-row child and its antitranspose have exactly the prescribed row and column flags.
The denominator is the antitranspose of the complete old denominator, not a selected factor. -/
theorem transpose_child_explicit {J : Diagram} (hJ : IsConnectedSkew J) {a : ℕ}
    (ha0 : 0 < a) (haN : (a : ℤ) < span J) (haX : (a : ℤ) ∉ betaX J) :
    ∃ (j : Fin (cellProfile (antitranspose J)).1) (S A : Diagram) (e : ℕ),
      properCols (cellProfile (antitranspose J)).2 j = a ∧
      IsConnectedSkew S ∧ IsConnectedSkew (antitranspose S) ∧
      a ≤ span S ∧ span S < span J ∧ S.card < J.card ∧
      (antitranspose S).card < (antitranspose J).card ∧ IsSkew A ∧
      (∀ C ∈ edgeComponents (antitranspose A), span C < span (antitranspose S)) ∧
      (∀ x ≤ span S, closedX S x = closedX J x + if x = a then 1 else 0) ∧
      (∀ x ≤ span S, closedY S x = closedY J x) ∧
      (∀ x ≤ span S, closedX (antitranspose S) x = closedX (antitranspose J) x) ∧
      (∀ x ≤ span S, closedY (antitranspose S) x = closedY (antitranspose J) x -
        if x = a then 1 else 0) ∧
      cofaceP (cellProfile J).2 a = (-1) ^ e * algebraMap Lambda (FractionRing Lambda)
        (cellSchur S) / algebraMap Lambda (FractionRing Lambda) (cellSchur A) ∧
      cofaceG (cellProfile (antitranspose J)).2 j = (-1) ^ (a + e) *
        algebraMap Lambda (FractionRing Lambda) (cellSchur (antitranspose S)) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur (antitranspose A)) := by
  have hin : ∀ i, (cellProfile J).2.xi i ≠ (a : ℤ) := fun i hi =>
    haX (Endpoints.mem_betaX_iff.mpr ⟨i, hi⟩)
  have haN' : (a : ℤ) < (cellProfile J).2.xi 0 := by rwa [← span_eq_xi_zero hJ]
  obtain ⟨S, A, e, hS, haS, hSN, hSX, hSY, hSa, hA, hAsp, hP⟩ :=
    coface_P_child hJ (by exact_mod_cast ha0) hin haN'
  have hcol : (a : ℤ) ∈ betaY (antitranspose J) :=
    (betaY_antitranspose_iff hJ (by exact_mod_cast ha0) haN).mpr haX
  obtain ⟨j₀, hj₀⟩ := Endpoints.mem_betaY_iff.mp hcol
  have hjl : j₀ ≠ Fin.last _ := by
    rintro rfl
    rw [Profile.zeta_last] at hj₀
    omega
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
  have hj : properCols (cellProfile (antitranspose J)).2 j = a := hj₀
  have hXT (x : ℕ) (hx : x ≤ span S) : closedX S x = closedX J x + if x = a then 1 else 0 := by
    rw [hSX x hx]
    simp
  refine ⟨j, S, A, e, hj, hS, isConnectedSkew_antitranspose hS, by omega, hSN, hSa,
    by simpa only [card_antitranspose] using hSa, hA, ?_, hXT, hSY, ?_, ?_, hP, ?_⟩
  · intro C hC
    rw [edgeComponents_antitranspose] at hC
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    simpa only [span_antitranspose] using hAsp D hD
  · intro x hx
    rw [closedX_antitranspose hS hx, closedX_antitranspose hJ (by omega), hSY x hx]
  · intro x hx
    rw [closedY_antitranspose hS hx, closedY_antitranspose hJ (by omega), hXT x hx]
    ring
  · rw [← coeff_rightCoframe_properCol, hj, Int.toNat_natCast, (transpose_coeff hJ).1 a,
      coeff_numerator_cofaceP _ a haN', hP, cellSchur_antitranspose, cellSchur_antitranspose]
    simp only [map_mul, map_div₀, map_pow, map_neg, map_one, lambdaInvol_algebraMap, pow_add]
    ring

/-- The normalized pair sign survives a signed shift: both the label and the contact change by
`i' - i`. The formulation does not require a nonnegative shift. -/
theorem transpose_pair_sign_signed {K : Type*} [Field K] (ι : K →+* K)
    {p p' R σ : K} {i i' s s' : ℕ} (hshift : (i' : ℤ) - i = (s' : ℤ) - s)
    (hσ : σ = 1 ∨ σ = -1) (hp : p' = σ * p) :
    (-1 : K) ^ (i' + s') * ι (p' / R) = σ * ((-1) ^ (i + s) * ι (p / R)) := by
  have hpow : (-1 : K) ^ (i' + s') = (-1) ^ (i + s) := by
    rcases le_total s s' with h | h
    · rw [show i' + s' = i + s + 2 * (s' - s) by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, mul_one]
    · have he : (-1 : K) ^ (i + s) = (-1) ^ (i' + s') := by
        rw [show i + s = i' + s' + 2 * (s - s') by omega, pow_add, pow_mul, neg_one_sq,
          one_pow, mul_one]
      exact he.symm
  have hι : ι σ = σ := by rcases hσ with rfl | rfl <;> simp
  rw [hpow, hp, mul_div_assoc, map_mul, hι]
  ring

end SkewRibbonRecognition
