-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChildEquality.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChildEquality.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChildEquality.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Charts.Corner
import SkewGluing.OlsonHarris.Plan.MarkFacts.Positivity
import CornerGluing.SchurAssociates

/-!
# Equal connected children from a coface comparison

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, `ph:ordinary-pair`, `ph:CF0`), the closing step
of the proof: "Clear the two complete proper denominators.  The largest connected numerator cannot
divide a mark factor of ceiling at most `v` or a proper component of smaller span.  Connected
primality identifies the two actual numerators.  Primitivity and positive specialization then make
the remaining rational constant a sign.  This also proves the complete component-product
equality."

If `s_S / s_A = c · s_T / s_B` with `S`, `T` connected, every component of `A` of smaller span
than `S`, every component of `B` of smaller span than `T`, and `c ∈ ℚ`, then `s_S = s_T`,
`s_A = s_B` (the complete component products, with multiplicity) and `c = 1`.  Each coface of
`ph:coface-data` is such a quotient, with the sign absorbed into `c`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- The function of a connected diagram is irreducible. -/
theorem irreducible_cellSchur {S : Diagram} (hS : IsConnectedSkew S) :
    Irreducible (cellSchur S) := by
  rw [cellSchur_of_isConnectedSkew hS]
  exact barekatIrreducibility _ _

/-- Associated functions of skew diagrams are equal. -/
theorem cellSchur_eq_of_associated' {A B : Diagram} (hA : IsSkew A) (hB : IsSkew B)
    (h : Associated (cellSchur A) (cellSchur B)) : cellSchur A = cellSchur B := by
  rw [cellSchur_eq_corner_skew hA hA, cellSchur_eq_corner_skew hB hB] at h ⊢
  exact CornerGluing.cellSchur_eq_of_associated _ _ h

/-- A connected function does not divide the function of a skew diagram whose components all have
smaller span. -/
theorem not_dvd_of_span_lt {S A : Diagram} (hS : IsConnectedSkew S) (hA : IsSkew A)
    (hspan : ∀ C ∈ edgeComponents A, span C < span S) : ¬ cellSchur S ∣ cellSchur A := by
  intro hdvd
  have hp : Prime (cellSchur S) := (irreducible_cellSchur hS).prime
  rw [cellSchur] at hdvd
  obtain ⟨C, hC, hCd⟩ := (Prime.dvd_finsetProd_iff hp _).mp hdvd
  have hCc := isConnectedSkew_component hA hC
  rw [connectedSchur_of_isConnectedSkew hCc, ← cellSchur_of_isConnectedSkew hCc] at hCd
  have hass : Associated (cellSchur S) (cellSchur C) :=
    (irreducible_cellSchur hS).associated_of_dvd (irreducible_cellSchur hCc) hCd
  have heq := cellSchur_eq_of_associated' hS.1 hCc.1 hass
  have := span_eq_of_cellSchur_eq hS hCc heq
  exact absurd (hspan C hC) (by omega)

/-- **Equal connected children and equal component products.** -/
theorem child_equality {S T A B : Diagram} (hS : IsConnectedSkew S) (hT : IsConnectedSkew T)
    (hA : IsSkew A) (hB : IsSkew B) (hAspan : ∀ C ∈ edgeComponents A, span C < span S)
    (hBspan : ∀ C ∈ edgeComponents B, span C < span T) {c : ℚ}
    (h : algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur A) =
      (c : FractionRing Lambda) * algebraMap Lambda (FractionRing Lambda) (cellSchur T) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur B)) :
    cellSchur S = cellSchur T ∧ cellSchur A = cellSchur B ∧ c = 1 := by
  set φ := algebraMap Lambda (FractionRing Lambda)
  have hinj : Function.Injective φ := IsFractionRing.injective Lambda (FractionRing Lambda)
  have hA0 := Plan.MarkFacts.cellSchur_ne_zero hA
  have hB0 := Plan.MarkFacts.cellSchur_ne_zero hB
  have hS0 := Plan.MarkFacts.cellSchur_ne_zero hS.1
  have hφA : φ (cellSchur A) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hA0
  have hφB : φ (cellSchur B) ≠ 0 := (map_ne_zero_iff _ hinj).mpr hB0
  have hcφ : (c : FractionRing Lambda) = φ (MvPolynomial.C c) := by
    rw [show (c : FractionRing Lambda) = algebraMap ℚ (FractionRing Lambda) c from
      (eq_ratCast _ c).symm]
    rw [IsScalarTower.algebraMap_apply ℚ Lambda (FractionRing Lambda)]
    rfl
  have hcross : cellSchur S * cellSchur B = MvPolynomial.C c * cellSchur T * cellSchur A := by
    apply hinj
    rw [map_mul, map_mul, map_mul, ← hcφ]
    field_simp at h
    linear_combination h
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.C_0, zero_mul, zero_mul] at hcross
    exact mul_ne_zero hS0 hB0 hcross
  have hCunit : IsUnit (MvPolynomial.C c : Lambda) :=
    (Ne.isUnit hc0).map MvPolynomial.C
  have hST : cellSchur S = cellSchur T := by
    rcases le_total (span T) (span S) with hle | hle
    · have hp : Prime (cellSchur S) := (irreducible_cellSchur hS).prime
      have hd : cellSchur S ∣ MvPolynomial.C c * cellSchur T * cellSchur A :=
        ⟨cellSchur B, by rw [← hcross]⟩
      have hd' : cellSchur S ∣ cellSchur T := by
        rcases hp.dvd_or_dvd hd with h1 | h1
        · rcases hp.dvd_or_dvd h1 with h2 | h2
          · exact absurd (isUnit_of_dvd_unit h2 hCunit) hp.not_isUnit
          · exact h2
        · exact absurd h1 (not_dvd_of_span_lt hS hA hAspan)
      exact cellSchur_eq_of_associated' hS.1 hT.1
        ((irreducible_cellSchur hS).associated_of_dvd (irreducible_cellSchur hT) hd')
    · have hp : Prime (cellSchur T) := (irreducible_cellSchur hT).prime
      have hd : cellSchur T ∣ cellSchur S * cellSchur B :=
        ⟨MvPolynomial.C c * cellSchur A, by rw [hcross]; ring⟩
      have hd' : cellSchur T ∣ cellSchur S := by
        rcases hp.dvd_or_dvd hd with h1 | h1
        · exact h1
        · exact absurd h1 (not_dvd_of_span_lt hT hB hBspan)
      exact (cellSchur_eq_of_associated' hT.1 hS.1
        ((irreducible_cellSchur hT).associated_of_dvd (irreducible_cellSchur hS) hd')).symm
  have hBA : cellSchur B = MvPolynomial.C c * cellSchur A := by
    rw [← hST] at hcross
    exact mul_left_cancel₀ hS0 (hcross.trans (by ring))
  have hAB : cellSchur A = cellSchur B :=
    cellSchur_eq_of_associated' hA hB
      ⟨hCunit.unit, by rw [hBA, IsUnit.unit_spec, mul_comm]⟩
  refine ⟨hST, hAB, ?_⟩
  rw [hAB] at hBA
  have h1 : (MvPolynomial.C c - 1 : Lambda) * cellSchur B = 0 := by
    rw [sub_mul, one_mul, ← hBA, sub_self]
  have h2 := (mul_eq_zero.mp h1).resolve_right hB0
  have h3 : (MvPolynomial.C c : Lambda) = MvPolynomial.C 1 := by
    rw [MvPolynomial.C_1]; exact sub_eq_zero.mp h2
  exact MvPolynomial.C_injective _ _ h3

end SkewRibbonRecognition

namespace SkewRibbonRecognition

open SkewGluing

/-- **Equal children from signed coface quotients.**  If `(-1)^e s_S / s_A = c (-1)^f s_T / s_B`
with `c ∈ ℚ` and the span conditions of `ph:coface-data`, then the connected numerators and the
complete denominator products are equal and `c = (-1)^{e+f}`. -/
theorem child_equality_signed {S T A B : Diagram} (hS : IsConnectedSkew S) (hT : IsConnectedSkew T)
    (hA : IsSkew A) (hB : IsSkew B) (hAspan : ∀ C ∈ edgeComponents A, span C < span S)
    (hBspan : ∀ C ∈ edgeComponents B, span C < span T) {c : ℚ} (e f : ℕ)
    (h : (-1 : FractionRing Lambda) ^ e * algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur A) =
      (c : FractionRing Lambda) * ((-1) ^ f * algebraMap Lambda (FractionRing Lambda)
        (cellSchur T) / algebraMap Lambda (FractionRing Lambda) (cellSchur B))) :
    cellSchur S = cellSchur T ∧ cellSchur A = cellSchur B ∧ c = (-1) ^ (e + f) := by
  have hsq : ∀ k : ℕ, ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := fun k => by
    rw [← mul_pow]; simp
  have h' : algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur A) =
      (((-1) ^ (e + f) * c : ℚ) : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda) (cellSchur T) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur B) := by
    have he : ((-1 : FractionRing Lambda) ^ e) * (-1) ^ e = 1 := by
      rw [← mul_pow]; simp
    have e1 : algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
        algebraMap Lambda (FractionRing Lambda) (cellSchur A) =
        (-1) ^ e * ((-1 : FractionRing Lambda) ^ e *
          algebraMap Lambda (FractionRing Lambda) (cellSchur S) /
          algebraMap Lambda (FractionRing Lambda) (cellSchur A)) := by
      rw [mul_div_assoc, ← mul_assoc, he, one_mul]
    rw [e1, h]
    push_cast
    rw [pow_add]
    ring
  obtain ⟨h1, h2, h3⟩ := child_equality hS hT hA hB hAspan hBspan h'
  refine ⟨h1, h2, ?_⟩
  have := congrArg (fun x => (-1 : ℚ) ^ (e + f) * x) h3
  simp only [mul_one, ← mul_assoc, hsq, one_mul] at this
  exact this

end SkewRibbonRecognition
