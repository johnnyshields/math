-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalReader.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalReader.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalReader.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsFinalProfile

/-!
# The terminal reader in cofactors of the profiles

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the formula `rt:mixed-terminal-reader` with both
sides read as profile cofactors.

* `coeff_zero_tOf`: the normalized series `T = A / (τ G)` has constant coefficient one.
* `mixed_terminal_reader_cof`: for a replacement row `a = r (M - d) + β`, the image of the
  replaced-row determinant `Φ(a)` of `E` in the fraction field of `Λ` is a nonzero fixed factor
  times `∑_y C_y(T) · residual_{M - y}`, where `C_y(T)` is the image of the signed first-row
  cofactor of the profile of `V` under `h_m ↦ T_m`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset SkewGluing Comparison

theorem coeff_zero_tOf {K : Type*} [Field K] (Sch : Matrix (Fin 2) (Fin 2) K⟦X⟧)
    (hG : coeff 0 (Sch 0 1) ≠ 0) (hA : coeff 0 (Sch 0 0) ≠ 0) : coeff 0 (tOf Sch) = 1 := by
  have h := congrArg (constantCoeff) (tOf_spec Sch hG hA)
  simp only [map_mul, constantCoeff_C] at h
  have hτ : tauOf Sch * constantCoeff (Sch 0 1) = constantCoeff (Sch 0 0) := by
    unfold tauOf
    simp only [coeff_zero_eq_constantCoeff] at hG hA ⊢
    field_simp
  rw [hτ] at h
  simp only [coeff_zero_eq_constantCoeff] at hA ⊢
  have h3 : constantCoeff (Sch 0 0) * (constantCoeff (tOf Sch) - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 hA
  · linear_combination h4

section Spec

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
  (hph : μ.HasPhases s t) {V : Diagram} (hV : IsConnectedSkew V)
include hl hc hph hV

open scoped Classical in
/-- **`rt:mixed-terminal-reader` in profile cofactors.** -/
theorem mixed_terminal_reader_cof :
    ∃ (q : ℕ) (bph cph : Fin q → ℤ) (xlow : Fin (cellProfile V).1 → Fin (span V))
      (ycol : Fin ((cellProfile V).1 + 1) → Fin (span V))
      (αkD : {i // bph i ≤ (μ.width : ℤ)} ≃ {j // cph j ≤ (μ.width : ℤ)}) (ε : ℤˣ),
      Function.Injective bph ∧ Function.Injective cph ∧
      (∀ x, (∃ i, bph i = x) ↔ ((x ∈ markRows μ ∧ x ≠ μ.width) ∨ x ∈ privRows μ)) ∧
      (∀ x, (∃ i, cph i = x) ↔ ((x ∈ markCols μ t ∧ x ≠ s) ∨ x ∈ privCols μ)) ∧
      Function.Injective xlow ∧ Function.Injective ycol ∧
      ∀ (β : ℤ) (d : ℕ) (_ : β < μ.period) (_ : d = 0 → β ≤ μ.width),
      algebraMap Lambda (FractionRing Lambda)
          (rowRep (cellProfile (μ.compose V)).2 (μ.period * (((span V : ℕ) : ℤ) - d) + β)) =
        (ε : FractionRing Lambda) * ((constBlock hF bph cph).det ^ (span V) *
            (capBlock hF μ.width bph cph αkD).det) *
          (coeff 0 (elimSchur hF μ.period bph cph μ.width t s β d 0 1)) ^ (span V) *
          (tauOf (elimSchur hF μ.period bph cph μ.width t s β d)) ^ (cellProfile V).1 *
          ∑ j : Fin ((cellProfile V).1 + 1),
            residual (elimSchur hF μ.period bph cph μ.width t s β d) (span V)
                ((cellProfile V).2.zeta j).toNat *
              evalT (tOf (elimSchur hF μ.period bph cph μ.width t s β d))
                (topCof (cellProfile V).2 ((cellProfile V).2.zeta j)) := by
  obtain ⟨n, q, bph, cph, xlow, ycol, αkD, ε, top, hbi, hci, hbph, hcph, hxi, hxlow, hyi, hycol,
    htop, hmain⟩ := mixed_terminal_reader_F hl hc hph hV
  have hn : n = (cellProfile V).1 := by
    have hk : (betaX V).card = (cellProfile V).1 + 1 := by
      unfold betaX
      rw [card_image_of_injective _ (cellProfile V).2.xi_strictAnti.injective, card_univ,
        Fintype.card_fin]
    have hmem : ((span V : ℕ) : ℤ) ∈ betaX V := by
      rw [span_eq_xi_zero hV]; unfold betaX; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have himg : Finset.univ.image (fun i => ((xlow i : ℕ) : ℤ)) = (betaX V).erase ((span V : ℕ) : ℤ) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨h1, h2⟩ := (hxlow _).mp ⟨i, rfl⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact (hxlow x).mpr ⟨h2, h1⟩
    have hc2 := congrArg Finset.card himg
    rw [card_image_of_injective _ (fun a b h => hxi (Fin.ext (by exact_mod_cast h))),
      Finset.card_erase_of_mem hmem, hk] at hc2
    simp only [Finset.card_univ, Fintype.card_fin] at hc2
    omega
  subst hn
  have hE := hl.isConnectedSkew_compose hV
  have hM : (cellProfile V).2.xi 0 = span V := (span_eq_xi_zero hV).symm
  obtain ⟨s', hs'⟩ := outer_expansion_map (K := FractionRing Lambda) (cellProfile V).2 hM xlow hxi
    hxlow ycol hyi hycol
  refine ⟨q, bph, cph, xlow, ycol, αkD, ε * s', hbi, hci, hbph, hcph, hxi, hyi,
    fun β d hβ hdβ => ?_⟩
  have hmain' := hmain β d hβ hdβ
  obtain ⟨hD, hG, hA⟩ := mixed_consts_ne_zero hl hc hph bph cph hbi hci hbph hcph β d
  have htop' : (betaX (μ.compose V)).orderEmbOfFin rfl top = (cellProfile (μ.compose V)).2.xi 0 := by
    rw [htop, ← span_eq_xi_zero hE, MarkedInner.span_compose hV hl]; ring
  have hsrc := source_expansion_map (algebraMap Lambda (FractionRing Lambda)) (card_eq_src hl hV)
    top htop' (μ.period * (((span V : ℕ) : ℤ) - d) + β)
  have hT := coeff_zero_tOf (elimSchur hF μ.period bph cph μ.width t s β d) hG hA
  have hsum := hs' (tOf (elimSchur hF μ.period bph cph μ.width t s β d)) hT
    (fun y => residual (elimSchur hF μ.period bph cph μ.width t s β d) (span V) y.toNat)
  simp only [Int.toNat_natCast] at hsum
  refine hsrc.symm.trans (hmain'.trans ?_)
  rw [hsum]
  push_cast [Units.val_mul]
  ring

end Spec

end SkewRibbonRecognition
