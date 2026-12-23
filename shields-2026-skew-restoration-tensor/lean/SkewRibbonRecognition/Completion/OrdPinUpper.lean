-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinUpper.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinUpper.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinUpper.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinBlockDer
import SkewRibbonRecognition.Completion.OrdPinBlockCount
import SkewRibbonRecognition.Completion.OrdPinEntry5
import SkewRibbonRecognition.Completion.OrdPinLettersFree
import SkewRibbonRecognition.Completion.OrdPinEntry7
import SkewRibbonRecognition.Completion.JNeutralLeftRecord

/-!
# The upper rows of the neutral coframe are outside-free

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`: the rows `x ≥ r` of the
left coframe of `J` at the neutral alphabet are killed by every outside derivative.

* `card_rotate_rows_low`, `card_rotate_cols_low`, `upperCoframeOutsideFree`.

Hypotheses: `hR` (through `hdetTJ_of_hR`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

section Count

variable {E : Diagram}

theorem card_rotate_rows_low (v : ℤ) (hN : ((cellProfile E).2.xi 0) = (span E : ℤ))
    (r : ℤ) (hr : (span E : ℤ) = r + v) (hr1 : 1 ≤ r) :
    (Finset.univ.filter fun i : Fin (cellProfile E).1 =>
        properRows (cellProfile E).2.rotate i ≤ v).card =
      ((betaY E).filter (fun y => r ≤ y)).card := by
  classical
  set P := (cellProfile E).2 with hP
  have h1 : (betaY E).filter (fun y => r ≤ y) =
      (Finset.univ.filter fun i : Fin (cellProfile E).1 => r ≤ P.zeta i.castSucc).image
        (fun i => P.zeta i.castSucc) := by
    ext y
    simp only [betaY, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k, rfl⟩, hy⟩
      rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
      · exact ⟨i, hy, rfl⟩
      · rw [P.zeta_last] at hy; omega
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.castSucc, rfl⟩, hi⟩
  rw [h1, Finset.card_image_of_injective _ (fun a b h =>
    Fin.castSucc_injective _ (P.zeta_strictAnti.injective h))]
  refine Finset.card_bij (fun i _ => Fin.rev i) (fun i hi => ?_) (fun a _ b _ h => Fin.rev_injective h)
    (fun j hj => ⟨Fin.rev j, ?_, Fin.rev_rev j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, properRows, Profile.xi_rotate,
      Fin.rev_succ] at hi ⊢
    rw [hN] at hi
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, properRows, Profile.xi_rotate,
      Fin.rev_succ, Fin.rev_rev] at hj ⊢
    rw [hN]
    omega

theorem card_rotate_cols_low (v : ℤ) (hN : ((cellProfile E).2.xi 0) = (span E : ℤ))
    (r : ℤ) (hr : (span E : ℤ) = r + v) :
    (Finset.univ.filter fun j : Fin (cellProfile E).1 =>
        properCols (cellProfile E).2.rotate j ≤ v).card =
      ((betaX E).filter (fun x => r ≤ x ∧ x ≠ (span E : ℤ))).card := by
  classical
  set P := (cellProfile E).2 with hP
  have h1 : (betaX E).filter (fun x => r ≤ x ∧ x ≠ (span E : ℤ)) =
      (Finset.univ.filter fun i : Fin (cellProfile E).1 => r ≤ P.xi i.succ).image
        (fun i => P.xi i.succ) := by
    ext x
    simp only [betaX, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k, rfl⟩, hy, hne⟩
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · exact absurd hN hne
      · exact ⟨i, hy, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i.succ, rfl⟩, hi, ?_⟩
      have := P.xi_strictAnti (Fin.succ_pos i)
      omega
  rw [h1, Finset.card_image_of_injective _ (fun a b h =>
    Fin.succ_injective _ (P.xi_strictAnti.injective h))]
  refine Finset.card_bij (fun i _ => Fin.rev i) (fun i hi => ?_) (fun a _ b _ h => Fin.rev_injective h)
    (fun j hj => ⟨Fin.rev j, ?_, Fin.rev_rev j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, properCols, Profile.zeta_rotate,
      Fin.rev_castSucc] at hi ⊢
    rw [hN] at hi
    omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, properCols, Profile.zeta_rotate,
      Fin.rev_castSucc, Fin.rev_rev] at hj ⊢
    rw [hN]
    omega

end Count

noncomputable local instance (priority := 2000) oreAlgUp {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {L : LandingData}

theorem upperCoframeOutsideFree (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hin : DualDetInputs hW s t) :
    UpperCoframeOutsideFree L s t := by
  classical
  intro x hx o
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hN : (cellProfile L.μ.E).2.xi 0 = (span L.μ.E : ℤ) := (span_eq_xi_zero hJ).symm
  have hv := (ordWords L.legal hW hca hph).2.2.2.2.1
  have hcard : (Finset.univ.filter fun i : Fin (cellProfile L.μ.E).1 =>
      properRows (cellProfile L.μ.E).2.rotate i ≤ (L.μ.width : ℤ)).card =
      (Finset.univ.filter fun j : Fin (cellProfile L.μ.E).1 =>
      properCols (cellProfile L.μ.E).2.rotate j ≤ (L.μ.width : ℤ)).card := by
    rw [card_rotate_rows_low (L.μ.width : ℤ) hN (L.μ.period : ℤ) hsp (by omega),
      card_rotate_cols_low (L.μ.width : ℤ) hN (L.μ.period : ℤ) hsp]
    exact card_high_cols_eq_rows L.legal hW hca hph
  rw [cfK_eq_gfullK_rotate_dual]
  refine gfullK_der_zero_low (partialField (inCoord L o)) (neutralAlphabet L s t)
    (fun k hk => neutralAlphabet_neg s t hk) (L.μ.width : ℤ) (fun k hk => ?_) _
    (hdetTJ_of_hR hW hca hph hin) hcard _ (by rw [hN]; omega)
  by_cases hk0 : k < 0
  · rw [neutralAlphabet_neg s t hk0]; exact map_zero _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hk0)
    exact letters_outside_free o s t n hk

end SkewRibbonRecognition
