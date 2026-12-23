-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplEndpointLv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplEndpointLv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplEndpointLv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplRowValueOneIn
import SkewRibbonRecognition.Comparison.SplEndpointS
import SkewRibbonRecognition.Comparison.SplOrderOneBridge

/-!
# The border identity `C_{K-v} = G_{K-v}`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: at \(w = 0\) both
coefficients sit at the span and vanish; at \(w > 0\) the order-one row value
\([u^1] L_w = -G'_{r+\delta}\) gives \(\mathrm{cf}_w = G_{r+\delta}\) at the actual letters, and
\(C_{r+\delta} = \mathrm{cf}_w\) (`endpointLv_of_inputs`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints

variable {L : LandingData}

/-- **The native lists of an ordinary landing as listings of the rows and columns of `J`.** -/
theorem native_list_hyps (hc : L.μ.case = .a)
    (hph' : L.μ.HasPhases (L.μ.width : ℤ) ((0 : ℕ) : ℤ)) (nl : NatListFacts L L.μ.width 0) :
    Function.Injective (fun b => (natRows L b : ℤ)) ∧
    Function.Injective (fun c => (natCols L 0 c : ℤ)) ∧
    (∀ x, x ∈ Finset.univ.image (fun b => (natRows L b : ℤ)) ↔
      x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period) ∧
    (∀ y, y ∈ Finset.univ.image (fun c => (natCols L 0 c : ℤ)) ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ 0) := by
  refine ⟨fun a b h => nl.hBinj (by simpa using h), fun a b h => nl.hCinj (by simpa using h),
    ?_, ?_⟩
  · intro x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, _, rfl⟩
      have := (nl.hρ _).mpr ⟨b, rfl⟩
      simp only [nativeRows, Finset.mem_filter] at this
      exact ⟨this.1, betaX_pos this.1, this.2⟩
    · rintro ⟨hx, -, hlt⟩
      obtain ⟨i, hi⟩ := (nl.hρ x).mp (by
        simp only [nativeRows, Finset.mem_filter]; exact ⟨hx, hlt⟩)
      exact ⟨i, Finset.mem_univ _, hi⟩
  · intro y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨c, _, rfl⟩
      have := (nl.hκ _).mpr ⟨c, rfl⟩
      simp only [nativeCols, Finset.mem_erase, Finset.mem_filter, Nat.cast_zero] at this
      obtain ⟨hne, hy, hlt⟩ := this
      obtain ⟨i, hi⟩ := Endpoints.mem_betaY_iff.mp hy
      exact ⟨hy, by rw [← hi]; exact (cellProfile L.μ.E).2.zeta_nonneg i, hlt, hne⟩
    · rintro ⟨hy, -, hlt, hne⟩
      obtain ⟨i, hi⟩ := (nl.hκ y).mp (by
        simp only [nativeCols, Finset.mem_erase, Finset.mem_filter, Nat.cast_zero]
        exact ⟨hne, hy, hlt⟩)
      exact ⟨i, Finset.mem_univ _, hi⟩

set_option maxHeartbeats 1600000 in
/-- **The border identity `C_{K-v} = G_{K-v}`.** -/
theorem endpointLv_of_inputs (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hI : 0 < L.w → RowValueInputs L)
    (hwv : L.w < L.μ.width) : EndpointLv L := by
  classical
  unfold EndpointLv
  have hph' : L.μ.HasPhases (L.μ.width : ℤ) ((0 : ℕ) : ℤ) := Or.inr ⟨hW, hph⟩
  set P := (cellProfile L.μ.E).2 with hP
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hNx : P.xi 0 = (SkewGluing.span L.μ.E : ℤ) := (span_eq_xi_zero hl.1.1).symm
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hδnn : (L.δ.toNat : ℤ) = L.δ := Int.toNat_of_nonneg (by omega)
  have hwr : (L.w : ℤ) < L.μ.period := L.w_lt
  rcases Nat.eq_zero_or_pos L.w with hw0 | hw0
  · have hδv : SkewGluing.span L.μ.E + L.δ.toNat - L.μ.width = SkewGluing.span L.μ.E := by omega
    rw [hδv, leftCoframeOf_fracLetters_eq, coframeOf_coeff_eq_zero P.rotate _ (by
      rw [Profile.xi_rotate]; simp [Profile.zeta_last]; omega),
      coframeOf_coeff_eq_zero P _ (by omega)]
  · set a : ℕ := SkewGluing.span L.μ.E + L.δ.toNat - L.μ.width with hadef
    have ha : (a : ℤ) = L.μ.period + L.μ.width - L.w := by omega
    rw [coeff_leftCoframeOf_eq_gfullK, coeff_coframeOf_eq_gfullK]
    have hC : gfullK hΛK P.rotate (a : ℤ) = cfK hΛK P (L.w : ℤ) := by
      rw [cfK_eq_gfullK_rotate]; congr 1; omega
    rw [hC]
    have nl := natListFacts hc hph'
    obtain ⟨hBi, hCi, hB, hCc⟩ := native_list_hyps hc hph' nl
    have hrow := rowValueOne_of_inputs hc hW hph (hI hw0) hw0 hwv
    by_cases hex : ∃ b, (natRows L b : ℤ) = (L.w : ℤ)
    · obtain ⟨b, hb⟩ := hex
      have hX := ((hB (L.w : ℤ)).mp (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)).1
      obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp hX
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exfalso; rw [hNx] at hi; omega
      · have := actual_cfK_one_eq_gfullK hc hW hph _ _ hBi hCi hB hCc (w := (L.w : ℤ))
          (by omega) hwr b hb j hi hrow
        rw [this, ← ha]
    · have hnot : (L.w : ℤ) ∉ betaX L.μ.E := fun hX =>
        hex (by obtain ⟨b, _, hb⟩ := Finset.mem_image.mp ((hB _).mpr ⟨hX, by omega, hwr⟩)
                exact ⟨b, hb⟩)
      have hcf : cfK hΛK P (L.w : ℤ) = 0 := cfK_eq_zero_of_not_mem hΛK P _ (fun i hi' =>
        hnot (Endpoints.mem_betaX_iff.mpr ⟨i, hi'⟩))
      rw [hcf]
      symm
      by_contra hne
      have hcol : ∃ i, P.zeta i = (a : ℤ) := by
        by_contra hno
        push_neg at hno
        exact hne (gfullK_eq_zero_of_not_col hΛK P _ hno)
      have haN : (a : ℤ) < SkewGluing.span L.μ.E := by omega
      have hav : (L.μ.width : ℤ) < a := by omega
      have hmem : (a : ℤ) ∈ availableCols L.μ.E L.μ.width := by
        simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨hav, haN⟩, Endpoints.mem_betaY_iff.mpr hcol⟩
      unfold rowRecordAt at hrow
      rw [dif_neg hex] at hrow
      have hz : (landingBaseG L (L.μ.width : ℤ).toNat (0 : ℤ).toNat).coeff a = 0 := by
        have h2 : ((L.μ.period + L.μ.width : ℤ) - L.w).toNat = a := by omega
        rw [h2] at hrow
        simpa using hrow.symm
      have hhigh := coeff_landingBaseG_high hc hW hph a (by omega)
      rw [hhigh, Finset.sum_eq_single (⟨(a : ℤ), hmem⟩ : OutsideG L.μ.E L.μ.width)] at hz
      · rw [if_pos (by simp)] at hz
        exact landingX_ne_zero _ hz
      · intro g _ hg
        rw [if_neg]
        intro hga
        apply hg
        have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
        exact Subtype.ext (by show g.val = (a : ℤ); omega)
      · intro h; exact absurd (Finset.mem_univ _) h

end SkewRibbonRecognition
