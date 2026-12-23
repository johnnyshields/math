-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedEllEta.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedEllEta.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedEllEta.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedEllLowBlock
import SkewRibbonRecognition.Cofaces.MixedNormalizationActual
import SkewRibbonRecognition.Cofaces.ToepMixedToep
import SkewRibbonRecognition.Cofaces.InverseCoeff
import SkewRibbonRecognition.Cofaces.LetterTransfer

/-!
# The top coefficient of the mixed left row is the normalizer `η`

Formalizes the mixed normalizer calculation for `ph:two-copy-equation` in
`shields-2026-skew-ribbon-recognition.tex`. At a legal case-(d) mark with baseline
`D₀ = (h(B₀ b - C₀ c))`, the constant coefficient `ℓ_v(0)` of the left row
`ℓ = e_σᵀ D(u)⁻¹` at the top mark row `v` equals `mixedEta`: the entry of `Â⁻¹` at column `s`
and row `v`.

* `mixedEllZero_eq_mixedEta`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

section Eta

variable {ω : MarkedInner} {s t : ℤ}

theorem markRows_eq_ordBp (ω : MarkedInner) : markRows ω = ordBp ω := by
  ext x
  rw [mem_ordBp]
  unfold markRows
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, h2⟩, h3⟩
    rcases eq_or_lt_of_le h1 with h | h
    · rw [← h, Xw_zero] at h3; omega
    · omega
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩

theorem markCols_eq_ordCp (ω : MarkedInner) (t : ℤ) : markCols ω t = ordCp ω t := by
  ext x
  rw [mem_ordCp]
  unfold markCols
  rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- **`ℓ_v(0) = η`.** -/
theorem mixedEllZero_eq_mixedEta (h : ℤ → FractionRing Lambda)
    (hneg : ∀ m < 0, h m = 0)
    (hag : ∀ m, m ≤ 2 * ω.period + ω.width → h m = hΛ m)
    (hvr : (ω.width : ℤ) < ω.period)
    {k : ℕ} (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (hB : Function.Injective B₀)
    (hCi : Function.Injective C₀) (hBr : Finset.univ.image B₀ = ordBp ω ∪ ordBm ω)
    (hCr : Finset.univ.image C₀ = ordCp ω t ∪ ordCm ω) (hσ : C₀ σ = s)
    (hlo : ∀ b, B₀ b ≤ ω.width ↔ C₀ b ≤ ω.width) (hσlow : B₀ σ ≤ ω.width)
    (hdet : (jtG h B₀ C₀).det ≠ 0) (hvB : (ω.width : ℤ) ∈ ordBp ω) :
    mixedEllAt h ω.period.toNat B₀ C₀ σ ω.width 0 = mixedEta ω s t := by
  classical
  have hv0 : (0 : ℤ) ≤ ω.width := by omega
  -- value bounds
  have hBb : ∀ b, B₀ b < ω.period := fun b => by
    have : B₀ b ∈ Finset.univ.image B₀ := Finset.mem_image_of_mem _ (Finset.mem_univ b)
    rw [hBr] at this
    rcases Finset.mem_union.mp this with h' | h'
    · have := (mem_ordBp.mp h').1.2; omega
    · exact (mem_ordBm.mp h').1.2
  have hCb : ∀ c, 0 ≤ C₀ c := fun c => by
    have : C₀ c ∈ Finset.univ.image C₀ := Finset.mem_image_of_mem _ (Finset.mem_univ c)
    rw [hCr] at this
    rcases Finset.mem_union.mp this with h' | h'
    · exact (mem_ordCp.mp h').1.1
    · have := (mem_ordCm.mp h').1.1; omega
  have hjt : jtG h B₀ C₀ = jtG hΛ B₀ C₀ := by
    ext i j
    simp only [jtG, Matrix.of_apply]
    exact hag _ (by have := hBb i; have := hCb j; omega)
  have hdetΛ : (jtG hΛ B₀ C₀).det ≠ 0 := hjt ▸ hdet
  have hzero : ∀ b c, B₀ b ≤ ω.width → ¬ C₀ c ≤ ω.width → hΛ (B₀ b - C₀ c) = 0 := by
    intro b c hb hc
    exact hΛ_of_neg (by omega)
  -- the row index of the top mark
  obtain ⟨b, hbv⟩ : ∃ b, B₀ b = ω.width := by
    have : (ω.width : ℤ) ∈ Finset.univ.image B₀ := by
      rw [hBr]; exact Finset.mem_union_left _ hvB
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp this
    exact ⟨b, hb⟩
  have hl : mixedEllAt h ω.period.toNat B₀ C₀ σ ω.width 0 = (jtG hΛ B₀ C₀)⁻¹ σ b := by
    rw [← hbv, mixedEllAt_listed h _ B₀ C₀ σ hB, mixedEll_coeff_zero h _ B₀ C₀ σ b hdet, hjt]
  rw [hl]
  have hσC : C₀ σ ≤ ω.width := (hlo σ).mp hσlow
  have hbB : B₀ b ≤ ω.width := by rw [hbv]
  -- the sets
  have hSr : markRows ω = lowVals B₀ (ω.width : ℤ) := by
    ext x
    rw [markRows_eq_ordBp, mem_lowVals]
    constructor
    · intro hx
      have : x ∈ Finset.univ.image B₀ := by rw [hBr]; exact Finset.mem_union_left _ hx
      obtain ⟨b', -, hb'⟩ := Finset.mem_image.mp this
      exact ⟨b', hb', by rw [hb']; exact (mem_ordBp.mp hx).1.2⟩
    · rintro ⟨b', hb', hle⟩
      have : x ∈ Finset.univ.image B₀ := Finset.mem_image.mpr ⟨b', Finset.mem_univ _, hb'⟩
      rw [hBr] at this
      rcases Finset.mem_union.mp this with h' | h'
      · exact h'
      · have := (mem_ordBm.mp h').1.1; omega
  have hSc : markCols ω t = lowVals C₀ (ω.width : ℤ) := by
    ext x
    rw [markCols_eq_ordCp, mem_lowVals]
    constructor
    · intro hx
      have : x ∈ Finset.univ.image C₀ := by rw [hCr]; exact Finset.mem_union_left _ hx
      obtain ⟨b', -, hb'⟩ := Finset.mem_image.mp this
      exact ⟨b', hb', by rw [hb']; exact (mem_ordCp.mp hx).1.2⟩
    · rintro ⟨b', hb', hle⟩
      have : x ∈ Finset.univ.image C₀ := Finset.mem_image.mpr ⟨b', Finset.mem_univ _, hb'⟩
      rw [hCr] at this
      rcases Finset.mem_union.mp this with h' | h'
      · exact h'
      · have := (mem_ordCm.mp h').1.1; omega
  have hcardc : (lowVals C₀ (ω.width : ℤ)).card = (lowVals B₀ (ω.width : ℤ)).card := by
    rw [lowVals_card B₀ hB, lowVals_card C₀ hCi]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hlo).symm
  unfold mixedEta
  rw [hSr, hSc]
  have hdl : ∀ (S : Finset ℤ) (n : ℕ) (hS : S.card = n), decList S n = decEnum S hS :=
    fun S n hS => decList_eq S hS
  rw [hdl _ _ rfl, hdl _ _ hcardc]
  have hex1 : ∃ j, decEnum (lowVals C₀ (ω.width : ℤ)) hcardc j = s :=
    exists_decEnum _ hcardc (by
      rw [mem_lowVals]; exact ⟨σ, hσ, by rw [hσ] at *; exact hσC⟩)
  have hex2 : ∃ i, decEnum (lowVals B₀ (ω.width : ℤ)) rfl i = ω.width :=
    exists_decEnum _ rfl (by rw [mem_lowVals]; exact ⟨b, hbv, hbB⟩)
  unfold keyedInv
  rw [dif_pos hex1, dif_pos hex2, jtF_eq_jtG]
  exact (jtG_lowBlock_inv hΛ B₀ C₀ hB hCi (ω.width : ℤ) hlo hzero hdetΛ rfl hcardc σ b hσC hbB
    hex2.choose hex1.choose (by rw [hbv]; exact hex2.choose_spec)
    (by rw [hσ]; exact hex1.choose_spec)).symm

end Eta

end SkewRibbonRecognition
