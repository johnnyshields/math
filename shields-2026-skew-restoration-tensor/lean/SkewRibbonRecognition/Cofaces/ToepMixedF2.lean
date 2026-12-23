-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedF2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedF2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedF2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedLeftW
import SkewRibbonRecognition.Cofaces.ToepLamDecomp

/-!
# The mixed second response as a coface of the two-copy diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation` and `ph:zero-matrix`:
the Toeplitz vector `w` of the mixed left row is supported on the rows of `Z`, annihilates the
columns of `Z` other than `t`, and has top coefficient `-ℓ_v(0)`.  The column decomposition over
`Frac Λ` for `Z` then reads the sum `∑_x w_x h_{x-d}`, which is `-[u²]Θ_d`, as
`-ℓ_v(0) Q_{2r+v-d} + R Z_d` with `Q` the numerator coefficient of the rotated profile of `Z`.

* `mixed_toep_decomp`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

section Z

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem mixed_toep_decomp {k : ℕ} (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (hB : Function.Injective B₀)
    (hCi : Function.Injective C₀) (hBr : Finset.univ.image B₀ = ordBp ω ∪ ordBm ω)
    (hCr : Finset.univ.image C₀ = ordCp ω t ∪ ordCm ω) (hσ : C₀ σ = s)
    (hlo : ∀ b, B₀ b ≤ ω.width ↔ C₀ b ≤ ω.width) (hσlow : B₀ σ ≤ ω.width)
    (hdet : (jtG hΛ B₀ C₀).det ≠ 0)
    (hη : mixedEllAt hΛ ω.period.toNat B₀ C₀ σ ω.width 0 ≠ 0)
    (d : ℤ) (hd0 : 0 < d) (hdN : d < 2 * ω.period + ω.width) :
    ∑ x ∈ mixRows ω, toeplitzW (mixedEllAt hΛ ω.period.toNat B₀ C₀ σ) ω.period x * hΛ (x - d) =
      -(mixedEllAt hΛ ω.period.toNat B₀ C₀ σ ω.width 0) *
          cofaceP (cellProfile (twoCopy ω)).2.rotate (2 * ω.period + ω.width - d) +
        (∑ x ∈ mixRows ω, toeplitzW (mixedEllAt hΛ ω.period.toNat B₀ C₀ σ) ω.period x *
          hΛ (x - t)) * LamPort.cofaceZΛ (cellProfile (twoCopy ω)).2 t d := by
  classical
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hvr : (ω.width : ℤ) < ω.period := by
    have := hl.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hrz : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  set ℓ := mixedEllAt hΛ ω.period.toNat B₀ C₀ σ with hℓ
  have hsys := mixed_toep_system hΛ (fun m hm => hΛ_of_neg hm) hvr (by omega) B₀ C₀ σ hB hCi hBr hCr hσ hlo hσlow hdet
  have hZc : IsConnectedSkew (twoCopy ω) := hl.isConnectedSkew_compose row2_connected
  have hZsp : (span (twoCopy ω) : ℤ) = 2 * ω.period + ω.width := span_twoCopy hl
  have hXZ : betaX (twoCopy ω) = mixRows ω := betaX_twoCopy_d_eq hl hc hph
  have hYZ : betaY (twoCopy ω) = insert t ((mixCols ω s t).erase (2 * ω.period + s)) :=
    betaY_twoCopy_d_eq hl hc hph
  have hpriv : ∀ b ∈ ordBm ω, ℓ b 0 = 0 := by
    intro b hbm
    have hbi : b ∈ Finset.univ.image B₀ := by rw [hBr]; exact Finset.mem_union_right _ hbm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hbi
    have hv : (ω.width : ℤ) < B₀ i := (mem_ordBm.mp hbm).1.1
    rw [hℓ, mixedEllAt_listed hΛ _ B₀ C₀ σ hB]
    refine mixedEll_coeff_zero_private hΛ ω.period.toNat B₀ C₀ (fun b => B₀ b ≤ ω.width)
      (fun b c hb hc' => hΛ_of_neg ?_) hdet σ hσlow i (by omega)
    have := (hlo c).not.mp hc'
    omega
  have hrow : ∀ x, toeplitzW ℓ ω.period x ≠ 0 → x ∈ mixRows ω := by
    intro x hx
    rw [← toeplitzRows_eq_mixRows hl hc hph]
    unfold toeplitzW at hx
    unfold toeplitzRows
    simp only [Finset.mem_union, Finset.mem_image]
    have hmem : ∀ b m, ℓ b m ≠ 0 → b ∈ ordBp ω ∪ ordBm ω := by
      intro b m hbm
      by_contra hn
      apply hbm
      rw [← hBr] at hn
      simp only [hℓ, mixedEllAt]
      rw [dif_neg]
      rintro ⟨i, hi⟩
      exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    split_ifs at hx with h1 h2
    · exact Or.inl (Or.inl (Finset.mem_union.mp (hmem _ _ (fun e => hx (by rw [e, neg_zero])))))
    · exact Or.inl (Or.inr ⟨x - ω.period,
        Finset.mem_union.mp (hmem _ _ (fun e => hx (by rw [e, neg_zero]))), by ring⟩)
    · have h0 : ℓ (x - 2 * ω.period) 0 ≠ 0 := fun e => hx (by rw [e, neg_zero])
      have hb := hmem _ _ h0
      rcases Finset.mem_union.mp hb with hb | hb
      · exact Or.inr ⟨x - 2 * ω.period, hb, by ring⟩
      · exact absurd (hpriv _ hb) h0
  have htop : toeplitzW ℓ ω.period (2 * ω.period + ω.width) = -(ℓ ω.width 0) := by
    unfold toeplitzW
    rw [if_neg (by omega), if_neg (by omega)]
    congr 2; ring
  have hdec := LamPort.cofaceDecompΛ (twoCopy ω) hZc (toeplitzW ℓ ω.period) t
    (fun x hx => by rw [hXZ]; exact hrow x hx)
    (by rw [hZsp, htop]; exact neg_ne_zero.mpr hη)
    (by rw [hYZ]; exact Finset.mem_insert_self _ _)
    (fun y hy hyt => by
      rw [hYZ] at hy
      rcases Finset.mem_insert.mp hy with h | h
      · exact absurd h hyt
      · obtain ⟨hy1, hy2⟩ := Finset.mem_erase.mp h
        have := hsys y (mem_toeplitzCols_of_mem_mixCols hl hc hph hy2)
        rw [toeplitzRows_eq_mixRows hl hc hph, if_neg hy1] at this
        rw [hXZ]; simpa using this)
    d hd0 (by rw [hZsp]; exact hdN)
  rw [hXZ, hZsp, htop] at hdec
  exact hdec

end Z

end SkewRibbonRecognition
