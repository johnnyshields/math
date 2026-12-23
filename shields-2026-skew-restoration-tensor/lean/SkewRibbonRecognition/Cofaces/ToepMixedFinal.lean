-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedFinal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedF2
import SkewRibbonRecognition.Cofaces.ToepMixedSecondPoint

/-!
# The mixed second response as the Toeplitz sum, and its coface reading at a point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: the second response
`F_2` of the mixed denominator input `j` is `∑_x w_x h_{x - (j - δ)}` over the rows of `Z`, and over
`Frac Λ` this is `-ℓ_v(0) Q_{2r+v-d} + R Z_d`.

* `coeffZ_two_mixedFG_eq_toeplitz`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison Finset

section Sum

variable {ω : MarkedInner}

theorem coeffZ_two_mixedFG_eq_toeplitz (h : ℤ → FractionRing Lambda) (hvr : (ω.width : ℤ) < ω.period)
    {k : ℕ} (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (hB : Function.Injective B₀)
    (hBr : Finset.univ.image B₀ = ordBp ω ∪ ordBm ω)
    (hpriv : ∀ b ∈ ordBm ω, mixedEllAt h ω.period.toNat B₀ C₀ σ b 0 = 0) (δ j : ℤ) :
    coeffZ 2 (mixedFG h ω.period.toNat B₀ C₀ σ δ j) =
      ∑ x ∈ toeplitzRows ω.period (ordBp ω) (ordBp ω ∪ ordBm ω),
        toeplitzW (mixedEllAt h ω.period.toNat B₀ C₀ σ) ω.period x * h (x - (j - δ)) := by
  classical
  set ℓ := mixedEllAt h ω.period.toNat B₀ C₀ σ with hℓ
  have hrz : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  have hR : ∀ b ∈ ordBp ω ∪ ordBm ω, 1 ≤ b ∧ b < ω.period := by
    intro b hb
    rcases Finset.mem_union.mp hb with h' | h'
    · rw [mem_ordBp] at h'; omega
    · rw [mem_ordBm] at h'; omega
  rw [toeplitz_rows_sum ω.period (ordBp ω) (ordBp ω ∪ ordBm ω) hR Finset.subset_union_left]
  have w0 : ∀ b ∈ ordBp ω ∪ ordBm ω, toeplitzW ℓ ω.period b = -ℓ b 2 := fun b hb => by
    have := hR b hb; unfold toeplitzW; rw [if_pos (by omega)]
  have w1 : ∀ b ∈ ordBp ω ∪ ordBm ω, toeplitzW ℓ ω.period (ω.period + b) = -ℓ b 1 := fun b hb => by
    have := hR b hb; unfold toeplitzW
    rw [if_neg (by omega), if_pos (by omega), add_sub_cancel_left]
  have w2 : ∀ b ∈ ordBp ω ∪ ordBm ω, toeplitzW ℓ ω.period (2 * ω.period + b) = -ℓ b 0 := fun b hb => by
    have := hR b hb; unfold toeplitzW
    have e : 2 * ω.period + b - 2 * ω.period = b := by ring
    rw [if_neg (by omega), if_neg (by omega), e]
  have e3 : ∑ b ∈ ordBp ω, toeplitzW ℓ ω.period (2 * ω.period + b) * h (2 * ω.period + b - (j - δ)) =
      ∑ b ∈ ordBp ω ∪ ordBm ω, toeplitzW ℓ ω.period (2 * ω.period + b) *
        h (2 * ω.period + b - (j - δ)) := by
    refine Finset.sum_subset Finset.subset_union_left fun b hb hbp => ?_
    have hbm : b ∈ ordBm ω := by
      rcases Finset.mem_union.mp hb with h' | h'
      · exact absurd h' hbp
      · exact h'
    rw [w2 b hb, hpriv b hbm]; simp
  have s0 : ∑ b ∈ ordBp ω ∪ ordBm ω, toeplitzW ℓ ω.period b * h (b - (j - δ)) =
      ∑ b ∈ ordBp ω ∪ ordBm ω, -ℓ b 2 * h (b - (j - δ)) :=
    Finset.sum_congr rfl fun b hb => by rw [w0 b hb]
  have s1 : ∑ b ∈ ordBp ω ∪ ordBm ω, toeplitzW ℓ ω.period (ω.period + b) *
      h (ω.period + b - (j - δ)) =
      ∑ b ∈ ordBp ω ∪ ordBm ω, -ℓ b 1 * h (ω.period + b - (j - δ)) :=
    Finset.sum_congr rfl fun b hb => by rw [w1 b hb]
  have s2 : ∑ b ∈ ordBp ω ∪ ordBm ω, toeplitzW ℓ ω.period (2 * ω.period + b) *
      h (2 * ω.period + b - (j - δ)) =
      ∑ b ∈ ordBp ω ∪ ordBm ω, -ℓ b 0 * h (2 * ω.period + b - (j - δ)) :=
    Finset.sum_congr rfl fun b hb => by rw [w2 b hb]
  rw [e3, s0, s1, s2, ← hBr,
    Finset.sum_image (fun a _ b _ hab => hB hab), Finset.sum_image (fun a _ b _ hab => hB hab),
    Finset.sum_image (fun a _ b _ hab => hB hab)]
  unfold mixedFG mixedTheta
  simp only [coeffZ, if_neg (by norm_num : ¬ (2 : ℤ) < 0), map_neg, map_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show Int.toNat 2 = 2 from rfl, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hℓ, mixedEllAt_listed h _ B₀ C₀ σ hB,
    respSeries, PowerSeries.coeff_mk]
  push_cast
  simp only [hrz]
  ring_nf

end Sum

section Z

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem mixed_toep_decomp_h (h : ℤ → FractionRing Lambda) (hneg : ∀ m < 0, h m = 0)
    (hag : ∀ m, m ≤ 2 * ω.period + ω.width → h m = hΛ m)
    {k : ℕ} (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (hB : Function.Injective B₀)
    (hCi : Function.Injective C₀) (hBr : Finset.univ.image B₀ = ordBp ω ∪ ordBm ω)
    (hCr : Finset.univ.image C₀ = ordCp ω t ∪ ordCm ω) (hσ : C₀ σ = s)
    (hlo : ∀ b, B₀ b ≤ ω.width ↔ C₀ b ≤ ω.width) (hσlow : B₀ σ ≤ ω.width)
    (hdet : (jtG h B₀ C₀).det ≠ 0)
    (hη : mixedEllAt h ω.period.toNat B₀ C₀ σ ω.width 0 ≠ 0)
    (d : ℤ) (hd0 : 0 < d) (hdN : d < 2 * ω.period + ω.width) :
    ∑ x ∈ mixRows ω, toeplitzW (mixedEllAt h ω.period.toNat B₀ C₀ σ) ω.period x * hΛ (x - d) =
      -(mixedEllAt h ω.period.toNat B₀ C₀ σ ω.width 0) *
          cofaceP (cellProfile (twoCopy ω)).2.rotate (2 * ω.period + ω.width - d) +
        (∑ x ∈ mixRows ω, toeplitzW (mixedEllAt h ω.period.toNat B₀ C₀ σ) ω.period x *
          hΛ (x - t)) * LamPort.cofaceZΛ (cellProfile (twoCopy ω)).2 t d := by
  classical
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hvr : (ω.width : ℤ) < ω.period := by
    have := hl.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hrz : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  set ℓ := mixedEllAt h ω.period.toNat B₀ C₀ σ with hℓ
  have hsys := mixed_toep_system h hneg hvr (by omega) B₀ C₀ σ hB hCi hBr hCr hσ hlo hσlow hdet
  have hZc : IsConnectedSkew (twoCopy ω) := hl.isConnectedSkew_compose row2_connected
  have hZsp : (span (twoCopy ω) : ℤ) = 2 * ω.period + ω.width := span_twoCopy hl
  have hXZ : betaX (twoCopy ω) = mixRows ω := betaX_twoCopy_d_eq hl hc hph
  have hxb : ∀ x ∈ mixRows ω, x ≤ 2 * ω.period + ω.width := fun x hx => by
    rw [← hXZ] at hx
    have := ((mem_betaX_iff_Xw hZc x).mp hx).2.1
    omega
  have hYZ : betaY (twoCopy ω) = insert t ((mixCols ω s t).erase (2 * ω.period + s)) :=
    betaY_twoCopy_d_eq hl hc hph
  have hpriv : ∀ b ∈ ordBm ω, ℓ b 0 = 0 := by
    intro b hbm
    have hbi : b ∈ Finset.univ.image B₀ := by rw [hBr]; exact Finset.mem_union_right _ hbm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hbi
    have hv : (ω.width : ℤ) < B₀ i := (mem_ordBm.mp hbm).1.1
    rw [hℓ, mixedEllAt_listed h _ B₀ C₀ σ hB]
    refine mixedEll_coeff_zero_private h ω.period.toNat B₀ C₀ (fun b => B₀ b ≤ ω.width)
      (fun b c hb hc' => hneg _ ?_) hdet σ hσlow i (by omega)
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
      rcases Finset.mem_insert.mp hy with hyt' | hyin
      · exact absurd hyt' hyt
      · obtain ⟨hy1, hy2⟩ := Finset.mem_erase.mp hyin
        have := hsys y (mem_toeplitzCols_of_mem_mixCols hl hc hph hy2)
        rw [toeplitzRows_eq_mixRows hl hc hph, if_neg hy1] at this
        have hy0 : 0 ≤ y := ((mem_betaY_iff_Yw hZc y).mp
          (by rw [hYZ]; exact Finset.mem_insert_of_mem hyin)).1
        rw [hXZ]
        calc ∑ x ∈ mixRows ω, toeplitzW ℓ ω.period x * hΛ (x - y)
            = ∑ x ∈ mixRows ω, toeplitzW ℓ ω.period x * h (x - y) :=
              Finset.sum_congr rfl fun x hx => by
                rw [hag (x - y) (by have := hxb x hx; omega)]
          _ = 0 := by simpa using this)
    d hd0 (by rw [hZsp]; exact hdN)
  rw [hXZ, hZsp, htop] at hdec
  exact hdec

end Z

end SkewRibbonRecognition
