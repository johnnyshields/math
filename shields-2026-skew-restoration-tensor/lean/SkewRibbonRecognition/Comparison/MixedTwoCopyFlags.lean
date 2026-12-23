-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedTwoCopyFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedTwoCopyFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedTwoCopyFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedTwoCopyWords
import SkewRibbonRecognition.Cofaces.TwoCopyOrdinary

/-!
# The flags of `Row₂ ∘_μ J` for a case-(d) mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: for a legal case-(d)
mark with phases `0 ≤ t < s ≤ v`, the row flag of `Z = Row₂ ∘_μ J` is
`X_Z = ⊔_{l=0..2} (l r + X_W) ⊔ ⊔_{l=0..1} (l r + B₋)` with `X_W = X_J ∩ [1, v]`,
`B₋ = X_J ∩ (v, r)`, and the column flag is
`Y_Z = ⊔_{l=0..2} (l r + C₊) ⊔ ⊔_{l=0..1} (l r + C₋) ⊔ {t, s, r + s}` with
`C₊ = (Y_J ∩ [0, v]) \ {s, t}`, `C₋ = Y_J ∩ (v, r)`.

* `mixCp`, `mem_mixCp`: the mark columns `C₊`.
* `mem_betaX_twoCopy_d`, `mem_betaY_twoCopy_d`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

/-- The mark columns of a case-(d) finer, `C₊ = (Y_J ∩ [0, v]) \ {s, t}`. -/
noncomputable def mixCp (μ : MarkedInner) (s t : ℤ) : Finset ℤ :=
  (Finset.Icc 0 (μ.width : ℤ)).filter fun k => Yw μ.E k = 1 ∧ k ≠ s ∧ k ≠ t

theorem mem_mixCp {μ : MarkedInner} {s t x : ℤ} :
    x ∈ mixCp μ s t ↔ (0 ≤ x ∧ x ≤ μ.width) ∧ Yw μ.E x = 1 ∧ x ≠ s ∧ x ≠ t := by
  unfold mixCp; rw [Finset.mem_filter, Finset.mem_Icc]

section Mixed

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

/-- **The row flag of the two-copy diagram of a case-(d) mark.** -/
theorem mem_betaX_twoCopy_d {k : ℤ} :
    k ∈ betaX (twoCopy ω) ↔ k ∈ ordBp ω ∨ k ∈ ordBm ω ∨ k - ω.period ∈ ordBp ω ∨
      k - ω.period ∈ ordBm ω ∨ k - 2 * ω.period ∈ ordBp ω := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hZ : IsConnectedSkew (twoCopy ω) := hl.isConnectedSkew_compose row2_connected
  have hspF : (span (twoCopy ω) : ℤ) = 2 * ω.period + ω.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hl, span_row2]
  have hh := fun x (h0 : 0 ≤ x) (h1 : x ≤ (ω.width : ℤ)) => mixed_Xw_high hl hc hph h0 h1
  have hX0 : Xw ω.E ω.period = 0 := by
    have := hh 0 le_rfl (by omega); rwa [add_zero, Xw_zero] at this
  rw [mem_betaX_iff_Xw hZ, hspF]
  simp only [ordBp, ordBm, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [Xw_twoCopy_d hl hc hph (by omega) h2] at h3
    by_cases hkr : k ≤ ω.period
    · rw [if_pos hkr] at h3
      by_cases hkv : k ≤ ω.width
      · exact Or.inl ⟨⟨h1, hkv⟩, h3⟩
      · by_cases hkr' : k < ω.period
        · exact Or.inr (Or.inl ⟨⟨by omega, hkr'⟩, h3⟩)
        · have : k = ω.period := by omega
          rw [this, hX0] at h3; omega
    · rw [if_neg hkr] at h3
      by_cases hkv : k - ω.period ≤ ω.width
      · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, hkv⟩, h3⟩))
      · by_cases hkr' : k - ω.period < ω.period
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, hkr'⟩, h3⟩)))
        · by_cases hk2 : k - ω.period = ω.period
          · rw [hk2, hX0] at h3; omega
          · have e := hh (k - 2 * ω.period) (by omega) (by omega)
            rw [show ω.period + (k - 2 * ω.period) = k - ω.period by ring] at e
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by rw [← e]; exact h3⟩)))
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · refine ⟨h1, by omega, ?_⟩
      rw [Xw_twoCopy_d hl hc hph (by omega) (by omega), if_pos (by omega)]; exact h3
    · refine ⟨by omega, by omega, ?_⟩
      rw [Xw_twoCopy_d hl hc hph (by omega) (by omega), if_pos (by omega)]; exact h3
    · refine ⟨by omega, by omega, ?_⟩
      rw [Xw_twoCopy_d hl hc hph (by omega) (by omega), if_neg (by omega)]; exact h3
    · refine ⟨by omega, by omega, ?_⟩
      rw [Xw_twoCopy_d hl hc hph (by omega) (by omega), if_neg (by omega)]; exact h3
    · refine ⟨by omega, by omega, ?_⟩
      rw [Xw_twoCopy_d hl hc hph (by omega) (by omega), if_neg (by omega)]
      have e := hh (k - 2 * ω.period) (by omega) (by omega)
      rw [show ω.period + (k - 2 * ω.period) = k - ω.period by ring] at e
      rw [e]; exact h3

/-- **The column flag of the two-copy diagram of a case-(d) mark.** -/
theorem mem_betaY_twoCopy_d {k : ℤ} :
    k ∈ betaY (twoCopy ω) ↔
      (k ∈ mixCp ω s t ∨ k ∈ ordCm ω ∨ k - ω.period ∈ mixCp ω s t ∨ k - ω.period ∈ ordCm ω ∨
        k - 2 * ω.period ∈ mixCp ω s t) ∨ k = t ∨ k = s ∨ k = ω.period + s := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hZ : IsConnectedSkew (twoCopy ω) := hl.isConnectedSkew_compose row2_connected
  have hspF : (span (twoCopy ω) : ℤ) = 2 * ω.period + ω.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hl, span_row2]
  have hh := fun x (h0 : 0 ≤ x) (h1 : x ≤ (ω.width : ℤ)) => mixed_Yw_high hl hc hph h0 h1
  have hYr : Yw ω.E ω.period = if t = 0 then 0 else 1 := by
    have := hh 0 le_rfl (by omega)
    rw [add_zero, Yw_zero] at this
    rw [this]
    by_cases ht : t = 0
    · rw [if_pos (Or.inr ht.symm), if_pos ht]
    · rw [if_neg (by omega), if_neg ht]
  have hm0 : ∀ x : ℤ, 0 ≤ x → x < ω.period → x % ω.period = x := fun x h0 h1 =>
    Int.emod_eq_of_lt h0 h1
  have hm1 : ∀ x : ℤ, 0 ≤ x → x < ω.period → (ω.period + x) % ω.period = x := fun x h0 h1 => by
    rw [add_comm, Int.add_emod_right]; exact Int.emod_eq_of_lt h0 h1
  have hm2 : ∀ x : ℤ, 0 ≤ x → x < ω.period → (2 * ω.period + x) % ω.period = x := fun x h0 h1 => by
    rw [show 2 * ω.period + x = x + ω.period + ω.period by ring, Int.add_emod_right,
      Int.add_emod_right]; exact Int.emod_eq_of_lt h0 h1
  rw [mem_betaY_iff_Yw hZ, hspF]
  simp only [mem_mixCp, ordCm, Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [Yw_twoCopy_d hl hc hph h1 (by omega)] at h3
    by_cases hkt : k % ω.period = t
    · rw [if_pos hkt] at h3
      have hk : k < ω.period := by by_contra hn; rw [if_neg hn] at h3; omega
      rw [hm0 k h1 hk] at hkt
      exact Or.inr (Or.inl hkt)
    rw [if_neg hkt] at h3
    by_cases hks : k % ω.period = s
    · rw [if_pos hks] at h3
      have hk : k ≤ ω.period + s := by by_contra hn; rw [if_neg hn] at h3; omega
      have e := Int.emod_add_ediv_mul k ω.period
      rw [hks] at e
      have hq0 : 0 ≤ k / ω.period := by
        by_contra hn; push_neg at hn; nlinarith
      have hq1 : k / ω.period ≤ 1 := by
        by_contra hn; push_neg at hn; nlinarith
      obtain hq | hq : k / ω.period = 0 ∨ k / ω.period = 1 := by omega
      · rw [hq] at e; exact Or.inr (Or.inr (Or.inl (by omega)))
      · rw [hq] at e; exact Or.inr (Or.inr (Or.inr (by omega)))
    rw [if_neg hks] at h3
    left
    by_cases hkr : k ≤ ω.period
    · rw [if_pos hkr] at h3
      by_cases hkv : k ≤ ω.width
      · rw [hm0 k h1 (by omega)] at hkt hks
        exact Or.inl ⟨⟨h1, hkv⟩, h3, hks, hkt⟩
      · by_cases hkr' : k < ω.period
        · exact Or.inr (Or.inl ⟨⟨by omega, hkr'⟩, h3⟩)
        · have hk : k = ω.period := by omega
          rw [hk, hYr] at h3
          have ht1 : t ≠ 0 := by by_contra hn; rw [if_pos hn] at h3; omega
          exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by rw [show k - ω.period = 0 by omega, Yw_zero], by omega, by omega⟩))
    · rw [if_neg hkr] at h3
      have hmk : k % ω.period = (k - ω.period) % ω.period := by
        rw [show k = (k - ω.period) + ω.period by ring, Int.add_emod_right]; ring_nf
      by_cases hkv : k - ω.period ≤ ω.width
      · rw [show k % ω.period = k - ω.period from by rw [show k = ω.period + (k - ω.period) by ring, hm1 _ (by omega) (by omega)]; ring] at hkt hks
        exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, hkv⟩, h3, hks, hkt⟩))
      · by_cases hkr' : k - ω.period < ω.period
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨by omega, hkr'⟩, h3⟩)))
        · by_cases hk2 : k - ω.period = ω.period
          · rw [hk2, hYr] at h3
            have ht1 : t ≠ 0 := by by_contra hn; rw [if_pos hn] at h3; omega
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by rw [show k - 2 * ω.period = 0 by omega, Yw_zero], by omega, by omega⟩)))
          · have e := hh (k - 2 * ω.period) (by omega) (by omega)
            rw [show ω.period + (k - 2 * ω.period) = k - ω.period by ring] at e
            rw [e] at h3
            have hx : ¬ (k - 2 * ω.period = s ∨ k - 2 * ω.period = t) := by
              intro hn; rw [if_pos hn] at h3; omega
            rw [if_neg hx] at h3
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, h3, by tauto, by tauto⟩)))
  · rintro ((⟨⟨h1, h2⟩, h3, h4, h5⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3, h4, h5⟩ | ⟨⟨h1, h2⟩, h3⟩ |
        ⟨⟨h1, h2⟩, h3, h4, h5⟩) | hkt | hks | hkrs)
    · refine ⟨h1, by omega, ?_⟩
      rw [Yw_twoCopy_d hl hc hph h1 (by omega), hm0 k h1 (by omega), if_neg h5, if_neg h4,
        if_pos (by omega)]
      exact h3
    · refine ⟨by omega, by omega, ?_⟩
      rw [Yw_twoCopy_d hl hc hph (by omega) (by omega), hm0 k (by omega) h2, if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
      exact h3
    · have e : k % ω.period = k - ω.period := by
        have := hm1 (k - ω.period) h1 (by omega)
        rwa [show ω.period + (k - ω.period) = k by ring] at this
      refine ⟨by omega, by omega, ?_⟩
      rw [Yw_twoCopy_d hl hc hph (by omega) (by omega), e, if_neg h5, if_neg h4]
      by_cases hk0 : k - ω.period = 0
      · rw [if_pos (by omega), show k = ω.period by omega, hYr, if_neg (by omega)]
      · rw [if_neg (by omega)]; exact h3
    · have e : k % ω.period = k - ω.period := by
        have := hm1 (k - ω.period) (by omega) (by omega)
        rwa [show ω.period + (k - ω.period) = k by ring] at this
      refine ⟨by omega, by omega, ?_⟩
      rw [Yw_twoCopy_d hl hc hph (by omega) (by omega), e, if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      exact h3
    · have e : k % ω.period = k - 2 * ω.period := by
        have := hm2 (k - 2 * ω.period) h1 (by omega)
        rwa [show 2 * ω.period + (k - 2 * ω.period) = k by ring] at this
      have e2 := hh (k - 2 * ω.period) h1 h2
      rw [show ω.period + (k - 2 * ω.period) = k - ω.period by ring] at e2
      have hkv : k - 2 * ω.period ≠ ω.width := by
        intro hv
        have hspan := Yw_span (P := ω.E) (by omega)
        rw [show (span ω.E : ℤ) = k - ω.period by omega, e2, if_neg (by omega)] at hspan
        omega
      refine ⟨by omega, by omega, ?_⟩
      rw [Yw_twoCopy_d hl hc hph (by omega) (by omega), e, if_neg h5, if_neg h4, if_neg (by omega)]
      rw [e2, if_neg (by omega)]; exact h3
    · rw [hkt]
      refine ⟨ht0, by omega, ?_⟩
      rw [Yw_twoCopy_d hl hc hph ht0 (by omega), hm0 t ht0 (by omega), if_pos rfl, if_pos (by omega)]
    · rw [hks]
      refine ⟨by omega, by omega, ?_⟩
      rw [Yw_twoCopy_d hl hc hph (by omega) (by omega), hm0 s (by omega) (by omega),
        if_neg (by omega), if_pos rfl, if_pos (by omega)]
    · rw [hkrs]
      refine ⟨by omega, by omega, ?_⟩
      rw [Yw_twoCopy_d hl hc hph (by omega) (by omega), hm1 s (by omega) (by omega),
        if_neg (by omega), if_pos rfl, if_pos (by omega)]

end Mixed

end SkewRibbonRecognition.Comparison
