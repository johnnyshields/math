/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionStarSets
import SkewRibbonRecognition.Completion.SourceReductionBridgeENonzero

/-!
# The local minors of a case-(a) finer, ordinary or empty

The three scalars `B = JT(B₊, C₊)`, `C = JT(B₋, C₋)` and `A = G₀` of
`shields-2026-skew-ribbon-recognition.tex` (`rt:principal-star`) are nonzero at an ordinary or an
empty finer (`caseA_B_ne_zero`, `caseA_C_ne_zero`, `caseA_A_ne_zero`), by the interlacing of the
cut lists.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

section CaseA3

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.HasPhases s t)

include hl hc hph

/-- **The marked weak minor** `B = JT(B₊, C₊)` is nonzero. -/
theorem caseA_B_ne_zero : jtDet hΛ (cutBp μ) (cutCp μ t) ≠ 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := caseA_phases hph
  obtain ⟨-, hY1, -, -⟩ := caseA_slots hl hc hph
  obtain ⟨hv1, -, -⟩ := mixed_heights hl
  have htY : t ∈ betaY μ.E := (mem_betaY_iff_Yw hE t).2 ⟨ht0, by omega, hY1⟩
  obtain ⟨hcard, hcount⟩ := ordinary_counts hE (q := (μ.width : ℤ) + 1) (n := t) (by omega)
    (by omega) (by simpa using hv1) htY (by omega)
  have e1 : cutBp μ = (betaX μ.E).filter (· < (μ.width : ℤ) + 1) := by
    ext x; simp [cutBp, Int.lt_add_one_iff]
  have e2 : cutCp μ t = ((betaY μ.E).filter (· < (μ.width : ℤ) + 1)).erase t := by
    ext x
    simp only [cutCp, Finset.mem_filter, Finset.mem_erase, Int.lt_add_one_iff]
    tauto
  rw [e1, e2]
  exact jtDet_ne_zero_of_interlaced _ _ hcard.symm hcount

/-- **The private minor** `C = JT(B₋, C₋)` is nonzero. -/
theorem caseA_C_ne_zero : jtDet hΛ (cutBm μ) (cutCm μ) ≠ 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := caseA_phases hph
  obtain ⟨-, hr1, -⟩ := mixed_heights hl
  have hd := caseANativeData hl hc hph
  refine jtDet_ne_zero_of_interlaced _ _ hd.hcm fun θ => ?_
  by_cases hθ : θ ≤ (μ.width : ℤ) + 1
  · have f1 : ∀ S : Finset ℤ, (∀ x ∈ S, (μ.width : ℤ) < x) → (S.filter (θ ≤ ·)) = S :=
      fun S hS => Finset.filter_true_of_mem fun x hx => by have := hS x hx; omega
    rw [f1 _ (fun x hx => (Finset.mem_filter.1 hx).2.1), f1 _ (fun x hx => (Finset.mem_filter.1 hx).2.1)]
    exact hd.hcm.symm.le
  · have h := tail_le hE (q := μ.period) (θ := θ) (by omega) (by omega) hr1
      (by omega)
    have g1 : cutBm μ = ((betaX μ.E).filter (· < μ.period)).filter ((μ.width : ℤ) < ·) := by
      ext x; simp only [cutBm, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩
    have g2 : cutCm μ = ((betaY μ.E).filter (· < μ.period)).filter ((μ.width : ℤ) < ·) := by
      ext x; simp only [cutCm, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩
    have k1 : ∀ S : Finset ℤ, (((S.filter (· < μ.period)).filter ((μ.width : ℤ) < ·)).filter
        (θ ≤ ·)) = (S.filter (· < μ.period)).filter (θ ≤ ·) := fun S => by
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h2⟩, h4⟩
      · rintro ⟨⟨h1, h2⟩, h4⟩; exact ⟨⟨⟨h1, h2⟩, by omega⟩, h4⟩
    rw [g1, g2, k1, k1]
    exact h

/-- **The normalizing coefficient** `A = G₀ = JT(B₊ ∪ {s}, C₊ ∪ {t})` is nonzero. -/
theorem caseA_A_ne_zero :
    jtDet hΛ (insert s (cutBp μ)) (insert t (cutCp μ t)) ≠ 0 := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := caseA_phases hph
  obtain ⟨hX1, hY1, -, -⟩ := caseA_slots hl hc hph
  obtain ⟨hv1, -, -⟩ := mixed_heights hl
  have htY : t ∈ betaY μ.E := (mem_betaY_iff_Yw hE t).2 ⟨ht0, by omega, hY1⟩
  have hsX : s ∉ betaX μ.E := fun hm => by
    have := ((mem_betaX_iff_Xw hE s).1 hm).2.2; omega
  have hsB : s ∉ cutBp μ := fun hm => hsX (Finset.mem_filter.1 hm).1
  have htC : t ∉ cutCp μ t := fun hm => (Finset.mem_filter.1 hm).2.2 rfl
  have e2 : insert t (cutCp μ t) = (betaY μ.E).filter (· < (μ.width : ℤ) + 1) := by
    ext x
    simp only [cutCp, Finset.mem_insert, Finset.mem_filter, Int.lt_add_one_iff]
    constructor
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨htY, by omega⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x = t
      · exact Or.inl hx
      · exact Or.inr ⟨h1, h2, hx⟩
  have e1 : cutBp μ = (betaX μ.E).filter (· < (μ.width : ℤ) + 1) := by
    ext x; simp [cutBp, Int.lt_add_one_iff]
  have hc1 := hwd_eq_card hE (k := μ.width) (by omega) (by omega)
  rw [hv1] at hc1
  have hcard : (insert s (cutBp μ)).card = (insert t (cutCp μ t)).card := by
    rw [e2, Finset.card_insert_of_notMem hsB, e1]
    have : (betaY μ.E).filter (· < (μ.width : ℤ) + 1) = (betaY μ.E).filter (· ≤ (μ.width : ℤ)) := by
      ext x; simp [Int.lt_add_one_iff]
    rw [this]
    have : (betaX μ.E).filter (· < (μ.width : ℤ) + 1) = (betaX μ.E).filter (· ≤ (μ.width : ℤ)) := by
      ext x; simp [Int.lt_add_one_iff]
    rw [this]
    omega
  refine jtDet_ne_zero_of_interlaced _ _ hcard fun θ => ?_
  rw [e2]
  by_cases hθ : 1 ≤ θ
  · have h := tail_le hE (q := (μ.width : ℤ) + 1) (θ := θ) (by omega) (by omega)
      (by simpa using hv1) hθ
    rw [← e1] at h
    calc _ ≤ ((cutBp μ).filter (θ ≤ ·)).card := by rw [← e1] at *; exact h
      _ ≤ _ := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
        exact ⟨Or.inr hx.1, hx.2⟩
  · have f1 : ∀ S : Finset ℤ, (∀ x ∈ S, 0 ≤ x) → (S.filter (θ ≤ ·)) = S :=
      fun S hS => Finset.filter_true_of_mem fun x hx => by have := hS x hx; omega
    rw [f1 _ (fun x hx => ((mem_betaY_iff_Yw hE x).1 (Finset.mem_filter.1 hx).1).1),
      f1 _ (fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · omega
        · have := ((mem_betaX_iff_Xw hE x).1 (Finset.mem_filter.1 hx).1).1; omega)]
    have hcard' := hcard
    rw [e2] at hcard'
    exact hcard'.symm.le

end CaseA3

end SkewRibbonRecognition
