/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionStarCaseA

/-!
# The beta sets of the composed source, ordinary or empty finer

The bridge of `SourceReductionBridgeESets` for a case-(a) finer with phases `(s, t)`, ordinary or
empty: `X_E = I_M ∪ (r X_V + s)`, `Y_E = C_M ∪ (r Y_V + t)` (`caseA_betaX_eq`, `caseA_betaY_eq`),
and the cuts are native data (`caseANativeData`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

section CaseA

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.HasPhases s t)
  {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hV

/-- **The row beta set of the actual source.**  `X_E = I_M ∪ (r X_V + s)`. -/
theorem caseA_betaX_eq :
    betaX (μ.compose V) =
      chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ)) (2 * span V + 1) ∪
        (betaX V).image (fun x => x * μ.period + s) := by
  ext k
  rw [caseA_rows_iff hl hc hph hV, Finset.mem_union, mem_chainUnion_native,
    Finset.mem_image]
  obtain ⟨hs1, hsv, ht0, htv⟩ := caseA_phases hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨q, hq, b, hb, hbr, hqb, rfl⟩)
    · exact Or.inr ⟨x, hx, rfl⟩
    · by_cases hbv : b ≤ μ.width
      · exact Or.inl (Or.inl ⟨q, hq, b, Finset.mem_filter.2 ⟨hb, hbv⟩, rfl⟩)
      · have hqm : q < span V := by
          rcases hqb with h | h
          · exact_mod_cast h
          · omega
        exact Or.inl (Or.inr ⟨q, hqm, b,
          Finset.mem_filter.2 ⟨hb, by omega, hbr⟩, rfl⟩)
  · rintro ((⟨q, hq, b, hb, rfl⟩ | ⟨q, hq, b, hb, rfl⟩) | ⟨x, hx, rfl⟩)
    · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      exact Or.inr ⟨q, hq, b, hb1, by omega, Or.inr hb2, rfl⟩
    · obtain ⟨hb1, hb2, hb3⟩ := Finset.mem_filter.1 hb
      exact Or.inr ⟨q, hq.le, b, hb1, hb3, Or.inl (by exact_mod_cast hq), rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩

/-- **The column beta set of the actual source.**  `Y_E = C_M ∪ (r Y_V + t)`. -/
theorem caseA_betaY_eq :
    betaY (μ.compose V) =
      chainUnion (nativeBlock μ.period (cutCp μ t) (cutCm μ)) (2 * span V + 1) ∪
        (betaY V).image (fun y => y * μ.period + t) := by
  ext k
  rw [caseA_cols_iff hl hc hph hV, Finset.mem_union, mem_chainUnion_native,
    Finset.mem_image]
  obtain ⟨hs1, hsv, ht0, htv⟩ := caseA_phases hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨q, hq, c, hc', hcr, hct, hqc, rfl⟩)
    · exact Or.inr ⟨y, hy, rfl⟩
    · by_cases hcv : c ≤ μ.width
      · exact Or.inl (Or.inl ⟨q, hq, c, Finset.mem_filter.2 ⟨hc', hcv, hct⟩, rfl⟩)
      · have hqm : q < span V := by
          rcases hqc with h | h
          · exact_mod_cast h
          · omega
        exact Or.inl (Or.inr ⟨q, hqm, c,
          Finset.mem_filter.2 ⟨hc', by omega, hcr⟩, rfl⟩)
  · rintro ((⟨q, hq, c, hc', rfl⟩ | ⟨q, hq, c, hc', rfl⟩) | ⟨y, hy, rfl⟩)
    · obtain ⟨hb1, hb2, hb3⟩ := Finset.mem_filter.1 hc'
      exact Or.inr ⟨q, hq, c, hb1, by omega, hb3, Or.inr hb2, rfl⟩
    · obtain ⟨hb1, hb2, hb3⟩ := Finset.mem_filter.1 hc'
      exact Or.inr ⟨q, hq.le, c, hb1, hb3, by omega, Or.inl (by exact_mod_cast hq), rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩

end CaseA

section CaseA2

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.HasPhases s t)

include hl hc hph

/-- **The cuts of an ordinary finer are native data.** -/
theorem caseANativeData :
    NativeData μ.period μ.width (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := caseA_phases hph
  obtain ⟨-, hY1, -, -⟩ := caseA_slots hl hc hph
  obtain ⟨hv1, hr1, -⟩ := mixed_heights hl
  have hXpos : ∀ x ∈ betaX μ.E, 1 ≤ x := fun x hx => ((mem_betaX_iff_Xw hE x).1 hx).1
  have hYnn : ∀ x ∈ betaY μ.E, 0 ≤ x := fun x hx => ((mem_betaY_iff_Yw hE x).1 hx).1
  have htY : t ∈ betaY μ.E := (mem_betaY_iff_Yw hE t).2 ⟨ht0, by omega, hY1⟩
  have e1 := hwd_eq_card hE (k := μ.width) (by omega) (by omega)
  have e2 := hwd_eq_card hE (k := μ.period - 1) (by omega) (by omega)
  rw [hv1] at e1
  rw [hr1, card_filter_split (betaY μ.E) (a := μ.width) (b := μ.period - 1) (by omega),
    card_filter_split (betaX μ.E) (a := μ.width) (b := μ.period - 1) (by omega)] at e2
  have hcp : (cutCp μ t).card = (cutBp μ).card := by
    have : cutCp μ t = ((betaY μ.E).filter (· ≤ (μ.width : ℤ))).erase t := by
      ext c; simp only [cutCp, Finset.mem_filter, Finset.mem_erase]; tauto
    rw [this, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨htY, by omega⟩)]
    unfold cutBp
    omega
  have hcm : (cutCm μ).card = (cutBm μ).card := by
    have a1 : cutCm μ = (betaY μ.E).filter (fun c => (μ.width : ℤ) < c ∧ c ≤ μ.period - 1) := by
      ext c; simp only [cutCm, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
        exact ⟨h1, h2, by omega⟩
    have a2 : cutBm μ = (betaX μ.E).filter (fun c => (μ.width : ℤ) < c ∧ c ≤ μ.period - 1) := by
      ext c; simp only [cutBm, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2, h3⟩ <;>
        exact ⟨h1, h2, by omega⟩
    rw [a1, a2]
    omega
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, hcp.symm, hcm.symm⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact ⟨by linarith [hXpos x h1], h2⟩
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hx
    exact ⟨h2, by omega⟩
  · intro x hx
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hx
    exact ⟨hYnn x h1, h2⟩
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hx
    exact ⟨h2, by omega⟩

end CaseA2

end SkewRibbonRecognition
