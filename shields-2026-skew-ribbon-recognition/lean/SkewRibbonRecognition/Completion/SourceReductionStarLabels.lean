/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionStarNonzero

/-!
# The bordered matrix of the composed source, ordinary or empty finer

The labelings `eRows`, `cCols` of the bordered matrix `𝐌 = [[N, Q₀], [P, H]]` of
`shields-2026-skew-ribbon-recognition.tex` (`rt:principal-star`) for a case-(a) finer with phases
`(s, t)`, ordinary or empty, are injective with images `X_E`, `Y_E` (`cRows_image`, `cCols_image`,
`cRows_injective`, `cCols_injective`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section Labels

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.HasPhases s t)
  (V : Diagram)

include hl hc hph in
theorem cCM_card : (eCM μ t V).card = (eIM μ V).card :=
  (chain_card_eq (caseANativeData hl hc hph) _).symm

/-- The column labels of the bordered matrix: the native columns, then the ports `r y + t`. -/
noncomputable def cCols (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.HasPhases s t) :
    (Fin (eIM μ V).card) ⊕ Fin (betaX V).card → ℤ :=
  Sum.elim (fun i => (eCM μ t V).orderEmbOfFin (cCM_card hl hc hph V) i)
    (fun a => μ.period * (portYs V a : ℤ) + t)

variable {V}

include hl hc hph

theorem cRows_image (hV : IsConnectedSkew V) :
    Finset.univ.image (eRows (μ := μ) (s := s) V) = betaX (μ.compose V) := by
  ext k
  rw [caseA_betaX_eq hl hc hph hV, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨a | a, -, rfl⟩
    · exact Or.inl ((eIM μ V).orderEmbOfFin_mem rfl a)
    · refine Or.inr ⟨(portXs V a : ℤ), portXs_mem hV a, ?_⟩
      simp [eRows]; ring
  · rintro (hk | ⟨x, hx, rfl⟩)
    · have : k ∈ Set.range ((eIM μ V).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hk
      obtain ⟨i, rfl⟩ := this
      exact ⟨Sum.inl i, Finset.mem_univ _, rfl⟩
    · obtain ⟨a, rfl⟩ := exists_portXs hV hx
      exact ⟨Sum.inr a, Finset.mem_univ _, by simp [eRows]; ring⟩

theorem cCols_image (hV : IsConnectedSkew V) :
    Finset.univ.image (cCols (μ := μ) (s := s) (t := t) V hl hc hph) = betaY (μ.compose V) := by
  ext k
  rw [caseA_betaY_eq hl hc hph hV, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨a | a, -, rfl⟩
    · exact Or.inl ((eCM μ t V).orderEmbOfFin_mem _ a)
    · refine Or.inr ⟨(portYs V a : ℤ), portYs_mem hV a, ?_⟩
      simp [cCols]; ring
  · rintro (hk | ⟨x, hx, rfl⟩)
    · have : k ∈ Set.range ((eCM μ t V).orderEmbOfFin (cCM_card hl hc hph V)) := by
        rw [Finset.range_orderEmbOfFin]; exact hk
      obtain ⟨i, rfl⟩ := this
      exact ⟨Sum.inl i, Finset.mem_univ _, rfl⟩
    · obtain ⟨a, rfl⟩ := exists_portYs hV hx
      exact ⟨Sum.inr a, Finset.mem_univ _, by simp [cCols]; ring⟩

theorem cRows_injective (hV : IsConnectedSkew V) :
    Function.Injective (eRows (μ := μ) (s := s) V) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := caseA_phases hph
  obtain ⟨hX1, -, -, -⟩ := caseA_slots hl hc hph
  have hsX : s ∉ betaX μ.E := fun hm => by
    have := ((mem_betaX_iff_Xw hE s).1 hm).2.2; omega
  have hbad : ∀ (i : Fin (eIM μ V).card) (a : Fin (betaX V).card),
      (eIM μ V).orderEmbOfFin rfl i ≠ μ.period * (portXs V a : ℤ) + s := by
    intro i a heq
    have hk := (eIM μ V).orderEmbOfFin_mem rfl i
    rw [mem_chainUnion_native] at hk
    rw [heq] at hk
    rcases hk with ⟨q, hq, b, hb, hk⟩ | ⟨q, hq, b, hb, hk⟩
    · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      have := congrArg (· % μ.period) hk
      rw [emod_port μ.period _ s (by omega) (by omega),
        emod_block μ.period _ b (by have := ((mem_betaX_iff_Xw hE b).1 hb1).1; omega) (by omega)] at this
      exact hsX (this ▸ hb1)
    · obtain ⟨hb1, hb2, hb3⟩ := Finset.mem_filter.1 hb
      have := congrArg (· % μ.period) hk
      rw [emod_port μ.period _ s (by omega) (by omega),
        emod_block μ.period _ b (by have := ((mem_betaX_iff_Xw hE b).1 hb1).1; omega) hb3] at this
      exact hsX (this ▸ hb1)
  rintro (i | a) (j | b) h
  · exact congrArg Sum.inl (((eIM μ V).orderEmbOfFin rfl).injective (by simpa [eRows] using h))
  · exact absurd (by simpa [eRows] using h) (hbad i b)
  · exact absurd (by simpa [eRows] using h.symm) (hbad j a)
  · have : (portXs V a : ℤ) = portXs V b := by
      have h' : μ.period * (portXs V a : ℤ) = μ.period * (portXs V b : ℤ) := by
        simpa [eRows] using h
      exact mul_left_cancel₀ (by omega) h'
    exact congrArg Sum.inr (portXs_injective hV (by exact_mod_cast this))

theorem cCols_injective (hV : IsConnectedSkew V) :
    Function.Injective (cCols (μ := μ) (s := s) (t := t) V hl hc hph) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := caseA_phases hph
  have hbad : ∀ (i : Fin (eIM μ V).card) (a : Fin (betaX V).card),
      (eCM μ t V).orderEmbOfFin (cCM_card hl hc hph V) i
        ≠ μ.period * (portYs V a : ℤ) + t := by
    intro i a heq
    have hk := (eCM μ t V).orderEmbOfFin_mem (cCM_card hl hc hph V)
      i
    rw [mem_chainUnion_native] at hk
    rw [heq] at hk
    rcases hk with ⟨q, hq, b, hb, hk⟩ | ⟨q, hq, b, hb, hk⟩
    · obtain ⟨hb1, hb2, hb3⟩ := Finset.mem_filter.1 hb
      have := congrArg (· % μ.period) hk
      rw [emod_port μ.period _ t (by omega) (by omega),
        emod_block μ.period _ b (((mem_betaY_iff_Yw hE b).1 hb1).1) (by omega)] at this
      exact hb3 this.symm
    · obtain ⟨hb1, hb2, hb3⟩ := Finset.mem_filter.1 hb
      have := congrArg (· % μ.period) hk
      rw [emod_port μ.period _ t (by omega) (by omega),
        emod_block μ.period _ b (((mem_betaY_iff_Yw hE b).1 hb1).1) hb3] at this
      omega
  rintro (i | a) (j | b) h
  · exact congrArg Sum.inl (((eCM μ t V).orderEmbOfFin (cCM_card hl hc hph V)).injective
      (by simpa [cCols] using h))
  · exact absurd (by simpa [cCols] using h) (hbad i b)
  · exact absurd (by simpa [cCols] using h.symm) (hbad j a)
  · have : (portYs V a : ℤ) = portYs V b := by
      have h' : μ.period * (portYs V a : ℤ) = μ.period * (portYs V b : ℤ) := by
        simpa [cCols] using h
      exact mul_left_cancel₀ (by omega) h'
    exact congrArg Sum.inr (portYs_injective hV (by exact_mod_cast this))

end Labels

end SkewRibbonRecognition
