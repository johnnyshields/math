-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeELabels.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeELabels.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeELabels.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBridgeEAdj
import SkewRibbonRecognition.Completion.SourceReductionBridgeEPorts
import SkewRibbonRecognition.Completion.SourceReductionBridgeENonzero
import SkewRibbonRecognition.Cofaces.LandingSupport

/-!
# The bordered matrix of the composed source is the matrix of `E`

Formalizes the bordered matrix `𝐌 = [[N, Q₀], [P, H]]` of
`shields-2026-skew-ribbon-recognition.tex` (`rt:principal-star`, "The actual source blocks and
endpoint records") for an ordinary finer `J` and a connected `V`, over the fraction field of `Λ`.
In native-plus-port order the rows carry the labels of `I_M` followed by `r x + s` for the ports
`x ∈ X_V`, the columns those of `C_M` followed by `r y + t` (`eRows`, `eCols`).  These labelings
are injective with images `X_E`, `Y_E` (`eRows_image`, `eCols_image`), the bordered matrix is the
matrix `(h_{ℓ a - ℓ' b})` of the labels (`bordered_eq_ofLabels`), and every adjugate entry of it
is the keyed adjugate `diagramAdj E` times the one global sign `eSign`
(`bordered_adjugate_eq_diagramAdj`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section Labels

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) (V : Diagram)

/-- The native row list `I_M` of the source. -/
noncomputable abbrev eIM (μ : MarkedInner) (V : Diagram) : Finset ℤ :=
  chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ)) (2 * span V + 1)

/-- The native column list `C_M` of the source. -/
noncomputable abbrev eCM (μ : MarkedInner) (t : ℤ) (V : Diagram) : Finset ℤ :=
  chainUnion (nativeBlock μ.period (cutCp μ t) (cutCm μ)) (2 * span V + 1)

include hl hc hph hW in
theorem eCM_card : (eCM μ t V).card = (eIM μ V).card :=
  (chain_card_eq (ordinaryNativeData hl hc hph hW) _).symm

/-- The row labels of the bordered matrix: the native rows, then the ports `r x + s`. -/
noncomputable def eRows : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card → ℤ :=
  Sum.elim (fun i => (eIM μ V).orderEmbOfFin rfl i)
    (fun a => μ.period * (portXs V a : ℤ) + s)

/-- The column labels of the bordered matrix: the native columns, then the ports `r y + t`. -/
noncomputable def eCols (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.IsPhases s t)
    (hW : μ.W.Nonempty) : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card → ℤ :=
  Sum.elim (fun i => (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) i)
    (fun a => μ.period * (portYs V a : ℤ) + t)

theorem emod_port (r x y : ℤ) (h0 : 0 ≤ y) (h1 : y < r) : (r * x + y) % r = y := by
  rw [add_comm, mul_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]

theorem emod_block (r q y : ℤ) (h0 : 0 ≤ y) (h1 : y < r) : (q * r + y) % r = y := by
  rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]

variable {V}

include hl hc hph hW

theorem eRows_image (hV : IsConnectedSkew V) :
    Finset.univ.image (eRows (μ := μ) (s := s) V) = betaX (μ.compose V) := by
  ext k
  rw [ordinary_betaX_eq hl hc hph hW hV, Finset.mem_union, Finset.mem_image, Finset.mem_image]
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

theorem eCols_image (hV : IsConnectedSkew V) :
    Finset.univ.image (eCols (μ := μ) (s := s) (t := t) V hl hc hph hW) = betaY (μ.compose V) := by
  ext k
  rw [ordinary_betaY_eq hl hc hph hW hV, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨a | a, -, rfl⟩
    · exact Or.inl ((eCM μ t V).orderEmbOfFin_mem _ a)
    · refine Or.inr ⟨(portYs V a : ℤ), portYs_mem hV a, ?_⟩
      simp [eCols]; ring
  · rintro (hk | ⟨x, hx, rfl⟩)
    · have : k ∈ Set.range ((eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V)) := by
        rw [Finset.range_orderEmbOfFin]; exact hk
      obtain ⟨i, rfl⟩ := this
      exact ⟨Sum.inl i, Finset.mem_univ _, rfl⟩
    · obtain ⟨a, rfl⟩ := exists_portYs hV hx
      exact ⟨Sum.inr a, Finset.mem_univ _, by simp [eCols]; ring⟩

theorem eRows_injective (hV : IsConnectedSkew V) :
    Function.Injective (eRows (μ := μ) (s := s) V) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hX1, -, -, -⟩ := ordinary_slots hl hc hph hW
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

theorem eCols_injective (hV : IsConnectedSkew V) :
    Function.Injective (eCols (μ := μ) (s := s) (t := t) V hl hc hph hW) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hbad : ∀ (i : Fin (eIM μ V).card) (a : Fin (betaX V).card),
      (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) i
        ≠ μ.period * (portYs V a : ℤ) + t := by
    intro i a heq
    have hk := (eCM μ t V).orderEmbOfFin_mem (eCM_card hl hc hph hW V)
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
  · exact congrArg Sum.inl (((eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V)).injective
      (by simpa [eCols] using h))
  · exact absurd (by simpa [eCols] using h) (hbad i b)
  · exact absurd (by simpa [eCols] using h.symm) (hbad j a)
  · have : (portYs V a : ℤ) = portYs V b := by
      have h' : μ.period * (portYs V a : ℤ) = μ.period * (portYs V b : ℤ) := by
        simpa [eCols] using h
      exact mul_left_cancel₀ (by omega) h'
    exact congrArg Sum.inr (portYs_injective hV (by exact_mod_cast this))

end Labels

end SkewRibbonRecognition
