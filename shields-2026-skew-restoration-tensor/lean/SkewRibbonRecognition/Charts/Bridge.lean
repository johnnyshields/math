-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Charts/Bridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Charts/Bridge.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Charts/Bridge.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.LowerFull
import SkewRibbonPeriod.StrictArea
import SkewRibbonPeriod.LocalData

/-!
# Charts: diagonal words, local data, lower full fibers, strict area

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Marked charts and strict descent"
(`sec:charts`; `lem:diagonal-reconstruction`, `eq:height`, `prop:local-data`, `lem:lower-full`,
`lem:strict-area`).

The statements are the paper's, proved from the declarations of `SkewGluing` and the
ribbon-period package that carry the same content.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonPeriod

/-! ### Diagonal words -/

/-- **`lem:diagonal-reconstruction`.**  A finite cell set is a connected skew diagram iff it has
diagonal shape; and a connected skew diagram is determined up to translation by its span and its
two binary boundary words. -/
theorem diagonal_reconstruction :
    (∀ D : Diagram, IsConnectedSkew D ↔ HasDiagonalShape D) ∧
    ∀ {D₁ D₂ : Diagram}, IsConnectedSkew D₁ → IsConnectedSkew D₂ → span D₁ = span D₂ →
      (∀ k : ℕ, 1 ≤ k → k < span D₁ →
        bitA D₁ (minContent D₁ + k) = bitA D₂ (minContent D₂ + k)) →
      (∀ k : ℕ, 1 ≤ k → k < span D₁ →
        bitB D₁ (minContent D₁ + k) = bitB D₂ (minContent D₂ + k)) →
      ∃ v, D₂ = translate v D₁ :=
  ⟨fun _ => isConnectedSkew_iff_diagonal, fun h₁ h₂ hN hA hB => eq_translate_of_bits h₁ h₂ hN hA hB⟩

/-- The boundary words of a connected skew diagram are binary and have positive heights ending
at one: `eq:boundary-words`, `eq:height`. -/
theorem boundary_words_binary {D : Diagram} (h : IsConnectedSkew D) :
    IsBitData (span D) (fun k => bitA D (minContent D + k)) (fun k => bitB D (minContent D + k)) :=
  isBitData_of_isConnectedSkew h

/-- `eq:height`: `H_S(k) - H_S(k-1) = A_k - B_k`. -/
theorem height_step (D : Diagram) (k : ℤ) :
    height D k - height D (k - 1) = bitA D k - bitB D k := by
  unfold height bitA bitB
  ring

/-! ### Local data of a legal mark -/

/-- **`prop:local-data`**, parts (1) to (3). -/
theorem local_data {ω : MarkedInner} {D : Diagram} (h : ω.IsLegal) (hW : ω.W.Nonempty)
    (hD : IsConnectedSkew D) :
    (∃ s t : ℤ, 1 ≤ s ∧ s ≤ ω.widthZ ∧ 0 ≤ t ∧ t < ω.widthZ ∧
      contents ω.middle = Finset.Icc (minContent ω.E + s) (minContent ω.E + ω.period + t - 1) ∧
      (ω.case.IsMixed → t < s)) ∧
    ω.W = ω.fullIntersection ∧
    (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.width :=
  ⟨(local_data_mark h hW).2, (local_data_mark h hW).1.1, (local_data_windows h hD).1⟩

/-- `eq:holes`, `eq:cap-table`: the boundary words of a composition are periodic away from the
exceptional residues, with the stated initial and terminal values.  This is part (4) of
`local_data_words`; the initial and terminal values are its remaining conjuncts. -/
theorem boundary_coding {ω : MarkedInner} {D : Diagram} (h : ω.IsLegalNonempty)
    (hD : IsConnectedSkew D) {s t : ℤ} (hph : ω.IsPhases s t) :
    (PeriodWords.PeriodExcept (span (ω.compose D) - 1) ω.period.toNat
        (holesA ω.case s t) (wordA (ω.compose D)) ∧
      PeriodWords.PeriodExcept (span (ω.compose D) - 1) ω.period.toNat
        (holesB ω.case s t) (wordB (ω.compose D))) := (local_data_words h hD hph).1

/-! ### Lower full fibers -/

/-- **`lem:lower-full`**, all three parts, under `JointBelow n`.  Part (3) reads: a connected
`G` of area below `n` that has a nonrotation mate `H` of equal function has a proper
source-minimal chart, and `H` lies in its prescribed full fiber. -/
theorem lower_full_all {n : ℕ} (hJ : JointBelow n) {G : Diagram} (hG : IsConnectedSkew G)
    (hn : G.card < n) :
    (∀ χ : Chart, χ.IsSourceMinimal G → ∀ H,
      connectedClass (cellSchur G) H ↔ H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)) ∧
    (¬ HasProperChart G → ∀ H, connectedClass (cellSchur G) H → RotationMates G H) ∧
    ∀ H, connectedClass (cellSchur G) H → ¬ RotationMates G H →
      ∃ χ : Chart, χ.IsSourceMinimal G ∧ H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hl := lower_full hJ hG hn
  refine ⟨fun χ hχ H => ?_, fun hno H hH => ?_, fun H hH hnr => ?_⟩
  · rcases hl with ⟨hno, -⟩ | ⟨-, hr⟩
    · exact absurd ⟨χ, hχ.1, hχ.2.1⟩ hno
    · exact hr χ hχ H
  · rcases hl with ⟨-, hr⟩ | ⟨hr, -⟩
    · exact hr H hH
    · exact absurd hr hno
  · rcases hl with ⟨-, hr⟩ | ⟨hr, hf⟩
    · exact absurd (hr H hH) hnr
    · obtain ⟨χ, hχ⟩ := Chart.exists_isSourceMinimal hr
      exact ⟨χ, hχ, (hf χ hχ H).1 hH⟩

/-! ### Strict area -/

/-- **`lem:strict-area`.**  In a proper legal composition both factors, and every component of the
interior, have area strictly below the parent; and a Schur-equal mate of a connected diagram has
the same area. -/
theorem strict_area_all {χ : Chart} (h : χ.IsProperLegal) :
    (χ.ω.E.card < χ.parent.card ∧ χ.D.card < χ.parent.card ∧
      ∀ C ∈ edgeComponents (interior χ.parent), C.card < χ.parent.card) ∧
    ∀ {C C' : Diagram}, IsConnectedSkew C → IsConnectedSkew C' → cellSchur C = cellSchur C' →
      C.card = C'.card :=
  ⟨strict_area h, fun hC hC' he => (SkewGluing.card_eq_of_cellSchur_eq hC hC'.1 he.symm).symm⟩

end SkewRibbonRecognition
