-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CoincidentParts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CoincidentParts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CoincidentParts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.MixedRegroupWire
import SkewRibbonPeriod.Reduction.ReaderFrame
import SkewRibbonPeriod.Reduction.HeightChain
import SkewRibbonPeriod.Reduction.LowCornerHeights

/-!
# The two coincident entry statements, from their parts

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`; `lem:coincident-width`, `lem:mark-pair`, `lem:one-coincident-entry`,
`prop:two-coincident`, `prop:one-coincident`, `eq:all-coincident-clocks`).

The entry statements `TwoCoincidentEntryStatement` and `CoincidentEntryOfRibbon` hand the reader a
coincident source `S` with `ReaderData` and a clock equation.  The proofs of `prop:two-coincident`
and `prop:one-coincident` assemble that data from four separate inputs, which are named here, on
one source `S` tied to the comparison by `CoincidentSource`: `S` is the coincident parent up to
translation and whole antitransposition, in the frame of the reader.

* `OneCoincidentFrame` (`lem:one-coincident-entry`) and `TwoCoincidentSplit`
  (`lem:coincident-width`, `lem:mark-pair` and the paragraph after it) produce the source in its
  frame, or for two coincident marks with copy count `μ ≥ 2` the line factor of the outer;
* `CoincidentCoreChain` (`lem:coincident-width`, zero-offset descent) says the core of the source
  is reached from a ribbon by zero-offset ordinary factors of product `g` and width digit sum `u`;
* `CoincidentMarkedClass` (`lem:mark-pair`, `lem:one-coincident-entry`) is the single class of
  the internal marked components;
* `CoincidentClock` (`eq:all-coincident-clocks`) is the clock equation the original counterpart
  supplies on the source.

Proved here: the whole `𝒫(g, u)` from the chain and grouping (`hasPHeights_of_core_chain`),
the low corner from `𝒫(g, u)` (`lowCorner_of_hasPHeights`), the span `L g + u` and the
`A g`-periodic words from the frame (`ReaderFrame.toReaderData`), and the two entry statements
from the four inputs (`twoCoincidentEntry_of_parts`, `coincidentEntryOfRibbon_of_parts`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- `S` is `P` up to translation and whole antitransposition. -/
def IsTransportOf (S P : Diagram) : Prop :=
  ∃ t : ℤ × ℤ, S = translate t P ∨ S = translate t (antitranspose P)

section

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart}

/-- The case of `lem:one-coincident-entry`: both marks positive, exactly one coincident, and on
the finer coincident side a line source outer and a ribbon fine outer. -/
def OneCoincidentCase (_c : Comparison n F H χ χ') : Prop :=
  markKind χ.ω ≠ .empty ∧ markKind χ'.ω ≠ .empty ∧
    (markKind χ.ω = .coincident ∨ markKind χ'.ω = .coincident) ∧
    ¬ (markKind χ.ω = .coincident ∧ markKind χ'.ω = .coincident) ∧
    (markKind χ'.ω = .coincident → IsLine χ.D ∧ interior χ'.D = ∅)

/-- The cases of `prop:two-coincident` and `prop:one-coincident`. -/
def CoincidentCase (c : Comparison n F H χ χ') : Prop :=
  OneCoincidentCase c ∨ (markKind χ.ω = .coincident ∧ markKind χ'.ω = .coincident)

/-- **The coincident source of the comparison, in the frame of the reader.**  `S` is the
coincident parent up to translation and whole antitransposition, carrying the frame of
`lem:coincident-reader`; its period is `A g` and the other original period is `B g`, and the
coincident original mark has width `u`. -/
structure CoincidentSource (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ) : Prop where
  frame : ReaderFrame S χS A B g u m j k L r
  side : (markKind χ.ω = .coincident ∧ IsTransportOf S F ∧ χ.period = ((A * g : ℕ) : ℤ) ∧
      χ'.period = ((B * g : ℕ) : ℤ) ∧ χ.ω.width = u) ∨
    (markKind χ'.ω = .coincident ∧ IsTransportOf S H ∧ χ'.period = ((A * g : ℕ) : ℤ) ∧
      χ.period = ((B * g : ℕ) : ℤ) ∧ χ'.ω.width = u)

end

/-- **`lem:one-coincident-entry`, the frame.**  With exactly one positive coincident mark, the
coincident source lies in the ordinary-(a) row frame of the reader: `2 ≤ u < g`, the other width
`u + k g`, row outers, `L = m A = j B + k`, `r = L - B`. -/
def OneCoincidentFrame : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    OneCoincidentCase c → ∃ (S : Diagram) (χS : Chart) (A B g u m j k L r : ℕ),
      CoincidentSource c S χS A B g u m j k L r

/-- **`lem:coincident-width` with `lem:mark-pair`, two coincident marks, the split.**  For copy
count `μ ≥ 2` the original source outer splits as `D₁ ∘_∅ V_B` with `B p = A q`; for `μ = 1` the
larger-period source lies in the frame of the reader with `L = A B`, `m = B`. -/
def TwoCoincidentSplit : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    markKind χ.ω = .coincident → markKind χ'.ω = .coincident →
    (∃ A B : ℕ, 2 ≤ A ∧ 2 ≤ B ∧ (B : ℤ) * χ.period = A * χ'.period ∧
      ((∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
        χ.D = translate v ((emptyMarkH (rowCells 0 (B : ℤ))).compose D₁)) ∨
      (∃ (D₁ : Diagram) (v : ℤ × ℤ), IsConnectedSkew D₁ ∧ interior D₁ = ∅ ∧ 2 ≤ D₁.card ∧
        χ.D = translate v ((emptyMarkH (antitranspose (rowCells 0 (B : ℤ)))).compose D₁)))) ∨
    ∃ (S : Diagram) (χS : Chart) (A B g u m j k L r : ℕ),
      CoincidentSource c S χS A B g u m j k L r

/-- **`lem:coincident-width`, zero-offset descent.**  The core of the coincident source is reached
from a ribbon by legal zero-offset ordinary factors; the product `D₀` of their periods divides `g`
and the digit sum of their widths is `u`. -/
def CoincidentCoreChain : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r →
      ∃ D₀ : ℕ, D₀ ∣ g ∧ ZeroOffsetChain (coreDiagram S) D₀ u

/-- **The single marked class** (`lem:mark-pair`, `lem:one-coincident-entry`): every internal
marked band of the coincident source carries components of one Schur class. -/
def CoincidentMarkedClass : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → SingleMarkedClass S g u L

/-- **The original clock** (`eq:all-coincident-clocks`): the original counterpart supplies one of
the three whole equations on the coincident source. -/
def CoincidentClock : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → CoincidentCase c →
    CoincidentSource c S χS A B g u m j k L r → ClockEquation S B g r

/-- The heights clause of `lem:coincident-width` on the coincident source. -/
theorem coincident_heights (hCh : CoincidentCoreChain) {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {S : Diagram} {χS : Chart} {A B g u m j k L r : ℕ}
    (hnd : ¬ c.q ∣ c.p) (hcase : CoincidentCase c)
    (hS : CoincidentSource c S χS A B g u m j k L r) :
    HasPHeights S g u := by
  have hSc : IsConnectedSkew S := by
    obtain ⟨⟨hD, -, -, hω⟩, ⟨t, rfl⟩, -⟩ := hS.frame.minimal
    exact isConnectedSkew_translate t (hω.isConnectedSkew_compose hD)
  obtain ⟨D₀, hdvd, hch⟩ := hCh c S χS A B g u m j k L r hnd hcase hS
  exact hasPHeights_of_core_chain hSc hch hdvd (by have := hS.frame.width_lt; omega)
    hS.frame.width_lt hS.frame.span_eq

/-- **`ReaderData` and the clock on the coincident source**, from the chain, the marked class and
the clock. -/
theorem readerData_of_source (hCh : CoincidentCoreChain) (hMC : CoincidentMarkedClass)
    (hCl : CoincidentClock) {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {S : Diagram} {χS : Chart} {A B g u m j k L r : ℕ}
    (hnd : ¬ c.q ∣ c.p) (hcase : CoincidentCase c)
    (hS : CoincidentSource c S χS A B g u m j k L r) :
    ReaderData S χS A B g u m j k L r ∧ ClockEquation S B g r := by
  have hH := coincident_heights hCh c hnd hcase hS
  exact ⟨hS.frame.toReaderData hH (lowCorner_of_hasPHeights hH hS.frame.width_lt)
    (hMC c S χS A B g u m j k L r hnd hcase hS), hCl c S χS A B g u m j k L r hnd hcase hS⟩

/-- **`lem:one-coincident-entry` with the clock**, from its four parts. -/
theorem coincidentEntryOfRibbon_of_parts (hF : OneCoincidentFrame) (hCh : CoincidentCoreChain)
    (hMC : CoincidentMarkedClass) (hCl : CoincidentClock) : CoincidentEntryOfRibbon := by
  intro n F H χ χ' c hnd he he' hcoin hnot hline
  have hcase : OneCoincidentCase c := ⟨he, he', hcoin, hnot, hline⟩
  obtain ⟨S, χS, A, B, g, u, m, j, k, L, r, hS⟩ := hF c hnd hcase
  exact ⟨S, χS, A, B, g, u, m, j, k, L, r,
    readerData_of_source hCh hMC hCl c hnd (Or.inl hcase) hS⟩

/-- **`lem:coincident-width` with `lem:mark-pair`**, from the split and the three source inputs. -/
theorem twoCoincidentEntry_of_parts (hT : TwoCoincidentSplit) (hCh : CoincidentCoreChain)
    (hMC : CoincidentMarkedClass) (hCl : CoincidentClock) : TwoCoincidentEntryStatement := by
  intro n F H χ χ' c hnd hk hk'
  rcases hT c hnd hk hk' with h | ⟨S, χS, A, B, g, u, m, j, k, L, r, hS⟩
  · exact Or.inl h
  · exact Or.inr ⟨S, χS, A, B, g, u, m, j, k, L, r,
      readerData_of_source hCh hMC hCl c hnd (Or.inr ⟨hk, hk'⟩) hS⟩

/-- **`thm:reduction`**, with the two coincident entry statements replaced by their five parts. -/
theorem reduction_of_coincident_parts (hAR : AlignedReconstruction) (hRC : RibbonClassification)
    (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hCh : CoincidentCoreChain)
    (hMC : CoincidentMarkedClass) (hCl : CoincidentClock) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_entries hAR hRC regroupMixed hEmp hZ1 hZ2
    (twoCoincidentEntry_of_parts hT hCh hMC hCl)
    (coincidentEntryOfRibbon_of_parts hF hCh hMC hCl) hSync c

end SkewRibbonPeriod
