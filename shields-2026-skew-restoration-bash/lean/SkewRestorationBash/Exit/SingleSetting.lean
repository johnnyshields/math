/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SingleAnchorWordHandoff
import SkewRestorationBash.Exit.SingleTopology
import SkewRestorationBash.Exit.SingleBand

/-!
# The current common grid of an anchored exterior word

A marked anchor `ω` of period `p` places the grids of the exterior word at the multiples `j p` of the
period from the minimal content of the parent `H`.  The actual proper forest of `H` is the family of
connected components of its interior (`edgeComponents (interior H)`).  A component *begins at the
grid `j`* when its minimal content is `minContent H + j p`, the placement used by
`SingleAnchorExteriorReturnOn`: a component `Y` of the interior of `H` that is the composition of the
anchor with a head `B` sits at `minContent Y = minContent H + j p`.

A *current head at the grid `j`* is a component of the forest beginning there; its span is the span
of the head, and its *whole* is its Schur function.  The *greatest current span* is the largest span
among them, and the *greatest heads* are those attaining it.  The multiset of their wholes, with
multiplicity, is what the current-grid head inventory recovers from the original whole.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

open Classical in
/-- The current heads of the parent `H` at the grid `j` of the anchor `ω`: the components of the
actual proper forest beginning at `minContent H + j p`. -/
noncomputable def currentHeads (ω : MarkedInner) (H : Diagram) (j : ℕ) : Finset Diagram :=
  (edgeComponents (SkewRibbonPeriod.interior H)).filter fun Y =>
    minContent Y = minContent H + (j : ℤ) * ω.period

/-- The greatest span of a current head at the grid `j`. -/
noncomputable def greatestHeadSpan (ω : MarkedInner) (H : Diagram) (j : ℕ) : ℕ :=
  (currentHeads ω H j).sup span

open Classical in
/-- The wholes, with multiplicity, of the current heads of greatest span. -/
noncomputable def greatestHeadWholes (ω : MarkedInner) (H : Diagram) (j : ℕ) : Multiset Lambda :=
  (((currentHeads ω H j).filter fun Y => span Y = greatestHeadSpan ω H j).val).map cellSchur

theorem mem_currentHeads {ω : MarkedInner} {H Y : Diagram} {j : ℕ} :
    Y ∈ currentHeads ω H j ↔ Y ∈ edgeComponents (SkewRibbonPeriod.interior H) ∧
      minContent Y = minContent H + (j : ℤ) * ω.period := by
  classical
  unfold currentHeads
  exact Finset.mem_filter

theorem span_le_greatestHeadSpan {ω : MarkedInner} {H Y : Diagram} {j : ℕ}
    (hY : Y ∈ currentHeads ω H j) : span Y ≤ greatestHeadSpan ω H j :=
  Finset.le_sup (f := span) hY

/-- The greatest current span across the two directed ends of the parent: the end read along the
anchor `ω` and the end read along its half-turn.  This takes "the two ends" of the inventory to be
the two directed readings of one parent; the paper's "ends" `W_-`, `W_+` of a positive-width mark
are the translated overlaps of the mark itself, and the identification of the two readings with them
is an interpretation that this definition does not verify. -/
noncomputable def bothEndsSpan (ω : MarkedInner) (H : Diagram) (j : ℕ) : ℕ :=
  max (greatestHeadSpan ω H j) (greatestHeadSpan ω.rotate (rotate H) j)

open Classical in
/-- The wholes, with multiplicity, of the current heads of greatest span across both ends. -/
noncomputable def bothEndsWholes (ω : MarkedInner) (H : Diagram) (j : ℕ) : Multiset Lambda :=
  ((((currentHeads ω H j).filter fun Y => span Y = bothEndsSpan ω H j).val) +
    (((currentHeads ω.rotate (rotate H) j).filter fun Y => span Y = bothEndsSpan ω H j).val)).map
    cellSchur

/-- **The current-grid head inventory** (`hi:head-inventory`, current-grid assertion).  For two
connected parents with the same original whole whose preceding complete bands at the grid `j` are
admitted (`admitted F H` records that hypothesis: each complete band, after subtracting its grid
position, is one of the `p + 1` boards of the band spectrum `hi:band-spectrum`, and the first band
is the baseline board; `Admitted` reads this for both directed readings of both parents), the
original whole fixes the greatest current-head span across the two ends and the multiset of whole
functions of the heads attaining it, with multiplicity.  The proposition's third assertion, that
with no positive head the original whole fixes the number of units, is `currentUnitCount`. -/
def CurrentHeadInventory (ω : MarkedInner) (j : ℕ) (admitted : Diagram → Diagram → Prop) : Prop :=
  ∀ F H : Diagram, IsConnectedSkew F → IsConnectedSkew H → cellSchur F = cellSchur H →
    admitted F H →
    bothEndsSpan ω F j = bothEndsSpan ω H j ∧ bothEndsWholes ω F j = bothEndsWholes ω H j

open Classical in
/-- The components of the actual proper forest of `H` that end before the grid `j`: those with
`minContent Y + span Y < minContent H + j p`.  These are the components making up the preceding
complete bands; their inverse responses use only raws below `h_{jp}`. -/
noncomputable def precedingComponents (ω : MarkedInner) (H : Diagram) (j : ℕ) : Finset Diagram :=
  (edgeComponents (SkewRibbonPeriod.interior H)).filter fun Y =>
    minContent Y + (span Y : ℤ) < minContent H + (j : ℤ) * ω.period

/-- A component cannot both end before the grid and begin at it. -/
theorem disjoint_preceding_current (ω : MarkedInner) (H : Diagram) (j : ℕ) :
    Disjoint (precedingComponents ω H j) (currentHeads ω H j) := by
  classical
  refine Finset.disjoint_left.mpr fun Y hY hY' => ?_
  have h1 := (Finset.mem_filter.mp hY).2
  have h2 := (mem_currentHeads.mp hY').2
  have : (0 : ℤ) ≤ (span Y : ℤ) := by positivity
  omega

open Classical in
/-- The row and column flags of the `m`-th band of the parent `H` for the period `p`, with the grid
position `m p` subtracted: the positions `x ∈ [0, p)` at which the closed row word `Xw H` (resp.
column word `Yw H`) equals one at `m p + x`.  By `hi:bands`, "the rows of the `j`th band contain
`jp + I` and its columns lie in `jp + C`, together with the grid column `jp` when `j ≥ 1`", so the
pair read here is the board of the band; the grid column `jp` is the position `0` of the column set
in every band but the first. -/
noncomputable def bandFlags (p : ℕ) (H : Diagram) (m : ℕ) : Finset ℕ × Finset ℕ :=
  ((Finset.range p).filter fun x => Xw H ((m : ℤ) * p + x) = 1,
    (Finset.range p).filter fun x => Yw H ((m : ℤ) * p + x) = 1)

/-- The band spectrum of the baseline board `(I, C)` for the period `p` (`hi:band-spectrum`):
`L_0 = (I, C)`, `L_q = (I, (C ∖ {q}) ∪ {0})` for `q ∈ C`, and `H_q = (I ∪ {q}, C ∪ {0})` for
`q ∈ [0, p-1] ∖ I`.  There are `p + 1` of them, `L_0` and `H_0` being absence and a genuine unit. -/
def bandSpectrum (p : ℕ) (I C : Finset ℕ) : Set (Finset ℕ × Finset ℕ) :=
  {(I, C)} ∪ {b | ∃ q ∈ C, b = (I, insert 0 (C.erase q))} ∪
    {b | ∃ q, q < p ∧ q ∉ I ∧ b = (insert q I, insert 0 C)}

/-- The baseline board `(I, C)` of the first window: the proper row and column lists of the first
band, with the grid position `0` removed.  The closed words carry the caps (`0 ∈ Y`), and "in band
zero no grid column is available", so the proper lists lie in `(0, p)`. -/
noncomputable def baselineBoard (p : ℕ) (H : Diagram) : Finset ℕ × Finset ℕ :=
  ((bandFlags p H 0).1.erase 0, (bandFlags p H 0).2.erase 0)

/-- The cap conventions and weak feasibility of the first band, which the paper takes from the true
first window ("let `I, C ⊂ (0,p)` be the complete proper lists" of a *square* weakly feasible
forest, `hi:empty-matching`): equal cardinalities and nonnegative baseline height with zero height
at the last seat of the period (`e₀(p-1) = 0` in the proof of `hi:band-spectrum`). -/
def BaselineOK (p : ℕ) (H : Diagram) : Prop :=
  (baselineBoard p H).1.card = (baselineBoard p H).2.card ∧
    (∀ x < p, 0 ≤ PeriodBand.height (baselineBoard p H).1 (baselineBoard p H).2 x) ∧
    PeriodBand.height (baselineBoard p H).1 (baselineBoard p H).2 (p - 1) = 0

/-- The bands of `H` before the grid `j` are *admitted*: the first band is the baseline board and
every later band, after subtracting its grid position, is one of the boards of the spectrum of the
baseline (`hi:band-spectrum`). -/
def BandsAdmitted (p : ℕ) (H : Diagram) (j : ℕ) : Prop :=
  BaselineOK p H ∧ ∀ m, 1 ≤ m → m < j → bandFlags p H m ∈
    bandSpectrum p (baselineBoard p H).1 (baselineBoard p H).2

/-- Admission of the preceding complete bands of two parents at the grid `j`, for both directed
readings of each. -/
def Admitted (ω : MarkedInner) (j : ℕ) (F H : Diagram) : Prop :=
  BandsAdmitted ω.period.toNat F j ∧ BandsAdmitted ω.period.toNat H j ∧
    BandsAdmitted ω.period.toNat (rotate F) j ∧ BandsAdmitted ω.period.toNat (rotate H) j

/-- The current-grid head inventory with the admission of the preceding bands. -/
def CurrentHeadInventory' (ω : MarkedInner) (j : ℕ) : Prop :=
  CurrentHeadInventory ω j (Admitted ω j)

theorem bandFlags_rows_subset (p : ℕ) (H : Diagram) (m : ℕ) :
    (bandFlags p H m).1 ⊆ Finset.range p := by
  classical
  unfold bandFlags
  exact Finset.filter_subset _ _

theorem bandFlags_cols_subset (p : ℕ) (H : Diagram) (m : ℕ) :
    (bandFlags p H m).2 ⊆ Finset.range p := by
  classical
  unfold bandFlags
  exact Finset.filter_subset _ _

theorem bandSpectrum_rows_subset {p : ℕ} {I C : Finset ℕ} (hI : I ⊆ Finset.range p)
    {b : Finset ℕ × Finset ℕ} (hb : b ∈ bandSpectrum p I C) : b.1 ⊆ Finset.range p := by
  rcases hb with (hb | ⟨q, _, rfl⟩) | ⟨q, hq, _, rfl⟩
  · rw [Set.mem_singleton_iff] at hb; subst hb; exact hI
  · exact hI
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_range.mpr hq
    · exact hI hx

theorem baselineBoard_subset (p : ℕ) (H : Diagram) :
    (baselineBoard p H).1 ⊆ Finset.Icc 1 (p - 1) ∧ (baselineBoard p H).2 ⊆ Finset.Icc 1 (p - 1) := by
  have key : ∀ S : Finset ℕ, S ⊆ Finset.range p → S.erase 0 ⊆ Finset.Icc 1 (p - 1) := by
    intro S hS x hx
    obtain ⟨hx0, hxS⟩ := Finset.mem_erase.mp hx
    have := Finset.mem_range.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hx0, by omega⟩
  exact ⟨key _ (bandFlags_rows_subset p H 0), key _ (bandFlags_cols_subset p H 0)⟩


end SkewRestorationBash
