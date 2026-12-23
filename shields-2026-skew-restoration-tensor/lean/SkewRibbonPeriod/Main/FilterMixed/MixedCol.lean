-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterMixed/MixedCol.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterMixed/MixedCol.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterMixed/MixedCol.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedEnd

/-!
# The state-`01` windows from the antitransposed frame

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `tab:cap-signs` and the paragraph after it: "For mixed state `01`, the column
Hall expansion has only absent or duplicate active column terms") and section "Type and clock
compatibility" (`prop:clocks`: the antitransposed frame).

A state-`01` frame has the upper cap of a row frame (`σ` a new cap row, `C₊` the return columns) and
the lower cap of a column frame (`τ` removed from the lower cap rows, `V_cap` the return columns): the
complement dual of a mixed frame.  It is not one of the three kinds of a `CapTemplate`, but its two
upper frames are `T.rowTop σ` and `T.reflectT.colTop (c - τ)`, templates of the row and column kinds
over the same core, and `Frame2` carries the filter for any such pair.  The filter of the frame
gives the added upper return columns below `σ`; the filter of its complement dual gives the missing
lower cap columns at or above `τ`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response CapTemplate

namespace Response.CapTemplate

/-- The same core and reference units, read as a row frame with active index `σ`. -/
def rowTop (T : CapTemplate) (σ : ℤ) : CapTemplate := { T with kind := .ordinaryRow, σ := σ }

/-- The same core and reference units, read as a column frame with active index `σ`. -/
def colTop (T : CapTemplate) (σ : ℤ) : CapTemplate := { T with kind := .ordinaryColumn, σ := σ }

variable (T : CapTemplate) (σ : ℤ)

theorem rowTop_capRows : (T.rowTop σ).capRows = insert σ T.refRows := by
  unfold capRows; rfl

theorem rowTop_capCols : (T.rowTop σ).capCols = T.refCols := by
  unfold capCols; rfl

theorem colTop_capRows : (T.colTop σ).capRows = T.refRows := by
  unfold capRows; rfl

theorem colTop_capCols : (T.colTop σ).capCols = T.refCols.erase σ := by
  unfold capCols; rfl

theorem rowTop_activeUp (h1 : σ ∉ T.refRows) (h0 : 0 ≤ σ) (hc : σ ≤ T.c) :
    (T.rowTop σ).ActiveUp where
  sigma_row _ := ⟨h1, h0, hc⟩
  sigma_col h := absurd rfl h

theorem colTop_activeUp (h1 : σ ∈ T.refCols) : (T.colTop σ).ActiveUp where
  sigma_row h := RefKind.noConfusion h
  sigma_col _ := h1

end Response.CapTemplate

/-- **The frame pair of a state-`01` frame**: `(T.rowTop σ, T.reflectT.colTop (c - τ))`. -/
theorem Frame2.ofRowColumn (T : CapTemplate) {σ τ : ℤ} (hc0 : 0 < T.c)
    (h1 : σ ∉ T.refRows) (h0 : 0 ≤ σ) (hσc : σ ≤ T.c) (hτ : τ ∈ T.lowRefRows) (hτ0 : 0 ≤ τ)
    (hU : ∀ u, 0 ≤ u → u < T.c → 1 ≤ (T.rowTop σ).upperHeight u)
    (hV : ∀ u, 0 ≤ u → u < T.c → 1 ≤ (T.reflectT.colTop (T.c - τ)).upperHeight u) :
    Frame2 (T.rowTop σ) (T.reflectT.colTop (T.c - τ)) := by
  have hu := rowTop_activeUp T σ h1 h0 hσc
  have hv : (T.reflectT.colTop (T.c - τ)).ActiveUp := by
    refine colTop_activeUp _ _ ?_
    rw [mem_reflectT_refCols]
    rw [show T.c - (T.c - τ) = τ by ring]
    exact hτ
  obtain ⟨a1, a2⟩ := (T.rowTop σ).top_of_heights hu hc0 hU
  obtain ⟨b1, b2⟩ := (T.reflectT.colTop (T.c - τ)).top_of_heights hv hc0 hV
  exact ⟨hu, hv, hU, hV, a1, a2, b1, b2, hσc, by change T.c - τ ≤ T.c; omega⟩

/-- **The state-`01` windows of an actual frame.**  The added upper return columns lie below `σ`
by the filter of the frame (when `σ` is not itself an added column), and every lower cap column
missing from the lower return lies at or above `τ` by the filter of its complement dual. -/
theorem colWindows_of_frame {S : Diagram} (hS : IsConnectedSkew S) {g r L A B : ℕ}
    (hP : HasPHeights S g r) (hspan : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hBA : B < A) (hAL : 2 * A ≤ L) (hB : 1 ≤ B)
    {T : CapTemplate} (hc : T.c = r)
    (e1 : T.refRows = refRowsOf S ((A * g : ℕ) : ℤ) r)
    (e2 : T.refCols = refColsOf S ((A * g : ℕ) : ℤ) r)
    (e3 : T.lowRefRows = lowRowsOf S ((A * g : ℕ) : ℤ) r)
    (e4 : T.lowRefCols = lowColsOf S ((A * g : ℕ) : ℤ) r)
    {σ τ : ℤ} (F : Frame2 (T.rowTop σ) (T.reflectT.colTop (T.c - τ)))
    (h2 : Cplus S r = refColsOf S ((A * g : ℕ) : ℤ) r)
    (h4 : Vcap S r = lowColsOf S ((A * g : ℕ) : ℤ) r)
    (hσs : σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r)
    (hresp : FrameResp F
      (refRowsOf S ((B * g : ℕ) : ℤ) r ∩ refColsOf S ((B * g : ℕ) : ℤ) r)
      ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c) ∩
        (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)))
    (dresp : FrameResp F.dual
      (dualUnits T.c (refRowsOf S ((B * g : ℕ) : ℤ) r) (refColsOf S ((B * g : ℕ) : ℤ) r))
      (dualUnits T.reflectT.c
        ((lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
        ((lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)))) :
    ColWindows S (B * g) r σ τ := by
  obtain ⟨a1, a2, a3, a4⟩ := qReturn_strict hS hP hspan hr0 hrg hBA hAL hB hc e1 e2 e3 e4
  have hr1 : ∀ x ∈ refRowsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact refRowsOf_range hx
  have hr2 : ∀ x ∈ refColsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact refColsOf_range hx
  have hr3 : ∀ x ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact lowRowsOf_range hx
  have hr4 : ∀ x ∈ lowColsOf S ((B * g : ℕ) : ℤ) r, 0 ≤ x ∧ x ≤ T.c := fun x hx => by
    rw [hc]; exact lowColsOf_range hx
  have refl_range : ∀ X : Finset ℤ, (∀ x ∈ X, 0 ≤ x ∧ x ≤ T.c) →
      ∀ x ∈ X.map (ProjSetup.refl T.c), 0 ≤ x ∧ x ≤ T.reflectT.c := fun X hX x hx => by
    have := hX _ (ProjSetup.mem_map_refl.mp hx)
    change 0 ≤ x ∧ x ≤ T.c
    omega
  obtain ⟨b3, b4⟩ := reflect_strict (T := T) a3 a4
  obtain ⟨hou, -, -, hdv⟩ := mixed_filters F hr1 hr2 (refl_range _ hr4) (refl_range _ hr3)
    a1 a2 b3 b4 hresp dresp
  constructor
  · intro v hv hvn
    have key := dual_claim_of_filter (T.reflectT.colTop (T.c - τ))
      (R := (lowColsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c))
      (C := (lowRowsOf S ((B * g : ℕ) : ℤ) r).map (ProjSetup.refl T.c)) b3 b4 hdv F.hv
      (T.c - v) (by
        rw [colTop_capRows, mem_reflectT_refRows, show T.c - (T.c - v) = v by ring, e4, ← h4]
        exact hv)
      (by
        rw [ProjSetup.mem_map_refl, show T.c - (T.c - v) = v by ring]
        exact hvn)
    change T.c - v ≤ T.c - τ at key
    omega
  · intro v hv hvn
    have := upper_claim_of_filter (T.rowTop σ) a1 a2 (by
        rw [rowTop_capCols, e2, ← h2]; exact hσs) hou v hv (by
        rw [rowTop_capCols, e2, ← h2]; exact hvn)
    exact this

end SkewRibbonPeriod
