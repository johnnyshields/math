/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellGridCuts
import SkewRestorationBash.UpperRecognition
import SkewRestorationBash.IndividualMiddle

/-!
# Actual free-grid cuts

The original `a27local:all-grid-cuts` receipt distinguishes a parent square
cut from a cut in the proper matrix of an occupied child. The distinction gives
the three head positions and the reflected free count in `a27geometry:free-grid`.
-/

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity (IsNorm)
open SkewCoframeRigidity.Coframe

section PlacedHeads

open SkewGluing

private theorem connected_board_not_cut {m : ℕ} (E : BetaDiagram (m + 1)) (hE : E.Connected)
    (t : ℤ) (hlo : E.col (Fin.last _) < t) (hhi : t ≤ E.row 0) :
    ¬ (∀ i, E.row i < t ↔ E.col i < t) := by
  classical
  intro hcut
  let P (k : ℕ) := ∃ i : Fin (m + 1), i.val = k ∧ E.row i < t
  have hex : ∃ k, P k := ⟨m, Fin.last m, rfl, (hcut _).mpr hlo⟩
  let k := Nat.find hex
  obtain ⟨i, hik, hit⟩ : P k := Nat.find_spec hex
  have hk : 0 < k := Nat.pos_of_ne_zero fun hz => by
    have hi : i = 0 := Fin.ext (hik.trans hz)
    exact (not_lt_of_ge hhi) (hi ▸ hit)
  let j : Fin (m + 1) := ⟨k - 1, by have := i.isLt; omega⟩
  have hjt : t ≤ E.col j := by
    by_contra! h
    have hc : P j.val := ⟨j, rfl, (hcut j).mpr h⟩
    exact Nat.find_min hex (show j.val < k by change k - 1 < k; omega) hc
  have hj : j.val + 1 < m + 1 := by
    change k - 1 + 1 < m + 1
    have := i.isLt
    omega
  have hji : (⟨j.val + 1, hj⟩ : Fin (m + 1)) = i := Fin.ext (by change k - 1 + 1 = i.val; omega)
  have hov := hE.2 j hj
  rw [hji] at hov
  omega

/-- A genuine full positive component prevents a square cut at any crossing of
its closed label interval, including at the terminal row. -/
theorem placed_component_crossing_not_square {n a b L : ℕ} {D : BetaDiagram (n + 1)}
    (hB : PlacedPositiveComponent D a b) (ha : a < L) (hb : L ≤ b) :
    ¬ HasSquareCutBefore (rowPos D) (colPos D) L := by
  intro hc
  obtain ⟨m, E, he, en, ht, _, _, e, hr, hz⟩ := hB
  have hlast : E.col (Fin.last m) = 0 := en
  have hfirst := row_zero_eq E en
  have hlo : E.col (Fin.last m) < ((L : ℤ) - a) := by omega
  have hhi : ((L : ℤ) - a) ≤ E.row 0 := by omega
  apply connected_board_not_cut E he ((L : ℤ) - a) hlo hhi
  intro i
  have hc' : rowPos D (e i).val < L ↔ colPos D (e i).val < L := hc (e i).val
  have hx := hr i
  have hy := hz i
  omega

/-- Two consecutive phased starts cannot occur when a full child already
reaches the next grid. The exclusion uses the actual square cut at the later
start, not matching native flags at either head. -/
theorem no_adjacent_full_cell_starts {n a p S : ℕ} {D : BetaDiagram (n + 1)}
    (hp : 0 < p) (hS : p ≤ S)
    (hA : PlacedPositiveComponent D a (a + S)) :
    ¬ PlacedPositiveComponent D (a + p) (a + p + S) := by
  intro hB
  obtain ⟨_, _, _, _, _, hcut, _, _⟩ := hB
  exact placed_component_crossing_not_square hA (by omega) (by omega) hcut

/-- Matched retained flags on the complete head interval `[lo,lo+w]`.
The last position stays inside, even when it is a genuine unit. -/
def HasPhysicalSquareHead (D : Diagram) (lo w : ℕ) : Prop :=
  ∀ i, (lo ≤ rowPos (chartBeta D) i ∧ rowPos (chartBeta D) i < lo + w + 1) ↔
    (lo ≤ colPos (chartBeta D) i ∧ colPos (chartBeta D) i < lo + w + 1)

/-- The actual preceding cell start and the actual current cell start are
independently observable. A free head has neither of them. -/
def IsFreeGridHead (D : Diagram) (a p S : ℕ) : Prop :=
  ¬ PlacedPositiveComponent (chartBeta D) a (a + S) ∧
    ¬ PlacedPositiveComponent (chartBeta D) (a + p) (a + p + S)

private theorem grid_return_strict {D : Diagram} {q S l : ℕ}
    (h : GridBoundaryReturn D q S l) (hv : ¬ PlacedPositiveComponent (chartBeta D) q (q + S)) :
    HasPhysicalSquareCutBefore D (q + l) := by
  classical
  change (if decide (PlacedPositiveComponent (chartBeta D) q (q + S)) then
    CellSlotPrivateCut (chartBeta D) q S l else HasPhysicalSquareCutBefore D (q + l)) at h
  simpa [hv] using h

private theorem grid_return_private {D : Diagram} {q S l : ℕ}
    (h : GridBoundaryReturn D q S l) (ho : PlacedPositiveComponent (chartBeta D) q (q + S)) :
    CellSlotPrivateCut (chartBeta D) q S l := by
  classical
  change (if decide (PlacedPositiveComponent (chartBeta D) q (q + S)) then
    CellSlotPrivateCut (chartBeta D) q S l else HasPhysicalSquareCutBefore D (q + l)) at h
  have hh : decide (PlacedPositiveComponent (chartBeta D) q (q + S)) = true := by simp [ho]
  rw [ite_eq_left hh] at h
  intro m E he en hs e hr hc
  exact @h m E he en hs e hr hc

/-- Free `00`: both original boundary returns are strict, and the entire
head has one square weak flag board. The lower crossing is not discarded. -/
theorem free_head_both_true_cuts {D : Diagram} {a p S w : ℕ}
    (hfree : IsFreeGridHead D a p S)
    (hleft : GridBoundaryReturn D a S p) (hright : GridBoundaryReturn D (a + p) S (w + 1)) :
    HasPhysicalSquareCutBefore D (a + p) ∧
      HasPhysicalSquareCutBefore D (a + p + w + 1) ∧ HasPhysicalSquareHead D (a + p) w := by
  have hL := grid_return_strict hleft hfree.1
  have hR := grid_return_strict hright hfree.2
  have he : a + p + (w + 1) = a + p + w + 1 := by omega
  rw [he] at hR
  refine ⟨hL, hR, fun i => ?_⟩
  have hLi : rowPos (chartBeta D) i < a + p ↔ colPos (chartBeta D) i < a + p := hL i
  have hRi : rowPos (chartBeta D) i < a + p + w + 1 ↔
      colPos (chartBeta D) i < a + p + w + 1 := hR i
  exact and_congr (by simpa only [not_lt] using not_congr hLi) hRi

/-- Ending `10`: the left identity is the preceding child's own private
cut. Only the right boundary is strict for the original parent. -/
theorem ending_head_exact_cuts {D : Diagram} {a p S w : ℕ} (hp : 0 < p) (hS : p ≤ S)
    (hprev : PlacedPositiveComponent (chartBeta D) a (a + S))
    (hleft : GridBoundaryReturn D a S p) (hright : GridBoundaryReturn D (a + p) S (w + 1)) :
    CellSlotPrivateCut (chartBeta D) a S p ∧ HasPhysicalSquareCutBefore D (a + p + (w + 1)) :=
  ⟨grid_return_private hleft hprev,
    grid_return_strict hright (no_adjacent_full_cell_starts hp hS hprev)⟩

/-- Starting `01`: the left boundary is strict for the original parent.
The right identity is the actual full starting child's private cut. -/
theorem starting_head_exact_cuts {D : Diagram} {a p S w : ℕ} (hp : 0 < p) (hS : p ≤ S)
    (hcur : PlacedPositiveComponent (chartBeta D) (a + p) (a + p + S))
    (hleft : GridBoundaryReturn D a S p) (hright : GridBoundaryReturn D (a + p) S (w + 1)) :
    HasPhysicalSquareCutBefore D (a + p) ∧ CellSlotPrivateCut (chartBeta D) (a + p) S (w + 1) :=
  ⟨grid_return_strict hleft (fun prev => no_adjacent_full_cell_starts hp hS prev hcur),
    grid_return_private hright hcur⟩

/-- The three ambient square cuts used for a known placed cell at `c`.
`c+2p` carries a square cut because a second full child cannot start one period
after the given child. The two internal cuts are on its own proper matrix. -/
theorem placed_cell_and_next_grid_cuts {D : Diagram} {c p w : ℕ} (hw : w < p)
    (hB : PlacedPositiveComponent (chartBeta D) c (c + (p + w)))
    (hnext : GridBoundaryReturn D (c + p) (p + w) p)
    (hcentral₁ : GridBoundaryReturn D c (p + w) (w + 1))
    (hcentral₂ : GridBoundaryReturn D c (p + w) p) :
    HasPhysicalSquareCutBefore D c ∧
      HasPhysicalSquareCutBefore D (c + p + w + 1) ∧
      HasPhysicalSquareCutBefore D (c + 2 * p) ∧
      CellSlotPrivateCut (chartBeta D) c (p + w) (w + 1) ∧
      CellSlotPrivateCut (chartBeta D) c (p + w) p := by
  have h₁ : CellSlotPrivateCut (chartBeta D) c (p + w) (w + 1) := grid_return_private hcentral₁ hB
  have h₂ : CellSlotPrivateCut (chartBeta D) c (p + w) p := grid_return_private hcentral₂ hB
  have h₃ := grid_return_strict hnext (no_adjacent_full_cell_starts (by omega) (by omega) hB)
  rw [show c + p + p = c + 2 * p by omega] at h₃
  obtain ⟨_, _, _, _, _, hl, hr, _⟩ := hB
  have hr' : HasPhysicalSquareCutBefore D (c + (p + w + 1)) := hr
  exact ⟨hl, by simpa only [Nat.add_assoc] using hr', h₃, h₁, h₂⟩

/-- The indicator of a free grid in one physical reading, as in
`a27geometry:free-indicator`. -/
noncomputable def freeHeadCount (D : Diagram) (a p S : ℕ) : ℕ :=
  1 - (cellStart (chartBeta D) S a + cellStart (chartBeta D) S (a + p))

theorem free_grid_iff_count_one {D : Diagram} {a p S : ℕ} :
    IsFreeGridHead D a p S ↔ freeHeadCount D a p S = 1 := by
  classical
  by_cases h₁ : PlacedPositiveComponent (chartBeta D) a (a + S) <;>
    by_cases h₂ : PlacedPositiveComponent (chartBeta D) (a + p) (a + p + S) <;>
    simp [IsFreeGridHead, freeHeadCount, cellStart, h₁, h₂]

private theorem head_start_count_le_one (D : Diagram) {a p S : ℕ}
    (hp : 0 < p) (hS : p ≤ S) :
    cellStart (chartBeta D) S a + cellStart (chartBeta D) S (a + p) ≤ 1 := by
  classical
  by_cases h : PlacedPositiveComponent (chartBeta D) a (a + S)
  · simp [cellStart, h, no_adjacent_full_cell_starts hp hS h]
  · by_cases h' : PlacedPositiveComponent (chartBeta D) (a + p) (a + p + S)
    · simp [cellStart, h, h']
    · simp [cellStart, h, h']

/-- The two original adjacent-position mirror observations give the free
count at the target head. This does not allocate either actual start. -/
theorem original_pair_free_count {F H : Diagram} {a p S : ℕ} (hp : 0 < p) (hpS : p ≤ S)
    (hprev : cellStart (chartBeta H) S a + cellStart (chartBeta (rotate H)) S a =
      cellStart (chartBeta F) S a + cellStart (chartBeta (rotate F)) S a)
    (hcur : cellStart (chartBeta H) S (a + p) + cellStart (chartBeta (rotate H)) S (a + p) =
      cellStart (chartBeta F) S (a + p) + cellStart (chartBeta (rotate F)) S (a + p)) :
    freeHeadCount H a p S + freeHeadCount (rotate H) a p S =
      freeHeadCount F a p S + freeHeadCount (rotate F) a p S := by
  have h₁ := head_start_count_le_one H (a := a) hp hpS
  have h₂ := head_start_count_le_one (rotate H) (a := a) hp hpS
  have h₃ := head_start_count_le_one F (a := a) hp hpS
  have h₄ := head_start_count_le_one (rotate F) (a := a) hp hpS
  unfold freeHeadCount
  omega

/-- Both-free entrance. The original free mirror count makes the source pair
free as well. Actual weak head intervals in each reading are supplied by the
two square cuts, not by a claimed native return. -/
theorem original_pair_double_free_entrance {F H : Diagram} {a p S w : ℕ}
    (hcount : freeHeadCount H a p S + freeHeadCount (rotate H) a p S =
      freeHeadCount F a p S + freeHeadCount (rotate F) a p S)
    (hfree : IsFreeGridHead H a p S) (hfree' : IsFreeGridHead (rotate H) a p S)
    (hleft : GridBoundaryReturn H a S p ∧ GridBoundaryReturn (rotate H) a S p)
    (hright : GridBoundaryReturn H (a + p) S (w + 1) ∧
      GridBoundaryReturn (rotate H) (a + p) S (w + 1)) :
    IsFreeGridHead F a p S ∧ IsFreeGridHead (rotate F) a p S ∧
      HasPhysicalSquareHead H (a + p) w ∧ HasPhysicalSquareHead (rotate H) (a + p) w := by
  have hH := free_grid_iff_count_one.mp hfree
  have hHr := free_grid_iff_count_one.mp hfree'
  have hin (D : Diagram) : freeHeadCount D a p S ≤ 1 := Nat.sub_le _ _
  refine ⟨free_grid_iff_count_one.mpr ?_, free_grid_iff_count_one.mpr ?_,
    (free_head_both_true_cuts hfree hleft.1 hright.1).2.2,
    (free_head_both_true_cuts hfree' hleft.2 hright.2).2.2⟩
  · have := hin (rotate F); have := hin F; omega
  · have := hin (rotate F); have := hin F; omega

/-- At the first singly free pair the other reading starts a full child.
It cannot be ending one: a proper full occurrence cannot start at zero. -/
theorem first_single_free_other_starts {D : Diagram} {p S : ℕ}
    (h : ¬ IsFreeGridHead D 0 p S) :
    PlacedPositiveComponent (chartBeta D) p (p + S) := by
  by_contra hs
  apply h
  refine ⟨?_, by simpa only [Nat.zero_add] using hs⟩
  rintro ⟨m, E, _, hEn, _, _, _, e, _, hcol⟩
  have h := hcol (Fin.last m)
  have he : E.col (Fin.last m) = 0 := hEn
  have hpos := colPos_pos (chartBeta D) (e (Fin.last m)).val
  omega

/-- Both-first-free entrance: the cuts before the first grid and just after
its complete head hold separately in the two actual readings. -/
theorem first_double_free_true_cuts {D : Diagram} {p S w : ℕ}
    (hf : IsFreeGridHead D 0 p S) (hr : IsFreeGridHead (rotate D) 0 p S)
    (h₁ : GridBoundaryReturn D 0 S p ∧ GridBoundaryReturn (rotate D) 0 S p)
    (h₂ : GridBoundaryReturn D p S (w + 1) ∧ GridBoundaryReturn (rotate D) p S (w + 1)) :
    (HasPhysicalSquareCutBefore D p ∧ HasPhysicalSquareCutBefore (rotate D) p) ∧
      (HasPhysicalSquareCutBefore D (p + w + 1) ∧
        HasPhysicalSquareCutBefore (rotate D) (p + w + 1)) := by
  have hL := free_head_both_true_cuts hf h₁.1 (by simpa only [Nat.zero_add] using h₂.1)
  have hR := free_head_both_true_cuts hr h₁.2 (by simpa only [Nat.zero_add] using h₂.2)
  simpa only [Nat.zero_add] using And.intro (And.intro hL.1 hR.1) (And.intro hL.2.1 hR.2.1)

private def placedBetaEmbedding {ι : Type*} {S : ℕ} (x : ι → ℤ)
    (hx : Function.Injective x) (hn : ∀ i, 0 ≤ x i)
    (hb : ∀ i, x i ≤ (S : ℤ)) : ι ↪ Fin (S + 1) where
  toFun i := ⟨(x i).toNat, by have := hn i; have := hb i; omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    change (x i).toNat = (x j).toNat at he
    apply hx
    have := hn i
    have := hn j
    omega

private theorem placedBetaEmbedding_cast {ι : Type*} {S : ℕ} (x : ι → ℤ)
    (hx : Function.Injective x) (hn : ∀ i, 0 ≤ x i) (hb : ∀ i, x i ≤ (S : ℤ)) (i : ι) :
    ((placedBetaEmbedding x hx hn hb i).val : ℤ) = x i := Int.toNat_of_nonneg (hn i)

/-- At an actual original full cell, the two square cuts project its complete
bordered negative inverse. Both local embeddings record the original full
beta coordinates, including the terminal row and the least column. -/
theorem actual_placed_cell_full_inverse_window {D : Diagram} {n q S m : ℕ}
    (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : q + (S + 1) ≤ n + 1)
    (E : BetaDiagram (m + 1)) (hEn : IsNorm E) (hS : SkewCoframeRigidity.Coframe.span E = S)
    (hbefore : HasPhysicalSquareCutBefore D q)
    (hafter : HasPhysicalSquareCutBefore D (q + (S + 1)))
    (e : Fin (m + 1) ≃ {j : Fin (cellProfile D).1 //
      q ≤ colPos (chartBeta D) j ∧ colPos (chartBeta D) j ≤ q + S})
    (hrow : ∀ i, (rowPos (chartBeta D) (e i).val : ℤ) = q + E.row i)
    (hcol : ∀ i, (colPos (chartBeta D) (e i).val : ℤ) = q + E.col i) :
    let P := (wholePhysicalCoframeCap (cellProfile D).2 hD).negativeInverse
    HasPhysicalInverseCut P q ∧ HasPhysicalInverseCut P (q + (S + 1)) ∧
      ∃ R C : Fin (m + 1) ↪ Fin (S + 1),
        (∀ i, ((R i).val : ℤ) = E.row i) ∧ (∀ i, ((C i).val : ℤ) = E.col i) ∧
        P.submatrix (strideWindow hw) (strideWindow hw) =
          embeddedNegativeInverse R C ((physicalRawMatrix (S + 1)).submatrix R C)⁻¹ := by
  intro P
  let r := wholeProperRows (cellProfile D).2 hD
  let c := wholeProperCols (cellProfile D).2 hD
  let B := wholeProperInverse (cellProfile D).2
  let a : Fin (m + 1) ↪ Fin (cellProfile D).1 :=
    e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hrow' (i : Fin (cellProfile D).1) : (r i).val = rowPos (chartBeta D) i :=
    grid_row_coordinates (cellProfile D).2 hD i
  have hcol' (i : Fin (cellProfile D).1) : (c i).val = colPos (chartBeta D) i :=
    grid_col_coordinates (cellProfile D).2 hD i
  have hcut (L : ℕ) (hcut : HasPhysicalSquareCutBefore D L) :
      HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) L := by
    intro i
    change (r i).val < L ↔ (c i).val < L
    rw [hrow', hcol']
    exact hcut i
  have hcl (i : Fin (m + 1)) : 0 ≤ E.col i := by
    have h := E.col_strictAnti.antitone (Fin.le_last i)
    change E.col (Fin.last m) = 0 at hEn
    rwa [hEn] at h
  have hrl (i : Fin (m + 1)) : 0 ≤ E.row i := (hcl i).trans (E.row_nonempty i).le
  have hRt : E.row 0 = (S : ℤ) := (row_zero_eq E hEn).trans (congrArg (fun k : ℕ => (k : ℤ)) hS)
  have hru (i : Fin (m + 1)) : E.row i ≤ (S : ℤ) :=
    (E.row_strictAnti.antitone (Fin.zero_le i)).trans_eq hRt
  have hcu (i : Fin (m + 1)) : E.col i ≤ (S : ℤ) := (E.row_nonempty i).le.trans (hru i)
  let R := placedBetaEmbedding E.row E.row_strictAnti.injective hrl hru
  let C := placedBetaEmbedding E.col E.col_strictAnti.injective hcl hcu
  have hshiftR (i : Fin (m + 1)) : strideWindow hw (R i) = r (a i) := by
    apply Fin.ext
    change q + (R i).val = (r (a i)).val
    have hR : ((R i).val : ℤ) = E.row i := Int.toNat_of_nonneg (hrl i)
    have hr := hrow i
    rw [hrow']
    change (rowPos (chartBeta D) (e i).val : ℤ) = q + E.row i at hr
    change q + (R i).val = rowPos (chartBeta D) (e i).val
    omega
  have hshiftC (i : Fin (m + 1)) : strideWindow hw (C i) = c (a i) := by
    apply Fin.ext
    change q + (C i).val = (c (a i)).val
    have hC : ((C i).val : ℤ) = E.col i := Int.toNat_of_nonneg (hcl i)
    have hc := hcol i
    rw [hcol']
    change q + (C i).val = colPos (chartBeta D) (e i).val
    omega
  have hwin (i : Fin (cellProfile D).1) :
      (q ≤ (c i).val ∧ (c i).val < q + (S + 1)) ↔ i ∈ Set.range a := by
    rw [hcol']
    constructor
    · intro hi
      let u : {j : Fin (cellProfile D).1 //
          q ≤ colPos (chartBeta D) j ∧ colPos (chartBeta D) j ≤ q + S} :=
        ⟨i, hi.1, by omega⟩
      exact ⟨e.symm u, congrArg Subtype.val (e.apply_symm_apply u)⟩
    · rintro ⟨j, rfl⟩
      have hi := (e j).property
      change q ≤ colPos (chartBeta D) (e j).val ∧ colPos (chartBeta D) (e j).val < q + (S + 1)
      exact ⟨hi.1, by have := hi.2; omega⟩
  have laws := whole_proper_inverse_laws (cellProfile D).2 hD
  change (physicalRawMatrix (n + 1)).submatrix r c * B = 1 ∧
    B * (physicalRawMatrix (n + 1)).submatrix r c = 1 at laws
  have hP : P = embeddedNegativeInverse r c B := grid_whole_inverse_eq (cellProfile D).2 hD
  rw [hP]
  exact ⟨physical_embedded_inverse_has_cut r c B q (hcut q hbefore) laws.1 laws.2,
    physical_embedded_inverse_has_cut r c B _ (hcut _ hafter) laws.1 laws.2,
    R, C, placedBetaEmbedding_cast _ _ _ _, placedBetaEmbedding_cast _ _ _ _,
    embedded_inverse_of_original_window hw r c R C a B (hcut q hbefore)
      (hcut _ hafter) hwin hshiftR hshiftC laws.1 laws.2⟩

private theorem embedded_full_inverse_reordered {m S : ℕ}
    (R C : Fin (m + 1) ↪ Fin (S + 1))
    (rows cols : (Fin m ⊕ Unit) ↪ Fin (S + 1))
    (er ec : (Fin m ⊕ Unit) ≃ Fin (m + 1))
    (hR : ∀ i, rows i = R (er i)) (hC : ∀ i, cols i = C (ec i))
    (hu : IsUnit ((physicalRawMatrix (S + 1)).submatrix rows cols)) :
    embeddedNegativeInverse R C ((physicalRawMatrix (S + 1)).submatrix R C)⁻¹ =
      embeddedNegativeInverse rows cols ((physicalRawMatrix (S + 1)).submatrix rows cols)⁻¹ := by
  let H := physicalRawMatrix (S + 1)
  have hM : H.submatrix rows cols = (H.submatrix R C).submatrix er ec := by
    apply Matrix.ext
    intro i j
    change H (rows i) (cols j) = H (R (er i)) (C (ec j))
    rw [hR, hC]
  have hunit : IsUnit (H.submatrix R C) :=
    (Matrix.isUnit_submatrix_equiv er ec).mp (hM ▸ hu)
  have hrange : Set.range R = Set.range rows := by
    ext j
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨er.symm i, by rw [hR, er.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨er i, (hR i).symm⟩
  have hcrange : Set.range C = Set.range cols := by
    ext j
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨ec.symm i, by rw [hC, ec.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨ec i, (hC i).symm⟩
  exact embedded_inverse_eq_of_flag_ranges R C rows cols H _ _
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit))
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)) hrange hcrange

set_option maxHeartbeats 850000 in
-- Two retained full flag orders must be identified before the local Schur complement.
/-- The full original `CellBorderWindow`. The local lists in the border order
must be those of the actual placed child. Its genuine terminal input and least
output are the bordering slots, not part of the proper square. -/
theorem actual_placed_cell_border_window {D : Diagram} {n q S m l : ℕ}
    (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hw : q + (S + 1) ≤ n + 1)
    (E : BetaDiagram (m + 1)) (_he : E.Connected) (en : IsNorm E)
    (hs : SkewCoframeRigidity.Coframe.span E = S)
    (hbefore : HasPhysicalSquareCutBefore D q)
    (hafter : HasPhysicalSquareCutBefore D (q + (S + 1)))
    (e : Fin (m + 1) ≃ {j : Fin (cellProfile D).1 //
      q ≤ colPos (chartBeta D) j ∧ colPos (chartBeta D) j ≤ q + S})
    (hrow : ∀ i, (rowPos (chartBeta D) (e i).val : ℤ) = q + E.row i)
    (hcol : ∀ i, (colPos (chartBeta D) (e i).val : ℤ) = q + E.col i)
    (hpriv : HasSquareCutBefore (rowPos E) (colPos E) l)
    (rows cols : (Fin m ⊕ Unit) ↪ Fin (S + 1))
    (er ec : (Fin m ⊕ Unit) ≃ Fin (m + 1))
    (hR : ∀ i, ((rows i).val : ℤ) = E.row (er i))
    (hC : ∀ i, ((cols i).val : ℤ) = E.col (ec i))
    (her : ∀ i : Fin m, er (Sum.inl i) = i.succ)
    (hec : ∀ i : Fin m, ec (Sum.inl i) = i.castSucc)
    (B : Matrix (Fin m) (Fin m) CohField)
    (hAB : (physicalRawMatrix (S + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (hBA : B * (physicalRawMatrix (S + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) = 1)
    (χ : CohField) (hχ : χ ≠ 0)
    (hSchur : anchorSchur B
      (fun i => physicalRawMatrix (S + 1) (rows (Sum.inl i)) (cols (Sum.inr ())))
      (fun i => physicalRawMatrix (S + 1) (rows (Sum.inr ())) (cols (Sum.inl i)))
      (physicalRawMatrix (S + 1) (rows (Sum.inr ())) (cols (Sum.inr ()))) = χ) :
    let b := fun i => physicalRawMatrix (S + 1) (rows (Sum.inl i)) (cols (Sum.inr ()))
    let v := fun i => physicalRawMatrix (S + 1) (rows (Sum.inr ())) (cols (Sum.inl i))
    ∃ C : CellBorderWindow (l := l) hw
      (wholePhysicalCoframeCap (cellProfile D).2 hD).negativeInverse
      (windowSeries (placedAnchorOutput cols B b))
      (windowSeries (fun j => placedAnchorInput rows B v j.rev)) χ,
      C.proper = embeddedNegativeInverse
        (Function.Embedding.inl.trans rows) (Function.Embedding.inl.trans cols) B := by
  intro b v
  let H := physicalRawMatrix (S + 1)
  let A := H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)
  let t := H (rows (Sum.inr ())) (cols (Sum.inr ()))
  obtain ⟨hb, hext, R, C, hR₀, hC₀, hp⟩ :=
    actual_placed_cell_full_inverse_window hD hw E en hs hbefore hafter e hrow hcol
  have hrows (i : Fin m ⊕ Unit) : rows i = R (er i) := by
    apply Fin.ext
    exact_mod_cast (hR i).trans (hR₀ (er i)).symm
  have hcols (i : Fin m ⊕ Unit) : cols i = C (ec i) := by
    apply Fin.ext
    exact_mod_cast (hC i).trans (hC₀ (ec i)).symm
  have hunit : IsUnit (H.submatrix rows cols) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    have hM : H.submatrix rows cols = anchorBorder A b v t := by
      apply Matrix.ext
      rintro (i | ⟨⟩) (j | ⟨⟩) <;> rfl
    rw [hM, anchor_border_det A B b v t hAB, show anchorSchur B b v t = χ from hSchur]
    have hdet := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact mul_ne_zero (fun hz => by rw [hz, zero_mul] at hdet; exact zero_ne_one hdet) hχ
  have hloc := hp.trans (embedded_full_inverse_reordered R C rows cols er ec hrows hcols hunit)
  have hcut : HasSquareCutBefore (fun i => (rows (Sum.inl i)).val)
      (fun i => (cols (Sum.inl i)).val) l := by
    intro i
    have hx := hR (Sum.inl i)
    have hy := hC (Sum.inl i)
    rw [her] at hx
    rw [hec] at hy
    have hr := rowPos_cast E i
    have hc := colPos_cast E i
    change E.col (Fin.last m) = 0 at en
    rw [en, sub_zero] at hr hc
    have hh := hpriv i
    change rowPos E i < l ↔ colPos E i < l at hh
    change (rows (Sum.inl i)).val < l ↔ (cols (Sum.inl i)).val < l
    omega
  exact ⟨cellBorderWindowOfFlags hw _ rows cols B hb hext hloc hAB hBA hcut χ hχ hSchur, rfl⟩

/-- The two central boundaries of the actual coequal cell are strict on its
own proper matrix. This is read from the legal mark and the original whole,
not from the local forest of the mate already being native. -/
theorem legal_coequal_cell_central_squares {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {Y : Diagram} (hY : IsConnectedSkew Y)
    (hs : cellSchur Y = cellSchur η.E) :
    HasSquareCutBefore (rowPos (chartBeta Y)) (colPos (chartBeta Y)) (η.width + 1) ∧
    HasSquareCutBefore (rowPos (chartBeta Y)) (colPos (chartBeta Y)) η.period.toNat := by
  obtain ⟨hl, _, hr, _, _⟩ := individual_middle_from_legal_cell hη hq hY hs
  let P := (cellProfile Y).2
  let B := chartBeta Y
  have hrw (i : Fin (cellProfile Y).1) : (rowPos B i : ℤ) = P.xi i.succ := by
    have h := rowPos_cast B i
    change (rowPos B i : ℤ) = P.xi i.succ - P.zeta (Fin.last _) at h
    rwa [P.zeta_last, sub_zero] at h
  have hcl (i : Fin (cellProfile Y).1) : (colPos B i : ℤ) = P.zeta i.castSucc := by
    have h := colPos_cast B i
    change (colPos B i : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last _) at h
    rwa [P.zeta_last, sub_zero] at h
  constructor
  · intro i
    have h := hr i
    change (η.width : ℤ) < P.xi i.succ ↔ (η.width : ℤ) < P.zeta i.castSucc at h
    change rowPos B i < η.width + 1 ↔ colPos B i < η.width + 1
    have hx := hrw i
    have hy := hcl i
    omega
  · intro i
    have h := hl i
    change P.xi i.succ < (η.period.toNat : ℤ) ↔ P.zeta i.castSucc < (η.period.toNat : ℤ) at h
    change rowPos B i < η.period.toNat ↔ colPos B i < η.period.toNat
    have hx := hrw i
    have hy := hcl i
    omega

end PlacedHeads
end SkewRestorationBash
