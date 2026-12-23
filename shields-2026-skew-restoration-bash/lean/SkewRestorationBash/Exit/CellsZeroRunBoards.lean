/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsZeroRunEntering
import SkewRestorationBash.Exit.CellsZeroCut
import SkewRestorationBash.Exit.CellsSpanningZero
import SkewRestorationBash.Exit.CellsFirstAgainst
import SkewRestorationBash.Exit.CellsFreeHeadWords

/-!
# The terminal data of the zero boards of a frame, and the two orientations of a zero run

`noBadZeroGrids_of_frame_runs` takes the terminal data `ZeroRunBoardFacts` of the two native zero
boards as a binder.  The paper chooses it in one sentence:

> Let \(L<w\) be the larger span of the two genuine native components ending at \(w\), with span
> 0 if there is only a unit or absence. ... Choose the native direction with a terminal component
> on \([w-L,w]\).

* **The choice is a case split on the two last columns.**  Let `s_N`, `s_O` be the first outputs at
  which the last column of the inverse of the zero board of `N`, `O` is nonzero (`w` when the column
  is supported at the terminal input alone).  `L = w - min s_N s_O`, and the chosen direction is the
  one attaining the minimum.  `zeroRunBoardFacts_dichotomy` proves, for any two boards whose top
  corners vanish, that `ZeroRunBoardFacts N O L` holds for some `L` or `ZeroRunBoardFacts O N L`
  does.  The `L = 0` case (`support_end`) is the paper's "only a unit or absence".  The `L` here is
  `w` minus the first nonzero output, which is at most the span of the terminal component
  (`gapBoard_last_col_support`) and equals it when the corner of that component is nonzero; the zero
  run needs only the former.
* **The spanning table is not a zero-run case.**  `1 ≤ s` in `ZeroRunBoardFacts.wide` is the
  vanishing of the top corner of both boards (`zero_corner_eq_of_frame` makes the two corners the
  same entry; `zero_corner_zero_of_nonspanning` derives it from `NonspanningZero`).  For a spanning
  table the paper does not run the argument: `rs:terminal-high-blocks` returns the zero/zero pair at
  once (`SpanningZeroWindows`),

  > The same conclusion holds at the zero/zero pair if \(N_0\) is itself connected of full span
  > \(w\).

  and the run theorem concerns what is left: "removes every bad pair except a double-free source
  zero/zero pair of nonspanning native minor."
* **The other orientation is the half-turned run.**  When `O` has the wider terminal component the
  run is read in the half-turned frame (`ZeroRunBoardFacts.mirror` carries the board data across
  `CellsFrameData.mirrorMirror`).  The paired sum of the four head windows is the same for the mate
  and the source, so the mate's window is the source's exactly when the half-turned mate's is the
  half-turned source's (`noBadZeroGrids_of_rotate`), and the grid statement of the half-turned frame
  gives that of the frame.
* **The first grid.**  `fourFreeAt_one_iff` identifies the binder `h1free` (a four-free first grid)
  with the absence of a first start in the four reads: no child starts at `0`, so freeness at the
  first grid is the absence of a start at `p`.

`noBadZeroGrids_of_frame_zero_runs` is the zero-bit grid statement of a frame with the terminal data
derived and the two orientations carried; what it still takes is `SpanningZeroWindows` and the two
`ZeroRunTail`s.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

section Boards

variable {w : ℕ}

/-- The two boards of a native table agree when their flag lists agree. -/
theorem zero_physicalInverse_eq_of_flags (A B : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hr : A.rows = B.rows) (hc : A.cols = B.cols) : A.physicalInverse = B.physicalInverse := by
  apply A.solve_unique
  · exact fun _ hi _ => A.output_absent hi
  · exact fun _ hi _ => B.output_absent (hc ▸ hi)
  · intro i hi j
    rw [A.row_equation hi j, B.row_equation (hr ▸ hi) j]

/-- `wide` without its row hypothesis: the last input is a retained row because the last column
of the inverse is nonzero. -/
theorem ZeroRunBoardFacts.wide' {N O : H8NativeRead w} {s : ℕ} (hs1 : 1 ≤ s) (hsw : s < w)
    (hz : ∀ b : Fin (w + 1), b.val < s → N.zero.physicalInverse b (Fin.last w) = 0)
    (hne : N.zero.physicalInverse ⟨s, by omega⟩ (Fin.last w) ≠ 0)
    (hzO : ∀ b : Fin (w + 1), b.val < s → O.zero.physicalInverse b (Fin.last w) = 0) :
    ZeroRunBoardFacts N O (w - s) := by
  refine ZeroRunBoardFacts.wide hs1 hsw ?_ hz hne hzO
  by_contra hr
  exact hne (N.zero.input_absent hr)

/-- **The case split of the terminal data.**  If the corner of each zero board vanishes (the zero
table is nonspanning), then either the terminal data holds for `N` as the wider direction, or for
`O` as the wider direction (the half-turned run).  The wider direction is the one whose last column
of the inverse starts at the smaller output `s`; `L = w - s`, and `L = 0` when neither last column
leaves the terminal input. -/
theorem zeroRunBoardFacts_dichotomy (N O : H8NativeRead w)
    (hN0 : N.zero.physicalInverse 0 (Fin.last w) = 0)
    (hO0 : O.zero.physicalInverse 0 (Fin.last w) = 0) :
    (∃ L, ZeroRunBoardFacts N O L) ∨ (∃ L, ZeroRunBoardFacts O N L) := by
  classical
  let Q : ℕ → Prop := fun n => w ≤ n ∨ ∃ b : Fin (w + 1), b.val = n ∧
    (N.zero.physicalInverse b (Fin.last w) ≠ 0 ∨ O.zero.physicalInverse b (Fin.last w) ≠ 0)
  have hex : ∃ n, Q n := ⟨w, Or.inl le_rfl⟩
  obtain ⟨s, hsQ, hmin⟩ : ∃ s, Q s ∧ ∀ m < s, ¬ Q m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hsw : s ≤ w := by
    by_contra h
    exact hmin w (by omega) (Or.inl le_rfl)
  have hbelow : ∀ b : Fin (w + 1), b.val < s →
      N.zero.physicalInverse b (Fin.last w) = 0 ∧ O.zero.physicalInverse b (Fin.last w) = 0 := by
    intro b hb
    have hnQ := hmin _ hb
    simp only [Q, not_or, not_exists, not_and, not_not] at hnQ
    exact hnQ.2 b rfl
  by_cases hsweq : s = w
  · left
    refine ⟨0, ZeroRunBoardFacts.support_end (fun b hb => (hbelow b (by omega)).1)
      (fun b hb => (hbelow b (by omega)).2)⟩
  have hslt : s < w := by omega
  obtain ⟨b, hbs, hb⟩ : ∃ b : Fin (w + 1), b.val = s ∧
      (N.zero.physicalInverse b (Fin.last w) ≠ 0 ∨ O.zero.physicalInverse b (Fin.last w) ≠ 0) := by
    rcases hsQ with h | h
    · omega
    · exact h
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hb0 : b = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [hb0] at hb
    rcases hb with h | h
    · exact h hN0
    · exact h hO0
  have hbe : b = ⟨s, by omega⟩ := Fin.ext hbs
  rw [hbe] at hb
  rcases hb with h | h
  · left
    exact ⟨w - s, ZeroRunBoardFacts.wide' hs1 hslt (fun b hb => (hbelow b hb).1) h
      (fun b hb => (hbelow b hb).2)⟩
  · right
    exact ⟨w - s, ZeroRunBoardFacts.wide' hs1 hslt (fun b hb => (hbelow b hb).2) h
      (fun b hb => (hbelow b hb).1)⟩

end Boards

section Mirror

/-- **The zero-bit grid statement of the half-turned frame gives that of the frame.**
The paired sum of the four head windows of a grid is the same for the mate and the source, so
the mate's window is the source's exactly when the half-turned mate's window is the half-turned
source's. -/
theorem noBadZeroGrids_of_rotate {η : MarkedInner} (hη : η.IsLegalNonempty) {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H)
    (hm : NoBadZeroGrids η.rotate (rotate C) (rotate H)) : NoBadZeroGrids η C H := by
  intro n g hFT hHT h1 hgC hfF hfFr hfH hfHr hx hxr
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hFrT := rotate_top hF hFT
  have hHrT := rotate_top hH hHT
  have e1 : η.rotate.compose (rotate C) = rotate (η.compose C) := rotate_compose_eq hC
  have hFT' : (cellProfile (η.rotate.compose (rotate C))).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [e1]; exact hFrT
  have f1 : FreeAt (η.rotate.compose (rotate C)) η.rotate.period.toNat η.rotate.width g := by
    rw [e1, MarkedInner.period_rotate, MarkedInner.width_rotate]; exact hfFr
  have f2 : FreeAt (rotate (η.rotate.compose (rotate C))) η.rotate.period.toNat
      η.rotate.width g := by
    rw [e1, SkewGluing.rotate_rotate, MarkedInner.period_rotate, MarkedInner.width_rotate]
    exact hfF
  have f3 : FreeAt (rotate H) η.rotate.period.toNat η.rotate.width g := by
    rw [MarkedInner.period_rotate, MarkedInner.width_rotate]; exact hfHr
  have f4 : FreeAt (rotate (rotate H)) η.rotate.period.toNat η.rotate.width g := by
    rw [SkewGluing.rotate_rotate, MarkedInner.period_rotate, MarkedInner.width_rotate]; exact hfH
  have x2 : Xw (rotate (rotate C)) (g : ℤ) = 0 := by rw [SkewGluing.rotate_rotate]; exact hx
  have key := hm hFT' hHrT h1 (by rw [span_rotate]; exact hgC) f1 f2 f3 f4 hxr x2
  rw [MarkedInner.period_rotate, MarkedInner.width_rotate] at key
  rw [headWin_congr e1 hFT' hFrT] at key
  have hsum := cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT (grid_fit hη.1 hC hFT g hgC)
  rw [key] at hsum
  exact add_right_cancel hsum

/-- The corner of the zero board is the same for the two directions of a frame. -/
theorem zero_corner_eq_of_frame {η : MarkedInner} {s t : ℤ} {C H : Diagram}
    (D : CellsFrameData η s t C H) :
    D.N.zero.physicalInverse 0 (Fin.last η.width) = D.O.zero.physicalInverse 0 (Fin.last η.width) :=
  turn_corner_eq D.pd.hturnZ

/-- A nonspanning zero table has zero corner. -/
theorem zero_corner_zero_of_nonspanning {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hne : (ω.case = .c ∨ ω.case = .d) → s ≠ t) {w : ℕ}
    (hw : ω.width = w) (N : H8NativeRead w) (hZ : NativeZeroTable ω s t N)
    (hns : NonspanningZero ω s t) : N.zero.physicalInverse 0 (Fin.last w) = 0 :=
  ordinary_weak_zero_raw_corner N.zero (physical_raw_lower w)
    (zero_cut_of_nonspanning hω hph hne hw N hZ hns)

/-- Two native reads whose zero tables are the native table of one mark have the same zero board,
also across two spellings of the width. -/
theorem physicalInverse_eq_of_native_tables {ω : MarkedInner} {s t : ℤ} {w w' : ℕ} (hw : w = w')
    (N : H8NativeRead w) (N' : H8NativeRead w') (hN : NativeZeroTable ω s t N)
    (hN' : NativeZeroTable ω s t N') :
    ∀ (a b : ℕ) (ha : a < w + 1) (ha' : a < w' + 1) (hb : b < w + 1) (hb' : b < w' + 1),
      N'.zero.physicalInverse ⟨a, ha'⟩ ⟨b, hb'⟩ = N.zero.physicalInverse ⟨a, ha⟩ ⟨b, hb⟩ := by
  subst hw
  intro a b ha ha' hb hb'
  have := zero_physicalInverse_eq_of_flags N'.zero N.zero
    (Finset.ext fun i => (hN' i).1.trans (hN i).1.symm)
    (Finset.ext fun i => (hN' i).2.trans (hN i).2.symm)
  rw [this]

/-- The terminal data transports along equal zero boards, also across two spellings of the width. -/
theorem ZeroRunBoardFacts.transport {w w' : ℕ} (hw : w = w') {N O : H8NativeRead w}
    {N' O' : H8NativeRead w'} {L : ℕ} (h : ZeroRunBoardFacts N O L)
    (hN : ∀ (a b : ℕ) (ha : a < w + 1) (ha' : a < w' + 1) (hb : b < w + 1) (hb' : b < w' + 1),
      N'.zero.physicalInverse ⟨a, ha'⟩ ⟨b, hb'⟩ = N.zero.physicalInverse ⟨a, ha⟩ ⟨b, hb⟩)
    (hO : ∀ (a b : ℕ) (ha : a < w + 1) (ha' : a < w' + 1) (hb : b < w + 1) (hb' : b < w' + 1),
      O'.zero.physicalInverse ⟨a, ha'⟩ ⟨b, hb'⟩ = O.zero.physicalInverse ⟨a, ha⟩ ⟨b, hb⟩) :
    ZeroRunBoardFacts N' O' L := by
  subst hw
  have hN' : N'.zero.physicalInverse = N.zero.physicalInverse := by
    ext ⟨a, ha⟩ ⟨b, hb⟩; exact hN a b ha ha hb hb
  have hO' : O'.zero.physicalInverse = O.zero.physicalInverse := by
    ext ⟨a, ha⟩ ⟨b, hb⟩; exact hO a b ha ha hb hb
  cases h with
  | support_end h1 h2 =>
    exact ZeroRunBoardFacts.support_end (fun b hb => by rw [hN']; exact h1 b hb)
      (fun b hb => by rw [hO']; exact h2 b hb)
  | wide hs1 hsw hlr hz hne hzO =>
    exact ZeroRunBoardFacts.wide' hs1 hsw (fun b hb => by rw [hN']; exact hz b hb)
      (by rw [hN']; exact hne) (fun b hb => by rw [hO']; exact hzO b hb)

/-- The half-turned frame's boards are those of the frame with the directions exchanged. -/
theorem ZeroRunBoardFacts.mirror {η : MarkedInner} {s t : ℤ} {C H : Diagram}
    (D : CellsFrameData η s t C H)
    (Dm : CellsFrameData η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H)) {L : ℕ}
    (h : ZeroRunBoardFacts D.O D.N L) : ZeroRunBoardFacts Dm.N Dm.O L := by
  have hw : η.width = η.rotate.width := (MarkedInner.width_rotate η).symm
  refine h.transport hw ?_ ?_
  · exact physicalInverse_eq_of_native_tables hw D.O Dm.N D.tableZR Dm.tableZ
  · have e1 : η.rotate.widthZ - (η.widthZ - s) = s := by rw [MarkedInner.widthZ_rotate]; ring
    have e2 : η.rotate.widthZ - (η.widthZ - t) = t := by rw [MarkedInner.widthZ_rotate]; ring
    have h2 : NativeZeroTable η s t Dm.O := by
      have := Dm.tableZR
      rwa [MarkedInner.rotate_rotate, e1, e2] at this
    exact physicalInverse_eq_of_native_tables hw D.N Dm.O D.tableZ h2

/-- The half-turned frame of the half-turned frame is the frame. -/
def CellsFrameData.mirrorMirror {η : MarkedInner} {s t : ℤ} {C H : Diagram}
    (D : CellsFrameData η s t C H) :
    CellsFrameData η.rotate.rotate (η.rotate.widthZ - (η.widthZ - s))
      (η.rotate.widthZ - (η.widthZ - t)) (rotate (rotate C)) (rotate (rotate H)) := by
  have e1 : η.rotate.widthZ - (η.widthZ - s) = s := by rw [MarkedInner.widthZ_rotate]; ring
  have e2 : η.rotate.widthZ - (η.widthZ - t) = t := by rw [MarkedInner.widthZ_rotate]; ring
  rw [MarkedInner.rotate_rotate, e1, e2, SkewGluing.rotate_rotate, SkewGluing.rotate_rotate]
  exact D

end Mirror

section Tail

/-- **The window equality at a zero/zero pair when the zero table spans.**  The top corner of the
zero board is nonzero exactly when the board is one connected component of full span, and then the
paper returns the mate's pair without a run:

> The same conclusion holds at the zero/zero pair if \(N_0\) is itself connected of full span
> \(w\).

The statement is the conclusion of the zero-bit grid theorem, and it is the only input the case of a
spanning table adds. -/
def SpanningZeroWindows {η : MarkedInner} {s t : ℤ} {C H : Diagram}
    (D : CellsFrameData η s t C H) : Prop :=
  D.N.zero.physicalInverse 0 (Fin.last η.width) ≠ 0 → NoBadZeroGrids η C H

/-- **The inputs of the zero-run theorem that are not derived from the frame, for the native
direction `N` of terminal width `L`.**

* `firstHead`: the first head of the mate at a four-free first grid is a free head native in the
  direction of `N` ("If the true first grid is free, `rs:terminal-high-blocks` returns its complete
  native head in its own direction").
* `firstFree`: a maximal zero run that does not start at the first grid has a four-free first grid.
  The paper separates the cases by the number of first starts: "The one-true-first-start case is
  `subsec:one-first-start-h29a`, so consider either two or neither first starts."  By
  `fourFreeAt_one_iff` this is the neither-start case.  It fails in a chart whose four reads all
  start a child at the first grid and which has such a run.
* `killMirror`: the entrance argument read at the half-turned run kills the inputs supported on
  `[w - L, w]` at its first node ("For the exit apply the same entrance assertion at the actual
  reflected run and carry by \(\psi\) ... Reflection determines the other full edge").
* `exit`: the exit equation of a run that ends before the last grid ("Reflect the actual entering
  equation of the mirrored run for the outgoing edge"), which needs the mirrored free-grid
  statements at the grid `M - e`. -/
structure ZeroRunTail {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ} {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H) (D : CellsFrameData η s t C H) (L : ℕ) :
    Prop where
  firstHead : ∀ {n : ℕ} (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
    FourFreeAt (η.compose C) H η.period.toNat η.width 1 → 1 < span C →
    FreeHeadTangentNative (η.period.toNat + η.width) hHT D.N (centralNativeCellProduct η)
      η.period.toNat
  firstFree : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
    IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → 1 ≤ b →
    FourFreeAt (η.compose C) H η.period.toNat η.width 1
  killMirror : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
    IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → e < span C →
    TerminalKill L
      (headWin (rotate_top hH hHT) η.period.toNat η.width (1 + (span C - e)) -
        headWin (rotate_top (hη.1.isConnectedSkew_compose hC) hFT) η.period.toNat η.width
          (1 + (span C - e)))
  exit : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
    IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → e + 2 ≤ span C →
    RunExitEq hFT hHT η.period.toNat η.width b (e - b - 1) D.N D.O
      (gapRow η.width (centralNativeCellProduct η))

/-- **The zero-bit grid statement of a frame, with the terminal data of the native zero boards
derived.**  Either the zero table spans (`hspan`), or it does not and the boards decide the
direction: `N` is the wider direction, or `O` is and the half-turned frame is the one run. -/
theorem noBadZeroGrids_of_frame_zero_runs {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    (hw : 0 < η.width) (D : CellsFrameData η s t C H)
    (hC2 : 2 ≤ C.card) (hdisc : HasDiscreteInterior C)
    (hintne : (SkewRibbonPeriod.interior C).Nonempty)
    (hC2' : 2 ≤ (rotate C).card) (hdisc' : HasDiscreteInterior (rotate C))
    (hintne' : (SkewRibbonPeriod.interior (rotate C)).Nonempty)
    (hwhole' : cellSchur (η.rotate.compose (rotate C)) = cellSchur (rotate H))
    (Dm : CellsFrameData η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hOne : NoBadOneAt' η s t C H)
    (hOneM : NoBadOneAt' η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hspan : SpanningZeroWindows D)
    (T : ∀ {L : ℕ}, ZeroRunBoardFacts D.N D.O L → ZeroRunTail hη hC hH D L)
    (Tm : ∀ {L : ℕ}, ZeroRunBoardFacts Dm.N Dm.O L →
      ZeroRunTail hη.rotate (isConnectedSkew_rotate hC) (isConnectedSkew_rotate hH) Dm L) :
    NoBadZeroGrids η C H := by
  by_cases hc : D.N.zero.physicalInverse 0 (Fin.last η.width) = 0
  swap
  · exact hspan hc
  have hc' : D.O.zero.physicalInverse 0 (Fin.last η.width) = 0 := by
    rw [← zero_corner_eq_of_frame D]; exact hc
  rcases zeroRunBoardFacts_dichotomy D.N D.O hc hc' with ⟨L, hL⟩ | ⟨L, hL⟩
  · have tl := T hL
    exact noBadZeroGrids_of_frame_runs hη hph hq hC hH hwhole hw D hC2 hdisc hintne hC2' hdisc'
      hintne' hwhole' Dm hOne hOneM tl.firstHead tl.firstFree hL tl.killMirror tl.exit
  · have hLm := ZeroRunBoardFacts.mirror D Dm hL
    have tl := Tm hLm
    have e1 : η.rotate.widthZ - (η.widthZ - s) = s := by rw [MarkedInner.widthZ_rotate]; ring
    have e2 : η.rotate.widthZ - (η.widthZ - t) = t := by rw [MarkedInner.widthZ_rotate]; ring
    have hwhole'' : cellSchur (η.rotate.rotate.compose (rotate (rotate C))) =
        cellSchur (rotate (rotate H)) := by
      rw [MarkedInner.rotate_rotate, SkewGluing.rotate_rotate, SkewGluing.rotate_rotate]
      exact hwhole
    have hOne'' : NoBadOneAt' η.rotate.rotate (η.rotate.widthZ - (η.widthZ - s))
        (η.rotate.widthZ - (η.widthZ - t)) (rotate (rotate C)) (rotate (rotate H)) := by
      rw [MarkedInner.rotate_rotate, e1, e2, SkewGluing.rotate_rotate, SkewGluing.rotate_rotate]
      exact hOne
    have key : NoBadZeroGrids η.rotate (rotate C) (rotate H) :=
      @noBadZeroGrids_of_frame_runs η.rotate hη.rotate _ _ (hη.isPhases_rotate hph)
      (by rwa [MarkedInner.period_rotate]) _ _ (isConnectedSkew_rotate hC)
      (isConnectedSkew_rotate hH)
      hwhole' (by rwa [MarkedInner.width_rotate]) Dm hC2' hdisc' hintne'
      (by rw [SkewGluing.rotate_rotate]; exact hC2)
      (by rw [SkewGluing.rotate_rotate]; exact hdisc)
      (by rw [SkewGluing.rotate_rotate]; exact hintne) hwhole'' D.mirrorMirror hOneM hOne''
      tl.firstHead tl.firstFree _ hLm tl.killMirror tl.exit
    exact noBadZeroGrids_of_rotate hη hC hH hwhole key

end Tail

section FirstGrid

/-- A read starts a full child at the first grid. -/
def StartsAtFirstGrid (D : Diagram) (p w : ℕ) : Prop :=
  PlacedPositiveComponent (chartBeta D) p (p + (p + w))

/-- A read that is free at the first grid starts no child there. -/
theorem not_startsAtFirstGrid_of_freeAt {D : Diagram} {p w : ℕ} (h : FreeAt D p w 1) :
    ¬ StartsAtFirstGrid D p w := by
  have := h.1.2
  simpa [StartsAtFirstGrid] using this

/-- **A read is free at the first grid exactly when it starts no child there.**  No child starts at
position `0`, so the only obstruction to freeness is a start at `p`. -/
theorem freeAt_one_iff_not_startsAtFirstGrid {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H) (hgC : 1 < span C)
    {D : Diagram} (hD : D = η.compose C ∨ D = rotate (η.compose C) ∨ D = H ∨ D = rotate H) :
    FreeAt D η.period.toNat η.width 1 ↔ ¬ StartsAtFirstGrid D η.period.toNat η.width := by
  refine ⟨not_startsAtFirstGrid_of_freeAt, fun hs => ?_⟩
  have hDc : IsConnectedSkew D := by
    rcases hD with rfl | rfl | rfl | rfl
    · exact hη.isConnectedSkew_compose hC
    · exact isConnectedSkew_rotate (hη.isConnectedSkew_compose hC)
    · exact hH
    · exact isConnectedSkew_rotate hH
  exact freeAt_of_no_start hη hq hC hC₂ hd hne hH hwhole le_rfl hgC hD
    (by simpa using not_placed_at_zero hDc) (by simpa [StartsAtFirstGrid] using hs)

/-- **The first grid is free in the four reads exactly when none of them starts a child there.** -/
theorem fourFreeAt_one_iff {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (hgC : 1 < span C) :
    FourFreeAt (η.compose C) H η.period.toNat η.width 1 ↔
      (¬ StartsAtFirstGrid H η.period.toNat η.width ∧
        ¬ StartsAtFirstGrid (rotate H) η.period.toNat η.width ∧
        ¬ StartsAtFirstGrid (η.compose C) η.period.toNat η.width ∧
        ¬ StartsAtFirstGrid (rotate (η.compose C)) η.period.toNat η.width) := by
  have key := fun {D : Diagram} (hD : D = η.compose C ∨ D = rotate (η.compose C) ∨ D = H ∨
      D = rotate H) => freeAt_one_iff_not_startsAtFirstGrid hη hq hC hC₂ hd hne hH hwhole hgC hD
  have hH1 := @key H (Or.inr (Or.inr (Or.inl rfl)))
  have hH2 := @key (rotate H) (Or.inr (Or.inr (Or.inr rfl)))
  have hF1 := @key (η.compose C) (Or.inl rfl)
  have hF2 := @key (rotate (η.compose C)) (Or.inr (Or.inl rfl))
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨hH1.mp a, hH2.mp b, hF1.mp c, hF2.mp d⟩,
    fun ⟨a, b, c, d⟩ => ⟨hH1.mpr a, hH2.mpr b, hF1.mpr c, hF2.mpr d⟩⟩

end FirstGrid

end SkewRestorationBash
