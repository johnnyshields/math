/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceIndexTwoWeakTail
import SkewExistenceAyb.ForceInputs.GapFacts

/-! # Weak windows from an actual selected ending

At the shortest lost address `l=e+1`, the incoming distance is exactly one.
The preceding block can therefore be the genuine singleton immediately before
each placement. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.ClosingColumn SkewExistenceAyb.ClosingInternal
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Slab SkewExistenceAyb.LastCol

variable {X : Diagram} {N L : ℕ} {hX : IsConnectedSkew X}

/-- The initial excess carried by the actual `Heading` gives the actual cut
at its remainder; no extra cut is postulated. -/
theorem selected_heading_initial_cut (hX : IsConnectedSkew X)
    {u : PowerSeries HField} {c rem : ℕ → ℕ} {j i : ℕ}
    (E : Ending u (fun h => (c h : HField)) rem j i)
    (US' UP' : Finset (Fin (L + 1)))
    (H : Heading E (gapS X 0 L) (gapP X 0 L) US' UP')
    (fit : rem i ≤ L) (spanFit : rem i < span X) : IsCut X (rem i) := by
  exact (isCut_iff_window hX fit spanFit).2 H.initial

/-- Both directed inclusions are literally the containment proved for the
selected ending, after its actual turned terminal mask and ending mask are
identified with the two placed windows. -/
theorem selected_heading_window_inclusions {u : PowerSeries HField} {c rem : ℕ → ℕ} {j i A B : ℕ}
    (E : Ending u (fun h => (c h : HField)) rem j i)
    (US UP US' UP' : Finset (Fin (L + 1))) (H : Heading E US UP US' UP')
    (sourceS : gapS X A (rem i) = turnSet (window UP' 0 (rem i)))
    (sourceP : gapP X A (rem i) = turnSet (window US' 0 (rem i)))
    (targetS : gapS X B (rem i) = E.S) (targetP : gapP X B (rem i) = E.P) :
    gapS X A (rem i) ⊆ gapS X B (rem i) ∧ gapP X B (rem i) ⊆ gapP X A (rem i) := by
  rw [sourceS, targetS, sourceP, targetP]
  exact H.sub

/-- On a genuine single-site weak block, its input and test supports coincide:
the two cuts force zero excess over that site. -/
theorem singleton_cut_block_balanced (hX : IsConnectedSkew X) {s : ℕ}
    (W : CutGap X s 0) : gapS X s 0 = gapP X s 0 := by
  let V := W.mask hX
  have card : (gapS X s 0).card = (gapP X s 0).card := V.card_eq
  ext x
  fin_cases x
  by_cases hs : (0 : Fin 1) ∈ gapS X s 0
  · have S : gapS X s 0 = {0} := by
      ext y
      fin_cases y
      simp [hs]
    have pcard : (gapP X s 0).card = 1 := by rw [S] at card; simpa using card.symm
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp pcard
    fin_cases z
    rw [hz]
    simp [hs]
  · have S : gapS X s 0 = ∅ := by
      ext y
      fin_cases y
      simp [hs]
    have pcard : (gapP X s 0).card = 0 := by rw [S] at card; simpa using card.symm
    have P : gapP X s 0 = ∅ := Finset.card_eq_zero.mp pcard
    simp [hs, P]

/-- A real one-site cut block is determined by its physical input bit alone;
the test bit is forced by the two cuts. -/
theorem shortest_block_of_one_input_bit (hX : IsConnectedSkew X) {s t : ℕ}
    (W : CutGap X s 0) (T : CutGap X t 0)
    (Y : s ∈ boundaryY X ↔ t ∈ boundaryY X) :
    gapS X s 0 = gapS X t 0 ∧ gapP X s 0 = gapP X t 0 := by
  have S : gapS X s 0 = gapS X t 0 := by
    ext x
    fin_cases x
    simp only [gapS, mem_filter, mem_univ, true_and, add_zero]
    exact Y
  refine ⟨S, ?_⟩
  rw [← singleton_cut_block_balanced hX W, S, singleton_cut_block_balanced hX T]

/-- The shortest physical incoming block has width zero (one position). Actual
label comparisons at exactly that position give both weak-mask equalities. -/
theorem shortest_preceding_block {A B : ℕ}
    (Y : (A - 1 ∈ boundaryY X ↔ B - 1 ∈ boundaryY X))
    (P : (A - 1 ∈ boundaryX X ↔ B - 1 ∈ boundaryX X)) :
    gapS X (A - 1) 0 = gapS X (B - 1) 0 ∧
      gapP X (A - 1) 0 = gapP X (B - 1) 0 := by
  apply gap_congr (X := X)
  · intro x hx
    have : x = 0 := by omega
    simpa [this] using Y
  · intro x hx
    have : x = 0 := by omega
    simpa [this] using P

/-- The shortest incoming weak-tail datum is constructed from the actual selected
heading. The turned terminal and ending masks are identified with the placed
windows, and the reference window is read on its actual initial translation. -/
theorem shortest_included_of_selected_heading (hX : IsConnectedSkew X) {N A B : ℕ}
    {u : PowerSeries HField} {c rem : ℕ → ℕ} {j i : ℕ}
    (E : Ending u (fun h => (c h : HField)) rem j i)
    (US' UP' : Finset (Fin (L + 1)))
    (H : Heading E (gapS X 0 L) (gapP X 0 L) US' UP')
    (fit : rem i ≤ L) (spanFit : rem i < span X)
    (sourceS : gapS X A (rem i) = turnSet (window UP' 0 (rem i)))
    (sourceP : gapP X A (rem i) = turnSet (window US' 0 (rem i)))
    (targetS : gapS X B (rem i) = E.S) (targetP : gapP X B (rem i) = E.P)
    (shiftY : ∀ x ≤ rem i, (B + x ∈ boundaryY X ↔ x ∈ boundaryY X))
    (shiftX : ∀ x ≤ rem i, (B + x ∈ boundaryX X ↔ x ∈ boundaryX X))
    (roomA : 1 < A) (roomB : 1 < B)
    (beforeA : IsCut X (A - 2)) (baseA : IsCut X (A - 1))
    (beforeB : IsCut X (B - 2)) (baseB : IsCut X (B - 1))
    (lastY : A - 1 ∈ boundaryY X ↔ B - 1 ∈ boundaryY X)
    (endA : A + rem i < N) (endB : B + rem i < N) :
    Included (N := N) hX A B 0 (rem i) := by
  have cut := selected_heading_initial_cut hX E US' UP' H fit spanFit
  have inc := selected_heading_window_inclusions E (gapS X 0 L) (gapP X 0 L) US' UP' H
    sourceS sourceP targetS targetP
  have W : CutGap X (A - 1) 0 :=
    ⟨by omega, by simpa only [show A - 1 - 1 = A - 2 by omega] using beforeA,
      by simpa using baseA⟩
  have T : CutGap X (B - 1) 0 :=
    ⟨by omega, by simpa only [show B - 1 - 1 = B - 2 by omega] using beforeB,
      by simpa using baseB⟩
  have block := shortest_block_of_one_input_bit hX W T lastY
  have equal := gap_congr (X := X) (s := B) (t := 0) (m := rem i)
    (fun x hx => by simpa using shiftY x hx) (fun x hx => by simpa using shiftX x hx)
  have subS : gapS X A (rem i) ⊆ gapS X 0 (rem i) := by rw [← equal.1]; exact inc.1
  have subP : gapP X 0 (rem i) ⊆ gapP X A (rem i) := by rw [← equal.2]; exact inc.2
  have win := window_of_translate (hX := hX) (N := N) (s := A) (t := B) (a := rem i + 1)
    (by simpa using cut) (by simpa using shiftY) (by simpa using shiftX)
    (by simpa using subS) (by simpa using subP) (by omega) (by omega)
  refine ⟨roomA, roomB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using beforeA
  · exact baseA
  · simpa using beforeB
  · exact baseB
  · simpa using block.1
  · simpa using block.2
  · simpa using win.windowS
  · simpa using win.windowP
  · simpa using win.total
  · simpa using win.weak
  · simpa using win.unit
  · simpa using win.end₁
  · simpa using win.end₂

/-- At the first lost index `l=e+1`, the actual input distance is one. The
selected ending window pays the output exactly when it fits through `rem i`;
otherwise the original individual high kernel difference remains. -/
theorem shortest_lost_read_or_high (hX : IsConnectedSkew X) (hN : span X = N)
    {A B e v : ℕ} {u : PowerSeries HField} {c rem : ℕ → ℕ} {j i : ℕ}
    (E : Ending u (fun h => (c h : HField)) rem j i)
    (US' UP' : Finset (Fin (L + 1)))
    (H : Heading E (gapS X 0 L) (gapP X 0 L) US' UP')
    (fit : rem i ≤ L) (spanFit : rem i < span X)
    (sourceS : gapS X A (rem i) = turnSet (window UP' 0 (rem i)))
    (sourceP : gapP X A (rem i) = turnSet (window US' 0 (rem i)))
    (targetS : gapS X B (rem i) = E.S) (targetP : gapP X B (rem i) = E.P)
    (shiftY : ∀ x ≤ rem i, (B + x ∈ boundaryY X ↔ x ∈ boundaryY X))
    (shiftX : ∀ x ≤ rem i, (B + x ∈ boundaryX X ↔ x ∈ boundaryX X))
    (roomA : 1 < A) (roomB : 1 < B)
    (beforeA : IsCut X (A - 2)) (baseA : IsCut X (A - 1))
    (beforeB : IsCut X (B - 2)) (baseB : IsCut X (B - 1))
    (lastY : A - 1 ∈ boundaryY X ↔ B - 1 ∈ boundaryY X)
    (endA : A + rem i < N) (endB : B + rem i < N) (lost : e + 1 < v) :
    let k := v - (e + 1)
    (∀ r, 1 ≤ r → r ≤ 1 → solSeq hX hN (A - 1) (A - r) = solSeq hX hN (B - 1) (B - r)) ∧
    (kernelEntry hX hN (A + k) (A - 1) - kernelEntry hX hN (B + k) (B - 1) =
      if k ≤ rem i then 0 else
        kernelEntry hX hN (A + k) (A - 1) - kernelEntry hX hN (B + k) (B - 1)) := by
  have P := shortest_included_of_selected_heading hX E US' UP' H fit spanFit
    sourceS sourceP targetS targetP shiftY shiftX roomA roomB beforeA baseA beforeB baseB
    lastY endA endB
  have reads := weak_tail_one_heading hX hN P (p := 1) (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · exact reads.1
  · by_cases kfit : v - (e + 1) ≤ rem i
    · rw [ite_eq_left kfit]
      exact sub_eq_zero.2 (reads.2 (v - (e + 1)) (by omega) kfit)
    · rw [ite_eq_right kfit]

/-- Two actual heading-derived shortest windows pay the coequal profile read if
both reach `v-(e+1)`. No common full block or shared masks between words is required. -/
theorem shortest_two_headings_pay_lost {F G : Diagram} {B d c e v : ℕ} [NeZero B]
    (H : Coequal F G N) (per : PeriodicBelow (facingY H) N B c e)
    (ec : e ≤ c) (cb : c < B) (eb : e < B) (long : 3 * B ≤ N)
    (vB : v < B) (lost : e + 1 < v) (room : e + 1 < c - c % d)
    (qG qF : ℕ)
    (PG : Included (N := N) H.right (c - c % d) B 0 qG)
    (PF : Included (N := N) H.left (c - c % d) B 0 qF)
    (fitG : v - (e + 1) ≤ qG) (fitF : v - (e + 1) ≤ qF) :
    columnProfile (facingY H) B e v
      (-((e + 1 : ℕ) : ZMod B) + ((c - c % d : ℕ) : ZMod B)) =
        columnProfile (facingY H) B e v (-((e + 1 : ℕ) : ZMod B)) := by
  exact paired_weak_tails_pay_lost_address H per ec cb eb long vB (by omega) (by omega) room
    PG PF (by omega) (by omega) fitG fitF

end SkewExistenceAyb.DescLoad
