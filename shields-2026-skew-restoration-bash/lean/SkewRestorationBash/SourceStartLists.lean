/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryWindowGate

/-!
# The start lists of the two readings of a source, as lists

The data that makes two lists of integers the native birth start lists of the two readings of a
source: strictly increasing, positive, each start below the period ending below it, the first
private window of one the reflection about `p + w - B` of the other, and the relation of the head
windows to the caps.  The data is symmetric in the two lists, and gives the cap, private, reflected
head and later segments of a `MixedSourceBirthWindows` for either order.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **The window data of two start lists** `Lm` (the reading `rotate F`) and `Lp` (the reading
`F`), for period `p`, width `w` and prime span `B`. -/
structure SourceStartLists (p w B : ℤ) (Lm Lp : List ℤ) : Prop where
  hw0 : 0 ≤ w
  hwp : w + 1 ≤ p
  sortedM : Lm.Pairwise (· < ·)
  sortedP : Lp.Pairwise (· < ·)
  posM : ∀ a ∈ Lm, 1 ≤ a
  posP : ∀ a ∈ Lp, 1 ≤ a
  seatM : ∀ a ∈ Lm, a < p → a + B < p
  seatP : ∀ a ∈ Lp, a < p → a + B < p
  priv : Lp.filter (fun x => decide (w + 1 ≤ x ∧ x < p)) =
    mixedBirthReflect (p + w - B) (Lm.filter (fun x => decide (w + 1 ≤ x ∧ x < p)))
  suffixM : (mixedBirthReflect (p + w - B) (Lp.filter (fun x => decide (p ≤ x ∧ x < p + w + 1))) =
      0 :: Lm.filter (fun x => decide (x < w + 1))) ∨
    ∃ early : List ℤ, Lm.filter (fun x => decide (x < w + 1)) =
      early ++ mixedBirthReflect (p + w - B) (Lp.filter (fun x => decide (p ≤ x ∧ x < p + w + 1)))
  suffixP : (mixedBirthReflect (p + w - B) (Lm.filter (fun x => decide (p ≤ x ∧ x < p + w + 1))) =
      0 :: Lp.filter (fun x => decide (x < w + 1))) ∨
    ∃ early : List ℤ, Lp.filter (fun x => decide (x < w + 1)) =
      early ++ mixedBirthReflect (p + w - B) (Lm.filter (fun x => decide (p ≤ x ∧ x < p + w + 1)))

/-- The data is symmetric in the two lists. -/
theorem SourceStartLists.symm {p w B : ℤ} {Lm Lp : List ℤ} (h : SourceStartLists p w B Lm Lp) :
    SourceStartLists p w B Lp Lm where
  hw0 := h.hw0
  hwp := h.hwp
  sortedM := h.sortedP
  sortedP := h.sortedM
  posM := h.posP
  posP := h.posM
  seatM := h.seatP
  seatP := h.seatM
  priv := by rw [h.priv, mixedBirthReflect_reflect]
  suffixM := h.suffixP
  suffixP := h.suffixM

/-- **The windows of a source from the list data.** -/
theorem SourceStartLists.windows {p w B : ℤ} {Lm Lp : List ℤ} (h : SourceStartLists p w B Lm Lp) :
    ∃ W : MixedSourceBirthWindows p w B, Lm = W.minus ∧ Lp = W.plus ∧
      W.capMinus = Lm.filter (fun x => decide (x < w + 1)) ∧
      W.capPlus = Lp.filter (fun x => decide (x < w + 1)) ∧
      W.privateMinus = Lm.filter (fun x => decide (w + 1 ≤ x ∧ x < p)) := by
  classical
  have hsM := list_split_four Lm h.sortedM h.hwp (show p ≤ p + w + 1 by have := h.hw0; omega)
  have hsP := list_split_four Lp h.sortedP h.hwp (show p ≤ p + w + 1 by have := h.hw0; omega)
  let E : ℤ := p + w - B
  let capM := Lm.filter (fun x => decide (x < w + 1))
  let capP := Lp.filter (fun x => decide (x < w + 1))
  let privM := Lm.filter (fun x => decide (w + 1 ≤ x ∧ x < p))
  let privP := Lp.filter (fun x => decide (w + 1 ≤ x ∧ x < p))
  let segM := Lm.filter (fun x => decide (p ≤ x ∧ x < p + w + 1))
  let segP := Lp.filter (fun x => decide (p ≤ x ∧ x < p + w + 1))
  let latM := Lm.filter (fun x => decide (p + w + 1 ≤ x))
  let latP := Lp.filter (fun x => decide (p + w + 1 ≤ x))
  have hrefl : privP = mixedBirthReflect E privM := h.priv
  refine ⟨{ capMinus := capM
            capPlus := capP
            privateMinus := privM
            headMinus := mixedBirthReflect E segP
            headPlus := mixedBirthReflect E segM
            laterMinus := latM
            laterPlus := latP
            private_sorted := (h.sortedM.filter _).imp le_of_lt
            head_minus_sorted := (mixedBirthReflect_pairwise (h.sortedP.filter _)).imp le_of_lt
            head_plus_sorted := (mixedBirthReflect_pairwise (h.sortedM.filter _)).imp le_of_lt
            cap_minus_suffix := h.suffixM
            cap_plus_suffix := h.suffixP
            cap_minus_nonneg := fun a ha => by
              have := h.posM a (List.mem_filter.mp ha).1; omega
            cap_plus_nonneg := fun a ha => by
              have := h.posP a (List.mem_filter.mp ha).1; omega
            private_seats := fun a ha => by
              simp only [privM, List.mem_filter, decide_eq_true_eq] at ha
              have := h.seatM a ha.1 ha.2.2
              omega
            head_minus_seats := fun a ha => by
              simp only [segP, mem_mixedBirthReflect, List.mem_filter, decide_eq_true_eq] at ha
              omega
            head_plus_seats := fun a ha => by
              simp only [segM, mem_mixedBirthReflect, List.mem_filter, decide_eq_true_eq] at ha
              omega
            later_minus_bound := fun a ha => by
              simp only [latM, List.mem_filter, decide_eq_true_eq] at ha
              omega
            later_plus_bound := fun a ha => by
              simp only [latP, List.mem_filter, decide_eq_true_eq] at ha
              omega }, ?_, ?_, rfl, rfl, rfl⟩
  · have h1 := mixedBirthReflect_reflect E segM
    have h2 : Lm = capM ++ (privM ++ (segM ++ latM)) := hsM
    refine h2.trans ?_
    dsimp only [MixedSourceBirthWindows.minus]
    rw [h1]
  · have h1 := mixedBirthReflect_reflect E segP
    have h2 : Lp = capP ++ (mixedBirthReflect E privM ++ (segP ++ latP)) := by
      rw [← hrefl]; exact hsP
    refine h2.trans ?_
    dsimp only [MixedSourceBirthWindows.plus]
    rw [h1]

set_option maxHeartbeats 1600000 in
/-- **The window data of the source start lists from the cap relation.** -/
theorem source_start_lists_of_suffix {N : ℕ} {ω : MarkedInner} {D : Diagram}
    (hF : IsConnectedSkew (ω.compose D)) (g : OrdinarySourceGrid (N := N) ω D)
    (hsuf : OrdinaryCapHeadSuffix ω D)
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (c : SkewCornerDescent.Matrix.SelectedCoordinate P hP) (hB0 : 0 < CornerGluing.span P)
    (hBw : CornerGluing.span P ≤ ω.width) :
    SourceStartLists (ω.period : ℤ) (ω.width : ℤ) (CornerGluing.span P : ℤ)
      (selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2))
      (selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)) := by
  classical
  have hFr : IsConnectedSkew (rotate (ω.compose D)) := isConnectedSkew_rotate hF
  have hNFr : span (rotate (ω.compose D)) = N + 1 := span_rotate.trans g.hNF
  let Rf : NoTailRead N := oneTailOriginalRead (ω.compose D) hF g.hNF false
  let Rr : NoTailRead N := oneTailOriginalRead (ω.compose D) hF g.hNF true
  have hRf : Rf.diagram = ω.compose D := rfl
  have hRr : Rr.diagram = rotate (ω.compose D) := rfl
  have hw0 : 0 < ω.width := by omega
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period :=
    Int.toNat_of_nonneg (by
      by_contra h
      have := Int.toNat_of_nonpos (not_le.mp h).le
      have := g.hp
      omega)
  have hM2 := g.hM
  -- the three cuts of each reading
  have cutW : ∀ (X : Diagram) (cx : OrdinaryRibbonGridCuts X (span D) ω.period.toNat ω.width),
      HasPhysicalSquareCutBefore X (ω.width + 1) := fun X cx => by
    simpa using cx.2 0 (by omega)
  have cutP : ∀ (X : Diagram) (cx : OrdinaryRibbonGridCuts X (span D) ω.period.toNat ω.width),
      HasPhysicalSquareCutBefore X ω.period.toNat := fun X cx => by
    simpa using cx.1 1 (by omega) (by omega)
  have cutQ : ∀ (X : Diagram) (cx : OrdinaryRibbonGridCuts X (span D) ω.period.toNat ω.width),
      HasPhysicalSquareCutBefore X (ω.period.toNat + ω.width + 1) := fun X cx => by
    simpa [Nat.add_assoc] using cx.2 1 (by omega)
  have hwp' : (ω.width : ℤ) + 1 ≤ ω.period := by have := g.hp; omega
  -- the two start lists
  let B : ℤ := (CornerGluing.span P : ℤ)
  let E : ℤ := (ω.period : ℤ) + ω.width - B
  have hE : E = (ω.period : ℤ) + ω.width - (CornerGluing.span P : ℤ) := rfl
  have hBd : B = (CornerGluing.span P : ℤ) := rfl
  let Lm := selectedNativeBirthStarts (hD := hP)
    (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2)
  let Lp := selectedNativeBirthStarts (hD := hP)
    (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)
  have hLm : Lm.Pairwise (· < ·) := selectedNativeBirthStarts_pairwise _
  have hLp : Lp.Pairwise (· < ·) := selectedNativeBirthStarts_pairwise _
  have posM : ∀ a ∈ Lm, 1 ≤ a := fun a ha => by
    obtain ⟨i, j, hia, hi0, -⟩ := selected_start_placed_span Rr hFr ha
    omega
  have posP : ∀ a ∈ Lp, 1 ≤ a := fun a ha => by
    obtain ⟨i, j, hia, hi0, -⟩ := selected_start_placed_span Rf hF ha
    omega
  have seatM : ∀ a ∈ Lm, a < ω.period → a + B < ω.period := fun a ha h => by
    have := selected_start_seat Rr hFr ha (cutP _ g.cFr) (by omega)
    omega
  have seatP : ∀ a ∈ Lp, a < ω.period → a + B < ω.period := fun a ha h => by
    have := selected_start_seat Rf hF ha (cutP _ g.cF) (by omega)
    omega
  have hrotF : Rr.diagram = rotate Rf.diagram := rfl
  have hrotR : Rf.diagram = rotate Rr.diagram := (rotate_rotate (D := ω.compose D)).symm
  -- the first private windows reflect
  let privM := Lm.filter (fun x => decide ((ω.width : ℤ) + 1 ≤ x ∧ x < (ω.period : ℤ)))
  let privP := Lp.filter (fun x => decide ((ω.width : ℤ) + 1 ≤ x ∧ x < (ω.period : ℤ)))
  have hrefl : privP = mixedBirthReflect E privM := by
    apply list_eq_of_mem_iff (hLp.filter _) (mixedBirthReflect_pairwise (hLm.filter _))
    intro x
    simp only [List.mem_filter, decide_eq_true_eq, mem_mixedBirthReflect]
    constructor
    · rintro ⟨hx, hlo, hhi⟩
      have hs := seatP x hx hhi
      have := private_start_reflect (hD := hP) Rf Rr hF hFr hrotF g.hN g.hp (by omega) g.cF.2
        g.hWordsF hx (by omega) (by omega)
      refine ⟨?_, by omega, by omega⟩
      have e : E - x = (ω.period.toNat : ℤ) + ω.width - (CornerGluing.span P : ℤ) - x := by
        omega
      rw [e]
      exact this
    · rintro ⟨hy, hlo, hhi⟩
      have hs := seatM _ hy (by omega)
      have := private_start_reflect (hD := hP) Rr Rf hFr hF hrotR g.hN g.hp (by omega) g.cFr.2
        g.hWordsR hy (by omega) (by omega)
      refine ⟨?_, by omega, by omega⟩
      have e : (ω.period.toNat : ℤ) + ω.width - (CornerGluing.span P : ℤ) - (E - x) = x := by
        omega
      rw [e] at this
      exact this
  have hsuf' := hsuf hF g c hB0 hBw
  exact
    { hw0 := by positivity
      hwp := hwp'
      sortedM := hLm
      sortedP := hLp
      posM := posM
      posP := posP
      seatM := seatM
      seatP := seatP
      priv := hrefl
      suffixM := hsuf'.1
      suffixP := hsuf'.2 }

end SkewRestorationBash
