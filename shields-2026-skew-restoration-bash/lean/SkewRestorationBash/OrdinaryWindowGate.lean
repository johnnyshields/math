/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PrivateStartReflect
import SkewRestorationBash.BalancedPlacedCounts
import SkewRestorationBash.BalancedBirthTarget
import SkewRestorationBash.WindowCounts

/-!
# The source birth windows of the ordinary balanced reading

The native birth start lists of the source `F = ω.compose D` and of its half-turn are split at the
grid cuts into the cap window `[0, w]`, the first private window `[w + 1, p)`, the second head
window `[p, p + w]` and the later starts.  Every start lies wholly inside its window (the seat
bounds), the first private window of `F` is the reflection about `p + w - B` of that of the
half-turn (translate to the last private window, then half-turn), and the lists are strictly
increasing.  What remains for `MixedSourceBirthWindows` is the relation of the second head window
of each reading to the cap window of the other (`OrdinaryCapHeadSuffix`), which is the cap
replacement step of the paper and is carried as a named hypothesis.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- A strictly increasing list is the part below a threshold followed by the rest. -/
theorem list_split_filter (L : List ℤ) (hL : L.Pairwise (· < ·)) (c : ℤ) :
    L = L.filter (fun x => decide (x < c)) ++ L.filter (fun x => decide (¬ x < c)) := by
  induction L with
  | nil => simp
  | cons x l ih =>
    rw [List.pairwise_cons] at hL
    by_cases hx : x < c
    · have h := ih hL.2
      simp only [List.filter_cons, hx, decide_true, ite_true]
      simp only [not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      rw [List.cons_append, ← h]
    · have h1 : l.filter (fun y => decide (y < c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have := hL.1 y hy
        simp only [decide_eq_true_eq, not_lt]
        omega
      have hcx : c ≤ x := not_lt.mp hx
      have h3 : l.filter (fun y => decide (c ≤ y)) = l := by
        rw [List.filter_eq_self]
        intro y hy
        have := hL.1 y hy
        simp only [decide_eq_true_eq]
        omega
      simp [hx, h1, hcx, h3]

theorem mem_mixedBirthReflect {E a : ℤ} {xs : List ℤ} :
    a ∈ mixedBirthReflect E xs ↔ E - a ∈ xs := by
  unfold mixedBirthReflect
  simp only [List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨E - a, h, by ring⟩

theorem mixedBirthReflect_reflect (E : ℤ) (xs : List ℤ) :
    mixedBirthReflect E (mixedBirthReflect E xs) = xs := by
  unfold mixedBirthReflect
  simp [List.map_reverse]

theorem mixedBirthReflect_pairwise {E : ℤ} {xs : List ℤ} (h : xs.Pairwise (· < ·)) :
    (mixedBirthReflect E xs).Pairwise (· < ·) := by
  unfold mixedBirthReflect
  rw [List.pairwise_map, List.pairwise_reverse]
  exact h.imp (fun {a b} hab => by show E - b < E - a; omega)

/-- A strictly increasing list is the concatenation of its parts in four consecutive windows. -/
theorem list_split_four (L : List ℤ) (hL : L.Pairwise (· < ·)) {c₁ c₂ c₃ : ℤ} (h₁₂ : c₁ ≤ c₂)
    (h₂₃ : c₂ ≤ c₃) :
    L = L.filter (fun x => decide (x < c₁)) ++
      (L.filter (fun x => decide (c₁ ≤ x ∧ x < c₂)) ++
        (L.filter (fun x => decide (c₂ ≤ x ∧ x < c₃)) ++ L.filter (fun x => decide (c₃ ≤ x)))) := by
  classical
  set B := L.filter (fun x => decide (¬ x < c₁)) with hB
  have hBs : B.Pairwise (· < ·) := hL.filter _
  set B₂ := B.filter (fun x => decide (¬ x < c₂)) with hB₂
  have hB₂s : B₂.Pairwise (· < ·) := hBs.filter _
  have e1 := list_split_filter L hL c₁
  have e2 := list_split_filter B hBs c₂
  have e3 := list_split_filter B₂ hB₂s c₃
  have f2 : B.filter (fun x => decide (x < c₂)) =
      L.filter (fun x => decide (c₁ ≤ x ∧ x < c₂)) := by
    rw [hB, List.filter_filter]
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_lt]
    omega
  have f3 : B₂.filter (fun x => decide (x < c₃)) =
      L.filter (fun x => decide (c₂ ≤ x ∧ x < c₃)) := by
    rw [hB₂, hB, List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_lt]
    omega
  have f4 : B₂.filter (fun x => decide (¬ x < c₃)) = L.filter (fun x => decide (c₃ ≤ x)) := by
    rw [hB₂, hB, List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_lt]
    omega
  rw [f3, f4] at e3
  rw [f2] at e2
  calc L = L.filter (fun x => decide (x < c₁)) ++ B := e1
    _ = L.filter (fun x => decide (x < c₁)) ++
        (L.filter (fun x => decide (c₁ ≤ x ∧ x < c₂)) ++ B₂) :=
      congrArg (fun t => L.filter (fun x => decide (x < c₁)) ++ t) e2
    _ = _ := congrArg (fun t => L.filter (fun x => decide (x < c₁)) ++
        (L.filter (fun x => decide (c₁ ≤ x ∧ x < c₂)) ++ t)) e3

theorem list_eq_of_mem_iff {l₁ l₂ : List ℤ} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (h : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ hab hba => absurd hab (not_lt.mpr hba.le))
    h₁ h₂ ((List.perm_ext_iff_of_nodup (h₁.imp (fun h => h.ne)) (h₂.imp (fun h => h.ne))).mpr h)

/-- The native birth starts of a connected read are strictly increasing. -/
theorem selectedNativeBirthStarts_pairwise {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} {n : ℕ} (P : CornerGluing.Profile n) :
    (selectedNativeBirthStarts (hD := hD) P).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h := selected_native_birth_starts_strict (hD := hD) P (i := i + 1) (j := j + 1)
    (by omega) (by omega)
  have e1 : mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) (i + 1) =
      (selectedNativeBirthStarts (hD := hD) P)[i] := by
    change (selectedNativeBirthStarts (hD := hD) P).getD i 0 = _
    rw [List.getD_eq_getElem _ _ hi]
  have e2 : mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) (j + 1) =
      (selectedNativeBirthStarts (hD := hD) P)[j] := by
    change (selectedNativeBirthStarts (hD := hD) P).getD j 0 = _
    rw [List.getD_eq_getElem _ _ hj]
  rw [e1, e2] at h
  exact h

/-- **The relation of the head windows to the caps** (the cap replacement of the paper).  For a
selected prime of span `B ≤ w`, with `E = p + w - B`: the reflection about `E` of the starts of
the whole in its second head window `[p, p + w]` is, in each reading, either the starts of the
other reading's cap window with the occurrence at zero prepended, or the cap window's starts with
extra early starts prepended.  This is the paper's statement that the true first cap of a
direction is the native zero board with column zero replaced by its own genuine inner contact, a
replacement inside the first actual connected component: the cap deletes the occurrence at zero
when that first component was itself the prime and inserts no new one, and otherwise leaves the
list alone or prepends the components born in the shortened first component
(`rs:two-window-cutoff`, "Source upper bound at the longer cutoff", with `rs:asymmetric-two-tail`).
It is stated for the source grid of the composite, which supplies the cuts the proof reads. -/
def OrdinaryCapHeadSuffix (ω : MarkedInner) (D : Diagram) : Prop :=
  ∀ {N : ℕ} (_ : IsConnectedSkew (ω.compose D)) (_ : OrdinarySourceGrid (N := N) ω D)
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (_ : SkewCornerDescent.Matrix.SelectedCoordinate P hP), 0 < CornerGluing.span P →
    CornerGluing.span P ≤ ω.width →
    let E : ℤ := (ω.period : ℤ) + ω.width - CornerGluing.span P
    let Lm := selectedNativeBirthStarts (hD := hP)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2)
    let Lp := selectedNativeBirthStarts (hD := hP)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)
    let seg : List ℤ → List ℤ := fun L => L.filter
      (fun x => decide ((ω.period : ℤ) ≤ x ∧ x < (ω.period : ℤ) + ω.width + 1))
    let capM := Lm.filter (fun x => decide (x < (ω.width : ℤ) + 1))
    let capP := Lp.filter (fun x => decide (x < (ω.width : ℤ) + 1))
    let headM := mixedBirthReflect E (seg Lp)
    let headP := mixedBirthReflect E (seg Lm)
    (headM = 0 :: capM ∨ ∃ early : List ℤ, capM = early ++ headM) ∧
      (headP = 0 :: capP ∨ ∃ early : List ℤ, capP = early ++ headP)

set_option maxHeartbeats 1600000 in
/-- **The source birth windows with their list lengths.**  The gate of
`ordinary_birth_window_gate_of_suffix`, with the lengths of the cap and first private segments equal
to the placed counts of the corresponding reading in the cap window and the first private window. -/
theorem ordinary_birth_window_gate_lengths_of_suffix {N : ℕ} {ω : MarkedInner} {D : Diagram}
    (hF : IsConnectedSkew (ω.compose D)) (g : OrdinarySourceGrid (N := N) ω D)
    (hsuf : OrdinaryCapHeadSuffix ω D) :
    ∀ {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
      (_ : SkewCornerDescent.Matrix.SelectedCoordinate P hP), 0 < CornerGluing.span P →
      CornerGluing.span P ≤ ω.width →
      ∃ W : MixedSourceBirthWindows (ω.period : ℤ) (ω.width : ℤ) (CornerGluing.span P : ℤ),
        selectedNativeBirthStarts (hD := hP)
            (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2) = W.minus ∧
          selectedNativeBirthStarts (hD := hP)
            (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2) = W.plus ∧
          W.capMinus.length = placedCount (oneTailOriginalRead (ω.compose D) hF g.hNF true)
            (CornerGluing.cellSchur P hP.1) (ω.width - CornerGluing.span P) ∧
          W.capPlus.length = placedCount (oneTailOriginalRead (ω.compose D) hF g.hNF false)
            (CornerGluing.cellSchur P hP.1) (ω.width - CornerGluing.span P) ∧
          W.privateMinus.length = privatePlacedCount
            (oneTailOriginalRead (ω.compose D) hF g.hNF true) (CornerGluing.cellSchur P hP.1)
            (ω.width + 1) (ω.period.toNat - 1 - CornerGluing.span P) := by
  classical
  intro P hP c hB0 hBw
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
  -- the segments
  let capM := Lm.filter (fun x => decide (x < (ω.width : ℤ) + 1))
  let capP := Lp.filter (fun x => decide (x < (ω.width : ℤ) + 1))
  let segM := Lm.filter
    (fun x => decide ((ω.period : ℤ) ≤ x ∧ x < (ω.period : ℤ) + ω.width + 1))
  let segP := Lp.filter
    (fun x => decide ((ω.period : ℤ) ≤ x ∧ x < (ω.period : ℤ) + ω.width + 1))
  let latM := Lm.filter (fun x => decide ((ω.period : ℤ) + ω.width + 1 ≤ x))
  let latP := Lp.filter (fun x => decide ((ω.period : ℤ) + ω.width + 1 ≤ x))
  have hsM := list_split_four Lm hLm hwp' (show (ω.period : ℤ) ≤ ω.period + ω.width + 1 by omega)
  have hsP := list_split_four Lp hLp hwp' (show (ω.period : ℤ) ≤ ω.period + ω.width + 1 by omega)
  have hsuf' := hsuf hF g c hB0 hBw
  refine ⟨{ capMinus := capM
            capPlus := capP
            privateMinus := privM
            headMinus := mixedBirthReflect E segP
            headPlus := mixedBirthReflect E segM
            laterMinus := latM
            laterPlus := latP
            private_sorted := (hLm.filter _).imp le_of_lt
            head_minus_sorted := (mixedBirthReflect_pairwise (hLp.filter _)).imp le_of_lt
            head_plus_sorted := (mixedBirthReflect_pairwise (hLm.filter _)).imp le_of_lt
            cap_minus_suffix := hsuf'.1
            cap_plus_suffix := hsuf'.2
            cap_minus_nonneg := fun a ha => by
              have := posM a (List.mem_filter.mp ha).1; omega
            cap_plus_nonneg := fun a ha => by
              have := posP a (List.mem_filter.mp ha).1; omega
            private_seats := fun a ha => by
              simp only [privM, List.mem_filter, decide_eq_true_eq] at ha
              have := seatM a ha.1 ha.2.2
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
              omega }, ?_, ?_, ?_, ?_, ?_⟩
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
  · have h := starts_cap_card_eq_placed (hD := hP) Rr hFr (cutW _ g.cFr) hBw
    exact h
  · have h := starts_cap_card_eq_placed (hD := hP) Rf hF (cutW _ g.cF) hBw
    exact h
  · have := starts_window_card_eq_privatePlaced (hD := hP) Rr hFr
      (a := ω.width + 1) (L := ω.period.toNat) (by omega) (cutP _ g.cFr)
    rw [← this]
    show (Lm.filter (fun x => decide ((ω.width : ℤ) + 1 ≤ x ∧ x < (ω.period : ℤ)))).length = _
    congr 2
    funext x
    simp only [decide_eq_decide]
    push_cast
    omega

/-- **The source birth windows from the cap relation.**  With the grid data of the source and the
cap relation `OrdinaryCapHeadSuffix`, the start lists of the two readings of the source are the cap,
private, reflected head and later segments of a `MixedSourceBirthWindows`. -/
theorem ordinary_birth_window_gate_of_suffix {N : ℕ} {ω : MarkedInner} {D : Diagram}
    (hF : IsConnectedSkew (ω.compose D)) (g : OrdinarySourceGrid (N := N) ω D)
    (hsuf : OrdinaryCapHeadSuffix ω D) : OrdinaryBirthWindowGate ω D := by
  intro P hP c hB0 hBw
  obtain ⟨W, h1, h2, -⟩ := ordinary_birth_window_gate_lengths_of_suffix hF g hsuf c hB0 hBw
  exact ⟨W, h1, h2⟩

end SkewRestorationBash
