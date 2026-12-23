/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.AllEastMateExact

/-!
# The exact occupancy counts of a mate, from the start lists of the source

`all_east_mate_exact_counts` uses the structure of an all-east source only through the start lists
of its two readings at the terminal prime (`all_east_source_lists`): the turned list is the
reflection of the forward starts below `c` followed by starts at or above `c`, and the forward list
is those starts followed by `c` and later starts.  `SourceListsAt` is that statement.  The lemmas
below are the all-east count lemmas with it as a premise: the source's forward count is `n + 1` and
its turned count at least `n`, each count of a mate is at most `n + 1`, and a mate whose two counts
at the first site are ordered by one has the counts `(n + 1, n)` (`lists_mate_exact_counts`).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **The start lists of a source `F` at a terminal start `c` of the prime `B`.** -/
def SourceListsAt (B : CornerGluing.Diagram) (hB : CornerGluing.IsConnectedSkew B) (F : Diagram)
    (c : ℕ) : Prop :=
  ∃ A T₁ T₂ : List ℤ, A.Pairwise (· ≤ ·) ∧ (∀ a ∈ T₁, (c : ℤ) ≤ a) ∧ (∀ a ∈ T₂, (c : ℤ) ≤ a) ∧
    selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate F)).2) =
      mixedBirthReflect (c : ℤ) A ++ T₁ ∧
    selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile F).2) = A ++ ((c : ℤ) :: T₂)

theorem lists_mate_turned_starts_le {N w : ℕ} {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {B : CornerGluing.Diagram} {hB : CornerGluing.IsConnectedSkew B}
    (cB : SelectedCoordinate B hB) (hNF : span F = N + 1) {c : ℕ} (hc0 : 0 < c)
    (hcB : c + CornerGluing.span B = w) (hwN : w ≤ N) (hLists : SourceListsAt B hB F c) :
    ((selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate H)).2)).filter
        fun x => decide (x ≤ (c : ℤ) - 1)).length ≤
      ((selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile F).2)).filter
          fun x => decide (x < (c : ℤ))).length := by
  classical
  obtain ⟨A, T₁, T₂, hA, hT₁, hT₂, hMinus, hPlus⟩ := hLists
  have hAeq : A = (selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (F)).2)).filter
        (fun x => decide (x < (c : ℤ))) := by
    have hsortL := selectedNativeBirthStarts_pairwise (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (F)).2)
    rw [hPlus] at hsortL ⊢
    have hAlt : ∀ a ∈ A, a < (c : ℤ) := fun a ha =>
      (List.pairwise_append.mp hsortL).2.2 a ha c (List.mem_cons_self ..)
    have hT2gt : ∀ a ∈ T₂, (c : ℤ) < a := fun a ha =>
      (List.pairwise_cons.mp (List.pairwise_append.mp hsortL).2.1).1 a ha
    rw [List.filter_append, List.filter_cons]
    have h1 : A.filter (fun x => decide (x < (c : ℤ))) = A :=
      List.filter_eq_self.mpr fun a ha => by simpa using hAlt a ha
    have h2 : T₂.filter (fun x => decide (x < (c : ℤ))) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha => by simpa using (hT2gt a ha).le
    rw [h1, h2]
    simp
  rw [← hAeq]
  have hsp : (c : ℤ) ≤ (span F : ℤ) := by
    have h1 : c ≤ w := by omega
    have h2 : span F = N + 1 := hNF
    omega
  exact all_east_mate_turned_filter_le cB hF hH hwhole hA hT₁ hT₂ hMinus hPlus (by exact_mod_cast
      hc0)
    hsp

private theorem lists_countP_le_succ (L : List ℤ) (m : ℤ) (hL : L.Nodup) :
    (L.filter fun x => decide (x ≤ m)).length ≤
      (L.filter fun x => decide (x < m)).length + 1 := by
  have key : ∀ l : List ℤ, l.Nodup →
      l.countP (fun x => decide (x ≤ m)) ≤
        l.countP (fun x => decide (x < m)) + l.count m := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h
      have hx : x ∉ l := (List.nodup_cons.mp h).1
      have ih' := ih (List.nodup_cons.mp h).2
      by_cases h1 : x < m
      · have h2 : x ≤ m := le_of_lt h1
        have h3 : ¬ (m = x) := by omega
        rw [List.countP_cons_of_pos (by simp [h2]), List.countP_cons_of_pos (by simp [h1]),
          List.count_cons]
        simp
        omega
      · by_cases h2 : x ≤ m
        · have h3 : x = m := by omega
          subst h3
          have : l.count x = 0 := List.count_eq_zero_of_not_mem hx
          rw [List.countP_cons_of_pos (by simp),
            List.countP_cons_of_neg (by simp), List.count_cons_self]
          omega
        · have h3 : ¬ (m = x) := by omega
          rw [List.countP_cons_of_neg (by simp [h2]), List.countP_cons_of_neg (by simp [h1]),
            List.count_cons]
          simp
          omega
  have h1 := key L hL
  have h2 : L.count m ≤ 1 := List.nodup_iff_count_le_one.mp hL m
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at h1
  omega


private theorem lists_countP_ge_succ (L : List ℤ) (m : ℤ) (hL : L.Nodup) (hm : m ∈ L) :
    (L.filter fun x => decide (x < m)).length + 1 ≤
      (L.filter fun x => decide (x ≤ m)).length := by
  have key : ∀ l : List ℤ, l.Nodup → m ∈ l →
      l.countP (fun x => decide (x < m)) + 1 ≤ l.countP (fun x => decide (x ≤ m)) := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons x l ih =>
      intro h hml
      have hx : x ∉ l := (List.nodup_cons.mp h).1
      have ih' := ih (List.nodup_cons.mp h).2
      by_cases hxm : x = m
      · have h0 : l.countP (fun y => decide (y < m)) = l.countP (fun y => decide (y ≤ m)) := by
          apply List.countP_congr
          intro y hy
          have : y ≠ m := fun e => hx (hxm ▸ e ▸ hy)
          simp only [decide_eq_true_eq]
          exact ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h this⟩
        simp only [List.countP_cons, hxm, lt_self_iff_false, decide_false, le_refl, decide_true,
          Bool.false_eq_true, ite_false, ite_true, h0]
      · have hml' : m ∈ l := by
          rcases List.mem_cons.mp hml with e | e
          · exact absurd e.symm hxm
          · exact e
        have ih'' := ih' hml'
        by_cases h1 : x < m
        · have h2 : x ≤ m := le_of_lt h1
          simp only [List.countP_cons, h1, h2, decide_true, ite_true]
          omega
        · have h2 : ¬ x ≤ m := by omega
          simp only [List.countP_cons, h1, h2, decide_false, Bool.false_eq_true, ite_false]
          exact ih''
  have := key L hL hm
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at this
  exact this


theorem lists_source_cap_counts {N w p : ℕ} {F : Diagram}
    (hF : IsConnectedSkew F) {B : CornerGluing.Diagram} {hB : CornerGluing.IsConnectedSkew B}
    (hNF : span F = N + 1) {c : ℕ} (hc0 : 0 < c) (hcB : c + CornerGluing.span B = w)
    (hwN : w ≤ N) (cW : HasPhysicalSquareCutBefore F (w + 1))
    (cWr : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (hcL : (c : ℤ) ∈ selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile F).2))
    (hLists : SourceListsAt B hB F c) :
    let n : ℤ := (((selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile F).2)).filter
        fun x => decide (x < (c : ℤ))).length : ℕ)
    occCount (oneTailOriginalRead F hF hNF false) p
        (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) w 0 = n + 1 ∧
      n ≤ occCount (oneTailOriginalRead F hF hNF true) p
        (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) w 0 := by
  classical
  intro n
  have hdw : CornerGluing.span B ≤ w := by omega
  have hcR : c = w - CornerGluing.span B := by omega
  obtain ⟨A, T₁, T₂, hA, hT₁, hT₂, hMinus, hPlus⟩ := hLists
  set L := selectedNativeBirthStarts (hD := hB)
    (SkewRibbonPeriod.toCornerProfile (cellProfile (F)).2) with hLdef
  have hnd : L.Nodup := selectedNativeBirthStarts_nodup (hD := hB) _
  have hsortL : L.Pairwise (· < ·) := selectedNativeBirthStarts_pairwise _
  have hnn : n = ((A.length : ℕ) : ℤ) := by
    have hAeq : A = L.filter (fun x => decide (x < (c : ℤ))) := by
      rw [hPlus] at hsortL
      have hAlt : ∀ a ∈ A, a < (c : ℤ) := fun a ha =>
        (List.pairwise_append.mp hsortL).2.2 a ha c (List.mem_cons_self ..)
      have hT2gt : ∀ a ∈ T₂, (c : ℤ) < a := fun a ha =>
        (List.pairwise_cons.mp (List.pairwise_append.mp hsortL).2.1).1 a ha
      rw [hPlus, List.filter_append, List.filter_cons]
      have h1 : A.filter (fun x => decide (x < (c : ℤ))) = A :=
        List.filter_eq_self.mpr fun a ha => by simpa using hAlt a ha
      have h2 : T₂.filter (fun x => decide (x < (c : ℤ))) = [] :=
        List.filter_eq_nil_iff.mpr fun a ha => by simpa using (hT2gt a ha).le
      rw [h1, h2]
      simp
    show ((((L.filter fun x => decide (x < (c : ℤ))).length : ℕ)) : ℤ) = _
    rw [hAeq]
  -- the forward reading
  have hRf : IsConnectedSkew (oneTailOriginalRead (F) hF hNF false).diagram := hF
  have h1 : occCount (oneTailOriginalRead (F) hF hNF false) p
      (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) w 0 =
      (((L.filter fun x => decide (x ≤ (c : ℤ))).length : ℕ) : ℤ) :=
    occ_zero_eq_starts_card (hB := hB) (p := p)
      (oneTailOriginalRead (F) hF hNF false) hRf cW hdw hcR
  have hle := lists_countP_le_succ L (c : ℤ) hnd
  have hge := lists_countP_ge_succ L (c : ℤ) hnd hcL
  have hn : n = (((L.filter fun x => decide (x < (c : ℤ))).length : ℕ) : ℤ) := rfl
  refine ⟨by omega, ?_⟩
  -- the turned reading
  have hRr : IsConnectedSkew (oneTailOriginalRead (F) hF hNF true).diagram :=
    isConnectedSkew_rotate hF
  have h2 : occCount (oneTailOriginalRead (F) hF hNF true) p
      (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) w 0 =
      ((((selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (F))).2)).filter
          fun x => decide (x ≤ (c : ℤ))).length : ℕ) : ℤ) :=
    occ_zero_eq_starts_card (hB := hB) (p := p)
      (oneTailOriginalRead (F) hF hNF true) hRr cWr hdw hcR
  have hposA : ∀ a ∈ A, 1 ≤ a := fun a ha => by
    have haL : a ∈ L := by rw [hPlus]; exact List.mem_append_left _ ha
    obtain ⟨i, j, hia, hi0, -⟩ := selected_start_placed_span
      (oneTailOriginalRead (F) hF hNF false) hRf haL
    omega
  have hreflen : ((mixedBirthReflect (c : ℤ) A).filter fun x => decide (x ≤ (c : ℤ))).length =
      A.length := by
    have : (mixedBirthReflect (c : ℤ) A).filter (fun x => decide (x ≤ (c : ℤ))) =
        mixedBirthReflect (c : ℤ) A :=
      List.filter_eq_self.mpr fun x hx => by
        rw [mem_mixedBirthReflect] at hx
        have := hposA _ hx
        simp only [decide_eq_true_eq]
        omega
    rw [this]
    simp
  have hl : A.length ≤ ((selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (F))).2)).filter
        fun x => decide (x ≤ (c : ℤ))).length := by
    rw [hMinus, List.filter_append, List.length_append, hreflen]
    omega
  omega

theorem lists_mate_cap_counts_le {N w p : ℕ} {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hNH : span H = N + 1) {B : CornerGluing.Diagram} {hB : CornerGluing.IsConnectedSkew B}
    (cB : SelectedCoordinate B hB) (hNF : span F = N + 1) {c : ℕ} (hc0 : 0 < c)
    (hcB : c + CornerGluing.span B = w) (hwN : w ≤ N) (cW : HasPhysicalSquareCutBefore F (w + 1))
    (cHw : HasPhysicalSquareCutBefore H (w + 1))
    (cHrw : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (hcL : (c : ℤ) ∈ selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile F).2))
    (hLists : SourceListsAt B hB F c) :
    let n : ℤ := (((selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile F).2)).filter
        fun x => decide (x < (c : ℤ))).length : ℕ)
    occCount (oneTailOriginalRead H hH hNH true) p (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) w 0 ≤ n + 1 ∧
      occCount (oneTailOriginalRead H hH hNH false) p (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) w 0 ≤ n + 1 := by
  classical
  intro n
  have hspan : ∀ U : Diagram, IsConnectedSkew U →
      SkewGluing.cellSchur U = CornerGluing.cellSchur B hB.1 → span U = CornerGluing.span B := by
    intro U hU hUπ
    have hPs : SkewGluing.cellSchur B = CornerGluing.cellSchur B hB.1 :=
      SkewRibbonPeriod.skewCellSchur_eq_corner hB.1
    exact span_eq_of_cellSchur_eq hU hB (hUπ.trans hPs.symm)
  have hdw : CornerGluing.span B ≤ w := by omega
  have hcR : c = w - CornerGluing.span B := by omega
  -- one reading from a bound on its starts below `c`
  have reading : ∀ (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
      (hcut : HasPhysicalSquareCutBefore R.diagram (w + 1)),
      ((selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
          fun x => decide (x < (c : ℤ))).length ≤
        ((selectedNativeBirthStarts (hD := hB)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (F)).2)).filter
            fun x => decide (x < (c : ℤ))).length →
      occCount R p (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) w 0 ≤ n + 1 := by
    intro R hR hcut hle
    rw [occ_zero_eq_starts_card (hB := hB) R hR hcut hdw hcR]
    have hnd := selectedNativeBirthStarts_nodup (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)
    have := lists_countP_le_succ _ (c : ℤ) hnd
    have hn : n = (((selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (F)).2)).filter
        fun x => decide (x < (c : ℤ))).length : ℕ) := rfl
    omega
  -- the turned reading of `H`
  have hmin := lists_mate_turned_starts_le hF hH hwhole cB hNF hc0 hcB hwN hLists
  have hmin' := lists_mate_turned_starts_le hF (isConnectedSkew_rotate hH) (by rw [hwhole,
      cellSchur_rotate]) cB hNF hc0 hcB hwN hLists
  rw [rotate_rotate] at hmin'
  have hcv : ∀ L : List ℤ, (L.filter fun x => decide (x ≤ (c : ℤ) - 1)) =
      (L.filter fun x => decide (x < (c : ℤ))) := fun L =>
    List.filter_congr (fun x _ => by simp only [decide_eq_decide]; omega)
  rw [hcv] at hmin hmin'
  exact ⟨reading (oneTailOriginalRead H hH hNH true) (isConnectedSkew_rotate hH) cHrw hmin,
    reading (oneTailOriginalRead H hH hNH false) hH cHw hmin'⟩

private theorem countP_ge_succ (L : List ℤ) (m : ℤ) (hL : L.Nodup) (hm : m ∈ L) :
    (L.filter fun x => decide (x < m)).length + 1 ≤
      (L.filter fun x => decide (x ≤ m)).length := by
  have key : ∀ l : List ℤ, l.Nodup → m ∈ l →
      l.countP (fun x => decide (x < m)) + 1 ≤ l.countP (fun x => decide (x ≤ m)) := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons x l ih =>
      intro h hml
      have hx : x ∉ l := (List.nodup_cons.mp h).1
      have ih' := ih (List.nodup_cons.mp h).2
      by_cases hxm : x = m
      · have h0 : l.countP (fun y => decide (y < m)) = l.countP (fun y => decide (y ≤ m)) := by
          apply List.countP_congr
          intro y hy
          have : y ≠ m := fun e => hx (hxm ▸ e ▸ hy)
          simp only [decide_eq_true_eq]
          exact ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h this⟩
        simp only [List.countP_cons, hxm, lt_self_iff_false, decide_false, le_refl, decide_true,
          Bool.false_eq_true, ite_false, ite_true, h0]
      · have hml' : m ∈ l := by
          rcases List.mem_cons.mp hml with e | e
          · exact absurd e.symm hxm
          · exact e
        have ih'' := ih' hml'
        by_cases h1 : x < m
        · have h2 : x ≤ m := le_of_lt h1
          simp only [List.countP_cons, h1, h2, decide_true, ite_true]
          omega
        · have h2 : ¬ x ≤ m := by omega
          simp only [List.countP_cons, h1, h2, decide_false, Bool.false_eq_true, ite_false]
          exact ih''
  have := key L hL hm
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at this
  exact this

theorem lists_mate_exact_counts {N w p : ℕ} {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hNH : span H = N + 1) {B : CornerGluing.Diagram} {hB : CornerGluing.IsConnectedSkew B}
    (cB : SelectedCoordinate B hB) (hNF : span F = N + 1) {c : ℕ} (hc0 : 0 < c)
    (hcB : c + CornerGluing.span B = w) (hwN : w ≤ N) (cW : HasPhysicalSquareCutBefore F (w + 1))
    (cWr : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (cHw : HasPhysicalSquareCutBefore H (w + 1))
    (cHrw : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (hcL : (c : ℤ) ∈ selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile F).2))
    (hLists : SourceListsAt B hB F c) (σ : Bool)
    (hab : occCount (oneTailOriginalRead H hH hNH (!σ)) p (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) w 0 + 1 ≤
      occCount (oneTailOriginalRead H hH hNH σ) p (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) w 0) :
    occCount (oneTailOriginalRead H hH hNH σ) p (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) w 0 =
      occCount (oneTailOriginalRead H hH hNH (!σ)) p (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) w 0 + 1 := by
  classical
  have hdw : CornerGluing.span B ≤ w := by omega
  have hspan : ∀ U : Diagram, IsConnectedSkew U →
      SkewGluing.cellSchur U = CornerGluing.cellSchur B hB.1 → span U = CornerGluing.span B := by
    intro U hU hUπ
    have hPs : SkewGluing.cellSchur B = CornerGluing.cellSchur B hB.1 :=
      SkewRibbonPeriod.skewCellSchur_eq_corner hB.1
    exact span_eq_of_cellSchur_eq hU hB (hUπ.trans hPs.symm)
  have hbound := lists_mate_cap_counts_le (p := p) hF hH hwhole hNH cB hNF hc0 hcB hwN cW cHw cHrw
      hcL hLists
  have hS := lists_source_cap_counts (p := p) hF (hB := hB) hNF hc0 hcB hwN cW cWr hcL hLists
  -- the total of the two counts
  have hr := hr_of_cap_products (F := F) (H := H) hF hH hwhole.symm hwN hNF hNH cHw cW
    cHrw cWr (P := B) (hP := hB) hdw
  have o1 := occCount_zero_eq_placedCount (oneTailOriginalRead H hH hNH false)
    p w (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) hdw hspan
  have o2 := occCount_zero_eq_placedCount (oneTailOriginalRead H hH hNH true)
    p w (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) hdw hspan
  have o3 := occCount_zero_eq_placedCount (oneTailOriginalRead (F) hF hNF false)
    p w (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) hdw hspan
  have o4 := occCount_zero_eq_placedCount (oneTailOriginalRead (F) hF hNF true)
    p w (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) hdw hspan
  have hsum : occCount (oneTailOriginalRead H hH hNH false) p (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) w 0 +
      occCount (oneTailOriginalRead H hH hNH true) p (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) w 0 =
      occCount (oneTailOriginalRead (F) hF hNF false) p (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) w 0 +
      occCount (oneTailOriginalRead (F) hF hNF true) p (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) w 0 := by
    rw [o1, o2, o3, o4]
    exact_mod_cast hr
  obtain ⟨hmt, hmf⟩ := hbound
  obtain ⟨hsf, hst⟩ := hS
  cases σ
  · simp only [Bool.not_false] at hab ⊢
    have key := all_east_exact_counts hmf hmt (Or.inl hab) hsum hsf hst
    omega
  · simp only [Bool.not_true] at hab ⊢
    have key := all_east_exact_counts hmf hmt (Or.inr hab) hsum hsf hst
    omega

end SkewRestorationBash
