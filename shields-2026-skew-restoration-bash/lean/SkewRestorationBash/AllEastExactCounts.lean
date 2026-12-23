/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.AllEastMateCount
import SkewRestorationBash.Exit.OccupancyPlacedCount

/-!
# The cap counts of the mate of an all-east source

With `n` the number of starts of the forward reading of the source below the terminal start `c`,
each reading of the mate has at most `n + 1` occupied corners at the first site: the starts at or
below `c` are the starts at or below `c - 1`, at most `n` of them (`all_east_mate_turned_starts_le`),
plus possibly `c` itself.  Together with the mate's relation `b + 1 ≤ a` and the equality of the
total with the source's cap multiplicities, whose forward part is `n + 1` and whose turned part is
at least `n` (`all_east_source_cap_counts`), this gives `(a, b) = (n + 1, n)` in one order
(`all_east_exact_counts`).

The source's turned count is at most `n + 1` by the same bound applied to `H = F`; the proof does not
need `c ∉ Lm` (that no start of the source's turned reading sits at `c`): `sL = n + 1` would give a
total of `2n + 2` while `a + b ≤ 2n + 1` follows from `b + 1 ≤ a`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

private theorem countP_le_succ (L : List ℤ) (m : ℤ) (hL : L.Nodup) :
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

/-- **The occupancy count at the first site is the number of starts at or below `c`.** -/
theorem occ_zero_eq_starts_card {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {B : CornerGluing.Diagram} {hB : CornerGluing.IsConnectedSkew B} {p w c : ℕ}
    (hcut : HasPhysicalSquareCutBefore R.diagram (w + 1)) (hdw : CornerGluing.span B ≤ w)
    (hcR : c = w - CornerGluing.span B) :
    occCount R p (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) w 0 =
      (((selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
          fun x => decide (x ≤ (c : ℤ))).length : ℕ) := by
  classical
  have hspan : ∀ U : Diagram, IsConnectedSkew U →
      SkewGluing.cellSchur U = CornerGluing.cellSchur B hB.1 → span U = CornerGluing.span B := by
    intro U hU hUπ
    have hPs : SkewGluing.cellSchur B = CornerGluing.cellSchur B hB.1 :=
      SkewRibbonPeriod.skewCellSchur_eq_corner hB.1
    exact span_eq_of_cellSchur_eq hU hB (hUπ.trans hPs.symm)
  rw [occCount_zero_eq_placedCount _ _ _ _ _ hdw hspan]
  have hcard := starts_cap_card_eq_placed (hD := hB) R hR hcut hdw
  rw [← hcard]
  have hfilt : (selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
        (fun x => decide (x < (w : ℤ) + 1)) =
      (selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
        (fun x => decide (x ≤ (c : ℤ))) := by
    apply List.filter_congr
    intro a ha
    have hit := selected_start_cut_iff R hR (hD := hB) (a := a) ha (L := w + 1) hcut
    simp only [decide_eq_decide]
    constructor
    · intro h
      have := hit.mp (by exact_mod_cast h)
      push_cast at this; omega
    · intro h
      have := hit.mpr (by push_cast; omega)
      omega
  rw [hfilt]

theorem all_east_mate_cap_counts_le {N : ℕ} {ω : MarkedInner} {D H : Diagram} {s : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s 0)
    (hcase : ω.case = .a) (hD : IsConnectedSkew D) (hMD : 2 ≤ span D)
    (hX1 : Xw D 1 = 0) (hF : IsConnectedSkew (ω.compose D)) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (ω.compose D) = cellSchur H) (hNH : span H = N + 1)
    {B : CornerGluing.Diagram} {hB : CornerGluing.IsConnectedSkew B}
    (cB : SelectedCoordinate B hB) (hNF : span (ω.compose D) = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (cp : HasPhysicalSquareCutBefore (ω.compose D) ω.period.toNat)
    (cW : HasPhysicalSquareCutBefore (ω.compose D) (ω.width + 1))
    (cH : HasPhysicalSquareCutBefore (ω.compose D) (ω.period.toNat + ω.width + 1))
    (cM : HasPhysicalSquareCutBefore (ω.compose D) (span D * ω.period.toNat))
    (cHw : HasPhysicalSquareCutBefore H (ω.width + 1))
    (cHrw : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    {c : ℕ} (hc0 : 0 < c) (hcB : c + CornerGluing.span B = ω.width)
    (hB0 : 0 < CornerGluing.span B)
    (hcL : (c : ℤ) ∈ selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)) :
    let n : ℤ := (((selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)).filter
        fun x => decide (x < (c : ℤ))).length : ℕ)
    occCount (oneTailOriginalRead H hH hNH true) ω.period.toNat (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) ω.width 0 ≤ n + 1 ∧
      occCount (oneTailOriginalRead H hH hNH false) ω.period.toNat (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) ω.width 0 ≤ n + 1 := by
  classical
  intro n
  have hspan : ∀ U : Diagram, IsConnectedSkew U →
      SkewGluing.cellSchur U = CornerGluing.cellSchur B hB.1 → span U = CornerGluing.span B := by
    intro U hU hUπ
    have hPs : SkewGluing.cellSchur B = CornerGluing.cellSchur B hB.1 :=
      SkewRibbonPeriod.skewCellSchur_eq_corner hB.1
    exact span_eq_of_cellSchur_eq hU hB (hUπ.trans hPs.symm)
  have hdw : CornerGluing.span B ≤ ω.width := by omega
  have hcR : c = ω.width - CornerGluing.span B := by omega
  -- one reading from a bound on its starts below `c`
  have reading : ∀ (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
      (hcut : HasPhysicalSquareCutBefore R.diagram (ω.width + 1)),
      ((selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
          fun x => decide (x < (c : ℤ))).length ≤
        ((selectedNativeBirthStarts (hD := hB)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)).filter
            fun x => decide (x < (c : ℤ))).length →
      occCount R ω.period.toNat (CornerGluing.span B)
        (CornerGluing.cellSchur B hB.1) ω.width 0 ≤ n + 1 := by
    intro R hR hcut hle
    rw [occ_zero_eq_starts_card (hB := hB) R hR hcut hdw hcR]
    have hnd := selectedNativeBirthStarts_nodup (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)
    have := countP_le_succ _ (c : ℤ) hnd
    have hn : n = (((selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)).filter
        fun x => decide (x < (c : ℤ))).length : ℕ) := rfl
    omega
  -- the turned reading of `H`
  have hmin := all_east_mate_turned_starts_le hω hp2 hph hcase hD hMD hX1 hF hH hwhole cB hNF hN cp cW
    cH cM hc0 hcB hB0 hcL
  have hmin' := all_east_mate_turned_starts_le hω hp2 hph hcase hD hMD hX1 hF
    (isConnectedSkew_rotate hH) (by rw [hwhole, cellSchur_rotate]) cB hNF hN cp cW cH cM hc0 hcB
    hB0 hcL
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

/-- **The cap counts of the all-east source.**  The forward reading has `n + 1` occupied corners at
the first site and the turned reading at least `n`. -/
theorem all_east_source_cap_counts {N : ℕ} {ω : MarkedInner} {D : Diagram} {s : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s 0)
    (hcase : ω.case = .a) (hD : IsConnectedSkew D) (hMD : 2 ≤ span D)
    (hX1 : Xw D 1 = 0) (hF : IsConnectedSkew (ω.compose D))
    {B : CornerGluing.Diagram} {hB : CornerGluing.IsConnectedSkew B}
    (hNF : span (ω.compose D) = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (cp : HasPhysicalSquareCutBefore (ω.compose D) ω.period.toNat)
    (cW : HasPhysicalSquareCutBefore (ω.compose D) (ω.width + 1))
    (cH : HasPhysicalSquareCutBefore (ω.compose D) (ω.period.toNat + ω.width + 1))
    (cM : HasPhysicalSquareCutBefore (ω.compose D) (span D * ω.period.toNat))
    (cWr : HasPhysicalSquareCutBefore (rotate (ω.compose D)) (ω.width + 1))
    {c : ℕ} (hc0 : 0 < c) (hcB : c + CornerGluing.span B = ω.width)
    (hB0 : 0 < CornerGluing.span B)
    (hcL : (c : ℤ) ∈ selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)) :
    let n : ℤ := (((selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)).filter
        fun x => decide (x < (c : ℤ))).length : ℕ)
    occCount (oneTailOriginalRead (ω.compose D) hF hNF false) ω.period.toNat
        (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) ω.width 0 = n + 1 ∧
      n ≤ occCount (oneTailOriginalRead (ω.compose D) hF hNF true) ω.period.toNat
        (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) ω.width 0 := by
  classical
  intro n
  have hdw : CornerGluing.span B ≤ ω.width := by omega
  have hcR : c = ω.width - CornerGluing.span B := by omega
  obtain ⟨A, T₁, T₂, hA, hT₁, hT₂, hMinus, hPlus⟩ :=
    all_east_source_lists hω hp2 hph hcase hD hMD hX1 hF hNF hN cp cW cH cM hc0 hcB hB0 hcL
  set L := selectedNativeBirthStarts (hD := hB)
    (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2) with hLdef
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
  have hRf : IsConnectedSkew (oneTailOriginalRead (ω.compose D) hF hNF false).diagram := hF
  have h1 : occCount (oneTailOriginalRead (ω.compose D) hF hNF false) ω.period.toNat
      (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) ω.width 0 =
      (((L.filter fun x => decide (x ≤ (c : ℤ))).length : ℕ) : ℤ) :=
    occ_zero_eq_starts_card (hB := hB) (p := ω.period.toNat)
      (oneTailOriginalRead (ω.compose D) hF hNF false) hRf cW hdw hcR
  have hle := countP_le_succ L (c : ℤ) hnd
  have hge := countP_ge_succ L (c : ℤ) hnd hcL
  have hn : n = (((L.filter fun x => decide (x < (c : ℤ))).length : ℕ) : ℤ) := rfl
  refine ⟨by omega, ?_⟩
  -- the turned reading
  have hRr : IsConnectedSkew (oneTailOriginalRead (ω.compose D) hF hNF true).diagram :=
    isConnectedSkew_rotate hF
  have h2 : occCount (oneTailOriginalRead (ω.compose D) hF hNF true) ω.period.toNat
      (CornerGluing.span B) (CornerGluing.cellSchur B hB.1) ω.width 0 =
      ((((selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2)).filter
          fun x => decide (x ≤ (c : ℤ))).length : ℕ) : ℤ) :=
    occ_zero_eq_starts_card (hB := hB) (p := ω.period.toNat)
      (oneTailOriginalRead (ω.compose D) hF hNF true) hRr cWr hdw hcR
  have hposA : ∀ a ∈ A, 1 ≤ a := fun a ha => by
    have haL : a ∈ L := by rw [hPlus]; exact List.mem_append_left _ ha
    obtain ⟨i, j, hia, hi0, -⟩ := selected_start_placed_span
      (oneTailOriginalRead (ω.compose D) hF hNF false) hRf haL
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
      (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2)).filter
        fun x => decide (x ≤ (c : ℤ))).length := by
    rw [hMinus, List.filter_append, List.length_append, hreflen]
    omega
  omega

/-- **The cap counts of a mate of an all-east source.**  The two occupancy counts of a mate at the
first site, whose sum is the source's, are `(n + 1, n)` in one order. -/
theorem all_east_exact_counts {af at' sf st n : ℤ} (haf : af ≤ n + 1) (hat : at' ≤ n + 1)
    (hne : at' + 1 ≤ af ∨ af + 1 ≤ at') (hsum : af + at' = sf + st) (hsf : sf = n + 1)
    (hst : n ≤ st) :
    (af = n + 1 ∧ at' = n) ∨ (at' = n + 1 ∧ af = n) := by
  omega

end SkewRestorationBash
