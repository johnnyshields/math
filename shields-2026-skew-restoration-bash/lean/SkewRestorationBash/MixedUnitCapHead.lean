/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedUnitWords
import SkewRestorationBash.HeadEndStartsProof
import SkewRestorationBash.CapHeadRelation

/-!
# The cap-head relation of the scalar-unit starts of a source

The unit counterpart of `ordinary_cap_head_suffix`: the two relations of the head windows to the
caps for the unit starts of the two readings of a source (`UnitCapHeadRelation`), proved here
(`unit_cap_head_relation_of_grid`).

* `cap_head_relation_zero` is `cap_head_relation` with `0 ≤ B` in place of `1 ≤ B`; the original
  proof never uses that hypothesis, and the scalar units have `B = 0`.
* `unit_head_end_first` is `HeadEndStartsAt` at `B = 0` for the unit starts of the first reading,
  from the nonincreasing height difference of the end and head windows.
* The second reading is the first reading of the rotated mark composed with the rotated outer
  (`rotate_compose`), as for the positive primes.

Together with `unit_priv_of_grid` this gives `unit_source_lists_of_grid`'s hypothesis, so the window
data `SourceStartLists` of the unit starts is derived from the grid data of the source.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- **The cap-head relation for one reading, from the head-end statements `R1` and `R2`, with
`0 ≤ B` in place of `1 ≤ B`.**  The proof of `cap_head_relation` never uses it, so the same argument
serves the scalar units (`B = 0`). -/
theorem cap_head_relation_zero {N p w B Mp : ℤ} (hN : N + 1 = Mp + w) (hB0 : 0 ≤ B) (hBw : B ≤ w)
    {Lm Lp : List ℤ} (hLp : Lp.Pairwise (· < ·))
    (hLm : Lm.Pairwise (· < ·)) (hrot : ∀ x, x ∈ Lm ↔ N + 1 - B - x ∈ Lp)
    (hpos : ∀ x ∈ Lm, 1 ≤ x) (hcutM : ∀ a ∈ Lp, a < Mp ↔ a + B < Mp)
    (hcutH : ∀ a ∈ Lp, a < p + w + 1 ↔ a + B < p + w + 1)
    (R1 : ∀ a ∈ Lp, p ≤ a → a + B < p + w → a + (Mp - p) ∈ Lp)
    (R2 : ∀ a ∈ Lp, Mp ≤ a → a - (Mp - p) ∉ Lp →
      ∀ a' ∈ Lp, p ≤ a' → a' < p + w + 1 → a' - p < a - Mp) :
    let E : ℤ := p + w - B
    let seg := Lp.filter (fun x => decide (p ≤ x ∧ x < p + w + 1))
    let capM := Lm.filter (fun x => decide (x < w + 1))
    mixedBirthReflect E seg = 0 :: capM ∨
      ∃ early : List ℤ, capM = early ++ mixedBirthReflect E seg := by
  intro E seg capM
  have hseg : seg.Pairwise (· < ·) := hLp.filter _
  have hcap : capM.Pairwise (· < ·) := hLm.filter _
  have hHl : (mixedBirthReflect E seg).Pairwise (· < ·) := mixedBirthReflect_pairwise hseg
  -- membership
  have memHl : ∀ x, x ∈ mixedBirthReflect E seg ↔
      (E - x ∈ Lp ∧ p ≤ E - x ∧ E - x < p + w + 1) := by
    intro x
    rw [mem_mixedBirthReflect]
    simp only [seg, List.mem_filter, decide_eq_true_eq]
  have memCap : ∀ x, x ∈ capM ↔ (x < w + 1 ∧ N + 1 - B - x ∈ Lp ∧ 1 ≤ x) := by
    intro x
    simp only [capM, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (hrot x).mp h1, hpos x h1⟩
    · rintro ⟨h1, h2, -⟩
      exact ⟨(hrot x).mpr h2, h1⟩
  -- end starts of the capped list lie at or above M p
  have capEnd : ∀ x, x ∈ capM → Mp ≤ N + 1 - B - x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (memCap x).mp hx
    by_contra hlt
    have := (hcutM _ h2).mp (by omega)
    omega
  -- head starts end before the window end
  have headEnd : ∀ a ∈ Lp, a < p + w + 1 → a + B ≤ p + w := by
    intro a ha h
    have := (hcutH a ha).mp h
    omega
  by_cases hE : E ∈ Lp
  · left
    -- the zero start
    have h0 : (0 : ℤ) ∈ mixedBirthReflect E seg := by
      rw [memHl]
      refine ⟨by simpa using hE, by omega, by omega⟩
    have hge : ∀ x ∈ mixedBirthReflect E seg, 0 ≤ x := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := (memHl x).mp hx
      have := headEnd _ h1 h3
      omega
    have hsplit := list_split_filter _ hHl 1
    have hlow : (mixedBirthReflect E seg).filter (fun x => decide (x < 1)) = [0] := by
      apply list_eq_of_mem_iff ((hHl.filter _)) (by simp)
      intro x
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        have := hge x h1
        omega
      · rintro rfl
        exact ⟨h0, by omega⟩
    have hhigh : (mixedBirthReflect E seg).filter (fun x => decide (¬ x < 1)) = capM := by
      apply list_eq_of_mem_iff ((hHl.filter _)) hcap
      intro x
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨h3, h4, h5⟩ := (memHl x).mp h1
        have hxe := headEnd _ h3 h5
        have h6 := R1 _ h3 h4 (by omega)
        have e : E - x + (Mp - p) = N + 1 - B - x := by
          have : E = p + w - B := rfl
          omega
        rw [e] at h6
        exact (memCap x).mpr ⟨by omega, h6, by omega⟩
      · intro hx
        obtain ⟨h1, h2, h3⟩ := (memCap x).mp hx
        have hMa := capEnd x hx
        refine ⟨?_, by omega⟩
        rw [memHl]
        have e : E - x = (N + 1 - B - x) - (Mp - p) := by
          have : E = p + w - B := rfl
          omega
        by_cases hin : E - x ∈ Lp
        · exact ⟨hin, by omega, by omega⟩
        · exfalso
          have := R2 _ h2 hMa (by rw [← e]; exact hin) E hE (by omega) (by omega)
          omega
    rw [hsplit, hlow, hhigh]
    rfl
  · right
    have hlt : ∀ a ∈ Lp, p ≤ a → a < p + w + 1 → a + B < p + w := by
      intro a ha h1 h2
      have := headEnd a ha h2
      have hne : a ≠ E := fun h => hE (h ▸ ha)
      have : a + B ≠ p + w := fun h => hne (by
        have : E = p + w - B := rfl
        omega)
      omega
    have hsub : ∀ x, x ∈ mixedBirthReflect E seg → x ∈ capM := by
      intro x hx
      obtain ⟨h3, h4, h5⟩ := (memHl x).mp hx
      have h6 := R1 _ h3 h4 (hlt _ h3 h4 h5)
      have e : E - x + (Mp - p) = N + 1 - B - x := by
        have : E = p + w - B := rfl
        omega
      rw [e] at h6
      have hxe := hlt _ h3 h4 h5
      exact (memCap x).mpr ⟨by omega, h6, by omega⟩
    rcases hHle : mixedBirthReflect E seg with _ | ⟨c, tl⟩
    · exact ⟨capM, by simp⟩
    · have hsplit := list_split_filter capM hcap c
      refine ⟨capM.filter (fun x => decide (x < c)), ?_⟩
      have hc : c ∈ mixedBirthReflect E seg := by rw [hHle]; simp
      have hcle : ∀ y ∈ mixedBirthReflect E seg, c ≤ y := by
        intro y hy
        rw [hHle] at hy hHl
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact (List.pairwise_cons.mp hHl).1 y hy |>.le
      have hmid : capM.filter (fun x => decide (¬ x < c)) = c :: tl := by
        rw [← hHle]
        apply list_eq_of_mem_iff (hcap.filter _) hHl
        intro x
        simp only [List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨hx, hcx⟩
          by_contra hnot
          obtain ⟨h1, h2, h3⟩ := (memCap x).mp hx
          have hMa := capEnd x hx
          have hc' := (memHl c).mp hc
          have e : E - x = (N + 1 - B - x) - (Mp - p) := by
            have : E = p + w - B := rfl
            omega
          have hnin : (N + 1 - B - x) - (Mp - p) ∉ Lp := by
            intro hin
            apply hnot
            rw [memHl]
            exact ⟨by rw [e]; exact hin, by omega, by omega⟩
          have := R2 _ h2 hMa hnin (E - c) hc'.1 hc'.2.1 hc'.2.2
          omega
        · intro hx
          exact ⟨hsub x hx, by have := hcle x hx; omega⟩
      rw [hmid] at hsplit
      exact hsplit


/-- **The head-end statements `R1` and `R2` for the unit starts of the first reading.**  A unit
of the head window `[p, p + w)` is translated by `(M - 1) p` to a unit of the end window, and a unit
of the end window with no head partner lies above every unit of the head window.  Both follow from
the nonincreasing height difference of the end and head windows (`end_head_height_antitone`) and
the equality of the words where the heights agree (`end_head_words_eq_of_heights`), through the
characterization of the units as flags of both words at height one (`unit_start_iff_words`). -/
theorem unit_head_end_first {N : ℕ} {ω : MarkedInner} {D : Diagram} {s t : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hMD : 2 ≤ span D) (hF : IsConnectedSkew (ω.compose D))
    (hNF : span (ω.compose D) = N + 1) (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (cp : HasPhysicalSquareCutBefore (ω.compose D) ω.period.toNat)
    (cM : HasPhysicalSquareCutBefore (ω.compose D) (span D * ω.period.toNat)) :
    HeadEndStartsAt (ω.period : ℤ) (ω.width : ℤ) 0 ((span D * ω.period.toNat : ℕ) : ℤ)
      (mixedUnitStarts (ω.compose D)) := by
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwlt : ω.widthZ < ω.period := hω.width_lt_period
  have hwpos := hω.width_pos
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hp0 : 0 < ω.period.toNat := by omega
  have hMp : 0 < span D * ω.period.toNat := Nat.mul_pos (by omega) hp0
  have hMp2 : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hMD
  have hspan : span (ω.compose D) = span D * ω.period.toNat + ω.width := by omega
  have hwle : ω.width + 1 ≤ ω.period.toNat := by
    have : (ω.width : ℤ) + 1 ≤ ω.period := by omega
    omega
  have hcp := cut_height_one hF hp0 (by omega) cp
  have hcM := cut_height_one hF hMp (by omega) cM
  have hanti := end_head_height_antitone hω hp2 hph hD hMD hcp hcM
  have U : ∀ q : ℕ, 0 < q → q < span (ω.compose D) →
      (((q : ℕ) : ℤ) ∈ mixedUnitStarts (ω.compose D) ↔
        Xw (ω.compose D) (q : ℤ) = 1 ∧ Yw (ω.compose D) (q : ℤ) = 1 ∧
          hwd (ω.compose D) (q : ℤ) = 1) := fun q h0 h1 =>
    unit_start_iff_words hF (by exact_mod_cast h0) (by exact_mod_cast h1)
  -- equal heights through a head unit
  have hEq : ∀ y : ℕ, y < ω.width →
      hwd (ω.compose D) ((ω.period.toNat + y : ℕ) : ℤ) = 1 →
      ∀ y' : ℕ, y' ≤ y → hwd (ω.compose D) ((span D * ω.period.toNat + y' : ℕ) : ℤ) =
        hwd (ω.compose D) ((ω.period.toNat + y' : ℕ) : ℤ) := by
    intro y hy hH y' hy'
    obtain ⟨hd0, hdm⟩ := hanti y (by omega)
    have hpos := hwd_pos hF (k := ((span D * ω.period.toNat + y : ℕ) : ℤ)) (by positivity)
      (by have : span D * ω.period.toNat + y < span (ω.compose D) := by omega
          exact_mod_cast this)
    have h1 := hdm y' hy'
    have h2 := (hanti y' (by omega)).1
    omega
  constructor
  · intro a ha hpa hab
    obtain ⟨y, rfl⟩ : ∃ y : ℕ, a = ((ω.period.toNat + y : ℕ) : ℤ) :=
      ⟨(a - ω.period.toNat).toNat, by omega⟩
    have hy : y < ω.width := by push_cast at hab; omega
    obtain ⟨hX, hY, hH⟩ := (U (ω.period.toNat + y) (by omega) (by omega)).mp ha
    have heq := hEq y hy hH
    have hw := end_head_words_eq_of_heights hω hp2 hph hD hMD hcp hcM (Y₀ := y) (by omega)
      heq y le_rfl
    have e : ((ω.period.toNat + y : ℕ) : ℤ) + (((span D * ω.period.toNat : ℕ) : ℤ) - ω.period) =
        ((span D * ω.period.toNat + y : ℕ) : ℤ) := by push_cast; rw [hpZ]; ring
    rw [e]
    exact (U (span D * ω.period.toNat + y) (by omega) (by omega)).mpr
      ⟨hw.1.symm.trans hX, hw.2.symm.trans hY, (heq y le_rfl).trans hH⟩
  · intro a ha hMa hnp a' ha' hpa' hhi'
    obtain ⟨ye, rfl⟩ : ∃ ye : ℕ, a = ((span D * ω.period.toNat + ye : ℕ) : ℤ) :=
      ⟨(a - ((span D * ω.period.toNat : ℕ) : ℤ)).toNat, by omega⟩
    obtain ⟨y', rfl⟩ : ∃ y' : ℕ, a' = ((ω.period.toNat + y' : ℕ) : ℤ) :=
      ⟨(a' - ω.period.toNat).toNat, by omega⟩
    have hyew : ye < ω.width := by
      have := unit_start_lt_span hF ha
      have h2 : ((span (ω.compose D) : ℕ) : ℤ) = ((span D * ω.period.toNat + ω.width : ℕ) : ℤ) := by
        rw [hspan]
      push_cast at this h2
      omega
    have hy'w : y' ≤ ω.width := by push_cast at hhi'; omega
    by_contra hge
    have hge' : ye ≤ y' := by push_cast at hge; omega
    have hpe : ((ω.period.toNat + ye : ℕ) : ℤ) ∉ mixedUnitStarts (ω.compose D) := by
      intro hh
      apply hnp
      have e : ((span D * ω.period.toNat + ye : ℕ) : ℤ) -
          (((span D * ω.period.toNat : ℕ) : ℤ) - ω.period) =
          ((ω.period.toNat + ye : ℕ) : ℤ) := by push_cast; rw [hpZ]; ring
      rw [e]; exact hh
    obtain ⟨hXe, hYe, hHe⟩ :=
      (U (span D * ω.period.toNat + ye) (by omega) (by omega)).mp ha
    by_cases hall : ∀ z : ℕ, z ≤ ye → hwd (ω.compose D) ((span D * ω.period.toNat + z : ℕ) : ℤ) =
        hwd (ω.compose D) ((ω.period.toNat + z : ℕ) : ℤ)
    · have hw := end_head_words_eq_of_heights hω hp2 hph hD hMD hcp hcM (Y₀ := ye) (by omega)
        hall ye le_rfl
      exact hpe ((U (ω.period.toNat + ye) (by omega) (by omega)).mpr
        ⟨hw.1.trans hXe, hw.2.trans hYe, (hall ye le_rfl).symm.trans hHe⟩)
    · push Not at hall
      obtain ⟨z, hz, hzne⟩ := hall
      have hz0 := (hanti z (by omega)).1
      have hzneg : hwd (ω.compose D) ((span D * ω.period.toNat + z : ℕ) : ℤ) -
          hwd (ω.compose D) ((ω.period.toNat + z : ℕ) : ℤ) < 0 := by omega
      by_cases hy'lt : y' < ω.width
      · obtain ⟨-, hX', hY', hH'⟩ := (show True ∧ _ from ⟨trivial,
          (U (ω.period.toNat + y') (by omega) (by omega)).mp ha'⟩)
        have hdm := (hanti y' (by omega)).2 z (by omega)
        have hpos := hwd_pos hF (k := ((span D * ω.period.toNat + y' : ℕ) : ℤ)) (by positivity)
          (by have : span D * ω.period.toNat + y' < span (ω.compose D) := by omega
              exact_mod_cast this)
        omega
      · have hy'eq : y' = ω.width := by omega
        subst hy'eq
        obtain ⟨hX', hY', hH'⟩ := (U (ω.period.toNat + ω.width) (by omega) (by omega)).mp ha'
        have hstep := hwd_succ (ω.compose D) (k := ((ω.period.toNat + (ω.width - 1) : ℕ) : ℤ))
          (by positivity)
        have e1 : ((ω.period.toNat + (ω.width - 1) : ℕ) : ℤ) + 1 =
            ((ω.period.toNat + ω.width : ℕ) : ℤ) := by push_cast; omega
        rw [e1, hX', hY', hH'] at hstep
        have hdm := (hanti (ω.width - 1) (by omega)).2 z (by omega)
        have hpos := hwd_pos hF (k := ((span D * ω.period.toNat + (ω.width - 1) : ℕ) : ℤ))
          (by positivity)
          (by have : span D * ω.period.toNat + (ω.width - 1) < span (ω.compose D) := by omega
              exact_mod_cast this)
        omega


/-- **The cap-head relation of the unit starts of a source.** -/
theorem unit_cap_head_relation_of_grid {N : ℕ} {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (g : OrdinarySourceGrid (N := N) ω D)
    (hF : IsConnectedSkew (ω.compose D)) :
    UnitCapHeadRelation ω.period.toNat ω.width (ω.compose D) := by
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  obtain ⟨s, t, hph⟩ := hω.exists_phases
  have hwpos := hω.width_pos
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hwle : ω.width < ω.period.toNat := g.hp
  have hp2 : 2 ≤ ω.period := by omega
  have hMD := g.hM
  have hMp : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hMD
  have hD0 : D.Nonempty := hD.2.1
  have hrc := SkewGluing.MarkedInner.rotate_compose hD0 ω
  -- the head-end statements for both readings
  have hR1 := unit_head_end_first hω hp2 hph hD hMD hF g.hNF g.hN
    (by simpa using g.cF.1 1 one_pos (by omega)) (g.cF.1 (span D) (by omega) le_rfl)
  have hR2 : HeadEndStartsAt (ω.period : ℤ) (ω.width : ℤ) 0 ((span D * ω.period.toNat : ℕ) : ℤ)
      (mixedUnitStarts (rotate (ω.compose D))) := by
    have hωr := hω.rotate
    have hphr := hω.isPhases_rotate hph
    have hDr : IsConnectedSkew (SkewGluing.rotate D) := isConnectedSkew_rotate hD
    have hspr : span (SkewGluing.rotate D) = span D := span_rotate
    have hFr : IsConnectedSkew (ω.rotate.compose (SkewGluing.rotate D)) := by
      rw [hrc]; exact isConnectedSkew_rotate hF
    have hNFr : span (ω.rotate.compose (SkewGluing.rotate D)) = N + 1 := by
      rw [hrc, span_rotate]; exact g.hNF
    have cFr : OrdinaryRibbonGridCuts (ω.rotate.compose (SkewGluing.rotate D)) (span D)
        ω.period.toNat ω.width := by rw [hrc]; exact g.cFr
    rw [← hrc]
    have hp2r : 2 ≤ ω.rotate.period := hp2
    have hpr : ω.rotate.period = ω.period := rfl
    have hwr : ω.rotate.width = ω.width := MarkedInner.width_rotate ω
    have cp1 : HasPhysicalSquareCutBefore (ω.rotate.compose (SkewGluing.rotate D))
        ω.rotate.period.toNat := by
      have := cFr.1 1 one_pos (by omega)
      rwa [one_mul] at this
    have cM1 : HasPhysicalSquareCutBefore (ω.rotate.compose (SkewGluing.rotate D))
        (span (SkewGluing.rotate D) * ω.rotate.period.toNat) := by
      rw [hspr]; exact cFr.1 (span D) (by omega) le_rfl
    have hN1 : N + 1 = span (SkewGluing.rotate D) * ω.rotate.period.toNat + ω.rotate.width := by
      rw [hspr, hwr]; exact g.hN
    have := unit_head_end_first (ω := ω.rotate) (D := SkewGluing.rotate D) (s := _) (t := _)
      hωr hp2r hphr hDr (by rw [hspr]; exact hMD) hFr hNFr hN1 cp1 cM1
    rw [hspr, hpr, hwr] at this
    exact this
  -- the reflection of the unit starts
  have hFr : IsConnectedSkew (rotate (ω.compose D)) := isConnectedSkew_rotate hF
  have hNz : (N : ℤ) + 1 = ((span D * ω.period.toNat : ℕ) : ℤ) + ω.width := by
    have := g.hN
    exact_mod_cast this
  have hspF : (span (ω.compose D) : ℤ) = (N : ℤ) + 1 := by exact_mod_cast g.hNF
  have hrot : ∀ x, x ∈ mixedUnitStarts (rotate (ω.compose D)) ↔
      (N : ℤ) + 1 - 0 - x ∈ mixedUnitStarts (ω.compose D) := fun x => by
    rw [mixedUnitStarts_rotate hF, mem_mixedBirthReflect, hspF]
    constructor <;> intro h <;> convert h using 1 <;> ring
  have hrot' : ∀ x, x ∈ mixedUnitStarts (ω.compose D) ↔
      (N : ℤ) + 1 - 0 - x ∈ mixedUnitStarts (rotate (ω.compose D)) := fun x => by
    have h : mixedUnitStarts (ω.compose D) =
        mixedBirthReflect (span (ω.compose D) : ℤ) (mixedUnitStarts (rotate (ω.compose D))) := by
      have := mixedUnitStarts_rotate hFr
      rwa [rotate_rotate, span_rotate] at this
    rw [h, mem_mixedBirthReflect, hspF]
    constructor <;> intro h <;> convert h using 1 <;> ring
  have hLp : ∀ G : Diagram, (mixedUnitStarts G).Pairwise (· < ·) := fun G =>
    (Finset.sortedLT_sort _).pairwise
  have hwp : (ω.width : ℤ) < ω.period := by omega
  have hMz : (ω.period : ℤ) + ω.width < ((span D * ω.period.toNat : ℕ) : ℤ) := by
    have : ((2 * ω.period.toNat : ℕ) : ℤ) ≤ ((span D * ω.period.toNat : ℕ) : ℤ) := by
      exact_mod_cast hMp
    push_cast at this
    omega
  unfold UnitCapHeadRelation
  rw [hpZ]
  refine ⟨?_, ?_⟩
  · exact cap_head_relation_zero hNz le_rfl (by omega) (hLp _) (hLp _) hrot
      (fun x hx => mixedUnitStarts_pos _ x hx) (fun a _ => by omega) (fun a _ => by omega)
      hR1.1 hR1.2
  · exact cap_head_relation_zero hNz le_rfl (by omega) (hLp _) (hLp _) hrot'
      (fun x hx => mixedUnitStarts_pos _ x hx) (fun a _ => by omega) (fun a _ => by omega)
      hR2.1 hR2.2

end SkewRestorationBash
