/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CapHeadRelation
import SkewRestorationBash.StartsRotate
import SkewRestorationBash.StartSeats
import SkewRestorationBash.OrdinaryWindowGate

/-!
# The cap-head relation of a source from two statements about its head and end windows

`OrdinaryCapHeadSuffix` follows from `HeadEndStarts`: in each reading, a start of the head window
whose block ends before the window end is a start of the end window, and an end start that is not
a head start lies above every head start (`cap_head_relation`).  The half-turn contributes the
reversal, by `start_rotate_iff`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **The two head-end statements on a start list.**  `p` the period, `w` the width, `B` the span
of the prime, `Mp = M p`. -/
def HeadEndStartsAt (p w B Mp : ℤ) (Lp : List ℤ) : Prop :=
  (∀ a ∈ Lp, p ≤ a → a + B < p + w → a + (Mp - p) ∈ Lp) ∧
  (∀ a ∈ Lp, Mp ≤ a → a - (Mp - p) ∉ Lp →
    ∀ a' ∈ Lp, p ≤ a' → a' < p + w + 1 → a' - p < a - Mp)

/-- **The head-end statements for both readings of every selected prime.** -/
def HeadEndStarts (ω : MarkedInner) (D : Diagram) : Prop :=
  ∀ {N : ℕ} (_ : IsConnectedSkew (ω.compose D)) (_ : OrdinarySourceGrid (N := N) ω D)
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (_ : SelectedCoordinate P hP), 0 < CornerGluing.span P → CornerGluing.span P ≤ ω.width →
    HeadEndStartsAt (ω.period : ℤ) (ω.width : ℤ) (CornerGluing.span P : ℤ)
        ((span D * ω.period.toNat : ℕ) : ℤ)
      (selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)) ∧
    HeadEndStartsAt (ω.period : ℤ) (ω.width : ℤ) (CornerGluing.span P : ℤ)
        ((span D * ω.period.toNat : ℕ) : ℤ)
      (selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2))

/-- The cut and positivity facts of the starts of one reading, used by `cap_head_relation`. -/
private theorem reading_facts {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P} {M p w : ℕ}
    (cM : HasPhysicalSquareCutBefore R.diagram (M * p))
    (cH : HasPhysicalSquareCutBefore R.diagram (1 * p + w + 1)) :
    let L := selectedNativeBirthStarts (hD := hP)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)
    (∀ a ∈ L, 1 ≤ a) ∧
    (∀ a ∈ L, a < ((M * p : ℕ) : ℤ) ↔ a + (CornerGluing.span P : ℤ) < ((M * p : ℕ) : ℤ)) ∧
    (∀ a ∈ L, a < (p : ℤ) + w + 1 ↔ a + (CornerGluing.span P : ℤ) < (p : ℤ) + w + 1) := by
  intro L
  refine ⟨fun a ha => ?_, fun a ha => selected_start_cut_iff R hR ha cM, fun a ha => ?_⟩
  · obtain ⟨i, j, hia, hi0, -⟩ := selected_start_placed_span R hR ha
    omega
  · have := selected_start_cut_iff R hR ha cH
    push_cast at this
    simpa using this

/-- **`OrdinaryCapHeadSuffix` from the head-end statements.** -/
theorem ordinary_cap_head_suffix_of_head_end {ω : MarkedInner} {D : Diagram}
    (h : HeadEndStarts ω D) : OrdinaryCapHeadSuffix ω D := by
  intro N hF g P hP c hB0 hBw
  obtain ⟨hR1, hR2⟩ := h hF g c hB0 hBw
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period :=
    Int.toNat_of_nonneg (by
      by_contra hneg
      have := Int.toNat_of_nonpos (not_le.mp hneg).le
      have := g.hp
      omega)
  have hFr : IsConnectedSkew (rotate (ω.compose D)) := isConnectedSkew_rotate hF
  let Rf : NoTailRead N := oneTailOriginalRead (ω.compose D) hF g.hNF false
  let Rr : NoTailRead N := oneTailOriginalRead (ω.compose D) hF g.hNF true
  have hRf : Rf.diagram = ω.compose D := rfl
  have hRr : Rr.diagram = rotate (ω.compose D) := rfl
  have hrotF : Rr.diagram = rotate Rf.diagram := rfl
  have hrotR : Rf.diagram = rotate Rr.diagram := (rotate_rotate (D := ω.compose D)).symm
  have hMD := g.hM
  have hNN := g.hN
  have hwp := g.hp
  have hMp : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hMD
  have cMf : HasPhysicalSquareCutBefore Rf.diagram (span D * ω.period.toNat) :=
    g.cF.1 (span D) (by omega) le_rfl
  have cMr : HasPhysicalSquareCutBefore Rr.diagram (span D * ω.period.toNat) :=
    g.cFr.1 (span D) (by omega) le_rfl
  have cHf : HasPhysicalSquareCutBefore Rf.diagram (1 * ω.period.toNat + ω.width + 1) :=
    g.cF.2 1 (by omega)
  have cHr : HasPhysicalSquareCutBefore Rr.diagram (1 * ω.period.toNat + ω.width + 1) :=
    g.cFr.2 1 (by omega)
  obtain ⟨posP, cutMP, cutHP⟩ := reading_facts (hP := hP) Rf hF cMf cHf
  obtain ⟨posM, cutMM, cutHM⟩ := reading_facts (hP := hP) Rr hFr cMr cHr
  have hrot : ∀ x, x ∈ selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2) ↔
      (N : ℤ) + 1 - (CornerGluing.span P : ℤ) - x ∈ selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2) := fun x =>
    start_rotate_iff Rr Rf hFr hF hrotR x
  have hrot' : ∀ x, x ∈ selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2) ↔
      (N : ℤ) + 1 - (CornerGluing.span P : ℤ) - x ∈ selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2) := fun x =>
    start_rotate_iff Rf Rr hF hFr hrotF x
  have hNz : (N : ℤ) + 1 = ((span D * ω.period.toNat : ℕ) : ℤ) + ω.width := by
    exact_mod_cast hNN
  have hwz : (ω.width : ℤ) < ω.period := by omega
  have hMz : (ω.period : ℤ) + ω.width < ((span D * ω.period.toNat : ℕ) : ℤ) := by
    have : ((2 * ω.period.toNat : ℕ) : ℤ) ≤ ((span D * ω.period.toNat : ℕ) : ℤ) := by
      exact_mod_cast hMp
    push_cast at this
    omega
  have hLp := selectedNativeBirthStarts_pairwise (hD := hP)
    (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)
  have hLm := selectedNativeBirthStarts_pairwise (hD := hP)
    (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2)
  intro E Lm Lp seg capM capP headM headP
  refine ⟨?_, ?_⟩
  · exact cap_head_relation hNz (by exact_mod_cast hB0) (by exact_mod_cast hBw) (by omega) hMz
      hLp hLm hrot (fun x hx => posM x hx) cutMP (fun a ha => by have := cutHP a ha; rw [hpZ] at this; exact this)
      hR1.1 hR1.2
  · exact cap_head_relation hNz (by exact_mod_cast hB0) (by exact_mod_cast hBw) (by omega) hMz
      hLm hLp hrot' (fun x hx => posP x hx) cutMM (fun a ha => by have := cutHM a ha; rw [hpZ] at this; exact this)
      hR2.1 hR2.2

end SkewRestorationBash
