/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.AllEastSourceLists
import SkewRestorationBash.AllEastCapHead

/-!
# The source start lists from the cap-head relation

`all_east_source_lists` uses the all-east structure of the source in one place only: the cap window
and the head window carry the same starts of the prime (`all_east_cap_head_starts`).  The head and
end windows are related by `head_end_starts_first`, which holds for every phases `(s, t)`.
`source_lists_of_cap_head` is `all_east_source_lists` with the cap-head relation as a premise and
the phases `(s, t)` arbitrary, so it applies to the mixed (c) source once the relation is shown at
the owner prime.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **The start lists of a source at a terminal start, from the cap-head relation.** -/
theorem source_lists_of_cap_head {N : ℕ} {ω : MarkedInner} {D : Diagram} {s t : ℤ}
    (hω : ω.IsLegalNonempty) (hp2 : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hMD : 2 ≤ span D)
    (hF : IsConnectedSkew (ω.compose D)) {B : CornerGluing.Diagram}
    {hB : CornerGluing.IsConnectedSkew B} (hNF : span (ω.compose D) = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    (cp : HasPhysicalSquareCutBefore (ω.compose D) ω.period.toNat)
    (cW : HasPhysicalSquareCutBefore (ω.compose D) (ω.width + 1))
    (cH : HasPhysicalSquareCutBefore (ω.compose D) (ω.period.toNat + ω.width + 1))
    (cM : HasPhysicalSquareCutBefore (ω.compose D) (span D * ω.period.toNat))
    {c : ℕ} (hc0 : 0 < c) (hcB : c + CornerGluing.span B = ω.width)
    (hB0 : 0 < CornerGluing.span B)
    (hcL : (c : ℤ) ∈ selectedNativeBirthStarts (hD := hB)
      (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2))
    (hCapHead : ∀ {a : ℤ}, 1 ≤ a → a ≤ ω.width →
      (a ∈ selectedNativeBirthStarts (hD := hB)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2) ↔
        a + ω.period.toNat ∈ selectedNativeBirthStarts (hD := hB)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2))) :
    ∃ A T₁ T₂ : List ℤ, A.Pairwise (· ≤ ·) ∧ (∀ a ∈ T₁, (c : ℤ) ≤ a) ∧ (∀ a ∈ T₂, (c : ℤ) ≤ a) ∧
      selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2) =
          mixedBirthReflect (c : ℤ) A ++ T₁ ∧
      selectedNativeBirthStarts (hD := hB)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2) =
          A ++ ((c : ℤ) :: T₂) := by
  classical
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period := hω.1.period_toNat_cast
  have hwlt : ω.widthZ < ω.period := hω.width_lt_period
  have hwpos := hω.width_pos
  have hp0 : 0 < ω.period.toNat := by omega
  have hMp2 : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hMD
  have hwle : ω.width + 1 ≤ ω.period.toNat := by
    have : (ω.width : ℤ) + 1 ≤ ω.period := by unfold MarkedInner.widthZ at hwlt; omega
    omega
  have hFr : IsConnectedSkew (rotate (ω.compose D)) := isConnectedSkew_rotate hF
  let Rf : NoTailRead N := oneTailOriginalRead (ω.compose D) hF hNF false
  let Rr : NoTailRead N := oneTailOriginalRead (ω.compose D) hF hNF true
  have hF' : IsConnectedSkew Rf.diagram := hF
  have hFr' : IsConnectedSkew Rr.diagram := hFr
  have hrotR : Rf.diagram = rotate Rr.diagram := (rotate_rotate (D := ω.compose D)).symm
  set L := selectedNativeBirthStarts (hD := hB)
    (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2) with hLdef
  set Lm := selectedNativeBirthStarts (hD := hB)
    (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2) with hLmdef
  have hsortL : L.Pairwise (· < ·) := selectedNativeBirthStarts_pairwise _
  have hsortM : Lm.Pairwise (· < ·) := selectedNativeBirthStarts_pairwise _
  have posL : ∀ a ∈ L, 1 ≤ a := fun a ha => by
    obtain ⟨i, j, hia, hi0, -⟩ := selected_start_placed_span Rf hF' ha
    omega
  have posM : ∀ a ∈ Lm, 1 ≤ a := fun a ha => by
    obtain ⟨i, j, hia, hi0, -⟩ := selected_start_placed_span Rr hFr' ha
    omega
  have hrot : ∀ x, x ∈ Lm ↔ (N : ℤ) + 1 - (CornerGluing.span B : ℤ) - x ∈ L := fun x =>
    start_rotate_iff Rr Rf hFr' hF' hrotR x
  -- the head/end statements of the source
  have hHE := head_end_starts_first hω hp2 hph hD hMD hF hNF hN cp cH cM (hB := hB) hB0
  obtain ⟨hR1, hR2⟩ := hHE
  have capHead := fun {a : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ ω.width) => hCapHead h1 h2
  -- the cap and end windows agree below `c`
  have stepA : ∀ y : ℤ, 1 ≤ y → y < c →
      (y ∈ L ↔ ((span D * ω.period.toNat : ℕ) : ℤ) + y ∈ L) := by
    intro y hy1 hyc
    have hch := capHead hy1 (by omega)
    constructor
    · intro hy
      have h1 := hch.mp hy
      have h2 := hR1 (y + ω.period.toNat) h1 (by omega) (by omega)
      have e : y + (ω.period.toNat : ℤ) + (((span D * ω.period.toNat : ℕ) : ℤ) - ω.period) =
          ((span D * ω.period.toNat : ℕ) : ℤ) + y := by push_cast; rw [hpZ]; ring
      rw [← e]; exact h2
    · intro hy
      by_contra hno
      have hno' : ((((span D * ω.period.toNat : ℕ) : ℤ) + y) -
          (((span D * ω.period.toNat : ℕ) : ℤ) - ω.period)) ∉ L := by
        intro h
        apply hno
        apply hch.mpr
        have e : (((span D * ω.period.toNat : ℕ) : ℤ) + y) -
            (((span D * ω.period.toNat : ℕ) : ℤ) - ω.period) = y + ω.period.toNat := by
          push_cast; rw [hpZ]; ring
        rw [e] at h
        exact h
      have hcLw := (capHead (a := c) (by omega) (by omega)).mp hcL
      have := hR2 (((span D * ω.period.toNat : ℕ) : ℤ) + y) hy (by omega) hno' (c + ω.period.toNat)
        hcLw (by omega) (by omega)
      omega
  have stepB : ∀ x : ℤ, 0 < x → x < c → (x ∈ Lm ↔ (c : ℤ) - x ∈ L) := by
    intro x hx0 hxc
    rw [hrot x]
    have e : (N : ℤ) + 1 - (CornerGluing.span B : ℤ) - x =
        ((span D * ω.period.toNat : ℕ) : ℤ) + ((c : ℤ) - x) := by
      have : ((N + 1 : ℕ) : ℤ) = ((span D * ω.period.toNat + ω.width : ℕ) : ℤ) := by rw [hN]
      push_cast at this
      omega
    rw [e]
    exact (stepA ((c : ℤ) - x) (by omega) (by omega)).symm
  -- the lists
  refine ⟨L.filter (fun x => decide (x < (c : ℤ))), Lm.filter (fun x => decide (¬ x < (c : ℤ))),
    L.filter (fun x => decide ((c : ℤ) < x)), (hsortL.filter _).imp le_of_lt, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_filter, decide_eq_true_eq, not_lt] at ha
    exact ha.2
  · intro a ha
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact ha.2.le
  · -- the turned list
    have hsplit := list_split_filter Lm hsortM (c : ℤ)
    have hlow : Lm.filter (fun x => decide (x < (c : ℤ))) =
        mixedBirthReflect (c : ℤ) (L.filter (fun x => decide (x < (c : ℤ)))) := by
      apply list_eq_of_mem_iff (hsortM.filter _)
        (mixedBirthReflect_pairwise (hsortL.filter _))
      intro x
      simp only [List.mem_filter, decide_eq_true_eq, mem_mixedBirthReflect]
      constructor
      · rintro ⟨hx, hxc⟩
        have h1 := posM x hx
        exact ⟨((stepB x (by omega) hxc).mp hx), by omega⟩
      · rintro ⟨hx, hlt⟩
        have h1 := posL _ hx
        have hxc : x < c := by omega
        exact ⟨(stepB x (by omega) hxc).mpr hx, hxc⟩
    rw [hlow] at hsplit
    exact hsplit
  · -- the forward list
    have hsplit := list_split_filter L hsortL (c : ℤ)
    have hhigh : L.filter (fun x => decide (¬ x < (c : ℤ))) =
        (c : ℤ) :: L.filter (fun x => decide ((c : ℤ) < x)) := by
      apply list_eq_of_mem_iff (hsortL.filter _)
      · rw [List.pairwise_cons]
        refine ⟨fun a ha => ?_, hsortL.filter _⟩
        simp only [List.mem_filter, decide_eq_true_eq] at ha
        exact ha.2
      · intro x
        simp only [List.mem_filter, decide_eq_true_eq, not_lt, List.mem_cons]
        constructor
        · rintro ⟨hx, hcx⟩
          rcases eq_or_lt_of_le hcx with h | h
          · exact Or.inl h.symm
          · exact Or.inr ⟨hx, h⟩
        · rintro (rfl | ⟨hx, h⟩)
          · exact ⟨hcL, le_rfl⟩
          · exact ⟨hx, h.le⟩
    rw [hhigh] at hsplit
    exact hsplit

end SkewRestorationBash
