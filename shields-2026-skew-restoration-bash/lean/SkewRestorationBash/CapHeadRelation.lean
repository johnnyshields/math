/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryWindowGate

/-!
# The cap-head relation of the start lists from the head and end windows

The relation of `OrdinaryCapHeadSuffix` for one reading, on integer lists: let `Lp` be the starts of
a read `F` of span `N + 1 = M p + w` and `Lm` those of its half-turn, with `Lm = {N + 1 - B - a}`.
Two statements about `F` alone, in the coordinates `y = a - p` of the head window and `y = a - M p`
of the end window, give the relation:

* `R1`: a head start whose block ends before the window end is an end start;
* `R2`: an end start that is not a head start lies above every head start.

Then the reflection of the head-window starts about `E = p + w - B` is the cap list of the half-turn
with `0` prepended, or a suffix of it.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing

/-- **The cap-head relation for one reading, from the head-end statements `R1` and `R2`.** -/
theorem cap_head_relation {N p w B Mp : ℤ} (hN : N + 1 = Mp + w) (hB1 : 1 ≤ B) (hBw : B ≤ w)
    (hwp : w < p) (hMp : p + w < Mp) {Lm Lp : List ℤ} (hLp : Lp.Pairwise (· < ·))
    (hLm : Lm.Pairwise (· < ·)) (hrot : ∀ x, x ∈ Lm ↔ N + 1 - B - x ∈ Lp)
    (hpos : ∀ x ∈ Lm, 1 ≤ x) (hcutM : ∀ a ∈ Lp, a < Mp ↔ a + B < Mp)
    (hcutH : ∀ a ∈ Lp, a < p + w + 1 ↔ a + B < p + w + 1)
    (R1 : ∀ a ∈ Lp, p ≤ a → a + B < p + w → a + (Mp - p) ∈ Lp)
    (R2 : ∀ a ∈ Lp, Mp ≤ a → a - (Mp - p) ∉ Lp →
      ∀ a' ∈ Lp, p ≤ a' → a' < p + w + 1 → a' - p < a - Mp) :
    let E : ℤ := p + w - B
    let seg := Lp.filter (fun x => decide (p ≤ x ∧ x < p + w + 1))
    let capM := Lm.filter (fun x => decide (x < w + 1))
    mixedBirthReflect E seg = 0 :: capM ∨ ∃ early : List ℤ, capM = early ++ mixedBirthReflect E seg := by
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

end SkewRestorationBash
