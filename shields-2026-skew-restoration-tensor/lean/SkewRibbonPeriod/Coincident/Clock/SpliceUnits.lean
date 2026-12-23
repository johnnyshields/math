-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/SpliceUnits.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/SpliceUnits.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/SpliceUnits.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.SpliceFeas

/-!
# A clock equation forces the two splices to have the same units

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Consequently a mixed `K_c = 0` and a negative-clock
`-B_c + 2 r g K_c = 0` are impossible.  In the positive-clock case the supplied whole zero is
`B_c = 0`, and `thm:contact-rigidity` gives literal coface equality."

`units_eq` takes the label sets of the source with the structure of `SpliceParent` and the height
data of a connected diagram, and one of the three clock equations on its normalized function.  The
two splices at the shifts `(r g + τ, τ)` and `B g` have the same zero-free core
(`SpliceCore`), satisfy the standing data of the contact theorem (`SpliceHeights`,
`SpliceFeas`), and the clock equation, read at the contact generators (`splice_contact`), is
`B_c = 0`, `B_c = 2 r g K_c` or `K_c = 0`.  The last two contradict the leading terms
(`K_c ≠ 0` and `B_c - q K_c ≠ 0` for `q ≠ 0`), and the first forces the restored sets to agree.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts Response HahnSeries

theorem balanced_shift {K : Type*} [CommRing K] (h : ℤ → K) (rows cols : Finset ℤ) (r r' t : ℤ)
    (L R : ℤ → K) :
    balanced h rows cols r' t L R =
      balanced h rows cols r t L R + ((r' - r : ℤ) : K) * pairing h rows cols L R := by
  unfold balanced pairing
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  push_cast; ring

theorem disjoint_inter_symm (A C : Finset ℤ) : Disjoint (A ∩ C) ((A \ C) ∪ (C \ A)) := by
  rw [Finset.disjoint_left]
  intro x hx
  rw [mem_inter] at hx
  rw [mem_union, mem_sdiff, mem_sdiff]
  tauto

section Units

variable {rowsH colsH J K : Finset ℤ} {g u r B τ : ℕ}

theorem units_eq {N : ℤ} (hNeq : N = (((r + B) * g + u : ℕ) : ℤ))
    (H : SpliceParent rowsH colsH J K g u r B τ)
    (HH : Heights rowsH colsH N) (HJ : Heights J K u)
    (hδ : cnt rowsH (((r * g + u : ℕ) : ℤ) + 1) = cnt colsH (((r * g + u : ℕ) : ℤ) + 1) + 1)
    (hN : N ∈ rowsH) (h0 : (0 : ℤ) ∈ colsH)
    (hc : (colsH.erase 0).card = (rowsH.erase N).card)
    (hclk : fracDer (clockDer (B * g) (((r * g : ℕ) : ℤ) : ℚ))
          (srcF (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N) = 0 ∨
        fracDer (clockDer (B * g) (-(((r * g : ℕ) : ℤ) : ℚ)))
          (srcF (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N) = 0 ∨
        fracDer (Response.hallDer (B * g))
          (srcF (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N) = 0) :
    rowsEg rowsH ((r * g + τ : ℕ) : ℤ) ((r * g + u : ℕ) : ℤ) ∩ colsE colsH ((r * g + u : ℕ) : ℤ) =
      rowsF rowsH ((B * g : ℕ) : ℤ) ∩ colsFg colsH ((B * g : ℕ) : ℤ) (τ : ℤ) := by
  classical
  subst hNeq
  have hτ := H.tau_lt
  have hτ0 := H.tau_pos
  have hB := H.B_pos
  have hr := H.r_pos
  have hug := H.u_lt
  have hg : 0 < g := by omega
  set N : ℤ := (((r + B) * g + u : ℕ) : ℤ) with hNdef
  set m : ℤ := ((r * g + u : ℕ) : ℤ) with hm
  set rc : ℤ := ((r * g + τ : ℕ) : ℤ) with hrc
  set s : ℕ := B * g with hs
  have hrg : 0 < r * g := Nat.mul_pos hr hg
  have hBg : 0 < B * g := Nat.mul_pos hB hg
  have hNs : N - (s : ℤ) = m := by rw [hNdef, hm, hs]; push_cast; ring
  have hrcs : rc + (s : ℤ) = (((r + B) * g + τ : ℕ) : ℤ) := by rw [hrc, hs]; push_cast; ring
  have hτK : (τ : ℤ) ∈ colsH := by
    have := (H.mark_col 0 (by omega) τ hτ.le).mpr (Or.inr ⟨rfl, rfl⟩)
    simpa using this
  have hρ : rc + (s : ℤ) ∈ rowsH := by
    rw [hrcs]
    exact (H.mark_row (r + B) le_rfl τ hτ.le).mpr (Or.inr ⟨rfl, rfl⟩)
  have hρN : rc + (s : ℤ) ≠ N := by
    rw [hrcs, hNdef]; intro h
    have := Nat.cast_injective (R := ℤ) h
    omega
  obtain ⟨hcore1, hcore2⟩ := core_eq H
  set A := rowsEg rowsH rc m with hA
  set C := colsE colsH m with hC
  set F := rowsF rowsH (s : ℤ) with hF
  set Cf := colsFg colsH (s : ℤ) (τ : ℤ) with hCf
  have hCH := core_heights H HH HJ hδ
  rw [← hrc, ← hm] at hCH
  have hrcA : rc ∈ A := by rw [hA, mem_rowsEg]; exact Or.inl rfl
  have hrcF : rc ∈ F := by rw [hF, mem_rowsF']; exact ⟨by omega, hρ⟩
  have htC : (τ : ℤ) ∈ C := by rw [hC, mem_colsE]; exact ⟨hτK, by rw [hm]; exact_mod_cast (by omega)⟩
  have htCf : (τ : ℤ) ∈ Cf := by rw [hCf, mem_colsFg']; exact Or.inl rfl
  have hX1 : (A \ C) ∪ (A ∩ C) = A := sdiff_union_inter A C
  have hY1 : (C \ A) ∪ (A ∩ C) = C := by rw [inter_comm]; exact sdiff_union_inter C A
  have hX2 : (F \ Cf) ∪ (F ∩ Cf) = F := sdiff_union_inter F Cf
  have hY2 : (Cf \ F) ∪ (F ∩ Cf) = Cf := by rw [inter_comm]; exact sdiff_union_inter Cf F
  have hrcm : rc ≤ m := by rw [hrc, hm]; exact_mod_cast (by omega)
  have htr : (τ : ℤ) < rc := by rw [hrc]; exact_mod_cast (by omega)
  have hSt : StandingF (A \ C) (C \ A) (A ∩ C) (F ∩ Cf) m rc (τ : ℤ) := by
    refine ⟨⟨hCH, disjoint_sdiff_sdiff, disjoint_inter_symm A C, by omega, htr, hrcm,
      by rw [hX1]; exact hrcA, by rw [hY1]; exact htC⟩, ?_, ?_, ?_⟩
    · rw [← hcore1, ← hcore2]; exact disjoint_inter_symm F Cf
    · rw [← hcore1, hX2]; exact hrcF
    · rw [← hcore2, hY2]; exact htCf
  have hint : ∀ z ∈ ((A ∩ C) \ (F ∩ Cf)) ∪ ((F ∩ Cf) \ (A ∩ C)), (τ : ℤ) < z ∧ z < rc := by
    intro z hz
    refine diff_units H z ?_
    simp only [mem_union, mem_sdiff, mem_inter] at hz
    tauto
  have fL : Feas (rowsH.erase (rc + (s : ℤ))) (colsH.erase 0) := feas_erase_row HH hρ h0
  have fR : Feas (rowsH.erase N) (colsH.erase (τ : ℤ)) := feas_erase_col HH hN hτK
  have hEr : (A \ C) ∪ (A ∩ C) = rowsEg rowsH rc (N - (s : ℤ)) := by rw [hNs]; exact hX1
  have hEc : (C \ A) ∪ (A ∩ C) = colsE colsH (N - (s : ℤ)) := by rw [hNs]; exact hY1
  have hFr : (A \ C) ∪ (F ∩ Cf) = rowsF rowsH (s : ℤ) := by rw [← hcore1]; exact hX2
  have hFc : (C \ A) ∪ (F ∩ Cf) = colsFg colsH (s : ℤ) (τ : ℤ) := by rw [← hcore2]; exact hY2
  obtain ⟨hr0, hneg, hdet, c, RE, LE, RF, LF, hc0, cd, hiff, hclock, hhall, hKne, hq⟩ :=
    splice_contact HH hN h0 (by omega)
      (by rw [hNdef, hs]; exact_mod_cast (by have := Nat.add_mul r B g; omega)) hc hSt hint hρ hρN
      hτK (by omega) fL fR hEr hEc hFr hFc
  have hs1 : 1 ≤ s := by omega
  rcases hclk with h1 | h1 | h1
  · have hw := clock_wSum_eq_zero _ _ N hneg hs1 (((r * g : ℕ) : ℤ)) h1 hdet
    have := hclock ((r * g : ℕ) : ℤ)
    rw [hw, eq_comm, neg_eq_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc0
    · have e : (τ : ℤ) + ((r * g : ℕ) : ℤ) = rc := by rw [hrc]; push_cast; ring
      rw [e] at h
      exact hiff.mp h
  · have hw := clock_wSum_eq_zero _ _ N hneg hs1 (-((r * g : ℕ) : ℤ)) (by rw [Int.cast_neg]; exact h1)
      hdet
    have := hclock (-((r * g : ℕ) : ℤ))
    rw [hw, eq_comm, neg_eq_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc0
    · exfalso
      rw [balanced_shift (hSeries hr0) _ _ rc _ (τ : ℤ)] at h
      refine hq (2 * ((r * g : ℕ) : ℤ)) (by omega) ?_
      have e : (τ : ℤ) + -((r * g : ℕ) : ℤ) - rc = -(2 * ((r * g : ℕ) : ℤ)) := by
        rw [hrc]; push_cast; ring
      have e2 : (((τ : ℤ) + -((r * g : ℕ) : ℤ) - rc : ℤ) : HahnSeries ℤ ℝ) =
          -((2 * ((r * g : ℕ) : ℤ) : ℤ) : HahnSeries ℤ ℝ) := by rw [e, Int.cast_neg]
      rw [e2] at h
      linear_combination h
  · exfalso
    have hw := hall_wSum_eq_zero (desc (rowsH.erase N) rfl) (desc (colsH.erase 0) hc) N hneg hs1 h1
      hdet
    rw [hhall] at hw
    rcases mul_eq_zero.mp hw with h | h
    · exact hc0 h
    · exact hKne h

end Units

end SkewRibbonPeriod
