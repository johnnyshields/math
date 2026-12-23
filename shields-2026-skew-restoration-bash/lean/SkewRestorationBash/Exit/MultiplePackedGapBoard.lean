/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePacked
import SkewRestorationBash.Exit.MultipleFreeSelf

/-!
# Actual central boards of a packed mate at the grid after each child

In a packed source the closed grid intervals `[a, a + t]` of the mate's high components are
disjoint and cover `[1, M - 1]`, so the grid `j = a + t` ending a child is followed by the start
`(j + 1) p` of the next child.  The window `j p + {w + 1, ..., p - 1}` is therefore bounded by two
placed-block cuts of the mate itself, and the mate has an actual central board there with no
hypothesis on the source's grid.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

open scoped Classical in
/-- The two square cuts of the mate bounding the window after a child: the end cut of the child
ending at grid `j` and the start cut of the next child. -/
theorem packed_mate_gap_cuts {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D))
    (hspan : span H = span D * η.period.toNat + η.width)
    (hpacked : span D = (edgeComponents (interior D)).card + 1 +
      ∑ C ∈ edgeComponents (interior D), span C)
    {j : ℕ} (hj : j + 1 < span D)
    (hend : ∃ Y ∈ edgeComponents (interior H), η.period.toNat ≤ span Y ∧ ∃ a t : ℕ,
      (minContent Y - minContent H).toNat = a * η.period.toNat ∧
      span Y = t * η.period.toNat + η.width ∧ j = a + t) :
    HasPhysicalSquareCutBefore H (j * η.period.toNat + (η.width + 1)) ∧
      HasPhysicalSquareCutBefore H ((j + 1) * η.period.toNat) := by
  have hpp : 0 < η.period.toNat := by have := hη.period_pos; omega
  obtain ⟨Y, hY, hYh, a, t, e1, hsp1, rfl⟩ := hend
  obtain ⟨a₀, t₀, e₀, hsp₀, hpl, -, -⟩ :=
    mate_high_component_data hη hq hD hD2 hH hwhole hspan hY hYh
  have ha : a₀ = a := Nat.eq_of_mul_eq_mul_right hpp (by
    have : ((minContent Y - minContent H).toNat) = a₀ * η.period.toNat := e₀
    omega)
  subst ha
  refine ⟨?_, ?_⟩
  · obtain ⟨m, E, -, -, hlen, -, hafter, -⟩ := hpl
    change HasSquareCutBefore _ _ _ at hafter
    have : (a₀ + t) * η.period.toNat + (η.width + 1) = a₀ * η.period.toNat + span Y + 1 := by
      rw [hsp1]; ring
    rw [this]
    exact hafter
  · -- the next child starts at `(a + t + 1) η.period.toNat`
    obtain ⟨Y', hY', hYh', a', t', e', hsp', hlo', hhi'⟩ :=
      packed_mate_covers hη hq hD hD2 hH hwhole hspan hpacked (a₀ + t + 1) (by omega) hj
    obtain ⟨b, s, e'', hsp'', hpl', -, -⟩ :=
      mate_high_component_data hη hq hD hD2 hH hwhole hspan hY' hYh'
    have hb : b = a' := Nat.eq_of_mul_eq_mul_right hpp (by
      have : ((minContent Y' - minContent H).toNat) = b * η.period.toNat := e''
      omega)
    subst hb
    have hcase : b = a₀ + t + 1 := by
      by_contra hne
      have hI := CornerGluing.IsSkew.interior hH.1
      rcases lt_trichotomy b a₀ with hlt | heq | hgt
      · -- the earlier block `Y'` contains the start of `Y`
        have h1 : b * η.period.toNat < a₀ * η.period.toNat := Nat.mul_lt_mul_of_pos_right hlt hpp
        have h2 : a₀ * η.period.toNat ≤ (b + t') * η.period.toNat := Nat.mul_le_mul_right η.period.toNat (by omega)
        have h3 : (b + t') * η.period.toNat = b * η.period.toNat + t' * η.period.toNat := by ring
        exact cells_placed_disjoint hpl' hpl h1 (by omega)
      · subst heq
        have hYY : Y = Y' := by
          refine component_eq_of_minContent_eq hI hY hY' ?_
          have n1 : 0 ≤ minContent Y - minContent H := by
            obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hY))
            have hxH : x ∈ H := (Finset.mem_filter.mp (component_subset hY hx)).1
            have : minContent H ≤ minContent Y := by
              rw [← hxc]
              exact minContent_le (Finset.mem_image.mpr ⟨x, hxH, rfl⟩)
            omega
          have n2 : 0 ≤ minContent Y' - minContent H := by
            obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hY'))
            have hxH : x ∈ H := (Finset.mem_filter.mp (component_subset hY' hx)).1
            have : minContent H ≤ minContent Y' := by
              rw [← hxc]
              exact minContent_le (Finset.mem_image.mpr ⟨x, hxH, rfl⟩)
            omega
          have : ((minContent Y - minContent H).toNat : ℤ) =
              ((minContent Y' - minContent H).toNat : ℤ) := by
            have h1 : (minContent Y - minContent H).toNat = b * η.period.toNat := e₀
            have h2 : (minContent Y' - minContent H).toNat = b * η.period.toNat := e''
            rw [h1, h2]
          rw [Int.toNat_of_nonneg n1, Int.toNat_of_nonneg n2] at this
          omega
        subst hYY
        have : t' = t := by
          have h : t' * η.period.toNat + η.width = t * η.period.toNat + η.width := hsp'.symm.trans hsp1
          exact Nat.eq_of_mul_eq_mul_right hpp (by omega)
        omega
      · have h1 : a₀ * η.period.toNat < b * η.period.toNat := Nat.mul_lt_mul_of_pos_right hgt hpp
        have h2 : b * η.period.toNat ≤ (a₀ + t) * η.period.toNat := Nat.mul_le_mul_right η.period.toNat (by omega)
        have h3 : (a₀ + t) * η.period.toNat = a₀ * η.period.toNat + t * η.period.toNat := by ring
        exact cells_placed_disjoint hpl hpl' h1 (by omega)
    subst hcase
    obtain ⟨m, E, -, -, -, hbefore, -⟩ := hpl'
    exact hbefore

/-- The mate has an actual central board at the window after a child of a packed source. -/
theorem packed_mate_gap_board {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D))
    (hspan : span H = span D * η.period.toNat + η.width)
    (hpacked : span D = (edgeComponents (interior D)).card + 1 +
      ∑ C ∈ edgeComponents (interior D), span C)
    {n d j : ℕ} (hj : j + 1 < span D)
    (hend : ∃ Y ∈ edgeComponents (interior H), η.period.toNat ≤ span Y ∧ ∃ a t : ℕ,
      (minContent Y - minContent H).toNat = a * η.period.toNat ∧
      span Y = t * η.period.toNat + η.width ∧ j = a + t)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hA : (j * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    Nonempty (CentralReadingBoard hHT hA) := by
  obtain ⟨c1, c2⟩ := packed_mate_gap_cuts hη hq hD hD2 hH hwhole hspan hpacked hj hend
  refine central_actual_free_diagonal_of_cuts hHT hA c1 ?_
  have : j * η.period.toNat + (η.width + 1) + (d + 1) = (j + 1) * η.period.toNat := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [this]
  exact c2

end SkewRestorationBash
