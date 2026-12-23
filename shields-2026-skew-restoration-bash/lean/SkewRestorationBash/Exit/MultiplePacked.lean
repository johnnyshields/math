/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleHighCount
import SkewRestorationBash.Exit.CellsPackedGrid
import SkewRestorationBash.Exit.StraightHeadSlotCount
import SkewRestorationBash.Exit.StraightHeadSlotOccCount

/-!
# Packed several-component sources: the mate's children cover every internal head grid

A packed source has `span D = r + 1 + ∑ t_i` for the `r` components of the interior of the outer
`D`, with spans `t_i`.  The mate's high components are placed blocks starting at multiples of `p`
with spans `t_i p + w` (`a22repeat:all-phase`), pairwise separated and inside `[p, N - p]`; their
grid intervals `[a, a + t]` hold `∑ (t_i + 1) = M - 1` grids, so they cover every internal grid
(`a22packed:gaps`, `rs:packed-intervals`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- Disjoint intervals inside `[1, M - 1]` with total length `M - 1` cover it. -/
theorem interval_cover {ι : Type*} [DecidableEq ι] (s : Finset ι) (a t : ι → ℕ) (M : ℕ)
    (hdisj : ∀ Y ∈ s, ∀ Y' ∈ s, Y ≠ Y' →
      Disjoint (Finset.Icc (a Y) (a Y + t Y)) (Finset.Icc (a Y') (a Y' + t Y')))
    (hsub : ∀ Y ∈ s, 1 ≤ a Y ∧ a Y + t Y ≤ M - 1)
    (hcard : ∑ Y ∈ s, (t Y + 1) = M - 1) :
    ∀ x : ℕ, 1 ≤ x → x ≤ M - 1 → ∃ Y ∈ s, a Y ≤ x ∧ x ≤ a Y + t Y := by
  intro x hx1 hxM
  by_contra hno
  push_neg at hno
  have hU : s.biUnion (fun Y => Finset.Icc (a Y) (a Y + t Y)) ⊆ (Finset.Icc 1 (M - 1)).erase x := by
    intro y hy
    obtain ⟨Y, hY, hyY⟩ := Finset.mem_biUnion.mp hy
    have h1 := Finset.mem_Icc.mp hyY
    have h2 := hsub Y hY
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    intro hyx
    subst hyx
    exact absurd h1.2 (not_le.mpr (hno Y hY h1.1))
  have hc := Finset.card_le_card hU
  rw [Finset.card_biUnion (fun Y hY Y' hY' hne => hdisj Y hY Y' hY' hne)] at hc
  simp only [Nat.card_Icc] at hc
  rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hx1, hxM⟩), Nat.card_Icc] at hc
  have : ∑ Y ∈ s, (a Y + t Y + 1 - a Y) = ∑ Y ∈ s, (t Y + 1) :=
    Finset.sum_congr rfl fun Y _ => by omega
  omega

/-- The grid data of one high component of the mate: its placed block starts at `a p`, has length
`t p + w`, and lies strictly inside the mate. -/
theorem mate_high_component_data {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H Y : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D)) {M : ℕ}
    (hspan : span H = M * η.period.toNat + η.width)
    (hY : Y ∈ edgeComponents (interior H)) (hh : η.period.toNat ≤ span Y) :
    ∃ a t : ℕ, (minContent Y - minContent H).toNat = a * η.period.toNat ∧
      span Y = t * η.period.toNat + η.width ∧
      PlacedPositiveComponent (chartBeta H) (a * η.period.toNat)
        (a * η.period.toNat + span Y) ∧ 1 ≤ a ∧ a + t < M := by
  obtain ⟨Z, hZ, -, hsp⟩ := mate_high_component hη hD hD2 hH hwhole hY hh
  obtain ⟨j, hj⟩ := mate_high_component_grid_phase hη hq hD hD2 hH hwhole hY hh
  have hp0 : (0 : ℤ) < (η.period.toNat : ℤ) := by
    have := Int.toNat_of_nonneg hη.period_pos.le
    have := hη.period_pos
    omega
  have hnn : 0 ≤ minContent Y - minContent H := by
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hY))
    have hxH : x ∈ H := (Finset.mem_filter.mp (component_subset hY hx)).1
    have : minContent H ≤ minContent Y := by
      rw [← hxc]
      exact minContent_le (Finset.mem_image.mpr ⟨x, hxH, rfl⟩)
    omega
  have hj0 : 0 ≤ j := by
    by_contra! hneg
    have := mul_neg_of_neg_of_pos hneg hp0
    omega
  have e : (minContent Y - minContent H).toNat = j.toNat * η.period.toNat := by
    have h1 : ((minContent Y - minContent H).toNat : ℤ) = minContent Y - minContent H :=
      Int.toNat_of_nonneg hnn
    have h2 : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
    have h3 : (((j.toNat * η.period.toNat : ℕ)) : ℤ) = j * (η.period.toNat : ℤ) := by
      push_cast; rw [h2]
    have h4 : (((minContent Y - minContent H).toNat : ℕ) : ℤ) =
        (((j.toNat * η.period.toNat : ℕ)) : ℤ) := by rw [h1, h3, hj]
    exact_mod_cast h4
  have hpl := cells_component_placed hH hY
  rw [e] at hpl
  have hpp : 0 < η.period.toNat := by omega
  refine ⟨j.toNat, span Z, e, hsp, hpl, ?_, ?_⟩
  · by_contra h0
    have ha : j.toNat = 0 := by omega
    rw [ha] at hpl
    have h1 := cellsStart_zero H η.period.toNat (span Y)
    rw [cellsStartIndicator_eq_ite, if_pos hpl] at h1
    omega
  · have hend := placed_end_lt hH (n := span H - 1) (by have := SkewGluing.span_pos hH; omega) hpl
    rw [hsp] at hend
    have h1 : (j.toNat + span Z) * η.period.toNat < M * η.period.toNat := by
      have : (j.toNat + span Z) * η.period.toNat = j.toNat * η.period.toNat +
          span Z * η.period.toNat := by ring
      have hs1 := SkewGluing.span_pos hH
      omega
    exact Nat.lt_of_mul_lt_mul_right h1

/-- Interior components with the same least content are equal. -/
theorem component_eq_of_minContent_eq {H Y Y' : Diagram} (hI : IsSkew (interior H))
    (hY : Y ∈ edgeComponents (interior H)) (hY' : Y' ∈ edgeComponents (interior H))
    (h : minContent Y = minContent Y') : Y = Y' := by
  obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hY))
  obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hY'))
  by_contra hne
  have := Plan.two_le_content_of_components hI hY hY' hne hx hy
  omega

open scoped Classical in
/-- **Packed coverage.**  In a packed source every internal head grid of the mate lies in the
closed grid interval `[a, a + t]` of one of its high components. -/
theorem packed_mate_covers {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D))
    (hspan : span H = span D * η.period.toNat + η.width)
    (hpacked : span D = (edgeComponents (interior D)).card + 1 +
      ∑ C ∈ edgeComponents (interior D), span C) :
    ∀ j : ℕ, 1 ≤ j → j < span D →
      ∃ Y ∈ edgeComponents (interior H), η.period.toNat ≤ span Y ∧ ∃ a t : ℕ,
        (minContent Y - minContent H).toNat = a * η.period.toNat ∧
        span Y = t * η.period.toNat + η.width ∧ a ≤ j ∧ j ≤ a + t := by
  have hI := CornerGluing.IsSkew.interior hD.1
  have hHI := CornerGluing.IsSkew.interior hH.1
  set p := η.period.toNat with hpdef
  set s := (edgeComponents (interior H)).filter (fun Y => p ≤ span Y) with hs
  have hpp : 0 < p := by have := hη.period_pos; omega
  have data : ∀ Y ∈ s, ∃ a t : ℕ, (minContent Y - minContent H).toNat = a * p ∧
      span Y = t * p + η.width ∧ PlacedPositiveComponent (chartBeta H) (a * p) (a * p + span Y) ∧
      1 ≤ a ∧ a + t < span D := fun Y hY =>
    mate_high_component_data hη hq hD hD2 hH hwhole hspan (Finset.mem_filter.mp hY).1
      (Finset.mem_filter.mp hY).2
  choose! a t hat using data
  have hnn : ∀ Y ∈ s, 0 ≤ minContent Y - minContent H := by
    intro Y hY
    have hYm := (Finset.mem_filter.mp hY).1
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hYm))
    have hxH : x ∈ H := (Finset.mem_filter.mp (component_subset hYm hx)).1
    have : minContent H ≤ minContent Y := by
      rw [← hxc]
      exact minContent_le (Finset.mem_image.mpr ⟨x, hxH, rfl⟩)
    omega
  have hdisj : ∀ Y ∈ s, ∀ Y' ∈ s, Y ≠ Y' →
      Disjoint (Finset.Icc (a Y) (a Y + t Y)) (Finset.Icc (a Y') (a Y' + t Y')) := by
    intro Y hY Y' hY' hne
    obtain ⟨e1, hsp1, hp1, -, -⟩ := hat Y hY
    obtain ⟨e2, hsp2, hp2, -, -⟩ := hat Y' hY'
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
    obtain ⟨hx1', hx2'⟩ := Finset.mem_Icc.mp hx'
    rcases lt_trichotomy (a Y) (a Y') with hlt | heq | hgt
    · have : a Y * p < a Y' * p := Nat.mul_lt_mul_of_pos_right hlt hpp
      refine cells_placed_disjoint hp1 hp2 this ?_
      have : a Y' * p ≤ (a Y + t Y) * p := Nat.mul_le_mul_right p (by omega)
      have h3 : (a Y + t Y) * p = a Y * p + t Y * p := by ring
      omega
    · have hY1 := (Finset.mem_filter.mp hY).1
      have hY2 := (Finset.mem_filter.mp hY').1
      apply hne
      refine component_eq_of_minContent_eq hHI hY1 hY2 ?_
      have n1 := hnn Y hY
      have n2 := hnn Y' hY'
      have : ((minContent Y - minContent H).toNat : ℤ) =
          ((minContent Y' - minContent H).toNat : ℤ) := by rw [e1, e2, heq]
      rw [Int.toNat_of_nonneg n1, Int.toNat_of_nonneg n2] at this
      omega
    · have : a Y' * p < a Y * p := Nat.mul_lt_mul_of_pos_right hgt hpp
      refine cells_placed_disjoint hp2 hp1 this ?_
      have : a Y * p ≤ (a Y' + t Y') * p := Nat.mul_le_mul_right p (by omega)
      have h3 : (a Y' + t Y') * p = a Y' * p + t Y' * p := by ring
      omega
  have hsub : ∀ Y ∈ s, 1 ≤ a Y ∧ a Y + t Y ≤ span D - 1 := by
    intro Y hY
    obtain ⟨-, -, -, h1, h2⟩ := hat Y hY
    exact ⟨h1, by omega⟩
  have hcount := mate_high_count hη hD hD2 hH hwhole
  have hspans := mate_high_spans_eq hη hD hD2 hH hwhole
  have hsum1 : ∑ Y ∈ s, span Y = ∑ C ∈ edgeComponents (interior D), (span C * p + η.width) := by
    rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
    exact congrArg Multiset.sum hspans
  have hsum2 : ∑ Y ∈ s, span Y = (∑ Y ∈ s, t Y) * p + s.card * η.width := by
    rw [Finset.sum_congr rfl (fun Y hY => (hat Y hY).2.1), Finset.sum_add_distrib,
      ← Finset.sum_mul]
    simp
  have hsum3 : ∑ C ∈ edgeComponents (interior D), (span C * p + η.width) =
      (∑ C ∈ edgeComponents (interior D), span C) * p +
        (edgeComponents (interior D)).card * η.width := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp
  have hts : ∑ Y ∈ s, t Y = ∑ C ∈ edgeComponents (interior D), span C := by
    have h : (∑ Y ∈ s, t Y) * p + s.card * η.width =
        (∑ C ∈ edgeComponents (interior D), span C) * p +
          (edgeComponents (interior D)).card * η.width := by
      rw [← hsum2, hsum1, hsum3]
    rw [hcount] at h
    exact Nat.eq_of_mul_eq_mul_right hpp (Nat.add_right_cancel h)
  have hcard : ∑ Y ∈ s, (t Y + 1) = span D - 1 := by
    rw [Finset.sum_add_distrib, hts]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [hcount]
    omega
  intro j hj1 hjM
  obtain ⟨Y, hY, hlo, hhi⟩ := interval_cover s a t (span D) hdisj hsub hcard j hj1 (by omega)
  obtain ⟨e1, hsp1, -, -, -⟩ := hat Y hY
  exact ⟨Y, (Finset.mem_filter.mp hY).1, (Finset.mem_filter.mp hY).2, a Y, t Y, e1, hsp1, hlo, hhi⟩

/-- In a packed source every central position `j p + r`, `w < r < p`, of the mate is in the first
period, inside the closed interval of a high component, or in the private interval after one: the
private intervals are exactly the translates of `(w, p)` after the last grid of each child. -/
theorem packed_central_positions {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D))
    (hspan : span H = span D * η.period.toNat + η.width)
    (hpacked : span D = (edgeComponents (interior D)).card + 1 +
      ∑ C ∈ edgeComponents (interior D), span C) :
    ∀ j : ℕ, j < span D →
      j = 0 ∨
      (∃ Y ∈ edgeComponents (interior H), η.period.toNat ≤ span Y ∧ ∃ a t : ℕ,
        (minContent Y - minContent H).toNat = a * η.period.toNat ∧
        span Y = t * η.period.toNat + η.width ∧ a ≤ j ∧ j < a + t) ∨
      (∃ Y ∈ edgeComponents (interior H), η.period.toNat ≤ span Y ∧ ∃ a t : ℕ,
        (minContent Y - minContent H).toNat = a * η.period.toNat ∧
        span Y = t * η.period.toNat + η.width ∧ j = a + t) := by
  intro j hj
  by_cases h0 : j = 0
  · exact Or.inl h0
  obtain ⟨Y, hY, hh, a, t, e, hsp, hlo, hhi⟩ :=
    packed_mate_covers hη hq hD hD2 hH hwhole hspan hpacked j (by omega) hj
  by_cases hlt : j < a + t
  · exact Or.inr (Or.inl ⟨Y, hY, hh, a, t, e, hsp, hlo, hlt⟩)
  · exact Or.inr (Or.inr ⟨Y, hY, hh, a, t, e, hsp, by omega⟩)

end SkewRestorationBash
