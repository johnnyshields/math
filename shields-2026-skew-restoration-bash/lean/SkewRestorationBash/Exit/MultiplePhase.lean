/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleInventory
import SkewRestorationBash.CentralChainPhase

/-!
# The phase of every high component of the mate

`a22repeat:all-phase`: every proper component of the mate whose whole has span at least `p` has
least column congruent to zero modulo `p`, and its largest row is congruent to `w`.  The ordered
chain of the occurrences of one high prime, built for one component `Z` of the outer's interior,
does not read the span of `Z`: its occurrence data is the cell version at span one and the general
version at span at least two.  The phase follows from the chain at the least column of each
occurrence, with no cell hypothesis.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- The ordered chain context of the occurrences of the prime `s_{η∘Z}` for any component `Z` of
the outer's interior. -/
theorem chain_context_of_component {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H Z : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    (hZ : Z ∈ edgeComponents (interior C)) :
    ∃ L : List (ℕ × ℕ), L ≠ [] ∧ ChainCtx η Z (cellProfile H).2 (span C + 1) (span C) L := by
  have hZc := isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hZ
  have hCspan := two_le_span_of_two_le_card hC hC2
  obtain ⟨L, hb, hd, ho, hn, hz, hc, hf⟩ :=
    chain_links_flat_all hη hC hC2 hH hwhole hZ (J := span C + 1) le_rfl
  obtain ⟨hl, hr⟩ := whole_parent_cuts' hη hq hC hCspan hH hwhole
  have htop : (cellProfile H).2.xi 0 = ((span C * η.period.toNat + η.width : ℕ) : ℤ) := by
    rw [← span_eq_xi_zero hH, span_eq_of_cellSchur_eq hH (hη.isConnectedSkew_compose hC) hwhole,
      MarkedInner.span_compose hC hη]
    push_cast
    rw [Int.toNat_of_nonneg hη.period_pos.le]
  have hsp : 1 ≤ span Z := by have := SkewGluing.span_pos hZc; omega
  have hocc : OccurrenceData η Z := by
    by_cases h1 : span Z = 1
    · exact cell_occurrence_data hη hq hZc h1
    · exact occurrenceData_of_two_le hη hq hZc (by omega)
  refine ⟨L, hn, ?_⟩
  exact {
    legal := hη
    period2 := hq
    conn := hZc
    occ := hocc
    cut1 := hl
    cut2 := hr
    top := htop
    topJ := by omega
    topK := by omega
    blocks := hb
    disj := hd
    ord := ho
    div := hz
    comp := hc
    flat := hf }

/-- **`a22repeat:all-phase`, least column.**  Every high interior component of the mate starts at a
multiple of the period. -/
theorem mate_high_component_grid_phase {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H Y : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D))
    (hY : Y ∈ edgeComponents (interior H)) (hh : η.period.toNat ≤ span Y) :
    ∃ j : ℤ, minContent Y - minContent H = j * (η.period.toNat : ℤ) := by
  classical
  obtain ⟨Z, hZ, hsch, -⟩ := mate_high_component hη hD hD2 hH hwhole hY hh
  obtain ⟨L, -, ctx⟩ := chain_context_of_component hη hq hD hD2 hH hwhole hZ
  obtain ⟨k, hk, rec⟩ := selected_record_complete hH ctx hY hsch
  obtain ⟨_, s, e, _, _, hb, hxshape, _, hmin, _, _⟩ := rec
  have hj : ∃ j : ℤ, zN (cellProfile H).2 (k.1 + k.2 - 2) = j * (η.period.toNat : ℤ) :=
    central_selected_chain_grid_phase ctx k hk
  obtain ⟨j, hj⟩ := hj
  have hle := Fin.le_def.mp hb.le
  have hseat : k.1 + k.2 - 2 = e.val := by rw [hxshape]; simp only; omega
  rw [hseat] at hj
  exact ⟨j, hmin.trans hj⟩

/-- **`a22repeat:all-phase`.**  Every high interior component of the mate is a placed block of its
proper beta diagram from a multiple of the period, of length `t p + w`, with `t` the span of a
component of the outer's interior. -/
theorem mate_high_component_grid_placed {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H Y : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D))
    (hY : Y ∈ edgeComponents (interior H)) (hh : η.period.toNat ≤ span Y) :
    ∃ Z ∈ edgeComponents (interior D), ∃ j : ℕ,
      PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
        (j * η.period.toNat + (span Z * η.period.toNat + η.width)) := by
  obtain ⟨Z, hZ, hpl⟩ := mate_high_component_placed hη hD hD2 hH hwhole hY hh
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
  refine ⟨Z, hZ, j.toNat, ?_⟩
  have e : (minContent Y - minContent H).toNat = j.toNat * η.period.toNat := by
    have h1 : ((minContent Y - minContent H).toNat : ℤ) = minContent Y - minContent H :=
      Int.toNat_of_nonneg hnn
    have h2 : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
    have h3 : (((j.toNat * η.period.toNat : ℕ)) : ℤ) = j * (η.period.toNat : ℤ) := by
      push_cast; rw [h2]
    have h4 : (((minContent Y - minContent H).toNat : ℕ) : ℤ) =
        (((j.toNat * η.period.toNat : ℕ)) : ℤ) := by rw [h1, h3, hj]
    exact_mod_cast h4
  rwa [e] at hpl

end SkewRestorationBash
