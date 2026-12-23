/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsPlacedHeights
import SkewRestorationBash.Exit.CellsFreeHeadWords
import SkewRestorationBash.Exit.CellsTableBoards
import SkewRestorationBash.Exit.CellsRotateWords
import SkewRestorationBash.PureCellHeadWords
import SkewRestorationBash.InteriorTopology

/-!
# An interior cell of the outer places the source read

For a connected outer `C` with discrete interior and an interior cell at the coarse content `g`, the
composite `F = ω ∘ C` has a placed component of its source read on the block
`[g p, g p + p + w]`.  The heights of `C` at `g - 1` and `g + 1` are one, because interior cells at
consecutive contents of a skew diagram are comparable and hence edge-adjacent in the interior.  The
height of `F` is at least two inside the block, by the native words of the head windows at `g` and
`g + 1` and the words of the inner between them.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

/-- **Interior cells at consecutive contents of a skew diagram are edge-adjacent.** -/
theorem no_consecutive_interior_contents {C : Diagram} (hC : IsConnectedSkew C)
    (hd : HasDiscreteInterior C) {u v : ℤ × ℤ} (hu : u ∈ interior C) (hv : v ∈ interior C) :
    content v ≠ content u + 1 := by
  intro h
  have hsk : CornerGluing.IsSkew (interior C) := CornerGluing.IsSkew.interior hC.1
  obtain ⟨i1, j1⟩ := u
  obtain ⟨i2, j2⟩ := v
  simp only [content] at h
  by_cases h1 : i1 ≤ i2 ∧ j1 ≤ j2
  · have hmem := hsk _ hu _ hv h1.1 h1.2 i1 (Finset.mem_Icc.mpr ⟨le_rfl, h1.1⟩) (j1 + 1)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    refine hd _ hu _ hmem ?_
    simp [SkewGluing.CellAdj]
  · by_cases h2 : i2 ≤ i1 ∧ j2 ≤ j1
    · have hmem := hsk _ hv _ hu h2.1 h2.2 (i1 - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j1
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      refine hd _ hu _ hmem ?_
      simp [SkewGluing.CellAdj]
    · exfalso
      omega


/-- The height after a window of positions is the height before it plus the window's increments. -/
theorem hwd_window (P : Diagram) (f : ℤ → ℤ) (c0 : ℤ) (hc0 : 1 ≤ c0) (N : ℤ)
    (hf : ∀ x, 0 ≤ x → x ≤ N → Yw P (c0 + x) - Xw P (c0 + x) = f x) :
    ∀ c, 0 ≤ c → c ≤ N → hwd P (c0 + c) = hwd P (c0 - 1) + ∑ x ∈ Finset.Icc (0 : ℤ) c, f x := by
  intro c hc0' hcN
  induction c, hc0' using Int.le_induction with
  | base =>
    have h := hwd_succ P (k := c0 - 1) (by omega)
    have e : c0 - 1 + 1 = c0 + 0 := by ring
    rw [e] at h
    rw [h, hf 0 le_rfl (by omega)]
    simp
  | succ k hk ih =>
    have h1 := hwd_succ P (k := c0 + k) (by omega)
    have e : c0 + k + 1 = c0 + (k + 1) := by ring
    rw [e] at h1
    rw [h1, ih (by omega), hf (k + 1) (by omega) hcN]
    have e2 : Finset.Icc (0 : ℤ) (k + 1) = insert (k + 1) (Finset.Icc 0 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [e2, Finset.sum_insert (by simp)]
    ring

/-- **The head window of a block** at the outer position `j`: the height of the composite is the
height before the block plus the table sum at the outer's ports. -/
theorem hwd_head_window {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) {j : ℤ}
    (hj : 1 ≤ j) (hjs : j ≤ span D) {c : ℤ} (hc0 : 0 ≤ c) (hcw : c ≤ ω.widthZ) :
    hwd (ω.compose D) (j * ω.period + c) =
      hwd (ω.compose D) (j * ω.period - 1) + tableSum ω s t (Xw D j) (Yw D j) c := by
  have h := hwd_window (ω.compose D)
    (fun x => nativeGridColWord ω s t x (Xw D j) (Yw D j) -
      nativeGridRowWord ω s t x (Xw D j) (Yw D j)) (j * ω.period) (by nlinarith) ω.widthZ
    (fun x hx0 hx1 => by
      have hh := native_grid_all_closed_words hω hph hp hD (j := j) (x := x) (by omega) hjs hx0 hx1
      rw [hh.1, hh.2])
    c hc0 hcw
  exact h

/-- The prefix sums of the native tables at the ports of a rise and of a fall. -/
theorem tableSum_rise_fall {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (c : ℤ) (hc0 : 0 ≤ c) (hcw : c < η.widthZ) :
    1 ≤ tableSum η s t 0 1 c ∧ 0 ≤ tableSum η s t 1 0 c := by
  have hWc : IsConnectedSkew η.W := hη.nonemptyMark.2.1
  have hsp : (span η.W : ℤ) = η.widthZ := rfl
  have hlow : 1 ≤ hwd η.W c := one_le_hwd hWc hc0 (by omega)
  rcases hcase : η.case with _ | _ | _ | _
  · rw [tableSum_a hη hph hcase 0 1 c hc0, tableSum_a hη hph hcase 1 0 c hc0]
    constructor <;> split_ifs <;> omega
  · rw [tableSum_b hη hph hcase 0 1 c hc0, tableSum_b hη hph hcase 1 0 c hc0]
    constructor <;> split_ifs <;> omega
  · have hst := phases_ne_of_mixed hη hph (Or.inl hcase)
    rw [tableSum_c hη hph hst hcase 0 1 c hc0, tableSum_c hη hph hst hcase 1 0 c hc0]
    constructor <;> split_ifs <;> omega
  · have hst := phases_ne_of_mixed hη hph (Or.inr hcase)
    rw [tableSum_d hη hph hst hcase 0 1 c hc0, tableSum_d hη hph hst hcase 1 0 c hc0]
    constructor <;> split_ifs <;> omega

/-- The words of the composite at a central residue, strictly between the width and the period,
are those of the inner. -/
theorem central_words {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period) {D : Diagram}
    (hD : IsConnectedSkew D) {g : ℤ} (hg : 0 ≤ g) (hgs : g < span D) {x : ℤ}
    (hx0 : ω.widthZ < x) (hx1 : x < ω.period) :
    Xw (ω.compose D) (g * ω.period + x) = Xw ω.E x ∧
      Yw (ω.compose D) (g * ω.period + x) = Yw ω.E x := by
  obtain ⟨s, t, hphase⟩ := hω.exists_hasPhases
  have hw0 : 0 ≤ ω.widthZ := by unfold MarkedInner.widthZ; positivity
  have hst : s ≤ ω.widthZ ∧ t ≤ ω.widthZ := by
    rcases hphase with ⟨-, rfl, rfl⟩ | ⟨-, hph⟩
    · exact ⟨hw0, hw0⟩
    · obtain ⟨-, h2, -, h4, -, -⟩ := id hph
      exact ⟨h2, by omega⟩
  have hp0 : 0 < ω.period := by omega
  have hspc := MarkedInner.span_compose_Z hω hD
  have hz : 0 < g * ω.period + x := by have := mul_nonneg hg hp0.le; omega
  have hbd : g * ω.period + x ≤ (span (ω.compose D) : ℤ) := by
    rw [hspc]
    have : (g + 1) * ω.period ≤ (span D : ℤ) * ω.period :=
      mul_le_mul_of_nonneg_right (by omega) hp0.le
    nlinarith
  have hdiv : (g * ω.period + x - 1) / ω.period = g := by
    rw [show g * ω.period + x - 1 = (x - 1) + g * ω.period by ring,
      Int.add_mul_ediv_right _ _ hp0.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    ring
  have hread : natPos ω.period (span D) (g * ω.period + x) = x := by
    rw [natPos, ite_eq_right (not_le.mpr hz), hdiv, min_eq_left (show g ≤ (span D : ℤ) - 1 by omega)]
    ring
  have hrem : (g * ω.period + x) % ω.period = x := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hx1]
  obtain ⟨hX, hY⟩ := hω.compose_native hphase hp hD (g * ω.period + x) hz.le hbd
  rw [hrem, hread] at hX hY
  refine ⟨hX ?_, hY ?_⟩
  · cases hc : ω.case <;> simp only [holesB] <;> simp <;> omega
  · cases hc : ω.case <;> simp only [holesA] <;> simp <;> omega


/-- The height of the inner at the private diagonal `w` is one. -/
theorem hwd_inner_width {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period) :
    hwd ω.E ω.widthZ = 1 := by
  have U : IsConnectedSkew ({((0 : ℤ), (0 : ℤ))} : Diagram) := isConnectedSkew_singleton _
  have h := (hω.hwd_compose_private hp U (j := 0) le_rfl (by have := span_pos U; omega)).1
  rw [compose_zero_cell ω] at h
  simpa [hwd_zero] using h

/-- **Central heights.**  Between the width and the period the height of the composite at block `g`
is the height of the outer plus the height of the inner, less one. -/
theorem hwd_central {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period) {D : Diagram}
    (hD : IsConnectedSkew D) {g : ℤ} (hg : 0 ≤ g) (hgs : g < span D) :
    ∀ r : ℤ, ω.widthZ ≤ r → r ≤ ω.period - 1 →
      hwd (ω.compose D) (g * ω.period + r) = hwd D g + hwd ω.E r - 1 := by
  have hE1 := hwd_inner_width hω hp
  have hw0 : 0 ≤ ω.widthZ := by unfold MarkedInner.widthZ; positivity
  intro r hr0
  induction r, hr0 using Int.le_induction with
  | base =>
    intro _
    rw [(hω.hwd_compose_private hp hD hg hgs).1, hE1]
    ring
  | succ r hr ih =>
    intro hr1
    have ih := ih (by omega)
    have hw := central_words hω hp hD hg hgs (x := r + 1) (by omega) (by omega)
    have e : g * ω.period + (r + 1) = (g * ω.period + r) + 1 := by ring
    rw [e, hwd_succ _ (by have := mul_nonneg hg (show (0 : ℤ) ≤ ω.period by omega); omega),
      hwd_succ ω.E (by omega), ih]
    have hw' := hw
    rw [e] at hw'
    rw [hw'.1, hw'.2]
    ring

/-- **Heights of a block above the outer's rise.**  If the outer has height `1` at `g - 1` and
`g + 1` and at least `2` at `g`, the composite has height at least `2` on
`[g p, g p + p + w - 1]`. -/
theorem hwd_block_ge_two {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period) {D : Diagram}
    (hD : IsConnectedSkew D) {g : ℤ} (hg : 1 ≤ g) (hgs : g + 1 < span D)
    (hlow : hwd D (g - 1) = 1) (hhigh : 2 ≤ hwd D g) (hnext : hwd D (g + 1) = 1) :
    ∀ c : ℤ, g * ω.period ≤ c → c < g * ω.period + ω.period + ω.widthZ →
      2 ≤ hwd (ω.compose D) c := by
  have hsp := span_pos hD
  have hw0 : 0 ≤ ω.widthZ := by unfold MarkedInner.widthZ; positivity
  have hwq : ω.widthZ < ω.period := hω.2.2.1.2
  have hp0 : 0 < ω.period := by omega
  -- the bits of the outer at `g` and `g + 1`
  have hXg := Xw_bit hD (k := g) (by omega) (by omega)
  have hYg := Yw_bit hD (k := g) (by omega) (by omega)
  have hXg1 := Xw_bit hD (k := g + 1) (by omega) (by omega)
  have hYg1 := Yw_bit hD (k := g + 1) (by omega) (by omega)
  have s0 := hwd_succ D (k := g - 1) (by omega)
  have s1 := hwd_succ D (k := g) (by omega)
  rw [show g - 1 + 1 = g by ring] at s0
  have hX0 : Xw D g = 0 := by omega
  have hY0 : Yw D g = 1 := by omega
  have hX1 : Xw D (g + 1) = 1 := by omega
  have hY1 : Yw D (g + 1) = 0 := by omega
  have hdg : hwd D g = 2 := by omega
  have hgp : 0 ≤ g * ω.period := by positivity
  -- heights of the composite at the private positions around the block
  have pg := hω.hwd_compose_private hp hD (j := g) (by omega) (by omega)
  have pg0 := hω.hwd_compose_private hp hD (j := g - 1) (by omega) (by omega)
  have hbefore : hwd (ω.compose D) (g * ω.period - 1) = 1 := by
    have := pg0.2
    rw [show (g - 1) * ω.period + ω.period - 1 = g * ω.period - 1 by ring, hlow] at this
    exact this
  have hafter : hwd (ω.compose D) ((g + 1) * ω.period - 1) = hwd D g := by
    have := pg.2
    rw [show (g + 1) * ω.period - 1 = g * ω.period + ω.period - 1 by ring]
    exact this
  intro c hc1 hc2
  by_cases hA : c < g * ω.period + ω.widthZ
  · -- head window of block `g`
    have hwpos : 0 < ω.widthZ := by omega
    obtain ⟨s, t, hphase⟩ := hω.exists_hasPhases
    obtain ⟨hne, hph⟩ := hasPhases_nonempty hω hwpos hphase
    have h := hwd_head_window hne hph hp hD (j := g) hg (by omega) (c := c - g * ω.period)
      (by omega) (by omega)
    rw [show g * ω.period + (c - g * ω.period) = c by ring, hbefore, hX0, hY0] at h
    have := (tableSum_rise_fall hne hph (c - g * ω.period) (by omega) (by omega)).1
    omega
  · by_cases hB : c < g * ω.period + ω.period
    · -- central residues
      have h := hwd_central hω hp hD (g := g) (by omega) (by omega) (c - g * ω.period)
        (by omega) (by omega)
      rw [show g * ω.period + (c - g * ω.period) = c by ring] at h
      have hE : 1 ≤ hwd ω.E (c - g * ω.period) := by
        have hspE : (span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.span_eq
        exact one_le_hwd hω.1.1 (by omega) (by omega)
      omega
    · -- head window of block `g + 1`
      have hwpos : 0 < ω.widthZ := by omega
      obtain ⟨s, t, hphase⟩ := hω.exists_hasPhases
      obtain ⟨hne, hph⟩ := hasPhases_nonempty hω hwpos hphase
      have h := hwd_head_window hne hph hp hD (j := g + 1) (by omega) (by omega)
        (c := c - (g + 1) * ω.period) (by nlinarith) (by nlinarith)
      rw [show (g + 1) * ω.period + (c - (g + 1) * ω.period) = c by ring, hafter, hX1,
        hY1] at h
      have := (tableSum_rise_fall hne hph (c - (g + 1) * ω.period) (by nlinarith)
        (by nlinarith)).2
      omega


/-- The height word of the half-turn is the reversed height word. -/
theorem hwd_rotate {P : Diagram} (hP : IsConnectedSkew P) {k : ℤ} (h0 : 0 ≤ k)
    (h1 : k < (span P : ℤ)) : hwd (rotate P) k = hwd P ((span P : ℤ) - 1 - k) := by
  have hR := isConnectedSkew_rotate hP
  rw [hwd_eq_height hR h0 (by rw [span_rotate]; exact h1), hwd_eq_height hP (by omega) (by omega)]
  exact SkewRibbonPeriod.height_rotate_at hP

/-- The heights of the composite around the block of an outer height peak. -/
theorem composite_peak_heights {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    {C : Diagram} (hC : IsConnectedSkew C) {g : ℤ} (hg : 1 ≤ g) (hgs : g + 1 < span C)
    (hlow : hwd C (g - 1) = 1) (hnext : hwd C (g + 1) = 1) :
    hwd (ω.compose C) (g * ω.period - 1) = 1 ∧
      hwd (ω.compose C) ((g + 1) * ω.period + ω.widthZ) = 1 := by
  have pg0 := hω.hwd_compose_private hp hC (j := g - 1) (by omega) (by omega)
  have pg1 := hω.hwd_compose_private hp hC (j := g + 1) (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · have := pg0.2
    rwa [show (g - 1) * ω.period + ω.period - 1 = g * ω.period - 1 by ring, hlow] at this
  · rw [pg1.1, hnext]

/-- **The source read is placed at an outer height peak.**  A connected outer whose height word is
`1` at `g - 1` and `g + 1` and at least `2` at `g` places the composite's component on
`[g p, g p + p + w]`. -/
theorem placed_source_of_heights {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    {C : Diagram} (hC : IsConnectedSkew C) {g : ℕ} (hg : 1 ≤ g) (hgs : g + 1 < span C)
    (hlow : hwd C ((g : ℤ) - 1) = 1) (hhigh : 2 ≤ hwd C (g : ℤ))
    (hnext : hwd C ((g : ℤ) + 1) = 1) :
    PlacedPositiveComponent (chartBeta (ω.compose C)) (g * ω.period.toNat)
      (g * ω.period.toNat + (ω.period.toNat + ω.width)) := by
  have hpc : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  have hwc : ((ω.width : ℕ) : ℤ) = ω.widthZ := rfl
  have hwq : ω.widthZ < ω.period := hω.2.2.1.2
  have hF := hω.isConnectedSkew_compose hC
  have hspc := MarkedInner.span_compose_Z hω hC
  have hpk := composite_peak_heights hω hp hC (g := g) (by omega) (by exact_mod_cast hgs) hlow hnext
  have hblk := hwd_block_ge_two hω hp hC (g := g) (by omega) (by exact_mod_cast hgs) hlow hhigh
    hnext
  have hpp : 2 ≤ ω.period.toNat := by omega
  have hgp : 1 ≤ g * ω.period.toNat := Nat.mul_pos hg (by omega)
  refine placed_of_heights hF hgp (by omega) ?_ ?_ ?_ ?_
  · have h1 : (((g + 1) * ω.period.toNat + ω.width : ℕ) : ℤ) < span C * ω.period + ω.widthZ := by
      push_cast
      rw [hpc, hwc]
      nlinarith
    have e : g * ω.period.toNat + (ω.period.toNat + ω.width) =
        (g + 1) * ω.period.toNat + ω.width := by
      ring
    rw [e]
    have := hspc
    omega
  · have e : (((g * ω.period.toNat) - 1 : ℕ) : ℤ) = (g : ℤ) * ω.period - 1 := by
      push_cast [Nat.cast_sub hgp]
      rw [hpc]
    rw [e]
    exact hpk.1
  · have e : (((g * ω.period.toNat + (ω.period.toNat + ω.width) : ℕ)) : ℤ) =
        ((g : ℤ) + 1) * ω.period + ω.widthZ := by
      push_cast
      rw [hpc, hwc]
      ring
    rw [e]
    exact hpk.2
  · intro c hc1 hc2
    have := hblk (c : ℤ) (by
      have : ((g * ω.period.toNat : ℕ) : ℤ) = (g : ℤ) * ω.period := by push_cast; rw [hpc]
      omega) (by
      have e : ((g * ω.period.toNat + (ω.period.toNat + ω.width) : ℕ) : ℤ) =
          (g : ℤ) * ω.period + ω.period + ω.widthZ := by
        push_cast; rw [hpc, hwc]; ring
      omega)
    exact this

/-- **The half-turned source read is placed at the mirrored block.** -/
theorem placed_rotate_source_of_heights {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    {C : Diagram} (hC : IsConnectedSkew C) {g : ℕ} (hg : 1 ≤ g) (hgs : g + 1 < span C)
    (hlow : hwd C ((g : ℤ) - 1) = 1) (hhigh : 2 ≤ hwd C (g : ℤ))
    (hnext : hwd C ((g : ℤ) + 1) = 1) :
    PlacedPositiveComponent (chartBeta (rotate (ω.compose C)))
      ((span C - 1 - g) * ω.period.toNat)
      ((span C - 1 - g) * ω.period.toNat + (ω.period.toNat + ω.width)) := by
  have hpc : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  have hwc : ((ω.width : ℕ) : ℤ) = ω.widthZ := rfl
  have hwq : ω.widthZ < ω.period := hω.2.2.1.2
  have hF := hω.isConnectedSkew_compose hC
  have hR := isConnectedSkew_rotate hF
  have hspc := MarkedInner.span_compose_Z hω hC
  have hpk := composite_peak_heights hω hp hC (g := g) (by omega) (by exact_mod_cast hgs) hlow hnext
  have hblk := hwd_block_ge_two hω hp hC (g := g) (by omega) (by exact_mod_cast hgs) hlow hhigh
    hnext
  have hpp : 2 ≤ ω.period.toNat := by omega
  have hp0 : (0 : ℤ) < ω.period := by omega
  obtain ⟨m, hm⟩ : ∃ m, span C = m + g + 1 := ⟨span C - 1 - g, by omega⟩
  have hq : span C - 1 - g = m := by omega
  rw [hq]
  have hmc : (span C : ℤ) = m + g + 1 := by exact_mod_cast hm
  have hspR : (span (rotate (ω.compose C)) : ℤ) = span C * ω.period + ω.widthZ := by
    rw [span_rotate]; exact hspc
  have hqc : ((m * ω.period.toNat : ℕ) : ℤ) = m * ω.period := by push_cast; rw [hpc]
  have hLc : (((ω.period.toNat + ω.width : ℕ)) : ℤ) = ω.period + ω.widthZ := by
    push_cast; rw [hpc, hwc]
  have hmp : 1 ≤ m * ω.period.toNat := by
    have : 1 ≤ m := by omega
    exact Nat.mul_pos this (by omega)
  have hspF : (span (ω.compose C) : ℤ) =
      (m : ℤ) * ω.period + g * ω.period + ω.period + ω.widthZ := by
    rw [hspc, hmc]; ring
  have hgp : (1 : ℤ) * ω.period ≤ g * ω.period := mul_le_mul_of_nonneg_right (by omega) hp0.le
  have hm0 : (0 : ℤ) ≤ (m : ℤ) * ω.period := by positivity
  refine placed_of_heights hR hmp (by omega) ?_ ?_ ?_ ?_
  · have : ((m * ω.period.toNat + (ω.period.toNat + ω.width) : ℕ) : ℤ) <
        span (rotate (ω.compose C)) := by
      push_cast; rw [hpc, hwc, hspR, hmc]; linarith
    omega
  · have e : (((m * ω.period.toNat) - 1 : ℕ) : ℤ) = (m : ℤ) * ω.period - 1 := by
      push_cast [Nat.cast_sub hmp]; rw [hpc]
    rw [e, hwd_rotate hF (by omega) (by rw [hspF]; linarith)]
    have e2 : (span (ω.compose C) : ℤ) - 1 - ((m : ℤ) * ω.period - 1) =
        ((g : ℤ) + 1) * ω.period + ω.widthZ := by
      rw [hspF]; ring
    rw [e2]
    exact hpk.2
  · have e : (((m * ω.period.toNat + (ω.period.toNat + ω.width) : ℕ)) : ℤ) =
        (m : ℤ) * ω.period + ω.period + ω.widthZ := by
      push_cast; rw [hpc, hwc]; ring
    rw [e, hwd_rotate hF (by omega) (by rw [hspF]; linarith)]
    have e2 : (span (ω.compose C) : ℤ) - 1 - ((m : ℤ) * ω.period + ω.period + ω.widthZ) =
        (g : ℤ) * ω.period - 1 := by
      rw [hspF]; ring
    rw [e2]
    exact hpk.1
  · intro c hc1 hc2
    have hc1' : (m : ℤ) * ω.period ≤ c := by
      have : ((m * ω.period.toNat : ℕ) : ℤ) = (m : ℤ) * ω.period := by push_cast; rw [hpc]
      omega
    have hc2' : (c : ℤ) < (m : ℤ) * ω.period + ω.period + ω.widthZ := by
      have e : ((m * ω.period.toNat + (ω.period.toNat + ω.width) : ℕ) : ℤ) =
          (m : ℤ) * ω.period + ω.period + ω.widthZ := by
        push_cast; rw [hpc, hwc]; ring
      omega
    rw [hwd_rotate hF (by omega) (by rw [hspF]; linarith)]
    apply hblk
    · have e2 : (span (ω.compose C) : ℤ) - 1 - c ≥ (g : ℤ) * ω.period := by
        rw [hspF]; linarith
      omega
    · rw [hspF]; linarith


/-- **An interior cell of a connected outer with discrete interior is a height peak.**  The cell
sits at the coarse content `g`, the height word is at least `2` there and equal to `1` at `g - 1` and
`g + 1`. -/
theorem outer_peak_of_interior {C : Diagram} (hC : IsConnectedSkew C) (hd : HasDiscreteInterior C)
    {x : ℤ × ℤ} (hx : x ∈ interior C) :
    ∃ g : ℕ, 1 ≤ g ∧ g + 1 < span C ∧ content x = minContent C + g ∧
      hwd C ((g : ℤ) - 1) = 1 ∧ 2 ≤ hwd C (g : ℤ) ∧ hwd C ((g : ℤ) + 1) = 1 := by
  have xC : x ∈ C := (Finset.mem_filter.mp hx).1
  have hcm := content_mem_contents xC
  have mn := minContent_le hcm
  have mx := le_maxContent hcm
  have hsp := span_eq_of_isConnectedSkew hC
  have hmc : ∀ {j : ℤ}, j ∈ contents C ↔ minContent C ≤ j ∧ j ≤ maxContent C :=
    fun {j} => (isConnectedSkew_iff_diagonal.mp hC).mem_contents_iff (k := j)
  obtain ⟨g, hg⟩ : ∃ g : ℕ, (g : ℤ) = content x - minContent C :=
    ⟨(content x - minContent C).toNat, by omega⟩
  have hgs : (g : ℤ) < span C := by omega
  have hhigh : 2 ≤ hwd C (g : ℤ) := by
    rw [hwd_eq_height hC (by omega) hgs, show minContent C + (g : ℤ) = content x by omega]
    exact SkewRibbonPeriod.height_ge_two_of_interior hx
  have hg0 : 1 ≤ g := by
    by_contra h
    have : g = 0 := by omega
    subst this
    have := hwd_zero C
    simp at hhigh
    omega
  have hspn := span_pos hC
  have hlast : hwd C ((span C : ℤ) - 1) = 1 := by
    have s1 := hwd_succ C (k := (span C : ℤ) - 1) (by omega)
    rw [show (span C : ℤ) - 1 + 1 = span C by ring, hwd_span hC, Yw_span (by omega),
      Xw_span (by omega)] at s1
    omega
  have hg1 : g + 1 < span C := by
    by_contra h
    have : (g : ℤ) = span C - 1 := by omega
    rw [this, hlast] at hhigh
    omega
  refine ⟨g, hg0, hg1, by omega, ?_, hhigh, ?_⟩
  · have h1 := hwd_pos hC (k := (g : ℤ) - 1) (by omega) (by omega)
    by_contra hne
    have h2 : 2 ≤ hwd C ((g : ℤ) - 1) := by omega
    rw [hwd_eq_height hC (by omega) (by omega)] at h2
    obtain ⟨y, hy, hyc⟩ := SkewRibbonPeriod.exists_interior_of_height hC.1
      (hmc.mpr ⟨by omega, by omega⟩) h2
    exact no_consecutive_interior_contents hC hd hy hx (by omega)
  · have h1 := hwd_pos hC (k := (g : ℤ) + 1) (by omega) (by omega)
    by_contra hne
    have h2 : 2 ≤ hwd C ((g : ℤ) + 1) := by omega
    rw [hwd_eq_height hC (by omega) (by omega)] at h2
    obtain ⟨y, hy, hyc⟩ := SkewRibbonPeriod.exists_interior_of_height hC.1
      (hmc.mpr ⟨by omega, by omega⟩) h2
    exact no_consecutive_interior_contents hC hd hx hy (by omega)

/-- **The source reads are placed at an interior cell of the outer.**  An interior cell of the outer
`C` at the coarse content `g` places the component of the read of `ω ∘ C` on
`[g p, g p + p + w]` and the component of the half-turned read on the mirrored block. -/
theorem placed_of_interior_cell {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period)
    {C : Diagram} (hC : IsConnectedSkew C) (hd : HasDiscreteInterior C) {x : ℤ × ℤ}
    (hx : x ∈ interior C) :
    ∃ g : ℕ, 1 ≤ g ∧ g + 1 < span C ∧ content x = minContent C + g ∧
      PlacedPositiveComponent (chartBeta (ω.compose C)) (g * ω.period.toNat)
        (g * ω.period.toNat + (ω.period.toNat + ω.width)) ∧
      PlacedPositiveComponent (chartBeta (rotate (ω.compose C)))
        ((span C - 1 - g) * ω.period.toNat)
        ((span C - 1 - g) * ω.period.toNat + (ω.period.toNat + ω.width)) := by
  obtain ⟨g, hg1, hgs, hc, hl, hh, hn⟩ := outer_peak_of_interior hC hd hx
  exact ⟨g, hg1, hgs, hc, placed_source_of_heights hω hp hC hg1 hgs hl hh hn,
    placed_rotate_source_of_heights hω hp hC hg1 hgs hl hh hn⟩

end SkewRestorationBash
