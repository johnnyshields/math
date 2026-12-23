/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralSourceGridPhase
import CornerGluing.AlphaRowCandidate

/-!
# Complete native source occupancy at the original grid samples

An actual high component supplies one distinct occupied coarse content.
The exact cofactor multiplicity counts *all* such components; comparison
with the actual coarse contents is done before asserting a vacancy. The
source height samples then exclude every other crossing of the two cuts.
-/

open scoped BigOperators

namespace SkewRestorationClock

open SkewGluing SkewRibbonPeriod
open SkewAreaInduction (HasDiscreteInterior)
open SkewCoframeRigidity.Coframe (rowPos colPos)

private theorem source_inner_span_nat {η : MarkedInner} (hη : η.IsLegal) :
    span η.E = η.period.toNat + η.width := by
  have h := hη.1.span_eq
  rw [← Int.toNat_of_nonneg hη.period_pos.le] at h
  exact_mod_cast h

/-- The actual high components occur with the full transported multiplicity.
No statement about their positions is used here. -/
theorem pure_cell_source_high_component_count {η : MarkedInner} (hη : η.IsLegal)
    {C : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C) :
    ((edgeComponents (interior (η.compose C))).filter
      (fun Y => η.period.toNat ≤ span Y)).card = (interior C).card := by
  classical
  let F := η.compose C
  let f := cellSchur η.E
  let A := edgeComponents (interior F)
  let high := fun Y : Diagram => η.period.toNat ≤ span Y
  have hF := hη.isConnectedSkew_compose hC
  have hFI : IsSkew (interior F) := CornerGluing.IsSkew.interior hF.1
  have hdisc : CornerGluing.HasDiscreteInterior C :=
    (hasDiscreteInterior_iff_singleton_components C).mp hd
  have hnative := (toCornerMark_isLegal hη).inner_multiplicity_discrete hC hC₂ hdisc
  have hmult : emultiplicity f (cellSchur (interior F)) = ((interior C).card : ℕ∞) := by
    rw [show f = CornerGluing.cellSchur η.E hη.1.1.1 from cellSchur_eq_corner hη.1.1,
      cellSchur_eq_corner_skew hFI]
    have hcEq : CornerGluing.diagramInterior ((toCornerMark η).compose C) = interior F :=
      congrArg CornerGluing.diagramInterior (toCornerMark_compose η C)
    have hsEq := corner_cellSchur_congr hcEq
      ((toCornerMark_isLegal hη).connected_compose hC).1.interior hFI
    rw [hsEq] at hnative
    exact hnative
  have hf : Irreducible f := irreducible_cellSchur_connected hη.1.1
  have hprod : cellSchur (interior F) = ∏ Y ∈ A, cellSchur Y := by
    rw [SkewGluing.cellSchur_eq_prod hFI]
    apply Finset.prod_congr rfl
    intro Y hY
    exact (cellSchur_of_isConnectedSkew (isConnectedSkew_component hFI hY)).symm
  have hterm (Y : Diagram) (hY : Y ∈ A) :
      emultiplicity f (cellSchur Y) = if high Y then 1 else 0 := by
    have hYc := isConnectedSkew_component hFI hY
    have hiff : high Y ↔ cellSchur Y = f :=
      pure_cell_high_whole_iff hη hC hC₂ hd hF rfl hY
    by_cases h : high Y
    · rw [ite_eq_left h, hiff.mp h]
      simpa only [pow_one, Nat.cast_one] using emultiplicity_pow_self_of_prime hf.prime 1
    · rw [ite_eq_right h]
      apply emultiplicity_eq_zero.mpr
      intro hdiv
      have hass := hf.associated_of_dvd (irreducible_cellSchur_connected hYc) hdiv
      change Associated (cellSchur η.E) (cellSchur Y) at hass
      rw [cellSchur_eq_corner hη.1.1, cellSchur_eq_corner hYc] at hass
      have he := CornerGluing.cellSchur_eq_of_associated hη.1.1.1 hYc.1 hass
      apply h (hiff.mpr ?_)
      rw [cellSchur_eq_corner hYc, show f = _ from cellSchur_eq_corner hη.1.1]
      exact he.symm
  rw [hprod, Finset.emultiplicity_prod hf.prime] at hmult
  have hcount : (∑ Y ∈ A, emultiplicity f (cellSchur Y)) = ((A.filter high).card : ℕ∞) := by
    rw [show (∑ Y ∈ A, emultiplicity f (cellSchur Y)) =
      (∑ Y ∈ A, if high Y then (1 : ℕ∞) else 0) from Finset.sum_congr rfl hterm,
      Finset.sum_boole]
  exact_mod_cast hcount.symm.trans hmult

private theorem discrete_content_card {C : Diagram} (hC : IsConnectedSkew C)
    (hd : HasDiscreteInterior C) : (contents (interior C)).card = (interior C).card := by
  classical
  have hdisc := (hasDiscreteInterior_iff_singleton_components C).mp hd
  have hsum := CornerGluing.sum_component_spans (CornerGluing.IsSkew.interior hC.1)
  have hones : (∑ Y ∈ edgeComponents (interior C), span Y) =
      (edgeComponents (interior C)).card := by
    calc
      _ = ∑ Y ∈ edgeComponents (interior C), (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro Y hY
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hdisc Y hY)
        simp [span, contents]
      _ = _ := by simp
  exact hsum.symm.trans (hones.trans
    (CornerGluing.MarkedInner.interior_card_eq_component_card hdisc).symm)

private theorem relative_interior_iff {D : Diagram} (hD : IsConnectedSkew D)
    {k : ℤ} (hk₀ : 0 ≤ k) (hk : k < (span D : ℤ)) :
    minContent D + k ∈ contents (interior D) ↔ 2 ≤ hwd D k := by
  rw [hwd_eq_height hD hk₀ hk]
  have hspan := span_eq_of_isConnectedSkew hD
  have hc : minContent D + k ∈ contents D :=
    (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff.mpr ⟨by omega, by omega⟩
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    rw [← he]
    exact height_ge_two_of_interior hx
  · intro h
    obtain ⟨x, hx, he⟩ := exists_interior_of_height hD.1 hc h
    exact Finset.mem_image.mpr ⟨x, hx, he⟩

private theorem source_sample_interior_iff {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C)
    {j z : ℤ} (hj₀ : 0 ≤ j) (hj : j < (span C : ℤ))
    (hz : z = (η.width : ℤ) ∨ z = η.period - 1) :
    minContent (η.compose C) + (j * η.period + z) ∈ contents (interior (η.compose C)) ↔
      minContent C + j ∈ contents (interior C) := by
  have hF := hη.isConnectedSkew_compose hC
  have hw : (η.width : ℤ) < η.period := hη.2.2.1.2
  have hz₀ : 0 ≤ z := by rcases hz with rfl | rfl <;> omega
  have hzq : z < η.period := by rcases hz with rfl | rfl <;> omega
  have hk₀ : 0 ≤ j * η.period + z :=
    add_nonneg (mul_nonneg hj₀ hη.period_pos.le) hz₀
  have hk : j * η.period + z < (span (η.compose C) : ℤ) := by
    rw [MarkedInner.span_compose hC hη]
    have hm := mul_le_mul_of_nonneg_right (show j + 1 ≤ (span C : ℤ) by omega)
      hη.period_pos.le
    nlinarith
  rw [relative_interior_iff hF hk₀ hk, relative_interior_iff hC hj₀ hj]
  have hh := hη.hwd_compose_private hq hC hj₀ hj
  rcases hz with rfl | rfl
  · exact Iff.of_eq (congrArg (fun e : ℤ => 2 ≤ e) hh.1)
  · rw [show j * η.period + (η.period - 1) = j * η.period + η.period - 1 by ring, hh.2]

private theorem component_content_of_offset {D Y : Diagram} (hD : IsConnectedSkew D)
    (hY : Y ∈ edgeComponents (interior D)) {k : ℤ}
    (hk₀ : 0 ≤ k) (hk : k < (span Y : ℤ)) : minContent Y + k ∈ contents Y := by
  have hc := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hY
  have hSpan := span_eq_of_isConnectedSkew hc
  exact (isConnectedSkew_iff_diagonal.mp hc).mem_contents_iff.mpr ⟨by omega, by omega⟩

/-- Equality of finite content images, not merely an equality of total
multiplicities. This places every coarse occupied content at its actual
native high start, with no assumption of packing or grid-cut return. -/
theorem pure_cell_source_high_minima_eq_scaled_contents {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (interior C).Nonempty) :
    let F := η.compose C
    let p := η.period.toNat
    ((edgeComponents (interior F)).filter (fun Y => p ≤ span Y)).image minContent =
      (contents (interior C)).image (fun k => minContent F + (k - minContent C) * η.period) := by
  classical
  let F := η.compose C
  let A := (edgeComponents (interior F)).filter (fun Y => η.period.toNat ≤ span Y)
  let f (k : ℤ) := minContent F + (k - minContent C) * η.period
  let B := contents (interior C)
  have hF := hη.isConnectedSkew_compose hC
  have hpos := hη.period_pos
  have hsubset : A.image minContent ⊆ B.image f := by
    intro k hk
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hYm, hYhi⟩ := Finset.mem_filter.mp hY
    have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hF.1) hYm
    have hco := (pure_cell_high_whole_iff hη hC hC₂ hd hF rfl hYm).mp hYhi
    obtain ⟨j, hj⟩ := central_actual_cell_grid_phase hη hq hC hC₂ hd hne hF rfl hYm hco
    rw [Int.toNat_of_nonneg hpos.le] at hj
    change minContent Y - minContent F = j * η.period at hj
    have hS1 := span_eq_of_isConnectedSkew hYc
    have hS2 := span_eq_of_isConnectedSkew hF
    have hS3 := MarkedInner.span_compose hC hη
    change (span F : ℤ) = maxContent F - minContent F + 1 at hS2
    change (span F : ℤ) = (span C : ℤ) * η.period + η.width at hS3
    have hS4 : (span Y : ℤ) = η.period + η.width := by
      rw [span_eq_of_cellSchur_eq hYc hη.1.1 hco]
      exact hη.1.span_eq
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (minContent_mem hYc.2.1)
    obtain ⟨y, hy, he'⟩ := Finset.mem_image.mp (maxContent_mem hYc.2.1)
    have hleft := (CornerGluing.interior_content_strict hF (component_subset hYm hx)).1
    have hright := (CornerGluing.interior_content_strict hF (component_subset hYm hy)).2
    change minContent F < content x at hleft
    change content y < maxContent F at hright
    rw [he] at hleft
    rw [he'] at hright
    have hj₀ : 0 < j := by
      by_contra! hn
      have hm := mul_nonpos_of_nonpos_of_nonneg hn hpos.le
      linarith only [hleft, hj, hm]
    have hjR : j + 1 < (span C : ℤ) := by
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_right hn hpos.le
      rw [add_mul, one_mul] at hm
      linarith only [hS1, hS2, hS3, hS4, hj, hright, hm]
    have hcell := component_content_of_offset hF hYm (k := (η.width : ℤ)) (by positivity)
      (by rw [hS4]; linarith only [hpos])
    have hmin : minContent Y = minContent F + j * η.period := by linarith only [hj]
    have hcoord : minContent Y + η.width = minContent F + (j * η.period + η.width) := by
      rw [hmin]
      ring
    rw [hcoord] at hcell
    have hcF : minContent F + (j * η.period + η.width) ∈ contents (interior F) := by
      obtain ⟨v, hv, hv'⟩ := Finset.mem_image.mp hcell
      exact Finset.mem_image.mpr ⟨v, component_subset hYm hv, hv'⟩
    have hinside : minContent C + j ∈ B :=
      (source_sample_interior_iff hη hq hC hj₀.le (by omega) (Or.inl rfl)).mp hcF
    have hcoord' : f (minContent C + j) = minContent Y := by
      dsimp [f]
      rw [add_sub_cancel_left]
      exact hmin.symm
    exact Finset.mem_image.mpr ⟨minContent C + j, hinside, hcoord'⟩
  have hinjA : Set.InjOn minContent (↑A : Set Diagram) := by
    intro Y hY V hV he
    have hYm := (Finset.mem_filter.mp hY).1
    have hVm := (Finset.mem_filter.mp hV).1
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hYm))
    obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hVm))
    exact CornerGluing.component_eq_of_content (CornerGluing.IsSkew.interior hF.1)
      hYm hVm hx hy (hx'.trans (he.trans hy'.symm))
  have hinjB : Function.Injective f := by
    intro a b he
    have h : (a - minContent C) * η.period = (b - minContent C) * η.period := by
      exact add_left_cancel he
    have he' := mul_right_cancel₀ hpos.ne' h
    omega
  have hcard : (A.image minContent).card = (B.image f).card := by
    rw [Finset.card_image_of_injOn hinjA, Finset.card_image_of_injective _ hinjB]
    exact (pure_cell_source_high_component_count hη hC hC₂ hd).trans
      (discrete_content_card hC hd).symm
  exact Finset.eq_of_subset_of_card_le hsubset hcard.ge

private theorem pure_cell_source_high_at_coarse_content {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (interior C).Nonempty)
    {j : ℤ} (hj : minContent C + j ∈ contents (interior C)) :
    ∃ Y ∈ edgeComponents (interior (η.compose C)), η.period.toNat ≤ span Y ∧
      minContent Y = minContent (η.compose C) + j * η.period := by
  classical
  let F := η.compose C
  let f (k : ℤ) := minContent F + (k - minContent C) * η.period
  have hm : minContent F + j * η.period ∈ (contents (interior C)).image f := by
    refine Finset.mem_image.mpr ⟨minContent C + j, hj, ?_⟩
    dsimp [f]
    rw [add_sub_cancel_left]
  rw [← pure_cell_source_high_minima_eq_scaled_contents hη hq hC hC₂ hd hne] at hm
  obtain ⟨Y, hY, hmin⟩ := Finset.mem_image.mp hm
  exact ⟨Y, (Finset.mem_filter.mp hY).1, (Finset.mem_filter.mp hY).2, hmin⟩

/-- At either sampled boundary of an original coarse sector, any positive
crossing is precisely the high cell of that sector. If it is absent, no
low positive component can cross. The result includes the true margins. -/
theorem original_pure_cell_source_crossing {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (interior C).Nonempty)
    {j l : ℕ} (hj : j < span C) (hl : l = η.width + 1 ∨ l = η.period.toNat)
    {a b : ℕ} (hPlaced : PlacedPositiveComponent (chartBeta (η.compose C)) a b)
    (ha : a < j * η.period.toNat + l) (hb : j * η.period.toNat + l ≤ b) :
    a = j * η.period.toNat ∧ b = j * η.period.toNat + (η.period.toNat + η.width) := by
  let F := η.compose C
  let p := η.period.toNat
  let z := (l : ℤ) - 1
  have hF := hη.isConnectedSkew_compose hC
  have hp : (p : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hw : η.width < p := by
    have h : (η.width : ℤ) < η.period := hη.2.2.1.2
    omega
  have hz : z = (η.width : ℤ) ∨ z = η.period - 1 := by
    rcases hl with rfl | rfl
    · exact Or.inl (by dsimp [z]; push_cast; omega)
    · exact Or.inr (by dsimp [z]; exact congrArg (· - (1 : ℤ)) hp)
  have hz₀ : 0 ≤ z := by rcases hz with h | h <;> omega
  have hzS : z < ((p + η.width : ℕ) : ℤ) := by
    push_cast
    rcases hz with h | h <;> omega
  obtain ⟨m, E, he, en, hlen, hbefore, hafter, e, hr, hc⟩ := hPlaced
  let T := SkewCoframeRigidity.Coframe.span E
  have hlen' : b = a + T := hlen
  change a < j * p + l at ha
  change j * p + l ≤ b at hb
  have hafter' : HasPhysicalSquareCutBefore F (a + (T + 1)) := by
    change HasPhysicalSquareCutBefore F (b + 1) at hafter
    simpa only [hlen', Nat.add_assoc] using hafter
  obtain ⟨V, hV, _, hVspan, _, hVmin⟩ := central_actual_component_of_full_placement hF E he en
    (show SkewCoframeRigidity.Coframe.span E = T from rfl) hbefore hafter' e hr hc
  change minContent V - minContent F = (a : ℤ) at hVmin
  let u := (j : ℤ) * η.period + z - a
  have hu : u = ((j * p + l : ℕ) : ℤ) - 1 - a := by
    dsimp [u, z]
    push_cast
    rw [hp]
    ring
  have hu₀ : 0 ≤ u := by rw [hu]; omega
  have huT : u < (span V : ℤ) := by rw [hu, hVspan]; omega
  have hv := component_content_of_offset hF hV hu₀ huT
  have hEqV : minContent V + u = minContent F + ((j : ℤ) * η.period + z) := by
    dsimp only [u]
    omega
  rw [hEqV] at hv
  obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp hv
  have hxF : minContent F + ((j : ℤ) * η.period + z) ∈ contents (interior F) :=
    Finset.mem_image.mpr ⟨x, component_subset hV hx, hx'⟩
  have hjI := (source_sample_interior_iff hη hq hC (by positivity : (0 : ℤ) ≤ j)
    (by exact_mod_cast hj) hz).mp hxF
  obtain ⟨Y, hY, hYhigh, hYmin⟩ := pure_cell_source_high_at_coarse_content hη hq hC hC₂ hd hne hjI
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hF.1) hY
  have hco := (pure_cell_high_whole_iff hη hC hC₂ hd hF rfl hY).mp hYhigh
  have hYS := (span_eq_of_cellSchur_eq hYc hη.1.1 hco).trans (source_inner_span_nat hη)
  have hYz : z < (span Y : ℤ) := by rw [hYS]; exact hzS
  have hy := component_content_of_offset hF hY hz₀ hYz
  obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp hy
  have hxy : content x = content y := by rw [hx', hy', hYmin]; ring
  have hVY := CornerGluing.component_eq_of_content (CornerGluing.IsSkew.interior hF.1)
    hV hY hx hy hxy
  subst V
  have hStart : a = j * p := by
    apply Int.ofNat_injective
    change (a : ℤ) = ((j * p : ℕ) : ℤ)
    rw [Nat.cast_mul, hp]
    omega
  have hT : T = p + η.width := hVspan.symm.trans hYS
  exact ⟨hStart, by rw [hlen', hT, hStart]⟩

private theorem source_coarse_rotate {C : Diagram} (hC : IsConnectedSkew C)
    (hd : HasDiscreteInterior C) (hne : (interior C).Nonempty) :
    HasDiscreteInterior (rotate C) ∧ (interior (rotate C)).Nonempty := by
  classical
  constructor
  · refine (hasDiscreteInterior_iff_singleton_components (rotate C)).mpr ?_
    intro Y hY
    obtain ⟨hZ, _, _⟩ := rotate_original_cell_occurrence (isConnectedSkew_rotate hC) hY
    rw [rotate_rotate] at hZ
    have hcard := (hasDiscreteInterior_iff_singleton_components C).mp hd _ hZ
    rwa [card_translate, Chart.card_rotate] at hcard
  · obtain ⟨x, hx⟩ := hne
    have hm : x ∈ (edgeComponents (interior C)).biUnion id := by rwa [biUnion_edgeComponents]
    obtain ⟨Y, hY, _⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨hZ, _, _⟩ := rotate_original_cell_occurrence hC hY
    obtain ⟨z, hz⟩ := component_nonempty hZ
    exact ⟨z, component_subset hZ hz⟩

/-- The source crossing input for `pure_cell_grid_cut_from_original`, in
both reads. Rotating the actual chart gives its own private sample and
the same period and width, rather than assuming identical allocations. -/
theorem original_pure_cell_source_crossing_pair {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (interior C).Nonempty)
    {j l : ℕ} (hj : j < span C) (hl : l = η.width + 1 ∨ l = η.period.toNat)
    (D : Diagram) (hD : D = η.compose C ∨ D = rotate (η.compose C))
    {a b : ℕ} (hPlaced : PlacedPositiveComponent (chartBeta D) a b)
    (ha : a < j * η.period.toNat + l) (hb : j * η.period.toNat + l ≤ b) :
    a = j * η.period.toNat ∧ b = j * η.period.toNat + (η.period.toNat + η.width) := by
  rcases hD with rfl | rfl
  · exact original_pure_cell_source_crossing hη hq hC hC₂ hd hne hj hl hPlaced ha hb
  · obtain ⟨hd', hn'⟩ := source_coarse_rotate hC hd hne
    have hr := MarkedInner.rotate_compose hC.2.1 η
    have hp := MarkedInner.period_rotate η
    have hw := MarkedInner.width_rotate η
    have hc' : 2 ≤ (rotate C).card := by rwa [Chart.card_rotate]
    have hj' : j < span (rotate C) := by rwa [span_rotate]
    have ho : PlacedPositiveComponent (chartBeta (η.rotate.compose (rotate C))) a b := by
      rwa [hr]
    have hh := original_pure_cell_source_crossing (MarkedInner.isLegal_rotate hη)
      (by rwa [hp]) (isConnectedSkew_rotate hC) hc' hd' hn' hj'
      (by rwa [hp, hw]) ho (by rwa [hp]) (by rwa [hp])
    simpa only [hp, hw] using hh

end SkewRestorationClock
