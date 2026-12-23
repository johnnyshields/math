-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/MixedEndpointWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/MixedEndpointWords.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/MixedEndpointWords.lean (dependency closure of the cell admission)
import SkewPeriodComparison.MixedHighQuotients
import SkewPeriodComparison.MixedLongIdentity
import SkewPeriodComparison.ProbeSingleEnd

/-!
# Endpoint words in the mixed zero-join comparison

For `prop:mixed-zero-join-probes`, the actual long pencil identifies the global collars.
For one minimal end, polynomiality of the raw short quotient identifies the overlap.
For two minimal ends, a protected quadratic coefficient of the relative response congruence
identifies both overlaps; this avoids the sum of the two short complementary pencils.
-/

noncomputable section

namespace SkewPeriodComparison.MixedEndpointWords

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization
open SkewRibbonCoarsenings (IsCutSet ribbon)

private theorem long_pencil {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χω χη : Lambda} {ρω ρη : ℚ} (hωCov : WeightedCov ω χω ρω)
    (hηCov : WeightedCov η χη ρη) (hphase : |ρω| < (ω.period : ℚ))
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hV : Plan.IsRibbon V) (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {n t : ℕ} (P : SkewGluing.Profile n) (v : ℤ × ℤ) (hDP : D = translate v P.cells)
    (hS : SeamHigh.SectionsAtLeastThree P) (hdis : CornerGluing.HasDiscreteInterior D)
    (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hκ : cellSchur (CornerGluing.diagramInterior C) = cellSchur V ^ t) :
    ∃ c : ℚ, c ≠ 0 ∧
      pencil (span C - span V) (η.period : ℚ) ρη (cellSchur C) =
        MvPolynomial.C c * cellSchur V ^ (t + 1) := by
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ := ht
    have he := (congrArg CornerGluing.diagramInterior hDP).trans
      (CornerGluing.interior_translate (toCornerProfile P).cells v)
    rw [he, CornerGluing.mem_translate] at hx
    obtain ⟨j, _, _, _⟩ := ((toCornerProfile P).mem_interior_cells _ _).mp hx
    exact Fin.elim0 j
  | succ n =>
    obtain ⟨_, hk, _, _, _, _, _, _, hc, _, hLong⟩ :=
      MixedLongIdentity.long_high_identity_of_actual_source hω hη hωCov hηCov hphase
        hD hC hV.1 hPar hinner P v hDP hS hdis ht
    change cellSchur (CornerGluing.diagramInterior V) * _ =
      MvPolynomial.C _ * cellSchur V * cellSchur (CornerGluing.diagramInterior C) at hLong
    rw [interior_ribbon hV, cellSchur_empty, one_mul, hκ] at hLong
    refine ⟨_, hc, ?_⟩
    rw [pencil_eq_mixedOp _ _ hk, hLong, pow_succ]
    ring

private theorem diagonal_cuts {C : Diagram} {E : BandLattice}
    (P : ProbeOutsideBoard C (E.t + 1))
    (hH : OutsideDeterminant.HeightTwo P.profile) (hG : SectionGrid E P) (i : Fin (E.t + 1)) :
    P.cuts i = sectionCuts (stripCuts P) (E.source i) (E.sink i) := by
  rw [P.cuts_eq]
  change (OutsideDeterminant.innerCuts _ (outsideSource P i) (outsideSink P i)).image
    (fun x => (x - outsideSource P i).toNat) = _
  rw [(hG.positions hH).1, (hG.positions hH).2, ← stripCuts_cast P]
  ext x
  simp only [OutsideDeterminant.innerCuts, sectionCuts, mem_filter, mem_Ioo, mem_image, mem_inter]
  constructor
  · rintro ⟨_, ⟨⟨r, hr, rfl⟩, hl, hu⟩, rfl⟩
    exact ⟨r, ⟨hr, by exact_mod_cast hl, by exact_mod_cast hu⟩, by omega⟩
  · rintro ⟨r, ⟨hr, hl, hu⟩, rfl⟩
    exact ⟨(r : ℤ), ⟨⟨r, hr, rfl⟩, by exact_mod_cast hl, by exact_mod_cast hu⟩, by omega⟩

private theorem mem_last_cut {S : Finset ℕ} {s m x : ℕ} :
    x ∈ lastCuts S s m ↔ s + x ∈ S ∧ 0 < x ∧ x < m := by
  simp only [lastCuts, mem_image, mem_inter, mem_Ioo]
  constructor
  · rintro ⟨z, ⟨hz, hl, hu⟩, he⟩
    have he' : s + x = z := by omega
    exact ⟨by rwa [he'], by omega, by omega⟩
  · rintro ⟨hx, hl, hu⟩
    exact ⟨s + x, ⟨hx, by omega, by omega⟩, by omega⟩

private theorem right_collar (S : Finset ℕ) {s a m k : ℕ} (hk : s + a = k) :
    lastCuts S s (a + m) ∩ Ioo a (a + m) = (lastCuts S k m).image (a + ·) := by
  ext x
  simp only [mem_inter, mem_Ioo, mem_image, mem_last_cut]
  constructor
  · rintro ⟨⟨hx, _, _⟩, hl, hu⟩
    have he : k + (x - a) = s + x := by omega
    exact ⟨x - a, ⟨by rwa [he], by omega, by omega⟩, by omega⟩
  · rintro ⟨x, ⟨hx, hl, hu⟩, rfl⟩
    have he : s + (a + x) = k + x := by omega
    exact ⟨⟨by rwa [he], by omega, by omega⟩, by omega, by omega⟩

private theorem two_end_relative {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {D C V : Diagram} (hV : Plan.IsRibbon V) {m : ℕ+} (hm : (m : ℕ) = span V)
    {a b : ℕ} {d : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hcop : IsCoprime (a : ℤ) (b : ℤ)) (hd : 0 < d)
    (hp : (periodPNat ω hω : ℤ) = a * d) (hq : (periodPNat η hη : ℤ) = b * d)
    (hL : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m)
    {nw ne : ℕ} (Bw : ProbeOutsideBoard D nw) (Be : ProbeOutsideBoard C ne)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hwb : ∀ i j : Fin nw, (j : ℕ) + 1 = i → Bw.entry i j = X 1)
    (heb : ∀ i j : Fin ne, (j : ℕ) + 1 = i → Be.entry i j = cellSchur V)
    (hwl : ∀ i, 1 < Bw.length i) (hel : ∀ i, m < Be.length i)
    {R : Finset ℕ} (hR : IsCutSet (m : ℕ) R)
    (hRV : map (Int.castRingHom ℚ) (ribbon m R) = cellSchur V)
    {jl jr : Fin ne} (hl : (Be.length jl : ℕ) = a + (m : ℕ))
    (hr : (Be.length jr : ℕ) = a + (m : ℕ)) :
    probeMonicRibbon m R ∣ Be.diagonal jl - Be.diagonal jr := by
  let ν := ProbeSingleEnd.signedInnerNormalizer η V R
  have hν0 : ν ≠ 0 := mul_ne_zero ((IsSign.neg_one.pow R.card).ne_zero')
    (SkewRibbonPeriod.fullNormalizer_ne_zero hη V)
  have hν : IsBelow η.period.toNat ν := Subalgebra.mul_mem _
    ((IsSign.neg_one.pow R.card).mem_supported' _) (fullNormalizer_mem_supported hη V)
  have hMono : compositionMap η (probeMonicRibbon m R) = ν * cellSchur ω.E := by
    rw [probeMonicRibbon, hRV, map_mul, compositionMap_cellSchur hη hV.1, hinner]
    simp [ν, ProbeSingleEnd.signedInnerNormalizer, mul_assoc]
  have hΦ : compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur ω.E := by
    rw [compositionMap_cellSchur hη hV.1, hinner]
  have hmatch := probe_outside_response_matching hω hη hL Bw Be hPar hΦ
    (fun i j h => by rw [hwb i j h]) (fun i j h => by rw [heb i j h]) hwl hel
  let I : ℕ+ := ⟨b + 1, Nat.succ_pos b⟩
  let J : ℕ+ := ⟨a + (m : ℕ), by have := m.pos; omega⟩
  let A := ooGamma ω hω I
  let B := ooGamma η hη J
  have matched (j : Fin ne) (hj : (Be.length j : ℕ) = a + (m : ℕ)) :
      ∃ i : Fin nw, (Bw.length i : ℕ) = b + 1 ∧
        cellSchur ω.E ∣ A * compositionMap η (Be.diagonal j) -
          B * compositionMap ω (Bw.diagonal i) := by
    obtain ⟨i, _, hpiv, hres⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr hmatch)
      (show j ∈ (univ : Finset (Fin ne)).val from mem_univ j)
    obtain ⟨z, _, hi, hj'⟩ := probe_section_grid_of_same_pivot hcop hd hb hp hq hL hpiv (hwl i)
    have hz : z = 1 := Nat.eq_of_mul_eq_mul_left ha (by rw [mul_one]; omega)
    rw [hz, mul_one, Nat.add_comm 1 b] at hi
    have hI : Bw.length i = I := PNat.eq hi
    have hJ : Be.length j = J := PNat.eq hj
    rw [hI, hJ] at hres
    exact ⟨i, hi, hres⟩
  obtain ⟨il, hil, hml⟩ := matched jl hl
  obtain ⟨ir, hir, hmr⟩ := matched jr hr
  have hsl : IsCutSet (b + 1) (Bw.cuts il) := hil ▸ Bw.cuts_valid il
  have hsr : IsCutSet (b + 1) (Bw.cuts ir) := hir ▸ Bw.cuts_valid ir
  have hwL : IsWeightedHomogeneous degWeight (Bw.diagonal il) (b + 1) := by
    rw [ProbeOutsideBoard.diagonal, hil]
    exact probe_monic_ribbon_weighted hsl
  have hwR : IsWeightedHomogeneous degWeight (Bw.diagonal ir) (b + 1) := by
    rw [ProbeOutsideBoard.diagonal, hir]
    exact probe_monic_ribbon_weighted hsr
  have hmonic : (Bw.diagonal il).coeff (Finsupp.single I 1) =
      (Bw.diagonal ir).coeff (Finsupp.single I 1) := by
    have hIval : (I : ℕ) = b + 1 := rfl
    simpa only [ProbeOutsideBoard.diagonal, hil, hir, hIval] using
      (probe_monic_ribbon_top I hsl).trans (probe_monic_ribbon_top I hsr).symm
  let L := pv (periodPNat ω hω) ω.width 1
  have low {μ : MarkedInner} (hμ : μ.IsLegal) {i j : ℕ+}
      (hpiv : pv (periodPNat μ hμ) μ.width i = L) :
      ooGamma μ hμ j ∈ supported ℚ {x | x < L} := by
    apply supported_mono _ (ooGamma_spec hμ j).choose_spec.2.2.2
    intro x (hx : (x : ℕ) < μ.period.toNat)
    have h := le_pv (periodPNat μ hμ) μ.width i
    rw [hpiv, periodPNat_coe] at h
    change (x : ℕ) < (L : ℕ)
    exact hx.trans_le ((Nat.le_add_right _ _).trans h)
  have he : probeMonicRibbon m R = X m + (probeMonicRibbon m R - X m) := by ring
  exact (two_minimal_probe_relative_dvd hω hη hcop hd hp hq hL (N := I) rfl hwL hwR hmonic
    he (probe_monic_ribbon_low m hR) hν0 hν hMono (low hω (i := 1) rfl)
    (low hη (i := m) hL.symm) (ooGamma_spec hω I).choose_spec.2.2.1
    (ooGamma_spec hη J).choose_spec.2.2.1 hml hmr).2

/-- The literal endpoint words used by `prop:mixed-zero-join-probes` follow from the actual
mixed charts and section grids. The source section-length condition and the fine corner
power are supplied by `lem:supplied-gap-test`. No lower comparison, short top-normalization,
or compatibility of the two section orders enters. -/
theorem mixed_endpoint_words {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hmω : ω.case.IsMixed) (hmη : η.case.IsMixed)
    {D C V : Diagram} (hV : Plan.IsRibbon V) (hm : 2 ≤ span V)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (hcomp : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      Plan.IsRibbon A)
    {a b K n : ℕ} {d : ℤ} (hb : 2 ≤ b) (hcop : IsCoprime (a : ℤ) (b : ℤ)) (hd : 0 < d)
    (hp : ω.period = a * d) (hq : η.period = b * d)
    (W E : BandLattice) (Bw : ProbeOutsideBoard D (W.t + 1))
    (Be : ProbeOutsideBoard C (E.t + 1)) (hGW : SectionGrid W Bw) (hGE : SectionGrid E Be)
    (hWm : W.m = 1) (hWa : W.a = b) (hEm : E.m = span V) (hEa : E.a = a)
    (hDt : (CornerGluing.diagramInterior D).card = W.t) (hte : E.t = W.t)
    (hWtotal : ∑ i ∈ range (W.t + 1), W.k i = K)
    (hEtotal : ∑ i ∈ range (E.t + 1), E.k i = K)
    (hgE : ∀ i : Fin E.t, Be.entry i.succ i.castSucc = cellSchur V)
    (P : SkewGluing.Profile n) (v : ℤ × ℤ) (hDP : D = translate v P.cells)
    (hS : SeamHigh.SectionsAtLeastThree P)
    (hκ : cellSchur (CornerGluing.diagramInterior C) = cellSchur V ^ E.t) :
    EndWords E (stripCuts Be) := by
  classical
  have hHE := heightTwo_of_board_components Be hcomp
  have hmE : 2 ≤ E.m := hEm.symm ▸ hm
  have ha : 0 < a := hEa ▸ E.m_pos.trans E.spacing
  obtain ⟨sω, tω, hφω⟩ := (dForm_legalNonempty hω hmω).exists_phases
  obtain ⟨sη, tη, hφη⟩ := (dForm_legalNonempty hη hmη).exists_phases
  have hωCov := weightedCov_mixed hω hmω hφω
  have hηCov := weightedCov_mixed hη hmη hφη
  have hphase := MixedLongIdentity.mixed_long_phase_bound hω hmω hφω
  have hηphase := (mixed_covariance_paper hη hmη hφη).1
  have hθ : (0 : ℚ) < ((sη - tη : ℤ) : ℚ) := by exact_mod_cast hηphase.1
  have hθQ : ((sη - tη : ℤ) : ℚ) < (η.period : ℚ) := by exact_mod_cast hηphase.2
  have hp₀ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hq₀ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hclock : b * ω.period.toNat = a * η.period.toNat := by
    have h : (b : ℤ) * (ω.period.toNat : ℤ) = (a : ℤ) * (η.period.toNat : ℤ) := by
      rw [hp₀, hq₀, hp, hq]
      ring
    exact_mod_cast h
  have single (hmin : (E.k 0 = 1 ∧ E.k E.t ≠ 1) ∨ (E.k 0 ≠ 1 ∧ E.k E.t = 1)) :
      EndWords E (stripCuts Be) := by
    obtain ⟨_, T, _, _, _, _, _, _, _, hT, _, _⟩ :=
      MixedHighQuotients.high_quotients_of_section_grid hω hη hωCov hηCov hphase
        Be.connected hV.1 hPar hinner hdis ha hb hclock W Bw hGW hWm hWa hDt hWtotal
    have hshift : E.shift = a * (K - 1) := by rw [shift_eq_of_total E hEtotal, hEa]
    apply ProbeSingleEnd.endWords_of_single_minimal_pencil hV E Be hHE hGE hmE hEm.symm hgE
      hmin hθ hθQ (T := T)
    rw [pencil_eq_mixedOp _ _ (E.m_pos.trans E.component_lt_shift), hshift, hte]
    exact hT
  by_cases hfirst : E.k 0 = 1 <;> by_cases hlast : E.k E.t = 1
  · let k := E.source (E.t + 1)
    have hK : 0 < K := by
      rw [← hEtotal]
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr (by omega), E.k_pos 0⟩
    have hk : 0 < k := by
      change 0 < E.a * ∑ i ∈ range (E.t + 1), E.k i
      rw [hEtotal, hEa]
      exact Nat.mul_pos ha hK
    have hspan : span C = k + E.m := by
      rw [OrdinaryNarrowFinish.source_span_on_grid E Be hHE hGE]
      exact Nat.add_comm _ _
    have hshift : span C - span V = k := by rw [hspan, ← hEm, Nat.add_sub_cancel]
    have hlength (i : Fin (E.t + 1)) : 2 * E.m < (Be.length i : ℕ) := by
      rw [hGE.diagonal]
      have h := Nat.mul_le_mul_left E.a (show 1 ≤ E.k i from E.k_pos i)
      rw [Nat.mul_one] at h
      have := E.spacing
      omega
    have hDpos : (CornerGluing.diagramInterior D).Nonempty := card_pos.mp (hDt.symm ▸ W.t_pos)
    obtain ⟨c, hc, hLong⟩ := long_pencil hω hη hωCov hηCov hphase Bw.connected Be.connected
      hV hPar hinner P v hDP hS hdis hDpos hκ
    rw [hshift] at hLong
    obtain ⟨hcollars, hR, hword⟩ := probe_outer_collars_of_fine_pencil hV Be E.t_pos hmE
      hEm.symm hk hspan hlength hgE hθ hθQ hc hLong
    let S := stripCuts Be
    let R := firstCuts S E.m
    have hcollars' : R = lastCuts S k E.m := hcollars
    have hLF : (Be.length 0 : ℕ) = E.a + E.m := by
      rw [hGE.diagonal, Fin.val_zero, hfirst, Nat.mul_one, Nat.add_comm]
    have hLR : (Be.length (Fin.last E.t) : ℕ) = E.a + E.m := by
      rw [hGE.diagonal, Fin.val_last, hlast, Nat.mul_one, Nat.add_comm]
    have hFirstCut : Be.cuts 0 = firstCuts S (E.a + E.m) := by
      rw [diagonal_cuts Be hHE hGE, Fin.val_zero, E.source_zero,
        (E.first_minimal_positions hfirst).2]
      simp [sectionCuts, firstCuts, S]
    have hLastCut : Be.cuts (Fin.last E.t) = lastCuts S E.shift (E.a + E.m) := by
      rw [diagonal_cuts Be hHE hGE, Fin.val_last, (E.last_minimal_positions hlast).1]
      change sectionCuts S E.shift E.span = _
      rw [E.span_eq]
      rfl
    have houtL : Be.cuts 0 ∩ Ioo 0 E.m = R := by
      rw [hFirstCut]
      ext x
      simp only [R, firstCuts, mem_inter, mem_Ioo]
      constructor
      · rintro ⟨⟨hx, h0, _⟩, _, hm'⟩
        exact ⟨hx, h0, hm'⟩
      · rintro ⟨hx, h0, hm'⟩
        exact ⟨⟨hx, h0, hm'.trans_le (Nat.le_add_left E.m E.a)⟩, h0, hm'⟩
    have houtR : Be.cuts (Fin.last E.t) ∩ Ioo E.a (E.a + E.m) = R.image (E.a + ·) := by
      have he : E.shift + E.a = k := by
        have h := E.span_eq
        change E.m + k = E.shift + (E.a + E.m) at h
        omega
      rw [hLastCut, right_collar S he, ← hcollars']
    have hWband (i : Fin W.t) : Bw.entry i.succ i.castSucc = X 1 := by
      apply Bw.singleton_entry i.succ i.castSucc
      change outsideSink Bw i.castSucc = outsideSource Bw i.succ + 1
      have he := hGW.band i
      rw [hWm, Nat.cast_one] at he
      omega
    have hwb (i j : Fin (W.t + 1)) (h : (j : ℕ) + 1 = i) : Bw.entry i j = X 1 := by
      obtain ⟨_, he⟩ := ProbeOutsideGeometry.lower_entry_eq_of_succ Bw (fun _ => X 1) hWband i j h
      exact he
    have heb (i j : Fin (E.t + 1)) (h : (j : ℕ) + 1 = i) : Be.entry i j = cellSchur V := by
      obtain ⟨_, he⟩ := ProbeOutsideGeometry.lower_entry_eq_of_succ Be (fun _ => cellSchur V)
        hgE i j h
      exact he
    have hwl (i : Fin (W.t + 1)) : 1 < Bw.length i := by
      change 1 < (Bw.length i : ℕ)
      rw [hGW.diagonal, hWm, hWa]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (W.k_pos i))
    let m : ℕ+ := ⟨E.m, E.m_pos⟩
    have hel (i : Fin (E.t + 1)) : m < Be.length i := by
      change E.m < (Be.length i : ℕ)
      have := hlength i
      omega
    have hL : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m := by
      have he := MarkedInner.span_compose hV.1 hη
      rw [span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV.1) hω.1.1 hinner,
        hω.1.span_eq, ← hEm] at he
      apply PNat.eq
      simp only [pv_coe, periodPNat_coe, PNat.one_coe, one_mul]
      apply Nat.cast_injective (R := ℤ)
      push_cast
      rw [hp₀, hq₀]
      exact he
    have hrel := two_end_relative hω hη hV (m := m) hEm ha (by omega) hcop hd
      (hp₀.trans hp) (hq₀.trans hq) hL Bw Be hPar hinner hwb heb hwl hel hR hword
      (hEa ▸ hLF) (hEa ▸ hLR)
    obtain ⟨hLeft, hRight⟩ := literal_end_cuts_of_relative Be E.t_pos heb hV
      (m := m) hEm E.spacing hR hword hLF hLR houtL houtR hrel
    apply endWords_of_matches hHE hGE
    · intro _
      rw [← hFirstCut, ← hLastCut]
      exact hLeft.trans houtR.symm
    · intro _
      rw [← hFirstCut, ← hLastCut]
      exact houtL.trans hRight.symm
  · exact single (Or.inl ⟨hfirst, hlast⟩)
  · exact single (Or.inr ⟨hfirst, hlast⟩)
  · exact ⟨fun h => (hfirst h).elim, fun h => (hlast h).elim⟩

end SkewPeriodComparison.MixedEndpointWords
