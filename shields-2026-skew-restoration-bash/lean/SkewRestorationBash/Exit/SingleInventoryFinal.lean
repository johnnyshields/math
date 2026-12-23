/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleGridCut
import SkewRestorationBash.Exit.SingleHeadGradient
import SkewRestorationBash.Exit.SingleInventory
import SkewRestorationBash.Exit.SingleHeadsCard

/-!
# The current-grid head inventory

For two connected parents with the same whole, at a grid whose preceding bands are admitted, the
greatest current-head span across the two readings and the multiset of wholes of the heads
attaining it are the same.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod.Response Hprod HeadCoeff Bridge MvPolynomial
  SkewCoframeRigidity SkewCofactorIndependence

/-- An interior component of a connected diagram begins strictly after its first content. -/
theorem component_offset_pos {H : Diagram} (hD : IsConnectedSkew H) {Y : Diagram}
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H)) :
    0 < minContent Y - minContent H := by
  have hpl := cells_component_placed hD hY
  obtain ⟨m, E, hc, hn, ht, hq, ht1, e, he1, he2⟩ := hpl
  have h1 := he2 (Fin.last m)
  have h2 := Coframe.colPos_cast (chartBeta H) (e (Fin.last m)).val
  have hE : E.col (Fin.last m) = 0 := hn
  have h3 := (cellProfile H).2.zeta_strictAnti (Fin.castSucc_lt_last (e (Fin.last m)).val)
  have h4 := (cellProfile H).2.zeta_last
  change (Coframe.colPos (profileBetaDiagram (cellProfile H).2) (e (Fin.last m)).val : ℤ) = _ at h1
  change (Coframe.colPos (profileBetaDiagram (cellProfile H).2) (e (Fin.last m)).val : ℤ) =
    (cellProfile H).2.zeta (e (Fin.last m)).val.castSucc - (cellProfile H).2.zeta (Fin.last _) at h2
  have hq1 : 0 < (minContent Y - minContent H).toNat := by omega
  exact Int.lt_toNat.mp hq1

/-- At a grid `j p` with `j p ≤ 0` the parent has no current head. -/
theorem currentHeads_eq_empty_of_nonpos {ω : MarkedInner} {H : Diagram} (hD : IsConnectedSkew H)
    {j : ℕ} (h : (j : ℤ) * ω.period ≤ 0) : currentHeads ω H j = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun Y hY => ?_
  have h1 := mem_currentHeads.mp hY
  have := component_offset_pos hD h1.1
  omega

open PeriodBand BandUnion in
/-- **One end.**  At a grid `j p` where every current head of `D` has span at most `v`, the
derivative in `h_{j p + v}` of the coefficient of `z^{j p}` in the forward coframe of `D` is minus
the sum of the logarithmic derivatives in `h_v` of the wholes of the current heads of span `v`. -/
theorem end_formula {ω : MarkedInner} (hper : 0 < ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {j : ℕ} (hj : 0 < j) (hadm : BandsFeasible ω.period.toNat D j) {N0 : ℕ}
    (hN : (cellProfile D).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hjn : j * ω.period.toNat ≤ N0)
    (v : ℕ+) (hv : ∀ Y ∈ currentHeads ω D j, span Y ≤ (v : ℕ)) (M : ℕ+)
    (hM : (M : ℕ) = j * ω.period.toNat + v) :
    gradK M ((profileForwardCoframe (cellProfile D).2).coeff (j * ω.period.toNat)) =
      -((((currentHeads ω D j).filter fun Y => span Y = (v : ℕ)).val.map cellSchur).map
        fun s => iota (pderiv v s) / iota s).sum := by
  classical
  set p := ω.period.toNat with hpdef
  have hp : 0 < p := by omega
  have hperZ : ω.period = (p : ℤ) := (Int.toNat_of_nonneg hper.le).symm
  have hI : IsSkew (SkewRibbonPeriod.interior D) := CornerGluing.IsSkew.interior hD.1
  have hvpos : 0 < (v : ℕ) := v.pos
  by_cases hex : ∃ Y, Y ∈ currentHeads ω D j
  · obtain ⟨Y, hY⟩ := hex
    have hsingle : currentHeads ω D j = {Y} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hY, fun Y' hY' => currentHeads_subsingleton hI hY' hY⟩
    have hY1 := mem_currentHeads.mp hY
    have hq : minContent Y - minContent D = ((j * p : ℕ) : ℤ) := by
      have := hY1.2
      rw [hperZ] at this
      push_cast
      omega
    by_cases hs : span Y = (v : ℕ)
    · obtain ⟨v', s, hv', hsY, hg, -⟩ := current_head_gradient hp hD hj hadm hY1.1 hq hN
      have hvv : v' = v := PNat.coe_injective (hv'.trans hs)
      subst hvv
      have hfil : (currentHeads ω D j).filter (fun Y => span Y = (v' : ℕ)) = {Y} := by
        rw [hsingle]; simp [hs]
      rw [hfil]
      simp only [Finset.singleton_val, Multiset.map_singleton, Multiset.sum_singleton]
      rw [← hsY]
      exact hg M (by omega)
    · have hlt : span Y < (v : ℕ) := lt_of_le_of_ne (hv Y hY) hs
      obtain ⟨v', s, hv', hsY, -, hg⟩ := current_head_gradient hp hD hj hadm hY1.1 hq hN
      have hfil : (currentHeads ω D j).filter (fun Y => span Y = (v : ℕ)) = ∅ := by
        rw [hsingle]; simp [hs]
      rw [hfil]
      simp only [Finset.empty_val, Multiset.map_zero, Multiset.sum_zero, neg_zero]
      exact hg M (by omega)
  · push Not at hex
    have hfil : (currentHeads ω D j).filter (fun Y => span Y = (v : ℕ)) = ∅ := by
      ext Y; simp [hex Y]
    rw [hfil]
    simp only [Finset.empty_val, Multiset.map_zero, Multiset.sum_zero, neg_zero]
    refine no_head_gradient hp hD hj hadm hN hjn (fun Y hY heq => hex Y ?_) M (by omega)
    exact mem_currentHeads.mpr ⟨hY, by rw [hperZ]; push_cast at heq ⊢; exact heq⟩

open Classical in
theorem bothEnds_eq_of_empty {ω : MarkedInner} {F H : Diagram} {j : ℕ}
    (h1 : currentHeads ω F j = ∅) (h2 : currentHeads ω.rotate (rotate F) j = ∅)
    (h3 : currentHeads ω H j = ∅) (h4 : currentHeads ω.rotate (rotate H) j = ∅) :
    bothEndsSpan ω F j = bothEndsSpan ω H j ∧ bothEndsWholes ω F j = bothEndsWholes ω H j := by
  simp [bothEndsSpan, greatestHeadSpan, bothEndsWholes, h1, h2, h3, h4]

/-- Past the top label no component begins. -/
theorem currentHeads_eq_empty_of_gt {ω : MarkedInner} (hper : 0 < ω.period) {D : Diagram}
    (hD : IsConnectedSkew D) {j N0 : ℕ} (hN : (cellProfile D).2.xi 0 = ((N0 + 1 : ℕ) : ℤ))
    (hjn : N0 < j * ω.period.toNat) : currentHeads ω D j = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun Y hY => ?_
  have h1 := mem_currentHeads.mp hY
  have hperZ : ω.period = ((ω.period.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hper.le).symm
  have hpl := cells_component_placed hD h1.1
  have hq : minContent Y - minContent D = ((j * ω.period.toNat : ℕ) : ℤ) := by
    have := h1.2
    rw [hperZ] at this
    push_cast
    omega
  rw [hq, Int.toNat_natCast] at hpl
  have hDn : IsNorm (profileBetaDiagram (cellProfile D).2) := (cellProfile D).2.zeta_last
  have := placed_lt (profileBetaDiagram (cellProfile D).2) hDn _ _ hpl (N0 : ℤ) (fun i => by
    have := (cellProfile D).2.xi_strictAnti (Fin.succ_pos i)
    change (cellProfile D).2.xi i.succ ≤ _
    omega)
  omega

theorem head_whole_facts {Y : Diagram} (hY : IsConnectedSkew Y) (v : ℕ+) (hv : (v : ℕ) = span Y) :
    Irreducible (cellSchur Y) ∧ 1 ≤ (cellSchur Y).degreeOf v ∧ pderiv v (cellSchur Y) ≠ 0 ∧
      (pderiv v (cellSchur Y)).degreeOf v = 0 := by
  rw [cellSchur_of_isConnectedSkew hY]
  have hN : ((v : ℕ) : ℤ) = (cellProfile Y).2.xi 0 := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hY]; exact_mod_cast hv
  obtain ⟨h1, h2, h3⟩ := profile_schur_hder (cellProfile Y).2 v hN
  refine ⟨?_, h1, h2, h3⟩
  rw [← profileBetaDiagram_schur']
  exact BetaDiagram.schur_irreducible _ (Bridge.profileBetaDiagram_connected _)

theorem head_whole_assoc {Y Y' : Diagram} (hY : IsConnectedSkew Y) (hY' : IsConnectedSkew Y')
    (h : Associated (cellSchur Y) (cellSchur Y')) : cellSchur Y = cellSchur Y' := by
  rw [cellSchur_of_isConnectedSkew hY, cellSchur_of_isConnectedSkew hY'] at h ⊢
  rw [← profileBetaDiagram_schur' (cellProfile Y).2, ← profileBetaDiagram_schur' (cellProfile Y').2]
    at h ⊢
  exact InvCore.connected_schur_eq_of_associated _ _ (Bridge.profileBetaDiagram_connected _)
    (Bridge.profileBetaDiagram_connected _) h

theorem mem_head_wholes {ω : MarkedInner} {D : Diagram} (hD : IsConnectedSkew D) {j v : ℕ}
    {s : Lambda}
    (hs : s ∈ ((currentHeads ω D j).filter fun Y => span Y = v).val.map cellSchur) :
    ∃ Y, IsConnectedSkew Y ∧ span Y = v ∧ s = cellSchur Y := by
  classical
  obtain ⟨Y, hY, rfl⟩ := Multiset.mem_map.mp hs
  have hY' := Finset.mem_filter.mp hY
  exact ⟨Y, isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1)
    (mem_currentHeads.mp hY'.1).1, hY'.2, rfl⟩

open Classical in
theorem wholes_ne_zero_of_span_eq {ω : MarkedInner} {D : Diagram} {j v : ℕ} (hv : 0 < v)
    (hspan : bothEndsSpan ω D j = v) :
    (((currentHeads ω D j).filter fun Y => span Y = v).val +
      ((currentHeads ω.rotate (rotate D) j).filter fun Y => span Y = v).val) ≠ 0 := by
  have hcase : greatestHeadSpan ω D j = v ∨ greatestHeadSpan ω.rotate (rotate D) j = v := by
    unfold bothEndsSpan at hspan
    omega
  have key : ∀ (ω' : MarkedInner) (D' : Diagram), greatestHeadSpan ω' D' j = v →
      ((currentHeads ω' D' j).filter fun Y => span Y = v).val ≠ 0 := by
    intro ω' D' h
    have hne : (currentHeads ω' D' j).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      unfold greatestHeadSpan at h
      rw [hne] at h
      simp at h
      omega
    obtain ⟨Y, hY, hYs⟩ := Finset.exists_mem_eq_sup _ hne span
    intro h0
    have : Y ∈ (currentHeads ω' D' j).filter fun Y => span Y = v :=
      Finset.mem_filter.mpr ⟨hY, by unfold greatestHeadSpan at h; omega⟩
    have h1 : Y ∈ ((currentHeads ω' D' j).filter fun Y => span Y = v).val := this
    rw [h0] at h1
    simp at h1
  intro h0
  rcases hcase with h | h
  · exact key ω D h (by
      have := add_eq_zero.mp h0
      exact this.1)
  · exact key ω.rotate (rotate D) h (by
      have := add_eq_zero.mp h0
      exact this.2)

/-- The preceding bands of both parents, in both directed readings, are weakly feasible. -/
def Feasible (ω : MarkedInner) (j : ℕ) (F H : Diagram) : Prop :=
  BandsFeasible ω.period.toNat F j ∧ BandsFeasible ω.period.toNat H j ∧
    BandsFeasible ω.period.toNat (rotate F) j ∧ BandsFeasible ω.period.toNat (rotate H) j

theorem Admitted.feasible {ω : MarkedInner} {j : ℕ} {F H : Diagram} (h : Admitted ω j F H) :
    Feasible ω j F H :=
  ⟨h.1.feasible, h.2.1.feasible, h.2.2.1.feasible, h.2.2.2.feasible⟩

/-- **The current-grid head inventory from weakly feasible bands.**  The proof uses admission only
through the balance and the nonnegative height of every preceding block, which build the context
profile. -/
theorem currentHeadInventory_of_feasible (ω : MarkedInner) (j : ℕ) {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hAdm : Feasible ω j F H) :
    bothEndsSpan ω F j = bothEndsSpan ω H j ∧ bothEndsWholes ω F j = bothEndsWholes ω H j := by
  classical
  have hFr : IsConnectedSkew (rotate F) := isConnectedSkew_rotate hF
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  by_cases hpos : 0 < ω.period ∧ 0 < j
  swap
  · have hle : (j : ℤ) * ω.period ≤ 0 := by
      by_cases h1 : 0 < ω.period
      · have : j = 0 := by omega
        subst this; simp
      · have : ω.period ≤ 0 := by omega
        nlinarith [(Nat.cast_nonneg j : (0 : ℤ) ≤ j)]
    exact bothEnds_eq_of_empty (currentHeads_eq_empty_of_nonpos hF hle)
      (currentHeads_eq_empty_of_nonpos hFr (by rw [MarkedInner.period_rotate]; exact hle))
      (currentHeads_eq_empty_of_nonpos hH hle)
      (currentHeads_eq_empty_of_nonpos hHr (by rw [MarkedInner.period_rotate]; exact hle))
  obtain ⟨hper, hj⟩ := hpos
  have hspH := SkewRibbonPeriod.span_eq_xi_zero hH
  have hspF := SkewRibbonPeriod.span_eq_xi_zero hF
  have hspHr := SkewRibbonPeriod.span_eq_xi_zero hHr
  have hspFr := SkewRibbonPeriod.span_eq_xi_zero hFr
  have hsp : span F = span H := span_eq_of_cellSchur_eq hF hH hS
  have hpH : 0 < span H := by have := SkewGluing.span_pos hH; omega
  have hNH : (cellProfile H).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← hspH]; omega
  have hNF : (cellProfile F).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← hspF, hsp]; omega
  have hNHr : (cellProfile (rotate H)).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← hspHr, span_rotate]; omega
  have hNFr : (cellProfile (rotate F)).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← hspFr, span_rotate, hsp]; omega
  by_cases hjn : j * ω.period.toNat ≤ span H - 1
  swap
  · have hgt : span H - 1 < j * ω.period.toNat := by omega
    exact bothEnds_eq_of_empty (currentHeads_eq_empty_of_gt hper hF hNF hgt)
      (currentHeads_eq_empty_of_gt (ω := ω.rotate) (by rw [MarkedInner.period_rotate]; exact hper)
        hFr hNFr (by rw [MarkedInner.period_rotate]; exact hgt))
      (currentHeads_eq_empty_of_gt hper hH hNH hgt)
      (currentHeads_eq_empty_of_gt (ω := ω.rotate) (by rw [MarkedInner.period_rotate]; exact hper)
        hHr hNHr (by rw [MarkedInner.period_rotate]; exact hgt))
  have hp : 0 < ω.period.toNat := by omega
  have hperZ : ω.period = ((ω.period.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hper.le).symm
  have hperR : 0 < ω.rotate.period := by rw [MarkedInner.period_rotate]; exact hper
  have hspan1 : ∀ (ω' : MarkedInner) (D : Diagram), IsConnectedSkew D →
      ∀ Y ∈ currentHeads ω' D j, 1 ≤ span Y := by
    intro ω' D hD Y hY
    have := SkewGluing.span_pos (isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1)
      (mem_currentHeads.mp hY).1)
    omega
  obtain ⟨v, hvdef⟩ : ∃ v, v = max (bothEndsSpan ω F j) (bothEndsSpan ω H j) := ⟨_, rfl⟩
  have hFv : ∀ Y ∈ currentHeads ω F j, span Y ≤ v := fun Y hY => by
    have := span_le_greatestHeadSpan hY; unfold bothEndsSpan at hvdef; omega
  have hFrv : ∀ Y ∈ currentHeads ω.rotate (rotate F) j, span Y ≤ v := fun Y hY => by
    have := span_le_greatestHeadSpan hY; unfold bothEndsSpan at hvdef; omega
  have hHv : ∀ Y ∈ currentHeads ω H j, span Y ≤ v := fun Y hY => by
    have := span_le_greatestHeadSpan hY; unfold bothEndsSpan at hvdef; omega
  have hHrv : ∀ Y ∈ currentHeads ω.rotate (rotate H) j, span Y ≤ v := fun Y hY => by
    have := span_le_greatestHeadSpan hY; unfold bothEndsSpan at hvdef; omega
  by_cases hv0 : v = 0
  · have e1 : currentHeads ω F j = ∅ := Finset.eq_empty_of_forall_notMem fun Y hY => by
      have := hspan1 ω F hF Y hY; have := hFv Y hY; omega
    have e2 : currentHeads ω.rotate (rotate F) j = ∅ := Finset.eq_empty_of_forall_notMem fun Y hY => by
      have := hspan1 _ _ hFr Y hY; have := hFrv Y hY; omega
    have e3 : currentHeads ω H j = ∅ := Finset.eq_empty_of_forall_notMem fun Y hY => by
      have := hspan1 ω H hH Y hY; have := hHv Y hY; omega
    have e4 : currentHeads ω.rotate (rotate H) j = ∅ := Finset.eq_empty_of_forall_notMem fun Y hY => by
      have := hspan1 _ _ hHr Y hY; have := hHrv Y hY; omega
    exact bothEnds_eq_of_empty e1 e2 e3 e4
  have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
  let vv : ℕ+ := ⟨v, hvpos⟩
  let M : ℕ+ := ⟨j * ω.period.toNat + v, by have := Nat.mul_pos hj hp; omega⟩
  have hM : (M : ℕ) = j * ω.period.toNat + vv := rfl
  have endF := end_formula hper hF hj hAdm.1 hNF hjn vv hFv M hM
  have endH := end_formula hper hH hj hAdm.2.1 hNH hjn vv hHv M hM
  have endFr := end_formula (ω := ω.rotate) hperR hFr hj hAdm.2.2.1 hNFr
    (by rw [MarkedInner.period_rotate]; exact hjn) vv hFrv M
    (by rw [MarkedInner.period_rotate]; exact hM)
  have endHr := end_formula (ω := ω.rotate) hperR hHr hj hAdm.2.2.2 hNHr
    (by rw [MarkedInner.period_rotate]; exact hjn) vv hHrv M
    (by rw [MarkedInner.period_rotate]; exact hM)
  rw [MarkedInner.period_rotate] at endFr endHr
  let f : Lambda → LamK := fun s => iota (pderiv vv s) / iota s
  let sel : MarkedInner → Diagram → Multiset Lambda := fun ω' D =>
    ((currentHeads ω' D j).filter fun Y => span Y = (vv : ℕ)).val.map cellSchur
  have hA_top : (((span H : ℕ) : ℤ)) = (cellProfile H).2.xi 0 := hspH
  have hB_top : (((span H : ℕ) : ℤ)) = (cellProfile F).2.xi 0 := by rw [← hsp]; exact hspF
  have hschur : (cellProfile H).2.schur = (cellProfile F).2.schur := by
    rw [← cellSchur_of_isConnectedSkew hH, ← cellSchur_of_isConnectedSkew hF, hS]
  have hjp : 0 < j * ω.period.toNat := Nat.mul_pos hj hp
  have hmidH : ∀ a, 0 < a → a < j * ω.period.toNat →
      InVars (rawsBelow (j * ω.period.toNat)) ((profileForwardCoframe (cellProfile H).2).coeff a) ∧
        InVars (rawsBelow (j * ω.period.toNat))
          ((profileReflectedCoframe (cellProfile H).2).coeff a) ∧
        InVars (rawsBelow (j * ω.period.toNat)) ((profileForwardCoframe (cellProfile F).2).coeff a) ∧
        InVars (rawsBelow (j * ω.period.toNat))
          ((profileReflectedCoframe (cellProfile F).2).coeff a) := by
    intro a _ ha
    rw [reflected_coframe_eq_rotate hH, reflected_coframe_eq_rotate hF]
    exact ⟨lower_coeff_inVars hp hH hj hAdm.2.1 hNH hjn a ha,
      lower_coeff_inVars (p := ω.period.toNat) hp hHr hj hAdm.2.2.2 hNHr hjn a ha,
      lower_coeff_inVars hp hF hj hAdm.1 hNF hjn a ha,
      lower_coeff_inVars (p := ω.period.toNat) hp hFr hj hAdm.2.2.1 hNFr hjn a ha⟩
  have hfacts : ∀ s ∈ (sel ω H + sel ω.rotate (rotate H)) + (sel ω F + sel ω.rotate (rotate F)),
      ∃ Y, IsConnectedSkew Y ∧ span Y = (vv : ℕ) ∧ s = cellSchur Y := by
    intro s hs
    rcases Multiset.mem_add.mp hs with h | h
    · rcases Multiset.mem_add.mp h with h | h
      · exact mem_head_wholes hH h
      · exact mem_head_wholes hHr h
    · rcases Multiset.mem_add.mp h with h | h
      · exact mem_head_wholes hF h
      · exact mem_head_wholes hFr h
  have hMsEq : sel ω H + sel ω.rotate (rotate H) = sel ω F + sel ω.rotate (rotate F) := by
    refine inventory_assembly (cellProfile H).2 (cellProfile F).2 ⟨span H, hpH⟩ hA_top hB_top
      hschur hjp (by simp only [PNat.mk_coe]; omega) hmidH M vv (by simp [hM]) _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨Y, hYc, hYs, rfl⟩ := hfacts s hs
      exact (head_whole_facts hYc vv hYs.symm).1
    · intro s hs
      obtain ⟨Y, hYc, hYs, rfl⟩ := hfacts s hs
      exact (head_whole_facts hYc vv hYs.symm).2.1
    · intro s hs
      obtain ⟨Y, hYc, hYs, rfl⟩ := hfacts s hs
      exact (head_whole_facts hYc vv hYs.symm).2.2
    · intro s hs t ht hst
      obtain ⟨Y, hYc, hYs, rfl⟩ := hfacts s hs
      obtain ⟨Y', hYc', hYs', rfl⟩ := hfacts t ht
      exact head_whole_assoc hYc hYc' hst
    · rw [map_add, endH, reflected_coframe_eq_rotate hH, endHr]
      simp only [sel, f, Multiset.map_add, Multiset.sum_add]
      ring
    · rw [map_add, endF, reflected_coframe_eq_rotate hF, endFr]
      simp only [sel, f, Multiset.map_add, Multiset.sum_add]
      ring
  have hselF : sel ω F + sel ω.rotate (rotate F) =
      ((((currentHeads ω F j).filter fun Y => span Y = v).val) +
        (((currentHeads ω.rotate (rotate F) j).filter fun Y => span Y = v).val)).map cellSchur := by
    simp only [sel, Multiset.map_add]; rfl
  have hselH : sel ω H + sel ω.rotate (rotate H) =
      ((((currentHeads ω H j).filter fun Y => span Y = v).val) +
        (((currentHeads ω.rotate (rotate H) j).filter fun Y => span Y = v).val)).map cellSchur := by
    simp only [sel, Multiset.map_add]; rfl
  have hFeq : bothEndsSpan ω F j = v := by
    by_contra hne
    have hlt : bothEndsSpan ω F j < v := lt_of_le_of_ne (by omega) hne
    have hHeq : bothEndsSpan ω H j = v := by omega
    have hz : sel ω F + sel ω.rotate (rotate F) = 0 := by
      have e1 : (currentHeads ω F j).filter (fun Y => span Y = v) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun Y hY hs => by
          have := span_le_greatestHeadSpan hY; unfold bothEndsSpan at hlt; omega
      have e2 : (currentHeads ω.rotate (rotate F) j).filter (fun Y => span Y = v) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun Y hY hs => by
          have := span_le_greatestHeadSpan hY; unfold bothEndsSpan at hlt; omega
      rw [hselF, e1, e2]; simp
    rw [← hMsEq, hselH] at hz
    exact wholes_ne_zero_of_span_eq hvpos hHeq (Multiset.map_eq_zero.mp hz)
  have hHeq : bothEndsSpan ω H j = v := by
    by_contra hne
    have hlt : bothEndsSpan ω H j < v := lt_of_le_of_ne (by omega) hne
    have hz : sel ω H + sel ω.rotate (rotate H) = 0 := by
      have e1 : (currentHeads ω H j).filter (fun Y => span Y = v) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun Y hY hs => by
          have := span_le_greatestHeadSpan hY; unfold bothEndsSpan at hlt; omega
      have e2 : (currentHeads ω.rotate (rotate H) j).filter (fun Y => span Y = v) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun Y hY hs => by
          have := span_le_greatestHeadSpan hY; unfold bothEndsSpan at hlt; omega
      rw [hselH, e1, e2]; simp
    rw [hMsEq, hselF] at hz
    exact wholes_ne_zero_of_span_eq hvpos hFeq (Multiset.map_eq_zero.mp hz)
  refine ⟨hFeq.trans hHeq.symm, ?_⟩
  unfold bothEndsWholes
  rw [hFeq, hHeq, ← hselF, ← hselH]
  exact hMsEq.symm

/-- **The current-grid head inventory** (`hi:head-inventory`, current-grid assertion). -/
theorem currentHeadInventory (ω : MarkedInner) (j : ℕ) : CurrentHeadInventory' ω j :=
  fun _ _ hF hH hS hAdm => currentHeadInventory_of_feasible ω j hF hH hS hAdm.feasible

end SkewRestorationBash
