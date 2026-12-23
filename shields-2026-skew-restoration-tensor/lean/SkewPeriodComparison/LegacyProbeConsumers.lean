-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/LegacyProbeConsumers.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/LegacyProbeConsumers.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/LegacyProbeConsumers.lean (dependency closure of the cell admission)
import SkewPeriodComparison.MixedAlphaProbes
import SkewPeriodComparison.MixedEndpointWords
import SkewPeriodComparison.UniformPositiveGapProbes
import SkewCornerDescent.Matrix.OriginalHessenbergInventory
import SkewCornerDescent.Matrix.OriginalSelectedOrder

/-!
# The one-cell and uniform beta probe consumers

`prop:older-probe-consumers` uses the gap test on the supplied candidate profile. In the
mixed zero-join branch, the fine section grid, literal endpoint words, and complementary
pencils are derived before constructing the smaller rooted probes.
-/

namespace SkewPeriodComparison.LegacyProbeConsumers

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization

private theorem inherited_span {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {V : Diagram} (hV : IsConnectedSkew V) (hinner : cellSchur (η.compose V) = cellSchur ω.E) :
    (span V : ℤ) * η.period + η.width = ω.period + ω.width := by
  have h := MarkedInner.span_compose hV hη
  rw [span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV) hω.1.1 hinner, hω.1.span_eq] at h
  exact h.symm

private theorem match_section_steps {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {D C V : Diagram} (hV : IsConnectedSkew V)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {a b : ℕ} {d : ℤ} (hb : 0 < b) (hd : 0 < d)
    (hcop : IsCoprime (a : ℤ) (b : ℤ))
    (hp : ω.period = a * d) (hq : η.period = b * d)
    {nw ne : ℕ} (B : ProbeOutsideBoard D nw) (F : ProbeOutsideBoard C ne)
    (hWband : ∀ i j : Fin nw, (j : ℕ) + 1 = i → X 1 ∣ B.entry i j)
    (hFband : ∀ i j : Fin ne, (j : ℕ) + 1 = i → cellSchur V ∣ F.entry i j)
    (hWlen : ∀ i, 1 < B.length i) (hFlen : ∀ i, span V < (F.length i : ℕ)) :
    Multiset.Rel (fun i j => ∃ k : ℕ, 0 < k ∧ (B.length i : ℕ) = 1 + b * k ∧
      (F.length j : ℕ) = span V + a * k) (univ : Finset (Fin nw)).val
      (univ : Finset (Fin ne)).val := by
  let m : ℕ+ := ⟨span V, card_pos.mpr (hV.2.1.image _)⟩
  have hp₀ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hq₀ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hp' : (periodPNat ω hω : ℤ) = a * d := hp₀.trans hp
  have hq' : (periodPNat η hη : ℤ) = b * d := hq₀.trans hq
  have hbase : pv (periodPNat ω hω) ω.width 1 = pv (periodPNat η hη) η.width m := by
    apply PNat.eq
    simp only [pv_coe, periodPNat_coe, PNat.one_coe, one_mul]
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [hp₀, hq₀]
    exact (inherited_span hω hη hV hinner).symm
  have hΦ : compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur ω.E := by
    rw [compositionMap_cellSchur hη hV, hinner]
  have hmatch := probe_outside_response_matching hω hη hbase B F hPar hΦ hWband hFband hWlen
    (fun i => hFlen i)
  exact hmatch.mono fun i _ _ _ h =>
    probe_section_grid_of_same_pivot hcop hd hb hp' hq' hbase h.1 (hWlen i)

/-- Match the candidate's literal ribbon sections with the supplied source grid. The two
orders may differ; the total increment and the candidate's retained entries are fixed. -/
theorem fine_grid {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {D C V : Diagram} (hC : IsConnectedSkew C) (hV : Plan.IsRibbon V)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hcomp : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      Plan.IsRibbon A ∧ cellSchur A = cellSchur V)
    {a b : ℕ} {d : ℤ} (hb : 2 ≤ b) (hma : span V < a) (hd : 0 < d)
    (hcop : IsCoprime (a : ℤ) (b : ℤ))
    (hp : ω.period = a * d) (hq : η.period = b * d)
    (W : BandLattice) (B : ProbeOutsideBoard D (W.t + 1)) (hG : SectionGrid W B)
    (hWa : W.a = b) (hWm : W.m = 1)
    (hCt : (CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).card = W.t) :
    ∃ (E : BandLattice) (F : ProbeOutsideBoard C (E.t + 1)), SectionGrid E F ∧
      E.m = span V ∧ E.a = a ∧ E.t = W.t ∧
      (∑ i ∈ range (E.t + 1), E.k i) = ∑ i ∈ range (W.t + 1), W.k i ∧
      (∀ i : Fin E.t, F.entry i.succ i.castSucc = cellSchur V) := by
  classical
  let t := (CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).card
  have ht : 0 < t := by
    dsimp [t]
    rw [hCt]
    exact W.t_pos
  obtain ⟨F, hFband, hFlen⟩ :=
    ProbeOutsideGeometry.exists_fine_board_of_uniform_ribbons hC hV hcomp ht
  have hm : 0 < span V := card_pos.mpr (hV.1.2.1.image _)
  have hWband (i : Fin W.t) : B.entry i.succ i.castSucc = X 1 := by
    apply B.singleton_entry i.succ i.castSucc
    change outsideSink B i.castSucc = outsideSource B i.succ + 1
    have e := hG.band i
    rw [hWm, Nat.cast_one] at e
    omega
  have hWdvd (i j : Fin (W.t + 1)) (h : (j : ℕ) + 1 = i) : X 1 ∣ B.entry i j := by
    obtain ⟨l, hl⟩ := ProbeOutsideGeometry.lower_entry_eq_of_succ B (fun _ => X 1) hWband i j h
    rw [hl]
  have hWlen (i : Fin (W.t + 1)) : 1 < B.length i := by
    change 1 < (B.length i : ℕ)
    rw [hG.diagonal, hWa, hWm]
    have e := Nat.mul_pos (show 0 < b by omega) (W.k_pos i)
    omega
  have hgrid := match_section_steps hω hη hV.1 hPar hinner (by omega) hd hcop hp hq B F hWdvd
    (fun i j h => by rw [hFband i j h]) hWlen hFlen
  have ha : 0 < a := Nat.zero_lt_of_lt hma
  obtain ⟨_, K, _, _, hKw, hKe⟩ := probe_grid_index_inventory B F ha (by omega) hgrid
  let k (i : Fin (t + 1)) := ((F.length i : ℕ) - span V) / a
  have hk (i : Fin (t + 1)) : 0 < k i ∧ (F.length i : ℕ) = span V + a * k i := by
    obtain ⟨_, -, r, hr, -, he⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr hgrid)
      (show i ∈ (univ : Finset (Fin (t + 1))).val from mem_univ i)
    have h : k i = r := by
      dsimp only [k]
      rw [he, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ ha]
    rw [h]
    exact ⟨hr, he⟩
  let E : BandLattice :=
    { t := t
      a := a
      m := span V
      k i := if hi : i < t + 1 then k ⟨i, hi⟩ else 1
      t_pos := ht
      m_pos := hm
      spacing := hma
      k_pos i := by
        split_ifs
        · exact (hk _).1
        · exact Nat.one_pos }
  have hEk (i : Fin (t + 1)) : E.k i = k i := by
    change (if hi : (i : ℕ) < t + 1 then k ⟨i, hi⟩ else 1) = k i
    rw [dite_eq_left i.isLt]
  have hFsub (i : Fin E.t) : F.entry i.succ i.castSucc = cellSchur V := hFband _ _ rfl
  have hGE : SectionGrid E F := SectionGrid.of_component E F hV.1 rfl (fun i => by
    change (F.length i : ℕ) = span V + a * E.k i
    rw [hEk i]
    exact (hk i).2) hFsub
  have hWk (i : Fin (W.t + 1)) : ((B.length i : ℕ) - 1) / b = W.k i := by
    rw [hG.diagonal, hWm, hWa, Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (by omega : 0 < b)]
  have hTotal : (∑ i ∈ range (E.t + 1), E.k i) = ∑ i ∈ range (W.t + 1), W.k i := calc
    _ = ∑ i : Fin (t + 1), k i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ => hEk i
    _ = K := hKe.symm
    _ = ∑ i : Fin (W.t + 1), W.k i := hKw.trans (sum_congr rfl fun i _ => hWk i)
    _ = _ := Fin.sum_univ_eq_sum_range _ _
  exact ⟨E, F, hGE, rfl, rfl, hCt, hTotal, hFsub⟩

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate in
/-- The geometric part of the buffer in `lem:corner-spacing` before ribbon recognition.
For the actual retained caps, bounds above twice the selected span leave an adjacent
diagonal free of selected cells beyond each collar. -/
theorem selected_component_buffer_of_cap_tops {n : ℕ} (P : CornerGluing.Profile n)
    {V : Diagram} (hV : CornerGluing.IsConnectedSkew V)
    (c : SkewCornerDescent.Matrix.SelectedCoordinate V hV)
    (hB : 0 < originalSelectedCount (hD := hV) P)
    (hFirst : 2 * (c.top : ℤ) <
      originalHessenbergDistance (hD := hV) P 0 0)
    (hLast : 2 * (c.top : ℤ) <
      originalHessenbergDistance (hD := hV) P (Fin.last _) (Fin.last _))
    {A : Diagram} (hA : A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells))
    (hAV : CornerGluing.cellSchur V hV.1 =
      CornerGluing.cellSchur A
        (CornerGluing.isSkew_component P.isConnectedSkew_cells.1.interior hA)) :
    ∀ x ∈ A, (c.top : ℤ) < content x ∧
      content x + 1 < P.xi 0 - (c.top : ℤ) := by
  classical
  obtain ⟨b, hb⟩ := exists_originalSelectedBlock_of_component (hD := hV) P A hA hAV
  let e := originalSelectedEnumeration (hD := hV) P
  let s := originalSelectedCount (hD := hV) P
  have hs : 0 < s := hB
  let iHi : Fin s := ⟨0, hB⟩
  let iLo : Fin s := ⟨s - 1, by omega⟩
  let bHi := e iHi
  let bLo := e iLo
  have hHi : bHi ≤ b := by
    have hi : iHi ≤ e.symm b := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    calc
      bHi ≤ e (e.symm b) := e.monotone hi
      _ = b := e.apply_symm_apply b
  have hLo : b ≤ bLo := by
    have hi : e.symm b ≤ iLo := by
      apply Fin.le_iff_val_le_val.mpr
      have h := (e.symm b).isLt
      change (e.symm b : ℕ) ≤ s - 1
      omega
    exact (e.apply_symm_apply b).symm.trans_le (e.monotone hi)
  have hOrd := (originalSelected_minContent_strictAnti (hD := hV) P).antitone
  have hHi' := hOrd hHi
  have hLo' := hOrd hLo
  change CornerGluing.minContent (interiorBlockCells P b.val.val) ≤
    CornerGluing.minContent (interiorBlockCells P bHi.val.val) at hHi'
  change CornerGluing.minContent (interiorBlockCells P bLo.val.val) ≤
    CornerGluing.minContent (interiorBlockCells P b.val.val) at hLo'
  rw [hb] at hHi' hLo'
  have hMin (d : OriginalSelectedBlocks (hD := hV) P) :
      CornerGluing.minContent (interiorBlockCells P d.val.val) =
        P.zeta (interiorBlockLast P d.val.val).castSucc :=
    interiorBlockCells_minContent P d.val.val (originalBlockSelected_nonempty P d.val d.property)
  rw [originalHessenbergDistance_first P hB] at hFirst
  rw [originalHessenbergDistance_last P hB] at hLast
  change 2 * (c.top : ℤ) < P.xi 0 - P.zeta (interiorBlockLast P bHi.val.val).castSucc at hFirst
  change 2 * (c.top : ℤ) < P.xi bLo.val.val.succ - P.zeta (Fin.last n) at hLast
  have hEnd := c.originalSelected_endpoint_distance P bLo
  rw [← hMin bHi] at hFirst
  rw [← hMin bLo] at hEnd
  rw [P.zeta_last] at hLast
  have hAc := CornerGluing.isConnectedSkew_component P.isConnectedSkew_cells.1.interior hA
  have hSpan : CornerGluing.span A = CornerGluing.span V := by
    rw [← CornerGluing.polynomialSpan_cellSchur hAc, ← CornerGluing.polynomialSpan_cellSchur hV]
    exact congrArg polynomialSpan hAV.symm
  have hSpan' : (CornerGluing.span A : ℤ) = (c.top : ℤ) := by
    exact_mod_cast hSpan.trans c.span_eq.symm
  have hExtent := CornerGluing.span_eq_of_isConnectedSkew hAc
  rw [hSpan'] at hExtent
  intro x hx
  have hxc : CornerGluing.content x ∈ CornerGluing.contents A := mem_image_of_mem _ hx
  have hxl := CornerGluing.minContent_le hxc
  have hxr := CornerGluing.le_maxContent hxc
  change (c.top : ℤ) < CornerGluing.content x ∧
    CornerGluing.content x + 1 < P.xi 0 - (c.top : ℤ)
  omega

/-- The inherited component has the unique maximal-span function in `lem:corner-spacing`.
All components at that span have its function; smaller components are not excluded. -/
theorem maximal_component_function {ω η : MarkedInner} {D C V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C)) :
    ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      span A ≤ span V ∧ (span V ≤ span A → cellSchur A = cellSchur V) := by
  let χ := GluingCore.Chart.mk D (toCornerMark ω).toGluing
  let ψ := GluingCore.Chart.mk C (toCornerMark η).toGluing
  have hωl := hω.2.2.2
  have hηl := hη.2.2.2
  have hχ : χ.IsProperLegal := ⟨hω.1, hω.2.1, hω.2.2.1, (toCornerMark_isLegal hωl).toGluing⟩
  have hψ : ψ.IsProperLegal := ⟨hη.1, hη.2.1, hη.2.2.1, (toCornerMark_isLegal hηl).toGluing⟩
  have compose_eq (μ : MarkedInner) (S : Diagram) :
      (toCornerMark μ).toGluing.compose S = μ.compose S :=
    ((toCornerMark μ).toGluing_compose S).trans (toCornerMark_compose μ S)
  have bridge {S : Diagram} (hc : IsConnectedSkew S) : cellSchur S = GluingCore.cellSchur S :=
    (cellSchur_eq_corner hc).trans (CornerGluing.cellSchur_eq_gluing S hc.1)
  have he : GluingCore.cellSchur χ.parent = GluingCore.cellSchur ψ.parent := by
    change GluingCore.cellSchur ((toCornerMark ω).toGluing.compose D) =
      GluingCore.cellSchur ((toCornerMark η).toGluing.compose C)
    rw [compose_eq, compose_eq]
    exact (bridge (hωl.isConnectedSkew_compose hω.1)).symm.trans
      (hPar.trans (bridge (hηl.isConnectedSkew_compose hη.1)))
  have hc := GluingCore.interior_cellSchur_eq_of_eq
    (hχ.2.2.2.isConnectedSkew_compose hχ.1) (hψ.2.2.2.isConnectedSkew_compose hψ.1) he
  change GluingCore.cellSchur (CornerGluing.diagramInterior χ.parent) =
    GluingCore.cellSchur (CornerGluing.diagramInterior ψ.parent) at hc
  have hV := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hη.1.1) hVmem
  intro A hA
  have hAc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hη.1.1) hA
  have hsame (hlarge : span V ≤ span A) : cellSchur A = cellSchur V := by
    have hAchild := hηl.isConnectedSkew_compose hAc
    have hAχ : GluingCore.IsConnectedSkew (ψ.ω.compose A) := by
      change GluingCore.IsConnectedSkew ((toCornerMark η).toGluing.compose A)
      rw [compose_eq]
      exact hAchild
    have hbig : χ.period ≤ (GluingCore.span (ψ.ω.compose A) : ℤ) := by
      change ω.period ≤ (span ((toCornerMark η).toGluing.compose A) : ℤ)
      rw [compose_eq, MarkedInner.span_compose hAc hηl]
      have hp := inherited_span hωl hηl hV hinner
      have h := mul_le_mul_of_nonneg_right (show (span V : ℤ) ≤ span A by exact_mod_cast hlarge)
        hηl.period_pos.le
      linarith [Int.natCast_nonneg ω.width]
    have hd := (hψ.child_factor hA).2
    rw [← hc] at hd
    obtain ⟨Z, hZ, hAZ⟩ := hχ.highSpan_child hAχ hbig hd
    obtain ⟨z, hz⟩ := card_eq_one.mp (hdis Z hZ)
    change GluingCore.cellSchur ((toCornerMark η).toGluing.compose A) =
      GluingCore.cellSchur ((toCornerMark ω).toGluing.compose Z) at hAZ
    rw [compose_eq, compose_eq, hz] at hAZ
    have hwz := bridge (hωl.isConnectedSkew_compose (isConnectedSkew_singleton z))
    have hAf : cellSchur (η.compose A) = cellSchur ω.E :=
      (bridge hAchild).trans (hAZ.trans (hwz.symm.trans
        (SkewMarkedFactor.cellSchur_compose_single ω z)))
    have hdvd : cellSchur V ∣ cellSchur A := by
      apply dvd_of_image_dvd hηl (irreducible_cellSchur_connected hAc).ne_zero
        (SkewRibbonPeriod.fullNormalizer_ne_zero hηl V)
        (degreeOf_pv_eq_zero_of_low hηl (fullNormalizer_mem_supported hηl V))
      refine ⟨fullNormalizer η A, ?_⟩
      rw [compositionMap_cellSchur hηl hAc, compositionMap_cellSchur hηl hV, hAf, hinner]
      exact (mul_assoc (fullNormalizer η V) (fullNormalizer η A) (cellSchur ω.E)).symm.trans
        (mul_right_comm (fullNormalizer η V) (fullNormalizer η A) (cellSchur ω.E))
    have hAssoc := ((irreducible_cellSchur_connected hV).associated_of_dvd
      (irreducible_cellSchur_connected hAc) hdvd).symm
    rw [cellSchur_eq_corner hAc, cellSchur_eq_corner hV] at hAssoc ⊢
    exact CornerGluing.cellSchur_eq_of_associated hAc.1 hV.1 hAssoc
  refine ⟨?_, hsame⟩
  by_contra! hn
  exact hn.ne (span_eq_of_cellSchur_eq hAc hV (hsame hn.le)).symm

/-- The smaller-probe argument of `prop:older-probe-consumers`. The actual-chart entry in
`CornerSpacingResponses` supplies the beta grid and buffered collars. The gap dichotomy
is computed on the supplied candidate; only rooted-key invariance is used below the
parent area. -/
theorem older_probe_consumers {ω η : MarkedInner} {D C V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hmin : (GluingCore.Chart.mk D (toCornerMark ω).toGluing).IsSourceMinimal
      ((toCornerMark ω).toGluing.compose D))
    (hnl : ¬ GluingCore.LineInner (toCornerMark ω).toGluing)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hdis : CornerGluing.HasDiscreteInterior D) (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {a b : ℕ} {d : ℤ} (hb : 2 ≤ b) (hd : 0 < d) (hcop : IsCoprime (a : ℤ) (b : ℤ))
    (hp : ω.period = a * d) (hq : η.period = b * d)
    (hentry : 2 ≤ span V → ∃ (W : BandLattice) (B : ProbeOutsideBoard D (W.t + 1)),
      SectionGrid W B ∧ W.a = b ∧ W.m = 1 ∧ (CornerGluing.diagramInterior D).card = W.t)
    (huniform : 2 ≤ span V → ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      cellSchur A = cellSchur V)
    (hspace : 2 ≤ span V → ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      span A = span V → ∀ x ∈ A, (span V : ℤ) < content x - minContent C ∧
        content x - minContent C + 1 < (span C : ℤ) - span V)
    (hMixed : 2 ≤ span V → ∀ r, GluingCore.rowOverlap C r = 1 →
      ω.case.IsMixed ∧ η.case.IsMixed)
    (hKeys : ∀ G : Diagram, GluingCore.IsConnectedSkew G → G.card < (ω.compose D).card →
      GluingCore.RootedKeyInvariance (GluingCore.cellSchur G)) : False := by
  have hωl := hω.2.2.2
  have hηl := hη.2.2.2
  have hV := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hη.1.1) hVmem
  by_cases hm : 2 ≤ span V
  · obtain ⟨W, B, hG, hWa, hWm, hDt⟩ := hentry hm
    have hcomp := huniform hm
    have hV₂ : 2 ≤ V.card := hm.trans (show span V ≤ V.card from card_image_le)
    have hma : span V < a := by
      have hw := hωl.2.2.1.2
      rw [hp] at hw
      have he := inherited_span hωl hηl hV hinner
      rw [hp, hq] at he
      exact_mod_cast selected_span_lt hd (by exact_mod_cast hb) (Int.natCast_nonneg η.width)
        hw (Int.natCast_nonneg (span V)) he
    have hclock : b * ω.period.toNat = a * η.period.toNat := by
      have he : (b : ℤ) * (ω.period.toNat : ℤ) = (a : ℤ) * (η.period.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hωl.period_pos.le, Int.toNat_of_nonneg hηl.period_pos.le, hp, hq]
        ring
      exact_mod_cast he
    have cov (μ : MarkedInner) (hμ : μ.IsLegal) :
        ∃ χ : Lambda, ∃ ρ : ℚ, WeightedCov μ χ ρ ∧ |ρ| < (μ.period : ℚ) := by
      by_cases hmix : μ.case.IsMixed
      · obtain ⟨s, t, hφ⟩ := (dForm_legalNonempty hμ hmix).exists_phases
        exact ⟨_, _, weightedCov_mixed hμ hmix hφ,
          MixedLongIdentity.mixed_long_phase_bound hμ hmix hφ⟩
      · exact ⟨_, _, weightedCov_ordinary hμ hmix, MixedLongIdentity.ordinary_long_phase_bound hμ⟩
    obtain ⟨χω, ρω, hωCov, hphase⟩ := cov ω hωl
    obtain ⟨χη, ρη, hηCov, _⟩ := cov η hηl
    obtain ⟨n, P, v, hCP⟩ := CornerGluing.IsConnectedSkew.exists_profile_cells hη.1
    obtain ⟨_, hSections, hVR, hCt, hκ, _, hPos, hZero⟩ := SuppliedGapTest.supplied_gap_test
      hωl hηl hη.1 hωCov hηCov hphase hPar hinner hdis hV hV₂ hVmem hcomp (hspace hm)
      hb hclock W B hG hWa hWm hDt P v hCP
    by_cases hPositive : ∀ j, 0 < P.g j
    · obtain ⟨_, hgap, _, hrows⟩ := hPos hPositive
      exact UniformPositiveGapProbes.uniform_positive_gap_exclusion hω hη hPar hinner hdis hVR
        hVmem hcomp hm hlt hb hma hcop hd hp hq W B hG hWa hWm hDt hCt hκ P v hCP hgap hrows
        hmin hnl hKeys
    · obtain ⟨j, _, hjoin⟩ := hZero hPositive
      obtain ⟨hmω, hmη⟩ := hMixed hm _ hjoin
      have hcomp' (A : Diagram)
          (hA : A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C)) :
          Plan.IsRibbon A ∧ cellSchur A = cellSchur V := by
        have hAc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hη.1.1) hA
        have hs := hcomp A hA
        exact ⟨⟨hAc, (SkewGluing.card_eq_of_cellSchur_eq hV hAc.1 hs).trans
          (hVR.2.trans (span_eq_of_cellSchur_eq hAc hV hs).symm)⟩, hs⟩
      obtain ⟨E, F, hGE, hEm, hEa, hte, hEtotal, hFsub⟩ := fine_grid hωl hηl hη.1 hVR
        hPar hinner hcomp' hb hma hd hcop hp hq W B hG hWa hWm hCt
      let Q : SkewGluing.Profile B.rows :=
        ⟨B.profile.r, B.profile.g, B.profile.r_pos, B.profile.g_lt_castSucc, B.profile.g_lt_succ⟩
      have hDQ : D = translate B.translation Q.cells := B.diagram_eq
      have hκE : cellSchur (CornerGluing.diagramInterior C) = cellSchur V ^ E.t := by
        rw [hte]
        exact hκ
      have hEnd := MixedEndpointWords.mixed_endpoint_words hωl hηl hmω hmη hVR hm
        hPar hinner hdis (fun A hA => (hcomp' A hA).1) hb hcop hd hp hq
        W E B F hG hGE hWm hWa hEm hEa hDt hte rfl hEtotal hFsub Q B.translation hDQ
        hSections hκE
      obtain ⟨sω, tω, hφω⟩ := (dForm_legalNonempty hωl hmω).exists_phases
      obtain ⟨sη, tη, hφη⟩ := (dForm_legalNonempty hηl hmη).exists_phases
      obtain ⟨hFirst, hLast⟩ := hEnd.complements (η.period : ℚ) ((sη - tη : ℤ) : ℚ)
      obtain ⟨J, B₀, -, -, -, -, hJl, hBl, hJC, hBC, -, -, hEq, -, -, -, hle, hlt'⟩ :=
        MixedProbeConsumers.mixed_zero_join_probes hω hη hmω hmη hφω hφη hPar hnd hdis hVR hm
          hcomp' hinner (by omega) hb hcop hclock W E B F hG hGE hWm hWa hEm hEa hDt hCt hte
          rfl hEtotal hFsub hEnd hFirst hLast
      exact MixedProbeConsumers.mixed_zero_join_rooted_exclusion hBl hJl.1 hJl.2.1
        hJC hBC hEq (hle.trans_lt hlt') hlt hmin hnl hKeys
  · have hVcard : V.card = 1 := by
      have hv := card_pos.mpr hV.2.1
      by_contra he
      exact hm (SkewGluing.two_le_span_of_two_le_card hV (by omega))
    obtain ⟨z, hz⟩ := card_eq_one.mp hVcard
    have hEq : cellSchur ω.E = cellSchur η.E := by
      rw [hz, SkewMarkedFactor.cellSchur_compose_single] at hinner
      exact hinner.symm
    exact MixedAlphaProbes.alpha_not_lt hω hη hmin hnl hPar hEq hdis ht hnd hKeys hlt

end SkewPeriodComparison.LegacyProbeConsumers
