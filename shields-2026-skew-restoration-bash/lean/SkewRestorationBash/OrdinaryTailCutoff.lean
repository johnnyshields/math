/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryCapLabels
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Algebra.Hom.Rat
import SkewCoframeRigidity.UnitRestoration.StrictBlock.HeadField

/-!
# Exact ordinary tail orders and the reconstructed zero choice

For `subsec:asymmetric-bit-allocations-e11` and `rs:balanced-calibration`, the two actual
first orders turn the inclusive quadratic vanishing into a strict support inequality.
The internal contact case yields a true pinch. The two extreme deletions are recognized
by the actual flags rather than by assigning a first order to a zero slope.
-/

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewRibbonPeriod.Response (flagI flagC mem_flagI mem_flagC)
open SkewCoframeRigidity.Coframe (colPos rowPos colPos_pos rowPos_sub_colPos coframe
  coframe_coeff_zero colPos_strictAnti rowPos_strictAnti CohField cohLetters lowerField
  letter_mem_lowerField)
open SkewCoframeRigidity.FixedCap (letterDeriv letterDeriv_mul letterDeriv_apply_letter
  letterDeriv_eq_zero_of_mem letterField)

/-- A nonzero coefficient and vanishing below it identify the true first order. -/
theorem tail_order_eq_of_first_coeff {K : Type*} [Semiring K] {d : Polynomial K} {c : ℕ}
    (hprev : ∀ n < c, d.coeff n = 0) (hc : d.coeff c ≠ 0) : d.natTrailingDegree = c := by
  have hd : d ≠ 0 := fun hz => hc (by simp [hz])
  exact le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hc)
    (Polynomial.le_natTrailingDegree hd hprev)

/-- The coefficient at the sum of the first orders cannot cancel. Vanishing of the whole
quadratic product through `w` therefore forces the strict order inequality. -/
theorem tail_order_sum_gt_of_inclusive_zero {K : Type*} [Field K] {dl dh : Polynomial K}
    {w : ℕ} (hl : dl ≠ 0) (hh : dh ≠ 0)
    (hz : ∀ n ≤ w, (dl * dh).coeff n = 0) : w < dl.natTrailingDegree + dh.natTrailingDegree := by
  by_contra! hn
  have hc := hz _ hn
  rw [Polynomial.coeff_mul_natTrailingDegree_add_natTrailingDegree] at hc
  exact (mul_ne_zero (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hl)
    (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hh)) hc

/-- At an internal zero-charge cut the reconstructed zero lists cannot be the full flags
of any connected diagram of the original span. -/
theorem ordinary_zero_not_spanning_of_cut {U : Diagram} {s t k : ℤ}
    (hk : 0 ≤ k) (hw : k < span U)
    (hz : SkewRibbonPeriod.height ((ordinaryFullRows U).erase s)
      ((ordinaryFullCols U).erase t) k = 0) : ¬ OrdinaryZeroSpans U s t := by
  rintro ⟨Z, hZ, hspan, hr, hc⟩
  have hp := ordinary_flag_height_pos hZ hk (by rwa [hspan])
  rw [hr, hc, hz] at hp
  omega

/-- A deleted true terminal row or initial column prevents spanning independently of any
slope observation. This keeps a zero slope out of the first-order argument. -/
theorem ordinary_zero_not_spanning_of_extreme {U : Diagram} {s t : ℤ}
    (he : s = (span U : ℤ) ∨ t = 0) : ¬ OrdinaryZeroSpans U s t := by
  rintro ⟨Z, _, hspan, hr, hc⟩
  rcases he with rfl | rfl
  · have hm : (span Z : ℤ) ∈ ordinaryFullRows Z := Finset.mem_insert_self _ _
    rw [hr, hspan] at hm
    exact (Finset.mem_erase.mp hm).1 rfl
  · have hm : (0 : ℤ) ∈ ordinaryFullCols Z := Finset.mem_insert_self _ _
    rw [hc] at hm
    exact (Finset.mem_erase.mp hm).1 rfl

/-- For internal contacts, the exact first orders read the two last cuts. Their strict
inequality produces the actual pinch at the right-reading least height-one position. -/
theorem ordinary_pinch_of_exact_tail_orders {K : Type*} [Field K] {U : Diagram}
    (_hU : IsConnectedSkew U) {s t kLeft kRight : ℤ}
    (hs : s ∈ flagI U) (ht : t ∈ flagC U)
    (hleft : kLeft < s) (hright : t ≤ kRight) (hkw : kRight < span U)
    (hh : SkewRibbonPeriod.height (ordinaryFullRows U) (ordinaryFullCols U) kRight = 1)
    {dl dh : Polynomial K} (hl : dl ≠ 0) (hr : dh ≠ 0)
    (hol : (dl.natTrailingDegree : ℤ) = kLeft + 1)
    (hor : (dh.natTrailingDegree : ℤ) = (span U : ℤ) - kRight)
    (hz : ∀ n ≤ span U, (dl * dh).coeff n = 0) :
    t ≤ kRight ∧ kRight < s ∧ ¬ OrdinaryZeroSpans U s t := by
  have hsum := tail_order_sum_gt_of_inclusive_zero hl hr hz
  have hks : kRight < s := by omega
  have hk₀ := (mem_flagC.mp ht).1
  have hs' : s ∈ ordinaryFullRows U := Finset.mem_insert_of_mem hs
  have ht' : t ∈ ordinaryFullCols U := Finset.mem_insert_of_mem ht
  have hcut : SkewRibbonPeriod.height ((ordinaryFullRows U).erase s)
      ((ordinaryFullCols U).erase t) kRight = 0 := by
    rw [ordinary_deleted_height hs' ht', hh, ite_eq_right (not_le_of_gt hks), ite_eq_left hright]
    norm_num
  exact ⟨hright, hks, ordinary_zero_not_spanning_of_cut (by omega) hkw hcut⟩

private theorem tail_lower_letter_fixed {w : ℕ} (hw : 0 < w)
    (x : markedCapLowerField w) :
    letterDeriv w (physicalEmbed (algebraMap (markedCapLowerField w) PhysicalCoframeField x)) =
      0 := by
  let L := lowerField w
  let f := physicalEmbed.toRatAlgHom
  have hsub : markedCapLowerField w ≤ L.comap f := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j, hj, rfl⟩
    change physicalEmbed (physicalCoframeLetters j) ∈ L
    rw [physicalEmbed_letter, SkewCoframeRigidity.UnitCase.normLetters]
    exact L.div_mem (letter_mem_lowerField hj) (letter_mem_lowerField hw)
  apply letterDeriv_eq_zero_of_mem
  rw [SkewCoframeRigidity.UnitRestoration.letterField_eq_lowerField]
  exact hsub x.property

private theorem tail_top_letter_derivative {w : ℕ} (hw : 0 < w) :
    letterDeriv w (physicalEmbed (physicalCoframeLetters w)) = (cohLetters 0)⁻¹ := by
  have hz : letterDeriv w (cohLetters 0)⁻¹ = 0 := by
    apply letterDeriv_eq_zero_of_mem
    rw [SkewCoframeRigidity.UnitRestoration.letterField_eq_lowerField]
    exact (lowerField w).inv_mem (letter_mem_lowerField hw)
  rw [physicalEmbed_letter, SkewCoframeRigidity.UnitCase.normLetters, div_eq_mul_inv,
    letterDeriv_mul, hz, letterDeriv_apply_letter, ite_eq_left rfl, mul_zero, mul_one, zero_add]

local notation "Bof" D => profileBetaDiagram (Sigma.snd (cellProfile D))

private theorem tail_coframe_derivative_reads_actual_slope {D : Diagram} (_hD : IsConnectedSkew D)
    {w n : ℕ} (hw : 0 < w) (hn : n ≤ w) (hc : HasPhysicalSquareCutBefore D (w + 1)) :
    letterDeriv w ((coframe (Bof D)).coeff n) =
      (cohLetters 0)⁻¹ *
        physicalEmbed (algebraMap (markedCapLowerField w) PhysicalCoframeField
          ((directedMarkedCapSlope D w).coeff n)) := by
  let f := algebraMap (markedCapLowerField w) PhysicalCoframeField
  let d := directedMarkedCapSlope D w
  let R := directedMarkedCapCenter D w 0
  have hC : (markedCapRawEval w).comp Polynomial.C = f := by
    apply RingHom.ext
    intro a
    exact Polynomial.aeval_C (physicalCoframeLetters w) a
  have hX : markedCapRawEval w X = physicalCoframeLetters w := Polynomial.aeval_X _
  have hcap : directedMarkedCap D w = R.map f + C (physicalCoframeLetters w) * d.map f := by
    have h := (directed_marked_cap_affine D w 0).symm
    simpa only [ordinaryRawCoframe, Polynomial.C_0, zero_mul, sub_zero, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hC, hX, R, d] using h
  have hprefix : (cellPhysicalCoframe D).coeff n = (directedMarkedCap D w).coeff n :=
    physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) hc (by omega)
  have hemb : ((cellPhysicalCoframe D).map physicalEmbed).coeff n = (coframe (Bof D)).coeff n := by
    rw [cellPhysicalCoframe, physicalCoframe_map]
  rw [← hemb, Polynomial.coeff_map, hprefix, hcap, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_map, Polynomial.coeff_map, map_add, map_mul, map_add, letterDeriv_mul,
    tail_lower_letter_fixed hw, tail_lower_letter_fixed hw, tail_top_letter_derivative hw,
    mul_zero, zero_add, zero_add]
  change physicalEmbed (f (d.coeff n)) * (cohLetters 0)⁻¹ =
    (cohLetters 0)⁻¹ * physicalEmbed (f (d.coeff n))
  exact mul_comm _ _

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity (IsNorm)

private theorem connected_block_straddles_every_inside_cut {m : ℕ} {E : BetaDiagram (m + 1)}
    (hE : E.Connected) (hn : IsNorm E) {x : ℤ} (hx : 0 < x)
    (ht : x ≤ SkewCoframeRigidity.Coframe.span E) :
    ∃ i : Fin (m + 1), E.col i < x ∧ x ≤ E.row i := by
  classical
  let P (i : ℕ) : Prop := ∃ hi : i < m + 1, E.col ⟨i, hi⟩ < x
  have hex : ∃ i, P i := by
    refine ⟨m, by omega, ?_⟩
    change E.col (Fin.last m) < x
    change E.col (Fin.last m) = 0 at hn
    rwa [hn]
  let i := Nat.find hex
  obtain ⟨hi, hcol⟩ := Nat.find_spec hex
  have hi' : i < m + 1 := hi
  let j : Fin (m + 1) := ⟨i, hi'⟩
  have hc : E.col j < x := hcol
  refine ⟨j, hc, ?_⟩
  by_cases h0 : i = 0
  · have hj : j = 0 := Fin.ext h0
    rw [hj, SkewCoframeRigidity.Coframe.row_zero_eq E hn]
    exact ht
  · let a : Fin m := ⟨i - 1, by omega⟩
    have hprev : x ≤ E.col a.castSucc := by
      by_contra! h
      have hp : P (i - 1) := ⟨by omega, h⟩
      have hmin : i ≤ i - 1 := Nat.find_min' hex hp
      omega
    have ha : a.succ = j := by
      apply Fin.ext
      dsimp [a, j]
      omega
    have hs := hE.2 a.castSucc (by simp)
    change E.col a.castSucc ≤ E.row a.succ at hs
    rw [ha] at hs
    exact hprev.trans hs

private theorem placed_block_prevents_inside_cut {n q t L : ℕ} {D : BetaDiagram (n + 1)}
    (h : PlacedPositiveComponent D q t) (hq : q < L) (ht : L ≤ t) :
    ¬ HasSquareCutBefore (rowPos D) (colPos D) L := by
  obtain ⟨m, E, hE, hn, hspan, _, _, e, hrows, hcols⟩ := h
  obtain ⟨i, hi, hj⟩ := connected_block_straddles_every_inside_cut hE hn
    (x := (L : ℤ) - q) (by omega) (by omega)
  intro hc
  have hcol := hcols i
  have hrow := hrows i
  have hh := (hc (e i).val).mpr (by omega)
  omega

/-- A retained terminal row of an actual cap whose columns are below `w` gives its true
first order. The canonical component containing that row supplies its nonzero inverse
corner; no slope nonvanishing hypothesis is needed. The cut before the output is the
last square cut before the terminal row. -/
theorem directed_cap_first_order_of_terminal_row {D : Diagram} (hD : IsConnectedSkew D)
    {w : ℕ} (hw : 0 < w) (hc : HasPhysicalSquareCutBefore D (w + 1))
    (i : Fin (cellProfile D).1) (hi : rowPos (Bof D) i = w) (hic : colPos (Bof D) i < w) :
    ∃ c : ℕ, 0 < c ∧ c ≤ w ∧ HasPhysicalSquareCutBefore D c ∧
      (∀ L, c < L → L ≤ w → ¬ HasPhysicalSquareCutBefore D L) ∧
      (directedMarkedCapSlope D w).coeff c ≠ 0 ∧
      (directedMarkedCapSlope D w).natTrailingDegree = c := by
  let B := Bof D
  change rowPos B i = w at hi
  change colPos B i < w at hic
  have hB : B.Connected := profileBetaDiagram_connected _
  have hBn : IsNorm B := (cellProfile D).2.zeta_last
  rcases proper_flag_in_canonical_block hB hBn i with ⟨he, _⟩ |
      ⟨c, t, hp, hci, hit⟩
  · omega
  have htw : t = w := by
    by_contra h
    exact placed_block_prevents_inside_cut hp (L := w + 1) (by omega) (by omega) hc
  subst t
  have hplaced := hp
  obtain ⟨m, E, hE, hn, hspan, hcut, _, e, hrows, hcols⟩ := hp
  have hfirst := hcols (Fin.last m)
  change E.col (Fin.last m) = 0 at hn
  rw [hn, add_zero] at hfirst
  have hc₀ : 0 < c := by
    have h := colPos_pos B (e (Fin.last m)).val
    omega
  have hcast : ∀ n ≤ w, letterDeriv w ((coframe B).coeff n) =
      (cohLetters 0)⁻¹ *
        physicalEmbed (algebraMap (markedCapLowerField w) PhysicalCoframeField
          ((directedMarkedCapSlope D w).coeff n)) :=
    fun n h => tail_coframe_derivative_reads_actual_slope hD hw h hc
  have hnon := (placed_component_monic_cut_response hB E hE hn c hcut e hrows hcols).2
  rw [← hspan, hcast c (by omega)] at hnon
  have hlead : (directedMarkedCapSlope D w).coeff c ≠ 0 := by
    intro hz
    exact hnon (by simp [hz])
  have hprev (n : ℕ) (hnn : n < c) : (directedMarkedCapSlope D w).coeff n = 0 := by
    have hd := coframe_derivative_zero_before_actual_cut hB hcut hnn (by omega : c ≤ w)
    rw [hcast n (by omega)] at hd
    have hz := (mul_eq_zero.mp hd).resolve_left
      (inv_ne_zero SkewCoframeRigidity.UnitCase.cohLetters_zero_ne_zero)
    apply (algebraMap (markedCapLowerField w) PhysicalCoframeField).injective
    simpa only [map_zero] using physicalEmbed.injective (by
      simpa only [map_zero] using hz)
  refine ⟨c, hc₀, by omega, hcut, ?_, hlead, tail_order_eq_of_first_coeff hprev hlead⟩
  intro L hL hwL
  exact placed_block_prevents_inside_cut hplaced hL hwL

private theorem card_filter_flag_equiv {I : Type*} [Fintype I] {S : Finset ℤ}
    (e : I ≃ S) (p : ℤ → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i : I => p (e i : ℤ))).card = (S.filter p).card := by
  classical
  apply Finset.card_bij (fun i _ => (e i : ℤ))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(e i).property, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact e.injective (Subtype.ext h)
  · intro x hx
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hx
    let i := e.symm ⟨x, hm⟩
    have hi : (e i : ℤ) = x := by simp [i]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hp⟩, hi⟩

private theorem prefix_flag_count_at_cut {D : Diagram} {w L : ℕ} {rows cols : Finset ℤ}
    (hc : HasPhysicalSquareCutBefore D L)
    (er : MarkedCapSeat D w ≃ rows) (ec : MarkedCapSeat D w ≃ cols)
    (pr pc : ℤ → Prop) [DecidablePred pr] [DecidablePred pc]
    (hr : ∀ i, pr (er i : ℤ) ↔ rowPos (Bof D) i.val < L)
    (hx : ∀ i, pc (ec i : ℤ) ↔ colPos (Bof D) i.val < L) :
    (rows.filter pr).card = (cols.filter pc).card := by
  have hcut : HasSquareCutBefore (rowPos (Bof D)) (colPos (Bof D)) L := hc
  rw [← card_filter_flag_equiv er pr, ← card_filter_flag_equiv ec pc]
  apply congrArg Finset.card
  exact Finset.filter_congr fun i _ => (hr i).trans ((hcut i.val).trans (hx i).symm)

local notation "lowRows[" U "," s "]" => Finset.erase (ordinaryFullRows U) s
local notation "lowCols[" U "]" => Finset.erase (ordinaryFullCols U) 0
local notation "highRows[" U "]" => Finset.erase (ordinaryFullRows U) (span U : ℤ)
local notation "highCols[" U "," t "]" => Finset.erase (ordinaryFullCols U) t

/-- The reconstructed zero in the balanced live branch is nonspanning. In the internal case
the literal matched cap labels convert the two genuine terminal-component cuts to the mark's
pinch; in the extreme case the relevant outside flag is simply absent. -/
theorem ordinary_balanced_candidate_zero_nonspanning {F U : Diagram}
    (hF : IsConnectedSkew F) (hU : IsConnectedSkew U)
    (cF : HasPhysicalSquareCutBefore F (span U + 1))
    (cFr : HasPhysicalSquareCutBefore (rotate F) (span U + 1))
    {s t : ℤ} (hs : s ∈ ordinaryFullRows U) (ht : t ∈ ordinaryFullCols U)
    (labels : OrdinarySourceCapLabels F U s t)
    (hz : ∀ n ≤ span U,
      (directedMarkedCapSlope F (span U) *
        directedMarkedCapSlope (rotate F) (span U)).coeff n = 0) :
    ¬ OrdinaryZeroSpans U s t := by
  classical
  let w := span U
  by_cases he : s = (span U : ℤ) ∨ t = 0
  · exact ordinary_zero_not_spanning_of_extreme he
  have hsi : s ∈ flagI U := by
    rcases Finset.mem_insert.mp hs with h | h
    · exact (he (Or.inl h)).elim
    · exact h
  have hti : t ∈ flagC U := by
    rcases Finset.mem_insert.mp ht with h | h
    · exact (he (Or.inr h)).elim
    · exact h
  have hw : 0 < w := by have := span_pos hU; omega
  have hwr : (w : ℤ) ∈ lowRows[U,s] :=
    Finset.mem_erase.mpr ⟨fun h => he (Or.inl h.symm), Finset.mem_insert_self _ _⟩
  have h0c : (0 : ℤ) ∈ highCols[U,t] :=
    Finset.mem_erase.mpr ⟨fun h => he (Or.inr h.symm), Finset.mem_insert_self _ _⟩
  let i := labels.lowRow.symm ⟨w, hwr⟩
  let j := labels.highRow.symm ⟨0, h0c⟩
  have hir := labels.lowRow_pos i
  have hjr := labels.highRow_pos j
  have hi : rowPos (Bof F) i.val = w := by
    change (rowPos (Bof F) i.val : ℤ) = (labels.lowRow i : ℤ) at hir
    rw [show labels.lowRow i = ⟨w, hwr⟩ from labels.lowRow.apply_symm_apply _] at hir
    change (rowPos (Bof F) i.val : ℤ) = (w : ℤ) at hir
    exact_mod_cast hir
  have hj : rowPos (Bof (rotate F)) j.val = w := by
    change (rowPos (Bof (rotate F)) j.val : ℤ) = (w : ℤ) - (labels.highRow j : ℤ) at hjr
    rw [show labels.highRow j = ⟨0, h0c⟩ from labels.highRow.apply_symm_apply _] at hjr
    exact_mod_cast (show (rowPos (Bof (rotate F)) j.val : ℤ) = w by simpa using hjr)
  have hic : colPos (Bof F) i.val < w := by
    have hm := Finset.mem_of_mem_erase (labels.lowCol i).property
    have hm' : (labels.lowCol i : ℤ) < w := by
      rcases Finset.mem_insert.mp hm with h | h
      · omega
      · exact (mem_flagC.mp h).2.1
    have h := labels.lowCol_pos i
    change (colPos (Bof F) i.val : ℤ) = (labels.lowCol i : ℤ) at h
    omega
  have hjc : colPos (Bof (rotate F)) j.val < w := by
    have hm := Finset.mem_of_mem_erase (labels.highCol j).property
    have hm' : 0 < (labels.highCol j : ℤ) := by
      rcases Finset.mem_insert.mp hm with h | h
      · omega
      · have := (mem_flagI.mp h).1
        omega
    have h := labels.highCol_pos j
    change (colPos (Bof (rotate F)) j.val : ℤ) = (w : ℤ) - (labels.highCol j : ℤ) at h
    omega
  obtain ⟨a, ha₀, haw, hcutL, _, hleadL, horderL⟩ :=
    directed_cap_first_order_of_terminal_row hF hw cF i.val hi hic
  obtain ⟨b, hb₀, hbw, hcutR, _, hleadR, horderR⟩ :=
    directed_cap_first_order_of_terminal_row (isConnectedSkew_rotate hF) hw cFr j.val hj hjc
  let kL := (a : ℤ) - 1
  let kR := (w : ℤ) - b
  have hcapL := prefix_flag_count_at_cut hcutL labels.lowRow labels.lowCol
    (· ≤ kL) (· ≤ kL)
    (fun i => by
      have h := labels.lowRow_pos i
      change (rowPos (Bof F) i.val : ℤ) = (labels.lowRow i : ℤ) at h
      dsimp [kL]; omega)
    (fun i => by
      have h := labels.lowCol_pos i
      change (colPos (Bof F) i.val : ℤ) = (labels.lowCol i : ℤ) at h
      dsimp [kL]; omega)
  have hcapR := prefix_flag_count_at_cut hcutR labels.highRow labels.highCol
    (fun x => ¬ x ≤ kR) (fun x => ¬ x ≤ kR)
    (fun i => by
      have h := labels.highRow_pos i
      change (rowPos (Bof (rotate F)) i.val : ℤ) = (w : ℤ) - (labels.highRow i : ℤ) at h
      dsimp [kR]; omega)
    (fun i => by
      have h := labels.highCol_pos i
      change (colPos (Bof (rotate F)) i.val : ℤ) = (w : ℤ) - (labels.highCol i : ℤ) at h
      dsimp [kR]; omega)
  have hzL : SkewRibbonPeriod.height lowRows[U,s] lowCols[U] kL = 0 := by
    unfold SkewRibbonPeriod.height
    omega
  have hzR : SkewRibbonPeriod.height highRows[U] highCols[U,t] kR = 0 := by
    have ht := Fintype.card_congr (labels.highRow.symm.trans labels.highCol)
    simp only [Fintype.card_coe] at ht
    have hr := Finset.card_filter_add_card_filter_not (s := highRows[U]) (· ≤ kR)
    have hc := Finset.card_filter_add_card_filter_not (s := highCols[U,t]) (· ≤ kR)
    unfold SkewRibbonPeriod.height
    omega
  have hLpos : 0 ≤ kL := by dsimp [kL]; omega
  have hLtop : kL < span U := by
    change (a : ℤ) - 1 < (w : ℤ)
    omega
  have hRpos : 0 ≤ kR := by dsimp [kR]; omega
  have hRtop : kR < span U := by
    change (w : ℤ) - b < (w : ℤ)
    omega
  have hwl := ordinary_flag_height_pos hU hLpos hLtop
  have hwr' := ordinary_flag_height_pos hU hRpos hRtop
  have hzero : (0 : ℤ) ∈ ordinaryFullCols U := Finset.mem_insert_self _ _
  have hlast : (span U : ℤ) ∈ ordinaryFullRows U := Finset.mem_insert_self _ _
  rw [ordinary_deleted_height hs hzero, ite_eq_left hLpos] at hzL
  rw [ordinary_deleted_height hlast ht, ite_eq_right (not_le_of_gt hRtop)] at hzR
  have hkLs : kL < s := by
    by_contra! h
    rw [ite_eq_left h] at hzL
    omega
  have hkRt : t ≤ kR := by
    by_contra! h
    rw [ite_eq_right (not_le_of_gt h)] at hzR
    omega
  have hkR1 : SkewRibbonPeriod.height (ordinaryFullRows U) (ordinaryFullCols U) kR = 1 := by
    rw [ite_eq_left hkRt] at hzR
    omega
  have hnl : directedMarkedCapSlope F w ≠ 0 := fun h => hleadL (by simp [h])
  have hnr : directedMarkedCapSlope (rotate F) w ≠ 0 := fun h => hleadR (by simp [h])
  exact (ordinary_pinch_of_exact_tail_orders hU hsi hti hkLs hkRt hRtop hkR1 hnl hnr
    (by dsimp [kL]; omega) (by dsimp [kR]; omega) hz).2.2

end SkewRestorationBash
