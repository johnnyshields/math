/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.AnchorHeadResidue
import SkewAreaInduction.AnchorCapDeterminant
import SkewCornerDescent.Matrix.OriginalMultiplicity
import SkewAreaInduction.SingularCapCuts
import SkewAreaInduction.SingleAnchorRestoration

/-!
# Physical normalization of the first reflected event

The coherent first-event decoder selects the genuine next head. The corresponding
response is expressed in the original physical alphabet with its signed corner
and entire head whole as denominators. No unselected generators are specialized.
-/

namespace SkewAreaInduction

open CornerGluing SkewCornerDescent.Matrix SkewCofactorIndependence
open SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap
open SkewCornerDescent.Matrix.SelectedCoordinate
open scoped Matrix

private theorem coherent_entry (z : ℤ) :
    letterOf cohLetters z = cohLetters 0 * physicalEmbed (originalMap (hh z)) := by
  change letterOf cohLetters z = cohLetters 0 *
    physicalEmbed (algebraMap SkewGluing.Lambda PhysicalCoframeField (SkewGluing.hh z))
  rw [← letterOf_physical]
  by_cases hz : z < 0
  · rw [letterOf, ite_eq_left hz, letterOf, ite_eq_left hz, map_zero, mul_zero]
  · rw [letterOf, ite_eq_right hz, letterOf, ite_eq_right hz, physicalEmbed_letter]
    unfold SkewCoframeRigidity.UnitCase.normLetters
    rw [mul_comm, div_mul_cancel₀ _ SkewCoframeRigidity.UnitCase.cohLetters_zero_ne_zero]

private theorem coherent_whole {r : ℕ} (B : BetaDiagram r) :
    schurOf cohLetters B = cohLetters 0 ^ r * physicalEmbed (originalMap B.schur) := by
  let f := physicalEmbed.comp originalMap
  have hm : fullMatrixOf cohLetters B = cohLetters 0 • f.mapMatrix B.matrix := by
    ext i j : 1
    change letterOf cohLetters (B.row i - B.col j) =
      cohLetters 0 * physicalEmbed (originalMap (complete (B.row i - B.col j)))
    rw [coherent_entry]
    congr 3
    exact (SkewRibbonPeriod.hh_eq_complete _)
  rw [schurOf, hm, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det]
  rfl

private theorem coherent_corner {r : ℕ} (B : BetaDiagram (r + 1)) :
    cornerOf cohLetters B = cohLetters 0 ^ r * physicalEmbed (originalMap B.cornerCoefficient) := by
  let f := physicalEmbed.comp originalMap
  have hm : properMatrixOf cohLetters B = cohLetters 0 • f.mapMatrix B.cornerBoard := by
    ext i j : 1
    change letterOf cohLetters (B.row i.succ - B.col j.castSucc) =
      cohLetters 0 * physicalEmbed (originalMap (complete (B.row i.succ - B.col j.castSucc)))
    rw [coherent_entry]
    congr 3
    exact (SkewRibbonPeriod.hh_eq_complete _)
  rw [cornerOf, hm, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det]
  change (-1 : CohField) ^ r * (cohLetters 0 ^ r * f B.cornerBoard.det) =
    cohLetters 0 ^ r * f B.cornerCoefficient
  simp only [BetaDiagram.cornerCoefficient, BetaDiagram.cornerPolynomial, map_mul, map_pow,
    map_neg, map_one]
  ring

/-- The finite first-event response is zero for absence, the whole of the cap
for a genuine unit, and the complete splice divided by the actual head whole
for a positive head. In the latter two cases the common signed corner remains. -/
theorem physical_first_event_cases {n q : ℕ} {F : BetaDiagram (n + 1)}
    {K : BetaDiagram (q + 1)} (hF : IsNorm F) (hFc : F.Connected)
    (hK : IsNorm K) (hKc : K.Connected) (hqn : q < n) (hcut : CutAt F q)
    {t : ℕ} (hm : CapMatches F hqn.le (t : ℤ) K)
    (ht : F.row ⟨q + 1, by omega⟩ ≤ (t : ℤ)) :
    (F.row ⟨q + 1, by omega⟩ < (t : ℤ) ∧ betaOf K F t = 0) ∨
    (F.col ⟨q, by omega⟩ = (t : ℤ) ∧ CutAt F (q + 1) ∧
      betaOf K F t = physicalEmbed (-originalMap K.schur / originalMap K.cornerCoefficient)) ∨
    ∃ (a : ℕ) (A : BetaDiagram (a + 1)) (z : ℤ) (hA : IsNorm A),
      A.Connected ∧ BlockRel F q a A z ∧ CutAt F (q + a + 1) ∧
      betaOf K F t = physicalEmbed
        (-originalMap (splice K A hK hA).schur /
          (originalMap K.cornerCoefficient * originalMap A.schur)) := by
  have hθ := SkewCoframeRigidity.UnitCase.cohLetters_zero_ne_zero
  have hK₀ : physicalEmbed (originalMap K.cornerCoefficient) ≠ 0 := by
    exact (map_ne_zero_iff _ physicalEmbed.injective).2
      ((map_ne_zero_iff originalMap originalMap_injective).2
        (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (K.cornerPolynomial_ne_zero hKc)))
  rcases first_event_cases hF hFc hK hKc hqn hcut hm ht with h | h | h
  · exact Or.inl h
  · obtain ⟨hcol, hcut', hn⟩ := h
    refine Or.inr (Or.inl ⟨hcol, hcut', ?_⟩)
    rw [coherent_corner, coherent_whole] at hn
    rw [map_div₀, map_neg, eq_div_iff hK₀]
    apply mul_left_cancel₀ (pow_ne_zero (q + 1) hθ)
    rw [pow_succ]
    linear_combination hn
  · obtain ⟨a, A, z, hA, hAc, hr, hcut', hn⟩ := h
    refine Or.inr (Or.inr ⟨a, A, z, hA, hAc, hr, hcut', ?_⟩)
    have hA₀ : physicalEmbed (originalMap A.schur) ≠ 0 :=
      (map_ne_zero_iff _ physicalEmbed.injective).2
        ((map_ne_zero_iff originalMap originalMap_injective).2 A.schur_ne_zero)
    rw [coherent_whole, coherent_corner, coherent_whole] at hn
    rw [map_div₀, map_neg, map_mul, eq_div_iff (mul_ne_zero hK₀ hA₀)]
    apply mul_left_cancel₀ (pow_ne_zero (q + (a + 1)) hθ)
    rw [pow_add]
    simpa only [Nat.add_assoc] using (show
      cohLetters 0 ^ q * cohLetters 0 ^ (a + 1) *
        (betaOf K F t * (physicalEmbed (originalMap K.cornerCoefficient) *
          physicalEmbed (originalMap A.schur))) =
      cohLetters 0 ^ q * cohLetters 0 ^ (a + 1) *
        -physicalEmbed (originalMap (splice K A hK hA).schur) by
      have hp : (cohLetters 0 : CohField) ^ (q + a + 1) =
          cohLetters 0 ^ q * cohLetters 0 ^ (a + 1) := by
        rw [← pow_add, Nat.add_assoc]
      rw [hp] at hn
      linear_combination hn)

private theorem whole_residue_ne_of_top_lt {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (B : BetaDiagram (n + 1))
    (hBc : B.Connected) (hB : (c.top : ℤ) < B.largestLabel) :
    c.residueMap B.schur ≠ 0 := by
  apply (c.residueMap_ne_zero_iff _).2
  intro h
  have ha := (irreducible_cellSchur hY).associated_of_dvd (B.schur_irreducible hBc) h
  have hspan := polynomialSpan_le_of_dvd (irreducible_cellSchur hY).ne_zero ha.symm.dvd
  let j : ℕ+ := ⟨B.largestLabel.toNat, by have := B.largestLabel_pos; omega⟩
  have hj : (j : ℤ) = B.largestLabel := Int.toNat_of_nonneg B.largestLabel_pos.le
  have hh : (j : ℕ) ≤ polynomialSpan B.schur := Finset.le_sup (B.largest_mem_vars hBc)
  rw [polynomialSpan_cellSchur hY, ← c.span_eq] at hspan
  omega

private theorem whole_residue_ne_of_lt_top {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (B : BetaDiagram (n + 1))
    (hB : B.largestLabel < (c.top : ℤ)) :
    c.residueMap B.schur ≠ 0 := by
  apply (c.residueMap_ne_zero_iff _).2
  apply c.not_dvd_lower B.schur_ne_zero
  apply MvPolynomial.mem_supported.mpr
  intro j hj
  have hj' := B.vars_le_largestLabel j hj
  change (j : ℕ) < (c.top : ℕ)
  omega

/-- Multiplying an actual active first event by the signed corner gives a
regular fraction with nonzero residue, even if that corner itself vanishes.
This separates every short positive or scalar head from an absent event. -/
theorem active_first_event_cleared_residue {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n q : ℕ} {F : BetaDiagram (n + 1)}
    {K : BetaDiagram (q + 1)} (hF : IsNorm F) (hFc : F.Connected)
    (hK : IsNorm K) (hKc : K.Connected) (hqn : q < n) (hcut : CutAt F q)
    {t : ℕ} (hm : CapMatches F hqn.le (t : ℤ) K)
    (ht : F.row ⟨q + 1, by omega⟩ = (t : ℤ))
    (hbig : (c.top : ℤ) < K.largestLabel)
    (hshort : ∀ (a : ℕ) (A : BetaDiagram (a + 1)) (z : ℤ),
      IsNorm A → A.Connected → BlockRel F q a A z → CutAt F (q + a + 1) →
        A.largestLabel < (c.top : ℤ)) :
    ∃ x : c.RegularRing, c.regularResidue x ≠ 0 ∧
      physicalEmbed (c.regularEmbedding x) =
        physicalEmbed (originalMap K.cornerCoefficient) * betaOf K F t := by
  have hk : originalMap K.cornerCoefficient ≠ 0 :=
    (map_ne_zero_iff originalMap originalMap_injective).2
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (K.cornerPolynomial_ne_zero hKc))
  rcases physical_first_event_cases hF hFc hK hKc hqn hcut hm ht.le with h | h | h
  · exact (h.1.ne ht).elim
  · refine ⟨-algebraMap Lambda c.RegularRing K.schur, ?_, ?_⟩
    · rw [map_neg, c.regularResidue_polynomial]
      exact neg_ne_zero.mpr (whole_residue_ne_of_top_lt c K hKc hbig)
    · rw [map_neg, c.regularEmbedding_polynomial, h.2.2, ← map_mul, ← map_neg]
      congr 1
      rw [mul_comm, div_mul_cancel₀ _ hk]
  · obtain ⟨a, A, z, hA, hAc, hr, hc, hrq⟩ := h
    let B := splice K A hK hA
    have hAs : c.residueMap A.schur ≠ 0 :=
      whole_residue_ne_of_lt_top c A (hshort a A z hA hAc hr hc)
    let b : c.selectedIdeal.primeCompl := ⟨A.schur, fun he => hAs (RingHom.mem_ker.mp he)⟩
    refine ⟨-IsLocalization.mk' c.RegularRing B.schur b, ?_, ?_⟩
    · rw [map_neg, c.regularResidue_fraction]
      exact neg_ne_zero.mpr (div_ne_zero (whole_residue_ne_of_top_lt c B
        (splice_connected K A hK hA hKc hAc) (by
          change (c.top : ℤ) < (splice K A hK hA).largestLabel
          rw [largestLabel_splice]
          have := A.largestLabel_pos
          omega)) hAs)
    · rw [map_neg, c.regularEmbedding_fraction, hrq, ← map_mul]
      have ha : originalMap A.schur ≠ 0 :=
        (map_ne_zero_iff originalMap originalMap_injective).2 A.schur_ne_zero
      apply congrArg physicalEmbed
      change -(originalMap B.schur / originalMap A.schur) =
        originalMap K.cornerCoefficient *
          (-originalMap B.schur / (originalMap K.cornerCoefficient * originalMap A.schur))
      field_simp

/-- At a singular actual cap, an active event and an absent event cannot
differ by a regular element in the physical field. -/
theorem first_event_not_regular_of_absent {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n q : ℕ} {F : BetaDiagram (n + 1)}
    {K : BetaDiagram (q + 1)} (hF : IsNorm F) (hFc : F.Connected)
    (hK : IsNorm K) (hKc : K.Connected) (hqn : q < n) (hcut : CutAt F q)
    {t : ℕ} (hm : CapMatches F hqn.le (t : ℤ) K)
    (ht : F.row ⟨q + 1, by omega⟩ = (t : ℤ))
    (hbig : (c.top : ℤ) < K.largestLabel) (hz : c.residueMap K.cornerCoefficient = 0)
    (hshort : ∀ (a : ℕ) (A : BetaDiagram (a + 1)) (z : ℤ),
      IsNorm A → A.Connected → BlockRel F q a A z → CutAt F (q + a + 1) →
        A.largestLabel < (c.top : ℤ)) :
    ¬ ∃ y : c.RegularRing, betaOf K F t = physicalEmbed (c.regularEmbedding y) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, hxe⟩ :=
    active_first_event_cleared_residue c hF hFc hK hKc hqn hcut hm ht hbig hshort
  have he : x = algebraMap Lambda c.RegularRing K.cornerCoefficient * y := by
    apply c.regularEmbedding_injective
    apply physicalEmbed.injective
    rw [hxe, hy, map_mul, map_mul, c.regularEmbedding_polynomial]
  exact hx (by rw [he, map_mul, c.regularResidue_polynomial, hz, zero_mul])

/-- A positive next event bounded by two genuine cuts is one entire component
of the original interior, with the same span and exact lower content. -/
theorem component_of_native_event {n s a : ℕ} (P : Profile n)
    {A : BetaDiagram (a + 1)} {b : ℤ} (hA : IsNorm A) (hAc : A.Connected) :
    let B := profileBetaDiagram
      (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ : SkewGluing.Profile n)
    BlockRel B s a A b → CutAt B s → CutAt B (s + a + 1) →
    ∃ C ∈ edgeComponents (diagramInterior P.cells),
      (span C : ℤ) = A.largestLabel ∧ minContent C = b := by
  intro B hrel hleft hright
  let i : Fin n := ⟨s, by have := hrel.hr; omega⟩
  let j : Fin n := ⟨s + a, by have := hrel.hr; omega⟩
  have hij : i ≤ j := by change s ≤ s + a; omega
  have ht (k : Fin n) (h₁ : i ≤ k) (h₂ : k ≤ j) :
      interiorBlock P k = interiorBlock P i := by
    apply le_antisymm _ (interiorBlock_mono P h₁)
    by_contra! h
    obtain ⟨l, hl, hil, hlk⟩ := exists_interiorCut_of_block_lt P k i h
    have hsl : s < l.val := hil
    have hlj : l.val ≤ s + a := hlk.trans h₂
    let m : Fin (a + 1) := ⟨l.val - s - 1, by omega⟩
    have hm : m.val + 1 < a + 1 := by change l.val - s - 1 + 1 < a + 1; omega
    let m' : Fin (a + 1) := ⟨m.val + 1, hm⟩
    have hcol := hrel.col m
    have hrow := hrel.row m'
    have h₃ : s + m.val = l.val - 1 := by change s + (l.val - s - 1) = l.val - 1; omega
    have h₄ : s + 1 + m'.val = l.val + 1 := by
      change s + 1 + (l.val - s - 1 + 1) = l.val + 1
      omega
    change A.col m + b = P.zeta ⟨s + m.val, _⟩ at hcol
    change A.row m' + b = P.xi ⟨s + 1 + m'.val, _⟩ at hrow
    have hc : P.xi l.succ < P.zeta (previousIndex l).castSucc := (Finset.mem_filter.mp hl).2.2
    have hc' : (⟨s + m.val, by have := hrel.hr; have := m.isLt; omega⟩ : Fin (n + 1)) =
        (previousIndex l).castSucc := Fin.ext h₃
    have hr' : (⟨s + 1 + m'.val, by have := hrel.hr; have := m'.isLt; omega⟩ : Fin (n + 1)) =
        l.succ := Fin.ext h₄
    rw [hc'] at hcol
    rw [hr'] at hrow
    have ha := hAc.2 m hm
    change A.col m ≤ A.row m' at ha
    omega
  have hmem (k : Fin n) : k ∈ interiorBlockFiber P i ↔ i ≤ k ∧ k ≤ j := by
    rw [mem_interiorBlockFiber]
    constructor
    · intro he
      constructor
      · by_contra! h
        have hs : 0 < s := by change k.val < s at h; omega
        have hcut : i ∈ interiorCuts P := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, hs,
            hleft i (previousIndex i) (by rfl) (by change s - 1 < s; omega)⟩
        exact (interiorBlock_lt_of_cut P hcut h le_rfl).ne he
      · by_contra! h
        have hkj : s + a < k.val := h
        let l : Fin n := ⟨s + a + 1, by have := k.isLt; omega⟩
        have hlcut : l ∈ interiorCuts P := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, by change 0 < s + a + 1; omega,
            hright l (previousIndex l) (by rfl)
              (by change (s + a + 1) - 1 < s + a + 1; omega)⟩
        have hjk := interiorBlock_lt_of_cut P hlcut
          (show i < l from Fin.lt_def.mpr (by change s < s + a + 1; omega))
          (show l ≤ k from by change s + a + 1 ≤ k.val; omega)
        exact hjk.ne he.symm
    · exact fun h => ht k h.1 h.2
  have hf : interiorBlockFirst P i = i := by
    apply le_antisymm ((mem_interiorBlockFiber_iff P i i).mp ((hmem i).2 ⟨le_rfl, hij⟩)).1
    exact ((hmem _).mp (interiorBlockFirst_mem P i)).1
  have hl : interiorBlockLast P i = j := by
    apply le_antisymm ((hmem _).mp (interiorBlockLast_mem P i)).2
    exact ((mem_interiorBlockFiber_iff P i j).mp ((hmem j).2 ⟨hij, le_rfl⟩)).2
  have hx := hrel.row 0
  have hy := hrel.col (Fin.last a)
  change A.row 0 + b = P.xi i.succ at hx
  change A.col (Fin.last a) + b = P.zeta j.castSucc at hy
  have hp : P.zeta i.castSucc < P.xi i.succ := by
    have hc := hrel.col 0
    change A.col 0 + b = P.zeta i.castSucc at hc
    have ha := A.row_nonempty 0
    omega
  let C := interiorBlockCells P i
  refine ⟨C, interiorBlockCells_mem_components P i hp, ?_, ?_⟩
  · have hb := (interior_component_closed_flags
        (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ : SkewGluing.Profile n) i hp).1
    change (span C : ℤ) = P.xi (interiorBlockFirst P i).succ -
      P.zeta (interiorBlockLast P i).castSucc at hb
    rw [hf, hl, ← hx, ← hy] at hb
    unfold BetaDiagram.largestLabel
    omega
  · rw [interiorBlockCells_minContent P i hp, hl, ← hy, hA, zero_add]

/-- A regular discrepancy at the actual singular cap cannot be caused by a
missing head on either side. Both next rows hit the common event label. -/
theorem first_event_both_hit_of_regular {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} {F H : BetaDiagram (n + 1)}
    (R : IncomingCapAt F H)
    (hFn : IsNorm F) (hHn : IsNorm H) (hFc : F.Connected) (hHc : H.Connected)
    (hbig : (c.top : ℤ) < R.cap.largestLabel)
    (hz : c.residueMap R.cap.cornerCoefficient = 0)
    (hshort : ∀ (a : ℕ) (A : BetaDiagram (a + 1)) (z : ℤ),
      IsNorm A → A.Connected →
      ((BlockRel F R.q a A z ∧ CutAt F (R.q + a + 1)) ∨
        (BlockRel H R.q a A z ∧ CutAt H (R.q + a + 1))) →
      A.largestLabel < (c.top : ℤ))
    (y : c.RegularRing)
    (hy : betaOf R.cap F R.t - betaOf R.cap H R.t =
      physicalEmbed (c.regularEmbedding y)) :
    F.row ⟨R.q + 1, by have := R.proper; omega⟩ = (R.t : ℤ) ∧
      H.row ⟨R.q + 1, by have := R.proper; omega⟩ = (R.t : ℤ) := by
  have none {D : BetaDiagram (n + 1)} (hD : IsNorm D) (hc : D.Connected)
      (hcut : CutAt D R.q)
      (ht : D.row ⟨R.q + 1, by have := R.proper; omega⟩ < (R.t : ℤ)) :
      betaOf R.cap D R.t = 0 := by
    apply betaOf_none (K := R.cap) hc hcut
    intro i hi
    have hh := D.row_strictAnti.antitone
      (show (⟨R.q + 1, by have := R.proper; omega⟩ : Fin (n + 1)) ≤ i.succ from
        Fin.le_def.mpr (by change R.q + 1 ≤ i.val + 1; omega))
    rw [row_succ_eq D hD] at hh
    omega
  rcases R.hit with h | h
  · refine ⟨h, ?_⟩
    by_contra hh
    have hzH := none hHn hHc R.commonCut.2.1 (lt_of_le_of_ne R.boundE hh)
    exact first_event_not_regular_of_absent c hFn hFc R.norm R.connected R.proper
      R.commonCut.1 R.matchD h hbig hz
      (fun a A z hA hc hr ht => hshort a A z hA hc (Or.inl ⟨hr, ht⟩))
      ⟨y, by simpa only [hzH, sub_zero] using hy⟩
  · refine ⟨?_, h⟩
    by_contra hf
    have hzF := none hFn hFc R.commonCut.1 (lt_of_le_of_ne R.boundD hf)
    exact first_event_not_regular_of_absent c hHn hHc R.norm R.connected R.proper
      R.commonCut.2.1 R.matchE h hbig hz
      (fun a A z hA hc hr ht => hshort a A z hA hc (Or.inr ⟨hr, ht⟩))
      ⟨-y, by simpa only [hzF, zero_sub, map_neg, neg_neg] using congrArg Neg.neg hy⟩

private abbrev originalBeta {n : ℕ} (P : Profile n) : BetaDiagram (n + 1) :=
  profileBetaDiagram (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ : SkewGluing.Profile n)

private theorem original_head_below_anchor {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n q a : ℕ} (P : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P) (hq : q < n)
    {A : BetaDiagram (a + 1)} {z t : ℤ} (hA : IsNorm A) (hAc : A.Connected)
    (hr : BlockRel (originalBeta P) q a A z)
    (hl : CutAt (originalBeta P) q) (hh : CutAt (originalBeta P) (q + a + 1))
    (ht : (originalBeta P).row ⟨q + 1, by omega⟩ ≤ t)
    (hcut : t < P.zeta (interiorBlockLast P b.val.val).castSucc)
    (hsmall : ∀ C ∈ edgeComponents (diagramInterior P.cells),
      C ≠ interiorBlockCells P b.val.val → span C < (c.top : ℕ)) :
    A.largestLabel < (c.top : ℤ) := by
  obtain ⟨C, hC, hspan, hmin⟩ := component_of_native_event P hA hAc hr hl hh
  have hrow := hr.row 0
  change A.row 0 + z = (originalBeta P).row ⟨q + 1, by omega⟩ at hrow
  have ha := top_pos A hA
  have hne : C ≠ interiorBlockCells P b.val.val := by
    intro he
    rw [he, interiorBlockCells_minContent P b.val.val
      (originalBlockSelected_nonempty P b.val b.property)] at hmin
    omega
  have hs := hsmall C hC hne
  omega

/-- Beyond the selected horizon, every regular reflected discrepancy
on the two normalized originals has two active events. The short-head bounds
are derived from the original component inventories on both boards. -/
theorem selected_first_event_both_hit {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P Q : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (R : IncomingCapAt (originalBeta P) (originalBeta Q))
    (hcutP : (R.t : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc)
    (hcutQ : (R.t : ℤ) < Q.zeta (interiorBlockLast Q d.val.val).castSucc)
    (hbig : (c.top : ℤ) < R.cap.largestLabel)
    (hsmallP : ∀ C ∈ edgeComponents (diagramInterior P.cells),
      C ≠ interiorBlockCells P b.val.val → span C < (c.top : ℕ))
    (hsmallQ : ∀ C ∈ edgeComponents (diagramInterior Q.cells),
      C ≠ interiorBlockCells Q d.val.val → span C < (c.top : ℕ))
    (y : c.RegularRing)
    (hy : betaOf R.cap (originalBeta P) R.t - betaOf R.cap (originalBeta Q) R.t =
      physicalEmbed (c.regularEmbedding y)) :
    (originalBeta P).row ⟨R.q + 1, by have := R.proper; omega⟩ = (R.t : ℤ) ∧
      (originalBeta Q).row ⟨R.q + 1, by have := R.proper; omega⟩ = (R.t : ℤ) := by
  apply first_event_both_hit_of_regular c R P.zeta_last Q.zeta_last
    (profileBetaDiagram_connected _) (profileBetaDiagram_connected _) hbig
    (selected_anchor_divides_incoming_cap c P b R hcutP) _ y hy
  rintro a A z hA hc (⟨hr, ht⟩ | ⟨hr, ht⟩)
  · exact original_head_below_anchor c P b R.proper hA hc hr R.commonCut.1 ht R.boundD hcutP hsmallP
  · exact original_head_below_anchor c Q d R.proper hA hc hr R.commonCut.2.1 ht R.boundE hcutQ hsmallQ

/-- A unit and a short positive head cannot have the same cleared residue.
Their difference is the complete connected scalar concatenation divided by
the positive head's own regular whole. No decomposition of the cap is needed. -/
theorem scalar_positive_cleared_residues_ne {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {q m : ℕ}
    (K : BetaDiagram (q + 1)) (A : BetaDiagram (m + 1))
    (hK : IsNorm K) (hA : IsNorm A) (hKc : K.Connected) (hAc : A.Connected)
    (hbig : (c.top : ℤ) < K.largestLabel) (hshort : A.largestLabel < (c.top : ℤ)) :
    c.residueMap K.schur ≠ c.residueMap (splice K A hK hA).schur / c.residueMap A.schur := by
  intro he
  have hn := whole_residue_ne_of_lt_top c A hshort
  obtain ⟨B, hB, hs, ht⟩ := scalarSpliceSchur_connected K A hK hA hKc hAc
  have hBbig : (c.top : ℤ) < B.largestLabel := by rw [ht]; have := A.largestLabel_pos; omega
  apply whole_residue_ne_of_top_lt c B hB hBbig
  rw [hs, scalarSpliceSchur_eq_mul_sub K A hK hA, map_sub, map_mul, sub_eq_zero]
  exact (eq_div_iff hn).mp he

/-- A nonzero reflected discrepancy between a scalar and a positive short
head is not regular at the selected prime when the common signed corner
vanishes. The response equalities use the actual physical fractions. -/
theorem scalar_positive_not_regular {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {q m : ℕ}
    (K : BetaDiagram (q + 1)) (A : BetaDiagram (m + 1))
    (hK : IsNorm K) (hA : IsNorm A) (hKc : K.Connected) (hAc : A.Connected)
    (hbig : (c.top : ℤ) < K.largestLabel) (hshort : A.largestLabel < (c.top : ℤ))
    (hz : c.residueMap K.cornerCoefficient = 0) :
    ¬ ∃ y : c.RegularRing, c.regularEmbedding y =
      -originalMap K.schur / originalMap K.cornerCoefficient -
      (-originalMap (splice K A hK hA).schur /
        (originalMap K.cornerCoefficient * originalMap A.schur)) := by
  rintro ⟨y, hy⟩
  let B := splice K A hK hA
  let t : c.selectedIdeal.primeCompl :=
    ⟨A.schur, fun h => whole_residue_ne_of_lt_top c A hshort (RingHom.mem_ker.mp h)⟩
  let x := IsLocalization.mk' c.RegularRing B.schur t
  have hk : originalMap K.cornerCoefficient ≠ 0 :=
    (map_ne_zero_iff originalMap originalMap_injective).2
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (K.cornerPolynomial_ne_zero hKc))
  have ha : originalMap A.schur ≠ 0 :=
    (map_ne_zero_iff originalMap originalMap_injective).2 A.schur_ne_zero
  have hr : algebraMap Lambda c.RegularRing K.cornerCoefficient * y =
      x - algebraMap Lambda c.RegularRing K.schur := by
    apply c.regularEmbedding_injective
    rw [map_mul, map_sub, c.regularEmbedding_polynomial, c.regularEmbedding_polynomial, hy]
    change _ = c.regularEmbedding (IsLocalization.mk' c.RegularRing B.schur t) - _
    rw [c.regularEmbedding_fraction]
    change _ = originalMap B.schur / originalMap A.schur - originalMap K.schur
    field_simp
    dsimp only [B]
    ring
  have he := congrArg c.regularResidue hr
  rw [map_mul, map_sub, c.regularResidue_polynomial, c.regularResidue_polynomial,
    hz, zero_mul] at he
  change 0 = c.regularResidue (IsLocalization.mk' c.RegularRing B.schur t) - _ at he
  rw [c.regularResidue_fraction] at he
  exact scalar_positive_cleared_residues_ne c K A hK hA hKc hAc hbig hshort
    (sub_eq_zero.mp he.symm).symm

/-- A nonzero regular first discrepancy on the original boards can only
compare two positive heads. Both heads are entire components below the
selected anchor's lower content, and their spans are strictly smaller. -/
theorem selected_first_event_both_positive {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P Q : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (R : IncomingCapAt (originalBeta P) (originalBeta Q))
    (hcutP : (R.t : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc)
    (hcutQ : (R.t : ℤ) < Q.zeta (interiorBlockLast Q d.val.val).castSucc)
    (hbig : (c.top : ℤ) < R.cap.largestLabel)
    (hsmallP : ∀ C ∈ edgeComponents (diagramInterior P.cells),
      C ≠ interiorBlockCells P b.val.val → span C < (c.top : ℕ))
    (hsmallQ : ∀ C ∈ edgeComponents (diagramInterior Q.cells),
      C ≠ interiorBlockCells Q d.val.val → span C < (c.top : ℕ))
    (y : c.RegularRing)
    (hy : betaOf R.cap (originalBeta P) R.t - betaOf R.cap (originalBeta Q) R.t =
      physicalEmbed (c.regularEmbedding y))
    (hne : betaOf R.cap (originalBeta P) R.t ≠ betaOf R.cap (originalBeta Q) R.t) :
    (∃ (a : ℕ) (A : BetaDiagram (a + 1)) (z : ℤ) (hA : IsNorm A),
      A.Connected ∧ BlockRel (originalBeta P) R.q a A z ∧ CutAt (originalBeta P) (R.q + a + 1) ∧
      A.largestLabel < (c.top : ℤ) ∧ betaOf R.cap (originalBeta P) R.t = physicalEmbed
        (-originalMap (splice R.cap A R.norm hA).schur /
          (originalMap R.cap.cornerCoefficient * originalMap A.schur))) ∧
    (∃ (a : ℕ) (A : BetaDiagram (a + 1)) (z : ℤ) (hA : IsNorm A),
      A.Connected ∧ BlockRel (originalBeta Q) R.q a A z ∧ CutAt (originalBeta Q) (R.q + a + 1) ∧
      A.largestLabel < (c.top : ℤ) ∧ betaOf R.cap (originalBeta Q) R.t = physicalEmbed
        (-originalMap (splice R.cap A R.norm hA).schur /
          (originalMap R.cap.cornerCoefficient * originalMap A.schur))) := by
  obtain ⟨hP, hQ⟩ :=
    selected_first_event_both_hit c P Q b d R hcutP hcutQ hbig hsmallP hsmallQ y hy
  have hz := selected_anchor_divides_incoming_cap c P b R hcutP
  have hPc := profileBetaDiagram_connected
    (⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩ : SkewGluing.Profile n)
  have hQc := profileBetaDiagram_connected
    (⟨Q.r, Q.g, Q.r_pos, Q.g_lt_castSucc, Q.g_lt_succ⟩ : SkewGluing.Profile n)
  rcases physical_first_event_cases P.zeta_last hPc R.norm R.connected R.proper
      R.commonCut.1 R.matchD R.boundD with ha | hu | hp
  · exact (ha.1.ne hP).elim
  · rcases physical_first_event_cases Q.zeta_last hQc R.norm R.connected R.proper
        R.commonCut.2.1 R.matchE R.boundE with ha | hv | hq
    · exact (ha.1.ne hQ).elim
    · exact (hne (hu.2.2.trans hv.2.2.symm)).elim
    · obtain ⟨a, A, z, hA, hAc, hrel, ht, hb⟩ := hq
      have hs := original_head_below_anchor c Q d R.proper hA hAc hrel R.commonCut.2.1 ht
        R.boundE hcutQ hsmallQ
      exfalso
      apply scalar_positive_not_regular c R.cap A R.norm hA R.connected hAc hbig hs hz
      refine ⟨y, physicalEmbed.injective ?_⟩
      rw [map_sub, ← hu.2.2, ← hb, hy]
  · obtain ⟨a, A, z, hA, hAc, hrel, ht, hres⟩ := hp
    have hs := original_head_below_anchor c P b R.proper hA hAc hrel R.commonCut.1 ht
      R.boundD hcutP hsmallP
    rcases physical_first_event_cases Q.zeta_last hQc R.norm R.connected R.proper
        R.commonCut.2.1 R.matchE R.boundE with ha | hv | hq
    · exact (ha.1.ne hQ).elim
    · exfalso
      apply scalar_positive_not_regular c R.cap A R.norm hA R.connected hAc hbig hs hz
      refine ⟨-y, physicalEmbed.injective ?_⟩
      rw [map_sub, ← hv.2.2, ← hres, map_neg, map_neg, ← hy, neg_sub]
    · obtain ⟨e, B, z', hB, hBc, hrel', ht', hres'⟩ := hq
      have hs' := original_head_below_anchor c Q d R.proper hB hBc hrel' R.commonCut.2.1 ht'
        R.boundE hcutQ hsmallQ
      exact ⟨⟨a, A, z, hA, hAc, hrel, ht, hs, hres⟩,
        ⟨e, B, z', hB, hBc, hrel', ht', hs', hres'⟩⟩

/-- For two positive short heads, a regular response difference at the
singular context forces equality of their full cap ratios in the residue
field. The proper corner is cleared but the two head denominators are not. -/
theorem positive_cleared_ratios_eq_of_regular {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {q n m : ℕ}
    (K : BetaDiagram (q + 1)) (A : BetaDiagram (n + 1)) (B : BetaDiagram (m + 1))
    (hK : IsNorm K) (hA : IsNorm A) (hB : IsNorm B) (hKc : K.Connected)
    (ha : A.largestLabel < (c.top : ℤ)) (hb : B.largestLabel < (c.top : ℤ))
    (hz : c.residueMap K.cornerCoefficient = 0) (y : c.RegularRing)
    (hy : c.regularEmbedding y =
      -originalMap (splice K A hK hA).schur /
        (originalMap K.cornerCoefficient * originalMap A.schur) -
      (-originalMap (splice K B hK hB).schur /
        (originalMap K.cornerCoefficient * originalMap B.schur))) :
    c.residueMap (splice K A hK hA).schur / c.residueMap A.schur =
      c.residueMap (splice K B hK hB).schur / c.residueMap B.schur := by
  let U := splice K A hK hA
  let V := splice K B hK hB
  let u : c.selectedIdeal.primeCompl :=
    ⟨A.schur, fun h => whole_residue_ne_of_lt_top c A ha (RingHom.mem_ker.mp h)⟩
  let v : c.selectedIdeal.primeCompl :=
    ⟨B.schur, fun h => whole_residue_ne_of_lt_top c B hb (RingHom.mem_ker.mp h)⟩
  let x := IsLocalization.mk' c.RegularRing U.schur u
  let z := IsLocalization.mk' c.RegularRing V.schur v
  have hk : originalMap K.cornerCoefficient ≠ 0 :=
    (map_ne_zero_iff originalMap originalMap_injective).2
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (K.cornerPolynomial_ne_zero hKc))
  have hA₀ : originalMap A.schur ≠ 0 :=
    (map_ne_zero_iff originalMap originalMap_injective).2 A.schur_ne_zero
  have hB₀ : originalMap B.schur ≠ 0 :=
    (map_ne_zero_iff originalMap originalMap_injective).2 B.schur_ne_zero
  have hr : algebraMap Lambda c.RegularRing K.cornerCoefficient * y = z - x := by
    apply c.regularEmbedding_injective
    change _ = c.regularEmbedding (IsLocalization.mk' c.RegularRing V.schur v -
      IsLocalization.mk' c.RegularRing U.schur u)
    rw [map_mul, map_sub, c.regularEmbedding_polynomial, hy,
      c.regularEmbedding_fraction, c.regularEmbedding_fraction]
    change originalMap K.cornerCoefficient *
      (-originalMap U.schur / (originalMap K.cornerCoefficient * originalMap A.schur) -
        (-originalMap V.schur / (originalMap K.cornerCoefficient * originalMap B.schur))) =
      originalMap V.schur / originalMap B.schur - originalMap U.schur / originalMap A.schur
    field_simp; ring
  have he := congrArg c.regularResidue hr
  rw [map_mul, map_sub, c.regularResidue_polynomial, hz, zero_mul] at he
  change 0 = c.regularResidue (IsLocalization.mk' c.RegularRing V.schur v) -
    c.regularResidue (IsLocalization.mk' c.RegularRing U.schur u) at he
  rw [c.regularResidue_fraction, c.regularResidue_fraction] at he
  exact (sub_eq_zero.mp he.symm).symm

/-- The remaining singular-cap comparison is an equality of complete capped
residue ratios of two distinct short positive heads on the original boards. -/
theorem selected_first_event_distinct_positive_residue {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P Q : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (R : IncomingCapAt (originalBeta P) (originalBeta Q))
    (hcutP : (R.t : ℤ) < P.zeta (interiorBlockLast P b.val.val).castSucc)
    (hcutQ : (R.t : ℤ) < Q.zeta (interiorBlockLast Q d.val.val).castSucc)
    (hbig : (c.top : ℤ) < R.cap.largestLabel)
    (hsmallP : ∀ C ∈ edgeComponents (diagramInterior P.cells),
      C ≠ interiorBlockCells P b.val.val → span C < (c.top : ℕ))
    (hsmallQ : ∀ C ∈ edgeComponents (diagramInterior Q.cells),
      C ≠ interiorBlockCells Q d.val.val → span C < (c.top : ℕ))
    (y : c.RegularRing)
    (hy : betaOf R.cap (originalBeta P) R.t - betaOf R.cap (originalBeta Q) R.t =
      physicalEmbed (c.regularEmbedding y))
    (hne : betaOf R.cap (originalBeta P) R.t ≠ betaOf R.cap (originalBeta Q) R.t) :
    ∃ (a e : ℕ) (A : BetaDiagram (a + 1)) (B : BetaDiagram (e + 1))
      (u v : ℤ) (hA : IsNorm A) (hB : IsNorm B),
      A.Connected ∧ B.Connected ∧
      BlockRel (originalBeta P) R.q a A u ∧ BlockRel (originalBeta Q) R.q e B v ∧
      CutAt (originalBeta P) (R.q + a + 1) ∧ CutAt (originalBeta Q) (R.q + e + 1) ∧
      A.largestLabel < (c.top : ℤ) ∧ B.largestLabel < (c.top : ℤ) ∧ ¬ (a = e ∧ HEq A B) ∧
      c.residueMap (splice R.cap A R.norm hA).schur / c.residueMap A.schur =
        c.residueMap (splice R.cap B R.norm hB).schur / c.residueMap B.schur := by
  obtain ⟨⟨a, A, u, hA, hAc, hrelA, hctA, ha, hrespA⟩,
    ⟨e, B, v, hB, hBc, hrelB, hctB, hb, hrespB⟩⟩ :=
    selected_first_event_both_positive c P Q b d R hcutP hcutQ hbig hsmallP hsmallQ y hy hne
  refine ⟨a, e, A, B, u, v, hA, hB, hAc, hBc, hrelA, hrelB, hctA, hctB, ha, hb, ?_, ?_⟩
  · rintro ⟨rfl, h⟩
    have he := eq_of_heq h
    subst B
    exact hne (hrespA.trans hrespB.symm)
  · apply positive_cleared_ratios_eq_of_regular c R.cap A B R.norm hA hB R.connected ha hb
      (selected_anchor_divides_incoming_cap c P b R hcutP) y
    apply physicalEmbed.injective
    rw [map_sub, ← hrespA, ← hrespB, hy]

private theorem original_cell_coframe {n : ℕ} (P : Profile n) :
    cellPhysicalCoframe P.cells = physicalCoframe (originalBeta P) ∧
      cellPhysicalCoframe (SkewGluing.rotate P.cells) = physicalCoframe (originalBeta P).rotation := by
  let U : SkewGluing.Profile n := ⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩
  change cellPhysicalCoframe U.cells = physicalCoframe (profileBetaDiagram U) ∧
    cellPhysicalCoframe (SkewGluing.rotate U.cells) = physicalCoframe (profileBetaDiagram U).rotation
  unfold cellPhysicalCoframe
  rw [SkewGluing.cellProfile_rotate U.isConnectedSkew_cells, SkewGluing.cellProfile_cells]
  exact ⟨rfl, congrArg physicalCoframe (profileBetaDiagram_rotate U)⟩

/-- The first reflected discrepancy of a normalized original pair returns
the singular-cap comparison without a supplied regularity hypothesis.
The opposite difference is regular because the index lies below both
original selected cuts. -/
theorem original_selected_discrepancy_ratio {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P Q : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hsmallP : ∀ C ∈ edgeComponents (diagramInterior P.cells),
      C ≠ interiorBlockCells P b.val.val → span C < (c.top : ℕ))
    (hsmallQ : ∀ C ∈ edgeComponents (diagramInterior Q.cells),
      C ≠ interiorBlockCells Q d.val.val → span C < (c.top : ℕ))
    {a k : ℕ}
    (ha : P.zeta (interiorBlockLast P b.val.val).castSucc = (a : ℤ))
    (hb : Q.zeta (interiorBlockLast Q d.val.val).castSucc = (a : ℤ))
    (hspan : SkewGluing.span P.cells = SkewGluing.span Q.cells)
    (horizon : SkewGluing.span P.cells - a < k) (hanchor : (c.top : ℕ) < k) (hk : k < a)
    (hbefore : ∀ j < k, (cellPhysicalCoframe (SkewGluing.rotate P.cells)).coeff j =
      (cellPhysicalCoframe (SkewGluing.rotate Q.cells)).coeff j)
    (hne : (cellPhysicalCoframe (SkewGluing.rotate P.cells)).coeff k ≠
      (cellPhysicalCoframe (SkewGluing.rotate Q.cells)).coeff k)
    (hopp : (cellPhysicalCoframe (SkewGluing.rotate P.cells)).coeff k -
      (cellPhysicalCoframe (SkewGluing.rotate Q.cells)).coeff k =
      -((cellPhysicalCoframe P.cells).coeff k - (cellPhysicalCoframe Q.cells).coeff k)) :
    ∃ R : IncomingCapAt (originalBeta P) (originalBeta Q),
      (R.t : ℤ) < a ∧ (c.top : ℤ) < R.cap.largestLabel ∧
      ∃ (u v : ℕ) (A : BetaDiagram (u + 1)) (B : BetaDiagram (v + 1))
        (z w : ℤ) (hA : IsNorm A) (hB : IsNorm B),
        A.Connected ∧ B.Connected ∧
        BlockRel (originalBeta P) R.q u A z ∧ BlockRel (originalBeta Q) R.q v B w ∧
        CutAt (originalBeta P) (R.q + u + 1) ∧ CutAt (originalBeta Q) (R.q + v + 1) ∧
        A.largestLabel < (c.top : ℤ) ∧ B.largestLabel < (c.top : ℤ) ∧ ¬ (u = v ∧ HEq A B) ∧
        c.residueMap (splice R.cap A R.norm hA).schur / c.residueMap A.schur =
          c.residueMap (splice R.cap B R.norm hB).schur / c.residueMap B.schur := by
  have hsp (S : Profile n) :
      SkewCoframeRigidity.Coframe.span (originalBeta S) = SkewGluing.span S.cells :=
    profileBetaDiagram_span (⟨S.r, S.g, S.r_pos, S.g_lt_castSucc, S.g_lt_succ⟩ :
      SkewGluing.Profile n)
  have hP' := (original_cell_coframe P).2
  have hQ' := (original_cell_coframe Q).2
  have hb' := hbefore
  have hn' := hne
  rw [hP', hQ'] at hb' hn'
  obtain ⟨R, hR, hd⟩ := incoming_cap_of_physical_first_head
    (F := originalBeta P) (H := originalBeta Q) P.zeta_last Q.zeta_last
    (profileBetaDiagram_connected _) (profileBetaDiagram_connected _)
    ((hsp P).trans (hspan.trans (hsp Q).symm)) hb' hn'
  have he := R.span_eq
  rw [hR, hsp P] at he
  have ht : (R.t : ℤ) < a := by omega
  have hbig : (c.top : ℤ) < R.cap.largestLabel := by
    have hc := SkewCoframeRigidity.Coframe.span_cast R.cap
    rw [hR] at hc
    omega
  obtain ⟨x, hx⟩ := original_parent_band_regular c P b hP
    (F := P.cells) (v := 0) SkewGluing.translate_zero.symm (k := k) (by omega)
  obtain ⟨z, hz⟩ := original_parent_band_regular c Q d hQ
    (F := Q.cells) (v := 0) SkewGluing.translate_zero.symm (k := k) (by omega)
  have hd' : betaOf R.cap (originalBeta P) R.t - betaOf R.cap (originalBeta Q) R.t =
      physicalEmbed (c.regularEmbedding (-(x - z))) := by
    rw [hd, ← hP', ← hQ', hopp, ← hx, ← hz]
    simp only [map_neg, map_sub]
  have hd₀ : betaOf R.cap (originalBeta P) R.t ≠ betaOf R.cap (originalBeta Q) R.t := by
    intro hh
    rw [hh, sub_self] at hd
    exact (sub_ne_zero.mpr hn') ((map_eq_zero_iff _ physicalEmbed.injective).mp hd.symm)
  exact ⟨R, ht, hbig, selected_first_event_distinct_positive_residue c P Q b d R
    (by rwa [ha]) (by rwa [hb]) hbig hsmallP hsmallQ _ hd' hd₀⟩

/-- A cap cut from an original with one selected occurrence cannot acquire
a second copy of the selected prime in its proper determinant. -/
theorem incoming_cap_selected_prime_square_not_dvd {Y : Diagram} {hY : IsConnectedSkew Y}
    {n : ℕ} (P : Profile n) (hP : originalSelectedCount (hD := hY) P = 1)
    {D : BetaDiagram (n + 1)} (R : IncomingCapAt (originalBeta P) D) :
    ¬ (cellSchur Y hY.1) ^ 2 ∣ R.cap.cornerBoard.det := by
  let f := cellSchur Y hY.1
  let K := originalBeta P
  have hM : K.cornerBoard = jtMatrix (fun i : Fin n => P.xi i.succ)
      (fun j : Fin n => P.zeta j.castSucc) := by
    ext i j : 1
    exact (SkewRibbonPeriod.hh_eq_complete (P.xi i.succ - P.zeta j.castSucc)).symm
  have horder : primeOrder f K.cornerBoard.det = 1 := by
    rw [hM, ← originalSelectedCount_eq_primeOrder (hD := hY) P]
    exact hP
  have hD : K.cornerBoard.det ≠ 0 := K.cornerPolynomial_ne_zero (profileBetaDiagram_connected _)
  have hf : Prime f := (irreducible_cellSchur hY).prime
  intro hd
  obtain ⟨v, hv⟩ := hd.trans (incoming_cap_det_dvd_parent R)
  have hv₀ : v ≠ 0 := fun h => hD (by rw [hv, h, mul_zero])
  change K.cornerBoard.det = f ^ 2 * v at hv
  rw [hv, primeOrder_mul hf (pow_ne_zero _ hf.ne_zero) hv₀,
    primeOrder_pow hf, primeOrder_self hf] at horder
  omega

/-- At a singular cap with just one selected factor, condensation transfers
the two head observations to a fixed regular cap of still larger span. -/
theorem literal_head_of_singular_cap_ratio {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n s a u v : ℕ} (K : BetaDiagram (n + 1))
    (J : BetaDiagram (a + 1)) (A : BetaDiagram (u + 1)) (B : BetaDiagram (v + 1))
    (hK : IsNorm K) (hJ : IsNorm J) (hA : IsNorm A) (hB : IsNorm B)
    (hKc : K.Connected) (hJc : J.Connected) (hAc : A.Connected) (hBc : B.Connected)
    {z : ℤ} (hr : BlockRel K s a J z) (hs : CutAt K s) (he : CutAt K (s + a + 1))
    (hown : J.schur = cellSchur Y hY.1) (htop : J.largestLabel = (c.top : ℤ))
    (hz : 0 < z) (hbig : (c.top : ℤ) < K.largestLabel)
    (honce : ¬ (cellSchur Y hY.1) ^ 2 ∣ K.cornerBoard.det)
    (ha : A.largestLabel < (c.top : ℤ)) (hb : B.largestLabel < (c.top : ℤ))
    (h : c.residueMap (splice K A hK hA).schur / c.residueMap A.schur =
      c.residueMap (splice K B hK hB).schur / c.residueMap B.schur) :
    u = v ∧ HEq A B := by
  let L := positionedLowerCap hr hK hJ he
  let U := positionedUpperCap hr hJ hs
  let W := positionedLowerExterior hr hJ he
  have hLn : IsNorm L := positionedLowerCap_norm hr hK hJ he
  have hLtop : (c.top : ℤ) < L.largestLabel := by
    change _ < (positionedLowerCap hr hK hJ he).largestLabel
    rw [positioned_lower_cap_largestLabel hr hK hJ he, htop]
    omega
  have hjc : ¬ J.schur ∣ J.cornerCoefficient :=
    not_dvd_cornerCoefficient_of_span J J hJc hJc (by omega)
  have hj : ¬ J.schur ∣ J.cornerPolynomial := by
    intro hh
    exact hjc (dvd_mul_of_dvd_right hh _)
  have hWs : ¬ cellSchur Y hY.1 ∣ W.cornerPolynomial := by
    intro hf
    obtain ⟨w, hw⟩ := hf
    apply honce
    refine ⟨(positionedUpperExterior hr hs).cornerPolynomial * w, ?_⟩
    change K.cornerPolynomial = _
    rw [positioned_anchor_corner_factor hr hK hJ hKc hs he, hown]
    change _ * (_ * W.cornerPolynomial) = _
    rw [hw]
    ring
  have hWc : ¬ cellSchur Y hY.1 ∣ W.cornerCoefficient := by
    intro hd
    change cellSchur Y hY.1 ∣ (-1 : CompleteRing) ^ _ * W.cornerPolynomial at hd
    rcases (irreducible_cellSchur hY).prime.dvd_mul.mp hd with hsign | hw
    · exact (irreducible_cellSchur hY).1
        (isUnit_of_dvd_unit hsign (isUnit_one.neg.pow _))
    · exact hWs hw
  have hLreg : ¬ cellSchur Y hY.1 ∣ L.cornerCoefficient := by
    intro hd
    change cellSchur Y hY.1 ∣ (positionedLowerCap hr hK hJ he).cornerCoefficient at hd
    rw [positioned_lower_cap_corner_factor hr hK hJ he] at hd
    exact ((irreducible_cellSchur hY).prime.dvd_mul.mp hd).elim
      (fun hh => hjc (hown.symm ▸ hh)) hWc
  have hjr := (c.residueMap_ne_zero_iff J.cornerPolynomial).2 (by simpa only [hown] using hj)
  have hu : c.residueMap U.schur ≠ 0 := by
    intro hh
    have hx := positioned_anchor_residue_factor c hr hK hJ hKc hs he hown
    change _ * _ = c.residueMap U.schur * _ at hx
    rw [hh, zero_mul] at hx
    exact (mul_ne_zero (whole_residue_ne_of_top_lt c K hKc hbig) hjr) hx
  have hfactor {m : ℕ} (D : BetaDiagram (m + 1)) (hn : IsNorm D) (hc : D.Connected) :
      c.residueMap (splice K D hK hn).schur =
        (c.residueMap U.schur / c.residueMap J.cornerPolynomial) *
          c.residueMap (splice L D hLn hn).schur := by
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hjr).2 (positioned_anchor_residue_factor_splice c hr hK hn hJ
      hKc hc hs he hown)
  exact literal_head_of_condensed_residue_ratio c K L A B hK hLn hA hB hAc hBc ha hb
    hLtop hLreg (div_ne_zero hu hjr) (hfactor A hA hAc) (hfactor B hB hBc) h

/-- Beyond the common literal anchor horizon, a reflected first discrepancy
cannot be regular on the opposite original. Thus no discrepancy is possible
in the interval where that opposite original is still regular. -/
theorem original_selected_discrepancy_impossible {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P Q : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hsmallP : ∀ C ∈ edgeComponents (diagramInterior P.cells),
      C ≠ interiorBlockCells P b.val.val → span C < (c.top : ℕ))
    (hsmallQ : ∀ C ∈ edgeComponents (diagramInterior Q.cells),
      C ≠ interiorBlockCells Q d.val.val → span C < (c.top : ℕ))
    {a k : ℕ}
    (ha : P.zeta (interiorBlockLast P b.val.val).castSucc = (a : ℤ))
    (hb : Q.zeta (interiorBlockLast Q d.val.val).castSucc = (a : ℤ))
    (hspan : SkewGluing.span P.cells = SkewGluing.span Q.cells)
    (horizon : SkewGluing.span P.cells - a < k) (hanchor : (c.top : ℕ) < k) (hk : k < a)
    (hbefore : ∀ j < k, (cellPhysicalCoframe (SkewGluing.rotate P.cells)).coeff j =
      (cellPhysicalCoframe (SkewGluing.rotate Q.cells)).coeff j)
    (hne : (cellPhysicalCoframe (SkewGluing.rotate P.cells)).coeff k ≠
      (cellPhysicalCoframe (SkewGluing.rotate Q.cells)).coeff k)
    (hopp : (cellPhysicalCoframe (SkewGluing.rotate P.cells)).coeff k -
      (cellPhysicalCoframe (SkewGluing.rotate Q.cells)).coeff k =
      -((cellPhysicalCoframe P.cells).coeff k - (cellPhysicalCoframe Q.cells).coeff k)) :
    False := by
  obtain ⟨R, ht, hbig, u, v, A, B, z, w, hA, hB, hAc, hBc, _, _, _, _, hAt, hBt, hne', hratio⟩ :=
    original_selected_discrepancy_ratio c P Q b d hP hQ hsmallP hsmallQ ha hb
      hspan horizon hanchor hk hbefore hne hopp
  obtain ⟨s, a', J, z', hJ, hJc, hown, htop, hz, hr, hs, he⟩ :=
    selected_native_block_in_incoming_cap c P b R (by rwa [ha])
  exact hne' (literal_head_of_singular_cap_ratio c R.cap J A B R.norm hJ hA hB
    R.connected hJc hAc hBc hr hs he hown htop hz hbig
    (incoming_cap_selected_prime_square_not_dvd P hP R) hAt hBt hratio)

/-- A common literal tail containing the selected block returns the full
original profile. `htail` is the complete reflected band of that tail,
including its boundary coefficient. The opposite margin is unbounded. -/
theorem original_eq_of_single_anchor_tail {Y : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) {n : ℕ} (P Q : Profile n)
    (b : OriginalSelectedBlocks (hD := hY) P) (d : OriginalSelectedBlocks (hD := hY) Q)
    (hP : originalSelectedCount (hD := hY) P = 1)
    (hQ : originalSelectedCount (hD := hY) Q = 1)
    (hsmallP : ∀ C ∈ edgeComponents (diagramInterior P.cells),
      C ≠ interiorBlockCells P b.val.val → span C < (c.top : ℕ))
    (hsmallQ : ∀ C ∈ edgeComponents (diagramInterior Q.cells),
      C ≠ interiorBlockCells Q d.val.val → span C < (c.top : ℕ))
    {a : ℕ}
    (ha : P.zeta (interiorBlockLast P b.val.val).castSucc = (a : ℤ))
    (hb : Q.zeta (interiorBlockLast Q d.val.val).castSucc = (a : ℤ))
    (hwhole : SkewGluing.cellSchur P.cells = SkewGluing.cellSchur Q.cells)
    (hdepth : (c.top : ℕ) ≤ SkewGluing.span P.cells - a)
    (htail : ∀ j ≤ SkewGluing.span P.cells - a,
      (cellPhysicalCoframe (SkewGluing.rotate P.cells)).coeff j =
      (cellPhysicalCoframe (SkewGluing.rotate Q.cells)).coeff j) :
    P.cells = Q.cells := by
  let R : SkewGluing.Profile n := ⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩
  let S : SkewGluing.Profile n := ⟨Q.r, Q.g, Q.r_pos, Q.g_lt_castSucc, Q.g_lt_succ⟩
  have hPc : SkewGluing.IsConnectedSkew P.cells := R.isConnectedSkew_cells
  have hQc : SkewGluing.IsConnectedSkew Q.cells := S.isConnectedSkew_cells
  have hspan := SkewGluing.span_eq_of_cellSchur_eq hPc hQc hwhole
  have hprof : SkewGluing.cellProfile P.cells = SkewGluing.cellProfile Q.cells := by
    by_contra hne
    obtain ⟨k, hhor, hhalf, hbefore, hdiff, hopp⟩ :=
      coframe_discrepancy_beyond_anchor_tail hPc hQc hwhole htail hne
    have hdiff' : (cellPhysicalCoframe (SkewGluing.rotate P.cells)).coeff k ≠
        (cellPhysicalCoframe (SkewGluing.rotate Q.cells)).coeff k := by
      intro h
      exact hdiff (by simpa only [h, sub_self, neg_zero, sub_eq_zero] using hopp)
    exact original_selected_discrepancy_impossible c P Q b d hP hQ hsmallP hsmallQ ha hb
      hspan hhor (by omega) (by omega) (fun j hj => (hbefore j hj).2) hdiff'
      (by rw [hopp, neg_neg])
  change SkewGluing.cellProfile R.cells = SkewGluing.cellProfile S.cells at hprof
  rw [SkewGluing.cellProfile_cells, SkewGluing.cellProfile_cells] at hprof
  exact congrArg (fun v : Σ r, SkewGluing.Profile r => v.2.cells) hprof

private theorem other_normalized_components_lt {Y F A : Diagram} {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (hF : IsConnectedSkew F)
    (hA : A ∈ edgeComponents (diagramInterior F))
    (hf : cellSchur Y hY.1 = cellSchur A (isSkew_component hF.1.interior hA))
    (hsmall : ∀ C ∈ edgeComponents (diagramInterior F), C ≠ A → span C < (c.top : ℕ))
    {n : ℕ} (P : Profile n) (b : OriginalSelectedBlocks (hD := hY) P)
    (hcount : originalSelectedCount (hD := hY) P = 1)
    {v : ℤ × ℤ} (hv : F = translate v P.cells) :
    ∀ C ∈ edgeComponents (diagramInterior P.cells),
      C ≠ interiorBlockCells P b.val.val → span C < (c.top : ℕ) := by
  classical
  have hA' : A ∈ edgeComponents (diagramInterior (translate v P.cells)) := hv ▸ hA
  have hf' : cellSchur Y hY.1 = cellSchur A
      (isSkew_component (isSkew_translate v P.isConnectedSkew_cells.1).interior hA') := hf
  obtain ⟨d, hd⟩ := exists_originalSelectedBlock_of_translated_component P v A hA' hf'
  have hs : Subsingleton (OriginalSelectedBlocks (hD := hY) P) := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    change originalSelectedCount (hD := hY) P ≤ 1
    omega
  rw [hs.allEq d b] at hd
  intro C hC hne
  have hm : translate v C ∈ edgeComponents (diagramInterior F) := by
    rw [hv, interior_translate, edgeComponents_translate]
    exact Finset.mem_image_of_mem _ hC
  have hh : translate v C ≠ A := by
    intro e
    apply hne
    have he := congrArg (CornerGluing.translate (-v)) (e.trans hd.symm)
    simpa only [CornerGluing.translate_translate, neg_add_cancel, CornerGluing.translate_zero] using he
  simpa only [span_translate] using hsmall (translate v C) hm hh

set_option maxHeartbeats 1500000 in
/-- The actual equal-whole cell diagrams agree up to translation once they
share a literal closed tail containing their sole selected component. No
chart, bound on the other margin, or assumed first-head pole is required. -/
theorem literal_original_of_single_anchor_tail {F H A B Y : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) {hY : IsConnectedSkew Y}
    (c : SelectedCoordinate Y hY) (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    (hA : A ∈ edgeComponents (diagramInterior F)) (hB : B ∈ edgeComponents (diagramInterior H))
    (hf : cellSchur Y hY.1 = cellSchur A (isSkew_component hF.1.interior hA))
    (hg : cellSchur Y hY.1 = cellSchur B (isSkew_component hH.1.interior hB))
    (hsmallF : ∀ C ∈ edgeComponents (diagramInterior F), C ≠ A → span C < (c.top : ℕ))
    (hsmallH : ∀ C ∈ edgeComponents (diagramInterior H), C ≠ B → span C < (c.top : ℕ))
    {a : ℕ} (ha : 0 < a) (haN : a < span F)
    (hposA : minContent A = minContent F + a) (hposB : minContent B = minContent H + a)
    (hdepth : (c.top : ℕ) ≤ span F - a)
    (hwords : ∀ k : ℤ, (a : ℤ) ≤ k → k ≤ (span F : ℤ) →
      SkewGluing.Xw F k = SkewGluing.Xw H k ∧ SkewGluing.Yw F k = SkewGluing.Yw H k) :
    ∃ w : ℤ × ℤ, H = SkewGluing.translate w F := by
  have hN := SkewGluing.span_eq_of_cellSchur_eq hF hH hwhole
  have ht : ∀ j ≤ span F - a, (cellPhysicalCoframe (SkewGluing.rotate F)).coeff j =
      (cellPhysicalCoframe (SkewGluing.rotate H)).coeff j := fun j hj =>
    coframe_band_of_literal_anchor_tail hF hH hN hA hB ha haN hposA hposB hwords hj
  obtain ⟨n, P, b, v, _, hv, _, hP, _, hPa, _⟩ :=
    normalized_single_anchor_frame hF c hA hf hsmallF
  obtain ⟨m, Q, d, w, _, hw, _, hQ, _, hQa, _⟩ :=
    normalized_single_anchor_frame hH c hB hg hsmallH
  have hSch : SkewGluing.cellSchur P.cells = SkewGluing.cellSchur Q.cells := by
    have hv' : F = SkewGluing.translate v P.cells := hv
    have hw' : H = SkewGluing.translate w Q.cells := hw
    simpa only [hv', hw', SkewGluing.cellSchur_translate] using hwhole
  have hPc : SkewGluing.IsConnectedSkew P.cells := P.isConnectedSkew_cells
  have hQc : SkewGluing.IsConnectedSkew Q.cells := Q.isConnectedSkew_cells
  let R : SkewGluing.Profile n := ⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩
  let S : SkewGluing.Profile m := ⟨Q.r, Q.g, Q.r_pos, Q.g_lt_castSucc, Q.g_lt_succ⟩
  have hnm := SkewGluing.cellProfile_fst_eq_of_cellSchur_eq hPc hQc hSch
  change (SkewGluing.cellProfile R.cells).1 = (SkewGluing.cellProfile S.cells).1 at hnm
  rw [SkewGluing.cellProfile_cells, SkewGluing.cellProfile_cells] at hnm
  change n = m at hnm
  subst m
  have hAp : P.zeta (interiorBlockLast P b.val.val).castSucc = (a : ℤ) := by rw [hPa, hposA]; ring
  have hBp : Q.zeta (interiorBlockLast Q d.val.val).castSucc = (a : ℤ) := by rw [hQa, hposB]; ring
  have htail : ∀ j ≤ span P.cells - a,
      (cellPhysicalCoframe (SkewGluing.rotate P.cells)).coeff j =
      (cellPhysicalCoframe (SkewGluing.rotate Q.cells)).coeff j := by
    intro j hj
    have h := ht j (by simpa only [hv, span_translate] using hj)
    have hv' : F = SkewGluing.translate v P.cells := hv
    have hw' : H = SkewGluing.translate w Q.cells := hw
    have hl : cellPhysicalCoframe (SkewGluing.rotate F) =
        cellPhysicalCoframe (SkewGluing.rotate P.cells) := by
      rw [hv', SkewGluing.rotate_translate_eq,
        cellPhysicalCoframe_translate (SkewGluing.isConnectedSkew_rotate hPc)]
    have hr : cellPhysicalCoframe (SkewGluing.rotate H) =
        cellPhysicalCoframe (SkewGluing.rotate Q.cells) := by
      rw [hw', SkewGluing.rotate_translate_eq,
        cellPhysicalCoframe_translate (SkewGluing.isConnectedSkew_rotate hQc)]
    rw [hl, hr] at h
    exact h
  have he := original_eq_of_single_anchor_tail c P Q b d hP hQ
    (other_normalized_components_lt c hF hA hf hsmallF P b hP hv)
    (other_normalized_components_lt c hH hB hg hsmallH Q d hQ hw) hAp hBp hSch
    (by
      change (c.top : ℕ) ≤ span P.cells - a
      simpa only [hv, span_translate] using hdepth) htail
  refine ⟨w - v, ?_⟩
  have hv' : F = SkewGluing.translate v P.cells := hv
  have hw' : H = SkewGluing.translate w Q.cells := hw
  rw [hw', hv', ← he, SkewGluing.translate_translate, sub_add_cancel]

end SkewAreaInduction
