/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/PrivateExtrema.lean (cited tensor)
import SkewRestorationTensor.CanonicalPhysicalStrips
import SkewRestorationTensor.CutTransfer
import SkewRestorationTensor.PrefixProjection

/-!
# Maximal upper entries in an actual cut window

At the greatest reach in a private window, every nonzero upper entry joins the two ends of
one positive component. Another row in its interior cannot support an entry of that reach.
This is the geometric exclusion used in `lem:propagation` before the extra-pulse calculation.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Domino PowerSeries NeutralContinuation ShiftContraction PropagationJoin
  CanonicalPropagationMeasurements LeadingAverages

/-- An internal profile interval is bounded by actual height-one cuts and strictly positive
above the weak baseline inside. -/
def PositiveBand {n : ℕ} (P : Profile n) (a b : ℕ) : Prop :=
  0 < a ∧ a < b ∧ b < Prof.span P ∧ heightB P.cells (a - 1) = 1 ∧
    heightB P.cells b = 1 ∧ ∀ k, a ≤ k → k < b → 1 < heightB P.cells k

/-- Two distinct positive components of equal length cannot have overlapping interiors. -/
theorem PositiveBand.not_overlap {n a b x y : ℕ} {P : Profile n}
    (hA : PositiveBand P a b) (hX : PositiveBand P x y) (hax : a < x) (hxb : x ≤ b) : False := by
  obtain ⟨_, _, _, _, _, pos⟩ := hA
  obtain ⟨_, _, _, hc, _, _⟩ := hX
  have he := pos (x - 1) (by omega) (by omega)
  rw [hc] at he
  exact (lt_irrefl _ he)

/-- At a greatest nonzero reach inside a two-cut window, the actual proper upper entry
is exactly a full component corner. All farther entries needed to undo the gauges either
lie in the same window or cross an outside cut. -/
theorem positive_band_of_maximal_window_entry {n lo hi U : ℕ} (P : Profile n)
    (hlo : lo < Prof.span P) (hhi : hi < Prof.span P)
    (left : heightB P.cells lo = 1) (right : heightB P.cells hi = 1)
    (far : let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
      ∀ i j : Fin (Prof.span P + 1), lo < i.val → j.val ≤ hi → U < j.val - i.val → Q i j = 0)
    {r c : Fin (Prof.span P + 1)} (hr : lo < r.val) (hc : c.val ≤ hi)
    (hU : 0 < U) (hreach : c.val - r.val = U)
    (hne : projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries r c ≠ 0) :
    PositiveBand P r.val c.val := by
  let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
  have hrc : r < c := Fin.lt_def.mpr (by omega)
  obtain ⟨a, b, ha, har, hcb, hb, ha1, hb1, hpos, _⟩ :=
    proper_entry_positive_component P (by omega) hrc (by omega) hne
  have hal : lo < a := by
    by_contra! he
    have hz := hpos lo he (by omega)
    rw [left] at hz
    exact (lt_irrefl _ hz)
  have hbh : b ≤ hi := by
    by_contra! he
    have hz := hpos hi (by omega) he
    rw [right] at hz
    exact (lt_irrefl _ hz)
  let i : Fin (Prof.span P + 1) := ⟨a, by omega⟩
  let j : Fin (Prof.span P + 1) := ⟨b, by omega⟩
  have hi' : i.val = a := rfl
  have hj' : j.val = b := rfl
  have e : b - a = U := by
    by_contra! he
    have above : U < b - a := by omega
    have corner := proper_component_corner_law P i j ha (Fin.lt_def.mpr (by omega)) hb ha1 hb1 hpos
    have hg := proper_inverse_eq_projection_at_maximal_crossing P (p := a)
      (r := i) (c := j) (by omega) (by omega) (by
        intro r' c' hr' hc' hfar
        by_cases hrl : r'.val ≤ lo
        · exact proper_proj_crossing_zero P hlo left hrl (by omega)
        · by_cases hch : hi < c'.val
          · exact proper_proj_crossing_zero P hhi right (by omega) hch
          · exact far r' c' (by omega) (by omega) (by omega))
    have hQ : Q i j = 0 := far i j hal hbh above
    obtain ⟨k, R, hR, hval⟩ := corner
    have hχ : coeff (Prof.span R)
        (valueV (Prof.span R) (Prof.properPaddedInverse R) jtSeries) ≠ 0 :=
      (borderChi_eq_coeff (H := jtSeries) (Prof.properPaddedInverse R)) ▸
        Prof.borderChi_properPaddedInverse_ne_zero R
    exact (inv_ne_zero hχ) (hval.symm.trans (hg.trans hQ))
  have e₁ : a = r.val := by omega
  have e₂ : b = c.val := by omega
  change PositiveBand P r.val c.val
  rw [← e₁, ← e₂]
  exact ⟨ha, by omega, hb, ha1, hb1, hpos⟩

/-- A row strictly inside a greatest component has zero at the same reach. If its column
has crossed the upper cut the zero follows directly from cut transfer. -/
theorem maximal_private_entry_zero_from_interior {n lo hi U : ℕ} (P : Profile n)
    (hlo : lo < Prof.span P) (hhi : hi < Prof.span P)
    (left : heightB P.cells lo = 1) (right : heightB P.cells hi = 1)
    (far : let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
      ∀ i j : Fin (Prof.span P + 1), lo < i.val → j.val ≤ hi → U < j.val - i.val → Q i j = 0)
    {r c x y : Fin (Prof.span P + 1)} (hr : lo < r.val) (hc : c.val ≤ hi)
    (hU : 0 < U) (hreach : c.val - r.val = U) (hxy : y.val - x.val = U)
    (hinside : r.val < x.val ∧ x.val ≤ c.val)
    (hne : projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries r c ≠ 0) :
    projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries x y = 0 := by
  by_cases hyr : y.val ≤ hi
  · by_contra! he
    have original := positive_band_of_maximal_window_entry P hlo hhi left right far hr hc hU hreach
      hne
    exact original.not_overlap
      (positive_band_of_maximal_window_entry P hlo hhi left right far (by omega) hyr hU hxy he)
      hinside.1 hinside.2
  · exact proper_proj_crossing_zero P hhi right (hinside.2.trans hc) (by omega)

private theorem entry_eq_fin {N : ℕ} (C : Block LambdaField N) (i j : Fin (N + 1)) :
    entry C i.val j.val = C i j := by
  have hi : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ N := by have := i.isLt; omega
  have hj : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) ≤ N := by have := j.isLt; omega
  simp only [entry, dite_eq_left hi, dite_eq_left hj, Int.toNat_natCast, Fin.eta]

private theorem first_row_far_zero {N p w U : ℕ} {C : Block LambdaField N}
    (strip : StripRules C p w) (bound : ReachBound C p U)
    {i j : Fin (N + 1)} (hi : i.val < p) (hj : U < j.val - i.val) : C i j = 0 := by
  rw [← entry_eq_fin C i j]
  by_cases hjp : j.val < p
  · have he := bound (j.val - (i.val : ℤ)) (by omega) (j.val : ZMod p)
    rwa [reach, ZMod.val_natCast_of_lt hjp,
      show ((j.val : ℤ) - (j.val - (i.val : ℤ))) = i.val by ring] at he
  · rw [strip.backstep _ _ (by have := i.isLt; omega) (by omega) (by have := j.isLt; omega)]
    rw [entry, dite_eq_right (by omega)]

/-- Right multiplication by a unit of constant coefficient one preserves the greatest upper
entries exactly and does not create an entry at a greater reach. -/
theorem first_period_upper_of_mulMat {N p w U : ℕ} {C : Block LambdaField N}
    (strip : StripRules C p w) (bound : ReachBound C p U) (W : LambdaField⟦X⟧)
    (hW : constantCoeff W = 1) {i j : Fin (N + 1)} (hi : i.val < p) (hij : i.val ≤ j.val)
    (hreach : U ≤ j.val - i.val) :
    (C * mulMat N W) i j = C i j := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [mulMat_apply, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      hW, mul_one]
  · intro k _ hk
    have hne : k.val ≠ j.val := fun h => hk (Fin.ext h)
    by_cases h : k.val < j.val
    · rw [mulMat_apply, ite_eq_right (by omega), mul_zero]
    · have hfar : U < k.val - i.val := by omega
      rw [first_row_far_zero strip bound hi hfar, zero_mul]
  · simp

/-- Greatest compensated upper entries in the private part of a canonical first period
come from whole proper components. A second row strictly inside the component has zero
at that reach, including when its column crosses the period cut. -/
theorem canonical_private_extreme_zero {B : Diagram} {χ : Chart} {k U : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hp : χ.period = k + 1) (hD : span χ.D = 2)
    (S T : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData χ.ω.width S) (hT : HeadData χ.ω.width T)
    (hL : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hproper : S.U = (properReading (cellProfile B).2).signal)
    (hW : constantCoeff (cyclicReadingWeight S T) = 1) (hU : 0 < U) :
    let P := (cellProfile B).2
    let N := Prof.span P
    let hmod : N % (k + 1) = χ.ω.width := by
      have hN := domino_chart_profile_span hB hχ hch hp hD
      have hw : χ.ω.width < k + 1 := (chart_numerics hp.symm hχ).2.2.2.1
      change Prof.span (cellProfile B).2 % (k + 1) = χ.ω.width
      rw [hN]
      simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
    let C := (canonicalFiniteReading S hS hmod).compensated (canonicalFiniteReading T hT hmod)
    ReachBound C (k + 1) U →
      ∀ r c : Fin (N + 1), χ.ω.width < r.val → c.val < k + 1 →
        c.val - r.val = U → C r c ≠ 0 →
        ∀ x y : Fin (N + 1), r.val < x.val → x.val ≤ c.val → y.val - x.val = U → C x y = 0 := by
  let P := (cellProfile B).2
  let N := Prof.span P
  let p := k + 1
  let w := χ.ω.width
  have hN : N = twoCopySpan p w := domino_chart_profile_span hB hχ hch hp hD
  have hw : w < p := (chart_numerics hp.symm hχ).2.2.2.1
  have hmod : N % p = w := by rw [hN]; simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
  let F := canonicalFiniteReading S hS hmod
  let G := canonicalFiniteReading T hT hmod
  let C := F.compensated G
  change ReachBound C p U → _
  intro bound r c hr hc hreach hne x y hrx hxc hxy
  change C x y = 0
  let Q := projOp N (Prof.properPaddedInverse P) jtSeries
  have strip := canonical_compensated_stripRules S T hS hT hmod
  have hH : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have eC (i j : Fin (N + 1)) (hi : i.val < p) (hij : U ≤ j.val - i.val) :
      F.projection i j = C i j := by
    rw [Reading.projection_eq_compensated_mul_weight F G hH]
    exact first_period_upper_of_mulMat strip bound (F.weight G) hW hi (by omega) hij
  have eQ (i j : Fin (N + 1)) (hlo : 0 < i.val) (hip : i.val < p) (hjp : j.val < p) :
      Q i j = F.projection i j := by
    let i' : Fin p := ⟨i.val, hip⟩
    let j' : Fin p := ⟨j.val, hjp⟩
    have e := chart_canonical_positive_head hB hχ hch hp hD S hS hL hproper i' j' hlo
    rw [chartRankMatrix_eq_actual_prefix, sub_sub_cancel] at e
    exact e
  have hloc : w < N := by dsimp [twoCopySpan] at hN; omega
  have hip : k < N := by dsimp [twoCopySpan, p] at hN; omega
  have hleft : heightB P.cells w = 1 := by
    rw [diagram_profile_height B hB]
    have hN' : span B = 2 * p + w := by
      simpa only [hD] using (chart_numerics_of_isChartOf hp.symm hχ hch).1
    have hfacts := chart_facts hB hχ hch hp rfl (chart_numerics hp.symm hχ).2.1
      (M := 2) le_rfl hw hN'
    have he := hfacts.2.2.2.2 0 (by omega)
    have hbase : heightB χ.D 0 = 1 := (closedWord_wordX_wordY hχ.1).height_first
    have es := he.1.symm
    rw [zero_mul, zero_add, hbase] at es
    exact es
  have hright : heightB P.cells k = 1 := (profile_chart_cut hB hχ hch hp).2.1
  have far (i j : Fin (N + 1)) (hi : w < i.val) (hj : j.val ≤ k) (hf : U < j.val - i.val) :
      Q i j = 0 := by
    rw [eQ i j (by omega) (by omega) (by omega), eC i j (by omega) hf.le]
    exact first_row_far_zero strip bound (by omega) hf
  by_cases hyp : y.val < p
  · have hrc : Q r c ≠ 0 := by
      rw [eQ r c (by omega) (by omega) hc, eC r c (by omega) hreach.ge]
      exact hne
    have e := maximal_private_entry_zero_from_interior P hloc hip hleft hright far hr
      (by omega) hU hreach hxy ⟨hrx, hxc⟩ hrc
    change Q x y = 0 at e
    rwa [eQ x y (by omega) (by omega) hyp, eC x y (by omega) hxy.ge] at e
  · have hx : x.val < k + 1 := hxc.trans_lt hc
    have hxN : (x.val : ℤ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ x.isLt
    have hyN : (y.val : ℤ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ y.isLt
    have hy : (↑(k + 1 : ℕ) : ℤ) ≤ (y.val : ℤ) := by change ¬ y.val < k + 1 at hyp; omega
    have he := strip.backstep (x.val : ℤ) (y.val : ℤ) hxN hy hyN
    rw [← entry_eq_fin C x y, he, entry, dite_eq_right (by omega)]

/-- The extra top-reach pulse excludes an opening strictly below the least active shift.
The third midpoint coefficient is zero if the row at that shift would overlap the chosen
maximal component. The differentiated coefficient is above the leading reach. -/
theorem extra_pulse_forces_private_opening {N p w h U x a : ℕ} [NeZero p]
    {Z S : Block LambdaField N}
    (hN : N = 2 * p + w) (hw : w < p) (hx : x < p) (ha : 0 < a) (hℓ : h + x < U)
    (hend : a + U < p)
    (zRules : StripRules Z p w) (sRules : StripRules S p w)
    (zBound : ReachBound Z p h) (sBound : ReachBound S p U)
    (zSign : AntidiagonalSign Z (-1)) (sSign : AntidiagonalSign S 1)
    (active : reach Z p h ((h : ZMod p) + x) ≠ 0)
    (top : reach S p U ((a : ZMod p) + U) ≠ 0)
    (δ : ℕ → LambdaField →+ LambdaField) (scalar : ℕ → LambdaField)
    (extra : a < x →
      reach Z p h (h + x - a : ℕ) = 0 ∧
      reach S p U ((x : ZMod p) + U) = 0 ∧
      OrderedReadout Z S p h U 0 1 {((h + x - a : ℕ) : ZMod p)} δ scalar) :
    x ≤ a := by
  by_contra! hax
  obtain ⟨z0, s0, obs⟩ := extra hax
  let i := h + x - a
  let j := a + U
  have hip : i < p := by dsimp [i]; omega
  have hjp : j < p := hend
  have hiU : i < U := by dsimp [i]; omega
  have hiVal : ((i : ZMod p).val) = i := ZMod.val_natCast_of_lt hip
  have hjVal : ((j : ZMod p).val) = j := ZMod.val_natCast_of_lt hjp
  have q := obs 0 (Nat.zero_le _) (i : ZMod p) rfl (j : ZMod p)
  dsimp only at q
  rw [hiVal, hjVal] at q
  have above : (h : ℤ) < h + U - (0 : ℕ) - i := by omega
  rw [zBound _ above, map_zero, mul_zero, add_zero] at q
  have hfit (u : ℕ) (hu : u < p) (n : ℕ) (hn : n ≤ 0) : ReachFits p w (u - n : ℤ) :=
    ⟨by omega, by omega⟩
  have eh : h < p := by omega
  have eU : U < p := by omega
  have out : (i : ℤ) + j - h - U = x := by
    dsimp [i, j]
    omega
  have ec := ordered_coefficient zRules sRules hN hw zBound sBound zSign sSign (one_mul 1)
    (i := i) (j := j) (by omega) (by omega) 0 (by omega) (hfit h eh) (hfit U eU)
  simp only [Nat.cast_zero, add_zero] at q ec
  rw [q] at ec
  let k := (w : ZMod p) - x
  have ek : thirdPhase p w h U 0 i j = k := by
    have hsum : (i : ZMod p) + j = (h : ZMod p) + U + x := by
      have ht : i + j = h + U + x := by dsimp [i, j]; omega
      simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod p)) ht
    simp only [thirdPhase, k, Int.cast_natCast, Nat.cast_zero, sub_zero]
    linear_combination -hsum
  rw [ek] at ec
  have hiS : reach S p U (i : ZMod p) = 0 := by
    rw [reach, hiVal, entry, dite_eq_right (by omega)]
  have hSk : reach S p U k = 0 := by
    have e := reach_reflection sRules hN sSign (t := (U : ℤ)) (by omega) (by omega)
      ((x : ZMod p) + U)
    rw [Int.cast_natCast, show (w : ZMod p) + U - ((x : ZMod p) + U) = k by dsimp [k]; abel,
      s0, mul_zero] at e
    exact e
  have hkF : reach Z p h k = -reach Z p h ((h : ZMod p) + x) := by
    have e := reach_reflection zRules hN zSign (t := (h : ℤ)) (by omega) (by omega)
      ((h : ZMod p) + x)
    rw [Int.cast_natCast, show (w : ZMod p) + h - ((h : ZMod p) + x) = k by dsimp [k]; abel,
      neg_one_mul] at e
    exact e
  have hz0 : reach Z p h (i : ZMod p) = 0 := z0
  have hsj : reach S p U (j : ZMod p) ≠ 0 := by simpa [j, Nat.cast_add] using top
  simp only [orderedContraction, costList, Finset.sum_range_one, Nat.cast_zero, sub_zero,
    Nat.sub_self, hiS, mul_zero, hSk, zero_add, hz0] at ec
  have hk : reach Z p h k ≠ 0 := by rw [hkF]; exact neg_ne_zero.mpr active
  exact (mul_ne_zero hk hsj) ec.symm

/-- The interior-zero conclusion in the exact phase coordinates of the measured contractions.
A phase that wraps beyond the first input period has a padded negative output. -/
theorem canonical_private_extreme_phase_zero {B : Diagram} {χ : Chart} {k U a x : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hp : χ.period = k + 1) (hD : span χ.D = 2)
    (S T : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData χ.ω.width S) (hT : HeadData χ.ω.width T)
    (hL : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hproper : S.U = (properReading (cellProfile B).2).signal)
    (hW : constantCoeff (cyclicReadingWeight S T) = 1) (hU : 0 < U)
    (ha : χ.ω.width < a) (hend : a + U < k + 1) (hx : a < x) (hxc : x ≤ a + U) :
    let N := Prof.span (cellProfile B).2
    let hmod : N % (k + 1) = χ.ω.width := by
      have hN := domino_chart_profile_span hB hχ hch hp hD
      have hw : χ.ω.width < k + 1 := (chart_numerics hp.symm hχ).2.2.2.1
      change Prof.span (cellProfile B).2 % (k + 1) = χ.ω.width
      rw [hN]
      simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
    let C := (canonicalFiniteReading S hS hmod).compensated (canonicalFiniteReading T hT hmod)
    ReachBound C (k + 1) U →
      reach C (k + 1) U ((a : ZMod (k + 1)) + U) ≠ 0 →
      reach C (k + 1) U ((x : ZMod (k + 1)) + U) = 0 := by
  let P := (cellProfile B).2
  let p := k + 1
  let N := Prof.span P
  let w := χ.ω.width
  have hN : N = twoCopySpan p w := domino_chart_profile_span hB hχ hch hp hD
  have hw : w < p := (chart_numerics hp.symm hχ).2.2.2.1
  have hmod : N % p = w := by rw [hN]; simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
  let C := (canonicalFiniteReading S hS hmod).compensated (canonicalFiniteReading T hT hmod)
  change ReachBound C p U → reach C p U ((a : ZMod p) + U) ≠ 0 →
    reach C p U ((x : ZMod p) + U) = 0
  intro bound top
  have hpN : p ≤ N := by dsimp [twoCopySpan] at hN; omega
  have ex (b : ℕ) (hb : b + U < p) :
      reach C p U ((b : ZMod p) + U) =
        C ⟨b, by omega⟩ ⟨b + U, by omega⟩ := by
    rw [← Nat.cast_add, reach, ZMod.val_natCast_of_lt hb,
      show ((b + U : ℕ) : ℤ) - U = (b : ℤ) by rw [Nat.cast_add, add_sub_cancel_right]]
    exact entry_eq_fin C ⟨b, by omega⟩ ⟨b + U, by omega⟩
  by_cases hy : x + U < p
  · rw [ex a hend] at top
    rw [ex x hy]
    let i : Fin (N + 1) := ⟨a, by omega⟩
    let j : Fin (N + 1) := ⟨a + U, by omega⟩
    let i' : Fin (N + 1) := ⟨x, by omega⟩
    let j' : Fin (N + 1) := ⟨x + U, by omega⟩
    exact canonical_private_extreme_zero hB hχ hch hp hD S T hS hT hL hproper hW hU bound
      i j ha hend (Nat.add_sub_cancel_left a U) top i' j' hx hxc (Nat.add_sub_cancel_left x U)
  · have hy' : x + U - p < p := by omega
    have he : ((x + U : ℕ) : ZMod p).val = x + U - p := by
      rw [ZMod.val_natCast, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hy']
    rw [← Nat.cast_add, reach, he, entry, dite_eq_right (by omega)]

private theorem physicalReach_add {N p : ℕ} (C D : Block LambdaField N) (t : ℤ) (j : ZMod p) :
    reach (C + D) p t j = reach C p t j + reach D p t j := by
  unfold reach entry
  split_ifs <;> simp

private theorem physicalReach_sub {N p : ℕ} (C D : Block LambdaField N) (t : ℤ) (j : ZMod p) :
    reach (C - D) p t j = reach C p t j - reach D p t j := by
  unfold reach entry
  split_ifs <;> simp

private theorem physicalReach_smul {N p : ℕ} (a : LambdaField) (C : Block LambdaField N)
    (t : ℤ) (j : ZMod p) : reach (a • C) p t j = a * reach C p t j := by
  unfold reach entry
  split_ifs <;> simp [smul_eq_mul]

/-- Beyond both leading reaches, either individual forward reading gives the actual midpoint
entry. This needs only the paired sum, not termwise agreement of the strips. -/
theorem midpoint_reach_eq_source {N p h b : ℕ} {C C' E E' : Block LambdaField N}
    (sum : C + C' = E + E') (Z : ReachBound (C - E) p h) (Y : ReachBound (C - E') p b)
    {t : ℤ} (ht : (h : ℤ) < t) (ht' : (b : ℤ) < t) (j : ZMod p) :
    reach ((2 : LambdaField)⁻¹ • (C + C')) p t j = reach C p t j := by
  have z := Z t ht j
  have y := Y t ht' j
  have s := congrArg (fun A => reach A p t j) sum
  simp only [physicalReach_sub] at z y
  simp only [physicalReach_add] at s
  rw [physicalReach_smul, physicalReach_add]
  rw [show reach C' p t j = reach C p t j by linear_combination s - z - y,
    ← two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]

private theorem centered_grid_value {p q h : ℕ} [NeZero p] {F : ℕ → ZMod p → LambdaField}
    (hqp : q ∣ p) (mean0 : means hqp F 0 (reduction hqp (h : ZMod p)) = 0)
    {n : ℕ} (hn : q ∣ n) :
    F 0 ((h : ZMod p) + n) = remainder hqp F 0 ((h : ZMod p) + n) := by
  have hz : reduction hqp (n : ZMod p) = 0 :=
    (reduction_natCast hqp n).trans ((ZMod.natCast_eq_zero_iff n q).mpr hn)
  unfold remainder fiberResidual
  rw [map_add, hz, add_zero]
  change F 0 ((h : ZMod p) + n) = F 0 ((h : ZMod p) + n) -
    means hqp F 0 (reduction hqp (h : ZMod p))
  rw [mean0, sub_zero]

/-- The two reflected openings at a large greatest reach are at least the least active
shift. The top-step period is needed only to put the output opening of each nonzero
midpoint entry on the leading grid. All extra-pulse identities use the actual Hall readout. -/
theorem canonical_greatest_reach_bound {B : Diagram} {χ : Chart} {k q h b U x : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hp : χ.period = k + 1) (hD : span χ.D = 2)
    (S T : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData χ.ω.width S) (hT : HeadData χ.ω.width T)
    (hL : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hproper : S.U = (properReading (cellProfile B).2).signal)
    (hW : constantCoeff (cyclicReadingWeight S T) = 1)
    (hqp : q ∣ k + 1) (qx : q ∣ x)
    (hx : x < k + 1) (hb : b < U) (hlw : χ.ω.width < U) (hlx : h + x < U)
    (hU : U < k + 1) :
    let p := k + 1
    let w := χ.ω.width
    let N := Prof.span (cellProfile B).2
    let hmod : N % p = w := by
      change Prof.span (cellProfile B).2 % (k + 1) = χ.ω.width
      rw [domino_chart_profile_span hB hχ hch hp hD]
      simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt (chart_numerics hp.symm hχ).2.2.2.1]
    let C := (canonicalFiniteReading S hS hmod).compensated (canonicalFiniteReading T hT hmod)
    let C' := (canonicalFiniteReading T hT hmod).compensated (canonicalFiniteReading S hS hmod)
    ∀ E E' : Block LambdaField N,
      PulseReadouts (cyclicReadingWeight S T) C C' E E' →
      turn C = C' → turn E = E' → StripRules E p w →
      ReachBound C p U → ReachBound (C - E) p h → ReachBound (C - E') p b →
      means hqp (costList (C - E) p h) 0 (reduction hqp (h : ZMod p)) = 0 →
      remainder hqp (costList (C - E) p h) 0 ((h : ZMod p) + x) ≠ 0 →
      (∀ n, 0 < n → n < x →
        remainder hqp (costList (C - E) p h) 0 ((h : ZMod p) + n) = 0) →
      let M := ((2 : LambdaField)⁻¹) • (C + C')
      (∃ j : ZMod p, reach M p U j ≠ 0) →
      (∀ j : ZMod p, reach M p U j ≠ 0 → q ∣ j.val - U) →
      U + 2 * x ≤ p + w := by
  let p := k + 1
  let w := χ.ω.width
  let N := Prof.span (cellProfile B).2
  have hN : N = twoCopySpan p w := domino_chart_profile_span hB hχ hch hp hD
  have hw : w < p := (chart_numerics hp.symm hχ).2.2.2.1
  have hmod : N % p = w := by rw [hN]; simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw]
  let C := (canonicalFiniteReading S hS hmod).compensated (canonicalFiniteReading T hT hmod)
  let C' := (canonicalFiniteReading T hT hmod).compensated (canonicalFiniteReading S hS hmod)
  dsimp only
  intro E E' obs tC tE eRules cBound zBound yBound mean0 active least jExists outputGrid
  let Z := C - E
  let M := ((2 : LambdaField)⁻¹) • (C + C')
  let _ : NeZero p := ⟨by omega⟩
  have hN' : N = 2 * p + w := hN
  have cRules := canonical_compensated_stripRules S T hS hT hmod
  have cRules' := canonical_compensated_stripRules T S hT hS hmod
  have zRules := cRules.sub eRules
  have mRules := cRules.smul_add cRules' ((2 : LambdaField)⁻¹)
  have ms : AntidiagonalSign M 1 := by
    have tC' : turn C = C' := tC
    change AntidiagonalSign ((2 : LambdaField)⁻¹ • (C + C')) 1
    rw [← tC']
    exact paired_sum_sign C _
  obtain ⟨zs, _⟩ := paired_differences_sign tC tE obs.pairedSum
  have htop (t : ℤ) (ht : (U : ℤ) ≤ t) (j : ZMod p) :
      reach M p t j = reach C p t j :=
    midpoint_reach_eq_source obs.pairedSum zBound yBound (by omega) (by omega) j
  have mBound : ReachBound M p U := fun t ht j => (htop t ht.le j).trans (cBound t ht j)
  have sourceActive : reach Z p h ((h : ZMod p) + x) ≠ 0 := by
    have he := centered_grid_value hqp mean0 qx
    intro hzero
    apply active
    rw [← he]
    simpa only [costList, Nat.cast_zero, sub_zero] using hzero
  have opening (j : ZMod p) (jnz : reach M p U j ≠ 0) :
      ∃ a : ℕ, j.val = a + U ∧ w < a ∧ x ≤ a := by
    have hjp : j.val < p := j.val_lt
    have hv : U ≤ j.val := by
      by_contra! h
      apply jnz
      rw [reach, entry, dite_eq_right (by omega)]
    let a := j.val - U
    have hj : j.val = a + U := by dsimp [a]; omega
    have ha : w < a := by
      by_contra! h
      apply jnz
      rw [reach, hj, Nat.cast_add, add_sub_cancel_right]
      exact mRules.headCut _ _ (by omega) (by omega) (by omega) (by omega)
    have he : (j : ZMod p) = (a : ZMod p) + U := by
      rw [← ZMod.natCast_zmod_val j, hj, Nat.cast_add]
    have aq : q ∣ a := outputGrid j jnz
    rw [he] at jnz
    refine ⟨a, hj, ha, ?_⟩
    exact extra_pulse_forces_private_opening hN' hw hx (by omega) hlx (by omega)
      zRules mRules zBound mBound zs ms sourceActive jnz _ _ (by
        intro hax
        let i := h + x - a
        have hix : 0 < x - a := by omega
        have hia : h + (x - a) = i := by dsimp [i]; omega
        have hq : q ∣ x - a := Nat.dvd_sub qx aq
        have he₀ := centered_grid_value hqp mean0 hq
        rw [least (x - a) hix (by omega)] at he₀
        change reach Z p h ((h : ZMod p) + ((x - a : ℕ) : ZMod p)) = 0 at he₀
        rw [← Nat.cast_add, hia] at he₀
        have hi : i < p := by dsimp [i]; omega
        have hzero : reach C p U ((x : ZMod p) + U) = 0 :=
          canonical_private_extreme_phase_zero hB hχ hch hp hD S T hS hT hL hproper hW
            (by omega) ha (by omega) hax (by omega) cBound
            (by rwa [← htop U le_rfl])
        refine ⟨he₀, (htop U le_rfl _).trans hzero, ?_⟩
        apply obs.midpoint zRules hN' hw
        intro l hl j'
        have hl' : l = (i : ZMod p) := hl
        have hj' := j'.val_lt
        rw [hl', ZMod.val_natCast_of_lt hi]
        omega)
  obtain ⟨j, jnz⟩ := jExists
  obtain ⟨a, hj, ha, hax⟩ := opening j jnz
  let j' := (w : ZMod p) + U - j
  have hj'nz : reach M p U j' ≠ 0 := by
    unfold j'
    have hr := reach_reflection mRules hN' ms (t := (U : ℤ)) (by omega) (by omega) j
    rw [Int.cast_natCast, one_mul] at hr
    rwa [hr]
  obtain ⟨a', hj', ha', ha'x⟩ := opening j' hj'nz
  have hjp := j.val_lt
  have hv : j'.val = p + w - a := by
    have b : j' = ((p + w - a : ℕ) : ZMod p) := by
      have hsum : p + w - a + (a + U) = p + w + U := by omega
      have he := congrArg (fun n : ℕ => (n : ZMod p)) hsum
      rw [← hj, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_add,
        ZMod.natCast_self, zero_add] at he
      exact (eq_sub_of_add_eq he).symm
    rw [b, ZMod.val_natCast_of_lt (by omega)]
  omega

end SkewRestorationTensor
