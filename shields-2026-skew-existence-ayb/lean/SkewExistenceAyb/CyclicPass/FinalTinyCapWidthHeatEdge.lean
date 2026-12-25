/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalTinyCapWidthLag

/-! At the mixed two-test edge `c=2t+1` the only reachable heat row is
the actual first input of the following item. Its reciprocal border is
measured against the actual scalar lag and the opposite opening read. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Induction.CapRead SkewExistenceAyb.Layers
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Grids SkewExistenceAyb.LastColumn
open PowerSeries (coeff constantCoeff coeff_zero_eq_constantCoeff_apply)

/-- A surviving edge has one whole positive item on each actual head
from `t+1` through `c`. Any smaller stop would already pay the grid. -/
theorem final_tiny_width_heat_edge_items {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (t0 : 0 < t) (width : χ.ω.width = 2 * t + 1)
    (lag : IsLag (capPair C).left (capPair C).right t)
    (testP : wordX P χ.ω.width = 1) (testZ : wordX Zs χ.ω.width = 1)
    (defect : tinyDiag C χ.ω.width ≠ 0) :
    ∃ D D', ItemOf P (t + 1) t D ∧ ItemOf Zs (t + 1) t D' := by
  let c := χ.ω.width
  let T := capPair C
  have tc : t < c := by omega
  obtain ⟨p, z, _⟩ := final_tiny_width_scalar_opposite_lag data t0 lag
  obtain ⟨pC, zC⟩ := final_tiny_width_cut_geometry data
  have noP (j : ℕ) (js : t + 1 ≤ j) (jc : j < c) : ¬ IsCut P j := fun cut =>
    defect ((final_tiny_width_grid_of_short_last_item data pitch t0 tc.le lag cut jc (by omega) testP testZ).1)
  have noZ (j : ℕ) (js : t + 1 ≤ j) (jc : j < c) : ¬ IsCut Zs j := fun cut =>
    defect ((final_tiny_width_grid_of_opposed_short_item data pitch t0 tc.le lag cut jc (by omega) testP testZ).1)
  have item {A : Diagram} (hA : IsConnectedSkew A) (atT : IsCut A t) (atC : IsCut A c)
      (no : ∀ j, t + 1 ≤ j → j < c → ¬ IsCut A j) : ∃ D, ItemOf A (t + 1) t D := by
    have pos : IsPositiveItem (wordX A) (wordY A) (t + 1) c := by
      refine ⟨by omega, by omega, ?_, atC.2, ?_⟩
      · rw [Nat.add_sub_cancel]; exact atT.2
      · intro j js jc
        have r := (closedWord_wordX_wordY hA).height_pos j (jc.trans atC.1)
        by_contra e
        exact no j js jc ⟨jc.trans atC.1, by change wordHeight _ _ j = 1; omega⟩
    obtain ⟨D, hD⟩ := exists_itemOf hA pos atC.1
    rw [show c - (t + 1) = t by omega] at hD
    exact ⟨D, hD⟩
  obtain ⟨D, hD⟩ := item T.left p pC noP
  obtain ⟨D', hD'⟩ := item T.right z zC noZ
  exact ⟨D, D', hD, hD'⟩

private theorem item_corner_reciprocal {A D : Diagram} {N t s : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (I : ItemOf A s t D) :
    ent (lM hA hN) s (s + t) = (chi I.connected)⁻¹ := by
  have fit : s + t < N := hN ▸ I.lt_span
  have e := congrFun (congrFun (I.lM_block hA hN) 0) (Fin.last t)
  change lM hA hN (I.seat hN 0) (I.seat hN (Fin.last t)) = _ at e
  rw [ent_of_lt _ (by omega) (by omega)]
  have z : lM I.connected I.span_eq 0 (Fin.last t) = 0 :=
    (isProperInv_lM I.connected I.span_eq).row_eq_zero (by simp) _
  rw [borderM, Matrix.add_apply, z, zero_add, Matrix.smul_apply, vecMulVec_apply,
    vec_uS_apply, wRev_apply, Fin.val_zero, Fin.val_last, Nat.sub_self, uA_zero, uA_zero,
    one_mul, smul_eq_mul, mul_one] at e
  exact e

/-- At the edge the single heat coefficient is the actual reciprocal
corner of the following item's border. The cut at `t` removes every
earlier contribution, including in the heat row at `t+1` itself. -/
theorem final_tiny_width_heat_edge_reciprocal {F G P Zs D : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (t0 : 0 < t) (width : χ.ω.width = 2 * t + 1)
    (lag : IsLag (capPair C).left (capPair C).right t)
    (testP : wordX P χ.ω.width = 1) (testZ : wordX Zs χ.ω.width = 1)
    (I : ItemOf P (t + 1) t D) :
    let T := capPair C
    tinyDiag C χ.ω.width = coeff t (uS T.right * (uS T.left)⁻¹) / chi I.connected := by
  classical
  dsimp only
  let c := χ.ω.width
  let T : Coequal P Zs d := capPair C
  let R := uS T.right * (uS T.left)⁻¹
  let a := t + 1
  have ac : a + t = c := by dsimp [a, c]; omega
  have cd : c < d := T.span_left ▸ (ac ▸ I.lt_span)
  let r : Fin (d + 1) := ⟨a, by omega⟩
  have ar : wordX P a = 0 := by simpa only [Nat.add_zero, wordX_zero] using (I.wordX_eq 0 (Nat.zero_le t)).symm
  obtain ⟨k, ek, e⟩ := final_tiny_width_cut_forward_defect data t0 (by omega) lag
  rw [ite_eq_left testP, ite_eq_left testZ, sub_self, zero_add] at e
  let v := toep d hS *ᵥ fun j => lM T.left T.span_left j k
  let S := univ.filter (fun q : Fin (d + 1) => q.val ≤ c - t ∧ wordX P q.val ≠ 1)
  change tinyDiag C c = ∑ q ∈ S, coeff (c - q.val) R * v q at e
  have bCut := (final_tiny_width_scalar_opposite_lag data t0 lag).1
  have early (q : Fin (d + 1)) (qt : q.val ≤ t) : v q = 0 := by
    change (∑ j, toep d hS q j * lM T.left T.span_left j k) = 0
    refine sum_eq_zero fun j _ => ?_
    by_cases jq : j ≤ q
    · rw [lM_eq_zero_of_cut T.left T.span_left bCut ((Fin.le_def.mp jq).trans qt) (by omega), mul_zero]
    · rw [toep, of_apply, ite_eq_right jq, zero_mul]
  have h0 : coeff 0 hS = 1 := by rw [hS, PowerSeries.coeff_mk]; simp [hK, hPos]
  have edge : v r = (chi I.connected)⁻¹ := by
    change (∑ q, toep d hS r q * lM T.left T.span_left q k) = _
    rw [sum_eq_single r]
    · rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self, h0, one_mul]
      have w := item_corner_reciprocal T.left T.span_left I
      rw [ent_of_lt _ (by omega) (by omega)] at w
      have ks : (⟨a + t, by omega⟩ : Fin (d + 1)) = k := Fin.ext (ac.trans ek.symm)
      rw [ks] at w
      exact w
    · intro q _ neq
      rcases lt_or_gt_of_ne neq with u | u
      · have qt : q.val ≤ t := by have hu := Fin.lt_def.mp u; change q.val < a at hu; dsimp [a] at hu; omega
        rw [lM_eq_zero_of_cut T.left T.span_left bCut qt (by omega), mul_zero]
      · rw [toep, of_apply, ite_eq_right (not_le.mpr u), zero_mul]
    · simp
  have mem : r ∈ S := mem_filter.mpr ⟨mem_univ _, by dsimp [r, a, c]; omega, ar.trans_ne (by decide)⟩
  rw [e, sum_eq_single_of_mem r mem, edge, show c - r.val = t by dsimp [r, a, c]; omega, div_eq_mul_inv]
  intro q qS ne
  have le := (mem_filter.mp qS).2.1
  have qt : q.val ≤ t := by
    by_contra h
    apply ne
    exact Fin.ext (by dsimp [r, a, c] at *; omega)
  rw [early q qt, mul_zero]

private theorem translate_of_interior_words {A D : Diagram} (hA : IsConnectedSkew A) (hD : IsConnectedSkew D)
    {t : ℕ} (sa : span A = t) (sd : span D = t)
    (words : ∀ j, 0 < j → j < t → wordX D j = wordX A j ∧ wordY D j = wordY A j) :
    IsTranslate A D := by
  apply isTranslate_of_words hA hD (sa.trans sd.symm)
  intro j ja
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]
    exact ⟨rfl, rfl⟩
  by_cases eq : j = t
  · rw [eq, ← sd, wordX_span hD, wordY_span hD, sd, ← sa, wordX_span hA, wordY_span hA]
    exact ⟨rfl, rfl⟩
  · exact words j j0 (by omega)

private theorem chi_of_translate {A D : Diagram} (hA : IsConnectedSkew A) (hD : IsConnectedSkew D)
    (tr : IsTranslate A D) : chi hD = chi hA := by
  obtain ⟨v, e⟩ := tr
  have sp : span D = span A := by rw [e, span_translate]
  have last : lastLetter hD = lastLetter hA := Subtype.ext sp
  unfold chi
  rw [last, e, cellSchur_translate]

/-- Both following intrinsic items are the turn of the genuine prefix
through `t-1`. Only the strict interior letters are compared: the
opposite lag matches the earlier head, and the two on-band ports cannot
touch either private interior. The intrinsic endpoints are those of the
actual item, not padded replacements for a physical seat. -/
theorem final_tiny_width_heat_edge_item_is_turn {F G P Zs D D' : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (t0 : 0 < t) (width : χ.ω.width = 2 * t + 1)
    (lag : IsLag (capPair C).left (capPair C).right t)
    (testP : wordX P χ.ω.width = 1) (testZ : wordX Zs χ.ω.width = 1)
    (defect : tinyDiag C χ.ω.width ≠ 0)
    (I : ItemOf P (t + 1) t D) (I' : ItemOf Zs (t + 1) t D') :
    ∃ Q : Diagram, ∃ hQ : IsConnectedSkew Q, span Q = t ∧
      (∀ j < t, uA hQ j = uA C.left j) ∧
      IsTranslate (rotate Q) D ∧ IsTranslate (rotate Q) D' := by
  classical
  let T := capPair C
  have tc : t < χ.ω.width := by omega
  obtain ⟨first, _⟩ := final_tiny_width_before_opposite_lag data lag
  obtain ⟨Q, hQ, qt, qw, qu⟩ := SkewExistenceAyb.exists_prefix C.left first
  have Qspan : span Q = t := qt.trans (Nat.sub_add_cancel t0)
  have Qr : span (rotate Q) = t := span_rotate.trans Qspan
  let hQr := isConnectedSkew_rotate hQ
  obtain ⟨pY, pX, ne, py, pu, px, xu, _, words, _⟩ :=
    final_tiny_width_ports_inside_surviving_band data pitch t0 tc lag testP testZ defect
  have no (l : Label) (j : ℕ) (outside : j < t ∨ t + 1 < j) :
      (if (l, j) = pY ∨ (l, j) = pX then (1 : ℤ) else 0) = 0 := by
    apply ite_eq_right
    rintro (e | e)
    · have h := congrArg Prod.snd e
      rw [width] at pu
      omega
    · have h := congrArg Prod.snd e
      rw [width] at xu
      omega
  have pq (k : ℕ) (kt : k < t) :
      wordX Q k = wordX P k ∧ wordY Q k = wordY P k :=
    qw k (by omega)
  have zq (k : ℕ) (kt : k < t) :
      wordX Q k = wordX Zs k ∧ wordY Q k = wordY Zs k := by
    obtain ⟨a, b⟩ := pq k kt
    obtain ⟨x, y⟩ := word_eq_of_lt_lag T.left T.right (T.span_left.trans T.span_right.symm) lag kt
    exact ⟨a.trans x.symm, b.trans y.symm⟩
  have Qx (j : ℕ) (jt : j ≤ t) : wordX (rotate Q) j = wordY Q (t - j) := by
    have e := wordX_rotate hQ (Qspan.symm ▸ jt)
    rwa [Qspan] at e
  have Qy (j : ℕ) (jt : j ≤ t) : wordY (rotate Q) j = wordX Q (t - j) := by
    have e := wordY_rotate hQ (Qspan.symm ▸ jt)
    rwa [Qspan] at e
  refine ⟨Q, hQ, Qspan, fun j hj => qu j (by omega), ?_, ?_⟩
  · apply translate_of_interior_words hQr I.connected Qr I.span_eq
    intro j j0 jt
    obtain ⟨a, b⟩ := words (t + 1 + j) (by omega)
    change wordY Zs (χ.ω.width - (t + 1 + j)) = wordX P (t + 1 + j) +
      (if (Label.X, t + 1 + j) = pY ∨ (Label.X, t + 1 + j) = pX then 1 else 0) at a
    change wordY P (t + 1 + j) = wordX Zs (χ.ω.width - (t + 1 + j)) +
      (if (Label.Y, t + 1 + j) = pY ∨ (Label.Y, t + 1 + j) = pX then 1 else 0) at b
    rw [show χ.ω.width - (t + 1 + j) = t - j by omega,
      no .X _ (Or.inr (by omega)), add_zero] at a
    rw [show χ.ω.width - (t + 1 + j) = t - j by omega,
      no .Y _ (Or.inr (by omega)), add_zero] at b
    rw [I.wordX_eq j jt.le, I.wordY_eq j jt.le, Qx j jt.le, Qy j jt.le]
    obtain ⟨x, y⟩ := zq (t - j) (by omega)
    exact ⟨a.symm.trans y.symm, b.trans x.symm⟩
  · apply translate_of_interior_words hQr I'.connected Qr I'.span_eq
    intro j j0 jt
    obtain ⟨a, b⟩ := words (t - j) (by omega)
    change wordY Zs (χ.ω.width - (t - j)) = wordX P (t - j) +
      (if (Label.X, t - j) = pY ∨ (Label.X, t - j) = pX then 1 else 0) at a
    change wordY P (t - j) = wordX Zs (χ.ω.width - (t - j)) +
      (if (Label.Y, t - j) = pY ∨ (Label.Y, t - j) = pX then 1 else 0) at b
    rw [show χ.ω.width - (t - j) = t + 1 + j by omega,
      no .X _ (Or.inl (by omega)), add_zero] at a
    rw [show χ.ω.width - (t - j) = t + 1 + j by omega,
      no .Y _ (Or.inl (by omega)), add_zero] at b
    rw [I'.wordX_eq j jt.le, I'.wordY_eq j jt.le, Qx j jt.le, Qy j jt.le]
    obtain ⟨x, y⟩ := pq (t - j) (by omega)
    exact ⟨b.symm.trans y.symm, a.trans x.symm⟩

private theorem edge_prefix_heat {A Q : Diagram} (hA : IsConnectedSkew A) (hQ : IsConnectedSkew Q)
    {t : ℕ} (spanQ : span Q = t) (same : ∀ j < t, uA hQ j = uA hA j) :
    vA hA t = chi hQ + uA hA t := by
  have e := vA_span hQ
  rw [spanQ] at e
  unfold vA heat at e ⊢
  have tail : uA hQ t = 0 := uA_of_le hQ spanQ.le
  have sum : (∑ j ∈ range t, hK (t - j) * uA hQ j) = ∑ j ∈ range t, hK (t - j) * uA hA j :=
    sum_congr rfl fun j hj => by rw [same j (mem_range.mp hj)]
  have zeroHeat : hK 0 = 1 := by simp [hK, hPos]
  rw [sum_range_succ, sum, tail, mul_zero, add_zero] at e
  rw [sum_range_succ, e, Nat.sub_self, zeroHeat, one_mul]

private theorem edge_input_from_prefix {A Q : Diagram} (hA : IsConnectedSkew A) (hQ : IsConnectedSkew Q)
    {t : ℕ} (t0 : 0 < t) (spanQ : span Q = t)
    (same : ∀ j < t, uA hQ j = uA hA j)
    (before : IsCut A (t - 1)) (after : IsCut A t) :
    uA hA t = -(wordX A t : HField) * chi hQ := by
  have e := heightB_succ A (t - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t), before.2, after.2] at e
  rcases ((closedWord_wordX_wordY hA).binary_le after.1.le).1 with x | x
  · have y : wordY A t = 0 := by omega
    have ny : t ∉ boundaryY A := by simp [boundaryY, y]
    rw [(isInput_uA hA).support t ny, x, Int.cast_zero, neg_zero, zero_mul]
  · have test : t ∈ boundaryX A := by simp [boundaryX, x, after.1.le]
    have q := vA_test hA test after.1.ne
    rw [edge_prefix_heat hA hQ spanQ same] at q
    rw [x, Int.cast_one, neg_one_mul]
    linear_combination q

/-- The true quotient coefficient at the scalar lag is the monic of
the physically fitted prefix, times the independent leading value at
the scalar. The sign here is read from the two actual singleton tests
at `t`, not from the heat tape at `t+1`. -/
theorem final_tiny_width_heat_edge_scalar_ratio {F G P Zs Q : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (t0 : 0 < t)
    (lag : IsLag (capPair C).left (capPair C).right t)
    (hQ : IsConnectedSkew Q) (spanQ : span Q = t)
    (same : ∀ j < t, uA hQ j = uA C.left j) :
    let T := capPair C
    (tinyDiag C t = 1 ∨ tinyDiag C t = -1) ∧
      coeff t (uS T.right * (uS T.left)⁻¹) = tinyDiag C t * chi hQ := by
  dsimp only
  let T : Coequal P Zs d := capPair C
  have td : t < d := T.span_left ▸ lag.lt_span
  obtain ⟨p0, z0⟩ := final_tiny_width_before_opposite_lag data lag
  obtain ⟨p1, z1, live⟩ := final_tiny_width_scalar_opposite_lag data t0 lag
  have p := edge_input_from_prefix T.left hQ t0 spanQ same p0 p1
  have a' (j : ℕ) (jt : j < t) : uA hQ j = uA T.right j := (same j jt).trans (lag.agree j jt).symm
  have z := edge_input_from_prefix T.right hQ t0 spanQ a' z0 z1
  have read : tinyDiag C t = (wordX P t : HField) - (wordX Zs t : HField) := by
    have one (j : ℕ) (j1 : j < 1) : coeff j (wS C.left) = coeff j (wS C.pair.left) := by
      rw [show j = 0 by omega, coeff_wS, coeff_wS]
      simp [pairedW, uA_zero]
    unfold tinyDiag
    rw [← final_large_lag_opposite_entry C (s := 1) td td.le (by omega) data.below one]
    have e := SkewExistenceAyb.Layers.ent_xM T td.le (Nat.sub_le d t)
    change ent T.xM t (d - t) = kernelEntry T.right T.span_right t t - kernelEntry T.left T.span_left t t at e
    rw [e, final_tiny_grid_diagonal_of_real_bracket T.right T.span_right t0 td z0 z1,
      final_tiny_grid_diagonal_of_real_bracket T.left T.span_left t0 td p0 p1, neg_sub_neg]
  constructor
  · rw [read] at live ⊢
    rcases ((closedWord_wordX_wordY T.left).binary_le p1.1.le).1 with a | a <;>
      rcases ((closedWord_wordX_wordY T.right).binary_le z1.1.le).1 with b | b <;>
      simp_all
  · rw [(final_cap_quotient_of_input_lag T.left T.right t0 (fun j hj => (lag.agree j hj).symm)).2,
      p, z, read]
    ring

/-- At the surviving mixed edge the monic of the following item is
exactly that of the fitted prefix, by the physical reversal of that
item. Thus the putative pole cancels, but the grid defect does not:
the measured width value is the same signed unit as the genuine
scalar at `t`. The independent reflected leading value at `t+1` is
its negative, so that fitted comparison is consistent, not a zero. -/
theorem final_tiny_width_heat_edge_signed_residual {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (t0 : 0 < t) (width : χ.ω.width = 2 * t + 1)
    (lag : IsLag (capPair C).left (capPair C).right t)
    (testP : wordX P χ.ω.width = 1) (testZ : wordX Zs χ.ω.width = 1)
    (defect : tinyDiag C χ.ω.width ≠ 0) :
    tinyDiag C χ.ω.width = tinyDiag C t ∧
    (tinyDiag C t = 1 ∨ tinyDiag C t = -1) ∧ tinyDiag C (t+1) = -tinyDiag C t := by
  obtain ⟨D, D', I, I'⟩ := final_tiny_width_heat_edge_items data pitch t0 width lag testP testZ defect
  obtain ⟨Q, hQ, spanQ, same, tr, _⟩ :=
    final_tiny_width_heat_edge_item_is_turn data pitch t0 width lag testP testZ defect I I'
  have cm : chi I.connected = chi hQ := (chi_of_translate (isConnectedSkew_rotate hQ) I.connected tr).trans
    (chi_rotate hQ)
  obtain ⟨unit, rat⟩ := final_tiny_width_heat_edge_scalar_ratio data t0 lag hQ spanQ same
  have read := final_tiny_width_heat_edge_reciprocal data t0 width lag testP testZ I
  dsimp only at read
  rw [rat, cm, mul_div_cancel_right₀ _ (chi_ne_zero hQ)] at read
  have cf := (chart_numbers data.legalLeft data.leftChart data.pitch).2.2.2
  have r := final_tiny_unaligned_width_phase_reflection data pitch t0 (by omega : t ≤ f)
  rw [tinyWidthMirror, ite_eq_left (by omega : t < χ.ω.width), show χ.ω.width - t = t + 1 by omega] at r
  exact ⟨read, unit, by linear_combination r⟩

/-- The grid is paid at this edge precisely when there is no true full
first item of span `t` on the left after the scalar cut. In particular,
a nonzero reciprocal tape is a genuine surviving signed obstruction,
not a vanishing assertion. -/
theorem final_tiny_width_heat_edge_grid_iff_no_item {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (t0 : 0 < t) (width : χ.ω.width = 2 * t + 1)
    (lag : IsLag (capPair C).left (capPair C).right t)
    (testP : wordX P χ.ω.width = 1) (testZ : wordX Zs χ.ω.width = 1) :
    (∀ i ≤ n, f ∣ i → tinyDiag C (d + i) = tinyDiag C (d - n + i)) ↔
      ¬ ∃ D, ItemOf P (t + 1) t D := by
  constructor
  · intro grid all
    obtain ⟨D, I⟩ := all
    have e := (final_tiny_unaligned_grid_seam_defect data pitch).1
    rw [show tinyDiag C d = tinyDiag C (d - n) by simpa using grid 0 (Nat.zero_le n) (dvd_zero f),
      sub_self] at e
    have z := neg_eq_zero.mp e.symm
    have w := final_tiny_width_heat_edge_reciprocal data t0 width lag testP testZ I
    dsimp only at w
    rw [z, eq_comm, div_eq_zero_iff, or_iff_left (chi_ne_zero I.connected)] at w
    have next := (final_cap_quotient_of_input_lag (capPair C).left (capPair C).right t0
      (fun j hj => (lag.agree j hj).symm)).2
    rw [next, sub_eq_zero] at w
    exact lag.differ w
  · intro absent
    apply final_tiny_width_pays_grid data pitch
    by_contra e
    obtain ⟨D, _, I, _⟩ := final_tiny_width_heat_edge_items data pitch t0 width lag testP testZ e
    exact absent ⟨D, I⟩

private theorem item_opening_diagonal {A D : Diagram} {d a t : ℕ}
    (hA : IsConnectedSkew A) (hD : span A = d) (I : ItemOf A a t D) :
    kernelEntry hA hD a a = -coeff t (I.mu hA) / chi I.connected := by
  have e := I.local_block hA hD (x := 0) (y := t) (Nat.zero_le t) le_rfl
  have nu0 : coeff 0 (I.nu hA) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, ItemOf.nu, map_mul, PowerSeries.constantCoeff_inv,
      constantCoeff_uS_one, constantCoeff_uS_one, inv_one, mul_one]
  rw [Nat.zero_add, Nat.add_sub_cancel, sum_range_one, Nat.sub_self, nu0] at e
  change kernelEntry hA hD a a = _ at e
  simp only [one_mul, ent_cM_row_zero, true_and, zero_sub] at e
  rw [sum_eq_single 0] at e
  · simpa only [Nat.sub_zero, ite_true, mul_neg, div_eq_mul_inv, neg_mul] using e
  · intro q _ q0
    rw [ite_eq_right q0, neg_zero, mul_zero]
  · simp

private theorem rotated_item_input_of_translate {Q D : Diagram} (hQ : IsConnectedSkew Q)
    (hD : IsConnectedSkew D) (tr : IsTranslate (rotate Q) D) :
    uS (isConnectedSkew_rotate hD) = uS hQ := by
  obtain ⟨v, e⟩ := tr
  have same : IsTranslate Q (rotate D) :=
    ⟨-v, by rw [e, rotate_translate_eq, rotate_rotate]⟩
  have sp : span Q = span (rotate D) := by rw [e, span_rotate, span_translate, span_rotate]
  have u := uA_congr hQ (isConnectedSkew_rotate hD) sp (fun j hj => words_of_isTranslate hQ same hj)
  exact congrArg PowerSeries.mk u.symm

/-- Independent reciprocal read at the opening `t+1` of the *same*
following item. The right normalization changes by the paired ratio,
so this measured contrast has the opposite sign of the closing tape.
No new cap or independent equality of the ambient units is used. -/
theorem final_tiny_width_heat_edge_opening_reciprocal {F G P Zs Q D D' : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (t0 : 0 < t)
    (lag : IsLag (capPair C).left (capPair C).right t)
    (I : ItemOf P (t + 1) t D) (I' : ItemOf Zs (t + 1) t D') (hQ : IsConnectedSkew Q)
    (rotI : IsTranslate (rotate Q) D) (rotI' : IsTranslate (rotate Q) D') :
    let T := capPair C
    tinyDiag C (t + 1) = -coeff t (uS T.right * (uS T.left)⁻¹) / chi I.connected := by
  dsimp only
  let T : Coequal P Zs d := capPair C
  let R := uS T.right * (uS T.left)⁻¹
  let V := uS (isConnectedSkew_rotate T.left)
  let V' := uS (isConnectedSkew_rotate T.right)
  let M := I.mu T.left
  let M' := I'.mu T.right
  have td : t < d := T.span_left ▸ lag.lt_span
  have id' : t + 1 < d := by
    have il : t + 1 + t < d := T.span_left ▸ I.lt_span
    omega
  have hV := constantCoeff_uS (isConnectedSkew_rotate T.left)
  have m0 : coeff 0 M = 1 := by
    change coeff 0 (uS (isConnectedSkew_rotate I.connected) *
      (uS (isConnectedSkew_rotate T.left))⁻¹) = 1
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
      constantCoeff_uS_one, constantCoeff_uS_one, inv_one, mul_one]
  have r0 : coeff 0 R = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, show R = _ from rfl, map_mul,
      PowerSeries.constantCoeff_inv, constantCoeff_uS_one, constantCoeff_uS_one, inv_one, mul_one]
  have early := (final_cap_quotient_of_input_lag T.left T.right t0
    (fun j hj => (lag.agree j hj).symm)).1
  have ratio : Agree t (V * V'⁻¹) R := fun j jt =>
    (paired_ratio T.left T.right T.schur (T.span_left.symm ▸ jt.trans td.le)).symm
  have item : M' = M * (V * V'⁻¹) := by
    dsimp [M, M', V, V', ItemOf.mu]
    rw [rotated_item_input_of_translate hQ I.connected rotI,
      rotated_item_input_of_translate hQ I'.connected rotI', ← mul_assoc,
      mul_assoc (uS hQ), PowerSeries.inv_mul_cancel _ hV, mul_one]
  have me : coeff t M' = coeff t (M * R) := by
    rw [item]
    exact (Agree.mul (fun _ _ => rfl) ratio) t le_rfl
  have sum : (∑ j ∈ range t, coeff j R * coeff (t - j) M) = coeff t M := by
    rw [sum_eq_single 0]
    · rw [r0, Nat.sub_zero, one_mul]
    · intro j hj j0
      rw [early j (Nat.pos_of_ne_zero j0) (mem_range.mp hj), zero_mul]
    · simp [t0]
  rw [mul_comm M R, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, sum, Nat.sub_self, m0, mul_one] at me
  have cm : chi I'.connected = chi I.connected :=
    (chi_of_translate (isConnectedSkew_rotate hQ) I'.connected rotI').trans
      (chi_of_translate (isConnectedSkew_rotate hQ) I.connected rotI).symm
  have one (j : ℕ) (j1 : j < 1) : coeff j (wS C.left) = coeff j (wS C.pair.left) := by
    rw [show j = 0 by omega, coeff_wS, coeff_wS]
    simp [pairedW, uA_zero]
  unfold tinyDiag
  rw [← final_large_lag_opposite_entry C (s := 1) id' id'.le (by omega) data.below one]
  have e := SkewExistenceAyb.Layers.ent_xM T id'.le (Nat.sub_le d (t + 1))
  change ent T.xM (t + 1) (d - (t + 1)) =
    kernelEntry T.right T.span_right (t + 1) (t + 1) -
    kernelEntry T.left T.span_left (t + 1) (t + 1) at e
  rw [e, item_opening_diagonal T.right T.span_right I', item_opening_diagonal T.left T.span_left I, cm]
  change -coeff t M' / chi I.connected - -coeff t M / chi I.connected = _
  rw [me]
  ring

/-- The independent opening read gives the same monic as the closing
heat tape. Both are checked against the measured reflection to the
scalar lag: the surviving signed residual has no extra pole. -/
theorem final_tiny_width_heat_edge_two_fitted_reads {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (t0 : 0 < t) (width : χ.ω.width = 2 * t + 1)
    (lag : IsLag (capPair C).left (capPair C).right t)
    (testP : wordX P χ.ω.width = 1) (testZ : wordX Zs χ.ω.width = 1)
    (defect : tinyDiag C χ.ω.width ≠ 0) :
    let T := capPair C
    ∃ D : Diagram, ∃ I : ItemOf P (t + 1) t D,
      tinyDiag C χ.ω.width = coeff t (uS T.right * (uS T.left)⁻¹) / chi I.connected ∧
      tinyDiag C (t + 1) = -coeff t (uS T.right * (uS T.left)⁻¹) / chi I.connected ∧
      tinyDiag C t = -tinyDiag C (t + 1) := by
  obtain ⟨D, D', I, I'⟩ := final_tiny_width_heat_edge_items data pitch t0 width lag testP testZ defect
  obtain ⟨Q, hQ, _, _, tr, tr'⟩ :=
    final_tiny_width_heat_edge_item_is_turn data pitch t0 width lag testP testZ defect I I'
  refine ⟨D, I, final_tiny_width_heat_edge_reciprocal data t0 width lag testP testZ I,
    final_tiny_width_heat_edge_opening_reciprocal data t0 lag I I' hQ tr tr', ?_⟩
  have cf := (chart_numbers data.legalLeft data.leftChart data.pitch).2.2.2
  have r := final_tiny_unaligned_width_phase_reflection data pitch t0 (by omega : t ≤ f)
  rwa [tinyWidthMirror, ite_eq_left (by omega : t < χ.ω.width),
    show χ.ω.width - t = t + 1 by omega] at r

/-- For actual on-band ports at the edge, both following items can be
produced without first assuming a defect: the reflected height count is
two throughout the left item and zero throughout its opposite mates.
Thus every strict interior height is at least two. -/
theorem final_tiny_width_heat_edge_items_of_real_band {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (t0 : 0 < t) (width : χ.ω.width = 2 * t + 1)
    (lag : IsLag (capPair C).left (capPair C).right t)
    {pY pX : Label × ℕ} (py : t ≤ pY.2 ∧ pY.2 ≤ t + 1) (px : t ≤ pX.2 ∧ pX.2 ≤ t + 1)
    (heights : ∀ j < χ.ω.width, heightB P j + 1 =
      heightB Zs (χ.ω.width - j - 1) + tinyWidthPortCount pY pX j) :
    ∃ D D', ItemOf P (t + 1) t D ∧ ItemOf Zs (t + 1) t D' := by
  let c := χ.ω.width
  let T := capPair C
  obtain ⟨p, z, _⟩ := final_tiny_width_scalar_opposite_lag data t0 lag
  obtain ⟨pC, zC⟩ := final_tiny_width_cut_geometry data
  have upper (j : ℕ) (j0 : t + 1 ≤ j) :
      tinyWidthPortCount pY pX j = 2 := by
    simp [tinyWidthPortCount, py.2.trans j0, px.2.trans j0]
  have lower (j : ℕ) (jt : j < t) :
      tinyWidthPortCount pY pX j = 0 := by
    simp [tinyWidthPortCount, not_le.mpr (jt.trans_le py.1), not_le.mpr (jt.trans_le px.1)]
  have Ppos (j : ℕ) (j0 : t + 1 ≤ j) (jc : j < c) : 1 < heightB P j := by
    have e := heights j jc
    rw [upper j j0] at e
    have h := (closedWord_wordX_wordY T.right).height_pos (c - j - 1) (by have := zC.1; omega)
    change 0 < heightB Zs (c - j - 1) at h
    change heightB P j + 1 = heightB Zs (c - j - 1) + 2 at e
    omega
  have Zpos (j : ℕ) (j0 : t + 1 ≤ j) (jc : j < c) : 1 < heightB Zs j := by
    let k := c - j - 1
    have kt : k < t := by dsimp [k, c]; omega
    have e := heights k (by omega)
    rw [lower k kt, add_zero, show χ.ω.width - k - 1 = j by dsimp [k, c]; omega] at e
    have h := (closedWord_wordX_wordY T.left).height_pos k (by have := pC.1; omega)
    change 0 < heightB P k at h
    omega
  have item {A : Diagram} (hA : IsConnectedSkew A) (atT : IsCut A t) (atC : IsCut A c)
      (above : ∀ j, t + 1 ≤ j → j < c → 1 < heightB A j) : ∃ D, ItemOf A (t + 1) t D := by
    have pos : IsPositiveItem (wordX A) (wordY A) (t + 1) c :=
      ⟨by omega, by omega, (by rw [Nat.add_sub_cancel]; exact atT.2), atC.2, above⟩
    obtain ⟨D, hD⟩ := exists_itemOf hA pos atC.1
    rw [show c - (t + 1) = t by omega] at hD
    exact ⟨D, hD⟩
  obtain ⟨D, hD⟩ := item T.left p pC Ppos
  obtain ⟨D', hD'⟩ := item T.right z zC Zpos
  exact ⟨D, D', hD, hD'⟩

/-- In the genuine on-band mixed edge, the tests and reflected heights
force the signed unit residual, rather than allowing a zero branch.
The actual following item supplies the reciprocal and the measured
scalar supplies its sign. -/
theorem final_tiny_width_heat_edge_on_band_signed {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (t0 : 0 < t) (width : χ.ω.width = 2 * t + 1)
    (lag : IsLag (capPair C).left (capPair C).right t)
    (testP : wordX P χ.ω.width = 1) (testZ : wordX Zs χ.ω.width = 1)
    {pY pX : Label × ℕ} (py : t ≤ pY.2 ∧ pY.2 ≤ t + 1) (px : t ≤ pX.2 ∧ pX.2 ≤ t + 1)
    (heights : ∀ j < χ.ω.width, heightB P j + 1 =
      heightB Zs (χ.ω.width - j - 1) + tinyWidthPortCount pY pX j) :
    tinyDiag C χ.ω.width = tinyDiag C t ∧
    (tinyDiag C t = 1 ∨ tinyDiag C t = -1) ∧ tinyDiag C (t + 1) = -tinyDiag C t := by
  obtain ⟨D, _, I, _⟩ := final_tiny_width_heat_edge_items_of_real_band data t0 width lag py px heights
  have val := final_tiny_width_heat_edge_reciprocal data t0 width lag testP testZ I
  have top := (final_cap_quotient_of_input_lag (capPair C).left (capPair C).right t0
    (fun j hj => (lag.agree j hj).symm)).2
  have nz : tinyDiag C χ.ω.width ≠ 0 := by
    intro z
    dsimp only at val
    rw [z, eq_comm, div_eq_zero_iff, or_iff_left (chi_ne_zero I.connected), top, sub_eq_zero] at val
    exact lag.differ val
  exact final_tiny_width_heat_edge_signed_residual data pitch t0 width lag testP testZ nz

end SkewExistenceAyb.CyclicPass
