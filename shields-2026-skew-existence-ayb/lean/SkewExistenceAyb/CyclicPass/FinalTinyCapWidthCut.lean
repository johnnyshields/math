/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalTinyCapUnalignedSeam

/-! The nonvacant width cut of the actual opposite tiny cap. Comparing
its whole incoming column uses the ambient lower triangle, not an
assumed identification of the two normalized tapes. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Induction.CapRead SkewExistenceAyb.Layers
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Grids SkewExistenceAyb.LastColumn
  SkewExistenceAyb.ForceInputs
open PowerSeries (coeff constantCoeff coeff_zero_eq_constantCoeff_apply)

private theorem width_head_cut {A : Diagram} {χ : Chart} {f : ℕ}
    (hχ : χ.IsProperLegal) (ch : χ.IsChartOf A) (hf : χ.period = f) : IsCut A χ.ω.width := by
  obtain ⟨sp, j2, f2, _⟩ := chart_numbers hχ ch hf
  have jf := Nat.mul_le_mul_right f j2
  refine ⟨by omega, ?_⟩
  obtain ⟨v, hv⟩ := ch
  change A = translate v (χ.ω.compose χ.D) at hv
  have hc := hχ.2.2.2.isConnectedSkew_compose hχ.1
  have cs := span_compose_nat hχ.2.2.2 hf hχ.1
  rw [hv, heightB_translate hc v (by omega)]
  simpa only [Nat.zero_mul, zero_add, heightB_zero] using
    heightB_compose_head hχ.2.2.2 hf f2 hχ.1 (j := 0) (by omega)

/-- The actual two width cuts retained by the selected tiny charts. -/
theorem final_tiny_width_cut_geometry {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) :
    IsCut P χ.ω.width ∧ IsCut Zs χ.ω.width := by
  refine ⟨width_head_cut data.legalLeft data.leftChart data.pitch, ?_⟩
  let ψ := χ'.rotate
  have real : ψ.IsChartOf Zs := by
    simpa only [rotate_rotate] using TwoRoots.chart_rotate data.legalRight data.rightChart
  have hf : ψ.period = f := by
    change χ'.ω.rotate.period = (f : ℤ)
    rw [MarkedInner.period_rotate, data.sameInner]
    exact data.pitch
  have wc : ψ.ω.width = χ.ω.width := by
    change χ'.ω.rotate.width = χ.ω.width
    rw [MarkedInner.width_rotate, data.sameInner]
  exact wc ▸ width_head_cut data.legalRight.rotate real hf

private theorem width_const {F G P Zs : Diagram} {N d : ℕ} (C : CapData F G P Zs N d 0) :
    ∀ k < 1, coeff k (wS C.left) = coeff k (wS C.pair.left) := by
  intro k hk
  rw [show k = 0 by omega, coeff_wS, coeff_wS]
  simp [pairedW, uA_zero]

/-- The genuine opposite cap lag, produced by the measured interior
step of the grade-zero tiny problem and an actual live private level. -/
theorem final_tiny_width_opposite_lag {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f)
    (interior : ∀ j, 0 < j → j + n < d → B (j + n) = B j) :
    ∃ t, 0 < t ∧ t ≤ n ∧ IsLag (capPair C).left (capPair C).right t := by
  have nd : n < d := by have := data.half; omega
  obtain ⟨i, i0, in', live⟩ := final_tiny_prefix_live data.costPos nd data.leadingPeriod data.zero interior
  have e : ent C.pair.turn.xM i (N - i) ≠ 0 := by
    rw [data.read i i0 (by omega)]
    exact neg_ne_zero.mpr live
  obtain ⟨_, t, t0, ti, lag⟩ := final_tiny_opposite_lag_of_measured_diagonal C i0 in' nd data.below e
  exact ⟨t, t0, ti.trans in', lag⟩

/-- A later opposite lag makes the whole width row agree. This is a
read of the real opposite cap, not a period at the transverse cost. -/
theorem final_tiny_width_zero_before_lag {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f)
    (t0 : 0 < t) (ct : χ.ω.width < t) (lag : IsLag (capPair C).left (capPair C).right t) :
    tinyDiag C χ.ω.width = 0 := by
  let T : Coequal P Zs d := capPair C
  let c := χ.ω.width
  have td : t < d := T.span_left ▸ lag.lt_span
  have cd : c < d := ct.trans td
  unfold tinyDiag
  rw [← final_large_lag_opposite_entry C (s := 1) cd cd.le (by omega) data.below (width_const C)]
  exact rows_below_lag T t0 (fun i hi => (lag.agree i hi).symm) ct cd.le _ (by omega)

/-- Matched physical head masks through the genuine cuts produce the
input agreement through the width, hence put the measured lag later. -/
theorem final_tiny_width_lag_after_matched_heads {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (lag : IsLag (capPair C).left (capPair C).right t)
    (words : ∀ i ≤ χ.ω.width, wordX P i = wordX Zs i ∧ wordY P i = wordY Zs i) :
    χ.ω.width < t := by
  obtain ⟨p, z⟩ := final_tiny_width_cut_geometry data
  have a := uA_eq_of_cut C.right C.left z.1 p.1 z.2 words
  by_contra h
  exact lag.differ ((a t (by omega)).symm)

/-- Paying the one width read pays every genuine pitch-grid site. -/
theorem final_tiny_width_pays_grid {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (zero : tinyDiag C χ.ω.width = 0) :
    ∀ i ≤ n, f ∣ i → tinyDiag C (d + i) = tinyDiag C (d - n + i) := by
  obtain ⟨a, b, inner⟩ := final_tiny_unaligned_grid_seam_defect data pitch
  intro i il fi
  apply sub_eq_zero.mp
  by_cases e : i = 0
  · subst i; simpa [zero] using a
  by_cases e : i = n
  · subst i
    have nd : n ≤ d := by have := data.half; omega
    simpa [Nat.sub_add_cancel nd, zero] using b
  · rw [inner i (by omega) (by omega) fi, zero, mul_zero]

private noncomputable def lastColumn {A : Diagram} {d : ℕ} (hA : IsConnectedSkew A)
    (hD : span A = d) (c : Fin (d + 1)) : Fin (d + 1) → HField := fun j => lM hA hD j c

private theorem lastColumn_kernel {A : Diagram} {d : ℕ} (hA : IsConnectedSkew A)
    (hD : span A = d) (c i : Fin (d + 1)) (ic : i ≤ c) (cut : IsCut A c.val) :
    kernelEntry hA hD i.val c.val = -(toep d (uS hA)⁻¹ *ᵥ lastColumn hA hD c) i := by
  rw [kernelEntry_eq hA hD (by have := i.isLt; omega) (by have := c.isLt; omega)]
  congr 1
  change (∑ p, toep d (uS hA)⁻¹ i p * colSol hA hD c.val p) =
    ∑ p, toep d (uS hA)⁻¹ i p * lastColumn hA hD c p
  refine sum_congr rfl fun p _ => ?_
  by_cases pi : p ≤ i
  · congr 1
    change (∑ j, lM hA hD p j * vec d ((rightUnit hA)⁻¹ * PowerSeries.X ^ c.val) j) = lM hA hD p c
    rw [sum_eq_single c]
    · rw [vec, PowerSeries.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, rightUnit, constantCoeff_uS_one,
        inv_one, mul_one]
    · intro j _ ne
      rcases lt_or_gt_of_ne ne with lo | hi
      · rw [vec, PowerSeries.coeff_mul_X_pow', ite_eq_right (not_le.mpr (Fin.lt_def.mp lo)), mul_zero]
      · rw [lM_eq_zero_of_cut hA hD cut (Fin.le_def.mp (pi.trans ic)) (Fin.lt_def.mp hi), zero_mul]
    · simp
  · simp [toep, pi]

private theorem lastColumn_no_test {A : Diagram} {d : ℕ} (hA : IsConnectedSkew A)
    (hD : span A = d) (c : Fin (d + 1)) (nt : wordX A c.val ≠ 1) : lastColumn hA hD c = 0 := by
  funext j
  exact (isProperInv_lM hA hD).col_eq_zero (fun x => nt (mem_filter.mp x.1).2) j

private theorem lastColumn_test {A : Diagram} {d : ℕ} (hA : IsConnectedSkew A)
    (hD : span A = d) (c q : Fin (d + 1)) (cd : c.val < d) (qd : q.val < d)
    (test : wordX A q.val = 1) :
    (toep d hS *ᵥ lastColumn hA hD c) q = if q = c then 1 else 0 := by
  have tq : q.val ∈ boundaryX A := by simp [boundaryX, hD, qd.le, test]
  by_cases ct : wordX A c.val = 1
  · have tc : c.val ∈ boundaryX A := by simp [boundaryX, hD, cd.le, ct]
    change (toep d hS * lM hA hD) q c = _
    rw [(isProperInv_lM hA hD).right q c tq qd.ne tc cd.ne, Matrix.one_apply]
  · have ne : q ≠ c := fun eq => ct (eq ▸ test)
    rw [lastColumn_no_test hA hD c ct, mulVec_zero, Pi.zero_apply, ite_eq_right ne]

private theorem toep_at_first {d : ℕ} {V : PowerSeries HField} (v0 : constantCoeff V = 1)
    (k : Fin (d + 1)) (x : Fin (d + 1) → HField) (earlier : ∀ j < k, x j = 0) :
    (toep d V *ᵥ x) k = x k := by
  change (∑ j, toep d V k j * x j) = _
  rw [sum_eq_single k]
  · simp [toep, coeff_zero_eq_constantCoeff_apply, v0]
  · intro j _ ne
    rcases lt_or_gt_of_ne ne with lo | hi
    · rw [earlier j lo, mul_zero]
    · rw [toep, of_apply, ite_eq_right (not_le.mpr hi), zero_mul]
  · simp

private theorem width_column_transport {A A' : Diagram} {d : ℕ} (T : Coequal A A' d)
    (c : Fin (d + 1)) (cut : IsCut A c.val) (cut' : IsCut A' c.val)
    (older : ∀ i < c.val, ent T.xM i (d - c.val) = 0) :
    let x := lastColumn T.left T.span_left c
    let y := lastColumn T.right T.span_right c
    let R := uS T.right * (uS T.left)⁻¹
    (∀ q < c, (toep d R *ᵥ x) q = y q) ∧
      ent T.xM c.val (d - c.val) =
        (toep d R *ᵥ (toep d hS *ᵥ x)) c - (toep d hS *ᵥ y) c := by
  dsimp only
  let x := lastColumn T.left T.span_left c
  let y := lastColumn T.right T.span_right c
  let U := uS T.left
  let U' := uS T.right
  let R := U' * U⁻¹
  let ε := (toep d U⁻¹ *ᵥ x) - (toep d U'⁻¹ *ᵥ y)
  let δ := (toep d R *ᵥ x) - y
  have u0 := constantCoeff_uS_one T.right
  have heat0 : constantCoeff hS = 1 := by rw [hS, PowerSeries.constantCoeff_mk]; simp [hK, hPos]
  have raw (i : Fin (d + 1)) (ic : i ≤ c) : ent T.xM i.val (d - c.val) = ε i := by
    have iD : i.val ≤ d := by have := i.isLt; omega
    rw [SkewExistenceAyb.Layers.ent_xM T iD (Nat.sub_le _ _)]
    change kernelEntry T.right T.span_right i.val c.val - kernelEntry T.left T.span_left i.val c.val = _
    rw [lastColumn_kernel T.right T.span_right c i ic cut', lastColumn_kernel T.left T.span_left c i ic cut]
    change -(toep d U'⁻¹ *ᵥ y) i - -(toep d U⁻¹ *ᵥ x) i = _
    rw [neg_sub_neg]
    rfl
  have eps0 (q : Fin (d + 1)) (qc : q < c) : ε q = 0 :=
    (raw q qc.le).symm.trans (older _ (Fin.lt_def.mp qc))
  have eqδ : toep d U' *ᵥ ε = δ := by
    have a : toep d U' *ᵥ (toep d U⁻¹ *ᵥ x) = toep d R *ᵥ x := by
      rw [mulVec_mulVec, toep_mul]
    have b : toep d U' *ᵥ (toep d U'⁻¹ *ᵥ y) = y := by
      rw [mulVec_mulVec, toep_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS T.right), toep_one, one_mulVec]
    change toep d U' *ᵥ ((toep d U⁻¹ *ᵥ x) - (toep d U'⁻¹ *ᵥ y)) = _
    rw [mulVec_sub, a, b]
  have same (q : Fin (d + 1)) (qc : q ≤ c) : δ q = ε q := by
    rw [← eqδ]
    exact toep_at_first u0 q ε (fun j h => eps0 j (h.trans_le qc))
  refine ⟨fun q qc => sub_eq_zero.mp ((same q qc.le).trans (eps0 q qc)), ?_⟩
  have heatδ := toep_at_first heat0 c δ (fun q qc => (same q qc.le).trans (eps0 q qc))
  rw [raw c le_rfl, ← same c le_rfl, ← heatδ]
  have commute : toep d hS *ᵥ (toep d R *ᵥ x) = toep d R *ᵥ (toep d hS *ᵥ x) := by
    rw [mulVec_mulVec, toep_mul, mul_comm hS R, ← toep_mul]
    exact (mulVec_mulVec _ _ _).symm
  change (toep d hS *ᵥ ((toep d R *ᵥ x) - y)) c = _
  rw [mulVec_sub, Pi.sub_apply, commute]

private theorem width_earlier_columns {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (cd : χ.ω.width < d) :
    ∀ i < χ.ω.width, ent (capPair C).xM i (d - χ.ω.width) = 0 := by
  intro i ic
  rw [final_large_lag_opposite_entry C (s := 1) (by omega) cd.le (by omega) data.below (width_const C)]
  have nd : d ≤ N := by have := C.room; omega
  exact data.below _ _ (by omega)

private theorem width_heat_last {A : Diagram} {d : ℕ} (hA : IsConnectedSkew A) (hD : span A = d)
    (c : Fin (d + 1)) (cd : c.val < d) :
    (toep d hS *ᵥ lastColumn hA hD c) c = if wordX A c.val = 1 then 1 else 0 := by
  by_cases h : wordX A c.val = 1
  · rw [lastColumn_test hA hD c c cd cd h, ite_eq_left rfl, ite_eq_left h]
  · rw [lastColumn_no_test hA hD c h, mulVec_zero, Pi.zero_apply, ite_eq_right h]

private theorem width_heat_before_later_cut {A : Diagram} {d : ℕ} (hA : IsConnectedSkew A)
    (hD : span A = d) (c q : Fin (d + 1)) {b : ℕ}
    (cut : IsCut A b) (bc : b < c.val) (qb : q.val ≤ b) :
    (toep d hS *ᵥ lastColumn hA hD c) q = 0 := by
  change (∑ i, toep d hS q i * lM hA hD i c) = 0
  refine sum_eq_zero fun i _ => ?_
  by_cases iq : i ≤ q
  · rw [lM_eq_zero_of_cut hA hD cut ((Fin.le_def.mp iq).trans qb) bc, mul_zero]
  · rw [toep, of_apply, ite_eq_right iq, zero_mul]

/-- Exact finite width-cut obstruction when the genuine opposite lag has
reached the head. The only additional term after the literal last-test
indicators is heat leaking at earlier non-tests of the original final
item, weighted by coefficients of the opposite input ratio. -/
theorem final_tiny_width_cut_forward_defect {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (t0 : 0 < t)
    (tc : t ≤ χ.ω.width) (lag : IsLag (capPair C).left (capPair C).right t) :
    let c := χ.ω.width
    let T := capPair C
    let R := uS T.right * (uS T.left)⁻¹
    ∃ (k : Fin (d + 1)), k.val = c ∧
      tinyDiag C c =
        (if wordX P c = 1 then 1 else 0) - (if wordX Zs c = 1 then 1 else 0) +
        ∑ q ∈ univ.filter (fun q : Fin (d + 1) => q.val ≤ c - t ∧ wordX P q.val ≠ 1),
          coeff (c - q.val) R * (toep d hS *ᵥ lastColumn T.left T.span_left k) q := by
  classical
  dsimp only
  let c := χ.ω.width
  let T : Coequal P Zs d := capPair C
  let R := uS T.right * (uS T.left)⁻¹
  obtain ⟨cut, cut'⟩ := final_tiny_width_cut_geometry data
  have cd : c < d := T.span_left ▸ cut.1
  let k : Fin (d + 1) := ⟨c, by omega⟩
  let x := lastColumn T.left T.span_left k
  let v := toep d hS *ᵥ x
  have const : coeff 0 R = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, show R = _ from rfl, map_mul, PowerSeries.constantCoeff_inv,
      constantCoeff_uS_one, constantCoeff_uS_one, inv_one, mul_one]
  have early := (final_cap_quotient_of_input_lag T.left T.right t0 (fun j hj => (lag.agree j hj).symm)).1
  have A := width_earlier_columns data cd
  have e := (width_column_transport T k cut cut' A).2
  have raw : tinyDiag C c = ent T.xM c (d - c) := by
    unfold tinyDiag
    exact (final_large_lag_opposite_entry C (s := 1) cd cd.le (by omega) data.below (width_const C)).symm
  refine ⟨k, rfl, ?_⟩
  change _ = _ + ∑ q ∈ univ.filter (fun q : Fin (d + 1) => q.val ≤ c - t ∧ wordX P q.val ≠ 1),
    coeff (c - q.val) R * v q
  have heat :=
    width_heat_last T.left T.span_left k cd
  change v k = (if wordX P c = 1 then 1 else 0) at heat
  have read : (toep d R *ᵥ v) k =
      v k + ∑ q ∈ univ.filter (fun q : Fin (d + 1) => q.val ≤ c - t ∧ wordX P q.val ≠ 1),
        coeff (c - q.val) R * v q := by
    let S := univ.filter (fun q : Fin (d + 1) => q.val ≤ c - t ∧ wordX P q.val ≠ 1)
    have kS : k ∉ S := by
      intro hk
      have hh := (mem_filter.mp hk).2.1
      change c ≤ c - t at hh
      omega
    have filter : (∑ q ∈ S, toep d R k q * v q) = ∑ q ∈ S, coeff (c - q.val) R * v q := by
      refine sum_congr rfl fun q hx => ?_
      have le : q ≤ k := Fin.le_def.mpr ((mem_filter.mp hx).2.1.trans (Nat.sub_le _ _))
      rw [toep, of_apply, ite_eq_left le]
    have extra : (∑ q ∈ univ.filter (fun q => q ∉ S), toep d R k q * v q) = v k := by
      rw [sum_eq_single_of_mem k (by simp [kS])]
      · rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self, const, one_mul]
      · intro q qs ne
        by_cases qk : q ≤ k
        · have qc : q.val < c := Fin.lt_def.mp (lt_of_le_of_ne qk ne)
          by_cases qt : q.val ≤ c - t
          · have tp : wordX P q.val = 1 := by
              by_contra h
              exact (mem_filter.mp qs).2 (mem_filter.mpr ⟨mem_univ _, qt, h⟩)
            have z := lastColumn_test T.left T.span_left k q cd (qc.trans cd) tp
            have vz : v q = 0 := z.trans (ite_eq_right ne)
            rw [vz, mul_zero]
          · have ha : 0 < c - q.val := by omega
            have hb : c - q.val < t := by omega
            rw [toep, of_apply, ite_eq_left qk, show k.val = c from rfl, early _ ha hb, zero_mul]
        · rw [toep, of_apply, ite_eq_right qk, zero_mul]
    have split := sum_filter_add_sum_filter_not univ (fun q : Fin (d + 1) =>
      q.val ≤ c - t ∧ wordX P q.val ≠ 1) (fun q => toep d R k q * v q)
    have eS : univ.filter (fun q : Fin (d + 1) => q ∉ S) =
        univ.filter (fun q : Fin (d + 1) => ¬(q.val ≤ c - t ∧ wordX P q.val ≠ 1)) := by
      ext q
      simp [S]
    change (∑ q : Fin (d + 1), toep d R k q * v q) = v k + ∑ q ∈ S, coeff (c - q.val) R * v q
    rw [eS] at extra
    rw [← split]
    change (∑ q ∈ S, toep d R k q * v q) + _ = _
    rw [filter, extra, add_comm]
  change ent T.xM c (d - c) = (toep d R *ᵥ v) k - (toep d hS *ᵥ lastColumn T.right T.span_right k) k at e
  rw [raw, e, read, heat, width_heat_last T.right T.span_right k cd]
  change _ = (if wordX P c = 1 then 1 else 0) - (if wordX Zs c = 1 then 1 else 0) + _
  ring

/-- If both width tests exist, a true cut after every reachable
off-test site in the first heading makes the width defect zero. The
last item may be nontrivial; its length only has to fit below the real
opposite lag. This pays all pitch-grid seam sites. -/
theorem final_tiny_width_grid_of_short_last_item {F G P Zs : Diagram} {N d n f t b : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement) (t0 : 0 < t)
    (tc : t ≤ χ.ω.width) (lag : IsLag (capPair C).left (capPair C).right t)
    (cut : IsCut P b) (bc : b < χ.ω.width) (room : χ.ω.width - t ≤ b)
    (pTest : wordX P χ.ω.width = 1) (zTest : wordX Zs χ.ω.width = 1) :
    tinyDiag C χ.ω.width = 0 ∧
      ∀ i ≤ n, f ∣ i → tinyDiag C (d + i) = tinyDiag C (d - n + i) := by
  classical
  let T : Coequal P Zs d := capPair C
  obtain ⟨k, ek, e⟩ := final_tiny_width_cut_forward_defect data t0 tc lag
  have z : tinyDiag C χ.ω.width = 0 := by
    rw [e, ite_eq_left pTest, ite_eq_left zTest, sub_self, zero_add]
    refine sum_eq_zero fun q qin => ?_
    have qb := ((mem_filter.mp qin).2.1).trans room
    rw [width_heat_before_later_cut T.left T.span_left k q cut (by rwa [ek]) qb, mul_zero]
  exact ⟨z, final_tiny_width_pays_grid data pitch z⟩

private theorem width_input_bracket {A : Diagram} (hA : IsConnectedSkew A) {c : ℕ} (c0 : 0 < c)
    (cut : IsCut A c) (input : wordY A c = 1) : wordX A c = 1 ∧ IsCut A (c - 1) := by
  have cd := cut.1
  have ht := (closedWord_wordX_wordY hA).height_pos (c - 1) (by omega)
  change 0 < heightB A (c - 1) at ht
  have e := heightB_succ A (c - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c), input, cut.2] at e
  have b := ((closedWord_wordX_wordY hA).binary_le cd.le).1
  have test : wordX A c = 1 := by rcases b with h | h <;> omega
  exact ⟨test, ⟨by omega, by omega⟩⟩

private theorem width_input_of_earlier_column_zero {A : Diagram} {d : ℕ}
    (hA : IsConnectedSkew A) (hD : span A = d) (c : Fin (d + 1)) (cd : c.val < d)
    (test : wordX A c.val = 1) (earlier : ∀ q < c, lastColumn hA hD c q = 0) :
    wordY A c.val = 1 := by
  have heat0 : constantCoeff hS = 1 := by rw [hS, PowerSeries.constantCoeff_mk]; simp [hK, hPos]
  have h := toep_at_first heat0 c (lastColumn hA hD c) earlier
  rw [width_heat_last hA hD c cd, ite_eq_left test] at h
  have nz : lM hA hD c c ≠ 0 := by
    change lastColumn hA hD c c ≠ 0
    rw [← h]
    exact one_ne_zero
  exact (mem_filter.mp ((isProperInv_lM hA hD).support c c nz).1.1).2

private theorem width_only_right_test {A A' : Diagram} {d : ℕ} (T : Coequal A A' d)
    (c : Fin (d + 1)) (cut : IsCut A c.val) (cut' : IsCut A' c.val)
    (older : ∀ i < c.val, ent T.xM i (d - c.val) = 0)
    (no : wordX A c.val ≠ 1) (test : wordX A' c.val = 1) :
    ent T.xM c.val (d - c.val) = -1 ∧ wordY A' c.val = 1 := by
  have cd : c.val < d := T.span_left ▸ cut.1
  obtain ⟨small, e⟩ := width_column_transport T c cut cut' older
  have z := lastColumn_no_test T.left T.span_left c no
  rw [z, mulVec_zero, mulVec_zero, Pi.zero_apply, width_heat_last T.right T.span_right c cd,
    ite_eq_left test, zero_sub] at e
  have early (q : Fin (d + 1)) (qc : q < c) : lastColumn T.right T.span_right c q = 0 := by
    have a := small q qc
    rw [z, mulVec_zero, Pi.zero_apply] at a
    exact a.symm
  exact ⟨e, width_input_of_earlier_column_zero T.right T.span_right c cd test early⟩

/-- A single real last test is necessarily a singleton, not a closing
test of a larger item: the absent column and the measured lower
triangle kill all its preceding solves. The remaining diagonal is the
signed unit, so the pitch-grid defect in this branch cannot vanish. -/
theorem final_tiny_width_one_test_forces_singleton {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) :
    let c := χ.ω.width
    ((wordX P c = 1 ∧ wordX Zs c ≠ 1) → tinyDiag C c = 1 ∧ wordY P c = 1 ∧ IsCut P (c - 1)) ∧
    ((wordX P c ≠ 1 ∧ wordX Zs c = 1) → tinyDiag C c = -1 ∧ wordY Zs c = 1 ∧ IsCut Zs (c - 1)) := by
  dsimp only
  let c := χ.ω.width
  let T : Coequal P Zs d := capPair C
  obtain ⟨cut, cut'⟩ := final_tiny_width_cut_geometry data
  have cd : c < d := T.span_left ▸ cut.1
  let k : Fin (d + 1) := ⟨c, by omega⟩
  have older := width_earlier_columns data cd
  have raw : tinyDiag C c = ent T.xM c (d - c) := by
    unfold tinyDiag
    exact (final_large_lag_opposite_entry C (s := 1) cd cd.le (by omega) data.below (width_const C)).symm
  constructor
  · rintro ⟨test, no⟩
    have back (i : ℕ) (ic : i < c) : ent T.swap.xM i (d - c) = 0 := by
      rw [T.ent_swap, older i ic, neg_zero]
    obtain ⟨e, yy⟩ := width_only_right_test T.swap k cut' cut back no test
    change ent T.swap.xM c (d - c) = -1 at e
    rw [T.ent_swap, ← raw, neg_inj] at e
    exact ⟨e, yy, (width_input_bracket C.left data.widthPos cut yy).2⟩
  · rintro ⟨no, test⟩
    obtain ⟨e, yy⟩ := width_only_right_test T k cut cut' older no test
    exact ⟨raw.trans e, yy, (width_input_bracket C.right data.widthPos cut' yy).2⟩

private theorem width_both_tests_input_transfer {A A' : Diagram} {d : ℕ} (T : Coequal A A' d)
    (c : Fin (d + 1)) (c0 : 0 < c.val) (cut : IsCut A c.val) (cut' : IsCut A' c.val)
    (older : ∀ i < c.val, ent T.xM i (d - c.val) = 0)
    (input : wordY A c.val = 1) (test' : wordX A' c.val = 1) : wordY A' c.val = 1 := by
  have cd : c.val < d := T.span_right ▸ cut'.1
  have pre := (width_input_bracket T.left c0 cut input).2
  have ell0 (j : Fin (d + 1)) (jc : j < c) : lastColumn T.left T.span_left c j = 0 := by
    have jv := Fin.lt_def.mp jc
    exact lM_eq_zero_of_cut T.left T.span_left pre (by omega) (by omega)
  have equal := (width_column_transport T c cut cut' older).1
  apply width_input_of_earlier_column_zero T.right T.span_right c cd test'
  intro q qc
  rw [← equal q qc]
  change (∑ j, toep d (uS T.right * (uS T.left)⁻¹) q j * lastColumn T.left T.span_left c j) = _
  refine sum_eq_zero fun j _ => ?_
  by_cases jq : j ≤ q
  · rw [ell0 j (jq.trans_lt qc), mul_zero]
  · rw [toep, of_apply, ite_eq_right jq, zero_mul]

/-- If both real width tests exist and either input exists, the measured
lower comparison forces the other input too. Both sites are then
singleton brackets and the whole grid seam is paid. The only unresolved
both-test class has two genuine closing tests without a last input. -/
theorem final_tiny_width_both_tests_one_input {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (pTest : wordX P χ.ω.width = 1) (zTest : wordX Zs χ.ω.width = 1)
    (input : wordY P χ.ω.width = 1 ∨ wordY Zs χ.ω.width = 1) :
    (wordY P χ.ω.width = 1 ∧ wordY Zs χ.ω.width = 1) ∧
    tinyDiag C χ.ω.width = 0 ∧ ∀ i ≤ n, f ∣ i → tinyDiag C (d + i) = tinyDiag C (d - n + i) := by
  let c := χ.ω.width
  let T : Coequal P Zs d := capPair C
  obtain ⟨cut, cut'⟩ := final_tiny_width_cut_geometry data
  have cd : c < d := T.span_left ▸ cut.1
  let k : Fin (d + 1) := ⟨c, by omega⟩
  have earlier := width_earlier_columns data cd
  have pp : wordY P c = 1 ∧ wordY Zs c = 1 := by
    rcases input with a | a
    · exact ⟨a, width_both_tests_input_transfer T k data.widthPos cut cut' earlier a zTest⟩
    · have back (i : ℕ) (ic : i < c) : ent T.swap.xM i (d - c) = 0 := by
        rw [T.ent_swap, earlier i ic, neg_zero]
      exact ⟨width_both_tests_input_transfer T.swap k data.widthPos cut' cut back a pTest, a⟩
  have preP := (width_input_bracket C.left data.widthPos cut pp.1).2
  have preZ := (width_input_bracket C.right data.widthPos cut' pp.2).2
  have value : tinyDiag C c = 0 := by
    unfold tinyDiag
    rw [← final_large_lag_opposite_entry C (s := 1) cd cd.le (by omega) data.below (width_const C)]
    have e := SkewExistenceAyb.Layers.ent_xM T cd.le (Nat.sub_le d c)
    change ent T.xM c (d - c) = kernelEntry T.right T.span_right c c - kernelEntry T.left T.span_left c c at e
    rw [e, final_tiny_grid_diagonal_of_real_bracket T.right T.span_right data.widthPos cd preZ cut',
      final_tiny_grid_diagonal_of_real_bracket T.left T.span_left data.widthPos cd preP cut, pTest, zTest,
      Int.cast_one, sub_self]
  exact ⟨pp, value, final_tiny_width_pays_grid data pitch value⟩

/-- A first input discrepancy *at* the real width cut cannot have two
present last tests. The two heat equations there have identical earlier
coefficients and the same unit heat diagonal. With one test present, its
singleton and the signed unit defect are therefore forced. -/
theorem final_tiny_width_lag_at_cut {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f)
    (lag : IsLag (capPair C).left (capPair C).right χ.ω.width)
    (someTest : wordX P χ.ω.width = 1 ∨ wordX Zs χ.ω.width = 1) :
    let c := χ.ω.width
    (wordX P c = 1 ∧ wordX Zs c ≠ 1 ∧ tinyDiag C c = 1) ∨
      (wordX P c ≠ 1 ∧ wordX Zs c = 1 ∧ tinyDiag C c = -1) := by
  dsimp only
  let c := χ.ω.width
  let T := capPair C
  obtain ⟨pCut, zCut⟩ := final_tiny_width_cut_geometry data
  have noBoth (a : wordX P c = 1) (b : wordX Zs c = 1) : False := by
    have pc : c ≤ span P := pCut.1.le
    have zc : c ≤ span Zs := zCut.1.le
    have ap : c ∈ boundaryX P := by simp [boundaryX, a, pc]
    have bz : c ∈ boundaryX Zs := by simp [boundaryX, b, zc]
    have e := (vA_test T.right bz zCut.1.ne).trans (vA_test T.left ap pCut.1.ne).symm
    unfold vA heat at e
    have lowSum :
        ∑ j ∈ range c, hK (c - j) * uA T.right j =
        ∑ j ∈ range c, hK (c - j) * uA T.left j :=
      sum_congr rfl fun j hj => by rw [lag.agree j (mem_range.mp hj)]
    have h0 : hK 0 = 1 := by simp [hK, hPos]
    rw [sum_range_succ, sum_range_succ, lowSum, Nat.sub_self, h0, one_mul, one_mul] at e
    exact lag.differ (add_left_cancel e)
  obtain ⟨wl, wr⟩ := final_tiny_width_one_test_forces_singleton data
  rcases someTest with a | b
  · have nb : wordX Zs c ≠ 1 := noBoth a
    exact Or.inl ⟨a, nb, (wl ⟨a, nb⟩).1⟩
  · have na : wordX P c ≠ 1 := fun a => noBoth a b
    exact Or.inr ⟨na, b, (wr ⟨na, b⟩).1⟩

private abbrev portVal (A : Diagram) := SkewRestorationClock.Words.support (wordX A) (wordY A)

/-- The actual two marked slots determine all four width seats. The
input in the first cap is the `(Y,c)` port, and the input in the turned
head is the `(X,0)` port. These are different tests from the conditions
for the two last tests to be missing. -/
theorem final_tiny_width_four_port_seats {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement) :
    let c := χ.ω.width
    ∃ pY pX : Label × ℕ, pY ≠ pX ∧
      (wordX P c = 1 ↔ (Label.X, c) ≠ pY ∧ (Label.X, c) ≠ pX) ∧
      (wordX Zs c = 1 ↔ (Label.Y, 0) ≠ pY ∧ (Label.Y, 0) ≠ pX) ∧
      (wordY P c = 1 ↔ (Label.Y, c) = pY ∨ (Label.Y, c) = pX) ∧
      (wordY Zs c = 1 ↔ (Label.X, 0) = pY ∨ (Label.X, 0) = pX) := by
  classical
  dsimp only
  let c := χ.ω.width
  let J := span χ.D
  let A : Coequal P (rotate Zs) d := (cap_input C).1
  obtain ⟨w, pY, pX, wf, _, _, spanP, wc, Fr, _, _⟩ := exists_frame pitch data.legalLeft data.leftChart data.pitch
  have ec : w = c := wc.symm
  subst w
  have cf : c < f := wf
  have sp : d = J * f + c := A.span_left.symm.trans spanP
  have J' : J = span χ'.D := data.outerSpan.symm
  obtain ⟨sP, hP, pp, fp⟩ := Fr.comp χ.D data.legalLeft.1 rfl
  obtain ⟨sZ, hZ, zp, fz⟩ := Fr.comp χ'.D data.legalRight.1 data.outerSpan
  change span (χ.ω.compose χ.D) = J * f + c at sP
  change span (χ.ω.compose χ'.D) = J * f + c at sZ
  have realZ : IsTranslate (χ.ω.compose χ'.D) (rotate Zs) := by
    rw [← data.sameInner]
    exact data.rightChart
  have p (l : Label) (b : ℕ) (bd : b ≤ d) :
      portVal P l b = portVal (χ.ω.compose χ.D) l b := by
    obtain ⟨x, y⟩ := words_of_isTranslate hP data.leftChart (show b ≤ span (χ.ω.compose χ.D) by omega)
    cases l <;> simp [portVal, SkewRestorationClock.Words.support, x, y]
  have z (l : Label) (b : ℕ) (bd : b ≤ d) :
      portVal (rotate Zs) l b = portVal (χ.ω.compose χ'.D) l b := by
    obtain ⟨x, y⟩ := words_of_isTranslate hZ realZ (show b ≤ span (χ.ω.compose χ'.D) by omega)
    cases l <;> simp [portVal, SkewRestorationClock.Words.support, x, y]
  have ports (l : Label) (k : ℕ) (kc : k ≤ c) :
      portVal P l k = portVal (rotate Zs) l (J * f + k) +
        if (l, k) = pY ∨ (l, k) = pX then 1 else 0 := by
    rw [p l k (by omega), z l _ (by omega)]
    have a := pp 0 (Nat.zero_le _)
    have b := zp J le_rfl
    by_cases hy : (l, k) = pY
    · rw [ite_eq_left (Or.inl hy)]
      subst pY
      have e : portVal (χ.ω.compose χ.D) l k = 1 := by
        simpa only [Nat.zero_mul, zero_add] using a.1.trans (wordY_zero χ.D)
      have e' : portVal (χ.ω.compose χ'.D) l (J * f + k) = 0 :=
        b.1.trans (by change wordY χ'.D J = 0; rw [J', wordY_span data.legalRight.1])
      rw [e, e', zero_add]
    · by_cases hx : (l, k) = pX
      · rw [ite_eq_left (Or.inr hx)]
        subst pX
        have e : portVal (χ.ω.compose χ.D) l k = 1 := by
          simpa only [Nat.zero_mul, zero_add, SkewRestorationClock.Words.support, wordX_zero, sub_zero] using a.2
        have e' : portVal (χ.ω.compose χ'.D) l (J * f + k) = 0 :=
          b.2.trans (by change 1 - wordX χ'.D J = 0; rw [J', wordX_span data.legalRight.1, sub_self])
        rw [e, e', zero_add]
      · rw [ite_eq_right (not_or.mpr ⟨hy,hx⟩), add_zero]
        have kf : k < f := by omega
        have kmod : (J * f + k) % f = k := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt kf]
        have le : k ≤ span χ.D * f + χ.ω.width := by change k ≤ J * f + c; omega
        have le' : J * f + k ≤ span χ.D * f + χ.ω.width := by change J * f + k ≤ J * f + c; omega
        exact (fp l k kf hy hx k le (Nat.mod_eq_of_lt kf)).1.trans (fz l k kf hy hx _ le' kmod).1.symm
  have x := wordX_rotate A.right (show c ≤ span (rotate Zs) by rw [A.span_right]; omega)
  have y := wordY_rotate A.right (show c ≤ span (rotate Zs) by rw [A.span_right]; omega)
  rw [rotate_rotate, A.span_right, show d - c = J * f by omega] at x y
  refine ⟨pY, pX, Fr.ne, ?_, ?_, ?_, ?_⟩
  · change wordX P c = 1 ↔ (Label.X, c) ≠ pY ∧ (Label.X, c) ≠ pX
    have e := ports .X c le_rfl
    change 1 - wordX P c = 1 - wordX (rotate Zs) (J * f + c) + _ at e
    rw [← sp, ← A.span_right, wordX_span A.right, sub_self, zero_add] at e
    rw [← not_or]
    by_cases port : (Label.X, c) = pY ∨ (Label.X, c) = pX
    · rw [ite_eq_left port] at e
      exact ⟨fun h => (by omega : False).elim, fun h => (h port).elim⟩
    · rw [ite_eq_right port] at e
      exact ⟨fun _ => port, fun _ => by omega⟩
  · change wordX Zs c = 1 ↔ (Label.Y, 0) ≠ pY ∧ (Label.Y, 0) ≠ pX
    have e := ports .Y 0 (Nat.zero_le _)
    change wordY P 0 = wordY (rotate Zs) (J * f + 0) + _ at e
    rw [wordY_zero, add_zero, ← x] at e
    rw [← not_or]
    by_cases port : (Label.Y, 0) = pY ∨ (Label.Y, 0) = pX
    · rw [ite_eq_left port] at e
      exact ⟨fun h => (by omega : False).elim, fun h => (h port).elim⟩
    · rw [ite_eq_right port] at e
      exact ⟨fun _ => port, fun _ => by omega⟩
  · change wordY P c = 1 ↔ (Label.Y, c) = pY ∨ (Label.Y, c) = pX
    have e := ports .Y c le_rfl
    change wordY P c = wordY (rotate Zs) (J * f + c) + _ at e
    rw [← sp, ← A.span_right, wordY_span A.right, zero_add] at e
    by_cases port : (Label.Y, c) = pY ∨ (Label.Y, c) = pX
    · rw [ite_eq_left port] at e
      exact ⟨fun _ => port, fun _ => e⟩
    · rw [ite_eq_right port] at e
      exact ⟨fun h => (by omega : False).elim, fun h => (port h).elim⟩
  · change wordY Zs c = 1 ↔ (Label.X, 0) = pY ∨ (Label.X, 0) = pX
    have e := ports .X 0 (Nat.zero_le _)
    change 1 - wordX P 0 = 1 - wordX (rotate Zs) (J * f + 0) + _ at e
    rw [wordX_zero, sub_zero, add_zero, ← y] at e
    by_cases port : (Label.X, 0) = pY ∨ (Label.X, 0) = pX
    · rw [ite_eq_left port] at e
      exact ⟨fun _ => port, fun _ => by omega⟩
    · rw [ite_eq_right port] at e
      exact ⟨fun h => (by omega : False).elim, fun h => (port h).elim⟩

/-- The crossed extreme ports give real last inputs as well as both
last tests. This physical port layout pays the whole tiny pitch grid;
no agreement of the two complete head masks or monics is needed. -/
theorem final_tiny_width_crossed_ports_pay_grid {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (seats : wordY P χ.ω.width = 1 ∧ wordY Zs χ.ω.width = 1) :
    tinyDiag C χ.ω.width = 0 ∧ ∀ i ≤ n, f ∣ i → tinyDiag C (d + i) = tinyDiag C (d - n + i) := by
  obtain ⟨p, z⟩ := final_tiny_width_cut_geometry data
  have pTest := (width_input_bracket C.left data.widthPos p seats.1).1
  have zTest := (width_input_bracket C.right data.widthPos z seats.2).1
  exact (final_tiny_width_both_tests_one_input data pitch pTest zTest (Or.inl seats.1)).2

/-- A positive fitted leading step gives the true opposite lag; if the
two actual head words agree through their width cuts, that lag is
strictly later and the whole pitch grid is paid. -/
theorem final_tiny_width_matched_heads_pay_grid {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement)
    (interior : ∀ j, 0 < j → j + n < d → B (j + n) = B j)
    (words : ∀ i ≤ χ.ω.width, wordX P i = wordX Zs i ∧ wordY P i = wordY Zs i) :
    tinyDiag C χ.ω.width = 0 ∧ ∀ i ≤ n, f ∣ i → tinyDiag C (d + i) = tinyDiag C (d - n + i) := by
  obtain ⟨t, t0, _, lag⟩ := final_tiny_width_opposite_lag data interior
  have after := final_tiny_width_lag_after_matched_heads data lag words
  have z := final_tiny_width_zero_before_lag data t0 after lag
  exact ⟨z, final_tiny_width_pays_grid data pitch z⟩

/-- The two actual slots distinguish the crossed, paid layout from the
only possible single-test layouts. A single width test requires both
extreme slots with the same label; no assumption on a mixed mark's
other private sites is made. -/
theorem final_tiny_width_port_layouts {F G P Zs : Diagram} {N d n f : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f) (pitch : PitchStatement) :
    let c := χ.ω.width
    ∃ S : Finset (Label × ℕ), S.card = 2 ∧
      ((Label.Y, c) ∈ S → (Label.X, 0) ∈ S →
        tinyDiag C c = 0 ∧ ∀ i ≤ n, f ∣ i → tinyDiag C (d + i) = tinyDiag C (d - n + i)) ∧
      ((wordX P c = 1 ∧ wordX Zs c ≠ 1) →
        S = {(Label.Y, 0), (Label.Y, c)} ∧ tinyDiag C c = 1) ∧
      ((wordX P c ≠ 1 ∧ wordX Zs c = 1) →
        S = {(Label.X, 0), (Label.X, c)} ∧ tinyDiag C c = -1) := by
  classical
  dsimp only
  let c := χ.ω.width
  obtain ⟨pY, pX, ne, pTest, zTest, pInput, zInput⟩ := final_tiny_width_four_port_seats data pitch
  obtain ⟨pOnly, zOnly⟩ := final_tiny_width_one_test_forces_singleton data
  let S : Finset (Label × ℕ) := {pY, pX}
  have sc : S.card = 2 := by simp [S, ne]
  refine ⟨S, sc, ?_, ?_, ?_⟩
  · intro p z
    exact final_tiny_width_crossed_ports_pay_grid data pitch
      ⟨pInput.mpr (by simpa [S] using p), zInput.mpr (by simpa [S] using z)⟩
  · intro solo
    have a : (Label.Y, 0) ∈ S := by
      by_contra no
      apply solo.2
      apply zTest.mpr
      simpa [S] using no
    have b : (Label.Y, c) ∈ S := by simpa [S] using pInput.mp (pOnly solo).2.1
    have cc : (Label.Y, 0) ≠ (Label.Y, c) := by
      intro h
      have := congrArg Prod.snd h
      have := data.widthPos
      omega
    have eq : ({(Label.Y, 0), (Label.Y, c)} : Finset _) = S := by
      apply eq_of_subset_of_card_le
      · intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact a
        · exact b
      · simp [cc, sc]
    exact ⟨eq.symm, (pOnly solo).1⟩
  · intro solo
    have a : (Label.X, 0) ∈ S := by simpa [S] using zInput.mp (zOnly solo).2.1
    have b : (Label.X, c) ∈ S := by
      by_contra no
      apply solo.1
      apply pTest.mpr
      simpa [S] using no
    have cc : (Label.X, 0) ≠ (Label.X, c) := by
      intro h
      have := congrArg Prod.snd h
      have := data.widthPos
      omega
    have eq : ({(Label.X, 0), (Label.X, c)} : Finset _) = S := by
      apply eq_of_subset_of_card_le
      · intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact a
        · exact b
      · simp [cc, sc]
    exact ⟨eq.symm, (zOnly solo).1⟩

/-- The actual normalized last-test columns agree not just at their
last coefficient but on every measured row through the width when
the opposite lag is later. The same genuine `c` is used on both
headings. -/
theorem final_tiny_width_normalized_columns_before_lag {F G P Zs : Diagram} {N d n f t : ℕ}
    {C : CapData F G P Zs N d 0} {χ χ' : Chart} {B : ℕ → HField}
    (data : TinyUnalignedSeam C χ χ' B n f)
    (t0 : 0 < t) (ct : χ.ω.width < t) (lag : IsLag (capPair C).left (capPair C).right t) :
    let T := capPair C
    ∃ k : Fin (d + 1), k.val = χ.ω.width ∧ ∀ i ≤ k,
      (toep d (uS T.left)⁻¹ *ᵥ fun j => lM T.left T.span_left j k) i =
        (toep d (uS T.right)⁻¹ *ᵥ fun j => lM T.right T.span_right j k) i := by
  dsimp only
  let T : Coequal P Zs d := capPair C
  let c := χ.ω.width
  obtain ⟨cut, cut'⟩ := final_tiny_width_cut_geometry data
  have cd : c < d := T.span_left ▸ cut.1
  let k : Fin (d + 1) := ⟨c, by omega⟩
  refine ⟨k, rfl, fun i ik => ?_⟩
  have id' : i.val ≤ d := by have := i.isLt; omega
  have it : i.val < t := (Fin.le_def.mp ik).trans_lt ct
  have z := rows_below_lag T t0 (fun j jt => (lag.agree j jt).symm) it id'
    (d - c) (Nat.sub_le _ _)
  rw [SkewExistenceAyb.Layers.ent_xM T id' (Nat.sub_le d c)] at z
  change kernelEntry T.right T.span_right i.val k.val -
    kernelEntry T.left T.span_left i.val k.val = 0 at z
  rw [lastColumn_kernel T.right T.span_right k i ik cut',
    lastColumn_kernel T.left T.span_left k i ik cut, neg_sub_neg, sub_eq_zero] at z
  exact z

end SkewExistenceAyb.CyclicPass
