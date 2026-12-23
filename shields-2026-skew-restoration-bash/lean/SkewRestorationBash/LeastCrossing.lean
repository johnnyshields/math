/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.FixedCap.Blocks
import SkewCoframeRigidity.FixedCap.ZeroRange
import SkewCoframeRigidity.Unshifted.Endpoints
import SkewRestorationBash.CommonCut
import SkewRestorationBash.PhysicalRawShift

/-!
# The placed component in a first crossing

The tied coframe row equation reduces on a complete cut prefix to a single terminal input.
At a positively placed connected block that terminal input reads its own inverse corner;
a unit or a shorter block contributes zero at the farther letter. The physical field is
included in the coherent field by the existing normalized embedding: `physicalCoframe_map`
identifies its image with the coherent coframe. Only positive letter derivatives are tested.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity (IsNorm)
open SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap (dCoframe coeff_rowPos_dCoframe suppCols_dCoframe
  coeff_rowPos_supp coeff_coframe_series coeff_dSeries letterDeriv letterDeriv_apply_letter
  letterDeriv_mul letterDeriv_coeff_mul dSeries_letterSeries dSeries CutAt BlockRel)

private noncomputable def derivativeInput {n : ℕ}
    (D : BetaDiagram (n + 1)) (t : ℕ) (i : Fin n) : CohField :=
  -(if t ≤ rowPos D i then (coframe D).coeff (rowPos D i - t) else 0)

private theorem derivative_input_eq_zero_of_row_lt {n : ℕ} {D : BetaDiagram (n + 1)}
    {t : ℕ} {i : Fin n} (hi : rowPos D i < t) : derivativeInput D t i = 0 := by
  simp [derivativeInput, not_le.mpr hi]

private theorem derivative_input_at_terminal {n : ℕ} {D : BetaDiagram (n + 1)}
    {t : ℕ} {i : Fin n} (hi : rowPos D i = t) : derivativeInput D t i = -1 := by
  simp [derivativeInput, hi, coframe_coeff_zero]

/-- Differentiation at a tied letter gives the complete incoming derivative vector of the
original proper solve, including all repeated occurrences in the original coframe. -/
theorem coframe_derivative_row_solve {n : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) (t : ℕ) :
    properMatrixOf cohLetters D *ᵥ
      (fun j => letterDeriv t ((coframe D).coeff (colPos D j))) = derivativeInput D t := by
  funext i
  have h := coeff_rowPos_dCoframe hD t i
  rw [coeff_rowPos_supp D (suppCols_dCoframe t D) i] at h
  simpa only [dCoframe, coeff_dSeries, coeff_coframe_series, derivativeInput] using h

private theorem coframe_derivative_full_solve {n : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) (t : ℕ) :
    (fun j => letterDeriv t ((coframe D).coeff (colPos D j))) =
      (properMatrixOf cohLetters D)⁻¹ *ᵥ derivativeInput D t := by
  rw [← coframe_derivative_row_solve hD t, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (properDet_cohLetters_ne_zero hD).isUnit, Matrix.one_mulVec]

private theorem coherent_flag_matrix_eq {n : ℕ} (D : BetaDiagram (n + 1)) :
    cutRawMatrix (letterOf cohLetters) (rowPos D) (colPos D) = properMatrixOf cohLetters D := by
  ext i j
  change letterOf cohLetters ((rowPos D i : ℤ) - colPos D j) =
    letterOf cohLetters (D.row i.succ - D.col j.castSucc)
  rw [rowPos_sub_colPos]

private theorem derivative_at_col_zero_before_cut {n : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) {L t : ℕ} (hcut : HasSquareCutBefore (rowPos D) (colPos D) L)
    (hLt : L ≤ t) {i : Fin n} (hi : colPos D i < L) :
    letterDeriv t ((coframe D).coeff (colPos D i)) = 0 := by
  let i₀ : BeforeCut (rowPos D) L := ⟨i, (hcut i).mpr hi⟩
  have hunit : IsUnit (cutRawMatrix (letterOf cohLetters) (rowPos D) (colPos D)) := by
    rw [coherent_flag_matrix_eq]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (properDet_cohLetters_ne_zero hD).isUnit
  have hr := inverse_mulVec_before_cut (letterOf cohLetters)
    (fun _ hs => letterOf_of_neg cohLetters hs) (rowPos D) (colPos D) L hcut hunit
    (derivativeInput D t) i₀
  simp only [coherent_flag_matrix_eq] at hr
  have hb : derivativeInput D t ∘ (Subtype.val : BeforeCut (rowPos D) L → Fin n) = 0 := by
    funext j
    exact derivative_input_eq_zero_of_row_lt (lt_of_lt_of_le j.property hLt)
  rw [hb, Matrix.mulVec_zero] at hr
  exact (congrFun (coframe_derivative_full_solve hD t) i).trans hr

/-- A coefficient below a genuine square cut fixes every raw at or above the cut. This gives
zero for a shorter earlier component or a unit, without deleting that unit from the matrix. -/
theorem coframe_derivative_zero_before_actual_cut {n : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) {L t k : ℕ} (hcut : HasSquareCutBefore (rowPos D) (colPos D) L)
    (hk : k < L) (hLt : L ≤ t) : letterDeriv t ((coframe D).coeff k) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · rw [coframe_coeff_zero, SkewCoframeRigidity.FixedCap.letterDeriv_one]
  by_cases hm : k ∈ colSet D
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hm
    exact derivative_at_col_zero_before_cut hD hcut hLt hk
  · have hz : (coframe D).coeff k = 0 := not_ne_iff.mp
      (fun h => hm ((coframe_coeff_ne_zero_iff hD hk₀).mp h))
    rw [hz, map_zero]

/-- The opposite reading contributes zero if the selected positive column slot is absent. -/
theorem coframe_derivative_zero_of_missing_column {n : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) {q t : ℕ} (hq : 0 < q) (hno : q ∉ colSet D) :
    letterDeriv t ((coframe D).coeff q) = 0 := by
  have hz : (coframe D).coeff q = 0 := not_ne_iff.mp
    (fun h => hno ((coframe_coeff_ne_zero_iff hD hq).mp h))
  rw [hz, map_zero]

/-- A later unit or new positive component at the boundary is not part of the earlier
readout. The vanishing applies to all earlier outputs, not to the unit's own flag. -/
theorem coframe_derivative_before_boundary_flag {n : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) {L t q : ℕ} (hcut : HasSquareCutBefore (rowPos D) (colPos D) L)
    (hq : q < L) (hLt : L ≤ t) : rawLetterDerivation t ((coframe D).coeff q) = 0 := by
  rw [raw_letter_derivation_apply]
  exact coframe_derivative_zero_before_actual_cut hD hcut hq hLt

private theorem connected_top_quotient_ne_zero {m : ℕ} {E : BetaDiagram (m + 1)}
    (hE : E.Connected) : topQuotient E ≠ 0 := by
  intro hzero
  have hs := schurOf_eq_cornerOf_mul_topQuotientOf cohLetters E
    (properDet_cohLetters_ne_zero hE)
  rw [show topQuotientOf cohLetters E = topQuotient E from rfl, hzero, mul_zero] at hs
  exact SkewCoframeRigidity.FixedCap.schurOf_cohLetters_ne_zero E hs

/-- The complete connected inverse at its least-column/last-row corner is the reciprocal of the
true top quotient. This is obtained from the actual bordered solve, not a nonzero-entry premise. -/
theorem connected_inverse_extreme_entry {m : ℕ} {E : BetaDiagram (m + 1)}
    (hE : E.Connected) : (fullMatrixOf cohLetters E)⁻¹ (Fin.last m) 0 = (topQuotient E)⁻¹ := by
  let A := fullMatrixOf cohLetters E
  let v : Fin (m + 1) → CohField := Fin.snoc (coframeVecOf cohLetters E) 1
  have hA : A.det ≠ 0 := SkewCoframeRigidity.FixedCap.schurOf_cohLetters_ne_zero E
  have hv : A *ᵥ v = Pi.single 0 (topQuotient E) :=
    SkewCoframeRigidity.Unshifted.fullMatrixOf_mulVec_coframe cohLetters E
      (properDet_cohLetters_ne_zero hE)
  have hv' : v = A⁻¹ *ᵥ Pi.single 0 (topQuotient E) := by
    rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA.isUnit, Matrix.one_mulVec]
  have h := congrFun hv' (Fin.last m)
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0] at h
  · have hmul : A⁻¹ (Fin.last m) 0 * topQuotient E = 1 := by
      simpa [v] using h.symm
    exact ((eq_div_iff (connected_top_quotient_ne_zero hE)).2 hmul).trans (one_div _)
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · simp

/-- The quotient has fresh top slope one. The entire coframe is fixed by that derivative
because all proper flags lie below the connected span. -/
theorem connected_top_quotient_fresh_derivative {m : ℕ} {E : BetaDiagram (m + 1)}
    (hE : E.Connected) : letterDeriv (span E) (topQuotient E) = 1 := by
  let v := span E
  have hcut : HasSquareCutBefore (rowPos E) (colPos E) v := fun i =>
    ⟨fun _ => colPos_lt_span E i, fun _ => rowPos_lt_span E i⟩
  have hco : dSeries v (coframe E : PowerSeries CohField) = 0 := by
    ext k
    rw [coeff_dSeries, coeff_coframe_series, map_zero]
    by_cases hk : k < v
    · exact coframe_derivative_zero_before_actual_cut hE hcut hk le_rfl
    have hp : 0 < k := lt_of_lt_of_le (span_pos E) (le_of_not_gt hk)
    apply coframe_derivative_zero_of_missing_column hE hp
    intro hmem
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hmem
    exact hk (colPos_lt_span E j)
  change letterDeriv v (PowerSeries.coeff v (letterSeries * (coframe E : PowerSeries CohField))) = 1
  rw [letterDeriv_coeff_mul, hco, mul_zero, map_zero, add_zero, dSeries_letterSeries,
    PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_coframe_series,
    coframe_coeff_zero]

/-- Read the placed connected component that starts at positive `q` and ends at `t`. The index
map covers exactly the actual retained flags in that interval. The two genuine outer cuts retain
all incoming crossings in the original solve, but exclude later columns and make the earlier
coframe derivative zero. The result is the complete component's inverse corner at the terminal
row, derived from the original row equations. -/
theorem coframe_derivative_at_placed_component {n m : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) (E : BetaDiagram (m + 1)) (hE : E.Connected) (hEn : IsNorm E)
    (q : ℕ) (hcut : HasSquareCutBefore (rowPos D) (colPos D) q)
    (e : Fin (m + 1) ≃ {j : Fin n // q ≤ colPos D j ∧ colPos D j ≤ q + span E})
    (hrow : ∀ i, (rowPos D (e i).val : ℤ) = q + E.row i)
    (hcol : ∀ i, (colPos D (e i).val : ℤ) = q + E.col i) :
    letterDeriv (q + span E) ((coframe D).coeff q) = -(topQuotient E)⁻¹ := by
  classical
  let t := q + span E
  let M := properMatrixOf cohLetters D
  let u : Fin n → CohField := fun j => letterDeriv t ((coframe D).coeff (colPos D j))
  let w : Fin (m + 1) → CohField := fun j => u (e j).val
  have hu : M *ᵥ u = derivativeInput D t := coframe_derivative_row_solve hD t
  have hR : E.row 0 = (span E : ℤ) := row_zero_eq E hEn
  have hrow_le (i : Fin (m + 1)) : rowPos D (e i).val ≤ t := by
    have h := E.row_strictAnti.antitone (Fin.zero_le i)
    have hp := hrow i
    omega
  have hentries (i j : Fin (m + 1)) :
      fullMatrixOf cohLetters E i j = M (e i).val (e j).val := by
    change letterOf cohLetters (E.row i - E.col j) =
      letterOf cohLetters (D.row (e i).val.succ - D.col (e j).val.castSucc)
    rw [← rowPos_sub_colPos]
    congr 1
    rw [hrow, hcol]
    omega
  have hlocal : fullMatrixOf cohLetters E *ᵥ w = -(Pi.single 0 1 : Fin (m + 1) → CohField) := by
    funext i
    let f : Fin n → CohField := fun j => M (e i).val j * u j
    have hsum : (fullMatrixOf cohLetters E *ᵥ w) i = ∑ j, f j := by
      calc
        _ = ∑ j : Fin (m + 1), f (e j).val := by
          simp only [Matrix.mulVec, dotProduct, hentries, w, f]
        _ = ∑ j : {j : Fin n // q ≤ colPos D j ∧ colPos D j ≤ t}, f j.val :=
          e.sum_comp (fun x : {j : Fin n // q ≤ colPos D j ∧ colPos D j ≤ t} => f x.val)
        _ = ∑ j, f j := by
          rw [← Finset.sum_subtype (Finset.univ.filter (fun j : Fin n =>
            q ≤ colPos D j ∧ colPos D j ≤ t)) (fun j => by simp) f]
          apply Finset.sum_filter_of_ne
          intro j _ hj
          by_cases hlow : colPos D j < q
          · have hz : u j = 0 := derivative_at_col_zero_before_cut hD hcut (by omega) hlow
            exact (hj (by simp [f, hz])).elim
          by_cases hhigh : t < colPos D j
          · have hz : M (e i).val j = 0 := by
              change letterOf cohLetters (D.row (e i).val.succ - D.col j.castSucc) = 0
              rw [← rowPos_sub_colPos]
              apply letterOf_of_neg
              have hi := hrow_le i
              omega
            exact (hj (by simp [f, hz])).elim
          exact ⟨by omega, by omega⟩
    change (fullMatrixOf cohLetters E *ᵥ w) i = _
    rw [hsum]
    change (M *ᵥ u) (e i).val = _
    rw [hu]
    by_cases hi : i = 0
    · subst i
      rw [derivative_input_at_terminal (by have h := hrow (0 : Fin (m + 1)); omega)]
      simp
    · have hlt : rowPos D (e i).val < t := by
        have h := E.row_strictAnti (Fin.pos_iff_ne_zero.mpr hi)
        have hp := hrow i
        omega
      rw [derivative_input_eq_zero_of_row_lt hlt, Pi.neg_apply, Pi.single_eq_of_ne hi, neg_zero]
  have ht : (fullMatrixOf cohLetters E).det ≠ 0 :=
    SkewCoframeRigidity.FixedCap.schurOf_cohLetters_ne_zero E
  have hw : w = (fullMatrixOf cohLetters E)⁻¹ *ᵥ (-(Pi.single 0 1 : Fin (m + 1) → CohField)) := by
    rw [← hlocal, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ht.isUnit, Matrix.one_mulVec]
  have hq : colPos D (e (Fin.last m)).val = q := by
    have h := hcol (Fin.last m)
    change E.col (Fin.last m) = 0 at hEn
    omega
  have hc := congrFun hw (Fin.last m)
  rw [Matrix.mulVec_neg, Matrix.mulVec_single_one, Pi.neg_apply, Matrix.col_apply,
    connected_inverse_extreme_entry hE] at hc
  change letterDeriv t ((coframe D).coeff (colPos D (e (Fin.last m)).val)) = _ at hc
  rwa [hq] at hc

/-- A genuine placed positive component reaching the common terminal supplies the monic response
required by the final paired coefficient argument. -/
theorem placed_component_monic_cut_response {n m : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) (E : BetaDiagram (m + 1)) (hE : E.Connected) (hEn : IsNorm E)
    (q : ℕ) (hcut : HasSquareCutBefore (rowPos D) (colPos D) q)
    (e : Fin (m + 1) ≃ {j : Fin n // q ≤ colPos D j ∧ colPos D j ≤ q + span E})
    (hrow : ∀ i, (rowPos D (e i).val : ℤ) = q + E.row i)
    (hcol : ∀ i, (colPos D (e i).val : ℤ) = q + E.col i) :
    IsMonicCutResponse (span E) (letterDeriv (q + span E) ((coframe D).coeff q)) ∧
      letterDeriv (q + span E) ((coframe D).coeff q) ≠ 0 := by
  have hread := coframe_derivative_at_placed_component hD E hE hEn q hcut e hrow hcol
  rw [hread]
  refine ⟨Or.inr ⟨topQuotient E - cohLetters (span E), ?_, ?_, ?_⟩,
    neg_ne_zero.mpr (inv_ne_zero (connected_top_quotient_ne_zero hE))⟩
  · rw [map_sub, connected_top_quotient_fresh_derivative hE, letterDeriv_apply_letter,
      ite_eq_left rfl, sub_self]
  · rw [show cohLetters (span E) + (topQuotient E - cohLetters (span E)) =
      topQuotient E by ring]
    exact connected_top_quotient_ne_zero hE
  · rw [show cohLetters (span E) + (topQuotient E - cohLetters (span E)) =
      topQuotient E by ring]

/-! ### From the actual ordinal component to the physical placement -/

private theorem matched_col_le_row {n : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) (i : Fin n) : colPos D i ≤ rowPos D i := by
  have h : D.col i.castSucc ≤ D.row i.succ := hD.2 i.castSucc (by simp)
  have hdiff := rowPos_sub_colPos D i i
  omega

/-- A placed connected component with its actual matched positions and both genuine cuts.
The indices are the original proper indices, and the component is not a quotient by its whole. -/
def PlacedPositiveComponent {n : ℕ} (D : BetaDiagram (n + 1)) (q t : ℕ) : Prop :=
  ∃ (m : ℕ) (E : BetaDiagram (m + 1)), E.Connected ∧ IsNorm E ∧ t = q + span E ∧
    HasSquareCutBefore (rowPos D) (colPos D) q ∧
    HasSquareCutBefore (rowPos D) (colPos D) (t + 1) ∧
    ∃ e : Fin (m + 1) ≃ {j : Fin n // q ≤ colPos D j ∧ colPos D j ≤ q + span E},
      (∀ i, (rowPos D (e i).val : ℤ) = q + E.row i) ∧
      (∀ i, (colPos D (e i).val : ℤ) = q + E.col i)

/-- The physical endpoints and cuts of a canonical positive beta block. Both boundary
inequalities are obtained from the actual ordinal cuts, not imposed on synthetic flags. -/
theorem placed_positive_component_of_block_rel {n m s : ℕ}
    {D : BetaDiagram (n + 1)} (hD : D.Connected) (hDn : IsNorm D)
    {E : BetaDiagram (m + 1)} (hE : E.Connected) (hEn : IsNorm E)
    {a : ℤ} (hB : BlockRel D s m E a) (h₁ : CutAt D s) (h₂ : CutAt D (s + m + 1)) :
    PlacedPositiveComponent D a.toNat (a.toNat + span E) := by
  classical
  let q := a.toNat
  let t := q + span E
  let p (i : Fin (m + 1)) : Fin n := ⟨s + i.val, by have := hB.hr; omega⟩
  have ha : (q : ℤ) = a := Int.toNat_of_nonneg (hB.b0_nonneg hDn hEn)
  have hR (i : Fin (m + 1)) : (rowPos D (p i) : ℤ) = q + E.row i := by
    rw [rowPos_cast, hDn, sub_zero, ha]
    have hb := hB.row i
    change E.row i + a = D.row ⟨s + 1 + i.val, _⟩ at hb
    have he : (p i).succ = (⟨s + 1 + i.val, by have := hB.hr; omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      simp [p]
      omega
    rw [he, ← hb]
    ring
  have hC (i : Fin (m + 1)) : (colPos D (p i) : ℤ) = q + E.col i := by
    rw [colPos_cast, hDn, sub_zero, ha]
    change D.col ⟨s + i.val, _⟩ = a + E.col i
    rw [← hB.col i]
    ring
  have ht : rowPos D (p 0) = t := by
    have h := hR 0
    have hEtop := row_zero_eq E hEn
    omega
  have hq : colPos D (p (Fin.last m)) = q := by
    have h := hC (Fin.last m)
    change E.col (Fin.last m) = 0 at hEn
    omega
  have high_col (j : Fin n) (hj : j.val < s) : t < colPos D j := by
    have hl := h₁ (p 0) j (by simp [p]) hj
    have he := rowPos_sub_colPos D (p 0) j
    omega
  have low_row (j : Fin n) (hj : s + m + 1 ≤ j.val) : rowPos D j < q := by
    have hl := h₂ j (p (Fin.last m)) hj (by simp [p])
    have he := rowPos_sub_colPos D j (p (Fin.last m))
    omega
  have in_range (i : Fin (m + 1)) : q ≤ colPos D (p i) ∧ rowPos D (p i) ≤ t := by
    have hcl := E.col_strictAnti.antitone (Fin.le_last i)
    have hru := E.row_strictAnti.antitone (Fin.zero_le i)
    have hEtop := row_zero_eq E hEn
    have hclast : E.col (Fin.last m) = 0 := hEn
    have hri := hR i
    have hci := hC i
    omega
  have cover (j : Fin n) (hlo : s ≤ j.val) (hhi : j.val < s + m + 1) :
      ∃ i : Fin (m + 1), p i = j := by
    refine ⟨⟨j.val - s, by omega⟩, ?_⟩
    apply Fin.ext
    change s + (j.val - s) = j.val
    omega
  have square_left : HasSquareCutBefore (rowPos D) (colPos D) q := by
    intro j
    have hw := matched_col_le_row hD j
    by_cases hlow : s + m + 1 ≤ j.val
    · have hr := low_row j hlow
      omega
    by_cases hhigh : j.val < s
    · have hh := high_col j hhigh
      dsimp [t] at hh
      omega
    obtain ⟨i, rfl⟩ := cover j (by omega) (by omega)
    have hi := (in_range i).1
    omega
  have square_right : HasSquareCutBefore (rowPos D) (colPos D) (t + 1) := by
    intro j
    have hw := matched_col_le_row hD j
    by_cases hhigh : j.val < s
    · have hh := high_col j hhigh
      omega
    by_cases hlow : s + m + 1 ≤ j.val
    · have hh := low_row j hlow
      dsimp [t]
      omega
    obtain ⟨i, rfl⟩ := cover j (by omega) (by omega)
    have hi := (in_range i).2
    omega
  let f (i : Fin (m + 1)) : {j : Fin n // q ≤ colPos D j ∧ colPos D j ≤ t} :=
    ⟨p i, (in_range i).1, (matched_col_le_row hD (p i)).trans (in_range i).2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j he
      have := congrArg (fun x => x.1.val) he
      apply Fin.ext
      change s + i.val = s + j.val at this
      omega
    · intro j
      have hlo : s ≤ j.val.val := by
        by_contra! hn
        exact (not_lt_of_ge j.property.2) (high_col j.val hn)
      have hhi : j.val.val < s + m + 1 := by
        by_contra! hn
        have := low_row j.val hn
        have := matched_col_le_row hD j.val
        have := j.property.1
        omega
      obtain ⟨i, hi⟩ := cover j.val hlo hhi
      exact ⟨i, Subtype.ext hi⟩
  let e := Equiv.ofBijective f hf
  exact ⟨m, E, hE, hEn, rfl, square_left, square_right, e, hR, hC⟩

/-- When the component containing the selected slot is a genuine unit, its terminal coincides
with its initial position. Its true following cut makes its derivative zero at a farther raw. -/
theorem unit_coframe_derivative_at_far_letter {n : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) (i : Fin n) (hu : rowPos D i = colPos D i)
    (hfollowing : CutAt D (i.val + 1)) {t : ℕ} (ht : colPos D i < t) :
    letterDeriv t ((coframe D).coeff (colPos D i)) = 0 := by
  have hcut : HasSquareCutBefore (rowPos D) (colPos D) (colPos D i + 1) := by
    intro j
    have hw := matched_col_le_row hD j
    by_cases hj : j.val ≤ i.val
    · have hco : colPos D i ≤ colPos D j := by
        have h := D.col_strictAnti.antitone (Fin.castSucc_le_castSucc_iff.mpr hj)
        have he := colPos_cast D i
        have hf := colPos_cast D j
        omega
      by_cases he : j = i
      · subst j
        omega
      have hstrict : j.val < i.val := by
        have hn : j.val ≠ i.val := fun hval => he (Fin.ext hval)
        omega
      have h := D.col_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hstrict)
      have hci := colPos_cast D i
      have hcj := colPos_cast D j
      omega
    · have h := hfollowing j i (by omega) (by omega)
      have hd := rowPos_sub_colPos D j i
      omega
  exact coframe_derivative_zero_before_actual_cut hD hcut (by omega) ht

private theorem placed_component_terminal_lt_span {n q t : ℕ} {D : BetaDiagram (n + 1)}
    (h : PlacedPositiveComponent D q t) : t < span D := by
  obtain ⟨m, E, _, hEn, ht, _, _, e, hr, _⟩ := h
  have hrow := hr 0
  have htop := row_zero_eq E hEn
  have hlt := rowPos_lt_span D (e 0).val
  omega

private theorem placed_component_has_strict_width {n q t : ℕ} {D : BetaDiagram (n + 1)}
    (h : PlacedPositiveComponent D q t) : q < t := by
  obtain ⟨m, E, _, _, ht, _⟩ := h
  have := span_pos E
  omega

/-- Every original proper flag belongs to its actual canonical block. A unit is recorded
as an equal row and column, together with its actual following cut. -/
theorem proper_flag_in_canonical_block {n : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) (hDn : IsNorm D) (i : Fin n) :
    (rowPos D i = colPos D i ∧ CutAt D (i.val + 1)) ∨
      ∃ q t, PlacedPositiveComponent D q t ∧ q ≤ colPos D i ∧ rowPos D i ≤ t := by
  classical
  let cuts := (Finset.range (i.val + 1)).filter (CutAt D)
  have hmem0 : 0 ∈ cuts := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      SkewCoframeRigidity.FixedCap.cutAt_zero D⟩
  have hne : cuts.Nonempty := ⟨0, hmem0⟩
  let s := cuts.max' hne
  have hs : s ≤ i.val ∧ CutAt D s := by
    have hm := Finset.max'_mem cuts hne
    exact ⟨by have hh := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega,
      (Finset.mem_filter.mp hm).2⟩
  have hsn : s < n := hs.1.trans_lt i.isLt
  obtain ⟨r, hsr, hrn, hrCut, _, hcase⟩ := SkewCoframeRigidity.FixedCap.exists_block hD hsn
  have hir : i.val < r := by
    by_contra! hi
    have hm : r ∈ cuts := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrCut⟩
    have hle : r ≤ s := Finset.le_max' cuts r hm
    omega
  rcases hcase with ⟨hr, hu⟩ | ⟨m, E, a, hr, hEn, hEc, hB, _⟩
  · left
    have hsi : i.val = s := by omega
    have hξ : i.succ = (⟨s + 1, by omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      simp [hsi]
    have hζ : i.castSucc = (⟨s, by omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      simp [hsi]
    have he := rowPos_sub_colPos D i i
    rw [hξ, hζ, hu] at he
    exact ⟨by omega, by simpa only [hsi, hr] using hrCut⟩
  · right
    have hnext : CutAt D (s + m + 1) := hr ▸ hrCut
    refine ⟨a.toNat, a.toNat + span E,
      placed_positive_component_of_block_rel hD hDn hEc hEn hB hs.2 hnext, ?_, ?_⟩
    · let j : Fin n := ⟨s + m, by omega⟩
      have hlast : colPos D j = a.toNat := hB.colPos_last hDn hEn
      have hc := D.col_strictAnti.antitone (Fin.castSucc_le_castSucc_iff.mpr
        (show i ≤ j by change i.val ≤ s + m; omega))
      have hci := colPos_cast D i
      have hcj := colPos_cast D j
      omega
    · let j : Fin n := ⟨s, hsn⟩
      have hfirst : rowPos D j = a.toNat + span E := by
        have h := hB.rowPos_eq hDn hEn (0 : Fin (m + 1))
        simpa [j, row_zero_eq E hEn] using h
      have hc := D.row_strictAnti.antitone (Fin.succ_le_succ_iff.mpr
        (show j ≤ i by exact hs.1))
      have hri := rowPos_cast D i
      have hrj := rowPos_cast D j
      omega

private theorem exists_placed_crossing_of_not_cut {n : ℕ} {D : BetaDiagram (n + 1)}
    (hD : D.Connected) (hDn : IsNorm D) {L : ℕ}
    (h : ¬ HasSquareCutBefore (rowPos D) (colPos D) L) :
    ∃ q t, q < L ∧ L ≤ t ∧ PlacedPositiveComponent D q t := by
  classical
  have hf : ∃ i : Fin n, colPos D i < L ∧ L ≤ rowPos D i := by
    by_contra hno
    apply h
    intro i
    have hw := matched_col_le_row hD i
    refine ⟨fun hi => lt_of_le_of_lt hw hi, fun hi => ?_⟩
    by_contra! hrow
    exact hno ⟨i, hi, hrow⟩
  obtain ⟨i, hic, hir⟩ := hf
  rcases proper_flag_in_canonical_block hD hDn i with ⟨hu, _⟩ | ⟨q, t, hB, hq, ht⟩
  · omega
  · exact ⟨q, t, hq.trans_lt hic, hir.trans ht, hB⟩

private theorem derivative_zero_in_block_ending_before_letter {n q b t k : ℕ}
    {D : BetaDiagram (n + 1)} (hD : D.Connected) (hB : PlacedPositiveComponent D q b)
    (hk : k ≤ b) (hbt : b < t) : letterDeriv t ((coframe D).coeff k) = 0 := by
  obtain ⟨m, E, _, _, _, _, hcut, _⟩ := hB
  exact coframe_derivative_zero_before_actual_cut hD hcut (by omega) (by omega)

private theorem earlier_derivative_at_least_crossing {n L q t : ℕ}
    {D : BetaDiagram (n + 1)} (hD : D.Connected) (hDn : IsNorm D)
    (hq : q < L) (ht : L ≤ t)
    (hmin : ∀ a b, PlacedPositiveComponent D a b → a < q → b < L) :
    ∀ k < q, letterDeriv t ((coframe D).coeff k) = 0 := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · rw [coframe_coeff_zero, SkewCoframeRigidity.FixedCap.letterDeriv_one]
  by_cases hm : k ∈ colSet D
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hm
    rcases proper_flag_in_canonical_block hD hDn j with ⟨hu, hcut⟩ | ⟨a, b, hB, ha, hb⟩
    · exact unit_coframe_derivative_at_far_letter hD j hu hcut (by omega)
    · exact derivative_zero_in_block_ending_before_letter hD hB
        ((matched_col_le_row hD j).trans hb) ((hmin a b hB (by omega)).trans_le ht)
  · exact coframe_derivative_zero_of_missing_column hD hk₀ hm

/-- In one original reading the selected slot may be vacant, a unit, belong to an earlier
component, or begin a shorter component. All four contribute zero. Only a component starting
at the selected slot and ending at the common maximum contributes its own monic reciprocal. -/
theorem actual_slot_response_at_least_crossing {n L q t : ℕ}
    {D : BetaDiagram (n + 1)} (hD : D.Connected) (hDn : IsNorm D)
    (hq₀ : 0 < q) (hq : q < L) (ht : L ≤ t)
    (hmin : ∀ a b, PlacedPositiveComponent D a b → a < q → b < L)
    (hmax : ∀ b, PlacedPositiveComponent D q b → b ≤ t) :
    IsMonicCutResponse (t - q) (letterDeriv t ((coframe D).coeff q)) := by
  by_cases hm : q ∈ colSet D
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hm
    rcases proper_flag_in_canonical_block hD hDn j with ⟨hu, hcut⟩ | ⟨a, b, hB, ha, hb⟩
    · exact Or.inl (unit_coframe_derivative_at_far_letter hD j hu hcut (by omega))
    have hqb := (matched_col_le_row hD j).trans hb
    by_cases hlt : a < colPos D j
    · exact Or.inl (derivative_zero_in_block_ending_before_letter hD hB hqb
        ((hmin a b hB hlt).trans_le ht))
    have he : a = colPos D j := by omega
    subst a
    have hbt := hmax b hB
    by_cases hb' : b < t
    · exact Or.inl (derivative_zero_in_block_ending_before_letter hD hB hqb hb')
    have he : t = b := by omega
    subst t
    obtain ⟨m, E, hE, hEn, hsum, hcut, _, e, hr, hc⟩ := hB
    rw [hsum, show colPos D j + span E - colPos D j = span E by omega]
    exact (placed_component_monic_cut_response hD E hE hEn _ hcut e hr hc).1
  · exact Or.inl (coframe_derivative_zero_of_missing_column hD hq₀ hm)

private theorem placed_component_start_pos {n q t : ℕ} {D : BetaDiagram (n + 1)}
    (h : PlacedPositiveComponent D q t) : 0 < q := by
  obtain ⟨m, E, _, hEn, _, _, _, e, _, hcol⟩ := h
  have h := hcol (Fin.last m)
  have hlast : E.col (Fin.last m) = 0 := hEn
  have hpos := colPos_pos D (e (Fin.last m)).val
  omega

private theorem placed_component_nonzero_response {n q t : ℕ}
    {D : BetaDiagram (n + 1)} (hD : D.Connected) (h : PlacedPositiveComponent D q t) :
    letterDeriv t ((coframe D).coeff q) ≠ 0 := by
  obtain ⟨m, E, hE, hEn, ht, hcut, _, e, hrow, hcol⟩ := h
  rw [ht]
  exact (placed_component_monic_cut_response hD E hE hEn q hcut e hrow hcol).2

private theorem reference_product_derivative_zero {n m L t k : ℕ}
    {C₁ : BetaDiagram (n + 1)} {C₂ : BetaDiagram (m + 1)}
    (h₁ : C₁.Connected) (h₂ : C₂.Connected)
    (c₁ : HasSquareCutBefore (rowPos C₁) (colPos C₁) L)
    (c₂ : HasSquareCutBefore (rowPos C₂) (colPos C₂) L)
    (hk : k < L) (ht : L ≤ t) :
    letterDeriv t (((coframe C₁) * (coframe C₂)).coeff k) = 0 := by
  rw [Polynomial.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [letterDeriv_mul, coframe_derivative_zero_before_actual_cut h₁ c₁ (by omega) ht,
    coframe_derivative_zero_before_actual_cut h₂ c₂ (by omega) ht, mul_zero, mul_zero, add_zero]

/-- `a14cut:paired` on actual complete normalized proper flags. The earliest positive crossing
and its farther terminal are selected across the two readings; these are physical coordinates,
not an imposed order on whole primes. -/
theorem paired_square_cut_of_product {n₁ n₂ m₁ m₂ L : ℕ}
    {D₁ : BetaDiagram (n₁ + 1)} {D₂ : BetaDiagram (n₂ + 1)}
    {C₁ : BetaDiagram (m₁ + 1)} {C₂ : BetaDiagram (m₂ + 1)}
    (hD₁ : D₁.Connected) (hD₂ : D₂.Connected) (hN₁ : IsNorm D₁) (hN₂ : IsNorm D₂)
    (hC₁ : C₁.Connected) (hC₂ : C₂.Connected)
    (c₁ : HasSquareCutBefore (rowPos C₁) (colPos C₁) L)
    (c₂ : HasSquareCutBefore (rowPos C₂) (colPos C₂) L)
    (hprod : ∀ k < L, (coframe D₁ * coframe D₂).coeff k =
      (coframe C₁ * coframe C₂).coeff k) :
    HasSquareCutBefore (rowPos D₁) (colPos D₁) L ∧
      HasSquareCutBefore (rowPos D₂) (colPos D₂) L := by
  classical
  by_contra hn
  let atEither (q t : ℕ) := PlacedPositiveComponent D₁ q t ∨ PlacedPositiveComponent D₂ q t
  let crosses (q : ℕ) := q < L ∧ ∃ t, L ≤ t ∧ atEither q t
  have he : ∃ q, crosses q := by
    by_cases hc : HasSquareCutBefore (rowPos D₁) (colPos D₁) L
    · have hbad : ¬ HasSquareCutBefore (rowPos D₂) (colPos D₂) L :=
        fun hd => hn ⟨hc, hd⟩
      obtain ⟨q, t, hq, ht, hB⟩ := exists_placed_crossing_of_not_cut hD₂ hN₂ hbad
      exact ⟨q, hq, t, ht, Or.inr hB⟩
    · obtain ⟨q, t, hq, ht, hB⟩ := exists_placed_crossing_of_not_cut hD₁ hN₁ hc
      exact ⟨q, hq, t, ht, Or.inl hB⟩
  let q := Nat.find he
  have hq : q < L ∧ ∃ t, L ≤ t ∧ atEither q t := Nat.find_spec he
  have hmin (a b : ℕ) (hB : atEither a b) (ha : a < q) : b < L := by
    by_contra! hb
    exact (Nat.find_min he ha) ⟨ha.trans hq.1, b, hb, hB⟩
  let ends := (Finset.range (max (span D₁) (span D₂))).filter (atEither q)
  have hend (b : ℕ) (hb : atEither q b) : b ∈ ends := by
    have hb' : b < max (span D₁) (span D₂) := by
      rcases hb with h | h
      · exact (placed_component_terminal_lt_span h).trans_le (le_max_left _ _)
      · exact (placed_component_terminal_lt_span h).trans_le (le_max_right _ _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb', hb⟩
  obtain ⟨b, hbL, hB⟩ := hq.2
  have hens : ends.Nonempty := ⟨b, hend b hB⟩
  let t := ends.max' hens
  have hmax (b : ℕ) (hB : atEither q b) : b ≤ t := Finset.le_max' ends b (hend b hB)
  have ht : L ≤ t := hbL.trans (hmax b hB)
  have hm : t ∈ ends := Finset.max'_mem ends hens
  have hBmax : atEither q t := (Finset.mem_filter.mp hm).2
  have hqpos : 0 < q := hBmax.elim placed_component_start_pos placed_component_start_pos
  have hr₁ := actual_slot_response_at_least_crossing hD₁ hN₁ hqpos hq.1 ht
    (fun a b h ha => hmin a b (Or.inl h) ha) (fun b h => hmax b (Or.inl h))
  have hr₂ := actual_slot_response_at_least_crossing hD₂ hN₂ hqpos hq.1 ht
    (fun a b h ha => hmin a b (Or.inr h) ha) (fun b h => hmax b (Or.inr h))
  have hlo₁ := earlier_derivative_at_least_crossing hD₁ hN₁ hq.1 ht
    (fun a b h ha => hmin a b (Or.inl h) ha)
  have hlo₂ := earlier_derivative_at_least_crossing hD₂ hN₂ hq.1 ht
    (fun a b h ha => hmin a b (Or.inr h) ha)
  have hRef := reference_product_derivative_zero hC₁ hC₂ c₁ c₂ hq.1 ht
  have hv : q + (t - q) = t := by have := hq.1; omega
  have hz := no_crossing_from_paired_top_responses (v := t - q) hq.1 hprod
    (coframe_coeff_zero D₁) (coframe_coeff_zero D₂)
    (by simpa only [hv] using hlo₁) (by simpa only [hv] using hlo₂)
    (by simpa only [hv] using hRef) (by simpa only [hv] using hr₁) (by simpa only [hv] using hr₂)
  rw [hv] at hz
  rcases hBmax with h | h
  · exact placed_component_nonzero_response hD₁ h hz.1
  · exact placed_component_nonzero_response hD₂ h hz.2

/-- `a14cut:paired` for the original connected Schur mates and the two reference cuts.
The pair of observations is supplied by the original whole; no restricted whole is used. -/
theorem paired_physical_square_cut_of_whole {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H) {L : ℕ}
    (hL : L ≤ SkewGluing.span F)
    (cF : HasPhysicalSquareCutBefore F L)
    (cF' : HasPhysicalSquareCutBefore (SkewGluing.rotate F) L) :
    HasPhysicalSquareCutBefore H L ∧ HasPhysicalSquareCutBefore (SkewGluing.rotate H) L := by
  let P (Z : SkewGluing.Diagram) := SkewAreaInduction.profileBetaDiagram
    (SkewGluing.cellProfile Z).2
  have hc (Z : SkewGluing.Diagram) : (P Z).Connected :=
    SkewAreaInduction.profileBetaDiagram_connected _
  have hn (Z : SkewGluing.Diagram) : IsNorm (P Z) := (SkewGluing.cellProfile Z).2.zeta_last
  have hp : ∀ k < L, (coframe (P (SkewGluing.rotate H)) * coframe (P H)).coeff k =
      (coframe (P (SkewGluing.rotate F)) * coframe (P F)).coeff k := by
    simpa only [P, SkewAreaInduction.cellPhysicalCoframe,
      SkewAreaInduction.physicalCoframe_map] using
      original_paired_product_in_derivative_field hF hH hwhole hL
  exact (paired_square_cut_of_product
    (hc (SkewGluing.rotate H)) (hc H) (hn (SkewGluing.rotate H)) (hn H)
    (hc (SkewGluing.rotate F)) (hc F) cF' cF hp).symm

end SkewRestorationBash
