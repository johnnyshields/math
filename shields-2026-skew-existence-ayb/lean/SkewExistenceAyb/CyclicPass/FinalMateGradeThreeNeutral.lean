/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateGradeThreePost
import SkewExistenceAyb.History.NeutralOuters

/-!
# The neutral grade-three reference

Use a genuine row outer through the same aligned mark. Its first and second
private cells are actual cut windows. The comparison of their finite response
must retain the unit coefficients at the pitch and immediately above it.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Forces
  SkewExistenceAyb.History SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Clocks.StripRows SkewExistenceAyb.ForceInputs SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Shifted
open PowerSeries (coeff constantCoeff coeff_zero_eq_constantCoeff_apply)

/-- The neutral `f+1` reference is a real row composite with cuts before
and after its scalar `f`, and at the ends of both private cells. -/
theorem final_neutral_grade_three_row_cuts {ω : MarkedInner} {f L : ℕ} {R : Diagram}
    (legal : ω.IsLegal) (pitch : ω.period = f) (width : ω.width = 0) (f3 : 3 < f)
    (L3 : 3 ≤ L) (hR : RowWords R L) :
      span (ω.compose R) = L * f ∧
      IsCut (ω.compose R) 0 ∧ IsCut (ω.compose R) (f - 1) ∧
        IsCut (ω.compose R) f ∧ IsCut (ω.compose R) (2 * f - 1) := by
  have spanR : span (ω.compose R) = L * f := by
    rw [span_compose_nat legal pitch hR.1, hR.2.1, width, add_zero]
  have height (j : ℕ) (hj : j < span R) : heightB R j = 1 :=
    heightB_row hR.1 hR.2.1 hR.y (by rw [← hR.2.1]; exact hj)
  have head (j : ℕ) (hj : j < span R) : heightB (ω.compose R) (j * f) = 1 := by
    simpa [width, height j hj] using
      heightB_compose_head legal pitch (by omega : 2 ≤ f) hR.1 hj
  have priv (j : ℕ) (hj : j < span R) : heightB (ω.compose R) ((j + 1) * f - 1) = 1 := by
    rw [heightB_compose_private legal pitch (by omega : 2 ≤ f) hR.1 hj, height j hj]
  have room : 3 * f ≤ L * f := Nat.mul_le_mul_right f L3
  refine ⟨spanR, ⟨by rw [spanR]; omega, ?_⟩,
    ⟨by rw [spanR]; omega, ?_⟩, ⟨by rw [spanR]; omega, ?_⟩, ⟨by rw [spanR]; omega, ?_⟩⟩
  · simpa using head 0 (by rw [hR.2.1]; omega)
  · simpa using priv 0 (by rw [hR.2.1]; omega)
  · simpa using head 1 (by rw [hR.2.1]; omega)
  · exact priv 1 (by rw [hR.2.1]; omega)

/-- At an aligned chart the cut at the start of the last private cell is
an actual cap cut, produced by the terminal height of the outer. The
initial private cell also ends at a true cut. -/
theorem final_neutral_grade_three_cap_cuts {A : Diagram} {χ : Chart} {D f : ℕ}
    (hD : span A = D)
    (chart : χ.IsProperLegal) (real : χ.IsChartOf A) (pitch : χ.period = f)
    (aligned : span χ.D * f = D) : IsCut A (D - f) ∧ IsCut A (f - 1) := by
  obtain ⟨sp, large, f2, _⟩ := chart_numbers chart real pitch
  have width : χ.ω.width = 0 := by omega
  obtain ⟨v, e⟩ := real
  have e' : A = translate v (χ.ω.compose χ.D) := e
  have hcomp := chart.2.2.2.isConnectedSkew_compose chart.1
  have spComp : span (χ.ω.compose χ.D) = D := by
    rw [← hD, e', span_translate]
  have transfer (k : ℕ) (hk : k < D) : heightB A k = heightB (χ.ω.compose χ.D) k := by
    unfold heightB wordHeight
    apply sum_congr rfl
    intro j hj
    have jl := mem_range.mp hj
    rw [e', wordX_translate hcomp v (by omega), wordY_translate hcomp v (by omega)]
  have endCut : heightB χ.D (span χ.D - 1) = 1 := (closedWord_wordX_wordY chart.1).height_pred
  have cutD : heightB (χ.ω.compose χ.D) (D - f) = 1 := by
    have e := heightB_compose_head chart.2.2.2 pitch f2 chart.1
      (j := span χ.D - 1) (by omega)
    rw [width, add_zero, Nat.sub_mul, one_mul, aligned, endCut] at e
    exact e
  have cut0 : heightB (χ.ω.compose χ.D) (f - 1) = 1 := by
    have origin : heightB χ.D 0 = 1 := by simp [heightB, wordHeight, wordY_zero, wordX_zero]
    simpa [origin] using heightB_compose_private chart.2.2.2 pitch f2 chart.1 (j := 0) (by omega)
  have fd : f < D := by
    have m := Nat.mul_le_mul_right f large
    omega
  refine ⟨⟨by rw [hD]; omega, (transfer _ (by omega)).trans cutD⟩,
    ⟨by rw [hD]; omega, (transfer _ (by omega)).trans cut0⟩⟩

/-- In an aligned genuine chart both ports are at phase zero. Hence a
private position reads the actual initial private bit of that same word. -/
theorem final_neutral_grade_three_private_bits {A : Diagram} {χ : Chart} {f j r : ℕ}
    (pitchLaw : PitchStatement) (hA : IsConnectedSkew A) (chart : χ.IsProperLegal)
    (real : χ.IsChartOf A) (pitch : χ.period = f) (width : χ.ω.width = 0)
    (r0 : 0 < r) (rf : r < f) (fit : j * f + r ≤ span A) :
    wordX A (j * f + r) = wordX A r ∧ wordY A (j * f + r) = wordY A r := by
  obtain ⟨a, b, _, aw, bw, _, slots, _⟩ :=
    exists_phases_of_charts pitchLaw chart chart rfl real real pitch hA hA rfl
  have ae : a = 0 := by omega
  have be : b = 0 := by omega
  have nost (l : Label) : (l, r) ∉ diagramVariesSet A f := by
    rw [slots, ae, be]
    cases χ.ω.case <;> simp [portSlots, r0.ne']
  have bits (l : Label) : word (wordX A) (wordY A) l (j * f + r) = word (wordX A) (wordY A) l r := by
    have nv : ¬ Varies (span A) f (wordX A) (wordY A) l r := fun v =>
      nost l (mem_variesSet.mpr ⟨rf, v⟩)
    have hmod : (j * f + r) % f = r % f := by
      rw [Nat.add_comm (j * f) r, Nat.add_mul_mod_self_right]
    exact (not_varies_iff.mp nv) _ _ fit (by omega)
      (hmod.trans (Nat.mod_eq_of_lt rf)) (Nat.mod_eq_of_lt rf)
  exact ⟨bits .X, bits .Y⟩

/-- A neutral strip factor with first coarse coefficient `l[1]` changes the
inverse unit at the pitch and the next slot by the explicitly computed
values. Agreement below the pitch alone does not account for them. -/
theorem final_neutral_grade_three_inverse_units {U U₀ l : PowerSeries HField} {f : ℕ}
    (f3 : 3 < f) (U0 : constantCoeff U ≠ 0) (ref0 : constantCoeff U₀ ≠ 0)
    (l0 : coeff 0 l = 1)
    (strip : Agree (f + 1) U (U₀ * gridExpand f l)) :
    ∀ k ≤ f + 1, coeff k U⁻¹ =
      coeff k U₀⁻¹ - if f ≤ k then coeff 1 l * coeff (k - f) U₀⁻¹ else 0 := by
  let d := PowerSeries.C (coeff 1 l) * PowerSeries.X ^ f
  have f0 : f ≠ 0 := by omega
  have grid : Agree (f + 1) (gridExpand f l) (1 + d) := by
    intro k hk
    rw [gridExpand_eq_expand f0, map_add, PowerSeries.coeff_one, show d =
      PowerSeries.C (coeff 1 l) * PowerSeries.X ^ f from rfl, PowerSeries.coeff_C_mul_X_pow]
    by_cases k0 : k = 0
    · subst k
      have e := PowerSeries.coeff_expand_mul f f0 l 0
      rw [mul_zero, l0] at e
      simpa [show (0 : ℕ) ≠ f by omega] using e
    by_cases kf : k = f
    · subst k
      have e := PowerSeries.coeff_expand_mul f f0 l 1
      rw [mul_one] at e
      simpa [f0] using e
    have nd : ¬ f ∣ k := by
      intro dv
      obtain ⟨j, e⟩ := dv
      have j2 : j < 2 := by
        by_contra no
        have q := Nat.mul_le_mul_left f (show 2 ≤ j by omega)
        rw [← e] at q
        omega
      interval_cases j <;> simp_all
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ nd, ite_eq_right k0, ite_eq_right kf, add_zero]
  have e : Agree (f + 1) U (U₀ * (1 + d)) := fun k hk =>
    (strip k hk).trans (Agree.mul (fun _ _ => rfl : Agree (f + 1) U₀ U₀) grid k hk)
  have prod : Agree (f + 1) (U * (U₀⁻¹ * (1 - d))) 1 := by
    have cmp := e.mul (fun _ _ => rfl : Agree (f + 1) (U₀⁻¹ * (1 - d)) (U₀⁻¹ * (1 - d)))
    have eq : U₀ * (1 + d) * (U₀⁻¹ * (1 - d)) = 1 - d ^ 2 := by
      calc
        _ = (U₀ * U₀⁻¹) * ((1 + d) * (1 - d)) := by ring
        _ = 1 - d ^ 2 := by rw [PowerSeries.mul_inv_cancel _ ref0, one_mul]; ring
    rw [eq] at cmp
    intro k hk
    rw [cmp k hk, map_sub]
    have zero : coeff k (d ^ 2) = 0 := by
      change coeff k ((PowerSeries.C (coeff 1 l) * PowerSeries.X ^ f) ^ 2) = 0
      rw [mul_pow, ← pow_mul, ← PowerSeries.C.map_pow, PowerSeries.coeff_C_mul_X_pow,
        ite_eq_right (by omega)]
    rw [zero, sub_zero]
  have inv : Agree (f + 1) (U₀⁻¹ * (1 - d)) U⁻¹ := by
    have e' := Agree.mul (fun _ _ => rfl : Agree (f + 1) U⁻¹ U⁻¹) prod
    rw [← mul_assoc, PowerSeries.inv_mul_cancel _ U0, one_mul, mul_one] at e'
    exact e'
  intro k hk
  rw [← inv k hk, mul_sub, mul_one, map_sub]
  congr 1
  have e' : U₀⁻¹ * d = PowerSeries.C (coeff 1 l) * U₀⁻¹ * PowerSeries.X ^ f := by
    unfold d
    ring
  rw [e', PowerSeries.coeff_mul_X_pow']
  split_ifs with yes
  · rw [PowerSeries.coeff_C_mul]
  · rfl

/-- With the same full private mask on each side of the scalar, the two
right-unit endpoint debts combine into exactly the same two-column tape
entry as the left-unit debt. Both `f` and `f+1` are retained. -/
theorem final_neutral_grade_three_full_cell_debts {f : ℕ} (f3 : 3 < f) (M : WeakMask (f - 2))
    {U U₀ V V₀ : PowerSeries HField} {α β : HField}
    (left : ∀ k < f, coeff k U⁻¹ = coeff k U₀⁻¹)
    (leftF : coeff f U⁻¹ = coeff f U₀⁻¹ - α)
    (right : ∀ k < f, coeff k V⁻¹ = coeff k V₀⁻¹)
    (rightF : coeff f V⁻¹ = coeff f V₀⁻¹ - β)
    (rightNext : coeff (f + 1) V⁻¹ = coeff (f + 1) V₀⁻¹ - β * coeff 1 V₀⁻¹) :
    gradeThreeFiniteResponse M M U V - gradeThreeFiniteResponse M M U₀ V₀ =
      (α + β) * gradeThreeTailVector M V₀ 0 := by
  let w := f - 2
  let j : Fin (w + 1) := ⟨w - 1, by omega⟩
  let last : Fin (w + 1) := Fin.last w
  have tail : gradeThreeTailVector M V = gradeThreeTailVector M V₀ := by
    funext k
    unfold gradeThreeTailVector
    rw [right 1 (by omega)]
  let τ := gradeThreeTailVector M V₀
  let before (B : PowerSeries HField) := ∑ x : Fin (w + 1), coeff (w + 2 - x.val) B⁻¹ * τ x
  let load (B : PowerSeries HField) : Fin (w + 1) → HField := fun k =>
    coeff (k.val + 3) B⁻¹ - ∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) hS * τ x
  have ew : w + 2 = f := by dsimp [w]; omega
  have ear : before U - before U₀ = -α * τ 0 := by
    unfold before
    rw [← sum_sub_distrib, sum_eq_single 0]
    · rw [Fin.val_zero, Nat.sub_zero, ew, leftF]
      ring
    · intro k _ k0
      have pos : 0 < k.val := Nat.pos_of_ne_zero fun e => k0 (Fin.ext e)
      rw [left _ (by omega), sub_self]
    · simp
  have loadDiff (k : Fin (w + 1)) :
      load V k - load V₀ k = (if k = j then -β else 0) +
        (if k = last then -β * coeff 1 V₀⁻¹ else 0) := by
    have bound := k.isLt
    by_cases kj : k = j
    · subst k
      have jk : j ≠ last := fun e => by
        have e' := congrArg Fin.val e
        dsimp [j, last, w] at e'
        omega
      rw [ite_eq_left rfl, ite_eq_right jk, add_zero]
      dsimp only [load]
      rw [show j.val + 3 = f by dsimp [j, w]; omega, rightF]
      ring
    · by_cases kl : k = last
      · subst k
        rw [ite_eq_right kj, ite_eq_left rfl, zero_add]
        dsimp only [load]
        rw [show last.val + 3 = f + 1 by dsimp [last, w]; omega, rightNext]
        ring
      · have lo : k.val + 3 < f := by
          have e1 : k.val ≠ w - 1 := fun e => kj (Fin.ext e)
          have e2 : k.val ≠ w := fun e => kl (Fin.ext e)
          dsimp [w] at *
          omega
        rw [ite_eq_right kj, ite_eq_right kl, add_zero]
        dsimp only [load]
        rw [right _ lo, sub_self]
  have aft : (M.inverse *ᵥ load V) 0 - (M.inverse *ᵥ load V₀) 0 = -β * τ 0 := by
    rw [← Pi.sub_apply, ← mulVec_sub]
    change (∑ k, M.inverse 0 k * (load V k - load V₀ k)) = _
    simp only [loadDiff, mul_add, sum_add_distrib, mul_ite, mul_zero]
    simp only [sum_ite_eq', mem_univ, ite_true]
    change M.inverse 0 j * -β + M.inverse 0 last * (-β * coeff 1 V₀⁻¹) =
      -β * (M.inverse 0 j + coeff 1 V₀⁻¹ * M.inverse 0 last)
    ring
  unfold gradeThreeFiniteResponse
  dsimp only
  rw [tail]
  simp only [zero_sub]
  change -before U - (M.inverse *ᵥ load V) 0 -
    (-before U₀ - (M.inverse *ᵥ load V₀) 0) = _
  linear_combination -ear - aft

/-- The neutral endpoint debts cancel in the opposite difference if the two
actual first tail entries agree and the sum of the two strip factors agrees.
Neither individual unit debt is assumed to be zero. -/
theorem final_neutral_grade_three_paired_debt_cancel {f : ℕ} (f3 : 3 < f)
    (M M' : WeakMask (f - 2)) {U U₀ V V₀ T T₀ S S₀ : PowerSeries HField}
    {α β γ δ : HField}
    (left : ∀ k < f, coeff k U⁻¹ = coeff k U₀⁻¹)
    (leftF : coeff f U⁻¹ = coeff f U₀⁻¹ - α)
    (right : ∀ k < f, coeff k V⁻¹ = coeff k V₀⁻¹)
    (rightF : coeff f V⁻¹ = coeff f V₀⁻¹ - β)
    (rightNext : coeff (f + 1) V⁻¹ = coeff (f + 1) V₀⁻¹ - β * coeff 1 V₀⁻¹)
    (left' : ∀ k < f, coeff k T⁻¹ = coeff k T₀⁻¹)
    (leftF' : coeff f T⁻¹ = coeff f T₀⁻¹ - γ)
    (right' : ∀ k < f, coeff k S⁻¹ = coeff k S₀⁻¹)
    (rightF' : coeff f S⁻¹ = coeff f S₀⁻¹ - δ)
    (rightNext' : coeff (f + 1) S⁻¹ = coeff (f + 1) S₀⁻¹ - δ * coeff 1 S₀⁻¹)
    (factors : α + β = γ + δ)
    (tapes : gradeThreeTailVector M V₀ 0 = gradeThreeTailVector M' S₀ 0) :
    gradeThreeFiniteResponse M' M' T S - gradeThreeFiniteResponse M M U V =
      gradeThreeFiniteResponse M' M' T₀ S₀ - gradeThreeFiniteResponse M M U₀ V₀ := by
  have e := final_neutral_grade_three_full_cell_debts f3 M left leftF right rightF rightNext
  have e' := final_neutral_grade_three_full_cell_debts f3 M' left' leftF' right' rightF' rightNext'
  rw [factors, tapes] at e
  linear_combination e' - e

/-- The actual tail ending just before `D` and the two genuine neutral
private cells have identical masks, in one attached-cap heading. No
agreement of units is used to obtain this comparison. -/
theorem final_neutral_grade_three_tail_masks {F A : Diagram} {χ : Chart} {D f L : ℕ}
    (hP : PitchStatement) (hA : IsConnectedSkew A) (C : Cap F A D 0)
    (chart : χ.IsProperLegal) (real : χ.IsChartOf A) (pitch : χ.period = f)
    (width : χ.ω.width = 0) (f3 : 3 < f) (L3 : 3 ≤ L)
    {R : Diagram} (hR : RowWords R L) :
    gapS F (D - f + 1) (f - 2) = gapS (χ.ω.compose R) 1 (f - 2) ∧
    gapP F (D - f + 1) (f - 2) = gapP (χ.ω.compose R) 1 (f - 2) ∧
    gapS (χ.ω.compose R) (f + 1) (f - 2) = gapS (χ.ω.compose R) 1 (f - 2) ∧
    gapP (χ.ω.compose R) (f + 1) (f - 2) = gapP (χ.ω.compose R) 1 (f - 2) := by
  let R₀ := χ.ω.compose R
  let χ₀ : Chart := ⟨R, χ.ω⟩
  have legal := chart.2.2.2
  have hR₀ := legal.isConnectedSkew_compose hR.1
  have sp : span R₀ = L * f :=
    (final_neutral_grade_three_row_cuts legal pitch width f3 L3 hR).1
  have χR₀ : χ₀.IsProperLegal :=
    ⟨hR.1, (show 2 ≤ span R by rw [hR.2.1]; omega).trans Finset.card_image_le,
      chart.2.2.1, legal⟩
  have realR₀ : χ₀.IsChartOf R₀ := ⟨0, SkewGluing.translate_zero.symm⟩
  have capSpan : span A = D := by simpa using C.span_P
  obtain ⟨spanC, J2, _, _⟩ := chart_numbers chart real pitch
  rw [capSpan, width, add_zero] at spanC
  have hs : 2 * f ≤ D := by
    have x := Nat.mul_le_mul_right f J2
    omega
  have DF : D < span F := by simpa using C.span_F
  have rfit (r : ℕ) (rf : r < f) : r < span R₀ := by
    have := Nat.mul_le_mul_right f L3
    omega
  have words (r : ℕ) (r0 : 0 < r) (rf : r < f) :
      (wordX F (D - f + r) = wordX R₀ r ∧ wordY F (D - f + r) = wordY R₀ r) ∧
      (wordX R₀ (f + r) = wordX R₀ r ∧ wordY R₀ (f + r) = wordY R₀ r) := by
    have hC := C.agree (D - f + r) (by omega)
    have copy := final_neutral_grade_three_private_bits (j := span χ.D - 1) hP hA chart
      real pitch width r0 rf (by rw [Nat.sub_mul, one_mul, ← spanC, capSpan]; omega)
    rw [Nat.sub_mul, one_mul, ← spanC] at copy
    have common (ℓ : Label) := word_eq_of_lt_period legal chart.1 hR.1 real realR₀
      pitch rf (by omega) (rfit r rf) ℓ
    have repeated := final_neutral_grade_three_private_bits (j := 1) hP hR₀ χR₀ realR₀
      pitch width r0 rf (by
        have := Nat.mul_le_mul_right f L3
        rw [sp, one_mul]
        omega)
    refine ⟨⟨hC.1.symm.trans (copy.1.trans (common .X)),
      hC.2.symm.trans (copy.2.trans (common .Y))⟩, ?_⟩
    simpa only [one_mul] using repeated
  have rspan : 3 * f ≤ span R₀ := by rw [sp]; exact Nat.mul_le_mul_right f L3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i
  all_goals
    have il := i.isLt
    have r0 : 0 < 1 + i.val := by omega
    have rf : 1 + i.val < f := by omega
    obtain ⟨⟨x, y⟩, x', y'⟩ := words (1 + i.val) r0 rf
    simp only [gapS, gapP, mem_filter, mem_univ, true_and, boundaryX, boundaryY, mem_range]
    simp only [show D - f + 1 + i.val = D - f + (1 + i.val) by omega,
      show f + 1 + i.val = f + (1 + i.val) by omega]
    have aFit : D - f + (1 + i.val) < span F + 1 := by omega
    have rFit : 1 + i.val < span (χ.ω.compose R) + 1 := by change 1 + i.val < span R₀ + 1; omega
    have bFit : f + (1 + i.val) < span (χ.ω.compose R) + 1 := by
      change f + (1 + i.val) < span R₀ + 1
      omega
    dsimp only [R₀] at x' y'
    simp only [aFit, rFit, bFit, true_and, x, y, x', y'] <;> rfl

/-- The neutral strip supplies all the inverse-unit endpoint values from
its actual row-outer factor, rather than from a lower-mask comparison. -/
theorem final_neutral_grade_three_actual_strip {A : Diagram} {χ : Chart} {f L : ℕ}
    (hA : IsConnectedSkew A) (chart : χ.IsProperLegal) (real : χ.IsChartOf A)
    (pitch : χ.period = f) (f3 : 3 < f) (room : span χ.D < L)
    {s t : ℕ} (phases : χ.ω.HasPhases s t)
    {R : Diagram} (hR : RowWords R L) :
    ∃ η : HField, ∀ k ≤ f + 1, coeff k (uS hA)⁻¹ =
      coeff k (uS (chart.2.2.2.isConnectedSkew_compose hR.1))⁻¹ -
        if f ≤ k then η * coeff (k - f) (uS (chart.2.2.2.isConnectedSkew_compose hR.1))⁻¹ else 0 := by
  have legal := chart.2.2.2
  have hR₀ := legal.isConnectedSkew_compose hR.1
  obtain ⟨spanA, J2, f2, _⟩ := chart_numbers chart real pitch
  obtain ⟨l, strip⟩ := exists_outerStrip legal pitch f2 phases hR chart.1 rfl room
  have Jf : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have Rf : 2 * f ≤ L * f := Nat.mul_le_mul_right f (by omega)
  have spR : span (χ.ω.compose R) = L * f + χ.ω.width := by
    rw [span_compose_nat legal pitch hR.1, hR.2.1]
  have spC := span_compose_nat legal pitch chart.1
  have eq : uA hA = uA (legal.isConnectedSkew_compose chart.1) :=
    (uA_congr _ hA (spC.trans spanA.symm) fun k hk =>
      words_of_isTranslate (legal.isConnectedSkew_compose chart.1) real hk).symm
  have lfit : ∀ k ≤ f + 1, coeff k (uS hA) =
      coeff k (uS hR₀ * gridExpand f l) := by
    intro k hk
    have gamma : Agree k (diagU (χ.ω.compose R)) (uS hR₀) := fun j hj => by
      exact (Clocks.StripRows.coeff_uS hR₀ (by omega)).symm
    have step := Agree.mul gamma (fun _ _ => rfl : Agree k (gridExpand f l) (gridExpand f l))
    have first : coeff k (uS hA) = coeff k (uS (legal.isConnectedSkew_compose chart.1)) := by
      rw [SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS, eq]
    exact first.trans ((Clocks.StripRows.coeff_uS _ (by omega)).trans
      ((strip.agree k (by omega)).trans (step k le_rfl)))
  exact ⟨coeff 1 l, final_neutral_grade_three_inverse_units f3 (constantCoeff_uS _)
    (constantCoeff_uS _) strip.l0 lfit⟩

/-- Evaluate the genuine neutral `f+1` reference on two full private cells.
The preceding two-column tape and the post inverse are those of the
same real private mask; the scalar at `f` is eliminated by the whole
neutral initial unit, not deleted from the word. -/
theorem final_neutral_grade_three_fitted_reference {ω : MarkedInner} {f L : ℕ} {R : Diagram}
    (legal : ω.IsLegal) (pitch : ω.period = f) (width : ω.width = 0) (f3 : 3 < f)
    (L3 : 3 ≤ L) (hR : RowWords R L)
    (sameS : gapS (ω.compose R) (f + 1) (f - 2) = gapS (ω.compose R) 1 (f - 2))
    (sameP : gapP (ω.compose R) (f + 1) (f - 2) = gapP (ω.compose R) 1 (f - 2)) :
    ∃ (M : WeakMask (f - 2)),
      M.S = gapS (ω.compose R) 1 (f - 2) ∧ M.P = gapP (ω.compose R) 1 (f - 2) ∧
      kernelEntry (legal.isConnectedSkew_compose hR.1) rfl (f + 1) (f - 2) =
        gradeThreeFiniteResponse M M (uS (legal.isConnectedSkew_compose hR.1))
          (rightUnit (legal.isConnectedSkew_compose hR.1)) := by
  let A := ω.compose R
  have hA : IsConnectedSkew A := legal.isConnectedSkew_compose hR.1
  obtain ⟨sp, before, last, cut, endPost⟩ := final_neutral_grade_three_row_cuts legal pitch width f3 L3 hR
  have Rf : 3 * f ≤ L * f := Nat.mul_le_mul_right f L3
  let m := f - 2
  have z : 1 + m = f - 1 := by dsimp [m]; omega
  have z' : f + 1 + m = 2 * f - 1 := by dsimp [m]; omega
  have last' : IsCut A (1 + m) := by rwa [z]
  have post' : IsCut A (f + 1 + m) := by rwa [z']
  have fit : f + 1 + m < span A := by rw [z', sp]; omega
  let M := gapMask hA (s := 1) (by decide) (by simpa using before) last'
  let M' := gapMask hA (s := f + 1) (by omega) (by simpa using cut) post'
  have eq : M'.inverse = M.inverse := inverse_congr sameS sameP
  have response := final_grade_three_scalar_free_response hA rfl hA (by omega : 2 ≤ f)
    cut post' fit (by omega : m + 1 < span A)
    (fun k hk => by rw [sameS]; exact mem_filter.mpr ⟨mem_univ _, by simpa [Nat.add_comm 1] using hk⟩)
    (fun k hk => by rw [sameP] at hk; simpa [Nat.add_comm 1] using (mem_filter.mp hk).2) rfl
  have tape (F₁ : ℕ → HField) := final_grade_three_tail_sum hA rfl (R := 1) (w := m)
    (by decide) (by dsimp [m]; omega) (by dsimp [m]; omega : 1 + m + 1 = f)
    (by omega : f + 1 ≤ span A) (by simpa using before) last' F₁
  refine ⟨M, rfl, rfl, ?_⟩
  rw [final_grade_three_first_post_gap hA rfl cut post' fit, response]
  unfold gradeThreeStrictEarlier gradeThreeStrictLoad gradeThreeFiniteResponse
  rw [tape]
  dsimp only
  rw [zero_sub]
  have load :
      (fun k : Fin (m + 1) =>       coeff (k.val + 3) (rightUnit hA)⁻¹ - ∑ r ∈ Icc 2 (f + 1), coeff (k.val + r) hS *
        gradeThreeBack (D := f) hA rfl (by omega) r) =
      fun k : Fin (m + 1) => coeff (k.val + 3) (rightUnit hA)⁻¹ -
        ∑ a : Fin (m + 1), coeff (k.val + (m + 2 - a.val)) hS *
          gradeThreeTailVector M (rightUnit hA) a := by
    funext k
    rw [tape]
  rw [load, show (gapMask hA (show 0 < f + 1 by omega) (by simpa using cut) post').inverse =
    M.inverse from eq]

/-- The two factors at the pitch add in the paired unit. Thus equality of the
paired unit at that one degree, as well as below it, supplies the equality of
the factor sums used by the response cancellation. -/
theorem final_neutral_grade_three_product_debt {U U₀ V V₀ : PowerSeries HField}
    {f : ℕ} {α β : HField} (f0 : 0 < f)
    (u0 : coeff 0 U⁻¹ = 1) (u00 : coeff 0 U₀⁻¹ = 1)
    (v0 : coeff 0 V⁻¹ = 1) (v00 : coeff 0 V₀⁻¹ = 1)
    (left : ∀ k < f, coeff k U⁻¹ = coeff k U₀⁻¹)
    (right : ∀ k < f, coeff k V⁻¹ = coeff k V₀⁻¹)
    (leftF : coeff f U⁻¹ = coeff f U₀⁻¹ - α)
    (rightF : coeff f V⁻¹ = coeff f V₀⁻¹ - β) :
    coeff f (U⁻¹ * V⁻¹) - coeff f (U₀⁻¹ * V₀⁻¹) = -(α + β) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ', sum_range_succ']
  have e :
      (∑ k ∈ range f, coeff (k + 1) U⁻¹ * coeff (f - (k + 1)) V⁻¹) -
        ∑ k ∈ range f, coeff (k + 1) U₀⁻¹ * coeff (f - (k + 1)) V₀⁻¹ = -α := by
    rw [← sum_sub_distrib, sum_eq_single (f - 1)]
    · rw [show f - 1 + 1 = f by omega, Nat.sub_self, v0, v00, mul_one, mul_one, leftF]
      ring
    · intro k hk ne
      have kf := mem_range.mp hk
      rw [left _ (by omega), right _ (by omega), sub_self]
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  simp only [Nat.sub_zero, u0, u00, one_mul]
  rw [rightF]
  linear_combination e

/-- The first entry of the two-column tape is the negative of the genuine
strict upper entry at `(1,f-2)` on the initial private cell. -/
theorem final_neutral_grade_three_tape_first {A : Diagram} {N f : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (f3 : 3 < f) (fit : f + 1 ≤ N)
    (cut : IsCut A 0) (last : IsCut A (f - 1)) :
    gradeThreeTailVector (gapMask hA (s := 1) (n := f - 2) (by decide)
        (by simpa using cut) (by rwa [show 1 + (f - 2) = f - 1 by omega])) (rightUnit hA) 0 =
      -kernelEntry hA hN 1 (f - 2) := by
  have e := final_grade_three_tail_columns hA hN (R := 1) (w := f - 2) (by decide)
    (by omega) (by omega : 1 + (f - 2) + 1 = f) fit (by simpa using cut)
    (by rwa [show 1 + (f - 2) = f - 1 by omega]) 0
  simp only [Fin.val_zero, Nat.sub_zero, show f - 2 + 2 = f by omega] at e
  unfold gradeThreeTailVector
  rw [← e, kernelEntry_eq hA hN (by omega) (by omega), neg_neg]
  have b : gradeThreeBack hA hN fit f = colSol hA hN (f - 2) ⟨1, by omega⟩ := by
    unfold gradeThreeBack backInput
    rw [dite_eq_left (by omega)]
    have sol : (lM hA hN *ᵥ kernelLoad hA ⟨f - 2, by omega⟩) =
        colSol hA hN (f - 2) := by
      unfold colSol
      congr 1
      funext k
      exact toep_apply_col _ k _
    rw [sol]
    congr 1
    exact Fin.ext (by change f + 1 - f = 1; omega)
  rw [b, Matrix.mulVec, dotProduct, sum_eq_single ⟨1, by omega⟩]
  · rw [toep, Matrix.of_apply, ite_eq_left le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_inv, show constantCoeff (uS hA) = 1 by
        rw [uS, PowerSeries.constantCoeff_mk, uA_zero], inv_one, one_mul]
  · intro k _ hk
    by_cases k0 : k.val = 0
    · rw [colSol_eq_zero_of_cut hA hN cut (by omega) k k0.le, mul_zero]
    · have high : (⟨1, by omega⟩ : Fin (N + 1)) < k := by
        have ne : k.val ≠ 1 := fun e => hk (Fin.ext e)
        change 1 < k.val
        omega
      have z : toep N (uS hA)⁻¹ ⟨1, by omega⟩ k = 0 := by
        rw [toep, of_apply, ite_eq_right (not_le.mpr high)]
      rw [z, zero_mul]
  · simp

/-- Matching the actual paired unit at the pitch fixes the sum of the two
endpoint debts. The equality must be at `f`, not merely below `f`. -/
theorem final_neutral_grade_three_paired_factor_sum {f : ℕ} (f0 : 0 < f)
    {U U₀ V V₀ T T₀ S S₀ : PowerSeries HField} {α β γ δ : HField}
    (actual : coeff f (U⁻¹ * V⁻¹) = coeff f (T⁻¹ * S⁻¹))
    (neutral : coeff f (U₀⁻¹ * V₀⁻¹) = coeff f (T₀⁻¹ * S₀⁻¹))
    (normU : coeff 0 U⁻¹ = 1) (normU₀ : coeff 0 U₀⁻¹ = 1)
    (normV : coeff 0 V⁻¹ = 1) (normV₀ : coeff 0 V₀⁻¹ = 1)
    (normT : coeff 0 T⁻¹ = 1) (normT₀ : coeff 0 T₀⁻¹ = 1)
    (normS : coeff 0 S⁻¹ = 1) (normS₀ : coeff 0 S₀⁻¹ = 1)
    (left : ∀ k < f, coeff k U⁻¹ = coeff k U₀⁻¹)
    (leftF : coeff f U⁻¹ = coeff f U₀⁻¹ - α)
    (right : ∀ k < f, coeff k V⁻¹ = coeff k V₀⁻¹)
    (rightF : coeff f V⁻¹ = coeff f V₀⁻¹ - β)
    (left' : ∀ k < f, coeff k T⁻¹ = coeff k T₀⁻¹)
    (leftF' : coeff f T⁻¹ = coeff f T₀⁻¹ - γ)
    (right' : ∀ k < f, coeff k S⁻¹ = coeff k S₀⁻¹)
    (rightF' : coeff f S⁻¹ = coeff f S₀⁻¹ - δ) : α + β = γ + δ := by
  have x := final_neutral_grade_three_product_debt f0 normU normU₀ normV normV₀
    left right leftF rightF
  have y := final_neutral_grade_three_product_debt f0 normT normT₀ normS normS₀
    left' right' leftF' rightF'
  rw [actual, neutral] at x
  linear_combination x - y

/-- At the actual nongrid reference output `f+1`, the entire logarithmic
coefficient equals that of the genuine row composite. In particular all
its positive input derivatives agree with the neutral reference; no
endpoint unit equality at degree `f` is asserted by this transfer. -/
theorem final_neutral_grade_three_log_reference {A : Diagram} {χ : Chart} {f L s t : ℕ}
    (hA : IsConnectedSkew A) (chart : χ.IsProperLegal) (real : χ.IsChartOf A)
    (pitch : χ.period = f) (f3 : 3 < f) (room : span χ.D < L)
    (phases : χ.ω.HasPhases s t) {R : Diagram} (hR : RowWords R L) :
    coeff (f + 1) (zlog hA) =
      coeff (f + 1) (zlog (chart.2.2.2.isConnectedSkew_compose hR.1)) := by
  have legal := chart.2.2.2
  have hR₀ := legal.isConnectedSkew_compose hR.1
  obtain ⟨spanA, J2, f2, _⟩ := chart_numbers chart real pitch
  obtain ⟨l, strip⟩ := exists_outerStrip legal pitch f2 phases hR chart.1 rfl room
  have Jf : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have Rf : 2 * f ≤ L * f := Nat.mul_le_mul_right f (by omega)
  have spR : span (χ.ω.compose R) = L * f + χ.ω.width := by
    rw [span_compose_nat legal pitch hR.1, hR.2.1]
  have spC := span_compose_nat legal pitch chart.1
  have eq : uA hA = uA (legal.isConnectedSkew_compose chart.1) :=
    (uA_congr _ hA (spC.trans spanA.symm) fun k hk =>
      words_of_isTranslate (legal.isConnectedSkew_compose chart.1) real hk).symm
  have logeq : zlog hA = zlog (legal.isConnectedSkew_compose chart.1) := by
    rw [zlog_eq_zl, zlog_eq_zl, uS, uS, eq]
  have no : ¬ f ∣ f + 1 := by
    intro h
    have e := Nat.dvd_sub h (dvd_refl f)
    rw [Nat.add_sub_cancel_left] at e
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) e
  rw [logeq, coeff_zlog_split legal pitch (by omega) strip chart.1 rfl (by omega),
    ite_eq_right no, add_zero, coeff_zlog_diagU hR₀ (by omega)]

/-- Extending the post interval by cut pieces does not change the loaded
first response row. Only the row actually used by the grade-three read
is subject to this comparison. -/
theorem final_neutral_grade_three_extend_post {w m l : ℕ} (M : WeakMask w)
    (short : WeakMask m) (long : WeakMask l) (ml : m ≤ l)
    (same : ∀ k : Fin (m + 1), long.inverse 0 ⟨k.val, by have := k.isLt; omega⟩ =
      short.inverse 0 k)
    (past : ∀ k : Fin (l + 1), m < k.val → long.inverse 0 k = 0)
    (U V : PowerSeries HField) :
    gradeThreeFiniteResponse M short U V = gradeThreeFiniteResponse M long U V := by
  unfold gradeThreeFiniteResponse
  dsimp only
  congr 1
  change (∑ k : Fin (m + 1), short.inverse 0 k *
      (coeff (k.val + 3) V⁻¹ - ∑ j : Fin (w + 1), coeff (k.val + (w + 2 - j.val)) hS *
        gradeThreeTailVector M V j)) =
    ∑ k : Fin (l + 1), long.inverse 0 k *
      (coeff (k.val + 3) V⁻¹ - ∑ j : Fin (w + 1), coeff (k.val + (w + 2 - j.val)) hS *
        gradeThreeTailVector M V j)
  let emb (k : Fin (m + 1)) : Fin (l + 1) := ⟨k.val, by have := k.isLt; omega⟩
  refine sum_of_injOn emb (fun a _ b _ e => ?_)
    (fun _ _ => mem_univ _) (fun k _ no => ?_) (fun k _ => ?_)
  · have h := congrArg (fun x : Fin (l + 1) => x.val) e
    exact Fin.ext h
  · have out : m < k.val := by
      by_contra h
      exact no ⟨⟨k.val, by omega⟩, mem_univ _, Fin.ext rfl⟩
    rw [past k out, zero_mul]
  · rw [show long.inverse 0 (emb k) = short.inverse 0 k from same k]

/-- The zero-extended first post row is the true restriction across a cut,
not an assumed agreement of the two post inverse matrices. -/
theorem final_neutral_grade_three_extend_of_cut {A : Diagram} {N a m l w : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N)
    (a0 : 0 < a) (ml : m ≤ l) (fit : a + l < N)
    (before : IsCut A (a - 1)) (short : IsCut A (a + m)) (long : IsCut A (a + l))
    (M : WeakMask w) (U V : PowerSeries HField) :
    gradeThreeFiniteResponse M (gapMask hA a0 before short) U V =
      gradeThreeFiniteResponse M (gapMask hA a0 before long) U V := by
  apply final_neutral_grade_three_extend_post M _ _ ml
  · intro k
    have shortFit : a + m < N := by omega
    rw [gapMask_inverse hA hN a0 before long fit,
      gapMask_inverse hA hN a0 before short shortFit]
    rfl
  · intro k hk
    rw [gapMask_inverse hA hN a0 before long fit]
    exact lM_eq_zero_of_cut hA hN short (by change a + 0 ≤ a + m; omega)
      (by change a + m < a + k.val; omega)

private theorem equal_input_of_eq {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (e : A = B) : uA hA = uA hB := by
  subst B
  rfl

/-- The first incoming-tape entries of the two genuine private cells agree.
The true opposite cap is lower, so the strict upper coefficient at
`(1,f-2)` is common. The attached right units have the correct first
coefficient by the genuine direct cap lag on both headings. -/
theorem final_neutral_grade_three_actual_tape_agree {F G P Zs : Diagram} {N D s f : ℕ}
    (C : CapData F G P Zs N D 0) (f3 : 3 < f) (fD : f < D) (s2 : 1 < s) (sD : s < D)
    (P0 : IsCut P 0) (Z0 : IsCut Zs 0) (Pc : IsCut P (f - 1)) (Zc : IsCut Zs (f - 1))
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (early : ∀ j, 0 < j → j < s →
      coeff j (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0) :
    gradeThreeTailVector (gapMask C.left (s := 1) (n := f - 2) (by decide)
      (by simpa using P0) (by rwa [show 1 + (f - 2) = f - 1 by omega])) (uS C.right) 0 =
    gradeThreeTailVector (gapMask C.right (s := 1) (n := f - 2) (by decide)
      (by simpa using Z0) (by rwa [show 1 + (f - 2) = f - 1 by omega])) (uS C.left) 0 := by
  let A : Coequal P (rotate Zs) D := (cap_input C).1
  let T : Coequal P Zs D := Induction.CapRead.capPair C
  obtain ⟨lag, _, _⟩ := final_cap_input_lag_of_quotient A.left A.right A.span_left A.span_right
    (by omega) sD early top
  have turnLag := lag.rotate A.left A.right A.schur
  have l : Agree 1 (rightUnit C.left) (uS C.right) := fun k hk => by
    rw [rightUnit, SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
    have eq := equal_input_of_eq (isConnectedSkew_rotate (isConnectedSkew_rotate C.right))
      C.right rotate_rotate
    have same := (turnLag.agree k (by omega)).symm
    change uA (isConnectedSkew_rotate C.left) k =
      uA (isConnectedSkew_rotate (isConnectedSkew_rotate C.right)) k at same
    rwa [eq] at same
  have r : Agree 1 (rightUnit C.right) (uS C.left) := fun k hk => by
    rw [rightUnit, SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
    exact lag.agree k (by omega)
  have li := (l.inv (constantCoeff_uS _) (constantCoeff_uS _)) 1 le_rfl
  have ri := (r.inv (constantCoeff_uS _) (constantCoeff_uS _)) 1 le_rfl
  let M := gapMask C.left (s := 1) (n := f - 2) (by decide)
    (by simpa using P0) (by rwa [show 1 + (f - 2) = f - 1 by omega])
  let M' := gapMask C.right (s := 1) (n := f - 2) (by decide)
    (by simpa using Z0) (by rwa [show 1 + (f - 2) = f - 1 by omega])
  change gradeThreeTailVector M (uS C.right) 0 = gradeThreeTailVector M' (uS C.left) 0
  have ml : gradeThreeTailVector M (uS C.right) 0 =
      gradeThreeTailVector M (rightUnit C.left) 0 := by rw [gradeThreeTailVector, gradeThreeTailVector, li]
  have mr : gradeThreeTailVector M' (uS C.left) 0 =
      gradeThreeTailVector M' (rightUnit C.right) 0 := by rw [gradeThreeTailVector, gradeThreeTailVector, ri]
  rw [ml, mr, final_neutral_grade_three_tape_first C.left T.span_left f3 (by omega) P0 Pc,
    final_neutral_grade_three_tape_first C.right T.span_right f3 (by omega) Z0 Zc]
  have one : ∀ k < 1, coeff k (wS C.left) = coeff k (wS C.pair.left) := by
    intro k hk
    rw [show k = 0 by omega, coeff_wS, coeff_wS]
    simp [pairedW, uA_zero]
  have y := final_large_lag_opposite_entry C (s := 1) (i := 1) (v := f - 2)
    (by omega) (by omega) (by omega) below one
  have DN : D ≤ N := by have := C.room; omega
  rw [below 1 (N - (f - 2)) (by omega)] at y
  have eq : kernelEntry C.right T.span_right 1 (f - 2) -
      kernelEntry C.left T.span_left 1 (f - 2) = 0 := by
    unfold kernelEntry
    change ent T.xM 1 (D - (f - 2)) = 0 at y
    unfold Coequal.xM at y
    rw [ent_of_lt _ (by omega) (by omega), Matrix.sub_apply] at y
    rwa [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega)]
  exact congrArg Neg.neg (sub_eq_zero.mp eq).symm

/-- The reference logarithmic response is read on the genuine two neutral
headings, with no substitution at a joint position. The direct cap
prefixes supply the actual ambient reference, and the marked row strips
supply the neutral logarithmic rows separately. -/
theorem final_neutral_grade_three_reference_derivative {F G P Zs B T : Diagram}
    {N D f L s t s' t' : ℕ} (C : CapData F G P Zs N D 0)
    {χ χ' : Chart} (left : χ.IsProperLegal) (right : χ'.IsProperLegal)
    (realL : χ.IsChartOf P) (realR : χ'.IsChartOf Zs) (fp : χ.period = f) (fp' : χ'.period = f)
    (f3 : 3 < f) (fit : f + 1 < D) (rL : span χ.D < L) (rR : span χ'.D < L)
    (phL : χ.ω.HasPhases s t) (phR : χ'.ω.HasPhases s' t')
    (hB : RowWords B L) (hT : RowWords T L) :
    dh (f - 2).toPNat' (logRow C.pair.turn.left C.pair.turn.right (f + 1)) =
      dh (f - 2).toPNat'
        (logRow (left.2.2.2.isConnectedSkew_compose hB.1)
          (right.2.2.2.isConnectedSkew_compose hT.1) (f + 1)) := by
  have prefLog {A Q : Diagram} (hA : IsConnectedSkew A) (hQ : IsConnectedSkew Q)
      (c : Cap A Q D 0) :
      coeff (f + 1) (zlog hA) = coeff (f + 1) (zlog hQ) := by
    rw [zlog_eq_zl, zlog_eq_zl]
    apply zl_congr (constantCoeff_uS _) (constantCoeff_uS _)
    intro k hk
    rw [SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
    exact Caps.uA_agree hA hQ c (k := k) (by omega)
  have l := (prefLog C.pair.turn.left C.left C.capF).trans
    (final_neutral_grade_three_log_reference C.left left realL fp f3 rL phL hB)
  have r := (prefLog C.pair.turn.right C.right C.capGs).trans
    (final_neutral_grade_three_log_reference C.right right realR fp' f3 rR phR hT)
  unfold logRow
  rw [l, r]

private theorem neutral_log_read {F G : Diagram} {N I j : ℕ} (h : Coequal F G N)
    (I0 : 0 < I) (IN : I ≤ N) (j0 : 0 < j) (jN : j ≤ N) :
    dh j.toPNat' (logRow h.left h.right I) =
      ∑ b ∈ range (N - j + 1), ent h.xM I b * coeff (N - j - b) (wS h.left) := by
  have jv : (j.toPNat' : ℕ) = j := by rw [Nat.toPNat'_coe, ite_eq_left j0]
  have logc : coeff I (zlog h.right) - coeff I (zlog h.left) = I * logRow h.left h.right I := by
    unfold logRow
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr I0.ne')]
  simpa only [jv] using dh_row h j.toPNat' (by rwa [jv]) IN I0 logc

private theorem neutral_unit_head {F G : Diagram} {N : ℕ} (h : Coequal F G N) :
    coeff 0 (wS h.left) = 1 := by
  rw [coeff_wS]
  simp [pairedW, uA_zero]

private theorem neutral_log_grade {F G : Diagram} {N I v : ℕ} (h : Coequal F G N)
    (vI : v < I) (IN : I ≤ N) (lower : ∀ b, I + b < N → ent h.xM I b = 0) :
    dh (I - v).toPNat' (logRow h.left h.right I) =
      ∑ a ∈ range (v + 1), ent h.xM I (N - I + a) * coeff (v - a) (wS h.left) := by
  rw [neutral_log_read h (by omega) IN (by omega) (by omega),
    show N - (I - v) + 1 = (N - I) + (v + 1) by omega, sum_range_add]
  have e : (∑ a ∈ range (N - I), ent h.xM I a * coeff (N - (I - v) - a) (wS h.left)) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [lower a (by have := mem_range.mp ha; omega), zero_mul]
  rw [e, zero_add]
  apply sum_congr rfl
  intro a ha
  rw [show N - (I - v) - (N - I + a) = v - a by omega]

/-- Equality of the whole reference log row and the three low paired-unit
coefficients identifies the **raw** grade-three crossing in the actual cap
and in the genuine neutral row composite. Upper zeroes on the neutral row
are derived from the true derivative, not assigned at the end. -/
theorem final_neutral_grade_three_raw_reference {P Zs A B : Diagram} {D N I : ℕ}
    (cap : Coequal P Zs D) (neutral : Coequal A B N)
    (I3 : 3 < I) (ID : I ≤ D) (DN : D ≤ N)
    (log : logRow cap.left cap.right I = logRow neutral.left neutral.right I)
    (units : Agree 3 (wS cap.left) (wS neutral.left))
    (lower : ∀ b, I + b < D → ent cap.xM I b = 0) :
    ent cap.xM I (D - I + 3) = ent neutral.xM I (N - I + 3) := by
  have high (j : ℕ) (Ij : I < j) : dh j.toPNat' (logRow cap.left cap.right I) = 0 := by
    by_cases jD : j ≤ D
    · rw [neutral_log_read cap (by omega) ID (by omega) jD]
      apply sum_eq_zero
      intro b hb
      rw [lower b (by have := mem_range.mp hb; omega), zero_mul]
    · rw [dh_logRow cap.left cap.right j.toPNat' (by omega), qS, qS]
      have jv : (j.toPNat' : ℕ) = j := by rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
      rw [dS_uS_eq_zero cap.left (by rw [cap.span_left, jv]; omega),
        dS_uS_eq_zero cap.right (by rw [cap.span_right, jv]; omega),
        zero_mul, zero_mul, map_zero, sub_self]
  have lower' : ∀ b, I + b < N → ent neutral.xM I b = 0 := by
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro hb
      have e := high (N - b) (by omega)
      rw [log, neutral_log_read neutral (by omega) (ID.trans DN) (by omega) (by omega),
        show N - (N - b) = b by omega, sum_range_succ, Nat.sub_self, neutral_unit_head neutral, mul_one] at e
      rw [sum_eq_zero (fun a ha => by
          have ab := mem_range.mp ha
          rw [ih a ab (by omega), zero_mul]), zero_add] at e
      exact e
  have eqs (v : ℕ) (v3 : v ≤ 3) :
      (∑ a ∈ range (v + 1), ent cap.xM I (D - I + a) * coeff (v - a) (wS cap.left)) =
        ∑ a ∈ range (v + 1), ent neutral.xM I (N - I + a) * coeff (v - a) (wS neutral.left) := by
    rw [← neutral_log_grade cap (by omega : v < I) ID lower, log,
      neutral_log_grade neutral (by omega : v < I) (ID.trans DN) lower']
  suffices all : ∀ v ≤ 3, ent cap.xM I (D - I + v) = ent neutral.xM I (N - I + v) from
    all 3 le_rfl
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro v3
    have eq := eqs v v3
    rw [sum_range_succ, sum_range_succ, Nat.sub_self, neutral_unit_head cap, neutral_unit_head neutral,
      mul_one, mul_one] at eq
    have earlier :
        (∑ a ∈ range v, ent cap.xM I (D - I + a) * coeff (v - a) (wS cap.left)) =
          ∑ a ∈ range v, ent neutral.xM I (N - I + a) * coeff (v - a) (wS neutral.left) := by
      apply sum_congr rfl
      intro a ha
      have av := mem_range.mp ha
      rw [ih a av (by omega), units _ (by omega)]
    rw [earlier] at eq
    exact add_left_cancel eq

private theorem neutral_post_height_of_words {A U : Diagram} (hA : IsConnectedSkew A)
    (hU : IsConnectedSkew U) {D m : ℕ} (cut : IsCut A D)
    (fitA : D + 1 + m < span A) (fitU : m + 1 < span U)
    (words : ∀ k ≤ m, wordX A (D + 1 + k) = wordX U (1 + k) ∧
      wordY A (D + 1 + k) = wordY U (1 + k)) :
    heightB A (D + 1 + m) = heightB U (m + 1) := by
  rw [height_interval hA (a := D + 1) (by omega) fitA.le,
    show m + 1 = 1 + m by omega, height_interval hU (a := 1) (by decide) (by omega),
    Nat.add_sub_cancel, cut.2]
  have start : heightB U 0 = 1 := by simp [heightB, wordHeight, wordX_zero, wordY_zero]
  rw [start]
  congr 1
  simp only [Nat.add_comm 1 m]
  apply sum_congr rfl
  intro k hk
  have km : k ≤ m := by have := mem_range.mp hk; omega
  obtain ⟨x, y⟩ := words k km
  have fit1 : D + 1 + k < span A + 1 := by omega
  have fit2 : 1 + k < span U + 1 := by omega
  simp only [boundaryX, boundaryY, mem_filter, mem_range, fit1, fit2, true_and, x, y]

/-- The complete first post piece is the actual initial piece, including its
test mask. This retains the mask data from the order-one continuation, which
a scalar-free response value alone does not retain. -/
theorem final_neutral_grade_three_first_post_masks {F G : Diagram} {N p n D c : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p) (fit : D + 1 ≤ N)
    (D1 : 1 < D) (n1 : 1 ≤ n)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (growth : 1 < periodLCM (fun v => listPeriod (W v)) (n - 1))
    (c1 : 1 ≤ c) (initial : IsCut F c) :
    ∃ m, m + 1 ≤ c ∧ IsCut F (1 + m) ∧ IsCut F (D + 1 + m) ∧
      gapS F (D + 1) m = gapS F 1 m ∧ gapP F (D + 1) m = gapP F 1 m := by
  have D0 : 0 < D := by omega
  obtain ⟨pivot, last⟩ := small_regular_pivot h D0 (by omega) (by omega) low ne φ0 φ1 strict
  obtain ⟨vis, far⟩ := final_direct_lag_marker_strips pN Dp D1 hD minimum strict
  have no : ¬ periodLCM (fun v => listPeriod (W v)) (n - 1) ∣ 1 :=
    Nat.not_dvd_of_pos_of_lt (by decide) growth
  have early := final_direct_lag_prefix h D0 pN Dp two fit D1 n1 hD low ne φ0 φ1
    periodP strict minimum (fun j j0 j1 => by simpa [show j = 1 by omega] using no)
  obtain ⟨e, U, hU, ege, cutE, _, spanU, words, literal, _, first, _, response⟩ :=
    LagMarker.lag_polynomial_union h (J₀ := 0) (δ := 1) D0 D0 D1 low ne φ0 φ1
      (by simpa using vis) (by simpa using pivot) (by simpa using last) (by simpa using far)
  have ur := (h.row_eq_zero_iff (i := D + 1) (by omega) (by omega)).1
    ((early.2 1 (by decide) le_rfl).2.1)
  have eq := zlog_sub h D0 low (D + 1) (by omega)
  rw [ur, sub_self, eq_comm] at eq
  have zn := (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  rw [(response 1 le_rfl).1] at zn
  have leading : coeff D (uS h.right * (uS h.left)⁻¹) ≠ 0 := by
    rw [first]
    exact sub_ne_zero.mpr ne.symm
  have zz := (mul_eq_zero.mp zn).resolve_left leading
  have inv0 : constantCoeff (uS h.left)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one]
  have inv1 : coeff 1 (uS h.left)⁻¹ = -uA h.left 1 := by
    have e := congrArg (coeff 1) (PowerSeries.inv_mul_cancel (uS h.left) (constantCoeff_uS h.left))
    rw [PowerSeries.coeff_one_mul, inv0, constantCoeff_uS_one, mul_one,
      SkewExistenceAyb.coeff_uS, PowerSeries.coeff_one, ite_eq_right one_ne_zero] at e
    linear_combination e
  rw [PowerSeries.coeff_one_mul, inv0, constantCoeff_uS_one, mul_one,
    inv1, SkewExistenceAyb.coeff_uS] at zz
  have unit : uA hU 1 = uA h.left 1 := by linear_combination zz
  have eN : e < N := h.span_left ▸ cutE.1
  have ege' : D + 1 ≤ e := by simpa using ege
  have start : IsCut F (1 - 1) := by
    refine ⟨by rw [h.span_left]; omega, ?_⟩
    simp [heightB, wordHeight, wordX_zero, wordY_zero]
  obtain ⟨r, endF, endU, origin⟩ := LagMarker.item_of_inputs h.left hU (s := 1)
    (fun k k1 => by
      interval_cases k
      · rw [uA_zero, uA_zero]
      · exact unit.symm)
    (by rw [h.span_left]; omega) (by omega) le_rfl le_rfl start
  have rc : r ≤ c := by
    by_contra hn
    rcases endF.2 with one | item
    · omega
    · have above := item.above c c1 (by omega)
      have eq := initial.2
      change wordHeight (wordX F) (wordY F) c = 1 at eq
      omega
  have r0 : 1 ≤ r := endF.le
  have rfit := endU.1.1
  let m := r - 1
  have mr : 1 + m = r := by dsimp [m]; omega
  have stopFit : D + 1 + m < span F := by rw [h.span_left]; omega
  have postWords (k : ℕ) (km : k ≤ m) :
      wordX F (D + 1 + k) = wordX U (1 + k) ∧
        wordY F (D + 1 + k) = wordY U (1 + k) := by
    have w := words (k + 1) (by omega)
    have same := literal (D + (k + 1)) (by omega) (by omega)
    rw [same.1, same.2, min_self, max_self] at w
    simpa only [Nat.add_assoc, Nat.add_comm k 1] using And.intro w.1.symm w.2.symm
  obtain ⟨_, _, cut, _⟩ := final_opposite_log_true_cuts h D0 (by omega) (by omega) low ne φ0 φ1 strict
  refine ⟨m, by omega, mr.symm ▸ endF.1,
    ⟨stopFit, ?_⟩, ?_, ?_⟩
  · rw [neutral_post_height_of_words h.left hU cut stopFit (by omega) postWords,
      show m + 1 = r by omega]
    exact endU.1.2
  all_goals
    ext k
    have km : k.val ≤ m := Nat.le_of_lt_succ k.isLt
    have actual := postWords k.val km
    have orig := origin (1 + k.val) (by omega)
    have x := actual.1.trans orig.1
    have y := actual.2.trans orig.2
    have aFit : D + 1 + k.val < span F + 1 := by omega
    have bFit : 1 + k.val < span F + 1 := by omega
    simp only [gapS, gapP, boundaryX, boundaryY, mem_filter, mem_univ, mem_range,
      true_and, aFit, bFit, x, y]

/-- The actual heading and the neutral row use the same **loaded** finite
response. The actual post item is smaller in general; it is extended by
the genuinely cut neutral pieces, so no comparison of larger ambient
post-inverse rows is assumed. The only remaining distinction is the
pair of attached versus neutral units. -/
theorem final_neutral_grade_three_actual_loaded {F G P Zs : Diagram} {N p n D f L : ℕ}
    (C : CapData F G P Zs N D 0) (hP : PitchStatement)
    {χ : Chart} (chart : χ.IsProperLegal) (real : χ.IsChartOf P)
    (pitch : χ.period = f) (aligned : span χ.D * f = D) (f3 : 3 < f)
    (L3 : 3 ≤ L) {R : Diagram} (hR : RowWords R L)
    {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p) (n1 : 1 ≤ n)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ i < D, uA C.pair.left i = uA C.pair.right i)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (growth : 1 < periodLCM (fun v => listPeriod (W v)) (n - 1)) :
    ∃ M : WeakMask (f - 2),
      M.S = gapS (χ.ω.compose R) 1 (f - 2) ∧ M.P = gapP (χ.ω.compose R) 1 (f - 2) ∧
      kernelEntry C.pair.left C.pair.span_left (D + 1) (D - 2) =
        gradeThreeFiniteResponse M M (uS C.left) (uS C.right) := by
  let h := C.pair
  let A := χ.ω.compose R
  let w := f - 2
  have capSpan : span P = D := by simpa using C.capF.span_P
  obtain ⟨spP, J2, _, _⟩ := chart_numbers chart real pitch
  have tw : 2 * f ≤ D := aligned ▸ Nat.mul_le_mul_right f J2
  have width : χ.ω.width = 0 := by omega
  have D0 : 0 < D := by omega
  have DF : D < N := by have := C.room; omega
  have fit : D + 1 ≤ N := by omega
  obtain ⟨preCut, origCut⟩ := final_neutral_grade_three_cap_cuts capSpan chart real pitch aligned
  have importCut (k : ℕ) (kD : k < D) (cut : IsCut P k) : IsCut F k := by
    refine ⟨by rw [h.span_left]; omega, ?_⟩
    have eq : heightB P k = heightB F k := by
      unfold heightB wordHeight
      apply sum_congr rfl
      intro j hj
      have jl := mem_range.mp hj
      rw [(C.capF.agree j (by omega)).1, (C.capF.agree j (by omega)).2]
    exact eq ▸ cut.2
  have initial := importCut (f - 1) (by omega) origCut
  obtain ⟨m, mBound, initialShort, postStop, sameS, sameP⟩ :=
    final_neutral_grade_three_first_post_masks h pN Dp two fit (by omega) n1 hD low C.lag
      φ0 φ1 periodP strict minimum growth (by omega) initial
  obtain ⟨_, _, cutD, _⟩ := final_opposite_log_true_cuts h D0 (by omega) (by omega) low C.lag φ0 φ1 strict
  have postFit : D + 1 + m < N := h.span_left ▸ postStop.1
  have first := final_grade_three_scalar_free_response h.left h.span_left h.left (by omega)
    cutD postStop postFit (by have := initialShort.1; omega)
    (fun k hk => by rw [sameS]; exact mem_filter.mpr ⟨mem_univ _, by simpa [Nat.add_comm 1] using hk⟩)
    (fun k hk => by rw [sameP] at hk; simpa [Nat.add_comm 1] using (mem_filter.mp hk).2) rfl
  have R0 : 0 < D - f + 1 := by omega
  have tailStart : IsCut F (D - f + 1 - 1) := by simpa using importCut (D - f) (by omega) preCut
  have tailEnd : IsCut F (D - f + 1 + w) := by
    rw [show D - f + 1 + w = D - 1 by dsimp [w]; omega]
    exact ⟨by rw [h.span_left]; omega, C.capF.cut_before⟩
  let M := gapMask h.left R0 tailStart tailEnd
  let post := gapMask h.left (show 0 < D + 1 by omega) (by simpa using cutD) postStop
  have loaded : kernelEntry h.left h.span_left (D + 1) (D - 2) =
      gradeThreeFiniteResponse M post (uS h.left) (rightUnit h.left) := by
    have conv (L : ℕ → HField) := final_grade_three_tail_sum h.left h.span_left
      R0 (by dsimp [w]; omega : 1 ≤ w) (by dsimp [w]; omega : D - f + 1 + w + 1 = D)
      fit tailStart tailEnd L
    unfold gradeThreeStrictEarlier gradeThreeStrictLoad at first
    rw [conv] at first
    rw [final_grade_three_first_post_gap h.left h.span_left cutD postStop postFit, first]
    unfold gradeThreeFiniteResponse
    dsimp only
    rw [zero_sub]
    have loads :
        (fun k : Fin (m + 1) => coeff (k.val + 3) (rightUnit h.left)⁻¹ -
          ∑ r ∈ Icc 2 (D + 1), coeff (k.val + r) hS * gradeThreeBack h.left h.span_left fit r) =
        fun k : Fin (m + 1) => coeff (k.val + 3) (rightUnit h.left)⁻¹ -
          ∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) hS *
            gradeThreeTailVector M (rightUnit h.left) x := by
      funext k
      rw [conv]
    rw [loads]
  have legal := chart.2.2.2
  have hA : IsConnectedSkew A := legal.isConnectedSkew_compose hR.1
  let χ₀ : Chart := ⟨R, χ.ω⟩
  have χ₀Legal : χ₀.IsProperLegal :=
    ⟨hR.1, (show 2 ≤ span R by rw [hR.2.1]; omega).trans Finset.card_image_le,
      chart.2.2.1, legal⟩
  have χ₀Real : χ₀.IsChartOf A := ⟨0, SkewGluing.translate_zero.symm⟩
  obtain ⟨spanA, Ac0, AcLast, Acf, AcEnd⟩ :=
    final_neutral_grade_three_row_cuts legal pitch width f3 L3 hR
  have room : 3 * f ≤ span A := by rw [spanA]; exact Nat.mul_le_mul_right f L3
  have shifted (k : ℕ) (k0 : k ≤ w) :
      wordX A (f + 1 + k) = wordX F (1 + k) ∧ wordY A (f + 1 + k) = wordY F (1 + k) := by
    have rf : 1 + k < f := by dsimp [w] at k0; omega
    have bits := final_neutral_grade_three_private_bits (A := A) (j := 1)
      hP hA χ₀Legal χ₀Real pitch width (by omega : 0 < 1 + k) rf (by omega)
    have common (l : Label) := word_eq_of_lt_period legal hR.1 chart.1
      χ₀Real real pitch rf (by omega) (by rw [capSpan]; omega) l
    have Fbits := C.capF.agree (1 + k) (by omega)
    simpa only [one_mul, Nat.add_assoc] using
      And.intro (bits.1.trans ((common .X).trans Fbits.1))
        (bits.2.trans ((common .Y).trans Fbits.2))
  have mw : m ≤ w := by dsimp [w]; omega
  have AcSmall : IsCut A (f + 1 + m) := by
    have fitF : m + 1 < span F := by simpa [Nat.add_comm] using initialShort.1
    have e := neutral_post_height_of_words hA h.left Acf (show f + 1 + m < span A by
      dsimp [w] at mw; omega) fitF (fun k km => shifted k (km.trans mw))
    refine ⟨by dsimp [w] at mw; omega, e.trans ?_⟩
    simpa [Nat.add_comm] using initialShort.2
  have AcFull : IsCut A (f + 1 + w) := by
    rwa [show f + 1 + w = 2 * f - 1 by dsimp [w]; omega]
  have A0 : IsCut A (1 - 1) := by simpa using Ac0
  have A1 : IsCut A (1 + w) := by rwa [show 1 + w = f - 1 by dsimp [w]; omega]
  let neutral := gapMask hA (by decide : 0 < 1) A0 A1
  have AcBefore : IsCut A (f + 1 - 1) := by simpa using Acf
  let short := gapMask hA (show 0 < f + 1 by omega) AcBefore AcSmall
  let full := gapMask hA (show 0 < f + 1 by omega) AcBefore AcFull
  obtain ⟨tailS, tailP, fullS, fullP⟩ :=
    final_neutral_grade_three_tail_masks hP C.left C.capF chart real pitch width f3 L3 hR
  have tailInv : M.inverse = neutral.inverse := inverse_congr tailS tailP
  have shortS : short.S = post.S := by
    change gapS A (f + 1) m = gapS F (D + 1) m
    rw [sameS]
    ext i
    have km := Nat.le_of_lt_succ i.isLt
    obtain ⟨_, eq⟩ := shifted i.val (km.trans mw)
    have aa : f + 1 + i.val < span A + 1 := by dsimp [w] at mw; omega
    have ff : 1 + i.val < span F + 1 := by rw [h.span_left]; dsimp [w] at mw; omega
    simp only [gapS, boundaryY, mem_filter, mem_univ, mem_range, true_and, aa, ff, eq]
  have shortP : short.P = post.P := by
    change gapP A (f + 1) m = gapP F (D + 1) m
    rw [sameP]
    ext i
    have km := Nat.le_of_lt_succ i.isLt
    obtain ⟨eq, _⟩ := shifted i.val (km.trans mw)
    have aa : f + 1 + i.val < span A + 1 := by dsimp [w] at mw; omega
    have ff : 1 + i.val < span F + 1 := by rw [h.span_left]; dsimp [w] at mw; omega
    simp only [gapP, boundaryX, mem_filter, mem_univ, mem_range, true_and, aa, ff, eq]
  have unit : gradeThreeFiniteResponse neutral neutral (uS h.left) (rightUnit h.left) =
      gradeThreeFiniteResponse neutral neutral (uS C.left) (uS C.right) := by
    apply final_grade_three_finite_units
    · intro a ha
      have e : Agree a (uS h.left) (uS C.left) := fun j hj => by
        rw [SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
        exact Caps.uA_agree h.left C.left C.capF (by dsimp [w] at ha; omega)
      exact (e.inv (constantCoeff_uS _) (constantCoeff_uS _)) a le_rfl
    · intro a ha
      have e : Agree a (rightUnit h.left) (uS C.right) := fun j hj => by
        rw [rightUnit, SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
        exact Caps.uA_agree (isConnectedSkew_rotate h.left) C.right C.capFs
          (by dsimp [w] at ha; omega)
      exact (e.inv (constantCoeff_uS _) (constantCoeff_uS _)) a le_rfl
  have t1 : gradeThreeFiniteResponse M post (uS h.left) (rightUnit h.left) =
      gradeThreeFiniteResponse neutral short (uS h.left) (rightUnit h.left) := by
    unfold gradeThreeFiniteResponse gradeThreeTailVector
    dsimp only
    rw [tailInv, inverse_congr shortS shortP]
  have t2 : gradeThreeFiniteResponse neutral short (uS h.left) (rightUnit h.left) =
      gradeThreeFiniteResponse neutral full (uS h.left) (rightUnit h.left) :=
    final_neutral_grade_three_extend_of_cut hA rfl (by omega) mw
      (by dsimp [w]; omega) AcBefore AcSmall AcFull neutral _ _
  have t3 : gradeThreeFiniteResponse neutral full (uS h.left) (rightUnit h.left) =
      gradeThreeFiniteResponse neutral neutral (uS h.left) (rightUnit h.left) := by
    unfold gradeThreeFiniteResponse
    dsimp only
    rw [show full.inverse = neutral.inverse from inverse_congr fullS fullP]
  exact ⟨neutral, rfl, rfl, loaded.trans (t1.trans (t2.trans (t3.trans unit)))⟩

/-- Reverse the two actual headings without changing the direct carrier. The
two attached caps exchange roles. -/
theorem final_neutral_grade_three_opposite_caps {F G P Zs : Diagram} {N D : ℕ}
    (C : CapData F G P Zs N D 0)
    (low : ∀ i < D, uA C.pair.left i = uA C.pair.right i) :
    ∃ C' : CapData (rotate G) (rotate F) Zs P N D 0, C'.pair = C.pair.rot.swap := by
  let h := C.pair
  have hD : D < span F := by simpa using C.capF.span_F
  have lag : IsLag h.left h.right D := ⟨hD, fun j hj => (low j hj).symm, C.lag.symm⟩
  have rot := lag.rotate h.left h.right h.schur
  exact ⟨⟨h.rot.swap, C.right, C.left,
    C.room, rot.differ, C.capGs, C.capFs,
    by simpa only [rotate_rotate] using C.capG, by simpa only [rotate_rotate] using C.capF⟩, rfl⟩

/-- The neutral row of the turned mark is the true turn of the neutral row
of the original mark, using the turned row outer. -/
theorem final_neutral_grade_three_row_turn {R : Diagram} {L : ℕ}
    (hR : RowWords R L) : RowWords (rotate R) L := by
  have sp : span (rotate R) = L := span_rotate.trans hR.2.1
  refine ⟨isConnectedSkew_rotate hR.1, sp, ?_⟩
  intro k kL
  have kR : k ≤ span R := by rwa [hR.2.1]
  have e := hR.2.2 (L - k) (Nat.sub_le _ _)
  have L0 : 0 < L := by
    rw [← hR.2.1]
    have e := SkewGluing.span_pos hR.1
    exact_mod_cast e
  rw [wordX_rotate hR.1 kR, wordY_rotate hR.1 kR, hR.2.1, e.1, e.2]
  by_cases k0 : k = 0
  · subst k
    simp [L0.ne', Ne.symm L0.ne']
  · by_cases kL' : k = L
    · subst k
      simp [L0.ne', Ne.symm L0.ne']
    · simp [k0, kL', show L - k ≠ L by omega, show L - k ≠ 0 by omega]

private theorem neutral_rotated_chart {A : Diagram} {χ : Chart} {f : ℕ}
    (chart : χ.IsProperLegal) (real : χ.IsChartOf A) (fp : χ.period = f) :
    let ψ : Chart := ⟨rotate χ.D, χ.ω.rotate⟩
    ψ.IsProperLegal ∧ ψ.IsChartOf (rotate A) ∧ ψ.period = f := by
  obtain ⟨v, e⟩ := real
  refine ⟨⟨isConnectedSkew_rotate chart.1, by
    rw [Chart.card_rotate]; exact chart.2.1,
    by rw [MarkedInner.rotate_E, Chart.card_rotate]; exact chart.2.2.1,
    MarkedInner.isLegal_rotate chart.2.2.2⟩, ⟨-v, ?_⟩, ?_⟩
  · rw [e, Chart.parent, rotate_translate_eq]
    exact congrArg (SkewGluing.translate (-v)) (MarkedInner.rotate_compose chart.1.2.1 χ.ω).symm
  · change χ.ω.rotate.period = (f : ℤ)
    rw [MarkedInner.period_rotate]
    exact fp

private theorem kernel_change_span {A : Diagram} {N N' : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (hN' : span A = N') (i j : ℕ) :
    kernelEntry hA hN i j = kernelEntry hA hN' i j := by
  subst N
  subst N'
  rfl

private theorem finite_masks_congr {w m : ℕ} {M M' : WeakMask w} {P P' : WeakMask m}
    (pre : M.inverse = M'.inverse) (post : P.inverse = P'.inverse) (U V : PowerSeries HField) :
    gradeThreeFiniteResponse M P U V = gradeThreeFiniteResponse M' P' U V := by
  unfold gradeThreeFiniteResponse gradeThreeTailVector
  dsimp only
  rw [pre, post]

/-- The full loaded aligned grade-three comparison. Both headings use the
actual attached caps; the neutral opposite heading is the genuine turn of
the row composite. At the endpoint the strip factors exchange, and their
common charge multiplies the equal first tape entries. -/
theorem final_neutral_grade_three_aligned_crossing {F G P Zs : Diagram} {N p n D f s : ℕ}
    (C : CapData F G P Zs N D 0) (hP : PitchStatement)
    {χ χ' : Chart} (left : χ.IsProperLegal) (right : χ'.IsProperLegal)
    (realL : χ.IsChartOf P) (realR : χ'.IsChartOf (rotate Zs)) (mark : χ'.ω = χ.ω)
    (fp : χ.period = f) (fp' : χ'.period = f)
    (aligned : span χ.D * f = D) (f3 : 3 < f)
    {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p) (n1 : 1 ≤ n)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ i < D, uA C.pair.left i = uA C.pair.right i)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (growth : 1 < periodLCM (fun v => listPeriod (W v)) (n - 1))
    (s3 : 3 < s) (sD : s < D)
    (early : ∀ k, 0 < k → k < s →
      coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0) :
    ent C.pair.turn.xM (D + 1) (N - D + 2) =
      ent C.pair.turn.xM (f + 1) (N - f + 2) := by
  let h := C.pair
  let K : Coequal P (rotate Zs) D := (cap_input C).1
  let Z : Coequal P Zs D := Induction.CapRead.capPair C
  obtain ⟨C', hp'⟩ := final_neutral_grade_three_opposite_caps C low
  have spanD : span χ'.D = span χ.D := by
    obtain ⟨a, _, _, _⟩ := chart_numbers left realL fp
    obtain ⟨b, _, _, _⟩ := chart_numbers right realR fp'
    rw [K.span_left] at a
    rw [K.span_right, mark] at b
    have prod : span χ'.D * f = span χ.D * f := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < f) prod
  obtain ⟨_, J2, _, _⟩ := chart_numbers left realL fp
  have Jf : 2 * f ≤ D := aligned ▸ Nat.mul_le_mul_right f J2
  have DN : D < N := by have := C.room; omega
  have width : χ.ω.width = 0 := by
    have a := (chart_numbers left realL fp).1
    rw [K.span_left, aligned] at a
    omega
  have width' : χ'.ω.width = 0 := by rw [mark, width]
  let ψ : Chart := ⟨rotate χ'.D, χ'.ω.rotate⟩
  obtain ⟨ψlegal, ψturn, ψpitch⟩ := neutral_rotated_chart right realR fp'
  have ψreal : ψ.IsChartOf Zs := by simpa only [rotate_rotate] using ψturn
  have ψwidth : ψ.ω.width = 0 := by
    change χ'.ω.rotate.width = 0
    rw [MarkedInner.width_rotate, width']
  have ψalign : span ψ.D * f = D := by
    change span (rotate χ'.D) * f = D
    rw [span_rotate, spanD, aligned]
  have Xeq : substXY φ (ent C'.pair.xM) = substXY φ (ent h.xM) := by
    congr 1
    funext a b
    rw [hp', h.rot.ent_swap, h.ent_rot, neg_neg]
  have min' : MinWeight (carrierList (substXY φ (ent C'.pair.xM)) N) W n p := by rwa [Xeq]
  have strict' : ∀ a b, a + b < N → substXY φ (ent C'.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b := by
    rw [Xeq]
    exact strict
  have lag : IsLag h.left h.right D := ⟨by rw [h.span_left]; omega, fun j hj => (low j hj).symm, C.lag.symm⟩
  have rt := lag.rotate h.left h.right h.schur
  have low' : ∀ i < D, uA C'.pair.left i = uA C'.pair.right i := by
    intro i hi
    rw [hp']
    exact rt.agree i hi
  let L := span χ.D + 2
  obtain ⟨R, hR⟩ := exists_rowWords (n := L) (by dsimp [L]; omega)
  have hR' := final_neutral_grade_three_row_turn hR
  let A := χ.ω.compose R
  let B := ψ.ω.compose (rotate R)
  have hA := left.2.2.2.isConnectedSkew_compose hR.1
  have hB := ψlegal.2.2.2.isConnectedSkew_compose hR'.1
  have turn : rotate A = B := by
    change rotate (χ.ω.compose R) = χ'.ω.rotate.compose (rotate R)
    rw [mark]
    exact (MarkedInner.rotate_compose hR.1.2.1 χ.ω).symm
  have spA : span A = L * f := by
    rw [span_compose_nat left.2.2.2 fp hR.1, hR.2.1, width, add_zero]
  have spB : span B = L * f := by rw [← turn, span_rotate, spA]
  let H : Coequal A B (L * f) :=
    ⟨hA, hB, by rw [← turn, cellSchur_rotate], spA⟩
  have L3 : 3 ≤ L := by dsimp [L]; omega
  obtain ⟨M, MS, MP, loadF⟩ := final_neutral_grade_three_actual_loaded C hP left realL fp aligned f3
    L3 hR pN Dp two n1 hD low φ0 φ1 periodP strict minimum growth
  obtain ⟨M', MS', MP', loadG⟩ := final_neutral_grade_three_actual_loaded C' hP ψlegal ψreal ψpitch
    ψalign f3 L3 hR' pN Dp two n1 hD low' φ0 φ1 periodP strict' min' growth
  have roomA : span χ.D < L := by dsimp [L]; omega
  have roomB : span ψ.D < L := by change span (rotate χ'.D) < L; rw [span_rotate, spanD]; exact roomA
  obtain ⟨_, _, sameS, sameP⟩ := final_neutral_grade_three_tail_masks hP C.left C.capF
    left realL fp width f3 L3 hR
  obtain ⟨_, _, sameS', sameP'⟩ := final_neutral_grade_three_tail_masks hP C'.left C'.capF
    ψlegal ψreal ψpitch ψwidth f3 L3 hR'
  obtain ⟨M₀, sM, pM, readA⟩ := final_neutral_grade_three_fitted_reference left.2.2.2 fp width f3 L3 hR sameS sameP
  obtain ⟨M₁, sM', pM', readB⟩ := final_neutral_grade_three_fitted_reference ψlegal.2.2.2 ψpitch ψwidth
    f3 L3 hR' sameS' sameP'
  have masks : M₀.inverse = M.inverse := inverse_congr (sM.trans MS.symm) (pM.trans MP.symm)
  have masks' : M₁.inverse = M'.inverse := inverse_congr (sM'.trans MS'.symm) (pM'.trans MP'.symm)
  have Aunit : rightUnit hA = uS hB := by
    unfold rightUnit uS
    rw [equal_input_of_eq _ _ turn]
  have Bunit : rightUnit hB = uS hA := by
    unfold rightUnit uS
    rw [equal_input_of_eq _ _ (by rw [← turn, rotate_rotate] : rotate B = A)]
  rw [Aunit] at readA
  rw [Bunit] at readB
  have readA' := readA.trans (finite_masks_congr masks masks (uS hA) (uS hB))
  have readB' := readB.trans (finite_masks_congr masks' masks' (uS hB) (uS hA))
  obtain ⟨a, b, phase, _, _, _, _, _⟩ :=
    exists_phases_of_charts hP left left rfl realL realL fp C.left C.left rfl
  obtain ⟨a', b', phase', _, _, _, _, _⟩ :=
    exists_phases_of_charts hP ψlegal ψlegal rfl ψreal ψreal ψpitch C.right C.right rfl
  obtain ⟨α, stripA⟩ := final_neutral_grade_three_actual_strip C.left left realL fp f3 roomA phase hR
  obtain ⟨β, stripB⟩ := final_neutral_grade_three_actual_strip C.right ψlegal ψreal ψpitch f3 roomB phase' hR'
  have invA : ∀ k < f, coeff k (uS C.left)⁻¹ = coeff k (uS hA)⁻¹ := by
    intro k hk
    simpa only [ite_eq_right (not_le.mpr hk), sub_zero] using stripA k (by omega)
  have invB : ∀ k < f, coeff k (uS C.right)⁻¹ = coeff k (uS hB)⁻¹ := by
    intro k hk
    simpa only [ite_eq_right (not_le.mpr hk), sub_zero] using stripB k (by omega)
  have aF : coeff f (uS C.left)⁻¹ = coeff f (uS hA)⁻¹ - α := by
    have e := stripA f (by omega)
    have one : coeff 0 (uS hA)⁻¹ = 1 := by
      rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one]
    simpa only [le_refl, ite_true, Nat.sub_self, one, mul_one] using e
  have bF : coeff f (uS C.right)⁻¹ = coeff f (uS hB)⁻¹ - β := by
    have e := stripB f (by omega)
    have one : coeff 0 (uS hB)⁻¹ = 1 := by
      rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one]
    simpa only [le_refl, ite_true, Nat.sub_self, one, mul_one] using e
  have aNext := stripA (f + 1) le_rfl
  have bNext := stripB (f + 1) le_rfl
  simp only [Nat.le_succ, ite_true, Nat.add_sub_cancel_left] at aNext bNext
  obtain ⟨_, _, _, _, initialP, initialZ⟩ :=
    final_grade_three_cap_tail_cuts C (by omega) sD early top
  obtain ⟨cutP, cutZ⟩ := (show IsCut P (f - 1) ∧ IsCut Zs (f - 1) from
    ⟨(final_neutral_grade_three_cap_cuts K.span_left left realL fp aligned).2,
      (final_neutral_grade_three_cap_cuts Z.span_right ψlegal ψreal ψpitch ψalign).2⟩)
  have P0 : IsCut P 0 := by
    refine ⟨by rw [K.span_left]; omega, ?_⟩
    simp [heightB, wordHeight, wordY_zero, wordX_zero]
  have Z0 : IsCut Zs 0 := by
    refine ⟨by rw [Z.span_right]; omega, ?_⟩
    simp [heightB, wordHeight, wordY_zero, wordX_zero]
  have tape := final_neutral_grade_three_actual_tape_agree C f3 (by omega) (by omega) sD
    P0 Z0 cutP cutZ below early top
  have PM : (gapMask C.left (s := 1) (n := f - 2) (by decide) (by simpa using P0)
      (by rwa [show 1 + (f - 2) = f - 1 by omega])).inverse = M.inverse := by
    apply inverse_congr
    · change gapS P 1 (f - 2) = M.S
      rw [MS]
      -- Private phases agree before the pitch.
      ext k
      have kf : 1 + k.val < f := by have := k.isLt; omega
      let χA : Chart := ⟨R, χ.ω⟩
      have legalA : χA.IsProperLegal := ⟨hR.1, (show 2 ≤ span R by rw [hR.2.1]; omega).trans
        Finset.card_image_le, left.2.2.1, left.2.2.2⟩
      have hreal : χA.IsChartOf A := ⟨0, SkewGluing.translate_zero.symm⟩
      have q := word_eq_of_lt_period left.2.2.2 left.1 hR.1 realL hreal fp kf
        (by rw [K.span_left]; omega) (by rw [spA]; have := Nat.mul_le_mul_right f L3; omega) .Y
      change wordY P (1 + k.val) = wordY A (1 + k.val) at q
      have kp : 1 + k.val < span P + 1 := by rw [K.span_left]; omega
      have ka : 1 + k.val < span (χ.ω.compose R) + 1 := by
        change 1 + k.val < span A + 1
        rw [spA]
        have := Nat.mul_le_mul_right f L3
        omega
      dsimp only [A] at q
      simp only [gapS, boundaryY, mem_filter, mem_univ, mem_range, true_and, kp, ka, q]
    · change gapP P 1 (f - 2) = M.P
      rw [MP]
      ext k
      have kf : 1 + k.val < f := by have := k.isLt; omega
      let χA : Chart := ⟨R, χ.ω⟩
      have hreal : χA.IsChartOf A := ⟨0, SkewGluing.translate_zero.symm⟩
      have q := word_eq_of_lt_period left.2.2.2 left.1 hR.1 realL hreal fp kf
        (by rw [K.span_left]; omega) (by rw [spA]; have := Nat.mul_le_mul_right f L3; omega) .X
      change wordX P (1 + k.val) = wordX A (1 + k.val) at q
      have kp : 1 + k.val < span P + 1 := by rw [K.span_left]; omega
      have ka : 1 + k.val < span (χ.ω.compose R) + 1 := by
        change 1 + k.val < span A + 1
        rw [spA]
        have := Nat.mul_le_mul_right f L3
        omega
      dsimp only [A] at q
      simp only [gapP, boundaryX, mem_filter, mem_univ, mem_range, true_and, kp, ka, q]
  have ZM : (gapMask C.right (s := 1) (n := f - 2) (by decide)
      (by simpa using Z0) (by rwa [show 1 + (f - 2) = f - 1 by omega])).inverse = M'.inverse := by
    apply inverse_congr
    · change gapS Zs 1 (f - 2) = M'.S
      rw [MS']
      ext k
      have kf : 1 + k.val < f := by have := k.isLt; omega
      let χB : Chart := ⟨rotate R, ψ.ω⟩
      have hreal : χB.IsChartOf B := ⟨0, SkewGluing.translate_zero.symm⟩
      have q := word_eq_of_lt_period ψlegal.2.2.2 ψlegal.1 hR'.1 ψreal hreal ψpitch kf
        (by rw [Z.span_right]; omega) (by rw [spB]; have := Nat.mul_le_mul_right f L3; omega) .Y
      change wordY Zs (1 + k.val) = wordY B (1 + k.val) at q
      have kp : 1 + k.val < span Zs + 1 := by rw [Z.span_right]; omega
      have ka : 1 + k.val < span (χ'.ω.rotate.compose (rotate R)) + 1 := by
        change 1 + k.val < span B + 1
        rw [spB]
        have := Nat.mul_le_mul_right f L3
        omega
      dsimp only [B, ψ] at q
      simp only [gapS, boundaryY, mem_filter, mem_univ, mem_range, true_and, kp, ka, q]
    · change gapP Zs 1 (f - 2) = M'.P
      rw [MP']
      ext k
      have kf : 1 + k.val < f := by have := k.isLt; omega
      let χB : Chart := ⟨rotate R, ψ.ω⟩
      have hreal : χB.IsChartOf B := ⟨0, SkewGluing.translate_zero.symm⟩
      have q := word_eq_of_lt_period ψlegal.2.2.2 ψlegal.1 hR'.1 ψreal hreal ψpitch kf
        (by rw [Z.span_right]; omega) (by rw [spB]; have := Nat.mul_le_mul_right f L3; omega) .X
      change wordX Zs (1 + k.val) = wordX B (1 + k.val) at q
      have kp : 1 + k.val < span Zs + 1 := by rw [Z.span_right]; omega
      have ka : 1 + k.val < span (χ'.ω.rotate.compose (rotate R)) + 1 := by
        change 1 + k.val < span B + 1
        rw [spB]
        have := Nat.mul_le_mul_right f L3
        omega
      dsimp only [B, ψ] at q
      simp only [gapP, boundaryX, mem_filter, mem_univ, mem_range, true_and, kp, ka, q]
  have tapes : gradeThreeTailVector M (uS hB) 0 = gradeThreeTailVector M' (uS hA) 0 := by
    unfold gradeThreeTailVector at tape ⊢
    rw [PM, ZM, invA 1 (by omega), invB 1 (by omega)] at tape
    exact tape
  have response := final_neutral_grade_three_paired_debt_cancel f3 M M'
    invA aF invB bF bNext invB bF invA aF aNext (add_comm α β) tapes
  have par : ent h.turn.xM (D + 1) (N - D + 2) =
      ent H.xM (f + 1) (L * f - f + 2) := by
    have leftRead : ent h.turn.xM (D + 1) (N - D + 2) =
        kernelEntry h.turn.right h.turn.span_right (D + 1) (D - 2) -
          kernelEntry h.left h.span_left (D + 1) (D - 2) := by
      unfold kernelEntry Coequal.xM
      rw [show N - (D - 2) = N - D + 2 by omega,
        ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
        ent_of_lt _ (by omega) (by omega), Matrix.sub_apply]
    have rightRead : ent H.xM (f + 1) (L * f - f + 2) =
        kernelEntry hB spB (f + 1) (f - 2) - kernelEntry hA spA (f + 1) (f - 2) := by
      have room : 3 * f ≤ L * f := Nat.mul_le_mul_right f L3
      unfold kernelEntry Coequal.xM
      rw [show L * f - (f - 2) = L * f - f + 2 by omega,
        ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
        ent_of_lt _ (by omega) (by omega), Matrix.sub_apply]
    rw [leftRead, rightRead]
    have g : kernelEntry h.turn.right h.turn.span_right (D + 1) (D - 2) =
        gradeThreeFiniteResponse M' M' (uS C.right) (uS C.left) := by
      rw [hp'] at loadG
      exact loadG
    rw [g, loadF]
    rw [← kernel_change_span hB rfl spB, ← kernel_change_span hA rfl spA]
    exact response.trans (congrArg₂ (· - ·) readB'.symm readA'.symm)
  have lagCap := (final_cap_input_lag_of_quotient K.left K.right K.span_left K.span_right
    (by omega : 0 < s) sD early top).1
  have invToUnit {U V : PowerSeries HField} (u0 : constantCoeff U ≠ 0)
      (v0 : constantCoeff V ≠ 0) (iv : Agree 3 U⁻¹ V⁻¹) : Agree 3 U V := by
    have m := Agree.mul iv (fun _ _ => rfl : Agree 3 (U * V) (U * V))
    have e1 : U⁻¹ * (U * V) = V := by rw [← mul_assoc, PowerSeries.inv_mul_cancel _ u0, one_mul]
    have e2 : V⁻¹ * (U * V) = U := by
      rw [mul_comm U V, ← mul_assoc, PowerSeries.inv_mul_cancel _ v0, one_mul]
    rw [e1, e2] at m
    exact fun k hk => (m k hk).symm
  have unit3 : Agree 3 (wS Z.left) (wS H.left) := by
    have U : Agree 3 (uS C.left) (uS hA) := by
      have iv : Agree 3 (uS C.left)⁻¹ (uS hA)⁻¹ := fun k hk => invA k (by omega)
      exact invToUnit (constantCoeff_uS _) (constantCoeff_uS _) iv
    have V : Agree 3 (uS (isConnectedSkew_rotate C.left)) (uS (isConnectedSkew_rotate hA)) := by
      have rt := lagCap.rotate K.left K.right K.schur
      have eq : uA (isConnectedSkew_rotate (isConnectedSkew_rotate C.right)) = uA C.right :=
        equal_input_of_eq _ _ rotate_rotate
      have prior : Agree 3 (uS (isConnectedSkew_rotate C.left)) (uS C.right) := by
        intro k hk
        rw [SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS, ← eq]
        exact (rt.agree k (by omega)).symm
      have inv : Agree 3 (uS C.right)⁻¹ (uS hB)⁻¹ := fun k hk => invB k (by omega)
      have a : Agree 3 (uS C.right) (uS hB) :=
        invToUnit (constantCoeff_uS _) (constantCoeff_uS _) inv
      have b : uS hB = uS (isConnectedSkew_rotate hA) := Aunit.symm
      rw [b] at a
      exact fun k hk => (prior k hk).trans (a k hk)
    exact Agree.mul U V
  have lowCap : ∀ b, f + 1 + b < D → ent Z.xM (f + 1) b = 0 := by
    intro b hb
    have one : ∀ k < 1, coeff k (wS C.left) = coeff k (wS h.left) := by
      intro k hk
      rw [show k = 0 by omega, coeff_wS, coeff_wS]
      simp [pairedW, uA_zero]
    rw [show b = D - (D - b) by omega,
      final_large_lag_opposite_entry C (s := 1) (by omega) (Nat.sub_le _ _) (by omega) below one]
    exact below _ _ (by omega)
  have log : logRow Z.left Z.right (f + 1) = logRow H.left H.right (f + 1) := by
    have l := final_neutral_grade_three_log_reference C.left left realL fp f3 roomA phase hR
    have r := final_neutral_grade_three_log_reference C.right ψlegal ψreal ψpitch f3 roomB phase' hR'
    unfold logRow
    rw [l, r]
  have rawRef := final_neutral_grade_three_raw_reference Z H (I := f + 1) (by omega)
    (by omega) (by have := Nat.mul_le_mul_right f roomA.le; omega) log unit3 lowCap
  rw [show D - (f + 1) + 3 = D - f + 2 by omega,
    show L * f - (f + 1) + 3 = L * f - f + 2 by
      have := Nat.mul_le_mul_right f roomA.le; omega] at rawRef
  -- The compensator belongs to the attached cap data, not a reselected cap.
  obtain ⟨_, _, _, _, _, _, amplitude⟩ := cap_input C
  have rawLast : ∀ b < N - (D + 0), ent h.xM D b = 0 := by
    obtain ⟨_, last⟩ := small_regular_pivot h (D := D) (p := p) (by omega) (by omega)
      (by omega) low C.lag φ0 φ1 strict
    have rect := LagMarker.rect_of_subst h (m := D) (r := D) (by omega) le_rfl le_rfl
      (by omega) low φ0 φ1 (fun i _ hi hiD _ _ => by omega) last
    intro b hb
    exact rect.1 D le_rfl b (by simpa using hb)
  have unitCap := final_large_lag_units C sD.le (amplitude rawLast).1 early
  have ref := final_large_lag_opposite_entry C (i := f + 1) (v := f - 2)
    (by omega) (by omega) (by omega) below unitCap
  rw [show D - (f - 2) = D - f + 2 by omega, show N - (f - 2) = N - f + 2 by omega] at ref
  exact par.trans (rawRef.symm.trans ref)

end SkewExistenceAyb.CyclicPass
