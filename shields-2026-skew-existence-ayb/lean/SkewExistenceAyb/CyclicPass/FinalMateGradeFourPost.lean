/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateGradeThreeNeutral
import SkewRestorationClock.Grid.Gridded

/-! The aligned first postclosing entry at grade four. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Grids
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Clocks.StripRows SkewExistenceAyb.Forces SkewExistenceAyb.ForceInputs
  SkewExistenceAyb.Shifted SkewExistenceAyb.History
open PowerSeries (coeff constantCoeff coeff_zero_eq_constantCoeff_apply)

/-- The preceding solve on a cut block, for the genuine incoming column
at distance `p` before its end. Grade four has `p = 3`, hence three
incoming inverse columns with weights `1`, `V⁻¹[1]`, `V⁻¹[2]`. -/
noncomputable def postCutTape {w : ℕ} (M : WeakMask w) (V : PowerSeries HField) (p : ℕ) :
    Fin (w + 1) → HField :=
  M.inverse *ᵥ fun i => if w + 1 - p ≤ i.val then coeff (i.val - (w + 1 - p)) V⁻¹ else 0

/-- The strict preopening tape and the first row of the actual post
inverse. The scalar between the two cut pieces is accounted for separately. -/
noncomputable def postCutResponse {w m : ℕ} (M : WeakMask w) (B : WeakMask m)
    (U V : PowerSeries HField) (p : ℕ) : HField :=
  let τ := postCutTape M V p
  let load : Fin (m + 1) → HField := fun k =>
    coeff (k.val + p + 1) V⁻¹ - ∑ j : Fin (w + 1), coeff (k.val + (w + 2 - j.val)) hS * τ j
  0 - (∑ j : Fin (w + 1), coeff (w + 2 - j.val) U⁻¹ * τ j) - (B.inverse *ᵥ load) 0

private theorem post_coeff_one {A : Diagram} (hA : IsConnectedSkew A) :
    coeff 1 (uS hA)⁻¹ = -uA hA 1 := by
  have inv0 : constantCoeff (uS hA)⁻¹ = 1 := by rw [PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one]
  have e := congrArg (coeff 1) (PowerSeries.inv_mul_cancel (uS hA) (constantCoeff_uS hA))
  rw [PowerSeries.coeff_one_mul, inv0, constantCoeff_uS_one, mul_one,
    SkewExistenceAyb.coeff_uS, PowerSeries.coeff_one, ite_eq_right one_ne_zero] at e
  linear_combination e

private theorem post_zero_row {m : ℕ} (U : PowerSeries HField) (hU : coeff 0 U = 1)
    (v : Fin (m + 1) → HField) : (toep m U *ᵥ v) 0 = v 0 := by
  change (∑ j : Fin (m + 1), toep m U 0 j * v j) = _
  rw [sum_eq_single 0]
  · rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self, hU, one_mul]
  · intro j _ ne
    rw [toep, of_apply, ite_eq_right (fun h => ne (le_antisymm h (Fin.zero_le _))), zero_mul]
  · simp

private theorem post_test_read {m : ℕ} (B : WeakMask m) (g : Fin (m + 1) → HField)
    (q : Fin (m + 1)) (hq : q ∈ B.P) : (heatSquare m *ᵥ (B.inverse *ᵥ g)) q = g q := by
  rw [mulVec_mulVec]
  change (∑ i, (heatSquare m * B.inverse) q i * g i) = g q
  rw [sum_eq_single q]
  · rw [B.isPaddedInverse.right q hq q hq, ite_eq_left rfl, one_mul]
  · intro j _ jn
    by_cases h : j ∈ B.P
    · rw [B.isPaddedInverse.right q hq j h, ite_eq_right jn.symm, zero_mul]
    · have off : (heatSquare m * B.inverse) q j = 0 := by
        rw [mul_apply]
        exact sum_eq_zero fun k _ => by
          have z : B.inverse k j = 0 := by by_contra hn; exact h (B.isPaddedInverse.support _ _ hn).2
          rw [z, mul_zero]
      rw [off, zero_mul]
  · simp

/-- The actual first postclosing entry, at arbitrary fitted depth `p`
in the preceding block. The degree-four use has `p=3`. The scalar
cancellation uses a genuinely matching initial post interval; it does
not discard its coefficient or any of the earlier column. -/
theorem final_grade_four_cut_response {A : Diagram} {N e a w m p : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (a0 : 0 < a)
    (ends : a + w + 1 = e) (pn : p ≤ w + 1)
    (before : IsCut A (a - 1)) (last : IsCut A (a + w))
    (center : IsCut A e) (stop : IsCut A (e + 1 + m)) (fit : e + 1 + m < N)
    (sameS : gapS A (e + 1) m = gapS A 1 m) (sameP : gapP A (e + 1) m = gapP A 1 m) :
    kernelEntry hA hN (e + 1) (e - p) =
      postCutResponse (gapMask hA a0 before last)
        (gapMask hA (show 0 < e + 1 by omega) (by simpa using center) stop)
        (uS hA) (rightUnit hA) p := by
  let M := gapMask hA a0 before last
  let B := gapMask hA (show 0 < e + 1 by omega) (by simpa using center) stop
  let y := e - p
  let τ := postCutTape M (rightUnit hA) p
  let z (q : ℕ) : HField := if h : q < N + 1 then colSol hA hN y ⟨q, h⟩ else 0
  have read (k : Fin (N + 1)) : z k.val = colSol hA hN y k := by
    dsimp only [z]
    rw [dite_eq_left k.isLt]
  have zf : colSol hA hN y = fun k : Fin (N + 1) => z k.val := funext fun k => (read k).symm
  have zr (i : Fin (w + 1)) : z (a + i.val) = τ i := by
    have ifit := i.isLt
    have z' := colSol_block hA hN a0 before last (by omega : a + w < N) pn i
    rw [show z (a + i.val) = colSol hA hN y ⟨a + i.val, by omega⟩ from read ⟨a + i.val, by omega⟩,
      show y = a + w + 1 - p by dsimp [y]; omega, z']
    unfold τ postCutTape
    simp only [M, PowerSeries.coeff_mul_X_pow']
  have past (g : ℕ → HField) :
      (∑ r ∈ Icc 1 (e + 1), g r * z (e + 1 - r)) =
        g 1 * z e + ∑ j : Fin (w + 1), g (w + 2 - j.val) * τ j := by
    have split : Icc 1 (e + 1) = insert 1 (Icc 2 (e + 1)) := by
      ext r
      simp only [mem_Icc, mem_insert]
      omega
    rw [split, sum_insert (by simp), Nat.add_sub_cancel, add_right_inj]
    symm
    refine sum_of_injOn (fun j : Fin (w + 1) => w + 2 - j.val) (fun i _ j _ h => ?_)
      (fun j _ => ?_) (fun r hr no => ?_) (fun j _ => ?_)
    · have := i.isLt
      have := j.isLt
      change w + 2 - i.val = w + 2 - j.val at h
      exact Fin.ext (by omega)
    · have := j.isLt
      exact mem_Icc.mpr (show 2 ≤ w + 2 - j.val ∧ w + 2 - j.val ≤ e + 1 by omega)
    · have hr' := mem_Icc.mp hr
      have rw' : w + 2 < r := by
        by_contra h
        exact no ⟨⟨w + 2 - r, by omega⟩, mem_univ _, by change w + 2 - (w + 2 - r) = r; omega⟩
      have lo : e + 1 - r ≤ a - 1 := by omega
      have u := colSol_eq_zero_of_cut hA hN before (show a - 1 < y by dsimp [y]; omega)
        ⟨e + 1 - r, by omega⟩ lo
      rw [show z (e + 1 - r) = _ from read ⟨e + 1 - r, by omega⟩, u, mul_zero]
    · have := j.isLt
      rw [show e + 1 - (w + 2 - j.val) = a + j.val by omega, zr]
  let load : Fin (m + 1) → HField := fun k => coeff (k.val + p + 1) (rightUnit hA)⁻¹ -
    ∑ j : Fin (w + 1), coeff (k.val + (w + 2 - j.val)) hS * τ j
  let g := load - z e • gradeThreeScalarHeat m
  let x : Fin (m + 1) → HField := fun k => z (e + 1 + k.val)
  have solves : x = B.inverse *ᵥ g := by
    apply sub_eq_zero.mp
    apply eq_zero_of_paddedInverse B.isPaddedInverse
    · intro k hk
      have kl := k.isLt
      have xs : x k = 0 := by
        change z (e + 1 + k.val) = 0
        rw [show z (e + 1 + k.val) = _ from read ⟨e + 1 + k.val, by omega⟩]
        exact colSol_support hA hN y _ fun h => hk (mem_filter.mpr ⟨mem_univ _, h⟩)
      have gs : (B.inverse *ᵥ g) k = 0 := by
        change (∑ j, B.inverse k j * g j) = 0
        exact sum_eq_zero fun j _ => by
          have v : B.inverse k j = 0 := by by_contra hv; exact hk (B.isPaddedInverse.support _ _ hv).1
          rw [v, zero_mul]
      rw [Pi.sub_apply, xs, gs, sub_zero]
    · intro k hk
      have kl := k.isLt
      have test := colSol_test hA hN y ⟨e + 1 + k.val, by omega⟩
        (mem_filter.mp hk).2 (by change e + 1 + k.val ≠ N; omega)
      rw [zf, toep_split _ _ fit.le k, ← heatSquare_eq_toep, past] at test
      have d : coeff (e + 1 + k.val) ((rightUnit hA)⁻¹ * PowerSeries.X ^ y) =
          coeff (k.val + p + 1) (rightUnit hA)⁻¹ := by
        rw [show e + 1 + k.val = k.val + p + 1 + y by dsimp [y]; omega, PowerSeries.coeff_mul_X_pow]
      rw [d] at test
      rw [mulVec_sub, Pi.sub_apply, post_test_read B g k hk]
      change _ - (coeff (k.val + p + 1) (rightUnit hA)⁻¹ - _ - z e * coeff (k.val + 1) hS) = 0
      linear_combination test
  have heat := final_grade_three_scalar_heat B hA (show m + 1 < span A by omega)
    (fun k hk => by change k ∈ gapS A (e + 1) m; rw [sameS]; exact mem_filter.mpr ⟨mem_univ _, by simpa [Nat.add_comm 1] using hk⟩)
    (fun k hk => by change k ∈ gapP A (e + 1) m at hk; rw [sameP] at hk; simpa [Nat.add_comm 1] using (mem_filter.mp hk).2)
  have coeff0 : coeff 0 (uS hA)⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one]
  rw [kernelEntry_eq hA hN (by omega) (by omega), zf]
  have split := toep_split ((uS hA)⁻¹) z (s := e + 1) fit.le (0 : Fin (m + 1))
  simp only [Fin.val_zero, zero_add, add_zero] at split
  rw [split, past, post_zero_row _ coeff0 x, solves]
  unfold g
  rw [mulVec_sub, Pi.sub_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, heat, post_coeff_one]
  unfold postCutResponse
  change -(_ + _) = 0 - _ - (B.inverse *ᵥ load) 0
  ring

/-- A tape at fitted depth `p` has no inverse-unit coefficient of order
`p` or higher. In particular the degree-four tape needs precisely the
three slots of orders zero, one and two. -/
theorem postCutTape_congr {w p : ℕ} (M : WeakMask w) {V V' : PowerSeries HField}
    (pn : p ≤ w + 1) (agree : ∀ k < p, coeff k V⁻¹ = coeff k V'⁻¹) :
    postCutTape M V p = postCutTape M V' p := by
  unfold postCutTape
  congr 1
  funext k
  have kb := k.isLt
  by_cases h : w + 1 - p ≤ k.val
  · rw [ite_eq_left h, ite_eq_left h, agree _ (by omega)]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The exact degree-four endpoint debts. The left endpoint is at `f`,
while the three right endpoints are at `f`, `f+1`, `f+2`. The latter
are the same three-column tape as the left debt, not only its first
two columns. -/
theorem final_grade_four_full_cell_debts {f : ℕ} (f4 : 4 < f) (M : WeakMask (f - 2))
    {U U₀ V V₀ : PowerSeries HField} {α β : HField}
    (left : ∀ k ≤ f, coeff k U⁻¹ =
      coeff k U₀⁻¹ - if f ≤ k then α * coeff (k - f) U₀⁻¹ else 0)
    (u0 : coeff 0 U₀⁻¹ = 1)
    (right : ∀ k ≤ f + 2, coeff k V⁻¹ =
      coeff k V₀⁻¹ - if f ≤ k then β * coeff (k - f) V₀⁻¹ else 0) :
    postCutResponse M M U V 3 - postCutResponse M M U₀ V₀ 3 =
      (α + β) * postCutTape M V₀ 3 0 := by
  let w := f - 2
  let τ := postCutTape M V₀ 3
  have tail : postCutTape M V 3 = τ := by
    apply postCutTape_congr M (by omega)
    intro k hk
    rw [right k (by omega), ite_eq_right (by omega), sub_zero]
  let past (W : PowerSeries HField) := ∑ j : Fin (w + 1), coeff (w + 2 - j.val) W⁻¹ * τ j
  let load (W : PowerSeries HField) : Fin (w + 1) → HField := fun k =>
    coeff (k.val + 3 + 1) W⁻¹ - ∑ j : Fin (w + 1), coeff (k.val + (w + 2 - j.val)) hS * τ j
  let tv : Fin (w + 1) → HField := fun k =>
    if w + 1 - 3 ≤ k.val then coeff (k.val - (w + 1 - 3)) V₀⁻¹ else 0
  have pastEq : past U - past U₀ = -α * τ 0 := by
    unfold past
    rw [← sum_sub_distrib, sum_eq_single 0]
    · rw [Fin.val_zero, Nat.sub_zero, show w + 2 = f by dsimp [w]; omega,
        left f le_rfl, ite_eq_left le_rfl, Nat.sub_self, u0, mul_one]
      ring
    · intro k _ k0
      have kp : 0 < k.val := Nat.pos_of_ne_zero fun e => k0 (Fin.ext e)
      rw [left _ (by dsimp [w]; omega), ite_eq_right (by dsimp [w]; omega), sub_zero, sub_self]
    · simp
  have loadEq : load V - load V₀ = (-β) • tv := by
    funext k
    have kl := k.isLt
    dsimp only [load, tv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [right _ (by dsimp [w] at *; omega)]
    by_cases lo : f ≤ k.val + 3 + 1
    · have yes : w + 1 - 3 ≤ k.val := by dsimp [w] at *; omega
      rw [ite_eq_left lo, ite_eq_left yes,
        show k.val + 3 + 1 - f = k.val - (w + 1 - 3) by dsimp [w] at *; omega]
      ring
    · rw [ite_eq_right lo, ite_eq_right (show ¬w + 1 - 3 ≤ k.val by dsimp [w] at *; omega)]
      ring
  have aft : (M.inverse *ᵥ load V) 0 - (M.inverse *ᵥ load V₀) 0 = -β * τ 0 := by
    rw [← Pi.sub_apply, ← mulVec_sub, loadEq, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  unfold postCutResponse
  dsimp only
  rw [tail]
  change 0 - past U - (M.inverse *ᵥ load V) 0 -
    (0 - past U₀ - (M.inverse *ᵥ load V₀) 0) = _
  linear_combination -pastEq - aft

/-- Opposed responses charge the same sum of coarse factors. Therefore the
only tape comparison required at the endpoint is the actual first entry
of the three-column tape. -/
theorem final_grade_four_paired_debt_cancel {f : ℕ} (f4 : 4 < f)
    (M M' : WeakMask (f - 2)) {U U₀ V V₀ : PowerSeries HField} {α β : HField}
    (u0 : coeff 0 U₀⁻¹ = 1) (v0 : coeff 0 V₀⁻¹ = 1)
    (left : ∀ k ≤ f + 2, coeff k U⁻¹ =
      coeff k U₀⁻¹ - if f ≤ k then α * coeff (k - f) U₀⁻¹ else 0)
    (right : ∀ k ≤ f + 2, coeff k V⁻¹ =
      coeff k V₀⁻¹ - if f ≤ k then β * coeff (k - f) V₀⁻¹ else 0)
    (tapes : postCutTape M V₀ 3 0 = postCutTape M' U₀ 3 0) :
    postCutResponse M' M' V U 3 - postCutResponse M M U V 3 =
      postCutResponse M' M' V₀ U₀ 3 - postCutResponse M M U₀ V₀ 3 := by
  have p := final_grade_four_full_cell_debts f4 M (fun k hk => left k (by omega)) u0 right
  have q := final_grade_four_full_cell_debts f4 M' (fun k hk => right k (by omega)) v0 left
  rw [tapes, add_comm α β] at p
  linear_combination q - p

private theorem inverse_grid_endpoint {U U₀ l : PowerSeries HField} {f : ℕ}
    (f4 : 4 < f) (hU : constantCoeff U ≠ 0) (h₀ : constantCoeff U₀ ≠ 0)
    (l0 : coeff 0 l = 1) (strip : Agree (f + 2) U (U₀ * gridExpand f l)) :
    ∀ k ≤ f + 2, coeff k U⁻¹ =
      coeff k U₀⁻¹ - if f ≤ k then coeff 1 l * coeff (k - f) U₀⁻¹ else 0 := by
  have f0 : f ≠ 0 := by omega
  have l00 : constantCoeff l = 1 := by rwa [← coeff_zero_eq_constantCoeff_apply]
  have g0 : constantCoeff (PowerSeries.expand f f0 l) ≠ 0 := by
    rw [PowerSeries.constantCoeff_expand, l00]
    exact one_ne_zero
  have il0 : coeff 0 l⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, l00, inv_one]
  have il1 : coeff 1 l⁻¹ = -coeff 1 l := by
    have e := congrArg (coeff 1) (PowerSeries.inv_mul_cancel l (l00 ▸ one_ne_zero))
    rw [PowerSeries.coeff_one_mul, l00, ← coeff_zero_eq_constantCoeff_apply l⁻¹, il0,
      mul_one, PowerSeries.coeff_one, ite_eq_right one_ne_zero] at e
    linear_combination e
  rw [gridExpand_eq_expand f0] at strip
  have inverse := strip.inv hU (by rw [map_mul]; exact mul_ne_zero h₀ g0)
  have prod : (U₀ * PowerSeries.expand f f0 l)⁻¹ = U₀⁻¹ * PowerSeries.expand f f0 l⁻¹ := by
    symm
    apply (PowerSeries.eq_inv_iff_mul_eq_one (show constantCoeff (U₀ * PowerSeries.expand f f0 l) ≠ 0
      by rw [map_mul]; exact mul_ne_zero h₀ g0)).mpr
    rw [SkewRestorationClock.Grid.expand_inv f0 l (l00 ▸ one_ne_zero), mul_mul_mul_comm,
      PowerSeries.inv_mul_cancel _ h₀, PowerSeries.inv_mul_cancel _ g0, one_mul]
  rw [prod] at inverse
  let d : PowerSeries HField := PowerSeries.C (coeff 1 l) * PowerSeries.X ^ f
  have grid : Agree (f + 2) (PowerSeries.expand f f0 l⁻¹) (1 - d) := by
    intro k hk
    rw [map_sub, PowerSeries.coeff_one, show d = _ from rfl, PowerSeries.coeff_C_mul_X_pow]
    by_cases k0 : k = 0
    · subst k
      have e := PowerSeries.coeff_expand_mul f f0 l⁻¹ 0
      rw [mul_zero, il0] at e
      simpa [show (0 : ℕ) ≠ f by omega] using e
    by_cases kf : k = f
    · subst k
      have e := PowerSeries.coeff_expand_mul f f0 l⁻¹ 1
      rw [mul_one, il1] at e
      simpa [f0] using e
    have nd : ¬ f ∣ k := by
      rintro ⟨j, eq⟩
      have j2 : j < 2 := by
        by_contra no
        have le := Nat.mul_le_mul_left f (show 2 ≤ j by omega)
        rw [← eq] at le
        omega
      interval_cases j <;> simp_all
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ nd, ite_eq_right k0, ite_eq_right kf, sub_zero]
  have un := Agree.mul (fun _ _ => rfl : Agree (f + 2) U₀⁻¹ U₀⁻¹) grid
  intro k hk
  rw [inverse _ hk, un _ hk, mul_sub, mul_one, map_sub]
  congr 1
  have e : U₀⁻¹ * d = PowerSeries.C (coeff 1 l) * U₀⁻¹ * PowerSeries.X ^ f := by
    unfold d
    ring
  rw [e, PowerSeries.coeff_mul_X_pow']
  split_ifs
  · rw [PowerSeries.coeff_C_mul]
  · rfl

/-- The genuine row-outer strip computes the inverse unit through `f+2`.
No assumption about coefficients at the three endpoint slots is made. -/
theorem final_grade_four_strip_unit {A : Diagram} {χ : Chart} {f L : ℕ}
    (hA : IsConnectedSkew A) (chart : χ.IsProperLegal) (real : χ.IsChartOf A)
    (pitch : χ.period = f) (f4 : 4 < f) (room : span χ.D < L)
    {s t : ℕ} (phases : χ.ω.HasPhases s t) {R : Diagram} (hR : RowWords R L) :
    ∃ η : HField, ∀ k ≤ f + 2, coeff k (uS hA)⁻¹ =
      coeff k (uS (chart.2.2.2.isConnectedSkew_compose hR.1))⁻¹ -
        if f ≤ k then η * coeff (k - f) (uS (chart.2.2.2.isConnectedSkew_compose hR.1))⁻¹ else 0 := by
  let legal := chart.2.2.2
  have hR₀ := legal.isConnectedSkew_compose hR.1
  have hC := legal.isConnectedSkew_compose chart.1
  obtain ⟨sp, J2, f2, _⟩ := chart_numbers chart real pitch
  obtain ⟨l, strip⟩ := exists_outerStrip legal pitch f2 phases hR chart.1 rfl room
  have Jf : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have Rf : 2 * f ≤ L * f := Nat.mul_le_mul_right f (by omega)
  have RS : span (χ.ω.compose R) = L * f + χ.ω.width := by
    rw [span_compose_nat legal pitch hR.1, hR.2.1]
  have CS : span (χ.ω.compose χ.D) = span χ.D * f + χ.ω.width :=
    span_compose_nat legal pitch chart.1
  have eq : uA hA = uA hC :=
    (uA_congr hC hA ((span_compose_nat legal pitch chart.1).trans sp.symm)
      (fun _ hk => words_of_isTranslate hC real hk)).symm
  have ag : Agree (f + 2) (uS hA) (uS hR₀ * gridExpand f l) := by
    intro k hk
    have E : Agree k (diagU (χ.ω.compose R)) (uS hR₀) := fun j hj =>
      (Clocks.StripRows.coeff_uS hR₀ (by omega)).symm
    have step := E.mul (fun _ _ => rfl : Agree k (gridExpand f l) (gridExpand f l))
    have read : coeff k (uS hA) = coeff k (uS hC) := by
      rw [SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS, eq]
    exact read.trans ((Clocks.StripRows.coeff_uS _ (by omega)).trans
      ((strip.agree k (by omega)).trans (step k le_rfl)))
  exact ⟨coeff 1 l, inverse_grid_endpoint f4 (constantCoeff_uS _) (constantCoeff_uS _) strip.l0 ag⟩

private theorem tape_first_at_four {A : Diagram} {N f : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (f4 : 4 < f) (fit : f < N)
    (cut0 : IsCut A 0) (last : IsCut A (f - 1)) :
    postCutTape (gapMask hA (s := 1) (n := f - 2) (by decide)
      (by simpa using cut0) (by rwa [show 1 + (f - 2) = f - 1 by omega]))
      (rightUnit hA) 3 0 = -kernelEntry hA hN 1 (f - 3) := by
  have z := colSol_block hA hN (t := 1) (n := f - 2) (p := 3)
    (by decide) (by simpa using cut0) (by rwa [show 1 + (f - 2) = f - 1 by omega])
    (by omega) (by omega) 0
  simp only [Fin.val_zero, add_zero, show 1 + (f - 2) + 1 - 3 = f - 3 by omega] at z
  have t : postCutTape (gapMask hA (s := 1) (n := f - 2) (by decide)
      (by simpa using cut0) (by rwa [show 1 + (f - 2) = f - 1 by omega]))
      (rightUnit hA) 3 0 = colSol hA hN (f - 3) ⟨1, by omega⟩ := by
    simpa only [PowerSeries.coeff_mul_X_pow', postCutTape] using z.symm
  rw [t, kernelEntry_eq hA hN (by omega) (by omega), neg_neg]
  symm
  change (∑ j : Fin (N + 1), toep N (uS hA)⁻¹ ⟨1, by omega⟩ j * colSol hA hN (f - 3) j) = _
  rw [sum_eq_single ⟨1, by omega⟩]
  · rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one, one_mul]
  · intro j _ ne
    by_cases j0 : j.val = 0
    · rw [colSol_eq_zero_of_cut hA hN cut0 (by omega) j j0.le, mul_zero]
    · have high : (⟨1, by omega⟩ : Fin (N + 1)) < j := by
        have j1 : j.val ≠ 1 := fun h => ne (Fin.ext h)
        change 1 < j.val
        omega
      rw [toep, of_apply, ite_eq_right (not_le.mpr high), zero_mul]
  · simp

/-- The new third column in the tape does not cost a new cross-horizon
equation. Its first entry is the true initial private read at `(1,f-3)`,
strictly above the lower zero of the attached opposite cap. -/
theorem final_grade_four_actual_tape_agree {F G P Zs : Diagram} {N D s f : ℕ}
    (C : CapData F G P Zs N D 0) (f4 : 4 < f) (fD : f < D) (s4 : 4 < s) (sD : s < D)
    (P0 : IsCut P 0) (Z0 : IsCut Zs 0) (Pc : IsCut P (f - 1)) (Zc : IsCut Zs (f - 1))
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (early : ∀ k, 0 < k → k < s →
      coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0) :
    postCutTape (gapMask C.left (s := 1) (n := f - 2) (by decide)
      (by simpa using P0) (by rwa [show 1 + (f - 2) = f - 1 by omega])) (uS C.right) 3 0 =
    postCutTape (gapMask C.right (s := 1) (n := f - 2) (by decide)
      (by simpa using Z0) (by rwa [show 1 + (f - 2) = f - 1 by omega])) (uS C.left) 3 0 := by
  let K : Coequal P (rotate Zs) D := (cap_input C).1
  let T : Coequal P Zs D := Induction.CapRead.capPair C
  obtain ⟨lag, _, _⟩ := final_cap_input_lag_of_quotient K.left K.right K.span_left K.span_right
    (by omega) sD early top
  have rt := lag.rotate K.left K.right K.schur
  have l : Agree 2 (uS C.right) (rightUnit C.left) := by
    rw [rightUnit, ← rotate_rotate_uS C.right]
    show Agree 2 (uS (isConnectedSkew_rotate (isConnectedSkew_rotate C.right))) (uS (isConnectedSkew_rotate C.left))
    intro k hk
    rw [SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
    exact rt.agree k (by omega)
  have r : Agree 2 (uS C.left) (rightUnit C.right) := by
    intro k hk
    rw [rightUnit, SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
    exact (lag.agree k (by omega)).symm
  have li := l.inv (constantCoeff_uS _) (constantCoeff_uS _)
  have ri := r.inv (constantCoeff_uS _) (constantCoeff_uS _)
  rw [postCutTape_congr _ (by omega) (fun k hk => li k (by omega)),
    postCutTape_congr _ (by omega) (fun k hk => ri k (by omega)),
    tape_first_at_four C.left T.span_left f4 fD P0 Pc,
    tape_first_at_four C.right T.span_right f4 fD Z0 Zc]
  have one : ∀ k < 1, coeff k (wS C.left) = coeff k (wS C.pair.left) := by
    intro k hk
    rw [show k = 0 by omega, coeff_wS, coeff_wS]
    simp [pairedW, uA_zero]
  have y := final_large_lag_opposite_entry C (s := 1) (i := 1) (v := f - 3)
    (by omega) (by omega) (by omega) below one
  have DN : D ≤ N := by have := C.room; omega
  rw [below 1 (N - (f - 3)) (by omega)] at y
  have eq : kernelEntry C.right T.span_right 1 (f - 3) -
      kernelEntry C.left T.span_left 1 (f - 3) = 0 := by
    unfold kernelEntry
    change ent T.xM 1 (D - (f - 3)) = 0 at y
    unfold Coequal.xM at y
    rw [ent_of_lt _ (by omega) (by omega), Matrix.sub_apply] at y
    rwa [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega)]
  exact congrArg Neg.neg (sub_eq_zero.mp eq).symm

private theorem cut_masks_of_words {A B : Diagram} {a b m : ℕ}
    (fa : a + m ≤ span A) (fb : b + m ≤ span B)
    (words : ∀ k ≤ m, wordX A (a + k) = wordX B (b + k) ∧ wordY A (a + k) = wordY B (b + k)) :
    gapS A a m = gapS B b m ∧ gapP A a m = gapP B b m := by
  constructor <;> ext k
  all_goals
    have km : k.val ≤ m := Nat.le_of_lt_succ k.isLt
    obtain ⟨x, y⟩ := words _ km
    simp [gapS, gapP, boundaryY, boundaryX, x, y,
      show a + k.val ≤ span A by omega, show b + k.val ≤ span B by omega]

private theorem new_cut_of_mask {A : Diagram} {a m : ℕ}
    (hA : IsConnectedSkew A) (a0 : 0 < a) (before : IsCut A (a - 1))
    (fit : a + m < span A) (B : WeakMask m)
    (ss : B.S = gapS A a m) (pp : B.P = gapP A a m) : IsCut A (a + m) := by
  have e := gap_excess hA a0 before (Fin.last m) (by simpa using fit.le)
  simp only [Fin.val_last, ← ss, ← pp, filter_true_of_mem fun k _ => Fin.le_last k,
    B.card_eq, sub_self] at e
  exact ⟨fit, by omega⟩

private theorem post_cut_units {w m p : ℕ} (M : WeakMask w) (B : WeakMask m)
    {U U' V V' : PowerSeries HField} (pn : p ≤ w + 1)
    (l : ∀ k ≤ w + 2, coeff k U⁻¹ = coeff k U'⁻¹)
    (r : ∀ k ≤ m + p + 1, coeff k V⁻¹ = coeff k V'⁻¹) :
    postCutResponse M B U V p = postCutResponse M B U' V' p := by
  unfold postCutResponse
  dsimp only
  rw [postCutTape_congr M pn (fun k hk => r k (by omega))]
  have e : (∑ j : Fin (w + 1), coeff (w + 2 - j.val) U⁻¹ * postCutTape M V' p j) =
      ∑ j : Fin (w + 1), coeff (w + 2 - j.val) U'⁻¹ * postCutTape M V' p j :=
    sum_congr rfl fun j _ => by rw [l _ (by omega)]
  rw [e]
  congr 2
  funext k
  rw [r _ (by have := k.isLt; omega)]

private theorem post_cut_masks {w m p : ℕ} {M M' : WeakMask w} {B B' : WeakMask m}
    (x : M.inverse = M'.inverse) (y : B.inverse = B'.inverse) (U V : PowerSeries HField) :
    postCutResponse M B U V p = postCutResponse M' B' U V p := by
  unfold postCutResponse postCutTape
  dsimp only
  rw [x, y]

private theorem post_extend_cut {A : Diagram} {N a m n w p : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (a0 : 0 < a)
    (before : IsCut A (a - 1)) (short : IsCut A (a + m)) (long : IsCut A (a + n))
    (mn : m ≤ n) (M : WeakMask w) (U V : PowerSeries HField) :
    postCutResponse M (gapMask hA a0 before short) U V p =
      postCutResponse M (gapMask hA a0 before long) U V p := by
  let B := gapMask hA a0 before short
  let Q := gapMask hA a0 before long
  let τ := postCutTape M V p
  let g (j : ℕ) := coeff (j + p + 1) V⁻¹ - ∑ x : Fin (w + 1), coeff (j + (w + 2 - x.val)) hS * τ x
  have shortFit : a + m < N := hN ▸ short.1
  have longFit : a + n < N := hN ▸ long.1
  have e : (∑ j : Fin (m + 1), B.inverse 0 j * g j.val) =
      ∑ j : Fin (n + 1), Q.inverse 0 j * g j.val := by
    let emb (j : Fin (m + 1)) : Fin (n + 1) := ⟨j.val, by have := j.isLt; omega⟩
    refine sum_of_injOn emb (fun a _ b _ h => Fin.ext (congrArg (fun k : Fin (n + 1) => k.val) h))
      (fun _ _ => mem_univ _) (fun j _ no => ?_) (fun j _ => ?_)
    · have out : m < j.val := by
        by_contra hh
        exact no ⟨⟨j.val, by omega⟩, mem_univ _, Fin.ext rfl⟩
      have z : Q.inverse 0 j = 0 := by
        dsimp only [Q]
        rw [gapMask_inverse hA hN a0 before long longFit]
        exact lM_eq_zero_of_cut hA hN short (by change a + 0 ≤ a + m; omega)
          (by change a + m < a + j.val; omega)
      rw [z, zero_mul]
    · have z : B.inverse 0 j = Q.inverse 0 (emb j) := by
        dsimp only [B, Q]
        rw [gapMask_inverse hA hN a0 before short shortFit, gapMask_inverse hA hN a0 before long longFit]
        rfl
      rw [z]
  unfold postCutResponse
  dsimp only
  congr 1

/-- Both physical reads on a single aligned heading use the same genuine
full private mask. The ambient first post item is not lengthened in the
ambient word; its inverse row is extended across a real cut of the
neutral row. -/
theorem final_grade_four_loaded_heading {F G P Zs : Diagram} {N p n D f L : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ : Chart} (chart : χ.IsProperLegal) (real : χ.IsChartOf P)
    (hf : χ.period = f) (aligned : span χ.D * f = D) (f4 : 4 < f)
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
    let A := χ.ω.compose R
    let hA : IsConnectedSkew A := chart.2.2.2.isConnectedSkew_compose hR.1
    ∃ M : WeakMask (f - 2), M.S = gapS P 1 (f - 2) ∧ M.P = gapP P 1 (f - 2) ∧
      kernelEntry C.pair.left C.pair.span_left (D + 1) (D - 3) =
        postCutResponse M M (uS C.left) (uS C.right) 3 ∧
      kernelEntry hA rfl (f + 1) (f - 3) = postCutResponse M M (uS hA) (rightUnit hA) 3 := by
  dsimp only
  let h := C.pair
  let A := χ.ω.compose R
  let hA : IsConnectedSkew A := chart.2.2.2.isConnectedSkew_compose hR.1
  let w := f - 2
  have PD : span P = D := by simpa using C.capF.span_P
  obtain ⟨sp, J2, _, _⟩ := chart_numbers chart real hf
  have tw : 2 * f ≤ D := aligned ▸ Nat.mul_le_mul_right f J2
  have Dfit : D < N := by have := C.room; omega
  have fit : D + 1 ≤ N := by omega
  have width : χ.ω.width = 0 := by omega
  obtain ⟨pre, start⟩ := final_neutral_grade_three_cap_cuts PD chart real hf aligned
  have importCut (k : ℕ) (kD : k < D) (cut : IsCut P k) : IsCut F k := by
    refine ⟨by rw [h.span_left]; omega, ?_⟩
    have eq : heightB P k = heightB F k := by
      unfold heightB wordHeight
      apply sum_congr rfl
      intro j hj
      have jl := mem_range.mp hj
      rw [(C.capF.agree j (by omega)).1, (C.capF.agree j (by omega)).2]
    exact eq ▸ cut.2
  obtain ⟨m, mBound, _, postStop, ss, pp⟩ := final_neutral_grade_three_first_post_masks h
    pN Dp two fit (by omega) n1 hD low C.lag φ0 φ1 periodP strict minimum growth
    (by omega) (importCut _ (by omega) start)
  have mn : m ≤ w := by dsimp [w]; omega
  have cut := (final_opposite_log_true_cuts h (by omega : 0 < D) (by omega) (by omega)
    low C.lag φ0 φ1 strict).2.2.1
  have bf : 0 < D - f + 1 := by omega
  have before : IsCut F (D - f + 1 - 1) := by simpa using importCut _ (by omega) pre
  have last : IsCut F (D - f + 1 + w) := by
    rw [show D - f + 1 + w = D - 1 by dsimp [w]; omega]
    exact ⟨by rw [h.span_left]; omega, C.capF.cut_before⟩
  let X := gapMask h.left bf before last
  let Y := gapMask h.left (show 0 < D + 1 by omega) (by simpa using cut) postStop
  have actual : kernelEntry h.left h.span_left (D + 1) (D - 3) =
      postCutResponse X Y (uS h.left) (rightUnit h.left) 3 :=
    final_grade_four_cut_response h.left h.span_left bf (by dsimp [w]; omega) (by dsimp [w]; omega)
      before last cut postStop (h.span_left ▸ postStop.1) ss pp
  obtain ⟨spA, a0, aLast, aCut, aStop⟩ :=
    final_neutral_grade_three_row_cuts chart.2.2.2 hf width (by omega) L3 hR
  have room : 3 * f ≤ span A := by rw [spA]; exact Nat.mul_le_mul_right f L3
  have init0 : IsCut A (1 - 1) := by simpa using a0
  have initLast : IsCut A (1 + w) := by rwa [show 1 + w = f - 1 by dsimp [w]; omega]
  have befPost : IsCut A (f + 1 - 1) := by simpa using aCut
  have endFull : IsCut A (f + 1 + w) := by rwa [show f + 1 + w = 2 * f - 1 by dsimp [w]; omega]
  let M := gapMask hA (by decide : 0 < 1) init0 initLast
  let Q := gapMask hA (show 0 < f + 1 by omega) befPost endFull
  obtain ⟨ts, tp, qs, qp⟩ := final_neutral_grade_three_tail_masks pitch C.left C.capF
    chart real hf width (by omega : 3 < f) L3 hR
  have xEq : X.inverse = M.inverse := inverse_congr ts tp
  have qEq : Q.inverse = M.inverse := inverse_congr qs qp
  have reference : kernelEntry hA rfl (f + 1) (f - 3) =
      postCutResponse M M (uS hA) (rightUnit hA) 3 := by
    have e := final_grade_four_cut_response hA rfl (by decide : 0 < 1)
      (show 1 + w + 1 = f by dsimp [w]; omega) (show 3 ≤ w + 1 by dsimp [w]; omega)
      init0 initLast aCut endFull endFull.1 qs qp
    exact e.trans (post_cut_masks rfl qEq _ _)
  let χ₀ : Chart := ⟨R, χ.ω⟩
  have ch₀ : χ₀.IsProperLegal := ⟨hR.1, (show 2 ≤ span R by rw [hR.2.1]; omega).trans
    Finset.card_image_le, chart.2.2.1, chart.2.2.2⟩
  have real₀ : χ₀.IsChartOf A := ⟨0, translate_zero.symm⟩
  have initBits (k : ℕ) (kw : k ≤ w) :
      wordX P (1 + k) = wordX A (1 + k) ∧ wordY P (1 + k) = wordY A (1 + k) := by
    have kf : 1 + k < f := by dsimp [w] at *; omega
    exact ⟨word_eq_of_lt_period chart.2.2.2 chart.1 hR.1 real real₀ hf kf (by omega) (by omega) .X,
      word_eq_of_lt_period chart.2.2.2 chart.1 hR.1 real real₀ hf kf (by omega) (by omega) .Y⟩
  obtain ⟨ms, mp⟩ := cut_masks_of_words (show 1 + w ≤ span P by dsimp [w]; omega)
    (show 1 + w ≤ span A by dsimp [w]; omega) initBits
  have postBits (k : ℕ) (km : k ≤ m) :
      wordX F (1 + k) = wordX A (f + 1 + k) ∧ wordY F (1 + k) = wordY A (f + 1 + k) := by
    have kw := km.trans mn
    have kf : 1 + k < f := by dsimp [w] at *; omega
    have bits := final_neutral_grade_three_private_bits (A := A) (j := 1) pitch hA ch₀ real₀ hf width
      (by omega : 0 < 1 + k) kf (by omega)
    have c := C.capF.agree (1 + k) (by omega)
    have i := initBits k kw
    simpa only [one_mul, Nat.add_assoc] using
      And.intro (c.1.symm.trans (i.1.trans bits.1.symm)) (c.2.symm.trans (i.2.trans bits.2.symm))
  obtain ⟨ps, pq⟩ := cut_masks_of_words (show 1 + m ≤ span F by rw [h.span_left]; dsimp [w] at *; omega)
    (show f + 1 + m ≤ span A by dsimp [w] at *; omega) postBits
  have short : IsCut A (f + 1 + m) := new_cut_of_mask hA (by omega) befPost (by dsimp [w] at *; omega)
    Y (ss.trans ps) (pp.trans pq)
  let B := gapMask hA (show 0 < f + 1 by omega) befPost short
  have bEq : Y.inverse = B.inverse := inverse_congr (ss.trans ps) (pp.trans pq)
  have unitL : ∀ k ≤ w + 2, coeff k (uS h.left)⁻¹ = coeff k (uS C.left)⁻¹ := by
    intro k hk
    have ag : Agree k (uS h.left) (uS C.left) := fun j hj => by
      rw [SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
      exact Caps.uA_agree h.left C.left C.capF (by dsimp [w] at *; omega)
    exact (ag.inv (constantCoeff_uS _) (constantCoeff_uS _)) k le_rfl
  have unitR : ∀ k ≤ m + 3 + 1, coeff k (rightUnit h.left)⁻¹ = coeff k (uS C.right)⁻¹ := by
    intro k hk
    have ag : Agree k (rightUnit h.left) (uS C.right) := fun j hj => by
      rw [rightUnit, SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
      exact Caps.uA_agree (isConnectedSkew_rotate h.left) C.right C.capFs (by dsimp [w] at *; omega)
    exact (ag.inv (constantCoeff_uS _) (constantCoeff_uS _)) k le_rfl
  refine ⟨M, ms.symm, mp.symm, ?_, reference⟩
  calc
    _ = postCutResponse X Y (uS h.left) (rightUnit h.left) 3 := actual
    _ = postCutResponse X Y (uS C.left) (uS C.right) 3 :=
      post_cut_units X Y (by dsimp [w]; omega) unitL unitR
    _ = postCutResponse M B (uS C.left) (uS C.right) 3 := post_cut_masks xEq bEq _ _
    _ = postCutResponse M Q (uS C.left) (uS C.right) 3 :=
      post_extend_cut hA rfl (by omega) befPost short endFull mn M _ _
    _ = postCutResponse M M (uS C.left) (uS C.right) 3 := post_cut_masks rfl qEq _ _

private theorem post_log_read {F G : Diagram} {N I j : ℕ} (h : Coequal F G N)
    (I0 : 0 < I) (IN : I ≤ N) (j0 : 0 < j) (jN : j ≤ N) :
    dh j.toPNat' (logRow h.left h.right I) =
      ∑ b ∈ range (N - j + 1), ent h.xM I b * coeff (N - j - b) (wS h.left) := by
  have jv : (j.toPNat' : ℕ) = j := by rw [Nat.toPNat'_coe, ite_eq_left j0]
  have e : coeff I (zlog h.right) - coeff I (zlog h.left) = I * logRow h.left h.right I := by
    unfold logRow
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr I0.ne')]
  simpa only [jv] using dh_row h j.toPNat' (by rwa [jv]) IN I0 e

private theorem post_pair_one {A : Diagram} (hA : IsConnectedSkew A) : coeff 0 (wS hA) = 1 := by
  rw [coeff_wS]
  simp [pairedW, uA_zero]

private theorem post_log_grade {F G : Diagram} {N I v : ℕ} (h : Coequal F G N)
    (vI : v < I) (IN : I ≤ N) (lower : ∀ b, I + b < N → ent h.xM I b = 0) :
    dh (I - v).toPNat' (logRow h.left h.right I) =
      ∑ a ∈ range (v + 1), ent h.xM I (N - I + a) * coeff (v - a) (wS h.left) := by
  rw [post_log_read h (by omega) IN (by omega) (by omega),
    show N - (I - v) + 1 = (N - I) + (v + 1) by omega, sum_range_add]
  have z : (∑ a ∈ range (N - I), ent h.xM I a * coeff (N - (I - v) - a) (wS h.left)) = 0 := by
    exact sum_eq_zero fun a ha => by rw [lower a (by have := mem_range.mp ha; omega), zero_mul]
  rw [z, zero_add]
  exact sum_congr rfl fun a _ => by rw [show N - (I - v) - (N - I + a) = v - a by omega]

/-- Transfer the raw reference at a fitted grade. The lower entries of
the reference row are consequences of the same log read; the paired
unit must be compared all the way through the tested grade. -/
theorem final_grade_four_raw_reference {P Zs A B : Diagram} {D N I v : ℕ}
    (cap : Coequal P Zs D) (neutral : Coequal A B N)
    (vI : v < I) (ID : I ≤ D) (DN : D ≤ N)
    (log : logRow cap.left cap.right I = logRow neutral.left neutral.right I)
    (units : Agree v (wS cap.left) (wS neutral.left))
    (lower : ∀ b, I + b < D → ent cap.xM I b = 0) :
    ent cap.xM I (D - I + v) = ent neutral.xM I (N - I + v) := by
  have high (j : ℕ) (Ij : I < j) : dh j.toPNat' (logRow cap.left cap.right I) = 0 := by
    by_cases jD : j ≤ D
    · rw [post_log_read cap (by omega) ID (by omega) jD]
      exact sum_eq_zero fun b hb => by rw [lower b (by have := mem_range.mp hb; omega), zero_mul]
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
      rw [log, post_log_read neutral (by omega) (ID.trans DN) (by omega) (by omega),
        show N - (N - b) = b by omega, sum_range_succ, Nat.sub_self, post_pair_one, mul_one] at e
      rw [sum_eq_zero (fun a ha => by
          have ab := mem_range.mp ha
          rw [ih a ab (by omega), zero_mul]), zero_add] at e
      exact e
  suffices all : ∀ k ≤ v, ent cap.xM I (D - I + k) = ent neutral.xM I (N - I + k) from
    all v le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro kv
    have eq : (∑ a ∈ range (k + 1), ent cap.xM I (D - I + a) * coeff (k - a) (wS cap.left)) =
        ∑ a ∈ range (k + 1), ent neutral.xM I (N - I + a) * coeff (k - a) (wS neutral.left) := by
      rw [← post_log_grade cap (by omega : k < I) ID lower, log,
        post_log_grade neutral (by omega : k < I) (ID.trans DN) lower']
    rw [sum_range_succ, sum_range_succ, Nat.sub_self, post_pair_one, post_pair_one, mul_one, mul_one] at eq
    have prev :
        (∑ a ∈ range k, ent cap.xM I (D - I + a) * coeff (k - a) (wS cap.left)) =
          ∑ a ∈ range k, ent neutral.xM I (N - I + a) * coeff (k - a) (wS neutral.left) :=
      sum_congr rfl fun a ha => by
        have ak := mem_range.mp ha
        rw [ih a ak (by omega), units _ (by omega)]
    rw [prev] at eq
    exact add_left_cancel eq

private theorem grade_four_turn_chart {A : Diagram} {χ : Chart} {f : ℕ}
    (chart : χ.IsProperLegal) (real : χ.IsChartOf A) (hf : χ.period = f) :
    let ψ : Chart := ⟨rotate χ.D, χ.ω.rotate⟩
    ψ.IsProperLegal ∧ ψ.IsChartOf (rotate A) ∧ ψ.period = f := by
  obtain ⟨v, e⟩ := real
  refine ⟨⟨isConnectedSkew_rotate chart.1, by rw [Chart.card_rotate]; exact chart.2.1,
    by rw [MarkedInner.rotate_E, Chart.card_rotate]; exact chart.2.2.1,
    MarkedInner.isLegal_rotate chart.2.2.2⟩, ⟨-v, ?_⟩, ?_⟩
  · rw [e, Chart.parent, rotate_translate_eq]
    exact congrArg (SkewGluing.translate (-v)) (MarkedInner.rotate_compose chart.1.2.1 χ.ω).symm
  · change χ.ω.rotate.period = (f : ℤ)
    rw [MarkedInner.period_rotate]
    exact hf

private theorem post_uS_eq {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (e : A = B) : uS hA = uS hB := by subst B; rfl

private theorem post_forward_agree {U V : PowerSeries HField} {v : ℕ}
    (u0 : constantCoeff U ≠ 0) (v0 : constantCoeff V ≠ 0) (h : Agree v U⁻¹ V⁻¹) :
    Agree v U V := by
  have m := h.mul (fun _ _ => rfl : Agree v (U * V) (U * V))
  have ur : U⁻¹ * (U * V) = V := by rw [← mul_assoc, PowerSeries.inv_mul_cancel _ u0, one_mul]
  have vr : V⁻¹ * (U * V) = U := by
    rw [mul_comm U V, ← mul_assoc, PowerSeries.inv_mul_cancel _ v0, one_mul]
  rw [ur, vr] at m
  exact fun k hk => (m k hk).symm

private theorem post_entry_diff {F G : Diagram} {N i j : ℕ}
    (h : Coequal F G N) (hi : i < N) (hj : j < N) (j0 : 0 < j) :
    ent h.xM i (N - j) = kernelEntry h.right h.span_right i j - kernelEntry h.left h.span_left i j := by
  unfold kernelEntry Coequal.xM
  rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
    ent_of_lt _ (by omega) (by omega), Matrix.sub_apply]

private theorem post_change_span {A : Diagram} {N M : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (hM : span A = M) (i j : ℕ) :
    kernelEntry hA hN i j = kernelEntry hA hM i j := by
  subst N
  subst M
  rfl

/-- The aligned grade-four comparison on the selected physical cap.
The only new endpoint coefficient, at `f+2`, is coupled to the third
column of the actual preceding tape. Its first entry is already paid by
the strict upper zero of the attached opposite cap. -/
theorem final_grade_four_aligned_crossing {F G P Zs : Diagram} {N p n D f s : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs)) (mark : χ'.ω = χ.ω)
    (hf : χ.period = f) (hf' : χ'.period = f) (aligned : span χ.D * f = D) (f4 : 4 < f)
    {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p) (n1 : 1 ≤ n)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ i < D, uA C.pair.left i = uA C.pair.right i)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (growth : 1 < periodLCM (fun v => listPeriod (W v)) (n - 1))
    (s4 : 4 < s) (sD : s < D)
    (early : ∀ k, 0 < k → k < s →
      coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0) :
    ent C.pair.turn.xM (D + 1) (N - (D - 3)) =
      ent C.pair.turn.xM (f + 1) (N - (f - 3)) := by
  let h := C.pair
  let Z : Coequal P Zs D := Induction.CapRead.capPair C
  let K : Coequal P (rotate Zs) D := (cap_input C).1
  obtain ⟨C', hp'⟩ := final_neutral_grade_three_opposite_caps C low
  obtain ⟨sp, J2, _, _⟩ := chart_numbers hχ chP hf
  have sizes : span χ'.D = span χ.D := by
    have sz := (chart_numbers hχ' chZ hf').1
    rw [K.span_left] at sp
    rw [K.span_right, mark] at sz
    exact Nat.eq_of_mul_eq_mul_right (by omega) (show span χ'.D * f = span χ.D * f by omega)
  let ψ : Chart := ⟨rotate χ'.D, χ'.ω.rotate⟩
  obtain ⟨hψ, ψreal', hψf⟩ := grade_four_turn_chart hχ' chZ hf'
  have ψreal : ψ.IsChartOf Zs := by simpa only [rotate_rotate] using ψreal'
  have szψ : span ψ.D = span χ.D := by
    change span (rotate χ'.D) = span χ.D
    rw [span_rotate, sizes]
  have ψalign : span ψ.D * f = D := by rw [szψ, aligned]
  have turnW : ψ.ω = χ.ω.rotate := congrArg MarkedInner.rotate mark
  have width : χ.ω.width = 0 := by rw [K.span_left, aligned] at sp; omega
  have Jf : 2 * f ≤ D := aligned ▸ Nat.mul_le_mul_right f J2
  have DN : D < N := by have := C.room; omega
  have pLe : p ≤ N := Nat.le_of_dvd (by omega) pN
  have Dfit : D + 1 < N := by omega
  have ce : substXY φ (ent C'.pair.xM) = substXY φ (ent h.xM) := by
    congr 1
    funext a b
    rw [hp', h.rot.ent_swap, h.ent_rot, neg_neg]
  have min' : MinWeight (carrierList (substXY φ (ent C'.pair.xM)) N) W n p := by rwa [ce]
  have strict' : ∀ a b, a + b < N → substXY φ (ent C'.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b := by
    rwa [ce]
  have lag : IsLag h.left h.right D := ⟨by rw [h.span_left]; omega, fun k hk => (low k hk).symm, C.lag.symm⟩
  have rotLag := lag.rotate h.left h.right h.schur
  have low' : ∀ k < D, uA C'.pair.left k = uA C'.pair.right k := by
    intro k hk
    rw [hp']
    exact rotLag.agree k hk
  let L := span χ.D + 2
  obtain ⟨R, hR⟩ := exists_rowWords (n := L) (by dsimp [L]; omega)
  have hR' := final_neutral_grade_three_row_turn hR
  have L3 : 3 ≤ L := by dsimp [L]; omega
  let A := χ.ω.compose R
  let B := ψ.ω.compose (rotate R)
  let hA : IsConnectedSkew A := hχ.2.2.2.isConnectedSkew_compose hR.1
  let hB : IsConnectedSkew B := hψ.2.2.2.isConnectedSkew_compose hR'.1
  have turn : rotate A = B := by
    change rotate (χ.ω.compose R) = ψ.ω.compose (rotate R)
    rw [turnW]
    exact (MarkedInner.rotate_compose hR.1.2.1 χ.ω).symm
  have spA : span A = L * f := by
    rw [span_compose_nat hχ.2.2.2 hf hR.1, hR.2.1, width, add_zero]
  have spB : span B = L * f := by rw [← turn, span_rotate, spA]
  let H : Coequal A B (L * f) := ⟨hA, hB, by rw [← turn, cellSchur_rotate], spA⟩
  have unitA : rightUnit hA = uS hB := post_uS_eq _ _ turn
  have unitB : rightUnit hB = uS hA := post_uS_eq _ _ (by rw [← turn, rotate_rotate])
  obtain ⟨M, ms, mp, aF, refA⟩ := final_grade_four_loaded_heading C pitch hχ chP hf aligned f4 L3 hR
    pN Dp two n1 hD low φ0 φ1 periodP strict minimum growth
  obtain ⟨M', ms', mp', aG, refB⟩ := final_grade_four_loaded_heading C' pitch hψ ψreal hψf ψalign f4 L3 hR'
    pN Dp two n1 hD low' φ0 φ1 periodP strict' min' growth
  rw [unitA] at refA
  rw [unitB] at refB
  obtain ⟨_, _, phase, _, _, _, _, _⟩ :=
    exists_phases_of_charts pitch hχ hχ rfl chP chP hf C.left C.left rfl
  obtain ⟨_, _, phase', _, _, _, _, _⟩ :=
    exists_phases_of_charts pitch hψ hψ rfl ψreal ψreal hψf C.right C.right rfl
  have lr : span χ.D < L := by dsimp [L]; omega
  have rr : span ψ.D < L := by rw [szψ]; exact lr
  obtain ⟨α, stripA⟩ := final_grade_four_strip_unit C.left hχ chP hf f4 lr phase hR
  obtain ⟨β, stripB⟩ := final_grade_four_strip_unit C.right hψ ψreal hψf f4 rr phase' hR'
  have ai : ∀ k < f, coeff k (uS C.left)⁻¹ = coeff k (uS hA)⁻¹ := fun k hk => by
    rw [stripA k (by omega), ite_eq_right (not_le.mpr hk), sub_zero]
  have bi : ∀ k < f, coeff k (uS C.right)⁻¹ = coeff k (uS hB)⁻¹ := fun k hk => by
    rw [stripB k (by omega), ite_eq_right (not_le.mpr hk), sub_zero]
  have P0 : IsCut P 0 := ⟨by rw [Z.span_left]; omega, heightB_zero _⟩
  have Z0 : IsCut Zs 0 := ⟨by rw [Z.span_right]; omega, heightB_zero _⟩
  have Pc := (final_neutral_grade_three_cap_cuts Z.span_left hχ chP hf aligned).2
  have Zc := (final_neutral_grade_three_cap_cuts Z.span_right hψ ψreal hψf ψalign).2
  have t := final_grade_four_actual_tape_agree C f4 (by omega) s4 sD P0 Z0 Pc Zc below early top
  have ξ : (gapMask C.left (s := 1) (n := f - 2) (by decide)
      (by simpa using P0) (by rwa [show 1 + (f - 2) = f - 1 by omega])).inverse = M.inverse :=
    inverse_congr ms.symm mp.symm
  have ζ : (gapMask C.right (s := 1) (n := f - 2) (by decide)
      (by simpa using Z0) (by rwa [show 1 + (f - 2) = f - 1 by omega])).inverse = M'.inverse :=
    inverse_congr ms'.symm mp'.symm
  have tapes : postCutTape M (uS hB) 3 0 = postCutTape M' (uS hA) 3 0 := by
    have b := postCutTape_congr (p := 3) M (by omega) (fun k hk => bi k (by omega))
    have a := postCutTape_congr (p := 3) M' (by omega) (fun k hk => ai k (by omega))
    rw [← b, ← a]
    unfold postCutTape at t ⊢
    rwa [ξ, ζ] at t
  have uone {X : Diagram} (hX : IsConnectedSkew X) : coeff 0 (uS hX)⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one]
  have cancel := final_grade_four_paired_debt_cancel f4 M M' (uone hA) (uone hB) stripA stripB tapes
  have crossing : ent h.turn.xM (D + 1) (N - (D - 3)) =
      ent H.xM (f + 1) (L * f - (f - 3)) := by
    have fl : 3 * f ≤ L * f := Nat.mul_le_mul_right f L3
    have right : kernelEntry h.turn.right h.turn.span_right (D + 1) (D - 3) =
        postCutResponse M' M' (uS C.right) (uS C.left) 3 := by rwa [hp'] at aG
    rw [post_entry_diff (i := D + 1) (j := D - 3) h.turn Dfit (by omega) (by omega),
      post_entry_diff (i := f + 1) (j := f - 3) H (by omega) (by omega) (by omega), right, aF]
    have reA : kernelEntry H.left H.span_left (f + 1) (f - 3) =
        postCutResponse M M (uS hA) (uS hB) 3 :=
      (post_change_span hA spA rfl _ _).trans refA
    have reB : kernelEntry H.right H.span_right (f + 1) (f - 3) =
        postCutResponse M' M' (uS hB) (uS hA) 3 :=
      (post_change_span hB spB rfl _ _).trans refB
    rw [reA, reB]
    exact cancel
  have log : logRow Z.left Z.right (f + 1) = logRow H.left H.right (f + 1) := by
    have l := final_neutral_grade_three_log_reference C.left hχ chP hf (by omega) lr phase hR
    have r := final_neutral_grade_three_log_reference C.right hψ ψreal hψf (by omega) rr phase' hR'
    unfold logRow
    rw [l, r]
  have lagCap := (final_cap_input_lag_of_quotient K.left K.right K.span_left K.span_right
    (by omega : 0 < s) sD early top).1.rotate K.left K.right K.schur
  have units4 : Agree 4 (wS Z.left) (wS H.left) := by
    have u : Agree 4 (uS C.left) (uS hA) := post_forward_agree (constantCoeff_uS _) (constantCoeff_uS _)
      (fun k hk => ai k (by omega))
    have v : Agree 4 (uS C.right) (uS hB) := post_forward_agree (constantCoeff_uS _) (constantCoeff_uS _)
      (fun k hk => bi k (by omega))
    have capv : Agree 4 (rightUnit C.left) (uS C.right) := by
      intro k hk
      have ha := lagCap.agree k (by omega)
      have ueq : uA (isConnectedSkew_rotate (isConnectedSkew_rotate C.right)) k = uA C.right k := by
        simpa only [SkewExistenceAyb.coeff_uS] using congrArg (coeff k) (rotate_rotate_uS C.right)
      rw [ueq] at ha
      rw [rightUnit, SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
      exact ha.symm
    have rv : Agree 4 (rightUnit C.left) (rightUnit hA) := fun k hk => by
      rw [unitA]
      exact (capv k hk).trans (v k hk)
    exact u.mul rv
  have lowCap (j : ℕ) (fit : f + 1 + j < D) : ent Z.xM (f + 1) j = 0 := by
    have one : ∀ k < 1, coeff k (wS C.left) = coeff k (wS C.pair.left) := by
      intro k hk
      rw [show k = 0 by omega, post_pair_one, post_pair_one]
    change ent (Induction.CapRead.capPair C).xM (f + 1) j = 0
    rw [show j = D - (D - j) by omega,
      final_large_lag_opposite_entry C (s := 1) (by omega) (Nat.sub_le _ _) (by omega) below one]
    exact below _ _ (by omega)
  have capRoom : D ≤ L * f := aligned ▸ Nat.mul_le_mul_right f lr.le
  have fD : f + 1 ≤ D := by omega
  have vul : 4 < f + 1 := by omega
  have raw : ent Z.xM (f + 1) (D - (f + 1) + 4) =
      ent H.xM (f + 1) (L * f - (f + 1) + 4) :=
    final_grade_four_raw_reference Z H vul fD capRoom log units4 lowCap
  obtain ⟨_, _, _, _, _, _, amp⟩ := cap_input C
  have rawLast : ∀ b < N - (D + 0), ent h.xM D b = 0 := by
    obtain ⟨_, last⟩ := small_regular_pivot h (D := D) (p := p) (by omega) (by omega)
      (by omega) low C.lag φ0 φ1 strict
    have rect := LagMarker.rect_of_subst h (m := D) (r := D) (by omega) le_rfl le_rfl
      (by omega) low φ0 φ1 (fun i _ hi hiD _ _ => by omega) last
    intro b hb
    exact rect.1 D le_rfl b (by simpa using hb)
  have unitCap := final_large_lag_units C sD.le (amp rawLast).1 early
  have ref := final_large_lag_opposite_entry C (i := f + 1) (v := f - 3)
    (by omega) (by omega) (by omega) below unitCap
  have fl : 3 * f ≤ L * f := Nat.mul_le_mul_right f L3
  rw [show D - (f + 1) + 4 = D - (f - 3) by omega,
    show L * f - (f + 1) + 4 = L * f - (f - 3) by omega] at raw
  exact crossing.trans (raw.symm.trans ref)

/-- The tiny aligned pitches already contradict the measured grades below
four. `L₄ ∣ s` is the first cap coefficient's minimum-weight consequence;
this bridge uses it and `L₄ ∣ D`, not a current-list period at `u`. -/
theorem final_grade_four_aligned_pitch_bounds {F G P Zs : Diagram} {N D f s : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (mark : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (hf' : χ'.period = f) (aligned : span χ.D * f = D)
    (DN : D ∣ N) (s0 : 0 < s)
    (early : ∀ k, 0 < k → k < s →
      coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ i j, i + j < N → ent C.pair.turn.xM i j = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    {W : ℕ → ℕ → HField}
    (read : ∀ v < 4, ∀ b, 0 < b → b + v < D → ent C.pair.turn.xM (b + v) (N - b) = -W v b)
    (odd : Reflect W N) (positive : ∀ v < 4, 0 < listPeriod (W v))
    (growth : ∀ v, 0 < v → v ≤ 4 → v < periodLCM (fun k => listPeriod (W k)) v)
    (base : listPeriod (W 0) ∣ f)
    (Ls : periodLCM (fun k => listPeriod (W k)) 4 ∣ s)
    (LD : periodLCM (fun k => listPeriod (W k)) 4 ∣ D) : 4 < s ∧ 4 < f := by
  let L := periodLCM (fun k => listPeriod (W k)) 4
  let K : Coequal P (rotate Zs) D := (cap_input C).1
  have L4 : 4 < L := growth 4 (by decide) le_rfl
  have LS : L ≤ s := Nat.le_of_dvd s0 Ls
  have half := final_tiny_coequal_first_half K.left K.right K.span_left K.span_right K.schur s0 early top
  have Ld : 0 < D - 2 * L := by omega
  have dist := Nat.le_of_dvd Ld (Nat.dvd_sub LD (dvd_mul_left L 2))
  refine ⟨by omega, ?_⟩
  by_contra small
  have sp := (chart_numbers hχ chP hf).1
  have sp' := (chart_numbers hχ' chZ hf').1
  rw [K.span_left] at sp
  rw [K.span_right, mark] at sp'
  have f0 : 0 < f := by have := (chart_numbers hχ chP hf).2.2.1; omega
  have outer : span χ'.D = span χ.D :=
    Nat.eq_of_mul_eq_mul_right f0 (show span χ'.D * f = span χ.D * f by omega)
  have room : 2 * L + f ≤ D := by omega
  have divides : L ∣ f := final_large_lag_earlier_chart_lcm C pitch hχ hχ' mark chP chZ hf outer
    (by omega : 4 ≤ s) below units read odd positive (fun v v0 v4 => growth v v0 v4.le)
    base (LD.trans DN) room (by rwa [aligned])
  exact (Nat.not_dvd_of_pos_of_lt f0 (by omega)) divides

/-- For the aligned `K=D` profile at grade four the only nonfixed
collar pair is `i=1`. The raw crossing above supplies it to the same
physical collar exit, without requiring the midpoint as an extra read. -/
theorem final_grade_four_attached_collar_exit {F G P Zs : Diagram} {N p n D f s u : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (mark : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (hf' : χ'.period = f) (aligned : span χ.D * f = D) (f4 : 4 < f)
    {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p) (n1 : 1 ≤ n)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ i < D, uA C.pair.left i = uA C.pair.right i)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (growth : 1 < periodLCM (fun v => listPeriod (W v)) (n - 1))
    (s4 : 4 < s) (sD : s < D)
    (early : ∀ k, 0 < k → k < s →
      coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (fu : f ∣ u) (u0 : 0 < u) (un : u + 4 < D)
    (current : listPeriod (W 4) = D)
    (raw : ∀ b, 0 < b → b + 4 ≤ N → ent C.pair.turn.xM (b + 4) (N - b) = -W 4 b)
    (odd : ∀ b, b + 4 ≤ N → W 4 b = -W 4 (N - b - 4)) (zeroProbe : W 4 u = W 4 0) : False := by
  have cross := final_grade_four_aligned_crossing C pitch hχ hχ' chP chZ mark hf hf' aligned f4
    pN Dp two n1 hD low φ0 φ1 periodP strict minimum growth s4 sD early top below
  obtain ⟨sp, J2, _, _⟩ := chart_numbers hχ chP hf
  have sp' := (chart_numbers hχ' chZ hf').1
  have PD : span P = D := by simpa using C.capF.span_P
  have ZD : span (rotate Zs) = D := by rw [span_rotate]; simpa using C.capGs.span_P
  rw [PD] at sp
  rw [ZD, mark] at sp'
  have outer : span χ'.D = span χ.D :=
    Nat.eq_of_mul_eq_mul_right (by omega) (show span χ'.D * f = span χ.D * f by omega)
  have gap : 2 * f ≤ D := aligned ▸ Nat.mul_le_mul_right f J2
  have DN := Dp.trans pN
  have N0 : 0 < N := by have := C.room; omega
  have ple := Nat.le_of_dvd N0 pN
  apply final_short_direct_physical_collar_exit (z := 4) C pitch hχ hχ' mark chP chZ hf outer aligned DN
    (by omega) gap fu (by decide) f4 s4 u0 un below units current raw odd zeroProbe
  intro i i0 ih
  have e : i = 1 := by omega
  subst i
  simpa only [show D - 4 + 1 = D - 3 by omega, show f - 4 + 1 = f - 3 by omega] using cross

end SkewExistenceAyb.CyclicPass
