/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateGradeThreeUnaligned

/-! The physical remainder in the grade-three wrap at positive width. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Grids
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Clocks.StripRows SkewExistenceAyb.Forces SkewExistenceAyb.ForceInputs
  SkewExistenceAyb.Shifted SkewExistenceAyb.History
open PowerSeries (coeff constantCoeff coeff_zero_eq_constantCoeff_apply)

private theorem wrap_split_scalar (e : ℕ) (g : ℕ → HField) :
    (∑ r ∈ Icc 1 (e + 1), g r) = g 1 + ∑ r ∈ Icc 2 (e + 1), g r := by
  have ins : Icc 1 (e + 1) = insert 1 (Icc 2 (e + 1)) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  rw [ins, sum_insert (by simp)]

/-- A real preclosing cut does not itself cancel the scalar between the two
blocks. Keep its actual coefficient and the post inverse against scalar heat. -/
theorem final_grade_three_wrap_loaded_at_cuts {A : Diagram} {N e a w m : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N)
    (a0 : 0 < a) (w1 : 1 ≤ w) (ends : a + w + 1 = e)
    (left : IsCut A (a - 1)) (last : IsCut A (a + w))
    (center : IsCut A e) (stop : IsCut A (e + 1 + m)) (fit : e + 1 + m < N) :
    let M := gapMask hA a0 left last
    let B := gapMask hA (show 0 < e + 1 by omega) (by simpa using center) stop
    kernelEntry hA hN (e + 1) (e - 2) =
      gradeThreeFiniteResponse M B (uS hA) (rightUnit hA) +
      gradeThreeBack hA hN (by omega : e + 1 ≤ N) 1 *
        ((B.inverse *ᵥ gradeThreeScalarHeat m) 0 - coeff 1 (uS hA)⁻¹) := by
  dsimp only
  have hf : e + 1 ≤ N := by omega
  let M := gapMask hA a0 left last
  let B := gapMask hA (show 0 < e + 1 by omega) (by simpa using center) stop
  let y : Fin (N + 1) := ⟨e - 2, by omega⟩
  let t := gradeThreeBack hA hN hf 1
  let tail := gradeThreeTailVector M (rightUnit hA)
  let load : Fin (m + 1) → HField := fun k => coeff (k.val + 3) (rightUnit hA)⁻¹ -
    ∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) hS * tail x
  have conv (g : ℕ → HField) := final_grade_three_tail_sum hA hN a0 w1 ends hf left last g
  have earlier : earlierTerm hA hN (e + 1) y 0 =
      -(coeff 1 (uS hA)⁻¹ * t +
        ∑ x : Fin (w + 1), coeff (w + 2 - x.val) (uS hA)⁻¹ * tail x) := by
    unfold earlierTerm
    simp only [Nat.add_zero]
    rw [sum_before hA hN (s := e + 1) (M := e + 1) hf le_rfl y
      (fun r => coeff r (uS hA)⁻¹), wrap_split_scalar]
    rw [show (∑ r ∈ Icc 2 (e + 1), coeff r (uS hA)⁻¹ * backInput hA hN (e + 1) y r) =
        ∑ x : Fin (w + 1), coeff (w + 2 - x.val) (uS hA)⁻¹ * tail x from
      conv (fun r => coeff r (uS hA)⁻¹)]
    rfl
  have post : gapLoad hA hN (e + 1) m fit (kernelLoad hA y) = load - t • gradeThreeScalarHeat m := by
    funext k
    have kl := k.isLt
    have direct : kernelLoad hA y ⟨e + 1 + k.val, by omega⟩ =
        coeff (k.val + 3) (rightUnit hA)⁻¹ := by
      rw [kernelLoad_apply]
      change (if e - 2 ≤ e + 1 + k.val then coeff (e + 1 + k.val - (e - 2))
        (rightUnit hA)⁻¹ else 0) = _
      rw [ite_eq_left (by omega), show e + 1 + k.val - (e - 2) = k.val + 3 by omega]
    have history : (∑ x ∈ univ.filter (fun x : Fin (N + 1) => x.val < e + 1),
        toep N hS ⟨e + 1 + k.val, by omega⟩ x * (lM hA hN *ᵥ kernelLoad hA y) x) =
        ∑ r ∈ Icc 1 (e + 1), coeff (k.val + r) hS * gradeThreeBack hA hN hf r := by
      unfold gradeThreeBack
      rw [← sum_before hA hN (s := e + 1) (M := e + 1) hf le_rfl y
        (fun r => coeff (k.val + r) hS)]
      apply sum_congr rfl
      intro x hx
      have lt := (mem_filter.mp hx).2
      have le : x ≤ (⟨e + 1 + k.val, by omega⟩ : Fin (N + 1)) :=
        Fin.le_def.2 (by change x.val ≤ e + 1 + k.val; omega)
      rw [toep, of_apply, ite_eq_left le,
        show e + 1 + k.val - x.val = k.val + (e + 1 - x.val) by omega]
    unfold gapLoad gradeThreeScalarHeat
    change kernelLoad hA y _ - _ = _
    rw [direct, history, wrap_split_scalar, conv]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, load]
    change _ - (_ * t + _) = _ - _ - t * _
    ring
  rw [final_grade_three_first_post_gap hA hN center stop fit]
  unfold gradeThreePostResponse
  dsimp only
  rw [earlier, post, mulVec_sub, Pi.sub_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  unfold gradeThreeFiniteResponse
  dsimp only
  change _ - ((B.inverse *ᵥ load) 0 - t * _) =
    0 - _ - (B.inverse *ᵥ load) 0 + t * (_ - _)
  ring

/-- If the strict preceding tape agrees, the new comparison is a post-row
calculation. Its load is the same on both masks; scalar heat is a separate
term, not an inverse-unit debt. -/
theorem final_grade_three_wrap_post_defect {w m ℓ : ℕ} (M : WeakMask w)
    (B : WeakMask m) (Q : WeakMask ℓ) (U V : PowerSeries HField) (scalar : HField)
    (cancel : (B.inverse *ᵥ gradeThreeScalarHeat m) 0 = coeff 1 U⁻¹) :
    let load (q : ℕ) : Fin (q + 1) → HField := fun k => coeff (k.val + 3) V⁻¹ -
      ∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) hS * gradeThreeTailVector M V x
    gradeThreeFiniteResponse M Q U V + scalar *
        ((Q.inverse *ᵥ gradeThreeScalarHeat ℓ) 0 - coeff 1 U⁻¹) -
        gradeThreeFiniteResponse M B U V =
      (B.inverse *ᵥ (load m - scalar • gradeThreeScalarHeat m)) 0 -
        (Q.inverse *ᵥ (load ℓ - scalar • gradeThreeScalarHeat ℓ)) 0 := by
  dsimp only
  unfold gradeThreeFiniteResponse
  dsimp only
  simp only [mulVec_sub, Pi.sub_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [cancel]
  ring

/-- A balanced mask transferred to a genuine interval after a cut must end
at a cut. This uses only the end excess and does not assume a new item. -/
private theorem wrap_end_cut {A : Diagram} {a m : ℕ} (hA : IsConnectedSkew A)
    (a0 : 0 < a) (before : IsCut A (a - 1)) (fit : a + m < span A)
    (M : WeakMask m) (sameS : M.S = gapS A a m) (sameP : M.P = gapP A a m) :
    IsCut A (a + m) := by
  have e := gap_excess hA a0 before (Fin.last m) (by simpa using fit.le)
  simp only [Fin.val_last, ← sameS, ← sameP, filter_true_of_mem fun k _ => Fin.le_last k,
    M.card_eq, sub_self] at e
  exact ⟨fit, by omega⟩

/-- At a genuine interior head, the available private post fragment reads
phases `c+1,...`, not the initial phases `1,...`. A match is therefore
equivalent to a comparison of those two pieces of the *original* heading. -/
theorem final_grade_three_wrap_post_origin {F P : Diagram} {D f m : ℕ}
    (C : Cap F P D 0) (hF : IsConnectedSkew F) (pitch : PitchStatement)
    {χ : Chart} (hχ : χ.IsProperLegal) (real : χ.IsChartOf P) (hf : χ.period = f)
    {R : Diagram} (hR : RowWords R (span χ.D))
    (fit : χ.ω.width + 1 + m < f) :
    let a := f + χ.ω.width + 1
    let A := χ.ω.compose R
    (gapS F 1 m = gapS A a m ↔ ∀ k ≤ m, wordY F (1 + k) = wordY F (χ.ω.width + 1 + k)) ∧
    (gapP F 1 m = gapP A a m ↔ ∀ k ≤ m, wordX F (1 + k) = wordX F (χ.ω.width + 1 + k)) := by
  dsimp only
  let c := χ.ω.width
  let A := χ.ω.compose R
  let a := f + c + 1
  obtain ⟨_, _, _, post⟩ := final_unaligned_grade_three_row_mask C pitch hχ real hf hR
  obtain ⟨sp, J2, _, _⟩ := chart_numbers hχ real hf
  have PD : span P = D := by simpa using C.span_P
  have DF : D < span F := by simpa using C.span_F
  have spA : span A = span χ.D * f + c := by
    rw [span_compose_nat hχ.2.2.2 hf hR.1, hR.2.1]
  have Jf : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have conn : IsConnectedSkew A := hχ.2.2.2.isConnectedSkew_compose hR.1
  have fx : 1 + m ≤ span F := by omega
  have fa : a + m ≤ span A := by dsimp [a, c]; omega
  have bits (k : ℕ) (hk : k ≤ m) :
      wordX A (a + k) = wordX F (c + 1 + k) ∧ wordY A (a + k) = wordY F (c + 1 + k) := by
    have x := post .X k (by omega)
    have y := post .Y k (by omega)
    change 1 - wordX A (f + (c + 1 + k)) = 1 - wordX F (c + 1 + k) at x
    rw [show a + k = f + (c + 1 + k) by dsimp [a]; omega]
    exact ⟨by omega, y⟩
  have ymem (k : Fin (m + 1)) : k ∈ gapS F 1 m ↔ wordY F (1 + k.val) = 1 := by
    have kl : k.val ≤ m := by have := k.isLt; omega
    simp [gapS, boundaryY, show 1 + k.val ≤ span F by omega]
  have ymem' (k : Fin (m + 1)) : k ∈ gapS A a m ↔ wordY A (a + k.val) = 1 := by
    have kl : k.val ≤ m := by have := k.isLt; omega
    simp [gapS, boundaryY, show a + k.val ≤ span A by omega]
  have xmem (k : Fin (m + 1)) : k ∈ gapP F 1 m ↔ wordX F (1 + k.val) = 1 := by
    have kl : k.val ≤ m := by have := k.isLt; omega
    simp [gapP, boundaryX, show 1 + k.val ≤ span F by omega]
  have xmem' (k : Fin (m + 1)) : k ∈ gapP A a m ↔ wordX A (a + k.val) = 1 := by
    have kl : k.val ≤ m := by have := k.isLt; omega
    simp [gapP, boundaryX, show a + k.val ≤ span A by omega]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro masks k hk
    let j : Fin (m + 1) := ⟨k, by omega⟩
    have e := show wordY F (1 + k) = 1 ↔ wordY A (a + k) = 1 by
      rw [← ymem j, masks, ymem']
    have yF := ((closedWord_wordX_wordY hF).binary_le (k := 1+k) (by omega)).2
    have yA := ((closedWord_wordX_wordY conn).binary_le (k := a+k) (by omega)).2
    rw [← (bits k hk).2]
    rcases yF with x | x <;> rcases yA with y | y <;> simp [x, y] at e ⊢
  · intro bits'
    ext k
    have kl : k.val ≤ m := by have := k.isLt; omega
    rw [ymem, ymem', (bits _ kl).2, bits' _ kl]
  · intro masks k hk
    let j : Fin (m + 1) := ⟨k, by omega⟩
    have e := show wordX F (1 + k) = 1 ↔ wordX A (a + k) = 1 by
      rw [← xmem j, masks, xmem']
    have xF := ((closedWord_wordX_wordY hF).binary_le (k := 1+k) (by omega)).1
    have xA := ((closedWord_wordX_wordY conn).binary_le (k := a+k) (by omega)).1
    rw [← (bits k hk).1]
    rcases xF with x | x <;> rcases xA with y | y <;> simp [x, y] at e ⊢
  · intro bits'
    ext k
    have kl : k.val ≤ m := by have := k.isLt; omega
    rw [xmem, xmem', (bits _ kl).1, bits' _ kl]

/-- The genuine neutral row supplies the entire private post fragment.
This gives a lawful mask even when the actual post fragment has a
different length. The preclosing cut is intentionally not asserted here. -/
theorem final_grade_three_wrap_private_stop {χ : Chart} {f : ℕ}
    (hχ : χ.IsProperLegal) (hf : χ.period = f)
    {R : Diagram} (hR : RowWords R (span χ.D)) (f2 : 2 ≤ f) :
    let A := χ.ω.compose R
    IsCut A (f - 1) ∧ IsCut A (f + χ.ω.width) ∧ IsCut A (2 * f - 1) := by
  dsimp only
  let A := χ.ω.compose R
  have J2 : 2 ≤ span χ.D := SkewGluing.two_le_span_of_two_le_card hχ.1 hχ.2.1
  have Jf : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have sp : span A = span χ.D * f + χ.ω.width := by
    rw [span_compose_nat hχ.2.2.2 hf hR.1, hR.2.1]
  have hh := heightB_row hR.1 hR.2.1 hR.y (j := 1) (by omega)
  change IsCut A (f - 1) ∧ IsCut A (f + χ.ω.width) ∧ IsCut A (2 * f - 1)
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
  · simpa only [zero_add, one_mul, heightB_zero] using
      heightB_compose_private hχ.2.2.2 hf f2 hR.1 (j := 0) (by rw [hR.2.1]; omega)
  · simpa only [one_mul, hh] using
      heightB_compose_head hχ.2.2.2 hf f2 hR.1 (j := 1) (by rw [hR.2.1]; omega)
  · simpa only [show (1 : ℕ) + 1 = 2 by decide, hh] using
      heightB_compose_private hχ.2.2.2 hf f2 hR.1 (j := 1) (by rw [hR.2.1]; omega)

/-- Compare one actual terminal response to the genuine neutral row in the
closing-port, matching-post subcase. The common stop is produced from the
physical mask and prefix agreement, not supplied as a neutral cut. -/
theorem final_grade_three_wrap_matching_heading {F P : Diagram} {D N f m : ℕ}
    (C : Cap F P D 0) (hF : IsConnectedSkew F) (hN : span F = N) (pitch : PitchStatement)
    {χ : Chart} (hχ : χ.IsProperLegal) (real : χ.IsChartOf P) (hf : χ.period = f)
    {R : Diagram} (hR : RowWords R (span χ.D))
    (c4 : 4 ≤ χ.ω.width) (fit : χ.ω.width + 1 + m < f)
    (M : WeakMask (χ.ω.width - 1)) (B : WeakMask m)
    (preS : M.S = gapS (χ.ω.compose R) f (χ.ω.width - 1))
    (preP : M.P = gapP (χ.ω.compose R) f (χ.ω.width - 1))
    (postS : B.S = gapS F 1 m) (postP : B.P = gapP F 1 m)
    (postWords : ∀ k ≤ m, wordX F (1 + k) = wordX F (χ.ω.width + 1 + k) ∧
      wordY F (1 + k) = wordY F (χ.ω.width + 1 + k))
    (loaded : kernelEntry hF hN (D + 1) (D - 2) =
      gradeThreeFiniteResponse M B (uS hF) (rightUnit hF))
    (left : ∀ k < f, coeff k (uS hF)⁻¹ =
      coeff k (uS (hχ.2.2.2.isConnectedSkew_compose hR.1))⁻¹)
    (right : ∀ k < f, coeff k (rightUnit hF)⁻¹ =
      coeff k (rightUnit (hχ.2.2.2.isConnectedSkew_compose hR.1))⁻¹) :
    let e := f + χ.ω.width
    kernelEntry hF hN (D + 1) (D - 2) =
      kernelEntry (hχ.2.2.2.isConnectedSkew_compose hR.1) rfl (e + 1) (e - 2) := by
  dsimp only
  let c := χ.ω.width
  let e := f + c
  let A := χ.ω.compose R
  let hA : IsConnectedSkew A := hχ.2.2.2.isConnectedSkew_compose hR.1
  have spanR := hR.2.1
  obtain ⟨_, J2, f2, _⟩ := chart_numbers hχ real hf
  have Jf : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have spA : span A = span χ.D * f + c := by
    rw [span_compose_nat hχ.2.2.2 hf hR.1, spanR]
  obtain ⟨base, middle, _⟩ := final_grade_three_wrap_private_stop hχ hf hR f2
  have endFit : e + 1 + m < span A := by dsimp [e, c]; omega
  have last := wrap_end_cut hA (by omega : 0 < f) base (by omega) M preS preP
  have postOrigin := final_grade_three_wrap_post_origin C hF pitch hχ real hf hR fit
  have ps : B.S = gapS A (e + 1) m := postS.trans (postOrigin.1.mpr (fun k hk => (postWords k hk).2))
  have pp : B.P = gapP A (e + 1) m := postP.trans (postOrigin.2.mpr (fun k hk => (postWords k hk).1))
  have before : IsCut A (e + 1 - 1) := by simpa using middle
  have stop := wrap_end_cut hA (by omega : 0 < e + 1) before endFit B ps pp
  have spanFpost : m + 1 < span F := by
    have sp := (chart_numbers hχ real hf).1
    have PD : span P = D := by simpa using C.span_P
    have DF : D < span F := by simpa using C.span_F
    omega
  have heat := final_grade_three_scalar_heat B hF spanFpost
    (fun k hk => by rw [postS]; exact mem_filter.mpr ⟨mem_univ _, by simpa [Nat.add_comm 1] using hk⟩)
    (fun k hk => by rw [postP] at hk; simpa [Nat.add_comm 1] using (mem_filter.mp hk).2)
  have coeffF : coeff 1 (uS hF)⁻¹ = -uA hF 1 := by
    have inv0 : constantCoeff (uS hF)⁻¹ = 1 := by
      rw [PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one]
    have eq := congrArg (coeff 1) (PowerSeries.inv_mul_cancel (uS hF) (constantCoeff_uS hF))
    rw [PowerSeries.coeff_one_mul, inv0, constantCoeff_uS_one, mul_one,
      SkewExistenceAyb.coeff_uS, PowerSeries.coeff_one, ite_eq_right one_ne_zero] at eq
    linear_combination eq
  let M' := gapMask hA (show 0 < f by omega) base last
  let B' := gapMask hA (show 0 < e + 1 by omega) before stop
  have eqM : M'.inverse = M.inverse := inverse_congr preS.symm preP.symm
  have eqB : B'.inverse = B.inverse := inverse_congr ps.symm pp.symm
  have heat' : (B'.inverse *ᵥ gradeThreeScalarHeat m) 0 = coeff 1 (uS hA)⁻¹ := by
    rw [eqB, heat, ← left 1 (by omega), coeffF]
  have ref := final_grade_three_wrap_loaded_at_cuts hA rfl
    (by omega : 0 < f) (by omega : 1 ≤ c - 1) (show f + (c - 1) + 1 = e by omega)
    base last middle stop endFit
  change _ = gradeThreeFiniteResponse M' B' (uS hA) (rightUnit hA) +
    gradeThreeBack hA rfl (by omega : e + 1 ≤ span A) 1 *
      ((B'.inverse *ᵥ gradeThreeScalarHeat m) 0 - coeff 1 (uS hA)⁻¹) at ref
  rw [heat', sub_self, mul_zero, add_zero] at ref
  have mtransfer : gradeThreeFiniteResponse M' B' (uS hA) (rightUnit hA) =
      gradeThreeFiniteResponse M B (uS hA) (rightUnit hA) := by
    unfold gradeThreeFiniteResponse gradeThreeTailVector
    dsimp only
    rw [eqM, eqB]
  rw [loaded, ref, mtransfer]
  exact final_grade_three_finite_units M B (fun k hk => left k (by omega))
    (fun k hk => right k (by omega))

/-- Compare a genuine chart to a genuine row of the same length by using a
longer row as a common strip. All proper nongrid log rows and the inverse
unit strictly below the pitch are preserved. -/
theorem final_grade_three_wrap_same_row {P : Diagram} {χ : Chart} {f : ℕ}
    (hP : IsConnectedSkew P) (hc : χ.IsProperLegal) (real : χ.IsChartOf P)
    (hf : χ.period = f) (f3 : 3 < f) (pitch : PitchStatement)
    {R : Diagram} (hR : RowWords R (span χ.D)) :
    let hA := hc.2.2.2.isConnectedSkew_compose hR.1
    (∀ k < f, coeff k (uS hP)⁻¹ = coeff k (uS hA)⁻¹) ∧
    ∀ i < span χ.D * f, ¬ f ∣ i → coeff i (zlog hP) = coeff i (zlog hA) := by
  dsimp only
  let J := span χ.D
  let A := χ.ω.compose R
  let χR : Chart := ⟨R, χ.ω⟩
  let hA : IsConnectedSkew A := hc.2.2.2.isConnectedSkew_compose hR.1
  obtain ⟨spP, J2, f2, _⟩ := chart_numbers hc real hf
  have hcR : χR.IsProperLegal :=
    ⟨hR.1, (show 2 ≤ span R by rwa [hR.2.1]).trans Finset.card_image_le, hc.2.2.1, hc.2.2.2⟩
  have realR : χR.IsChartOf A := ⟨0, translate_zero.symm⟩
  have hfR : χR.period = f := hf
  obtain ⟨s, t, phase, _, _, _, _, _⟩ := exists_phases_of_charts pitch hc hc rfl real real hf hP hP rfl
  let L := J + 1
  obtain ⟨Rbig, hBig⟩ := exists_rowWords (n := L) (by dsimp [L]; omega)
  have LP : span χ.D < L := by dsimp [L, J]; omega
  have LR : span χR.D < L := by change span R < L; rw [hR.2.1]; exact LP
  obtain ⟨a, uP⟩ := final_neutral_grade_three_actual_strip hP hc real hf f3 LP phase hBig
  obtain ⟨b, uR⟩ := final_neutral_grade_three_actual_strip hA hcR realR hfR f3 LR phase hBig
  refine ⟨fun k hk => ?_, ?_⟩
  · have e := uP k (by omega)
    have e' := uR k (by omega)
    simp only [ite_eq_right (not_le.mpr hk), sub_zero] at e e'
    exact e.trans e'.symm
  obtain ⟨l, stripP⟩ := exists_outerStrip hc.2.2.2 hf f2 phase hBig hc.1 rfl LP
  obtain ⟨l', stripR⟩ := exists_outerStrip hc.2.2.2 hf f2 phase hBig hR.1 hR.2.1 LP
  have sameInput : uA hP = uA (hc.2.2.2.isConnectedSkew_compose hc.1) :=
    (uA_congr _ hP ((span_compose_nat hc.2.2.2 hf hc.1).trans spP.symm)
      (fun _ hk => words_of_isTranslate (hc.2.2.2.isConnectedSkew_compose hc.1) real hk)).symm
  have sameLog : zlog hP = zlog (hc.2.2.2.isConnectedSkew_compose hc.1) := by
    rw [zlog_eq_zl, zlog_eq_zl, uS, uS, sameInput]
  intro i hi off
  rw [sameLog, coeff_zlog_split hc.2.2.2 hf (by omega) stripP hc.1 rfl hi,
    coeff_zlog_split hc.2.2.2 hf (by omega) stripR hR.1 hR.2.1 hi, ite_eq_right off, ite_eq_right off]

private theorem wrap_same_diagram_log {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (e : A = B) : zlog hA = zlog hB := by
  subst B
  rfl

private theorem wrap_same_diagram_input {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (e : A = B) : uA hA = uA hB := by
  subst B
  rfl

private theorem wrap_forward_unit {U V : PowerSeries HField}
    (u0 : constantCoeff U ≠ 0) (v0 : constantCoeff V ≠ 0) (iv : Agree 3 U⁻¹ V⁻¹) :
    Agree 3 U V := by
  have m := Agree.mul iv (fun _ _ => rfl : Agree 3 (U * V) (U * V))
  have e₁ : U⁻¹ * (U * V) = V := by rw [← mul_assoc, PowerSeries.inv_mul_cancel _ u0, one_mul]
  have e₂ : V⁻¹ * (U * V) = U := by
    rw [mul_comm U V, ← mul_assoc, PowerSeries.inv_mul_cancel _ v0, one_mul]
  rw [e₁, e₂] at m
  exact fun k hk => (m k hk).symm

/-- Width-corrected neutral reference on the actual attached opposite cap.
The paired neutral diagram is a real turn, and its raw entry at `f+c+1`
agrees with the fitted ambient entry. This does not assume a transferred
post mask or a comparison from the crossing output `D+1`. -/
theorem final_grade_three_wrap_fitted_raw_reference {F G P Zs : Diagram} {N D f s : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (chP : χ.IsChartOf P) (chZ : ψ.IsChartOf Zs)
    (hf : χ.period = f) (hf' : ψ.period = f)
    (mark : ψ.ω = χ.ω.rotate) (outer : span ψ.D = span χ.D)
    {R : Diagram} (hR : RowWords R (span χ.D))
    (c4 : 4 ≤ χ.ω.width) (cf : χ.ω.width + 4 ≤ f) (s3 : 3 < s)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (sD : s < D)
    (early : ∀ j, 0 < j → j < s →
      coeff j (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0) :
    let e := f + χ.ω.width
    ∃ H : Coequal (χ.ω.compose R) (rotate (χ.ω.compose R)) (span (χ.ω.compose R)),
      ent C.pair.turn.xM (e + 1) (N - (e - 2)) =
        ent H.xM (e + 1) (span (χ.ω.compose R) - (e - 2)) := by
  dsimp only
  let c := χ.ω.width
  let e := f + c
  let A := χ.ω.compose R
  let hA : IsConnectedSkew A := hχ.2.2.2.isConnectedSkew_compose hR.1
  let H : Coequal A (rotate A) (span A) :=
    ⟨hA, isConnectedSkew_rotate hA, (cellSchur_rotate A).symm, rfl⟩
  let Z : Coequal P Zs D := Induction.CapRead.capPair C
  have f3 : 3 < f := by omega
  obtain ⟨sp, J2, _, _⟩ := chart_numbers hχ chP hf
  have Jf : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  rw [Z.span_left] at sp
  have spA : span A = span χ.D * f + c := by
    rw [span_compose_nat hχ.2.2.2 hf hR.1, hR.2.1]
  have hR' : RowWords (rotate R) (span ψ.D) := outer.symm ▸ final_neutral_grade_three_row_turn hR
  have turn : rotate A = ψ.ω.compose (rotate R) := by
    change rotate (χ.ω.compose R) = _
    rw [mark]
    exact (MarkedInner.rotate_compose hR.1.2.1 χ.ω).symm
  have iFit : e + 1 < span χ.D * f := by dsimp [e, c]; omega
  have off : ¬ f ∣ e + 1 := by
    intro d
    have dv := Nat.dvd_sub d (dvd_refl f)
    rw [show e + 1 - f = c + 1 by dsimp [e]; omega] at dv
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) dv
  obtain ⟨invL, logsL⟩ := final_grade_three_wrap_same_row C.left hχ chP hf f3 pitch hR
  obtain ⟨invR, logsR⟩ := final_grade_three_wrap_same_row C.right hψ chZ hf' f3 pitch hR'
  have lp := logsL _ iFit off
  have lz := logsR _ (by rwa [outer]) off
  have neutralUnits : Agree 3 (wS C.left) (wS hA) := by
    let K : Coequal P (rotate Zs) D := (cap_input C).1
    have lag := (final_cap_input_lag_of_quotient K.left K.right K.span_left K.span_right
      (by omega : 0 < s) sD early top).1.rotate K.left K.right K.schur
    have xi := wrap_same_diagram_input (isConnectedSkew_rotate (isConnectedSkew_rotate C.right))
      C.right rotate_rotate
    have l : Agree 3 (uS C.left) (uS hA) :=
      wrap_forward_unit (constantCoeff_uS _) (constantCoeff_uS _) (fun k hk => invL k (by omega))
    have r : Agree 3 (uS C.right) (uS H.right) := by
      apply wrap_forward_unit (constantCoeff_uS _) (constantCoeff_uS _)
      intro k hk
      have eq := wrap_same_diagram_input H.right (hψ.2.2.2.isConnectedSkew_compose hR'.1) turn
      have ueq : uS H.right = uS (hψ.2.2.2.isConnectedSkew_compose hR'.1) := by
        unfold uS
        rw [eq]
      rw [ueq]
      exact invR k (by omega)
    have lr : Agree 3 (uS (isConnectedSkew_rotate C.left)) (uS C.right) := by
      intro k hk
      have e := lag.agree k (by omega)
      rw [xi] at e
      rw [SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
      exact e.symm
    exact Agree.mul l (fun k hk => (lr k hk).trans (r k hk))
  have lz' : coeff (e + 1) (zlog C.right) = coeff (e + 1) (zlog H.right) := by
    rw [wrap_same_diagram_log H.right (hψ.2.2.2.isConnectedSkew_compose hR'.1) turn]
    exact lz
  have log : logRow Z.left Z.right (e + 1) = logRow H.left H.right (e + 1) := by
    unfold logRow
    change (coeff (e + 1) (zlog C.right) - coeff (e + 1) (zlog C.left)) / (↑(e + 1) : HField) =
      (coeff (e + 1) (zlog H.right) - coeff (e + 1) (zlog hA)) / ↑(e + 1)
    rw [lp, lz']
  have DN : D ≤ N := by have := C.room; omega
  have lower : ∀ b, e + 1 + b < D → ent Z.xM (e + 1) b = 0 := by
    intro b hb
    rw [show b = D - (D - b) by omega,
      final_large_lag_opposite_entry C (s := s) (by omega) (Nat.sub_le _ _) (by omega) below units]
    exact below _ _ (by omega)
  have raw := final_neutral_grade_three_raw_reference Z H (I := e + 1)
    (by dsimp [e, c]; omega) (by omega) (by omega) log neutralUnits lower
  have rfit : e - 2 < D := by omega
  have ambient := final_large_lag_opposite_entry C (i := e + 1) (v := e - 2)
    (by omega) rfit.le (by omega) below units
  rw [show D - (e - 2) = D - (e + 1) + 3 by omega] at ambient
  rw [show span A - (e + 1) + 3 = span A - (e - 2) by omega] at raw
  exact ⟨H, ambient.symm.trans raw⟩

private theorem wrap_entry_difference {A B : Diagram} {N i j : ℕ}
    (H : Coequal A B N) (hi : i < N) (hj : j < N) (j0 : 0 < j) :
    ent H.xM i (N - j) =
      kernelEntry H.right H.span_right i j - kernelEntry H.left H.span_left i j := by
  unfold kernelEntry Coequal.xM
  rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
    ent_of_lt _ (by omega) (by omega), Matrix.sub_apply]

/-- Pay the unaligned wrap when both *physical* heading comparisons hold
on the same genuine row and its turn. The fitted reference is not a
third comparison hypothesis: its raw equality is derived above. -/
theorem final_grade_three_wrap_paired {F G P Zs : Diagram} {N D f s : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (chP : χ.IsChartOf P) (chZ : ψ.IsChartOf Zs)
    (hf : χ.period = f) (hf' : ψ.period = f)
    (mark : ψ.ω = χ.ω.rotate) (outer : span ψ.D = span χ.D)
    {R : Diagram} (hR : RowWords R (span χ.D))
    (c4 : 4 ≤ χ.ω.width) (cf : χ.ω.width + 4 ≤ f) (s3 : 3 < s)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (sD : s < D)
    (early : ∀ j, 0 < j → j < s →
      coeff j (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (fit : D + 1 < N) :
    let e := f + χ.ω.width
    let hA := hχ.2.2.2.isConnectedSkew_compose hR.1
    kernelEntry C.pair.left C.pair.span_left (D + 1) (D - 2) =
      kernelEntry hA rfl (e + 1) (e - 2) →
    kernelEntry C.pair.turn.right C.pair.turn.span_right (D + 1) (D - 2) =
      kernelEntry (isConnectedSkew_rotate hA) span_rotate (e + 1) (e - 2) →
    ent C.pair.turn.xM (D + 1) (N - (D - 2)) =
      ent C.pair.turn.xM (e + 1) (N - (e - 2)) := by
  dsimp only
  intro hF hG
  obtain ⟨H, hRef⟩ := final_grade_three_wrap_fitted_raw_reference C pitch hχ hψ chP chZ
    hf hf' mark outer hR c4 cf s3 below units sD early top
  have sp := (chart_numbers hχ chP hf).1
  have PD : span P = D := by simpa using C.capF.span_P
  obtain ⟨_, J2, _, _⟩ := chart_numbers hχ chP hf
  have Jf : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have spanA := span_compose_nat hχ.2.2.2 hf hR.1
  rw [hR.2.1] at spanA
  rw [hRef, wrap_entry_difference C.pair.turn fit (by omega) (by omega),
    wrap_entry_difference H (by omega) (by omega) (by omega)]
  exact congrArg₂ (· - ·) hG hF

end SkewExistenceAyb.CyclicPass
