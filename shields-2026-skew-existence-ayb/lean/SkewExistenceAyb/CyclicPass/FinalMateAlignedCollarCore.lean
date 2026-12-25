/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateGradeFourPost
import SkewRestorationClock.Grid.Gridded

/-! Uniform endpoint weights for the aligned collar, with the first
non-initial outgoing row kept as its own physical check. -/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Grids
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Clocks.StripRows SkewExistenceAyb.Forces SkewExistenceAyb.ForceInputs
  SkewExistenceAyb.Shifted SkewExistenceAyb.History
open PowerSeries (coeff constantCoeff coeff_zero_eq_constantCoeff_apply)

/-- The genuine preceding tape after left normalization. At outgoing
row `i` it uses the first `i` entries of the tape, rather than just
column-solve entry zero. -/
noncomputable def alignedLeadingTape {w : ℕ} (M : WeakMask w) (U V : PowerSeries HField) (j : ℕ) :
    Fin (w + 1) → HField := toep w U⁻¹ *ᵥ postCutTape M V j

/-- The strict load on the post cut interval. The coefficient of the
opening scalar is omitted here and must be paid by its initial mask. -/
noncomputable def alignedPostLoad {w m : ℕ} (M : WeakMask w) (V : PowerSeries HField) (j : ℕ) :
    Fin (m + 1) → HField := fun k => coeff (k.val + j + 1) V⁻¹ -
      ∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) hS * postCutTape M V j x

/-- The same cut response, read at local post position `k=i-1`. -/
noncomputable def alignedCutResponse {w m : ℕ} (M : WeakMask w) (B : WeakMask m)
    (U V : PowerSeries HField) (j : ℕ) (k : Fin (m + 1)) : HField :=
  0 - (∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) U⁻¹ * postCutTape M V j x) -
    (toep m U⁻¹ *ᵥ (B.inverse *ᵥ alignedPostLoad M V j)) k

private theorem toep_row_congr {w : ℕ} {U V : PowerSeries HField} (x : Fin (w + 1))
    (ag : ∀ d ≤ x.val, coeff d U = coeff d V) (a : Fin (w + 1) → HField) :
    (toep w U *ᵥ a) x = (toep w V *ᵥ a) x := by
  change (∑ k, toep w U x k * a k) = ∑ k, toep w V x k * a k
  exact sum_congr rfl fun k _ => by
    simp only [toep, of_apply]
    split_ifs
    · rw [ag _ (Nat.sub_le _ _)]
    · rfl

private theorem toep_zero_row {m : ℕ} (U : PowerSeries HField) (h0 : coeff 0 U = 1)
    (a : Fin (m + 1) → HField) : (toep m U *ᵥ a) 0 = a 0 := by
  change (∑ k : Fin (m + 1), toep m U 0 k * a k) = _
  rw [sum_eq_single 0]
  · rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self, h0, one_mul]
  · intro j _ ne
    rw [toep, of_apply, ite_eq_right (fun h => ne (le_antisymm h (Fin.zero_le _))), zero_mul]
  · simp

/-- This new row parameter extends, rather than replaces, the checked
first-post response. The incoming offset is already arbitrary there. -/
theorem alignedCutResponse_zero {w m : ℕ} (M : WeakMask w) (B : WeakMask m)
    (U V : PowerSeries HField) (j : ℕ) (h0 : coeff 0 U⁻¹ = 1) :
    alignedCutResponse M B U V j 0 = postCutResponse M B U V j := by
  unfold alignedCutResponse postCutResponse
  rw [toep_zero_row _ h0]
  simp only [Fin.val_zero, zero_add]
  rfl

/-- The uniform first-coarse-factor correction. Put `i=k+1`, `j=z-i` and
`w=f-2`. The two strip endpoint debts both multiply the genuinely
normalized leading tape at `k`. The right load is corrected on exactly
its last `j` slots, and the left preopening sum on its first `i` slots. -/
theorem final_aligned_collar_endpoint_debt {w j : ℕ} (M : WeakMask w) (k : Fin (w + 1))
    (jw : j ≤ w + 1) {U U₀ V V₀ : PowerSeries HField} {α β : HField}
    (left : ∀ d ≤ w + 2 + k.val, coeff d U⁻¹ = coeff d U₀⁻¹ -
      if w + 2 ≤ d then α * coeff (d - (w + 2)) U₀⁻¹ else 0)
    (right : ∀ d ≤ w + j + 1, coeff d V⁻¹ = coeff d V₀⁻¹ -
      if w + 2 ≤ d then β * coeff (d - (w + 2)) V₀⁻¹ else 0) :
    alignedCutResponse M M U V j k - alignedCutResponse M M U₀ V₀ j k =
      (α + β) * alignedLeadingTape M U₀ V₀ j k := by
  let τ := postCutTape M V₀ j
  have sameTape : postCutTape M V j = τ := by
    apply postCutTape_congr M jw
    intro d hd
    rw [right d (by omega), ite_eq_right (by omega), sub_zero]
  let past (P : PowerSeries HField) := ∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) P⁻¹ * τ x
  have pEq : past U - past U₀ = -α * alignedLeadingTape M U₀ V₀ j k := by
    unfold past alignedLeadingTape
    rw [← sum_sub_distrib, mulVec, dotProduct, mul_sum]
    apply sum_congr rfl
    intro x _
    have xl := x.isLt
    rw [left _ (by omega)]
    by_cases fit : x ≤ k
    · have val := Fin.le_def.mp fit
      rw [ite_eq_left (by omega), toep, of_apply, ite_eq_left fit,
        show k.val + (w + 2 - x.val) - (w + 2) = k.val - x.val by omega]
      ring
    · have val : ¬ x.val ≤ k.val := fun h => fit (Fin.le_def.mpr h)
      rw [ite_eq_right (by omega), toep, of_apply, ite_eq_right fit, sub_zero, sub_self, zero_mul, mul_zero]
  let tv : Fin (w + 1) → HField := fun q =>
    if w + 1 - j ≤ q.val then coeff (q.val - (w + 1 - j)) V₀⁻¹ else 0
  have load : alignedPostLoad (m := w) M V j - alignedPostLoad (m := w) M V₀ j = (-β) • tv := by
    funext q
    have ql := q.isLt
    unfold alignedPostLoad
    dsimp only [tv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [sameTape, right _ (by omega)]
    by_cases fit : w + 1 - j ≤ q.val
    · rw [ite_eq_left fit, ite_eq_left (by omega),
        show q.val + j + 1 - (w + 2) = q.val - (w + 1 - j) by omega]
      ring
    · rw [ite_eq_right fit, ite_eq_right (by omega)]
      ring
  have leftLow : ∀ d ≤ k.val, coeff d U⁻¹ = coeff d U₀⁻¹ := by
    intro d hd
    have := k.isLt
    rw [left d (by omega), ite_eq_right (by omega), sub_zero]
  have outEq : (toep w U⁻¹ *ᵥ (M.inverse *ᵥ alignedPostLoad M V j)) k -
      (toep w U₀⁻¹ *ᵥ (M.inverse *ᵥ alignedPostLoad M V₀ j)) k =
        -β * alignedLeadingTape M U₀ V₀ j k := by
    rw [toep_row_congr k leftLow, ← Pi.sub_apply, ← mulVec_sub, ← mulVec_sub, load,
      mulVec_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  unfold alignedCutResponse
  rw [sameTape]
  change 0 - past U - _ - (0 - past U₀ - _) = _
  linear_combination -pEq - outEq

/-- At the disputed row `i=2,z=5` the correction needs the normalized
sum of the first two tape entries, not a bare equality of the second
input value. Right endpoint order is still `f+2` (`j=3`). -/
theorem final_aligned_collar_two_five_tape {w : ℕ} (M : WeakMask w) (U V : PowerSeries HField)
    (w2 : 2 ≤ w) (u0 : coeff 0 U⁻¹ = 1) :
    alignedLeadingTape M U V 3 ⟨1, by omega⟩ =
      coeff 1 U⁻¹ * postCutTape M V 3 0 + postCutTape M V 3 ⟨1, by omega⟩ := by
  unfold alignedLeadingTape
  change (∑ x : Fin (w + 1), toep w U⁻¹ ⟨1, by omega⟩ x * postCutTape M V 3 x) = _
  let b : Fin (w + 1) := ⟨1, by omega⟩
  have h : (∑ x : Fin (w + 1), toep w U⁻¹ b x * postCutTape M V 3 x) =
      ∑ x ∈ ({0, b} : Finset (Fin (w + 1))), toep w U⁻¹ b x * postCutTape M V 3 x := by
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    have big : b < x := by
      have z : x.val ≠ 0 := fun e => hx (by rw [show x = (0 : Fin (w + 1)) from Fin.ext e]; simp)
      have o : x.val ≠ 1 := fun e => hx (by rw [show x = b from Fin.ext e]; simp)
      change 1 < x.val
      omega
    rw [toep, of_apply, ite_eq_right (not_le.mpr big), zero_mul]
  change (∑ x, toep w U⁻¹ b x * postCutTape M V 3 x) = _
  have hb : (0 : Fin (w + 1)) ∉ ({b} : Finset _) := by
    simp only [mem_singleton]; intro e; have := congrArg Fin.val e; change 0 = 1 at this; omega
  have z₀ : toep w U⁻¹ b 0 = coeff 1 U⁻¹ := by
    rw [toep, of_apply, ite_eq_left (Fin.zero_le _)]
    rfl
  have z₁ : toep w U⁻¹ b b = 1 := by rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self, u0]
  rw [h, sum_insert hb, sum_singleton, z₀, z₁, one_mul]

private theorem alignedLeadingTape_congr {w j : ℕ} (M : WeakMask w) {U U' V V' : PowerSeries HField}
    (k : Fin (w + 1)) (jw : j ≤ w + 1)
    (l : ∀ d ≤ k.val, coeff d U⁻¹ = coeff d U'⁻¹)
    (r : ∀ d < j, coeff d V⁻¹ = coeff d V'⁻¹) :
    alignedLeadingTape M U V j k = alignedLeadingTape M U' V' j k := by
  unfold alignedLeadingTape
  rw [postCutTape_congr M jw r, toep_row_congr k l]

/-- The normalized leading tape entry is the negative of the real kernel
entry inside the initial private block. This identifies the independent
second tape value at `i=2,j=3` without splitting it into two false raw
period claims. -/
theorem final_aligned_collar_leading_tape_entry {A : Diagram} {N f j : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (f2 : 2 ≤ f)
    (fit : f < N) (jf : j ≤ f - 1) (cut : IsCut A 0) (last : IsCut A (f - 1))
    (k : Fin (f - 2 + 1)) :
    alignedLeadingTape (gapMask hA (s := 1) (n := f - 2) (by decide)
      (by simpa using cut) (by rwa [show 1 + (f - 2) = f - 1 by omega]))
      (uS hA) (rightUnit hA) j k = -kernelEntry hA hN (1 + k.val) (f - j) := by
  let y := f - j
  let w := f - 2
  let M := gapMask hA (show 0 < 1 by decide) (by simpa using cut)
    (show IsCut A (1 + w) by rwa [show 1 + w = f - 1 by dsimp [w]; omega])
  let z (r : ℕ) : HField := if hr : r < N + 1 then colSol hA hN y ⟨r, hr⟩ else 0
  have read (x : Fin (N + 1)) : z x.val = colSol hA hN y x := by
    dsimp only [z]
    rw [dite_eq_left x.isLt]
  have zr (q : Fin (w + 1)) : z (1 + q.val) = postCutTape M (rightUnit hA) j q := by
    have ql := q.isLt
    have eq := colSol_block hA hN (t := 1) (n := w) (p := j) (by decide)
      (by simpa using cut) (by rwa [show 1 + w = f - 1 by dsimp [w]; omega])
      (by dsimp [w]; omega) (by dsimp [w]; omega) q
    rw [show z (1 + q.val) = colSol hA hN y ⟨1 + q.val, by dsimp [w] at *; omega⟩ from
      read ⟨1 + q.val, by dsimp [w] at *; omega⟩, show y = 1 + w + 1 - j by dsimp [y, w]; omega, eq]
    simp only [postCutTape, M, PowerSeries.coeff_mul_X_pow']
  have zero : z 0 = 0 := by
    rw [show z 0 = colSol hA hN y (0 : Fin (N + 1)) from read 0]
    exact colSol_eq_zero_of_cut hA hN cut (by dsimp [y]; omega) 0 le_rfl
  have zv : colSol hA hN y = fun q : Fin (N + 1) => z q.val := funext fun q => (read q).symm
  have kl := k.isLt
  rw [kernelEntry_eq hA hN (by dsimp [w] at *; omega) (by omega), neg_neg]
  change alignedLeadingTape M (uS hA) (rightUnit hA) j k =
    (toep N (uS hA)⁻¹ *ᵥ colSol hA hN y) ⟨1 + k.val, by dsimp [w] at *; omega⟩
  rw [zv, toep_split (s := 1) (m := w) _ _ (by dsimp [w]; omega) k]
  have left : (∑ r ∈ Icc 1 1, coeff (k.val + r) (uS hA)⁻¹ * z (1 - r)) = 0 := by
    rw [Icc_self, sum_singleton, Nat.sub_self, zero, mul_zero]
  rw [left, zero_add, show (fun q : Fin (w + 1) => z (1 + q.val)) = postCutTape M (rightUnit hA) j from funext zr]
  rfl

private theorem tape_two_eq {w : ℕ} (M : WeakMask w) (V : PowerSeries HField)
    (w1 : 1 ≤ w) (v0 : coeff 0 V⁻¹ = 1) :
    postCutTape M V 2 = gradeThreeTailVector M V := by
  funext x
  let a : Fin (w + 1) := ⟨w - 1, by omega⟩
  let b : Fin (w + 1) := Fin.last w
  have ab : a ≠ b := fun e => by have := congrArg Fin.val e; dsimp [a,b] at *; omega
  have ba := ab.symm
  have chars (k : Fin (w + 1)) :
      (if w + 1 - 2 ≤ k.val then coeff (k.val - (w + 1 - 2)) V⁻¹ else 0) =
        (if k = a then 1 else 0) + (if k = b then coeff 1 V⁻¹ else 0) := by
    have kl := k.isLt
    by_cases u : k = a
    · subst k
      rw [ite_eq_left rfl, ite_eq_right ab, add_zero]
      rw [show a.val = w + 1 - 2 by dsimp [a]; omega, ite_eq_left le_rfl, Nat.sub_self, v0]
    · by_cases v : k = b
      · subst k
        rw [ite_eq_right ba, ite_eq_left rfl, zero_add, ite_eq_left (by dsimp [b]; omega),
          show b.val - (w + 1 - 2) = 1 by dsimp [b]; omega]
      · have n₁ : k.val ≠ w - 1 := fun h => u (Fin.ext h)
        have n₂ : k.val ≠ w := fun h => v (Fin.ext h)
        rw [ite_eq_right u, ite_eq_right v, add_zero, ite_eq_right (by omega)]
  change (∑ k, M.inverse x k * _) = M.inverse x a + coeff 1 V⁻¹ * M.inverse x b
  simp only [chars, mul_add, sum_add_distrib, mul_ite, mul_zero, mul_one, sum_ite_eq', mem_univ, ite_true]
  ring

/-- The order-three and order-four response formulas are actual
specializations of the same normalized-tape rule. The order-three bridge
identifies its earlier two-column convention explicitly. -/
theorem final_aligned_collar_initial_specializations {w : ℕ} (M : WeakMask w)
    (U V : PowerSeries HField) (w1 : 1 ≤ w) (u0 : coeff 0 U⁻¹ = 1) (v0 : coeff 0 V⁻¹ = 1) :
    (alignedCutResponse M M U V 2 0 = gradeThreeFiniteResponse M M U V ∧
      alignedLeadingTape M U V 2 0 = gradeThreeTailVector M V 0) ∧
    (alignedCutResponse M M U V 3 0 = postCutResponse M M U V 3 ∧
      alignedLeadingTape M U V 3 0 = postCutTape M V 3 0) := by
  have le₂ := alignedCutResponse_zero M M U V 2 u0
  have le₃ := alignedCutResponse_zero M M U V 3 u0
  have e := tape_two_eq M V w1 v0
  refine ⟨⟨?_, ?_⟩, le₃, toep_zero_row _ u0 _⟩
  · rw [le₂]
    unfold postCutResponse gradeThreeFiniteResponse
    dsimp only
    rw [e]
  · unfold alignedLeadingTape
    rw [toep_zero_row _ u0, e]

/-- Both actual cap headings have equal normalized leading tape at any
fitted upper position of the initial private block. No earlier profile
is used at an unfitted entry. -/
theorem final_aligned_collar_cap_tapes {F G P Zs : Diagram} {N D s f j : ℕ}
    (C : CapData F G P Zs N D 0) (f2 : 2 ≤ f) (fD : f < D) (jf : j ≤ f - 1)
    (k : Fin (f - 2 + 1)) (upper : 1 + k.val + j < f)
    (P0 : IsCut P 0) (Z0 : IsCut Zs 0) (Pc : IsCut P (f - 1)) (Zc : IsCut Zs (f - 1))
    (s0 : 0 < s) (sD : s < D) (js : j ≤ s)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (early : ∀ r, 0 < r → r < s → coeff r (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0) :
    alignedLeadingTape (gapMask C.left (s := 1) (n := f - 2) (by decide)
      (by simpa using P0) (by rwa [show 1 + (f - 2) = f - 1 by omega]))
      (uS C.left) (uS C.right) j k =
    alignedLeadingTape (gapMask C.right (s := 1) (n := f - 2) (by decide)
      (by simpa using Z0) (by rwa [show 1 + (f - 2) = f - 1 by omega]))
      (uS C.right) (uS C.left) j k := by
  let K : Coequal P (rotate Zs) D := (cap_input C).1
  let T : Coequal P Zs D := Induction.CapRead.capPair C
  obtain ⟨lag, _, _⟩ := final_cap_input_lag_of_quotient K.left K.right K.span_left K.span_right
    s0 sD early top
  have rt := lag.rotate K.left K.right K.schur
  have agL : Agree (j - 1) (uS C.right) (rightUnit C.left) := by
    rw [rightUnit, ← rotate_rotate_uS C.right]
    intro t ht
    rw [SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
    exact rt.agree t (by omega)
  have agR : Agree (j - 1) (uS C.left) (rightUnit C.right) := by
    intro t ht
    rw [rightUnit, SkewExistenceAyb.coeff_uS, SkewExistenceAyb.coeff_uS]
    exact (lag.agree t (by omega)).symm
  have li := agL.inv (constantCoeff_uS _) (constantCoeff_uS _)
  have ri := agR.inv (constantCoeff_uS _) (constantCoeff_uS _)
  rw [alignedLeadingTape_congr _ k (by omega) (fun _ _ => rfl) (fun t ht => li t (by omega)),
    alignedLeadingTape_congr _ k (by omega) (fun _ _ => rfl) (fun t ht => ri t (by omega)),
    final_aligned_collar_leading_tape_entry C.left T.span_left f2 fD jf P0 Pc,
    final_aligned_collar_leading_tape_entry C.right T.span_right f2 fD jf Z0 Zc]
  have one : ∀ t < 1, coeff t (wS C.left) = coeff t (wS C.pair.left) := by
    intro t ht
    rw [show t = 0 by omega, coeff_wS, coeff_wS]
    simp [pairedW, uA_zero]
  have NZ : D ≤ N := by have := C.room; omega
  have eq := final_large_lag_opposite_entry C (s := 1) (i := 1 + k.val) (v := f - j)
    (by omega) (by omega) (by omega) below one
  rw [below (1 + k.val) (N - (f - j)) (by omega)] at eq
  have eq' : kernelEntry C.right T.span_right (1 + k.val) (f - j) -
      kernelEntry C.left T.span_left (1 + k.val) (f - j) = 0 := by
    unfold kernelEntry
    change ent T.xM (1 + k.val) (D - (f - j)) = 0 at eq
    unfold Coequal.xM at eq
    rw [ent_of_lt _ (by omega) (by omega), Matrix.sub_apply] at eq
    rwa [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega)]
  exact congrArg Neg.neg (sub_eq_zero.mp eq').symm

/-- Under the actual forbidden-cost prefix, read through the genuine item
containing the outgoing row. A one-letter first item is not silently
treated as though it contained the next row. -/
theorem final_aligned_collar_post_window {F G : Diagram} {N p n D i c : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p)
    (D0 : 0 < D) (i0 : 0 < i) (iD : i < D) (in' : i ≤ n) (fit : D + i ≤ N)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ k < D, uA h.left k = uA h.right k) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (forbid : ∀ k, 0 < k → k ≤ i → ¬ periodLCM (fun z => listPeriod (W z)) (n - k) ∣ k)
    (ic : i ≤ c) (initial : IsCut F c) :
    ∃ m, i ≤ m + 1 ∧ m + 1 ≤ c ∧ IsCut F (1 + m) ∧ IsCut F (D + 1 + m) ∧
      gapS F (D + 1) m = gapS F 1 m ∧ gapP F (D + 1) m = gapP F 1 m := by
  classical
  have N0 : 0 < N := by omega
  have pLe := Nat.le_of_dvd N0 pN
  obtain ⟨pivot, last⟩ := small_regular_pivot h D0 (by omega) (by omega) low ne φ0 φ1 strict
  obtain ⟨vis, far⟩ := final_direct_lag_marker_strips pN Dp iD hD minimum strict
  obtain ⟨_, rows⟩ := final_direct_lag_prefix h D0 pN Dp two fit iD in' hD low ne φ0 φ1
    periodP strict minimum forbid
  obtain ⟨e, A, hA, ef, eF, _, spA, mask, lit, _, RD, _, ratio⟩ :=
    LagMarker.lag_polynomial_union h (J₀ := 0) (δ := i) D0 D0 iD low ne φ0 φ1
      (by simpa using vis) (by simpa using pivot) (by simpa using last) (by simpa using far)
  have d0 : coeff D (uS h.right * (uS h.left)⁻¹) ≠ 0 := by
    rw [RD]
    exact sub_ne_zero.mpr ne.symm
  have ag : Agree i (uS hA) (uS h.left) := by
    have R : Agree i (uS hA * (uS h.left)⁻¹) 1 := by
      intro j ji
      by_cases j0 : j = 0
      · subst j
        simp [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, constantCoeff_uS_one]
      have z := zlog_sub h D0 low (D + j) (by omega)
      have zrow := (h.row_eq_zero_iff (i := D + j) (by omega) (by omega)).1
        (rows j (by omega) ji).2.1
      rw [zrow, sub_self, eq_comm] at z
      have eq := (mul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr (by omega))
      rw [(ratio j ji).1] at eq
      rw [PowerSeries.coeff_one, ite_eq_right j0]
      exact (mul_eq_zero.mp eq).resolve_left d0
    have e' := R.mul (fun _ _ => rfl : Agree i (uS h.left) (uS h.left))
    rwa [mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS _), mul_one, one_mul] at e'
  let P : ℕ → Prop := fun q => heightB F q = 1
  let q := Nat.findGreatest P (i - 1)
  have qi : q ≤ i - 1 := Nat.findGreatest_le _
  have qh : P q := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) (heightB_zero F)
  have qcut : IsCut F q := ⟨by have := initial.1; omega, qh⟩
  obtain ⟨r, rF, rA, words⟩ := LagMarker.item_of_inputs h.left hA
    (fun j hj => by simpa only [SkewExistenceAyb.coeff_uS] using (ag j hj).symm)
    (by rw [h.span_left]; omega) (by omega) (by omega : 1 ≤ q + 1) (by omega) (by simpa using qcut)
  have re : r ≤ e - D := by have := rA.1.1; omega
  have ir : i ≤ r := by
    by_contra hr
    have le : r ≤ q := Nat.le_findGreatest (P := P) (n := i - 1) (m := r) (by omega) rF.1.2
    have ql := rF.le
    omega
  have rc : r ≤ c := by
    by_contra hn
    rcases rF.2 with one | item
    · omega
    · have above := item.above c (by omega) (by omega)
      have hh := initial.2
      change wordHeight (wordX F) (wordY F) c = 1 at hh
      omega
  have cut := (final_opposite_log_true_cuts h D0 (by omega) (by omega) low ne φ0 φ1 strict).2.2.1
  have shifted (k : ℕ) (k0 : 0 < k) (kr : k ≤ r) :
      wordX F (D + k) = wordX F k ∧ wordY F (D + k) = wordY F k := by
    have v := mask k (kr.trans re)
    have agree := words k kr
    have lit' := lit (D + k) (by omega) (by omega)
    rw [lit'.1, lit'.2, min_self, max_self] at v
    exact ⟨v.1.symm.trans agree.1, v.2.symm.trans agree.2⟩
  have hh (k : ℕ) (kr : k ≤ r) : heightB F (D + k) = heightB F k := by
    induction k with
    | zero => simpa only [add_zero, heightB_zero] using cut.2
    | succ k ih =>
      obtain ⟨x, y⟩ := shifted (k + 1) (by omega) kr
      rw [← Nat.add_assoc D k, heightB_succ, heightB_succ, ih (by omega)]
      rw [Nat.add_assoc D k] at *
      rw [x, y]
  let m := r - 1
  have end1 : 1 + m = r := by dsimp [m]; omega
  have fits : D + r < span F := by have := eF.1; omega
  refine ⟨m, by omega, by omega, end1.symm ▸ rF.1, ⟨by omega, ?_⟩, ?_, ?_⟩
  · rw [show D + 1 + m = D + r by omega, hh _ le_rfl]
    exact rF.1.2
  all_goals
    ext k
    have km : k.val ≤ m := Nat.le_of_lt_succ k.isLt
    obtain ⟨x, y⟩ := shifted (1 + k.val) (by omega) (by omega)
    rw [← Nat.add_assoc D 1] at x y
    simp [gapS, gapP, boundaryX, boundaryY, x, y,
      show 1 + k.val ≤ span F by omega, show D + 1 + k.val ≤ span F by omega]

/-- On a post item continued from the actual initial word, the scalar
heat solve cancels after normalization at *every* fitted row, including
row two. No scalar value and no coefficient of the lower solution is
assumed to vanish. -/
theorem final_aligned_collar_scalar_prefix {A : Diagram} {m : ℕ} (hA : IsConnectedSkew A)
    (B : WeakMask m) (fit : m + 1 < span A)
    (input : B.S = gapS A 1 m) (test : B.P = gapP A 1 m) (q : Fin (m + 1)) :
    (toep m (uS hA)⁻¹ *ᵥ (B.inverse *ᵥ gradeThreeScalarHeat m)) q =
      coeff (q.val + 1) (uS hA)⁻¹ := by
  let u := uS hA
  let v : PowerSeries HField := PowerSeries.mk fun k => coeff (k + 1) u
  have step : u = 1 + PowerSeries.X * v := by
    ext k
    rcases k with _ | k
    · simp [u, coeff_zero_eq_constantCoeff_apply, constantCoeff_uS_one]
    · rw [map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add, PowerSeries.coeff_succ_X_mul]
      change coeff (k + 1) u = coeff k (PowerSeries.mk fun r => coeff (r + 1) u)
      rw [PowerSeries.coeff_mk]
  let tail := vec m v
  have tailRead (k : Fin (m + 1)) : tail k = coeff (k.val + 1) u := by simp [tail, vec, v]
  have supp (k : Fin (m + 1)) (hk : k ∉ B.S) : tail k = 0 := by
    have no : k.val + 1 ∉ boundaryY A := by
      intro a
      apply hk
      rw [input]
      exact mem_filter.mpr ⟨mem_univ _, by simpa [Nat.add_comm 1] using a⟩
    rw [tailRead, SkewExistenceAyb.coeff_uS]
    exact (isInput_uA hA).support _ no
  have tests (k : Fin (m + 1)) (hk : k ∈ B.P) :
      (heatSquare m *ᵥ tail) k = -gradeThreeScalarHeat m k := by
    have kk := k.isLt
    have h : k.val + 1 ∈ boundaryX A := by
      rw [test] at hk
      simpa [Nat.add_comm 1] using (mem_filter.mp hk).2
    have e := vA_test hA h (by omega)
    rw [← coeff_hS_mul_uS, show uS hA = u from rfl, step, mul_add, mul_one, mul_left_comm hS, map_add,
      show k.val + 1 = k.val.succ by omega, PowerSeries.coeff_succ_X_mul] at e
    rw [heatSquare_eq_toep, show tail = vec m v from rfl, toep_mulVec_vec]
    exact eq_neg_of_add_eq_zero_right e
  have sol : B.inverse *ᵥ (heatSquare m *ᵥ tail) = tail := by
    rw [mulVec_mulVec]
    funext k
    change (∑ x, (B.inverse * heatSquare m) k x * tail x) = tail k
    by_cases hk : k ∈ B.S
    · rw [sum_eq_single k]
      · rw [B.isPaddedInverse.left k hk k hk, ite_eq_left rfl, one_mul]
      · intro x _ ne
        by_cases hx : x ∈ B.S
        · rw [B.isPaddedInverse.left k hk x hx, ite_eq_right ne.symm, zero_mul]
        · rw [supp x hx, mul_zero]
      · simp
    · rw [supp k hk]
      exact sum_eq_zero fun x _ => by
        have off : (B.inverse * heatSquare m) k x = 0 := by
          rw [mul_apply]
          exact sum_eq_zero fun j _ => by
            have hz : B.inverse k j = 0 := by by_contra h; exact hk (B.isPaddedInverse.support _ _ h).1
            rw [hz, zero_mul]
        rw [off, zero_mul]
  have replace : B.inverse *ᵥ (heatSquare m *ᵥ tail) = B.inverse *ᵥ (-gradeThreeScalarHeat m) := by
    funext k
    change (∑ j, B.inverse k j * (heatSquare m *ᵥ tail) j) =
      ∑ j, B.inverse k j * (-gradeThreeScalarHeat m) j
    exact sum_congr rfl fun j _ => by
      by_cases h : j ∈ B.P
      · rw [tests j h, Pi.neg_apply]
      · have off : B.inverse k j = 0 := by by_contra h'; exact h (B.isPaddedInverse.support _ _ h').2
        rw [off, zero_mul, zero_mul]
  have scalar : B.inverse *ᵥ gradeThreeScalarHeat m = -tail := by
    have e := replace.symm.trans sol
    rw [mulVec_neg] at e
    rw [← e, neg_neg]
  have e : u⁻¹ + PowerSeries.X * (u⁻¹ * v) = 1 := by
    calc
      _ = u⁻¹ * (1 + PowerSeries.X * v) := by ring
      _ = u⁻¹ * u := by rw [← step]
      _ = 1 := PowerSeries.inv_mul_cancel _ (constantCoeff_uS hA)
  have c := congrArg (coeff (q.val + 1)) e
  rw [map_add, PowerSeries.coeff_one, ite_eq_right (by omega),
    show q.val + 1 = q.val.succ by omega, PowerSeries.coeff_succ_X_mul] at c
  rw [scalar, mulVec_neg, Pi.neg_apply, show tail = vec m v from rfl, toep_mulVec_vec, vec]
  exact eq_neg_of_add_eq_zero_left c |>.symm

/-- Below the second coarse slot, a genuine first coarse strip factor
shifts the inverse unit by minus its leading coarse coefficient. -/
theorem final_aligned_collar_inverse_factor {f b : ℕ} {U U₀ l : PowerSeries HField}
    (f0 : f ≠ 0) (b2 : b < 2 * f)
    (U0 : constantCoeff U ≠ 0) (ref0 : constantCoeff U₀ ≠ 0) (l0 : constantCoeff l = 1)
    (strip : Agree b U (U₀ * gridExpand f l)) :
    ∀ d ≤ b, coeff d U⁻¹ = coeff d U₀⁻¹ -
      if f ≤ d then coeff 1 l * coeff (d - f) U₀⁻¹ else 0 := by
  have lne : constantCoeff l ≠ 0 := l0 ▸ one_ne_zero
  have g0 : constantCoeff (PowerSeries.expand f f0 l) ≠ 0 := by
    rwa [PowerSeries.constantCoeff_expand]
  have il0 : coeff 0 l⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, l0, inv_one]
  have il1 : coeff 1 l⁻¹ = -coeff 1 l := by
    have eq := congrArg (coeff 1) (PowerSeries.inv_mul_cancel l lne)
    rw [PowerSeries.coeff_one_mul, l0, ← coeff_zero_eq_constantCoeff_apply l⁻¹,
      il0, mul_one, PowerSeries.coeff_one, ite_eq_right one_ne_zero] at eq
    linear_combination eq
  rw [gridExpand_eq_expand f0] at strip
  have inverses := strip.inv U0 (by rw [map_mul]; exact mul_ne_zero ref0 g0)
  have prod : (U₀ * PowerSeries.expand f f0 l)⁻¹ = U₀⁻¹ * PowerSeries.expand f f0 l⁻¹ := by
    symm
    apply (PowerSeries.eq_inv_iff_mul_eq_one (show constantCoeff (U₀ * PowerSeries.expand f f0 l) ≠ 0
      by rw [map_mul]; exact mul_ne_zero ref0 g0)).mpr
    rw [SkewRestorationClock.Grid.expand_inv f0 l lne, mul_mul_mul_comm,
      PowerSeries.inv_mul_cancel _ ref0, PowerSeries.inv_mul_cancel _ g0, one_mul]
  rw [prod] at inverses
  let e : PowerSeries HField := PowerSeries.C (coeff 1 l) * PowerSeries.X ^ f
  have grid : Agree b (PowerSeries.expand f f0 l⁻¹) (1 - e) := by
    intro d hd
    rw [map_sub, PowerSeries.coeff_one, show e = _ from rfl, PowerSeries.coeff_C_mul_X_pow]
    by_cases d0 : d = 0
    · subst d
      have eq := PowerSeries.coeff_expand_mul f f0 l⁻¹ 0
      rw [mul_zero, il0] at eq
      simpa [f0.symm] using eq
    by_cases df : d = f
    · subst d
      have eq := PowerSeries.coeff_expand_mul f f0 l⁻¹ 1
      rw [mul_one, il1] at eq
      simpa [f0] using eq
    have nd : ¬ f ∣ d := by
      rintro ⟨j, eq⟩
      have j2 : j < 2 := by
        by_contra no
        have v := Nat.mul_le_mul_left f (show 2 ≤ j by omega)
        rw [← eq, Nat.mul_comm] at v
        omega
      interval_cases j <;> simp_all
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ nd, ite_eq_right d0, ite_eq_right df, sub_zero]
  have ae := Agree.mul (fun _ _ => rfl : Agree b U₀⁻¹ U₀⁻¹) grid
  intro d hd
  rw [inverses _ hd, ae _ hd, mul_sub, mul_one, map_sub]
  congr 1
  have shift : U₀⁻¹ * e = PowerSeries.C (coeff 1 l) * U₀⁻¹ * PowerSeries.X ^ f := by unfold e; ring
  rw [shift, PowerSeries.coeff_mul_X_pow']
  split_ifs
  · rw [PowerSeries.coeff_C_mul]
  · rfl

/-- At collar grade `z=i+j<f` the first-coarse-strip factor is sufficient:
all read inverse-unit coefficients lie strictly before `2f`. -/
theorem final_aligned_collar_from_strip {w j : ℕ} (M : WeakMask w) (k : Fin (w + 1))
    (collar : k.val + 1 + j < w + 2)
    {U U₀ V V₀ l r : PowerSeries HField}
    (U0 : constantCoeff U ≠ 0) (U00 : constantCoeff U₀ ≠ 0)
    (V0 : constantCoeff V ≠ 0) (V00 : constantCoeff V₀ ≠ 0)
    (l0 : constantCoeff l = 1) (r0 : constantCoeff r = 1)
    (left : Agree (w + 2 + k.val) U (U₀ * gridExpand (w + 2) l))
    (right : Agree (w + j + 1) V (V₀ * gridExpand (w + 2) r)) :
    alignedCutResponse M M U V j k - alignedCutResponse M M U₀ V₀ j k =
      (coeff 1 l + coeff 1 r) * alignedLeadingTape M U₀ V₀ j k := by
  have kl := k.isLt
  exact final_aligned_collar_endpoint_debt M k (by omega)
    (final_aligned_collar_inverse_factor (by omega) (by omega) U0 U00 l0 left)
    (final_aligned_collar_inverse_factor (by omega) (by omega) V0 V00 r0 right)

private theorem aligned_past_sum {A : Diagram} {N e a w j : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (a0 : 0 < a)
    (ends : a + w + 1 = e) (jw : j ≤ w + 1) (fit : e + 1 ≤ N)
    (before : IsCut A (a - 1)) (last : IsCut A (a + w)) (g : ℕ → HField) :
    let y : Fin (N + 1) := ⟨e - j, by omega⟩
    let z := lM hA hN *ᵥ kernelLoad hA y
    let τ := postCutTape (gapMask hA a0 before last) (rightUnit hA) j
    (∑ r ∈ Icc 1 (e + 1), g r * backInput hA hN (e + 1) y r) =
      g 1 * z ⟨e, by omega⟩ + ∑ x : Fin (w + 1), g (w + 2 - x.val) * τ x := by
  dsimp only
  let y : Fin (N + 1) := ⟨e - j, by omega⟩
  let z := lM hA hN *ᵥ kernelLoad hA y
  let τ := postCutTape (gapMask hA a0 before last) (rightUnit hA) j
  have split : Icc 1 (e + 1) = insert 1 (Icc 2 (e + 1)) := by
    ext r
    simp only [mem_Icc, mem_insert]
    omega
  have scalar : backInput hA hN (e + 1) y 1 = z ⟨e, by omega⟩ := by
    unfold backInput
    rw [dite_eq_left (by omega)]
    exact congrArg z (Fin.ext (show e + 1 - 1 = e by omega))
  have col : z = colSol hA hN (e - j) := by
    have q : kernelLoad hA y = vec N ((rightUnit hA)⁻¹ * PowerSeries.X ^ (e - j)) :=
      funext fun k => toep_apply_col _ k y
    change lM hA hN *ᵥ kernelLoad hA y = colSol hA hN (e - j)
    rw [colSol, q]
  rw [split, sum_insert (by simp), scalar, add_right_inj]
  symm
  refine sum_of_injOn (fun x : Fin (w + 1) => w + 2 - x.val) (fun x _ y _ eq => ?_)
    (fun x _ => ?_) (fun r hr no => ?_) (fun x _ => ?_)
  · have := x.isLt
    have := y.isLt
    change w + 2 - x.val = w + 2 - y.val at eq
    exact Fin.ext (by omega)
  · have := x.isLt
    exact mem_Icc.mpr (show 2 ≤ w + 2 - x.val ∧ w + 2 - x.val ≤ e + 1 by omega)
  · have hr' := mem_Icc.mp hr
    have off : w + 2 < r := by
      by_contra h
      exact no ⟨⟨w + 2 - r, by omega⟩, mem_univ _, by change w + 2 - (w + 2 - r) = r; omega⟩
    rw [backInput, dite_eq_left (by omega)]
    change g r * z _ = 0
    rw [col, colSol_eq_zero_of_cut hA hN before (by omega : a - 1 < e - j) _
      (show e + 1 - r ≤ a - 1 by omega), mul_zero]
  · have xl := x.isLt
    change g (w + 2 - x.val) * τ x = g (w + 2 - x.val) * backInput hA hN (e + 1) y (w + 2 - x.val)
    congr 1
    rw [backInput, dite_eq_left (by omega)]
    change τ x = z _
    rw [col]
    have pos : (⟨e + 1 - (w + 2 - x.val), by omega⟩ : Fin (N + 1)) = ⟨a + x.val, by omega⟩ :=
      Fin.ext (by change e + 1 - (w + 2 - x.val) = a + x.val; omega)
    rw [pos, show e - j = a + w + 1 - j by omega, colSol_block hA hN a0 before last (by omega) jw]
    simp only [τ, postCutTape, PowerSeries.coeff_mul_X_pow']

/-- The actual arbitrary outgoing row of the same cut response. This is
an application of the generic gap solve; all scalar and preopening
terms are charged, rather than extrapolating the old first row. -/
theorem final_aligned_collar_cut_read {A : Diagram} {N e a w m j : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (a0 : 0 < a)
    (ends : a + w + 1 = e) (jw : j ≤ w + 1)
    (before : IsCut A (a - 1)) (last : IsCut A (a + w))
    (center : IsCut A e) (stop : IsCut A (e + 1 + m)) (fit : e + 1 + m < N)
    (sameS : gapS A (e + 1) m = gapS A 1 m) (sameP : gapP A (e + 1) m = gapP A 1 m)
    (k : Fin (m + 1)) :
    kernelEntry hA hN (e + 1 + k.val) (e - j) =
      alignedCutResponse (gapMask hA a0 before last)
        (gapMask hA (show 0 < e + 1 by omega) (by simpa using center) stop)
        (uS hA) (rightUnit hA) j k := by
  let M := gapMask hA a0 before last
  let B := gapMask hA (show 0 < e + 1 by omega) (by simpa using center) stop
  let τ := postCutTape M (rightUnit hA) j
  let y : Fin (N + 1) := ⟨e - j, by omega⟩
  let z := lM hA hN *ᵥ kernelLoad hA y
  let t := z ⟨e, by omega⟩
  have pre (g : ℕ → HField) := aligned_past_sum hA hN a0 ends jw (by omega : e + 1 ≤ N) before last g
  have gEq : gapLoad hA hN (e + 1) m fit (kernelLoad hA y) =
      alignedPostLoad M (rightUnit hA) j - t • gradeThreeScalarHeat m := by
    funext q
    have ql := q.isLt
    have L : kernelLoad hA y ⟨e + 1 + q.val, by omega⟩ =
        coeff (q.val + j + 1) (rightUnit hA)⁻¹ := by
      rw [kernelLoad_apply]
      change (if e - j ≤ e + 1 + q.val then coeff (e + 1 + q.val - (e - j)) (rightUnit hA)⁻¹ else 0) = _
      rw [ite_eq_left (by omega), show e + 1 + q.val - (e - j) = q.val + j + 1 by omega]
    have heat : (∑ x ∈ univ.filter (fun x : Fin (N + 1) => x.val < e + 1),
        toep N hS ⟨e + 1 + q.val, by omega⟩ x * z x) =
        ∑ r ∈ Icc 1 (e + 1), coeff (q.val + r) hS * backInput hA hN (e+1) y r := by
      rw [← sum_before _ _ (s := e + 1) (M := e + 1) (by omega) le_rfl y (fun r => coeff (q.val + r) hS)]
      apply sum_congr rfl
      intro x hx
      have lo := (mem_filter.mp hx).2
      have le : x ≤ (⟨e + 1 + q.val, by omega⟩ : Fin (N + 1)) := by
        change x.val ≤ e + 1 + q.val
        omega
      rw [toep, of_apply, ite_eq_left le, show e + 1 + q.val - x.val = q.val + (e + 1 - x.val) by omega]
    change kernelLoad hA y _ - _ = _
    rw [L, heat, pre]
    change _ - (_ * t + _) = _ - _ - t * _
    simp only [gradeThreeScalarHeat, M]
    ring
  have beforeEq : earlierTerm hA hN (e + 1) y k.val =
      -(coeff (k.val + 1) (uS hA)⁻¹ * t + ∑ q : Fin (w + 1),
        coeff (k.val + (w + 2 - q.val)) (uS hA)⁻¹ * τ q) := by
    unfold earlierTerm
    have hist := sum_before hA hN (s := e + 1) (M := e + 1) (by omega) le_rfl y
      (fun r => coeff (k.val + r) (uS hA)⁻¹)
    have e' :
        (∑ q ∈ univ.filter (fun q : Fin (N + 1) => q.val < e + 1),
          coeff (e + 1 + k.val - q.val) (uS hA)⁻¹ * z q) =
        ∑ q ∈ univ.filter (fun q : Fin (N + 1) => q.val < e + 1),
          coeff (k.val + (e + 1 - q.val)) (uS hA)⁻¹ * z q := by
      exact sum_congr rfl fun q hq => by
        have le := (mem_filter.mp hq).2
        rw [show e + 1 + k.val - q.val = k.val + (e + 1 - q.val) by omega]
    change -(∑ q ∈ univ.filter (fun q : Fin (N + 1) => q.val < e + 1),
      coeff (e + 1 + k.val - q.val) (uS hA)⁻¹ * z q) = _
    rw [e', show (∑ q ∈ univ.filter (fun q : Fin (N + 1) => q.val < e + 1),
      coeff (k.val + (e + 1 - q.val)) (uS hA)⁻¹ * z q) = _ from hist, pre]
  have scalar := final_aligned_collar_scalar_prefix hA B (by have := hN; omega) sameS sameP k
  have ent := entry_on_gap hA hN (s := e + 1) (n := m) (by omega)
    (by simpa using center) stop fit y k
  change kernelEntry hA hN (e + 1 + k.val) (e - j) = _ at ent
  rw [ent, gEq, beforeEq, mulVec_neg, mulVec_sub, mulVec_smul, mulVec_sub, mulVec_smul,
    Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, scalar]
  unfold alignedCutResponse
  change -(_ - t * _) + -(_ * t + _) = _
  ring

/-- A common normalized leading tape pays the opposed endpoint correction.
The strict collar range `i<j` puts both inverse-strip bounds at the right
endpoint, so the factors can exchange without any extension of scope. -/
theorem final_aligned_collar_paired_endpoint {w j : ℕ} (M M' : WeakMask w) (k : Fin (w + 1))
    (ij : k.val + 1 ≤ j) (jw : j ≤ w + 1)
    {U U₀ V V₀ : PowerSeries HField} {α β : HField}
    (left : ∀ d ≤ w + j + 1, coeff d U⁻¹ = coeff d U₀⁻¹ -
      if w + 2 ≤ d then α * coeff (d - (w + 2)) U₀⁻¹ else 0)
    (right : ∀ d ≤ w + j + 1, coeff d V⁻¹ = coeff d V₀⁻¹ -
      if w + 2 ≤ d then β * coeff (d - (w + 2)) V₀⁻¹ else 0)
    (same : alignedLeadingTape M U₀ V₀ j k = alignedLeadingTape M' V₀ U₀ j k) :
    alignedCutResponse M' M' V U j k - alignedCutResponse M M U V j k =
      alignedCutResponse M' M' V₀ U₀ j k - alignedCutResponse M M U₀ V₀ j k := by
  have a := final_aligned_collar_endpoint_debt M k jw (fun d hd => left d (by omega)) right
  have b := final_aligned_collar_endpoint_debt M' k jw (fun d hd => right d (by omega)) left
  rw [same, add_comm α β] at a
  linear_combination b - a

private theorem aligned_uS_same {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (eq : A = B) : uS hA = uS hB := by subst B; rfl

/-- Test the first non-initial outgoing row on the actual attached cap
and the genuine neutral row and its turn. The extra left endpoint at
`f+1` is paid by the normalized row-two tape, namely minus the strict
upper cap read `(2,f-3)`. This compares the finite endpoint responses;
it is not a full grade-five ambient crossing or entrance. -/
theorem final_aligned_collar_two_five_endpoint {F G P Zs : Diagram} {N D s f L : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (chP : χ.IsChartOf P) (chZ : ψ.IsChartOf Zs)
    (hf : χ.period = f) (hf' : ψ.period = f) (mark : ψ.ω = χ.ω.rotate)
    (aligned : span χ.D * f = D) (aligned' : span ψ.D * f = D)
    (f5 : 5 < f) (s3 : 3 ≤ s) (sD : s < D)
    (room : span χ.D < L) (room' : span ψ.D < L) {R : Diagram} (hR : RowWords R L)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (early : ∀ t, 0 < t → t < s → coeff t (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0) :
    let k : Fin (f - 2 + 1) := ⟨1, by omega⟩
    let hA := hχ.2.2.2.isConnectedSkew_compose hR.1
    ∃ (M M' : WeakMask (f - 2)),
      M.S = gapS P 1 (f - 2) ∧ M.P = gapP P 1 (f - 2) ∧
      M'.S = gapS Zs 1 (f - 2) ∧ M'.P = gapP Zs 1 (f - 2) ∧
      alignedCutResponse M' M' (uS C.right) (uS C.left) 3 k -
        alignedCutResponse M M (uS C.left) (uS C.right) 3 k =
      alignedCutResponse M' M' (rightUnit hA) (uS hA) 3 k -
        alignedCutResponse M M (uS hA) (rightUnit hA) 3 k := by
  dsimp only
  let A := χ.ω.compose R
  let hA : IsConnectedSkew A := hχ.2.2.2.isConnectedSkew_compose hR.1
  have hR' := final_neutral_grade_three_row_turn hR
  let B := ψ.ω.compose (rotate R)
  let hB : IsConnectedSkew B := hψ.2.2.2.isConnectedSkew_compose hR'.1
  have turn : rotate A = B := by
    change rotate (χ.ω.compose R) = ψ.ω.compose (rotate R)
    rw [mark]
    exact (MarkedInner.rotate_compose hR.1.2.1 χ.ω).symm
  have rA : rightUnit hA = uS hB := aligned_uS_same _ _ turn
  let T : Coequal P Zs D := Induction.CapRead.capPair C
  obtain ⟨_, J2, _, _⟩ := chart_numbers hχ chP hf
  have Jf : 2 * f ≤ D := aligned ▸ Nat.mul_le_mul_right f J2
  have P0 : IsCut P 0 := ⟨by rw [T.span_left]; omega, heightB_zero _⟩
  have Z0 : IsCut Zs 0 := ⟨by rw [T.span_right]; omega, heightB_zero _⟩
  have Pc := (final_neutral_grade_three_cap_cuts T.span_left hχ chP hf aligned).2
  have Zc := (final_neutral_grade_three_cap_cuts T.span_right hψ chZ hf' aligned').2
  let k : Fin (f - 2 + 1) := ⟨1, by omega⟩
  let M := gapMask C.left (s := 1) (n := f - 2) (by decide)
    (by simpa using P0) (by rwa [show 1 + (f - 2) = f - 1 by omega])
  let M' := gapMask C.right (s := 1) (n := f - 2) (by decide)
    (by simpa using Z0) (by rwa [show 1 + (f - 2) = f - 1 by omega])
  have tapes : alignedLeadingTape M (uS C.left) (uS C.right) 3 k =
      alignedLeadingTape M' (uS C.right) (uS C.left) 3 k :=
    final_aligned_collar_cap_tapes C (by omega) (by omega) (by omega) k (by dsimp [k]; omega)
      P0 Z0 Pc Zc (by omega) sD s3 below early top
  obtain ⟨_, _, phase, _, _, _, _, _⟩ :=
    exists_phases_of_charts pitch hχ hχ rfl chP chP hf C.left C.left rfl
  obtain ⟨_, _, phase', _, _, _, _, _⟩ :=
    exists_phases_of_charts pitch hψ hψ rfl chZ chZ hf' C.right C.right rfl
  obtain ⟨α, la⟩ := final_grade_four_strip_unit C.left hχ chP hf (by omega) room phase hR
  obtain ⟨β, lb⟩ := final_grade_four_strip_unit C.right hψ chZ hf' (by omega) room' phase' hR'
  have a : ∀ d < f, coeff d (uS C.left)⁻¹ = coeff d (uS hA)⁻¹ := fun d hd => by
    rw [la d (by omega), ite_eq_right (not_le.mpr hd), sub_zero]
  have b : ∀ d < f, coeff d (uS C.right)⁻¹ = coeff d (uS hB)⁻¹ := fun d hd => by
    rw [lb d (by omega), ite_eq_right (not_le.mpr hd), sub_zero]
  have m : alignedLeadingTape M (uS C.left) (uS C.right) 3 k =
      alignedLeadingTape M (uS hA) (uS hB) 3 k :=
    alignedLeadingTape_congr M k (by omega) (fun d hd => a d (by dsimp [k] at hd; omega))
      (fun d hd => b d (by omega))
  have m' : alignedLeadingTape M' (uS C.right) (uS C.left) 3 k =
      alignedLeadingTape M' (uS hB) (uS hA) 3 k :=
    alignedLeadingTape_congr M' k (by omega) (fun d hd => b d (by dsimp [k] at hd; omega))
      (fun d hd => a d (by omega))
  refine ⟨M, M', rfl, rfl, rfl, rfl, ?_⟩
  rw [rA]
  exact final_aligned_collar_paired_endpoint (α := α) (β := β) M M' k (by dsimp [k]; omega) (by omega)
    (fun d hd => by rw [show f - 2 + 2 = f by omega]; exact la d (by omega))
    (fun d hd => by rw [show f - 2 + 2 = f by omega]; exact lb d (by omega))
    (m.symm.trans (tapes.trans m'))

/-- The actual `i=2,z=5` entry on one attached heading. The item containing
row two is physically continued through its cut, even when row one was a
whole singleton. The selected minimum forbids the first two costs from
the already measured earlier lcm; no period at the current mover is used. -/
theorem final_aligned_collar_two_five_read {F G P Zs : Diagram} {N D p n f : ℕ}
    (C : CapData F G P Zs N D 0)
    {χ : Chart} (chart : χ.IsProperLegal) (real : χ.IsChartOf P) (hf : χ.period = f)
    (aligned : span χ.D * f = D) (f5 : 5 < f)
    {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p)
    (n7 : 7 ≤ n) (L5 : 5 < periodLCM (fun v => listPeriod (W v)) 5)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ k < D, uA C.pair.left k = uA C.pair.right k)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p) :
    let w := f - 2
    ∃ (m : ℕ) (m1 : 1 ≤ m) (b : IsCut F (D - f + 1 - 1)) (t : IsCut F (D - f + 1 + w))
      (center : IsCut F D) (stop : IsCut F (D + 1 + m)),
      m ≤ w ∧ gapS F (D + 1) m = gapS F 1 m ∧ gapP F (D + 1) m = gapP F 1 m ∧
      kernelEntry C.pair.left C.pair.span_left (D + 2) (D - 3) =
        alignedCutResponse (gapMask C.pair.left (by omega) b t)
          (gapMask C.pair.left (show 0 < D + 1 by omega) (by simpa using center) stop)
          (uS C.pair.left) (rightUnit C.pair.left) 3 ⟨1, by omega⟩ := by
  dsimp only
  let h := C.pair
  let w := f - 2
  have PD : span P = D := by simpa using C.capF.span_P
  obtain ⟨_, J2, _, _⟩ := chart_numbers chart real hf
  have tw : 2 * f ≤ D := aligned ▸ Nat.mul_le_mul_right f J2
  have DN : D < N := by have := C.room; omega
  have pLe : p ≤ N := Nat.le_of_dvd (by omega) pN
  obtain ⟨pre, init⟩ := final_neutral_grade_three_cap_cuts PD chart real hf aligned
  have importCut (q : ℕ) (qd : q < D) (cut : IsCut P q) : IsCut F q := by
    refine ⟨by rw [h.span_left]; omega, ?_⟩
    have eq : heightB P q = heightB F q := by
      unfold heightB wordHeight
      apply sum_congr rfl
      intro k hk
      have kk := mem_range.mp hk
      rw [(C.capF.agree k (by omega)).1, (C.capF.agree k (by omega)).2]
    exact eq ▸ cut.2
  have forbid (j : ℕ) (j0 : 0 < j) (j2 : j ≤ 2) :
      ¬ periodLCM (fun v => listPeriod (W v)) (n - j) ∣ j := fun eq =>
    (Nat.not_dvd_of_pos_of_lt j0 (by omega : j < periodLCM (fun v => listPeriod (W v)) 5))
      ((periodLCM_mono _ (by omega : 5 ≤ n - j)).trans eq)
  obtain ⟨m, m1, mf, _, stop, ss, pp⟩ := final_aligned_collar_post_window h pN Dp two (by omega)
    (by decide : 0 < 2) (by omega) (by omega) (by omega) hD low C.lag φ0 φ1 periodP strict minimum
    forbid (by omega) (importCut _ (by omega) init)
  have b : IsCut F (D - f + 1 - 1) := by simpa using importCut _ (by omega) pre
  have t : IsCut F (D - f + 1 + w) := by
    rw [show D - f + 1 + w = D - 1 by dsimp [w]; omega]
    exact ⟨by rw [h.span_left]; omega, C.capF.cut_before⟩
  have center := (final_opposite_log_true_cuts h (by omega : 0 < D) (by omega) (by omega)
    low C.lag φ0 φ1 strict).2.2.1
  refine ⟨m, by omega, b, t, center, stop, by omega, ss, pp, ?_⟩
  exact final_aligned_collar_cut_read h.left h.span_left (by omega)
    (by dsimp [w]; omega) (by dsimp [w]; omega) b t center stop (h.span_left ▸ stop.1)
    ss pp ⟨1, by omega⟩

end SkewExistenceAyb.CyclicPass
