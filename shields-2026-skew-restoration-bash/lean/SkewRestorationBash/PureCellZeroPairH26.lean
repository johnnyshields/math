/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.CentralPhysicalEnergy
import SkewRestorationBash.PureCellHeadCaller
import SkewRestorationBash.PhysicalPolarization

/-!
# The directed high observation for a double-free zero pair

The selected derivative retains both moving coframe terms. Away from the
first output row its full late stencil is killed by physical support, and
the one earlier high row supplies the actual difference of the two
head blocks. This observation does not itself return a zero/zero pair.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)
open SkewGluing

section ExactPath

variable {n p w c ell : ℕ}
local notation "Idx" => Fin n
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Idx Idx CohField

set_option maxHeartbeats 1100000 in
-- The omitted right row is masked only after retaining the original derivative terms.
/-- Off output row zero, the H26 physical path is the correction of one
actual earlier row. The right stencil may be nonzero in output row zero;
no square cut at the target of that whole inverse is assumed. -/
theorem high_far_edge_off_zero {Q : Mat} {coeff : ℕ → CohField}
    (hpw : w < p) (hpe : p ≤ ell)
    (hI : c + p + (w + 1) ≤ n) (hK : c + ell + (w + 1) ≤ n)
    (z : Fin n) (hz : z.val = c) (b : Seat)
    (hLeft : ∀ u : Idx, u.val < c + p → u ≠ z → ∀ j : Seat,
      Q u (strideWindow hI j) = 0)
    (hRight : ∀ i : Seat, i ≠ 0 → ∀ u : Idx, c + ell + (w + 1) ≤ u.val →
      Q (strideWindow hK i) u = 0)
    (hCoeff : ∀ j < ell, coeff j = 0) (i j : Seat) (hi : i ≠ 0) :
    let T := ordinaryStrideShift CohField n (ell + b.val)
    let W := Shields.toeplitzLower coeff n
    pathEdge T W Q Q (strideWindow hK i) (strideWindow hI j) =
      ((((Q * T - W) *ᵥ Pi.single z 1) : Idx → CohField) (strideWindow hK i)) *
        Q z (strideWindow hI j) := by
  let t := c + ell + (w + 1)
  let T := ordinaryStrideShift CohField n (ell + b.val)
  let W := Shields.toeplitzLower coeff n
  let V : Mat := Matrix.of fun u v => if u.val = c + ell ∧ t ≤ v.val then 0 else Q u v
  let u := strideWindow hK i
  let v := strideWindow hI j
  have hzero : (0 : Seat).val = 0 := rfl
  have hVR (r : Idx) : V u r = Q u r := by
    have hu : u.val ≠ c + ell := by
      change c + ell + i.val ≠ c + ell
      intro he
      exact hi (Fin.ext (by rw [hzero]; omega))
    simp only [V, Matrix.of_apply, hu, false_and, ite_false]
  have hVC (j : Seat) (r : Idx) : V r (strideWindow hI j) = Q r (strideWindow hI j) := by
    have hv : ¬ t ≤ (strideWindow hI j).val := by
      change ¬ c + ell + (w + 1) ≤ c + p + j.val
      have := j.isLt
      omega
    simp only [V, Matrix.of_apply, hv, and_false, ite_false]
  have hVcut (i' : Seat) (r : Idx) (hr : t ≤ r.val) : V (strideWindow hK i') r = 0 := by
    by_cases he : i' = 0
    · subst i'
      change (if c + ell + (0 : Seat).val = c + ell ∧ t ≤ r.val then 0
        else Q (strideWindow hK 0) r) = 0
      simp only [Fin.val_zero, Nat.add_zero, true_and, ite_eq_left hr]
    · have hne : (strideWindow hK i').val ≠ c + ell := by
        change c + ell + i'.val ≠ c + ell
        intro hh
        exact he (Fin.ext (by rw [hzero]; omega))
      simp only [V, Matrix.of_apply, hne, false_and, ite_false]
      exact hRight i' he r hr
  let a := c + p
  let l := ell - p
  let s := p + b.val
  have hkl : a + l = c + ell := by dsimp only [a, l]; omega
  have hs : l + s = ell + b.val := by dsimp only [l, s]; omega
  have hJ : a + l + (w + 1) ≤ n := hkl.symm ▸ hK
  have hJ' : strideWindow hJ = strideWindow hK := by
    funext z
    exact Fin.ext (by change a + l + z.val = c + ell + z.val; rw [hkl])
  have hWC : Shields.toeplitzLower (fun r => coeff (l + r)) (w + 1) =
      (0 : Matrix Seat Seat CohField) := by
    ext x y
    rw [Shields.toeplitzLower_apply, Matrix.zero_apply]
    split_ifs
    · apply hCoeff
      have hx := x.isLt
      dsimp only [l]
      omega
    · rfl
  have hTC : ordinaryStrideShift CohField (w + 1) s = 0 :=
    ordinary_stride_shift_eq_zero (by dsimp only [s]; omega)
  have hBorder := central_edge_with_earlier_row (ell := l) V coeff s hI hJ z
    (by rw [hz]; omega)
    (fun k j hk hn => (hVC j k).trans (hLeft k hk hn j))
    (fun i k hk => by
      rw [hJ']
      apply hVcut i k
      change c + ell + (w + 1) ≤ k.val
      change a + l + (w + 1) ≤ k.val at hk
      simpa only [hkl] using hk)
    (fun r hr => hCoeff r (by dsimp only [l] at hr; omega))
  rw [hJ', hs, hWC, hTC] at hBorder
  have hEntry := congrArg (fun A : Matrix Seat Seat CohField => A i j) hBorder
  simp only [pathEdge, Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_zero, zero_add,
    Matrix.submatrix_apply, Matrix.vecMulVec_apply, Function.comp_apply] at hEntry
  have hVT (k : Idx) : (V * T) u k = (Q * T) u k := by
    simp only [Matrix.mul_apply, hVR]
  have hPath : pathEdge T W V V u v = pathEdge T W Q Q u v := by
    have hVC' (r : Idx) : V r v = Q r v := hVC j r
    simp only [pathEdge, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, hVR, hVC']
  have hRow : ((V * T - W) *ᵥ Pi.single z 1) u = ((Q * T - W) *ᵥ Pi.single z 1) u := by
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    change (V * T - W) u z = (Q * T - W) u z
    rw [Matrix.sub_apply, Matrix.sub_apply, hVT]
  change pathEdge T W V V u v = (((V * T - W) *ᵥ Pi.single z 1) u) * V z v at hEntry
  rw [hPath, hRow, hVC j] at hEntry
  exact hEntry

end ExactPath

section Physical

variable {n p w c ell : ℕ}
local notation "Idx" => Fin (n + 1)
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Idx Idx CohField

private theorem high_far_shift_column (Q : Mat) (u z s : Idx) (t : ℕ)
    (hs : s.val = z.val + t) :
    (Q * ordinaryStrideShift CohField (n + 1) t) u z = Q u s := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
  · simp only [ordinaryStrideShift, Matrix.of_apply, hs, ite_true, mul_one]
  · intro k _ hk
    have hne : k.val ≠ z.val + t := fun h => hk (Fin.ext (h.trans hs.symm))
    simp only [ordinaryStrideShift, Matrix.of_apply, hne, ite_false, mul_zero]

/-- Exact H26 off its right stencil row. The stored early row is the actual
full-cell pole, and the moving connection is the complete original response
column. No regular-part operation occurs in this identity. -/
theorem physical_high_far_h26_positive_rows (C : PhysicalCoframeCap n)
    (hpw : w < p) (hpe : p ≤ ell)
    (hI : c + p + (w + 1) ≤ n + 1) (hK : c + ell + (w + 1) ≤ n + 1)
    (hE : ell + (w + 1) ≤ n + 1) (z : Idx) (hz : z.val = c)
    (lam : CohField) (ρ : Seat → CohField) (b : Seat)
    (hLeft : ∀ u : Idx, u.val < c + p → u ≠ z → ∀ j : Seat,
      C.normalized u (strideWindow hI j) = 0)
    (hRow : ∀ j : Seat, C.normalized z (strideWindow hI j) = lam * ρ j)
    (hRight : ∀ i : Seat, i ≠ 0 → ∀ u : Idx, c + ell + (w + 1) ≤ u.val →
      C.normalized (strideWindow hK i) u = 0)
    (hEarly : ∀ q < ell, columnCoefficients (C.normalized *ᵥ Pi.single (strideWindow hE b) 1) q = 0)
    (i j : Seat) (hi : i ≠ 0) :
    rawLetterDerivation (ell + b.val) (C.normalized (strideWindow hK i) (strideWindow hI j)) =
      lam * (C.normalized (strideWindow hK i) (strideWindow hK b) -
        C.normalized (strideWindow hE i) (strideWindow hE b)) * ρ j := by
  let Q := C.normalized
  let u := strideWindow hK i
  let v := strideWindow hI j
  let t := strideWindow hE b
  let a := columnCoefficients (Q *ᵥ Pi.single t 1)
  let T := ordinaryStrideShift CohField (n + 1) (ell + b.val)
  let W := Shields.toeplitzLower a (n + 1)
  have ht : t ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change ell + b.val = 0 at hv
    omega
  have hT : physicalShift (n + 1) t.val = T := by
    apply Matrix.ext
    intro x y
    rw [physical_shift_apply]
    rfl
  have hD := physical_q_derivative_eq_self_path_edge C t ht
  rw [hT] at hD
  have hDe := congrArg (fun M : Mat => M u v) hD
  change rawLetterDerivation (ell + b.val) (Q u v) = pathEdge T W Q Q u v at hDe
  have hP := high_far_edge_off_zero (Q := Q) (coeff := a) hpw hpe hI hK z hz b
    hLeft hRight hEarly i j hi
  change pathEdge T W Q Q u v = ((Q * T - W) *ᵥ Pi.single z 1) u * Q z v at hP
  have hQRow : Q z v = lam * ρ j := hRow j
  rw [hDe, hP, hQRow, Matrix.mulVec_single_one]
  change (Q * T - W) u z * (lam * ρ j) = _
  rw [Matrix.sub_apply]
  have hs : (strideWindow hK b).val = z.val + (ell + b.val) := by
    change c + ell + b.val = z.val + (ell + b.val)
    rw [hz, Nat.add_assoc]
  have hQ : (Q * T) u z = Q u (strideWindow hK b) := high_far_shift_column Q u z _ _ hs
  have hW : W u z = Q (strideWindow hE i) t := by
    have hzu : z.val ≤ u.val := by
      change z.val ≤ c + ell + i.val
      omega
    have hd : u.val - z.val = (strideWindow hE i).val := by
      change c + ell + i.val - z.val = ell + i.val
      omega
    change Shields.toeplitzLower a (n + 1) u z = _
    rw [Shields.toeplitzLower_apply, ite_eq_left hzu, hd]
    dsimp only [a]
    rw [columnCoefficients, dite_eq_left (strideWindow hE i).isLt, Matrix.mulVec_single_one]
    rfl
  rw [hQ, hW]
  ring

end Physical

section ZeroPair

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Head" => Matrix Seat Seat CohField

/-- The terminal spectrum of the actual first free board gives the full
zero/zero defect. Its reflection is opposite by the original paired sum.
The true extreme corner forces the initial coefficient of its column to
vanish. This does not force any other coefficient of that column to vanish. -/
theorem first_zero_pair_terminal_defect (A B L R T : Head) (x x₀ ρ : Seat → CohField)
    (hA : A = T + Matrix.vecMulVec x ρ)
    (hL : L = T + Matrix.vecMulVec x₀ ρ)
    (hPair : A + B = L + R) (hρ : ρ (Fin.last w) = 1)
    (hCorner : A 0 (Fin.last w) = L 0 (Fin.last w)) :
    ∃ u : Seat → CohField,
      A - L = Matrix.vecMulVec u ρ ∧ B - R = -(Matrix.vecMulVec u ρ) ∧ u 0 = 0 := by
  let u : Seat → CohField := x - x₀
  have hDefect : A - L = Matrix.vecMulVec u ρ := by
    rw [hA, hL]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, u, Pi.sub_apply]
    ring
  refine ⟨u, hDefect, ?_, ?_⟩
  · rw [← hDefect]
    calc
      B - R = (A + B) - (L + R) - (A - L) := by abel
      _ = -(A - L) := by rw [hPair, sub_self, zero_sub]
  · have h := congrArg (fun Q : Head => Q 0 (Fin.last w)) hDefect
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, hρ, hCorner, sub_self, mul_one] at h
    exact h.symm

/-- A genuinely separate H26 comparison can return the first zero/zero
defect. The selected later ending block repeats the first head. The other
block in the observed difference must have independently native positive
rows; the first head cannot itself serve as that comparison block. -/
theorem first_zero_pair_of_h26_ending (A A' L R End Earlier : Head)
    (u ρ : Seat → CohField) (lam : CohField) (hlam : lam ≠ 0)
    (hDefect : A - L = Matrix.vecMulVec u ρ)
    (hDefect' : A' - R = -(Matrix.vecMulVec u ρ)) (hu : u 0 = 0)
    (hρ : ρ (Fin.last w) = 1) (hEnd : End = A)
    (hEarlier : ∀ i : Seat, i ≠ 0 → Earlier i (Fin.last w) = L i (Fin.last w))
    (hObserved : ∀ i : Seat, i ≠ 0 →
      lam * (End i (Fin.last w) - Earlier i (Fin.last w)) * ρ (Fin.last w) = 0) :
    A = L ∧ A' = R := by
  have hzero (i : Seat) : u i = 0 := by
    by_cases hi : i = 0
    · simpa only [hi] using hu
    · have hObs := hObserved i hi
      rw [hEnd, hEarlier i hi, hρ, mul_one] at hObs
      have hm : A i (Fin.last w) - L i (Fin.last w) = 0 :=
        (mul_eq_zero.mp hObs).resolve_left hlam
      have h := congrArg (fun Q : Head => Q i (Fin.last w)) hDefect
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, hρ, mul_one, hm] at h
      exact h.symm
  have hZ : Matrix.vecMulVec u ρ = (0 : Head) := by
    ext i j
    simp only [Matrix.vecMulVec_apply, hzero, zero_mul, Matrix.zero_apply]
  rw [hZ] at hDefect hDefect'
  exact ⟨sub_eq_zero.mp hDefect, sub_eq_zero.mp (by simpa only [neg_zero] using hDefect')⟩

end ZeroPair

section OriginalSeed

variable {n p w c ell : ℕ}
local notation "Idx" => Fin (n + 1)
local notation "Seat" => Fin (w + 1)
local notation "Head" => Matrix Seat Seat CohField

/-- The actual directed H26 receipts. In the occupied case the first two
fields are read from its complete earlier stencil; on vacancy they use a
true square cut. The right field is only off the actual stencil row. -/
structure H26OriginalRead (C : PhysicalCoframeCap n) (z : Idx)
    (hI : c + p + (w + 1) ≤ n + 1) (hK : c + ell + (w + 1) ≤ n + 1)
    (hE : ell + (w + 1) ≤ n + 1) (ρ : Seat → CohField) where
  weight : CohField
  left : ∀ u : Idx, u.val < c + p → u ≠ z → ∀ j : Seat,
    C.normalized u (strideWindow hI j) = 0
  row : ∀ j : Seat, C.normalized z (strideWindow hI j) = weight * ρ j
  right : ∀ i : Seat, i ≠ 0 → ∀ u : Idx, c + ell + (w + 1) ≤ u.val →
    C.normalized (strideWindow hK i) u = 0
  early : ∀ q < ell,
    columnCoefficients (C.normalized *ᵥ Pi.single (strideWindow hE (Fin.last w)) 1) q = 0

/-- Read H26 from the paid actual rectangles. An occupied rectangle is
provided by `actual_grid_cell_stencil`; a vacant one really is zero.
The earlier square cut supplies the whole response prefix separately. -/
theorem h26_original_read_of_stencils {D : Diagram}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (z : Idx) (hz : z.val = c)
    (hI : c + p + (w + 1) ≤ n + 1) (hK : c + ell + (w + 1) ≤ n + 1)
    (hE : ell + (w + 1) ≤ n + 1) (χ : CohField) (T : PowerSeries CohField)
    (bI bK : Bool) (cutE : HasPhysicalSquareCutBefore D ell)
    (hLeft : let Q := (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized
      ∀ i j : Idx, i.val < c + p → c + p ≤ j.val →
        Q i j = if bI then gridStencil c (p + w) χ T i j else 0)
    (hRight : let Q := (wholePhysicalCoframeCap (cellProfile D).2 ht).normalized
      ∀ i j : Idx, i.val < c + ell + (w + 1) → c + ell + (w + 1) ≤ j.val →
        Q i j = if bK then gridStencil (c + ell) (p + w) χ T i j else 0) :
    let Q := wholePhysicalCoframeCap (cellProfile D).2 ht
    let ρ : Seat → CohField := fun j => PowerSeries.coeff (w - j.val) T
    ∃ A : H26OriginalRead Q z hI hK hE ρ, A.weight = if bI then -χ⁻¹ else 0 := by
  let C := wholePhysicalCoframeCap (cellProfile D).2 ht
  let ρ : Seat → CohField := fun j => PowerSeries.coeff (w - j.val) T
  let μ := if bI then -χ⁻¹ else 0
  refine ⟨⟨μ, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro u hu hneq j
    have hn : u.val ≠ c := fun he => hneq (Fin.ext (he.trans hz.symm))
    have hpj : c + p ≤ (strideWindow hI j).val := Nat.le_add_right _ _
    rw [hLeft u _ hu hpj]
    cases bI <;> simp [gridStencil, hn]
  · intro j
    have hzc : z.val < c + p := by rw [hz]; omega
    have hpj : c + p ≤ (strideWindow hI j).val := Nat.le_add_right _ _
    have hspan : (strideWindow hI j).val ≤ c + (p + w) := by
      change c + p + j.val ≤ c + (p + w)
      have := j.isLt
      omega
    have hdiff : c + (p + w) - (strideWindow hI j).val = w - j.val := by
      change c + (p + w) - (c + p + j.val) = w - j.val
      omega
    rw [hLeft z _ hzc hpj]
    cases bI <;> simp [gridStencil, hz, hspan, hdiff, μ]
  · intro i hi u hu
    have hlt : (strideWindow hK i).val < c + ell + (w + 1) :=
      Nat.add_lt_add_left i.isLt (c + ell)
    have hne : (strideWindow hK i).val ≠ c + ell := by
      change c + ell + i.val ≠ c + ell
      intro he
      have hzero : (0 : Seat).val = 0 := rfl
      exact hi (Fin.ext (by rw [hzero]; omega))
    rw [hRight _ u hlt hu]
    cases bK <;> simp [gridStencil, hne]
  · intro q hq
    exact original_head_driver_zero_before_cut ht cutE (strideWindow hE (Fin.last w))
      (Nat.le_add_right _ _) q hq

private theorem h26_original_turn {D : Diagram} (hD : IsConnectedSkew D)
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hr : (cellProfile (rotate D)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap (cellProfile (rotate D)).2 hr).normalized =
      (wholePhysicalCoframeCap (cellProfile D).2.rotate
        ((profile_rotate_top (cellProfile D).2).trans ht)).normalized := by
  have hP := cellProfile_rotate hD
  generalize cellProfile (rotate D) = P at hP hr ⊢
  subst P
  rfl

set_option maxHeartbeats 1450000 in
-- Four original profiles and their physical derivative receipts must match one ambient field.
/-- A distinct same-read ending can seed a zero/zero first pair. The
comparison block must independently have native positive rows, and
the other actual direction has zero selected start weight. The source
differences vanish separately in their true directions. The observer
uses the derivative of the full unchanged original equality. -/
theorem original_h26_second_ending_zero_pair {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (htF : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htFr : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htHr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hpw : w < p) (hpe : p ≤ ell) (z : Idx) (hz : z.val = c)
    (hI : c + p + (w + 1) ≤ n + 1) (hK : c + ell + (w + 1) ≤ n + 1)
    (hE : ell + (w + 1) ≤ n + 1) (ρ : Seat → CohField) (hρ : ρ (Fin.last w) = 1)
    (f : H26OriginalRead (wholePhysicalCoframeCap (cellProfile F).2 htF) z hI hK hE ρ)
    (fr : H26OriginalRead (wholePhysicalCoframeCap (cellProfile (rotate F)).2 htFr) z hI hK hE ρ)
    (m : H26OriginalRead (wholePhysicalCoframeCap (cellProfile H).2 htH) z hI hK hE ρ)
    (mr : H26OriginalRead (wholePhysicalCoframeCap (cellProfile (rotate H)).2 htHr) z hI hK hE ρ)
    (hm : m.weight ≠ 0) (hmr : mr.weight = 0)
    (fStable : let Q := (wholePhysicalCoframeCap (cellProfile F).2 htF).normalized
      ∀ i : Seat, i ≠ 0 → Q (strideWindow hK i) (strideWindow hK (Fin.last w)) =
        Q (strideWindow hE i) (strideWindow hE (Fin.last w)))
    (frStable : let Q := (wholePhysicalCoframeCap (cellProfile (rotate F)).2 htFr).normalized
      ∀ i : Seat, i ≠ 0 → Q (strideWindow hK i) (strideWindow hK (Fin.last w)) =
        Q (strideWindow hE i) (strideWindow hE (Fin.last w)))
    (A A' L R : Head) (u : Seat → CohField)
    (hDefect : A - L = Matrix.vecMulVec u ρ)
    (hDefect' : A' - R = -(Matrix.vecMulVec u ρ)) (hu : u 0 = 0)
    (hEnd : (wholePhysicalCoframeCap (cellProfile H).2 htH).normalized.submatrix
      (strideWindow hK) (strideWindow hK) = A)
    (hEarlier : ∀ i : Seat, i ≠ 0 →
      (wholePhysicalCoframeCap (cellProfile H).2 htH).normalized
        (strideWindow hE i) (strideWindow hE (Fin.last w)) = L i (Fin.last w)) :
    A = L ∧ A' = R := by
  let CF := wholePhysicalCoframeCap (cellProfile F).2 htF
  let CG := wholePhysicalCoframeCap (cellProfile (rotate F)).2 htFr
  let CH := wholePhysicalCoframeCap (cellProfile H).2 htH
  let CI := wholePhysicalCoframeCap (cellProfile (rotate H)).2 htHr
  have hs : (cellProfile F).2.schur = (cellProfile H).2.schur := by
    simpa only [cellSchur_of_isConnectedSkew hF, cellSchur_of_isConnectedSkew hH] using hWhole
  have hsum : CH.normalized + CI.normalized = CF.normalized + CG.normalized := by
    have hFr : CG.normalized = _ := h26_original_turn hF htF htFr
    have hHr : CI.normalized = _ := h26_original_turn hH htH htHr
    rw [hFr, hHr]
    exact (whole_global_normalized_sum (cellProfile F).2 (cellProfile H).2 htF htH hs).symm
  let endHead := CH.normalized.submatrix (strideWindow hK) (strideWindow hK)
  let cmpHead := CH.normalized.submatrix (strideWindow hE) (strideWindow hE)
  apply first_zero_pair_of_h26_ending A A' L R endHead cmpHead u ρ m.weight hm
    hDefect hDefect' hu hρ hEnd hEarlier
  intro i hi
  have he := congrArg (fun Q : Matrix Idx Idx CohField =>
    rawLetterDerivation (ell + (Fin.last w).val)
      (Q (strideWindow hK i) (strideWindow hI (Fin.last w)))) hsum
  simp only [Matrix.add_apply, map_add] at he
  have hF' := physical_high_far_h26_positive_rows CF hpw hpe hI hK hE z hz f.weight ρ
    (Fin.last w) f.left f.row f.right f.early i (Fin.last w) hi
  have hFr' := physical_high_far_h26_positive_rows CG hpw hpe hI hK hE z hz fr.weight ρ
    (Fin.last w) fr.left fr.row fr.right fr.early i (Fin.last w) hi
  have hH' := physical_high_far_h26_positive_rows CH hpw hpe hI hK hE z hz m.weight ρ
    (Fin.last w) m.left m.row m.right m.early i (Fin.last w) hi
  have hHr' := physical_high_far_h26_positive_rows CI hpw hpe hI hK hE z hz mr.weight ρ
    (Fin.last w) mr.left mr.row mr.right mr.early i (Fin.last w) hi
  have hfStable : CF.normalized (strideWindow hK i) (strideWindow hK (Fin.last w)) =
      CF.normalized (strideWindow hE i) (strideWindow hE (Fin.last w)) := fStable i hi
  have hfrStable : CG.normalized (strideWindow hK i) (strideWindow hK (Fin.last w)) =
      CG.normalized (strideWindow hE i) (strideWindow hE (Fin.last w)) := frStable i hi
  rw [hF', hFr', hH', hHr', hfStable, hfrStable, hmr] at he
  change m.weight *
    (CH.normalized (strideWindow hK i) (strideWindow hK (Fin.last w)) -
      CH.normalized (strideWindow hE i) (strideWindow hE (Fin.last w))) *
    ρ (Fin.last w) = 0
  simpa only [sub_self, mul_zero, zero_mul, add_zero] using he

end OriginalSeed

end SkewRestorationBash
