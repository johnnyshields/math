/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryParityRestore
import SkewRestorationBash.LivePoleInventory
import SkewRibbonRecognition.Comparison.CurrentDegree

/-!
# Native HH source balance from the original first row

In `rs:cap-log-gradients`, the two mate first rows agree at positive inputs.
Their greatest positive input is therefore a doubled negative monic corner.
The original paired row transports both occurrences, not just their sum of
ranks. A live overlap and a spanning HH zero have different actual row counts,
and so cannot have the same monic whole. Nonspanning and empty zero heads
supply no full-width corner.
-/

open scoped BigOperators Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField CohRing cohLetters physSpec physInclude
  physSpec_letterOf letterOf_map)
open SkewCoframeRigidity.FixedCap (letterDeriv letterDeriv_apply_letter letterDeriv_mul)

/-- The normalized monic corner factor at an actual positive top raw. -/
structure OrdinaryAffineMonic (v : ℕ) where
  value : CohField
  nonzero : value ≠ 0
  slope : letterDeriv v value = 1

private def OrdinaryAffineMonic.cast {v w : ℕ} (p : OrdinaryAffineMonic v)
    (h : v = w) : OrdinaryAffineMonic w :=
  ⟨p.value, p.nonzero, h ▸ p.slope⟩

/-- An actual monic of the form `h_v + b` has its expected slope. -/
noncomputable def OrdinaryAffineMonic.of_lower (v : ℕ) (b : CohField) (hb : letterDeriv v b = 0)
    (hn : cohLetters v + b ≠ 0) : OrdinaryAffineMonic v :=
  ⟨cohLetters v + b, hn, by simp [letterDeriv_apply_letter, hb]⟩

/-- A greatest positive row coefficient is vacant or is the negative reciprocal
of its actual monic. Genuine units only affect coordinate zero and are not
included in a positive corner observation. -/
inductive OrdinaryPositiveCorner (v : ℕ) : CohField → Prop
  | absent : OrdinaryPositiveCorner v 0
  | occupied (p : OrdinaryAffineMonic v) : OrdinaryPositiveCorner v (-(p.value)⁻¹)

private theorem ordinary_monic_corner_ne_zero {v : ℕ} (p : OrdinaryAffineMonic v) :
    -(p.value)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero p.nonzero)

private theorem OrdinaryPositiveCorner.physical_derivative {v : ℕ} {x : CohField}
    (hx : OrdinaryPositiveCorner v x) : letterDeriv v x = x * x := by
  cases hx with
  | absent => simp
  | occupied p =>
    let x := -(p.value)⁻¹
    change letterDeriv v x = x * x
    have hp : p.value * x = -1 := by
      change p.value * -(p.value)⁻¹ = -1
      rw [mul_neg, mul_inv_cancel₀ p.nonzero]
    have hd := congrArg (letterDeriv v) hp
    have hneg : letterDeriv v (-1 : CohField) = 0 := by
      simp only [map_neg, SkewCoframeRigidity.FixedCap.letterDeriv_one, neg_zero]
    change letterDeriv v (p.value * x) = letterDeriv v (-1) at hd
    rw [letterDeriv_mul, p.slope, mul_one, hneg] at hd
    apply mul_left_cancel₀ p.nonzero
    calc
      p.value * letterDeriv v x = -x := by linear_combination hd
      _ = p.value * (x * x) := by rw [← mul_assoc, hp, neg_one_mul]

/-- The original corner sum determines the unordered pair of actual corner
values, with multiplicities and vacancies. Its derivative gives the second
power sum, since every occupied corner satisfies `∂x = x²`. -/
theorem ordinary_positive_corner_inventory {v : ℕ} {a b c d : CohField}
    (ha : OrdinaryPositiveCorner v a) (hb : OrdinaryPositiveCorner v b)
    (hc : OrdinaryPositiveCorner v c) (hd : OrdinaryPositiveCorner v d) (h : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hs : a * a + b * b = c * c + d * d := by
    have h' := congrArg (letterDeriv v) h
    simpa only [map_add, ha.physical_derivative, hb.physical_derivative,
      hc.physical_derivative, hd.physical_derivative] using h'
  have h2 : (2 : CohField) * (a * b) = 2 * (c * d) := by
    linear_combination (a + b + c + d) * h - hs
  have hp : a * b = c * d := mul_left_cancel₀ two_ne_zero h2
  have hz : (c - a) * (c - b) = 0 := by linear_combination hp - c * h
  rcases mul_eq_zero.mp hz with hca | hcb
  · have e := sub_eq_zero.mp hca
    exact Or.inl ⟨e.symm, add_left_cancel (by simpa only [e] using h)⟩
  · have e := sub_eq_zero.mp hcb
    have h' : b + a = b + d := by
      rw [add_comm b a]
      simpa only [e] using h
    exact Or.inr ⟨add_left_cancel h', e.symm⟩

/-- Two possible negative corners cannot cancel at the fresh top. -/
theorem ordinary_positive_corner_sum_eq_zero {v : ℕ} {a b : CohField}
    (ha : OrdinaryPositiveCorner v a) (hb : OrdinaryPositiveCorner v b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hz : a + b = (0 : CohField) + 0 := by simpa only [zero_add] using h
  exact (ordinary_positive_corner_inventory ha hb .absent .absent hz).elim id id

/-- An occupied doubled mate corner cannot come from one source occurrence.
If both source corners are present, their actual monics are both the mate monic. -/
theorem ordinary_doubled_corner_identifies_both {v : ℕ} (A : OrdinaryAffineMonic v)
    {b c : CohField} (hb : OrdinaryPositiveCorner v b) (hc : OrdinaryPositiveCorner v c)
    (h : (-(A.value)⁻¹) + (-(A.value)⁻¹) = b + c) :
    b = -(A.value)⁻¹ ∧ c = -(A.value)⁻¹ := by
  rcases ordinary_positive_corner_inventory (.occupied A) (.occupied A) hb hc h with
    ⟨hm, hp⟩ | ⟨hp, hm⟩
  · exact ⟨hm.symm, hp.symm⟩
  · exact ⟨hm.symm, hp.symm⟩

/-- The farthest positive input in a complete first row. `far = 0` means
there is no positive leading component of that row (the head may be empty).
An occupied far input carries a genuine negative monic, not just a value
known to be nonzero. -/
structure OrdinaryLeadingRow (w : ℕ) (r : Fin (w + 1) → CohField) where
  far : ℕ
  bound : far ≤ w
  beyond : ∀ q, far < q.val → r q = 0
  corner : ∀ q, 0 < q.val → q.val = far → ∃ p : OrdinaryAffineMonic far, r q = -(p.value)⁻¹

/-- The actual own cap normalization cannot change the last nonzero first-row
input. At the endpoint the right multiplier contributes only its unit diagonal. -/
noncomputable def ordinary_leading_row_of_cutoff {w m n : ℕ} (L : BiasLocalRead w m n)
    (f : MvPolynomial ℕ+ ℤ →+* CohField) (v : Fin (w + 1))
    (hRaw : ∀ q : Fin (w + 1), v.val < q.val → L.head.embeddedInverse f 0 q = 0)
    (hc : 0 < v.val → ∃ p : OrdinaryAffineMonic v.val,
      L.head.embeddedInverse f 0 v = -(p.value)⁻¹) :
    OrdinaryLeadingRow w (L.normalizedHead f 0) := by
  let P := L.head.embeddedInverse f
  let g := columnCoefficients (L.cap.capCreation f)
  refine ⟨v.val, Nat.lt_succ_iff.mp v.isLt, ?_, ?_⟩
  · intro q hq
    rw [L.normalizedHead_first_row, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : v.val < i.val
    · rw [hRaw i hi, zero_mul]
    · have hn : ¬ q.val ≤ i.val := by omega
      change P 0 i * Shields.toeplitzLower g (w + 1) i q = 0
      rw [Shields.toeplitzLower_apply, ite_eq_right hn, mul_zero]
  · intro q hq he
    have hqv : q = v := Fin.ext he
    subst q
    obtain ⟨χ, hχ⟩ := hc hq
    refine ⟨χ, ?_⟩
    unfold BiasLocalRead.normalizedHead
    rw [ordinary_max_crossing_slot]
    · exact hχ
    · intro i j hi _ hstrict
      have hi0 : i = 0 := le_antisymm hi (Fin.zero_le i)
      subst i
      exact hstrict.elim (fun h => (lt_irrefl _ h).elim)
        (fun h => hRaw j (Fin.lt_def.mp h))

/-- A genuine cut after a leading connected component supplies the raw row cutoff. -/
noncomputable def ordinary_leading_row_of_cut {w m n : ℕ} (L : BiasLocalRead w m n)
    (f : MvPolynomial ℕ+ ℤ →+* CohField) (v : Fin (w + 1))
    (cut : ordinarySeatCut (L.head.embeddedInverse f) (v.val + 1))
    (hc : 0 < v.val → ∃ p : OrdinaryAffineMonic v.val,
      L.head.embeddedInverse f 0 v = -(p.value)⁻¹) :
    OrdinaryLeadingRow w (L.normalizedHead f 0) :=
  ordinary_leading_row_of_cutoff L f v
    (fun q hq => cut 0 q (by simp) (Nat.succ_le_of_lt hq)) hc

/-- If the actual head has no output at zero, the complete first row vanishes.
This covers the empty head without fabricating a positive pole. -/
def ordinary_leading_row_of_missing_zero {w m n : ℕ} (L : BiasLocalRead w m n)
    (f : MvPolynomial ℕ+ ℤ →+* CohField) (h : ∀ i, L.head.cols i ≠ 0) :
    OrdinaryLeadingRow w (L.normalizedHead f 0) :=
  ⟨0, Nat.zero_le _, fun q _ => L.normalizedHead_first_row_zero f h q,
    fun _ hpos hz => (Nat.ne_of_gt hpos hz).elim⟩

private theorem OrdinaryLeadingRow.top_response {w : ℕ} {r : Fin (w + 1) → CohField}
    (L : OrdinaryLeadingRow w r) (q : Fin (w + 1)) (hq : 0 < q.val) (h : L.far ≤ q.val) :
    OrdinaryPositiveCorner q.val (r q) := by
  rcases lt_or_eq_of_le h with hlt | he
  · rw [L.beyond q hlt]
    exact .absent
  · obtain ⟨p, hp⟩ := L.corner q hq he.symm
    rw [hp]
    exact OrdinaryPositiveCorner.occupied (p.cast he)

/-- Read the actual greatest positive coordinate across all four rows. With a
common mate upper row, the source has no positive input if the mate has none;
otherwise it has the two identical negative monic corners at that coordinate.
No pole can cancel a smaller or an absent leading input. -/
theorem ordinary_common_positive_leading_rows {w : ℕ}
    (hm hp fm fp : Fin (w + 1) → CohField)
    (Hm : OrdinaryLeadingRow w hm) (Hp : OrdinaryLeadingRow w hp)
    (Fm : OrdinaryLeadingRow w fm) (Fp : OrdinaryLeadingRow w fp)
    (hEqual : ∀ q, 0 < q.val → hm q = hp q)
    (hFull : ∀ q, hm q + hp q = fm q + fp q) :
    (Hm.far = 0 ∧ Hp.far = 0 ∧ Fm.far = 0 ∧ Fp.far = 0) ∨
    ∃ q : Fin (w + 1), 0 < q.val ∧ q.val = Hm.far ∧ q.val = Hp.far ∧
      q.val = Fm.far ∧ q.val = Fp.far ∧ ∃ p : OrdinaryAffineMonic q.val,
        hm q = -(p.value)⁻¹ ∧ hp q = -(p.value)⁻¹ ∧ fm q = -(p.value)⁻¹ ∧
          fp q = -(p.value)⁻¹ := by
  let greatest := max (max Hm.far Hp.far) (max Fm.far Fp.far)
  have hHm : Hm.far ≤ greatest := (le_max_left _ _).trans (le_max_left _ _)
  have hHp : Hp.far ≤ greatest := (le_max_right _ _).trans (le_max_left _ _)
  have hFm : Fm.far ≤ greatest := (le_max_left _ _).trans (le_max_right _ _)
  have hFp : Fp.far ≤ greatest := (le_max_right _ _).trans (le_max_right _ _)
  by_cases hzero : greatest = 0
  · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
  have hbound : greatest ≤ w := max_le (max_le Hm.bound Hp.bound) (max_le Fm.bound Fp.bound)
  let q : Fin (w + 1) := ⟨greatest, Nat.lt_succ_of_le hbound⟩
  have hq : 0 < q.val := Nat.pos_of_ne_zero hzero
  have e := hEqual q hq
  have hh := hFull q
  have hF₁ := Fm.top_response q hq hFm
  have hF₂ := Fp.top_response q hq hFp
  have hn : hm q ≠ 0 := by
    intro h
    have hpz : hp q = 0 := e.symm.trans h
    rw [h, hpz, zero_add] at hh
    have hz := ordinary_positive_corner_sum_eq_zero hF₁ hF₂ hh.symm
    have hStrict {r : Fin (w + 1) → CohField} (L : OrdinaryLeadingRow w r)
        (hLe : L.far ≤ greatest) (hr : r q = 0) : L.far < greatest := by
      rcases lt_or_eq_of_le hLe with ht | ht
      · exact ht
      · obtain ⟨p, hp⟩ := L.corner q hq ht.symm
        exact (ordinary_monic_corner_ne_zero p (hp.symm.trans hr)).elim
    have h1 := hStrict Hm hHm h
    have h2 := hStrict Hp hHp hpz
    have h3 := hStrict Fm hFm hz.1
    have h4 := hStrict Fp hFp hz.2
    have ht : greatest < greatest :=
      max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨h1, h2⟩, max_lt_iff.mpr ⟨h3, h4⟩⟩
    exact (lt_irrefl _ ht)
  have isFar {r : Fin (w + 1) → CohField} (L : OrdinaryLeadingRow w r)
      (hLe : L.far ≤ greatest) (hr : r q ≠ 0) : q.val = L.far := by
    rcases lt_or_eq_of_le hLe with ht | ht
    · exact (hr (L.beyond q ht)).elim
    · exact ht.symm
  have hM := isFar Hm hHm hn
  obtain ⟨p, hpM⟩ := Hm.corner q hq hM
  let p' : OrdinaryAffineMonic q.val := p.cast hM.symm
  have hm' : hm q = -(p'.value)⁻¹ := hpM
  have hp' : hp q = -(p'.value)⁻¹ := e.symm.trans hm'
  rw [hm', hp'] at hh
  obtain ⟨hf', hfp'⟩ := ordinary_doubled_corner_identifies_both p' hF₁ hF₂ hh
  exact Or.inr ⟨q, hq, isFar Hm hHm hn, isFar Hp hHp (fun hz => hn (e.trans hz)),
    isFar Fm hFm (fun hz => ordinary_monic_corner_ne_zero p' (hf'.symm.trans hz)),
    isFar Fp hFp (fun hz => ordinary_monic_corner_ne_zero p' (hfp'.symm.trans hz)),
    p', hm', hp', hf', hfp'⟩

private theorem ordinary_bias_eval_matrix (w : ℕ) :
    (biasIntegralRaw w).map ordinaryPhysicalBiasEval = physicalRawMatrix (w + 1) := by
  let h : 0 + (w + 1) ≤ w + 1 := by simp
  have eWin (i : Fin (w + 1)) : strideWindow h i = i := Fin.ext (Nat.zero_add _)
  have he := ordinary_physical_raw_window h
  apply Matrix.ext
  intro i j
  have hij := congrArg (fun A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => A i j) he
  change physicalRawMatrix (w + 1) (strideWindow h i) (strideWindow h j) = _ at hij
  rw [eWin i, eWin j] at hij
  exact hij.symm

private theorem ordinary_bias_eval_det_unit {w n : ℕ} (B : BiasBoard w n) :
    IsUnit (B.integralMatrix.map ordinaryPhysicalBiasEval).det := by
  rw [show (B.integralMatrix.map ordinaryPhysicalBiasEval).det =
    ordinaryPhysicalBiasEval B.integralMatrix.det from (ordinaryPhysicalBiasEval.map_det _).symm,
    isUnit_iff_ne_zero]
  intro hz
  have hz' : B.integralMatrix.det = 0 :=
    ordinary_physical_bias_eval_injective (hz.trans ordinaryPhysicalBiasEval.map_zero.symm)
  exact B.integralMatrix_det_mod_two (by rw [hz', map_zero])

private theorem ordinary_physical_bias_inverse_derivative {w n v : ℕ}
    (B : BiasBoard w n) (hv : 0 < v) :
    let P := B.embeddedInverse ordinaryPhysicalBiasEval
    matrixDerivative (rawLetterDerivation v) P = P * physicalShift (w + 1) v * P := by
  let rows : Fin n ↪ Fin (w + 1) := ⟨B.rows, B.rows_strict.injective⟩
  let cols : Fin n ↪ Fin (w + 1) := ⟨B.cols, B.cols_strict.injective⟩
  let A := B.integralMatrix.map ordinaryPhysicalBiasEval
  have hA : (physicalRawMatrix (w + 1)).submatrix rows cols = A := by
    rw [← ordinary_bias_eval_matrix]
    rfl
  exact physical_embedded_inverse_derivative hv rows cols A⁻¹
    (by rw [hA]; exact Matrix.mul_nonsing_inv A (ordinary_bias_eval_det_unit B))
    (by rw [hA]; exact Matrix.nonsing_inv_mul A (ordinary_bias_eval_det_unit B))

private theorem ordinary_first_row_shift_square {w : ℕ}
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (v : Fin (w + 1))
    (hCut : ∀ q : Fin (w + 1), v.val < q.val → P 0 q = 0) :
    (P * physicalShift (w + 1) v.val * P) 0 v = P 0 v * P 0 v := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single v]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
    · rw [physical_shift_apply, Fin.val_zero, zero_add, ite_eq_left rfl, one_mul]
    · intro j _ hj
      have hj' : v.val ≠ j.val + v.val := by
        have hpos : 0 < j.val := Fin.pos_iff_ne_zero.mpr hj
        omega
      rw [physical_shift_apply, ite_eq_right hj', zero_mul]
    · simp
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hlt' : i.val < v.val := Fin.lt_def.mp hlt
      have hx : (physicalShift (w + 1) v.val * P) i v = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [physical_shift_apply, ite_eq_right (show i.val ≠ j.val + v.val by omega), zero_mul]
      rw [hx, mul_zero]
    · rw [hCut i (Fin.lt_def.mp hgt), zero_mul]
  · simp

/-- At the last nonzero positive first-row input the physical derivative
inserts exactly one occurrence of its raw. Thus `∂a = a²`, and the actual
negative reciprocal of `a` has slope one. This uses the full head inverse,
without choosing any abstract connected representative. -/
theorem ordinary_physical_last_input_monic {w n : ℕ} (B : BiasBoard w n)
    (v : Fin (w + 1)) (hv : 0 < v.val)
    (hCut : ∀ q : Fin (w + 1), v.val < q.val → B.embeddedInverse ordinaryPhysicalBiasEval 0 q = 0)
    (hn : B.embeddedInverse ordinaryPhysicalBiasEval 0 v ≠ 0) :
    ∃ p : OrdinaryAffineMonic v.val,
      B.embeddedInverse ordinaryPhysicalBiasEval 0 v = -(p.value)⁻¹ := by
  let P := B.embeddedInverse ordinaryPhysicalBiasEval
  let a := P 0 v
  let p := -(a⁻¹)
  have hd := congrArg (fun Q : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => Q 0 v)
    (ordinary_physical_bias_inverse_derivative B hv)
  change letterDeriv v.val a = (P * physicalShift (w + 1) v.val * P) 0 v at hd
  rw [ordinary_first_row_shift_square P v hCut] at hd
  have ha : a ≠ 0 := hn
  have hpa : p * a = -1 := by
    change -(a⁻¹) * a = -1
    rw [neg_mul, inv_mul_cancel₀ ha]
  have hda := congrArg (letterDeriv v.val) hpa
  have hproduct : p * (a * a) = -a := by rw [← mul_assoc, hpa, neg_one_mul]
  have hneg : letterDeriv v.val (-1 : CohField) = 0 := by
    simp only [map_neg, SkewCoframeRigidity.FixedCap.letterDeriv_one, neg_zero]
  change letterDeriv v.val a = a * a at hd
  change letterDeriv v.val (p * a) = letterDeriv v.val (-1) at hda
  rw [letterDeriv_mul, hd, hproduct, hneg] at hda
  have ha' : a * letterDeriv v.val p = a * 1 := by linear_combination hda
  refine ⟨⟨p, neg_ne_zero.mpr (inv_ne_zero ha), mul_left_cancel₀ ha ha'⟩, ?_⟩
  change a = -(-(a⁻¹))⁻¹
  rw [inv_neg, inv_inv, neg_neg]

/-- Every actual physical head supplies its own greatest positive input
receipt. Zero or genuine unit at input zero requires no positive prime. -/
noncomputable def ordinary_physical_leading_row {w m n : ℕ} (L : BiasLocalRead w m n) :
    OrdinaryLeadingRow w (L.normalizedHead ordinaryPhysicalBiasEval 0) := by
  classical
  let P := L.head.embeddedInverse ordinaryPhysicalBiasEval
  let s := Finset.univ.filter (fun q : Fin (w + 1) => 0 < q.val ∧ P 0 q ≠ 0)
  have mem (q : Fin (w + 1)) : q ∈ s ↔ 0 < q.val ∧ P 0 q ≠ 0 := by simp [s]
  by_cases hs : s.Nonempty
  · let v := s.max' hs
    have hCut (q : Fin (w + 1)) (hq : v.val < q.val) : P 0 q = 0 := by
      by_contra hn
      have hq' := (mem q).mpr ⟨(Nat.zero_le _).trans_lt hq, hn⟩
      exact (not_le_of_gt hq) (Fin.le_def.mp (Finset.le_max' s q hq'))
    exact ordinary_leading_row_of_cutoff L ordinaryPhysicalBiasEval v hCut
      (fun hv => ordinary_physical_last_input_monic L.head v hv hCut
        ((mem v).mp (Finset.max'_mem s hs)).2)
  · exact ordinary_leading_row_of_cutoff L ordinaryPhysicalBiasEval 0
      (fun q hq => by
        by_contra hn
        exact hs ⟨q, (mem q).mpr ⟨hq, hn⟩⟩)
      (fun hpos => (Nat.lt_irrefl 0 hpos).elim)

section NativeRanks

open SkewGluing (Profile Lambda barekatIrreducibility)
open SkewRibbonRecognition.Comparison (dh cornerIdx kappa_ne_zero schur_not_dvd_kappa
  totalDegree_schur)

/-- The genuine row deletion in the ordinary head table lowers the rank by
one. Range equality is on the actual flags, including any common units. -/
theorem ordinary_flag_count_after_delete {w m n : ℕ}
    (M : BiasBoard w m) (W : BiasBoard w n) (s : Fin (w + 1))
    (hs : s ∈ Set.range W.rows)
    (hrow : Set.range M.rows = Set.range W.rows \ {s}) : m + 1 = n := by
  classical
  let Rm := Finset.univ.image M.rows
  let Rw := Finset.univ.image W.rows
  have hRm : Rm.card = m := by
    rw [Finset.card_image_of_injective _ M.rows_strict.injective,
      Finset.card_univ, Fintype.card_fin]
  have hRw : Rw.card = n := by
    rw [Finset.card_image_of_injective _ W.rows_strict.injective,
      Finset.card_univ, Fintype.card_fin]
  have hmem : s ∈ Rw := by simpa [Rw, Set.mem_range] using hs
  have hR : Rm = Rw.erase s := by
    apply Finset.ext
    intro x
    have hx := Set.ext_iff.mp hrow x
    simpa [Rm, Rw, Finset.mem_erase, Set.mem_range, and_comm] using hx
  rw [hR, Finset.card_erase_of_mem hmem, hRw] at hRm
  have hpos : 0 < n := hRw ▸ Finset.card_pos.mpr ⟨s, hmem⟩
  omega

/-- The same complete monic can never come from two different connected ranks.
Otherwise the larger actual connected Schur prime would divide either the
smaller whole or its own proper cofactor. The proof does not need literal
identification of connected flags. -/
theorem ordinary_rank_eq_of_same_connected_monic {r s : ℕ} (P : Profile r) (Q : Profile s)
    (e : Lambda →+* CohField) (he : Function.Injective e)
    (h : e P.schur / e (dh (cornerIdx P) P.schur) =
      e Q.schur / e (dh (cornerIdx Q) Q.schur)) : r = s := by
  have hcross : P.schur * dh (cornerIdx Q) Q.schur =
      Q.schur * dh (cornerIdx P) P.schur := by
    apply he
    simp only [map_mul]
    exact (div_eq_div_iff ((map_ne_zero_iff e he).mpr (kappa_ne_zero P))
      ((map_ne_zero_iff e he).mpr (kappa_ne_zero Q))).mp h
  have rule {a b : ℕ} (U : Profile a) (V : Profile b) (hgt : b < a)
      (hx : U.schur * dh (cornerIdx V) V.schur = V.schur * dh (cornerIdx U) U.schur) : False := by
    have hdiv : U.schur ∣ V.schur * dh (cornerIdx U) U.schur :=
      ⟨dh (cornerIdx V) V.schur, hx.symm⟩
    rcases ((barekatIrreducibility a U).prime.dvd_or_dvd hdiv) with hs | hs
    · have hle := totalDegree_le_of_dvd_of_isDomain hs (barekatIrreducibility b V).ne_zero
      rw [totalDegree_schur, totalDegree_schur] at hle
      omega
    · exact schur_not_dvd_kappa U hs
  rcases lt_trichotomy r s with hlt | heq | hgt
  · exact (rule Q P hlt hcross.symm).elim
  · exact heq
  · exact (rule P Q hgt hcross).elim

/-- A full-width source corner that is actually present is the monic of the
connected marked board at its actual positive rank. If absent, the head can be
empty or split; a live source is never admitted on that branch. -/
inductive OrdinaryNativeTop (e : Lambda →+* CohField) (rank : ℕ) (live : Bool) :
    CohField → Prop
  | absent (hzero : live = false) : OrdinaryNativeTop e rank live 0
  | present {r : ℕ} (P : Profile r) (hr : rank = r + 1) :
      OrdinaryNativeTop e rank live (-(e P.schur / e (dh (cornerIdx P) P.schur))⁻¹)

private theorem ordinary_native_top_ne_zero {r : ℕ} (P : Profile r)
    (e : Lambda →+* CohField) (he : Function.Injective e) :
    -(e P.schur / e (dh (cornerIdx P) P.schur))⁻¹ ≠ 0 :=
  neg_ne_zero.mpr (inv_ne_zero (div_ne_zero
    ((map_ne_zero_iff e he).mpr (barekatIrreducibility r P).ne_zero)
    ((map_ne_zero_iff e he).mpr (kappa_ne_zero P))))

/-- At full width the two equal observed source corners force equal native
bits. In the HH table an asymmetric pair has different ranks: the zero
head deletes one genuine row and one genuine column of the live head. -/
theorem ordinary_native_bits_balanced_at_equal_corner {rankM rankP m : ℕ}
    {bitM bitP : Bool} {x y : CohField}
    (e : Lambda →+* CohField) (he : Function.Injective e)
    (hrM : rankM = m + bitM.toNat) (hrP : rankP = m + bitP.toNat)
    (hM : OrdinaryNativeTop e rankM bitM x) (hP : OrdinaryNativeTop e rankP bitP y)
    (h : x = y) : bitM = bitP := by
  cases hM with
  | absent hm =>
    cases hP with
    | absent hp => exact hm.trans hp.symm
    | present Q _ => exact (ordinary_native_top_ne_zero Q e he h.symm).elim
  | present P hPM =>
    cases hP with
    | absent _ => exact (ordinary_native_top_ne_zero P e he h).elim
    | present Q hQP =>
      have heq := ordinary_rank_eq_of_same_connected_monic P Q e he
        (inv_injective (neg_injective h))
      have hr : rankM = rankP := (hPM.trans (congrArg (· + 1) heq)).trans hQP.symm
      have hnat : bitM.toNat = bitP.toNat := by omega
      cases bitM <;> cases bitP <;> simp_all


/-- At the two full-width extremes the lower unit gauge does not change
the upper corner, even when the head is empty or split. -/
theorem BiasLocalRead.ordinary_full_width_corner {w m n : ℕ} (L : BiasLocalRead w m n)
    (f : MvPolynomial ℕ+ ℤ →+* CohField) :
    L.normalizedHead f 0 (Fin.last w) = L.head.embeddedInverse f 0 (Fin.last w) := by
  unfold BiasLocalRead.normalizedHead
  apply ordinary_max_crossing_slot
  intro i j hi hj hstrict
  have hi0 : i = 0 := le_antisymm hi (Fin.zero_le i)
  have hjw : j = Fin.last w := le_antisymm (Fin.le_last j) hj
  subst i
  subst j
  exact hstrict.elim (fun h => (lt_irrefl _ h).elim) (fun h => (lt_irrefl _ h).elim)

/-- An actual full-width head coefficient is an occupied or absent physical
corner without any assumption of connectedness or identification of flags. -/
theorem ordinary_physical_full_width_response {w m n : ℕ} (hw : 0 < w)
    (L : BiasLocalRead w m n) :
    OrdinaryPositiveCorner w (L.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)) := by
  rw [L.ordinary_full_width_corner]
  by_cases hz : L.head.embeddedInverse ordinaryPhysicalBiasEval 0 (Fin.last w) = 0
  · rw [hz]
    exact .absent
  obtain ⟨p, h⟩ := ordinary_physical_last_input_monic L.head (Fin.last w) hw
    (fun q hq => ((Nat.not_lt_of_ge (Nat.lt_succ_iff.mp q.isLt)) hq).elim) hz
  rw [h]
  exact .occupied p

/-- A genuine square cut inside the full-width head supplies the absent
corner case of the native table. The head need not be empty. -/
theorem ordinary_native_top_of_split {w m n : ℕ} (L : BiasLocalRead w m n)
    (f : MvPolynomial ℕ+ ℤ →+* CohField) (e : Lambda →+* CohField)
    (cut : ℕ) (hc : 0 < cut) (hw : cut ≤ w)
    (hCut : ordinarySeatCut (L.head.embeddedInverse f) cut) :
    OrdinaryNativeTop e n false (L.normalizedHead f 0 (Fin.last w)) := by
  rw [L.ordinary_full_width_corner f]
  have hz : L.head.embeddedInverse f 0 (Fin.last w) = 0 :=
    hCut 0 (Fin.last w) (by simpa only [Fin.val_zero] using hc)
      (by simpa only [Fin.val_last] using hw)
  rw [hz]
  exact .absent rfl

/-- A literal square cut in the sorted weak flags kills the full-width corner.
The lower block of the inverse is not deleted or assumed to vanish. -/
private theorem ordinary_full_width_zero_of_flag_cut {w m n : ℕ}
    (L : BiasLocalRead w m n) (c : ℕ) (hc : 0 < c) (hw : c ≤ w)
    (hcut : HasSquareCutBefore (fun i => (L.head.rows i).val) (fun i => (L.head.cols i).val) c) :
    L.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w) = 0 := by
  let r : Fin n ↪ Fin (w + 1) := ⟨L.head.rows, L.head.rows_strict.injective⟩
  let k : Fin n ↪ Fin (w + 1) := ⟨L.head.cols, L.head.cols_strict.injective⟩
  let A := L.head.integralMatrix.map ordinaryPhysicalBiasEval
  have ha : (physicalRawMatrix (w + 1)).submatrix r k = A := by
    rw [← ordinary_bias_eval_matrix]
    rfl
  have hib : A⁻¹ * (physicalRawMatrix (w + 1)).submatrix r k = 1 := by
    rw [ha]
    exact Matrix.nonsing_inv_mul _ (ordinary_bias_eval_det_unit L.head)
  rw [L.ordinary_full_width_corner]
  exact ordinary_raw_cut_of_square_flags r k A⁻¹ hib c hcut 0 (Fin.last w)
    (by simpa only [Fin.val_zero] using hc) (by simpa only [Fin.val_last] using hw)

open SkewRibbonRecognition.Comparison (jtMatrix jtMatrix_map_dh derivation_det_eq_trace
  det_jtMatrix_zero) in
/-- The connected full-width certificate is obtained from its actual
embedded inverse. `hMat` matches the original physical retained entries
in the profile's own indexing, so no Schur-equivalent board is substituted. -/
theorem ordinary_connected_native_top_of_matrix {w r : ℕ} (P : Profile r)
    (e : Lambda →+* CohField) (_he : Function.Injective e)
    (rows cols : Fin (r + 1) ↪ Fin (w + 1))
    (hrow : rows 0 = Fin.last w) (hcol : cols (Fin.last r) = 0)
    (A : Matrix (Fin (r + 1)) (Fin (r + 1)) CohField)
    (hMat : A = (jtMatrix P 0).map e) (live : Bool) :
    OrdinaryNativeTop e (r + 1) live (embeddedNegativeInverse rows cols A⁻¹ 0 (Fin.last w)) := by
  have hAdj : (jtMatrix P 0).adjugate (Fin.last r) 0 = dh (cornerIdx P) P.schur := by
    rw [← det_jtMatrix_zero P, derivation_det_eq_trace, jtMatrix_map_dh, Matrix.trace_mul_single]
    simp
  have hDet : A.det = e P.schur := by
    rw [hMat, ← det_jtMatrix_zero P]
    exact (e.map_det _).symm
  have hAdjMap : A.adjugate (Fin.last r) 0 = e (dh (cornerIdx P) P.schur) := by
    rw [hMat]
    have hh : (jtMatrix P 0).adjugate.map e = ((jtMatrix P 0).map e).adjugate :=
      e.map_adjugate _
    rw [← hh, Matrix.map_apply, hAdj]
  have hp : embeddedNegativeInverse rows cols A⁻¹ 0 (Fin.last w) =
      -(e P.schur / e (dh (cornerIdx P) P.schur))⁻¹ := by
    rw [← hrow, ← hcol, embedded_entry_at_flags, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_apply, smul_eq_mul, hDet, hAdjMap, inv_div, div_eq_mul_inv]
    ring
  rw [hp]
  exact .present P rfl

/-- Apply the connected corner computation to the actual local normalized
head. The two literal flag ranges allow the increasing board to be read
in the connected profile's own indexing. -/
theorem ordinary_native_top_of_matched_connected_head {w m r : ℕ}
    (L : BiasLocalRead w m (r + 1)) (P : Profile r)
    (e : Lambda →+* CohField) (he : Function.Injective e)
    (rows cols : Fin (r + 1) ↪ Fin (w + 1))
    (hr : Set.range rows = Set.range L.head.rows)
    (hc : Set.range cols = Set.range L.head.cols)
    (hrow : rows 0 = Fin.last w) (hcol : cols (Fin.last r) = 0)
    (hMat : ((biasIntegralRaw w).map ordinaryPhysicalBiasEval).submatrix rows cols =
      (SkewRibbonRecognition.Comparison.jtMatrix P 0).map e) (live : Bool) :
    OrdinaryNativeTop e (r + 1) live
      (L.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)) := by
  let H := (biasIntegralRaw w).map ordinaryPhysicalBiasEval
  let A := H.submatrix rows cols
  let rm : Fin (r + 1) ↪ Fin (w + 1) := ⟨L.head.rows, L.head.rows_strict.injective⟩
  let cm : Fin (r + 1) ↪ Fin (w + 1) := ⟨L.head.cols, L.head.cols_strict.injective⟩
  let D := L.head.integralMatrix.map ordinaryPhysicalBiasEval
  have hA : IsUnit A.det := by
    have hdet : A.det = e P.schur := by
      change (H.submatrix rows cols).det = _
      rw [hMat, ← SkewRibbonRecognition.Comparison.det_jtMatrix_zero P]
      exact (e.map_det _).symm
    rw [hdet, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff e he).mpr (barekatIrreducibility r P).ne_zero
  have hD : IsUnit D.det := ordinary_bias_eval_det_unit L.head
  have hraw : L.head.embeddedInverse ordinaryPhysicalBiasEval =
      embeddedNegativeInverse rows cols A⁻¹ := by
    change embeddedNegativeInverse rm cm D⁻¹ = _
    exact embedded_inverse_eq_of_flag_ranges rm cm rows cols H D⁻¹ A⁻¹
      (Matrix.nonsing_inv_mul _ hD) (Matrix.mul_nonsing_inv _ hA) hr.symm hc.symm
  rw [L.ordinary_full_width_corner, hraw]
  exact ordinary_connected_native_top_of_matrix P e he rows cols hrow hcol A hMat live

theorem ordinary_native_complete_eval_injective : Function.Injective completeIntoCohField :=
  (IsFractionRing.injective CohRing CohField).comp
    SkewCoframeRigidity.Coframe.physInclude_injective

private theorem ordinary_native_complete_eval_letter (k : ℤ) :
    completeIntoCohField (SkewGluing.hh k) =
      SkewCoframeRigidity.Coframe.letterOf physicalLetters k := by
  have hletters : (fun j : ℕ => algebraMap CohRing CohField (physSpec (X j))) =
      physicalLetters := by
    funext j
    by_cases hj : j = 0 <;> simp [physSpec, physicalLetters, cohLetters, hj]
  rw [← SkewRibbonRecognition.Endpoints.complete_eq_hh]
  change algebraMap CohRing CohField (physInclude (SkewCofactorIndependence.complete k)) = _
  rw [← physSpec_letterOf, ← letterOf_map physSpec (map_zero physSpec),
    ← letterOf_map (algebraMap CohRing CohField) (map_zero _), hletters]

/-- Literal coordinate matching suffices for the connected source certificate
in the canonical physical field. The comparison uses the same letter at each
lag and fixes the genuine unit on both sides. -/
theorem ordinary_native_top_of_connected_labels {w m r : ℕ}
    (L : BiasLocalRead w m (r + 1)) (P : Profile r)
    (rows cols : Fin (r + 1) ↪ Fin (w + 1))
    (hr : Set.range rows = Set.range L.head.rows)
    (hc : Set.range cols = Set.range L.head.cols)
    (hrZ : ∀ i, ((rows i).val : ℤ) = P.xi i)
    (hcZ : ∀ i, ((cols i).val : ℤ) = P.zeta i)
    (hspan : P.xi 0 = (w : ℤ)) (live : Bool) :
    OrdinaryNativeTop completeIntoCohField (r + 1) live
      (L.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)) := by
  have hrow : rows 0 = Fin.last w := by
    apply Fin.ext
    exact_mod_cast (hrZ 0).trans hspan
  have hcol : cols (Fin.last r) = 0 := by
    apply Fin.ext
    change (cols (Fin.last r)).val = 0
    exact Int.ofNat_inj.mp ((hcZ (Fin.last r)).trans P.zeta_last)
  have hraw := ordinary_bias_eval_matrix w
  apply ordinary_native_top_of_matched_connected_head L P completeIntoCohField
    ordinary_native_complete_eval_injective rows cols hr hc hrow hcol _ live
  rw [hraw]
  apply Matrix.ext
  intro i j
  change physicalRawMatrix (w + 1) (rows i) (cols j) =
    completeIntoCohField (SkewGluing.hh (0 + P.xi i - P.zeta j))
  rw [physical_raw_matrix_apply, hrZ, hcZ, zero_add, ordinary_native_complete_eval_letter]

/-- An actual weak head is automatically classified at full width. If its
corner survives, both extreme flags are retained, its first row is positive,
and every consecutive pair overlaps in beta coordinates. The profile is
constructed from precisely those flags. For a live input, nonvanishing is
the connected corner of the actual full overlap. -/
theorem ordinary_native_top_of_weak_head {w m n : ℕ} (hw : 0 < w) (L : BiasLocalRead w m n)
    (live : Bool) (hlive : live = true →
      L.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w) ≠ 0) :
    OrdinaryNativeTop completeIntoCohField n live
      (L.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)) := by
  let r : Fin n ↪ Fin (w + 1) := ⟨L.head.rows, L.head.rows_strict.injective⟩
  let c : Fin n ↪ Fin (w + 1) := ⟨L.head.cols, L.head.cols_strict.injective⟩
  let A := L.head.integralMatrix.map ordinaryPhysicalBiasEval
  by_cases hzero : L.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w) = 0
  · have hb : live = false := by
      cases live
      · rfl
      · exact (hlive rfl hzero).elim
    rw [hzero]
    exact .absent hb
  have h0 : (0 : Fin (w + 1)) ∈ Set.range L.head.cols := by
    by_contra hn
    apply hzero
    rw [L.ordinary_full_width_corner]
    exact embedded_entry_zero r c A⁻¹ 0 (Fin.last w) (Or.inl hn)
  have ht : Fin.last w ∈ Set.range L.head.rows := by
    by_contra hn
    apply hzero
    rw [L.ordinary_full_width_corner]
    exact embedded_entry_zero r c A⁻¹ 0 (Fin.last w) (Or.inr hn)
  clear r c A
  cases n with
  | zero =>
    obtain ⟨i, _⟩ := h0
    exact Fin.elim0 i
  | succ n =>
    let B := L.head
    have hlo : B.cols 0 = 0 := by
      obtain ⟨i, hi⟩ := h0
      exact le_antisymm ((B.cols_strict.monotone (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)
    have hhi : B.rows (Fin.last n) = Fin.last w := by
      obtain ⟨i, hi⟩ := ht
      exact le_antisymm (Fin.le_last _) (hi.symm.trans_le (B.rows_strict.monotone (Fin.le_last i)))
    have hpos : 0 < (B.rows 0).val := by
      by_contra hn
      have hz : (B.rows 0).val = 0 := by omega
      apply hzero
      refine ordinary_full_width_zero_of_flag_cut L 1 (by decide) hw ?_
      intro i
      change (B.rows i).val < 1 ↔ (B.cols i).val < 1
      by_cases hi : i = 0
      · rw [hi, hz, hlo, Fin.val_zero]
      · have hi' : 0 < i := Fin.pos_iff_ne_zero.mpr hi
        have hr := Fin.lt_def.mp (B.rows_strict hi')
        have hc := Fin.lt_def.mp (B.cols_strict hi')
        rw [hz] at hr
        rw [hlo, Fin.val_zero] at hc
        omega
    have hAdj (i : Fin n) : B.cols i.succ ≤ B.rows i.castSucc := by
      by_contra hn
      have hgap : (B.rows i.castSucc).val < (B.cols i.succ).val :=
        Fin.lt_def.mp (lt_of_not_ge hn)
      let l := (B.rows i.castSucc).val + 1
      have hwidth : l ≤ w := by
        have hb := (B.cols i.succ).isLt
        dsimp only [l]
        omega
      apply hzero
      refine ordinary_full_width_zero_of_flag_cut L l (by dsimp [l]; omega) hwidth ?_
      intro j
      change (B.rows j).val < l ↔ (B.cols j).val < l
      by_cases hj : j ≤ i.castSucc
      · have hr := Fin.le_def.mp (B.rows_strict.monotone hj)
        have hc := Fin.le_def.mp (B.feasible j)
        dsimp only [l]
        omega
      · have hj' : i.succ ≤ j := Fin.le_def.mpr (by
          have hh := Fin.lt_def.mp (lt_of_not_ge hj)
          simpa only [Fin.val_castSucc, Fin.val_succ, Nat.succ_le_iff] using hh)
        have hc := Fin.le_def.mp (B.cols_strict.monotone hj')
        have hr := Fin.le_def.mp (B.feasible j)
        dsimp only [l]
        omega
    let R : Fin (n + 1) ↪ Fin (w + 1) :=
      ⟨fun i => B.rows i.rev, B.rows_strict.injective.comp Fin.rev_injective⟩
    let C : Fin (n + 1) ↪ Fin (w + 1) :=
      ⟨fun i => B.cols i.rev, B.cols_strict.injective.comp Fin.rev_injective⟩
    let β : Profile.BetaPair n := {
      xi := fun i => ((R i).val : ℤ)
      zeta := fun i => ((C i).val : ℤ)
      xi_strictAnti := fun i j hij => by
        change ((B.rows j.rev).val : ℤ) < ((B.rows i.rev).val : ℤ)
        have h := Fin.lt_def.mp (B.rows_strict (Fin.rev_lt_rev.mpr hij))
        omega
      zeta_strictAnti := fun i j hij => by
        change ((B.cols j.rev).val : ℤ) < ((B.cols i.rev).val : ℤ)
        have h := Fin.lt_def.mp (B.cols_strict (Fin.rev_lt_rev.mpr hij))
        omega
      zeta_last := by change ((B.cols (Fin.last n).rev).val : ℤ) = 0; simp [Fin.rev_last, hlo]
      zeta_le_xi_succ := fun i => by
        change ((B.cols i.castSucc.rev).val : ℤ) ≤ ((B.rows i.succ.rev).val : ℤ)
        rw [Fin.rev_castSucc, Fin.rev_succ]
        exact_mod_cast (Fin.le_def.mp (hAdj i.rev))
      xi_last_pos := by
        change 0 < ((B.rows (Fin.last n).rev).val : ℤ)
        rw [Fin.rev_last]
        exact_mod_cast hpos }
    let P := Profile.ofBetaPair β
    have hβ : P.toBetaPair = β := Profile.equivBetaPair.right_inv β
    have hx (i) : ((R i).val : ℤ) = P.xi i :=
      (congrArg (fun b : Profile.BetaPair n => b.xi i) hβ).symm
    have hy (i) : ((C i).val : ℤ) = P.zeta i :=
      (congrArg (fun b : Profile.BetaPair n => b.zeta i) hβ).symm
    have hr : Set.range R = Set.range L.head.rows := by
      ext x
      exact ⟨fun ⟨i, hi⟩ => ⟨i.rev, hi⟩,
        fun ⟨i, hi⟩ => ⟨i.rev, by change B.rows i.rev.rev = x; rw [Fin.rev_rev]; exact hi⟩⟩
    have hc : Set.range C = Set.range L.head.cols := by
      ext x
      exact ⟨fun ⟨i, hi⟩ => ⟨i.rev, hi⟩,
        fun ⟨i, hi⟩ => ⟨i.rev, by change B.cols i.rev.rev = x; rw [Fin.rev_rev]; exact hi⟩⟩
    have hspan : P.xi 0 = (w : ℤ) := by
      rw [← hx]
      change ((B.rows (0 : Fin (n + 1)).rev).val : ℤ) = _
      rw [Fin.rev_zero, hhi, Fin.val_last]
    exact ordinary_native_top_of_connected_labels L P R C hr hc hx hy hspan live

private theorem ordinary_flag_count_of_same_rows {w k ℓ : ℕ}
    (A : BiasBoard w k) (B : BiasBoard w ℓ)
    (h : Set.range A.rows = Set.range B.rows) : k = ℓ := by
  classical
  let X := Finset.univ.image A.rows
  let Y := Finset.univ.image B.rows
  have hx : X.card = k := by
    rw [Finset.card_image_of_injective _ A.rows_strict.injective,
      Finset.card_univ, Fintype.card_fin]
  have hy : Y.card = ℓ := by
    rw [Finset.card_image_of_injective _ B.rows_strict.injective,
      Finset.card_univ, Fintype.card_fin]
  have he : X = Y := by
    apply Finset.ext
    intro x
    simpa [X, Y, Set.mem_range] using Set.ext_iff.mp h x
  rw [he, hy] at hx
  exact hx.symm

/-- The literal HH row and column lists of `a27geometry:head-table` in one
own source read. The same full overlap supplies the physical cap and both
native head alternatives; its connected profile is matched by actual flags. -/
structure OrdinaryNativeHH {w m n : ℕ} (L : BiasLocalRead w m n) (r : ℕ) (live : Bool) where
  mark : BiasBoard w (r + 1)
  profile : Profile r
  rows : Fin (r + 1) ↪ Fin (w + 1)
  cols : Fin (r + 1) ↪ Fin (w + 1)
  rows_range : Set.range rows = Set.range mark.rows
  cols_range : Set.range cols = Set.range mark.cols
  rows_label : ∀ i, ((rows i).val : ℤ) = profile.xi i
  cols_label : ∀ i, ((cols i).val : ℤ) = profile.zeta i
  span : profile.xi 0 = (w : ℤ)
  s : Fin (w + 1)
  t : Fin (w + 1)
  s_present : s ∈ Set.range mark.rows
  t_present : t ∈ Set.range mark.cols
  cap_rows : Set.range L.cap.rows = Set.range mark.rows \ {s}
  cap_cols : Set.range L.cap.cols = Set.range mark.cols \ {0}
  head_rows : Set.range L.head.rows = if live then Set.range mark.rows
    else Set.range mark.rows \ {s}
  head_cols : Set.range L.head.cols = if live then Set.range mark.cols
    else Set.range mark.cols \ {t}

/-- Obtain the rank, the full-width receipt, and the literal cap/head
inclusions needed by the HH signed-bias obstruction. The spanning-zero
case is decoded from its own actual weak flags. -/
theorem OrdinaryNativeHH.receipts {w m n r : ℕ} {L : BiasLocalRead w m n}
    {live : Bool} (H : OrdinaryNativeHH L r live) (hw : 0 < w) :
    n = m + live.toNat ∧
      OrdinaryNativeTop completeIntoCohField n live
        (L.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)) ∧
      Set.range L.cap.rows ⊆ Set.range L.head.rows ∧
      (∀ i ∈ Set.range L.head.cols, i ≠ 0 → i ∈ Set.range L.cap.cols) := by
  have hm : m + 1 = r + 1 := ordinary_flag_count_after_delete
    L.cap H.mark H.s H.s_present H.cap_rows
  cases live with
  | false =>
    have hr : Set.range L.head.rows = Set.range L.cap.rows :=
      (by simpa using H.head_rows :
        Set.range L.head.rows = Set.range H.mark.rows \ {H.s}).trans H.cap_rows.symm
    have hcols : Set.range L.head.cols = Set.range H.mark.cols \ {H.t} := by
      simpa using H.head_cols
    refine ⟨by simpa using ordinary_flag_count_of_same_rows L.head L.cap hr,
      ordinary_native_top_of_weak_head hw L false (by simp), fun x hx => hr.symm ▸ hx, ?_⟩
    intro i hi hi0
    rw [H.cap_cols]
    exact ⟨(hcols ▸ hi).1, fun h => hi0 (Set.mem_singleton_iff.mp h)⟩
  | true =>
    have hr : Set.range L.head.rows = Set.range H.mark.rows := by simpa using H.head_rows
    have hc : Set.range L.head.cols = Set.range H.mark.cols := by simpa using H.head_cols
    have hn : n = r + 1 := ordinary_flag_count_of_same_rows L.head H.mark hr
    have ht : OrdinaryNativeTop completeIntoCohField n true
        (L.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)) := by
      subst n
      exact ordinary_native_top_of_connected_labels L H.profile H.rows H.cols
        (H.rows_range.trans hr.symm) (H.cols_range.trans hc.symm)
        H.rows_label H.cols_label H.span true
    refine ⟨by simpa using hn.trans hm.symm, ht, ?_, ?_⟩
    · intro i hi
      rw [hr]
      exact (H.cap_rows ▸ hi).1
    · intro i hi hi0
      rw [H.cap_cols]
      exact ⟨hc ▸ hi, fun h => hi0 (Set.mem_singleton_iff.mp h)⟩

/-- At an asymmetric native HH pair the two physical top responses differ.
In the spanning-zero case both are present, but the zero has one fewer
connected row; in the split-zero case its response is absent. -/
theorem OrdinaryNativeHH.asymmetric_corner_ne {w m n n' r : ℕ}
    {Sm : BiasLocalRead w m n} {Sp : BiasLocalRead w m n'}
    {bm bp : Bool} (M : OrdinaryNativeHH Sm r bm) (P : OrdinaryNativeHH Sp r bp)
    (hw : 0 < w) (hAsym : bm ≠ bp) :
    Sm.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w) ≠
      Sp.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w) := by
  intro h
  obtain ⟨hrM, htM, _, _⟩ := M.receipts hw
  obtain ⟨hrP, htP, _, _⟩ := P.receipts hw
  exact hAsym (ordinary_native_bits_balanced_at_equal_corner completeIntoCohField
    ordinary_native_complete_eval_injective hrM hrP htM htP h)

/-- The original full paired inverse assigns both positive corner values
at an asymmetric stride without assuming stationarity, head allocation,
or cap calibration on the mate. The assignment is unordered; the two mate
corner values cannot be equal, even if the source zero head spans. -/
theorem ordinary_asymmetric_original_full_width_transfer
    {N ell w m n n' am bm ap bp r : ℕ} (hw : 0 < w)
    (Hm Hp Fm Fp : Matrix (Fin N) (Fin N) CohField) (h : ell + (w + 1) ≤ N)
    (Sm : BiasLocalRead w m n) (Sp : BiasLocalRead w m n')
    (Lm : BiasLocalRead w am bm) (Lp : BiasLocalRead w ap bp)
    {bitM bitP : Bool} (nativeM : OrdinaryNativeHH Sm r bitM)
    (nativeP : OrdinaryNativeHH Sp r bitP) (hAsym : bitM ≠ bitP)
    (hWhole : Hm + Hp = Fm + Fp)
    (hHm : Hm.submatrix (strideWindow h) (strideWindow h) =
      Lm.normalizedHead ordinaryPhysicalBiasEval)
    (hHp : Hp.submatrix (strideWindow h) (strideWindow h) =
      Lp.normalizedHead ordinaryPhysicalBiasEval)
    (hFm : Fm.submatrix (strideWindow h) (strideWindow h) =
      Sm.normalizedHead ordinaryPhysicalBiasEval)
    (hFp : Fp.submatrix (strideWindow h) (strideWindow h) =
      Sp.normalizedHead ordinaryPhysicalBiasEval) :
    let a := Lm.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)
    let b := Lp.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)
    let c := Sm.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)
    let d := Sp.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)
    ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧ a ≠ b := by
  let a := Lm.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)
  let b := Lp.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)
  let c := Sm.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)
  let d := Sp.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)
  have hpair : a + b = c + d := by
    dsimp only [a, b, c, d]
    rw [← hHm, ← hHp, ← hFm, ← hFp]
    exact congrArg (fun A : Matrix (Fin N) (Fin N) CohField =>
      A (strideWindow h 0) (strideWindow h (Fin.last w))) hWhole
  have hinv := ordinary_positive_corner_inventory
    (ordinary_physical_full_width_response hw Lm) (ordinary_physical_full_width_response hw Lp)
    (ordinary_physical_full_width_response hw Sm) (ordinary_physical_full_width_response hw Sp)
    hpair
  refine ⟨hinv, ?_⟩
  intro he
  have hne := nativeM.asymmetric_corner_ne nativeP hw hAsym
  rcases hinv with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hne (ha.symm.trans (he.trans hb))
  · exact hne (hb.symm.trans (he.symm.trans ha))

/-- The full-width coefficient is equal in the two native source first rows.
If the greatest positive input is smaller than the full width, both full-width
coefficients are zero; this includes the empty mate and source rows. -/
theorem ordinary_native_equal_full_width_of_paired_rows {w : ℕ} (hw : 0 < w)
    (hm hp fm fp : Fin (w + 1) → CohField)
    (Hm : OrdinaryLeadingRow w hm) (Hp : OrdinaryLeadingRow w hp)
    (Fm : OrdinaryLeadingRow w fm) (Fp : OrdinaryLeadingRow w fp)
    (hEqual : ∀ q, 0 < q.val → hm q = hp q)
    (hFull : ∀ q, hm q + hp q = fm q + fp q) :
    fm (Fin.last w) = fp (Fin.last w) := by
  rcases ordinary_common_positive_leading_rows hm hp fm fp Hm Hp Fm Fp hEqual hFull with
    ⟨_, _, hf, hg⟩ | ⟨q, hq, _, _, hf, hg, p, _, _, hfm, hfp⟩
  · rw [Fm.beyond _ (by rw [hf]; exact hw), Fp.beyond _ (by rw [hg]; exact hw)]
  · by_cases he : q.val = w
    · have hlast : q = Fin.last w := Fin.ext he
      rw [← hlast, hfm, hfp]
    · have hlt : q.val < w := lt_of_le_of_ne ((Nat.lt_succ_iff).mp q.isLt) he
      rw [Fm.beyond _ (by rw [← hf]; exact hlt), Fp.beyond _ (by rw [← hg]; exact hlt)]

/-- Balance of the reflected native HH bits follows without assuming rank
balance. The `OrdinaryNativeTop` input describes the actual connected block
at the two extreme flags, or the genuinely empty upper corner of a split
or nonspanning head. -/
theorem ordinary_native_bits_balanced_of_paired_rows {w m rankM rankP : ℕ} (hw : 0 < w)
    (hm hp fm fp : Fin (w + 1) → CohField)
    (Hm : OrdinaryLeadingRow w hm) (Hp : OrdinaryLeadingRow w hp)
    (Fm : OrdinaryLeadingRow w fm) (Fp : OrdinaryLeadingRow w fp)
    (hEqual : ∀ q, 0 < q.val → hm q = hp q)
    (hFull : ∀ q, hm q + hp q = fm q + fp q)
    (e : Lambda →+* CohField) (he : Function.Injective e) (bitM bitP : Bool)
    (hrM : rankM = m + bitM.toNat) (hrP : rankP = m + bitP.toNat)
    (hmTop : OrdinaryNativeTop e rankM bitM (fm (Fin.last w)))
    (hpTop : OrdinaryNativeTop e rankP bitP (fp (Fin.last w))) :
    bitM = bitP ∧ rankM = rankP := by
  have h := ordinary_native_equal_full_width_of_paired_rows hw hm hp fm fp
    Hm Hp Fm Fp hEqual hFull
  have hb := ordinary_native_bits_balanced_at_equal_corner e he hrM hrP hmTop hpTop h
  exact ⟨hb, by rw [hrM, hrP, hb]⟩

/-- Transport the newly obtained native source rank equality to the source
inputs of the ordinary parity consumer. The two mate ranks remain arbitrary. -/
theorem ordinary_hh_signed_bias_impossible_of_unbalanced_ranks
    {N ell w m n n' am bm ap bp : ℕ} (hw : 0 < w)
    (Hm Hp Fm Fp : Matrix (Fin N) (Fin N) CohField) (h : ell + (w + 1) ≤ N)
    (Sm : BiasLocalRead w m n) (Sp : BiasLocalRead w m n')
    (Lm : BiasLocalRead w am bm) (Lp : BiasLocalRead w ap bp)
    (hWhole : Hm + Hp = Fm + Fp)
    (hHm : Hm.submatrix (strideWindow h) (strideWindow h) =
      Lm.normalizedHead ordinaryPhysicalBiasEval)
    (hHp : Hp.submatrix (strideWindow h) (strideWindow h) =
      Lp.normalizedHead ordinaryPhysicalBiasEval)
    (hFm : Fm.submatrix (strideWindow h) (strideWindow h) =
      Sm.normalizedHead ordinaryPhysicalBiasEval)
    (hFp : Fp.submatrix (strideWindow h) (strideWindow h) =
      Sp.normalizedHead ordinaryPhysicalBiasEval)
    (e : Lambda →+* CohField) (he : Function.Injective e) (bitM bitP : Bool)
    (hrM : n = m + bitM.toNat) (hrP : n' = m + bitP.toNat)
    (htM : OrdinaryNativeTop e n bitM
      (Sm.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)))
    (htP : OrdinaryNativeTop e n' bitP
      (Sp.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w)))
    (hrm : Set.range Sm.cap.rows ⊆ Set.range Sm.head.rows)
    (hrp : Set.range Sp.cap.rows ⊆ Set.range Sp.head.rows)
    (hcm : ∀ i ∈ Set.range Sm.head.cols, i ≠ 0 → i ∈ Set.range Sm.cap.cols)
    (hcp : ∀ i ∈ Set.range Sp.head.cols, i ≠ 0 → i ∈ Set.range Sp.cap.cols)
    (c : CohField) (hc : c = -1 ∨ c = 1)
    (h0 : Lm.normalizedHead ordinaryPhysicalBiasEval 0 0 -
      Lp.normalizedHead ordinaryPhysicalBiasEval 0 0 = c)
    (hPos : ∀ q ≠ 0, Lm.normalizedHead ordinaryPhysicalBiasEval 0 q =
      Lp.normalizedHead ordinaryPhysicalBiasEval 0 q) : False := by
  have hpair (q : Fin (w + 1)) :
      Lm.normalizedHead ordinaryPhysicalBiasEval 0 q +
        Lp.normalizedHead ordinaryPhysicalBiasEval 0 q =
      Sm.normalizedHead ordinaryPhysicalBiasEval 0 q +
        Sp.normalizedHead ordinaryPhysicalBiasEval 0 q := by
    rw [← hHm, ← hHp, ← hFm, ← hFp]
    exact congrArg (fun A : Matrix (Fin N) (Fin N) CohField =>
      A (strideWindow h 0) (strideWindow h q)) hWhole
  have hEq (q : Fin (w + 1)) (hq : 0 < q.val) :
      Lm.normalizedHead ordinaryPhysicalBiasEval 0 q =
        Lp.normalizedHead ordinaryPhysicalBiasEval 0 q :=
    hPos q (Fin.pos_iff_ne_zero.mp hq)
  obtain ⟨_, hn⟩ := ordinary_native_bits_balanced_of_paired_rows hw _ _ _ _
    (ordinary_physical_leading_row Lm) (ordinary_physical_leading_row Lp)
    (ordinary_physical_leading_row Sm) (ordinary_physical_leading_row Sp)
    hEq hpair e he bitM bitP hrM hrP htM htP
  cases hn
  exact ordinary_hh_signed_bias_impossible_of_original_windows Hm Hp Fm Fp h Sm Sp Lm Lp
    hWhole hHm hHp hFm hFp hrm hrp hcm hcp c hc h0 hPos

/-- The original signed-bias obstruction for the complete native HH lists.
Neither equal native bits nor equal native head ranks are premises. -/
theorem ordinary_hh_signed_bias_impossible_of_native_lists
    {N ell w m n n' am bm ap bp r : ℕ} (hw : 0 < w)
    (Hm Hp Fm Fp : Matrix (Fin N) (Fin N) CohField) (h : ell + (w + 1) ≤ N)
    (Sm : BiasLocalRead w m n) (Sp : BiasLocalRead w m n')
    (Lm : BiasLocalRead w am bm) (Lp : BiasLocalRead w ap bp)
    {bitM bitP : Bool} (nativeM : OrdinaryNativeHH Sm r bitM)
    (nativeP : OrdinaryNativeHH Sp r bitP)
    (hWhole : Hm + Hp = Fm + Fp)
    (hHm : Hm.submatrix (strideWindow h) (strideWindow h) =
      Lm.normalizedHead ordinaryPhysicalBiasEval)
    (hHp : Hp.submatrix (strideWindow h) (strideWindow h) =
      Lp.normalizedHead ordinaryPhysicalBiasEval)
    (hFm : Fm.submatrix (strideWindow h) (strideWindow h) =
      Sm.normalizedHead ordinaryPhysicalBiasEval)
    (hFp : Fp.submatrix (strideWindow h) (strideWindow h) =
      Sp.normalizedHead ordinaryPhysicalBiasEval)
    (c : CohField) (hc : c = -1 ∨ c = 1)
    (h0 : Lm.normalizedHead ordinaryPhysicalBiasEval 0 0 -
      Lp.normalizedHead ordinaryPhysicalBiasEval 0 0 = c)
    (hPos : ∀ q ≠ 0, Lm.normalizedHead ordinaryPhysicalBiasEval 0 q =
      Lp.normalizedHead ordinaryPhysicalBiasEval 0 q) : False := by
  obtain ⟨hm, htM, hrm, hcm⟩ := nativeM.receipts hw
  obtain ⟨hp, htP, hrp, hcp⟩ := nativeP.receipts hw
  exact ordinary_hh_signed_bias_impossible_of_unbalanced_ranks hw Hm Hp Fm Fp h Sm Sp Lm Lp
    hWhole hHm hHp hFm hFp completeIntoCohField ordinary_native_complete_eval_injective
    bitM bitP hm hp htM htP hrm hrp hcm hcp c hc h0 hPos

/-- After the actual adjacent square and positive-raw comparisons, every
isolated private seat is stationary. Source rank balance is derived from
the native HH lists, not assumed on the path. -/
theorem OrdinaryUnitPath.hh_stationary_at_original_adjacent_native
    {N M w m n n' am bm ap bp r : ℕ} {I : Type*} [Fintype I]
    (hw : 0 < w) (P : OrdinaryUnitPath N M CohField)
    (D : OrdinaryUnitDriverReceipt P (fun k => rawLetterDerivation k.val))
    (Sm : BiasLocalRead w m n) (Sp : BiasLocalRead w m n')
    (Lm : BiasLocalRead w am bm) (Lp : BiasLocalRead w ap bp)
    {bitM bitP : Bool} (nativeM : OrdinaryNativeHH Sm r bitM)
    (nativeP : OrdinaryNativeHH Sp r bitP)
    (p : Fin M) (hp : p.val = 1) (hW : (P.driver p).val + (w + 1) ≤ N)
    (wHm : P.Hm.submatrix (strideWindow hW) (strideWindow hW) =
      Lm.normalizedHead ordinaryPhysicalBiasEval)
    (wHp : P.Hp.submatrix (strideWindow hW) (strideWindow hW) =
      Lp.normalizedHead ordinaryPhysicalBiasEval)
    (wFm : P.Fm.submatrix (strideWindow hW) (strideWindow hW) =
      Sm.normalizedHead ordinaryPhysicalBiasEval)
    (wFp : P.Fp.submatrix (strideWindow hW) (strideWindow hW) =
      Sp.normalizedHead ordinaryPhysicalBiasEval)
    (privateBits : Fin M → I → CohField) (idSeat : I)
    (hSeat : ∀ i, privateBits i idSeat = P.bitM i)
    (count : Fin M → CohField) (β : CohField)
    (hSquare : ∀ i j : Fin M, j.val = i.val + 1 →
      (∑ k, (privateBits j k - privateBits i k) ^ 2) = β * (count j - count i))
    (hPos : ∀ (q : Fin (w + 1)), q ≠ 0 → ∀ i j : Fin M, j.val = i.val + 1 →
      (Lm.normalizedHead ordinaryPhysicalBiasEval 0 q -
        Lp.normalizedHead ordinaryPhysicalBiasEval 0 q) * (count j - count i) = 0) :
    ∀ i j, P.bitM i = P.bitM j := by
  intro a b
  by_contra hne
  have hVar : ∃ i j, P.bitM i ≠ P.bitM j := ⟨a, b, hne⟩
  obtain ⟨i, j, hij, hChange⟩ := ordinary_binary_adjacent_change P.bitM P.bitM_binary hVar
  have hij' : i < j := Fin.lt_def.mpr (by omega)
  have hLag : (⟨j.val - i.val, (Nat.sub_le _ _).trans_lt j.isLt⟩ : Fin M) = p := by
    apply Fin.ext
    change j.val - i.val = p.val
    omega
  have hEdge := P.scalar_edges (fun k => rawLetterDerivation k.val) D hVar i j hij'
  dsimp only at hEdge
  rw [hLag] at hEdge
  have hBias := ordinary_binary_bias_at_changing_edge (P.bitM i) (P.bitM j) (P.bias p)
    (P.bitM_binary i) (P.bitM_binary j) hChange hEdge
  have hDiff : privateBits j idSeat - privateBits i idSeat ≠ 0 := by
    rw [hSeat j, hSeat i]
    exact sub_ne_zero.mpr hChange.symm
  have hCount := ordinary_count_change_at_actual_edge
    (fun k => privateBits j k - privateBits i k) idSeat hDiff β (count i) (count j)
    (hSquare i j hij)
  have hUpper (q : Fin (w + 1)) (hq : q ≠ 0) :
      Lm.normalizedHead ordinaryPhysicalBiasEval 0 q =
        Lp.normalizedHead ordinaryPhysicalBiasEval 0 q :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hPos q hq i j hij)).resolve_right hCount)
  exact ordinary_hh_signed_bias_impossible_of_native_lists hw P.Hm P.Hp P.Fm P.Fp hW
    Sm Sp Lm Lp nativeM nativeP P.whole wHm wHp wFm wFp (P.bias p) hBias
    (P.bias_of_matched_heads p hW Lm Lp ordinaryPhysicalBiasEval wHm wHp) hUpper

end NativeRanks

end SkewRestorationBash
