/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/FiniteNeutralStrip.lean (cited tensor)
import SkewRestorationTensor.NeutralRankReadout

/-!
# Finite neutral strips

The cyclic phase masks and their finite two-copy realizations for the neutral readings in
`lem:continuation`.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Words NeutralContinuation PowerSeries
open scoped Matrix

variable {K : Type*} [Field K] {p : ℕ}

/-- At every selected row, the product of a padded matrix with its inverse is the identity row. -/
theorem cyclic_selected_row {T L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse T L C I) {i : Fin p} (hi : i ∈ I)
    (j : Fin p) : (T * L) i j = (1 : Matrix (Fin p) (Fin p) K⟦X⟧) i j := by
  rw [hL.mul_apply_right, Matrix.one_apply]
  by_cases hj : j ∈ I
  · exact hL.right i hi j hj
  · have hne : i ≠ j := fun e => hj (e ▸ hi)
    rw [ite_eq_right hne]
    exact Finset.sum_eq_zero fun c _ => by rw [hL.col_eq_zero c j hj, mul_zero]

/-- The input-restored cyclic signal has exactly its prescribed phase masks. -/
theorem cyclic_input_masks {H : K⟦X⟧} {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p H) L C I)
    (s : Fin p) :
    (∀ i ∉ C, phase p (cycSig L H s) i = if i = s then 1 else 0) ∧
    (∀ i ∈ I, phase p (H * cycSig L H s) i = 0) := by
  let T := phaseMat p H
  let e := phaseVec p (X ^ (s : ℕ) : K⟦X⟧)
  constructor
  · intro i hi
    have hz : (L *ᵥ (T *ᵥ e)) i = 0 := by
      simp [Matrix.mulVec, dotProduct, hL.row_eq_zero i hi]
    have he := congrFun (phaseVec_cycSig L H s) i
    change phase p (cycSig L H s) i = e i - (L *ᵥ (T *ᵥ e)) i at he
    rw [hz, sub_zero] at he
    simpa [e, phaseVec, phase_X_pow] using he
  · intro i hi
    have hid (v : Fin p → K⟦X⟧) : (T *ᵥ (L *ᵥ v)) i = v i := by
      have hrow (j : Fin p) :
          (T * L) i j = (1 : Matrix (Fin p) (Fin p) K⟦X⟧) i j :=
        cyclic_selected_row hL hi j
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, hrow, Matrix.one_apply]
      simp
    have he : phaseVec p (H * cycSig L H s) = T *ᵥ (e - L *ᵥ (T *ᵥ e)) := by
      rw [phaseVec_mul, phaseVec_cycSig]
    change phaseVec p (H * cycSig L H s) i = 0
    rw [he, Matrix.mulVec_sub, Pi.sub_apply, hid, sub_self]

/-- The output-restored cyclic signal has exactly its prescribed phase masks. -/
theorem cyclic_output_masks {H : K⟦X⟧} {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p H) L C I)
    (s : Fin p) :
    (∀ i ∉ C, phase p (cycSigOut L s) i = 0) ∧
    (∀ i ∈ I, phase p (H * cycSigOut L s) i = if i = s then 1 else 0) := by
  let T := phaseMat p H
  let e : Fin p → K⟦X⟧ := Pi.single s 1
  constructor
  · intro i hi
    have he := congrFun (phaseVec_cycSigOut L s) i
    change phase p (cycSigOut L s) i = (L *ᵥ e) i at he
    rw [he]
    simp [Matrix.mulVec, dotProduct, hL.row_eq_zero i hi]
  · intro i hi
    have he : phaseVec p (H * cycSigOut L s) = T *ᵥ (L *ᵥ e) := by
      rw [phaseVec_mul, phaseVec_cycSigOut]
    change phaseVec p (H * cycSigOut L s) i = _
    rw [he, Matrix.mulVec_mulVec]
    change ((phaseMat p H * L) *ᵥ Pi.single s 1) i = _
    rw [Matrix.mulVec_single_one]
    change (phaseMat p H * L) i s = _
    rw [cyclic_selected_row hL hi, Matrix.one_apply]

/-- Lift a cyclic phase selection to the entire finite physical board. -/
def repeatedPhaseSeats (N : ℕ) {p : ℕ} (hp : 0 < p) (S : Finset (Fin p)) :
    Finset (Fin (N + 1)) :=
  Finset.univ.filter fun i => (⟨i.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ S

/-- A zero phase has zero coefficients at all its physical positions. -/
theorem coeff_eq_zero_of_phase_zero {u : K⟦X⟧} (k : ℕ)
    (h : phase p u (k % p) = 0) : coeff k u = 0 := by
  have he := congrArg (coeff (k / p)) h
  rw [coeff_phase, map_zero] at he
  have hk : k / p * p + k % p = k := by
    simpa [Nat.mul_comm] using Nat.div_add_mod k p
  rwa [hk] at he

/-- A phase equal to zero or one has binary physical coefficients. -/
theorem coeff_zero_or_one_of_phase_delta {u : K⟦X⟧} (hp : 0 < p) (k : ℕ)
    {s : Fin p} (h : phase p u (k % p) = if (⟨k % p, Nat.mod_lt _ hp⟩ : Fin p) = s then 1 else 0) :
    coeff k u = 0 ∨ coeff k u = 1 := by
  have he := congrArg (coeff (k / p)) h
  rw [coeff_phase] at he
  have hk : k / p * p + k % p = k := by
    simpa [Nat.mul_comm] using Nat.div_add_mod k p
  rw [hk] at he
  split_ifs at he with hphase
  · rw [coeff_one] at he
    split_ifs at he with hblock
    · exact Or.inr he
    · exact Or.inl he
  · simp only [map_zero] at he
    exact Or.inl he

/-- The scaled cyclic signal satisfies the actual finite restored masks on every board. -/
theorem canonicalSignal_restoredMask (N : ℕ) {p : ℕ} (hp : 0 < p)
    (S : AnyStrip LambdaField p jtSeries) :
    RestoredMask (repeatedPhaseSeats N hp (stripPhaseCols S))
      (repeatedPhaseSeats N hp (stripPhaseRows S)) jtSeries
      (PowerSeries.C S.a * S.û) S.a := by
  have ha : S.a ≠ 0 := S.a_ne hp
  have hunit : constantCoeff (PowerSeries.C S.a * S.û) ≠ 0 := by
    rw [map_mul, constantCoeff_C]
    exact mul_ne_zero ha (S.û_const_ne hp)
  refine ⟨ha, hunit, ?_, ?_⟩
  · intro i hi
    cases S with
    | inp T =>
      have hphase : (⟨i.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∉ T.C := by
        intro hh
        apply hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
      have hm := (cyclic_input_masks T.hL T.s).1 _ hphase
      have hb := coeff_zero_or_one_of_phase_delta hp i.val hm
      change coeff i.val (PowerSeries.C T.a * T.û) = 0 ∨
        coeff i.val (PowerSeries.C T.a * T.û) = T.a
      rw [coeff_C_mul]
      rcases hb with hz | ho
      · left; simp [DominoStrip.û, hz]
      · right; simp [DominoStrip.û, ho]
    | out T =>
      have hphase : (⟨i.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∉ T.C := by
        intro hh
        apply hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
      have hm := (cyclic_output_masks T.hL T.r).1 _ hphase
      have hz := coeff_eq_zero_of_phase_zero i.val hm
      left
      change coeff i.val (PowerSeries.C T.a * T.û) = 0
      rw [coeff_C_mul]
      simp [DominoStripOut.û, hz]
  · intro i hi
    cases S with
    | inp T =>
      have hphase : (⟨i.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ T.I := by
        exact (Finset.mem_filter.mp hi).2
      have hm := (cyclic_input_masks T.hL T.s).2 _ hphase
      have hz := coeff_eq_zero_of_phase_zero i.val hm
      left
      change coeff i.val (jtSeries * (PowerSeries.C T.a * T.û)) = 0
      rw [show jtSeries * (PowerSeries.C T.a * T.û) =
        PowerSeries.C T.a * (jtSeries * T.û) by ring, coeff_C_mul]
      simp [DominoStrip.û, hz]
    | out T =>
      have hphase : (⟨i.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ T.I := by
        exact (Finset.mem_filter.mp hi).2
      have hm := (cyclic_output_masks T.hL T.r).2 _ hphase
      have hb := coeff_zero_or_one_of_phase_delta hp i.val hm
      change coeff i.val (jtSeries * (PowerSeries.C T.a * T.û)) = 0 ∨
        coeff i.val (jtSeries * (PowerSeries.C T.a * T.û)) = T.a
      rw [show jtSeries * (PowerSeries.C T.a * T.û) =
        PowerSeries.C T.a * (jtSeries * T.û) by ring, coeff_C_mul]
      rcases hb with hz | ho
      · left; simp [DominoStripOut.û, hz]
      · right; simp [DominoStripOut.û, ho]

/-- A padded inverse on the repeated finite selections turns the actual cyclic signal into a
finite neutral reading. -/
noncomputable def readingOfRepeatedInverse (N : ℕ) {p : ℕ} (hp : 0 < p)
    (S : AnyStrip LambdaField p jtSeries)
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) LambdaField)
    (hL : IsPaddedInverse (mulMat N jtSeries) L
      (repeatedPhaseSeats N hp (stripPhaseCols S))
      (repeatedPhaseSeats N hp (stripPhaseRows S))) :
    Reading N jtSeries where
  cols := repeatedPhaseSeats N hp (stripPhaseCols S)
  rows := repeatedPhaseSeats N hp (stripPhaseRows S)
  inverse := L
  signal := PowerSeries.C S.a * S.û
  amplitude := S.a
  padded := hL
  mask := canonicalSignal_restoredMask N hp S

/-- The repeated finite reading has the canonical first-window data without any additional
signal or mask hypotheses. -/
theorem readingOfRepeatedInverse_prefixMatch {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1)
    (S : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hproper : S.U = (properReading (cellProfile B).2).signal)
    (L : Matrix (Fin (Prof.span (cellProfile B).2 + 1))
      (Fin (Prof.span (cellProfile B).2 + 1)) LambdaField)
    (hL : IsPaddedInverse (mulMat (Prof.span (cellProfile B).2) jtSeries) L
      (repeatedPhaseSeats (Prof.span (cellProfile B).2) (by omega) (stripPhaseCols S))
      (repeatedPhaseSeats (Prof.span (cellProfile B).2) (by omega) (stripPhaseRows S))) :
    CanonicalPrefixMatch hB hχ hch hper
      (readingOfRepeatedInverse (Prof.span (cellProfile B).2) (by omega) S L hL) S := by
  refine ⟨hS, hproper, ?_, ?_, ?_⟩
  · intro j hj
    rfl
  · intro i
    simp [readingOfRepeatedInverse, repeatedPhaseSeats, Nat.mod_eq_of_lt i.isLt]
  · intro i
    simp [readingOfRepeatedInverse, repeatedPhaseSeats, Nat.mod_eq_of_lt i.isLt]

/-- Expand a power-series phase matrix into a finite block-Toeplitz matrix. -/
noncomputable def unrollPhaseMatrix (N : ℕ) {p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  fun r c =>
    if c.val / p ≤ r.val / p then
      coeff (r.val / p - c.val / p)
        (A ⟨r.val % p, Nat.mod_lt _ hp⟩ ⟨c.val % p, Nat.mod_lt _ hp⟩)
    else 0

/-- Unrolling the cyclic multiplication matrix gives the actual finite Toeplitz matrix. -/
theorem unrollPhaseMat_eq_mulMat (N : ℕ) {p : ℕ} (hp : 0 < p) (H : K⟦X⟧) :
    unrollPhaseMatrix N hp (phaseMat p H) = mulMat N H := by
  ext r c
  have hr := Nat.div_add_mod r.val p
  have hc := Nat.div_add_mod c.val p
  have hr' : r.val / p * p + r.val % p = r.val := by simpa [Nat.mul_comm] using hr
  have hc' : c.val / p * p + c.val % p = c.val := by simpa [Nat.mul_comm] using hc
  by_cases hq : c.val / p ≤ r.val / p
  · have hprod : c.val / p * p ≤ r.val / p * p := Nat.mul_le_mul_right p hq
    simp only [unrollPhaseMatrix, hq, ↓reduceIte, coeff_phaseMat, mulMat_apply]
    rw [Nat.sub_mul]
    split_ifs with hphase horder
    · have hidx : r.val / p * p - c.val / p * p + r.val % p - c.val % p =
          r.val - c.val := by omega
      rw [hidx]
    · exfalso
      omega
    · exfalso
      omega
    · rfl
  · have horder : ¬ c.val ≤ r.val := fun h => hq (Nat.div_le_div_right h)
    simp [unrollPhaseMatrix, hq, mulMat_apply, horder]

/-- Unrolling a cyclic padded inverse preserves its zero rows on the repeated selections. -/
theorem unrollPhaseMatrix_row_zero {N p : ℕ} (hp : 0 < p)
    {H : K⟦X⟧} {L : Matrix (Fin p) (Fin p) K⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p H) L C I)
    (r c : Fin (N + 1)) (hr : r ∉ repeatedPhaseSeats N hp C) :
    unrollPhaseMatrix N hp L r c = 0 := by
  have hr' : (⟨r.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∉ C := by
    intro hm
    apply hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  simp [unrollPhaseMatrix, hL.row_eq_zero _ hr']

/-- Unrolling a cyclic padded inverse preserves its zero columns on the repeated selections. -/
theorem unrollPhaseMatrix_col_zero {N p : ℕ} (hp : 0 < p)
    {H : K⟦X⟧} {L : Matrix (Fin p) (Fin p) K⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p H) L C I)
    (r c : Fin (N + 1)) (hc : c ∉ repeatedPhaseSeats N hp I) :
    unrollPhaseMatrix N hp L r c = 0 := by
  have hc' : (⟨c.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∉ I := by
    intro hm
    apply hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  simp [unrollPhaseMatrix, hL.col_eq_zero _ _ hc']

/-- A balanced neutral head is a genuine cut of the constant cyclic inverse. -/
theorem cyclic_inverse_constant_head_cut {k w : ℕ} {H : K⟦X⟧}
    {L : Matrix (Fin (k + 1)) (Fin (k + 1)) K⟦X⟧}
    {C I : Finset (Fin (k + 1))}
    (hL : IsPaddedInverse (phaseMat (k + 1) H) L C I) (hcut : cnt I w = cnt C w)
    {r c : Fin (k + 1)} (hr : r.val ≤ w) (hc : w < c.val) :
    coeff 0 (L r c) = 0 := by
  let M₀ := (phaseMat (k + 1) H).map (constantCoeff : K⟦X⟧ →+* K)
  let L₀ := L.map (constantCoeff : K⟦X⟧ →+* K)
  have hL₀ : IsPaddedInverse M₀ L₀ C I := isPaddedInverse_map _ hL
  have htri : ∀ i j : Fin (k + 1), i.val < j.val → M₀ i j = 0 := by
    intro i j hij
    change constantCoeff (phaseMat (k + 1) H i j) = 0
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_phaseMat]
    split_ifs with h
    · have h' : j.val ≤ i.val := by simpa using h
      omega
    · rfl
  have hcount : (I.filter fun i => i.val ≤ w).card =
      (C.filter fun i => i.val ≤ w).card := hcut
  have he := padded_inverse_crossing_zero M₀ L₀ C I hL₀ htri hcount r c hr hc
  change constantCoeff (L r c) = 0 at he
  simpa [coeff_zero_eq_constantCoeff_apply] using he

/-- Each coefficient of a phase-matrix product is a finite block/phase convolution. -/
theorem coeff_phase_matrix_mul {p : ℕ} (A B : Matrix (Fin p) (Fin p) K⟦X⟧)
    (i j : Fin p) (d : ℕ) :
    coeff d ((A * B) i j) =
      ∑ q ∈ Finset.range (d + 1), ∑ s : Fin p,
        coeff q (A i s) * coeff (d - q) (B s j) := by
  rw [Matrix.mul_apply, map_sum]
  conv_lhs =>
    enter [2, s]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_comm]

/-- Flatten the block/phase convolution into one finite range. -/
theorem coeff_phase_matrix_mul_flat {p : ℕ} (hp : 0 < p)
    (A B : Matrix (Fin p) (Fin p) K⟦X⟧) (i j : Fin p) (d : ℕ) :
    coeff d ((A * B) i j) =
      ∑ z ∈ Finset.range ((d + 1) * p),
        coeff (z / p) (A i ⟨z % p, Nat.mod_lt _ hp⟩) *
          coeff (d - z / p) (B ⟨z % p, Nat.mod_lt _ hp⟩ j) := by
  rw [coeff_phase_matrix_mul]
  conv_rhs => rw [sum_range_block]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_bij (fun s _ => s.val)
  · intro s _
    exact Finset.mem_range.mpr s.isLt
  · intro s _ t _ h
    exact Fin.ext h
  · intro s hs
    exact ⟨⟨s, Finset.mem_range.mp hs⟩, Finset.mem_univ _, rfl⟩
  · intro s _
    have hdiv : (q * p + s.val) / p = q := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt s.isLt, zero_add]
    have hmod : (q * p + s.val) % p = s.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
    simp [hdiv, hmod]

/-- The physical intermediate index for a flattened phase-convolution term. -/
def phaseMidIndex (p r z : ℕ) : ℕ := (r / p - z / p) * p + z % p

/-- The intermediate index retains the indicated block and phase. -/
theorem phaseMidIndex_divmod {p r z : ℕ} (hp : 0 < p) :
    phaseMidIndex p r z / p = r / p - z / p ∧ phaseMidIndex p r z % p = z % p := by
  unfold phaseMidIndex
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]

/-- An intermediate index beyond a finite board must lie in its final partial block. -/
theorem phaseMidIndex_outside {N p r z : ℕ} (hp : 0 < p) (hr : r ≤ N)
    (hq : z / p ≤ r / p) (hout : N < phaseMidIndex p r z) :
    z / p = 0 ∧ r / p = N / p ∧ r % p ≤ N % p ∧ N % p < z % p := by
  have hm := (phaseMidIndex_divmod (r := r) (z := z) hp).1
  have hlow : N / p ≤ phaseMidIndex p r z / p := Nat.div_le_div_right (Nat.le_of_lt hout)
  have hhigh : r / p ≤ N / p := Nat.div_le_div_right hr
  have hle : r / p ≤ r / p - z / p := hhigh.trans (hlow.trans_eq hm)
  have hkey : ∀ a b : ℕ, b ≤ a → a ≤ a - b → b = 0 := by omega
  have hq0 : z / p = 0 := hkey _ _ hq hle
  have hblock : r / p = N / p := by
    apply le_antisymm hhigh
    simpa [hq0] using hlow.trans_eq hm
  have hmid : phaseMidIndex p r z = (N / p) * p + z % p := by
    simp [phaseMidIndex, hq0, hblock]
  have hN : N / p * p + N % p = N := by
    simpa [Nat.mul_comm] using Nat.div_add_mod N p
  have hr' : r / p * p + r % p = r := by
    simpa [Nat.mul_comm] using Nat.div_add_mod r p
  rw [hblock] at hr'
  exact ⟨hq0, hblock, by omega, by omega⟩

/-- Flattened convolution terms have distinct physical intermediate indices. -/
theorem phaseMidIndex_injective {p r z z' : ℕ} (hp : 0 < p)
    (hz : z / p ≤ r / p) (hz' : z' / p ≤ r / p)
    (he : phaseMidIndex p r z = phaseMidIndex p r z') : z = z' := by
  have hd := congrArg (fun x : ℕ => x / p) he
  rw [(phaseMidIndex_divmod (r := r) (z := z) hp).1,
    (phaseMidIndex_divmod (r := r) (z := z') hp).1] at hd
  have hq : z / p = z' / p := by
    have hkey : ∀ a b c : ℕ, b ≤ a → c ≤ a → a - b = a - c → b = c := by omega
    exact hkey _ _ _ hz hz' hd
  have hm := congrArg (fun x : ℕ => x % p) he
  rw [(phaseMidIndex_divmod (r := r) (z := z) hp).2,
    (phaseMidIndex_divmod (r := r) (z := z') hp).2] at hm
  have h1 := Nat.div_add_mod z p
  have h2 := Nat.div_add_mod z' p
  rw [hq, hm] at h1
  omega

/-- If the column block is later than the row block, both unrolled factors cannot contribute. -/
theorem unroll_mul_zero_of_later_block {N p : ℕ} (hp : 0 < p)
    (A B : Matrix (Fin p) (Fin p) K⟦X⟧) (r c : Fin (N + 1))
    (hblocks : r.val / p < c.val / p) :
    (unrollPhaseMatrix N hp A * unrollPhaseMatrix N hp B) r c = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j.val / p ≤ r.val / p
  · have hnot : ¬ c.val / p ≤ j.val / p := by omega
    simp [unrollPhaseMatrix, hnot]
  · simp [unrollPhaseMatrix, h]

/-- Unrolling commutes with multiplication if the left factor has the final-head cut. -/
theorem unrollPhaseMatrix_mul {N p : ℕ} (hp : 0 < p)
    (A B : Matrix (Fin p) (Fin p) K⟦X⟧)
    (hcut : ∀ i j : Fin p, i.val ≤ N % p → N % p < j.val → coeff 0 (A i j) = 0) :
    unrollPhaseMatrix N hp (A * B) = unrollPhaseMatrix N hp A * unrollPhaseMatrix N hp B := by
  classical
  ext r c
  by_cases hblocks : c.val / p ≤ r.val / p
  · let d := r.val / p - c.val / p
    let f : ℕ → K := fun z =>
      coeff (z / p) (A ⟨r.val % p, Nat.mod_lt _ hp⟩ ⟨z % p, Nat.mod_lt _ hp⟩) *
        coeff (d - z / p) (B ⟨z % p, Nat.mod_lt _ hp⟩ ⟨c.val % p, Nat.mod_lt _ hp⟩)
    let T : Finset ℕ := (Finset.range ((d + 1) * p)).filter fun z =>
      phaseMidIndex p r.val z ≤ N
    let V : Finset (Fin (N + 1)) := Finset.univ.filter fun j =>
      c.val / p ≤ j.val / p ∧ j.val / p ≤ r.val / p
    have hzq {z : ℕ} (hz : z ∈ Finset.range ((d + 1) * p)) :
        z / p ≤ d ∧ z / p ≤ r.val / p := by
      have hlt := (Nat.div_lt_iff_lt_mul hp).2 (Finset.mem_range.mp hz)
      have hle : z / p ≤ d := by omega
      exact ⟨hle, hle.trans (Nat.sub_le _ _)⟩
    have hdiscard : (∑ z ∈ Finset.range ((d + 1) * p), f z) = ∑ z ∈ T, f z := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hzT
      have hout : N < phaseMidIndex p r.val z := by
        have hn : ¬ phaseMidIndex p r.val z ≤ N := fun h => hzT (Finset.mem_filter.mpr ⟨hz, h⟩)
        omega
      have hrN : r.val ≤ N := by have := r.isLt; omega
      obtain ⟨hq0, _, hrphase, hzphase⟩ := phaseMidIndex_outside hp hrN (hzq hz).2 hout
      have he := hcut ⟨r.val % p, Nat.mod_lt _ hp⟩ ⟨z % p, Nat.mod_lt _ hp⟩ hrphase hzphase
      simp [f, hq0, he]
    have hrestrict :
        (∑ j : Fin (N + 1), unrollPhaseMatrix N hp A r j * unrollPhaseMatrix N hp B j c) =
        ∑ j ∈ V, unrollPhaseMatrix N hp A r j * unrollPhaseMatrix N hp B j c := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have hnot : ¬ (c.val / p ≤ j.val / p ∧ j.val / p ≤ r.val / p) := by
        intro he
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      by_cases h : j.val / p ≤ r.val / p
      · have hc : ¬ c.val / p ≤ j.val / p := by omega
        simp [unrollPhaseMatrix, hc]
      · simp [unrollPhaseMatrix, h]
    have hsum : (∑ z ∈ T, f z) =
        ∑ j ∈ V, unrollPhaseMatrix N hp A r j * unrollPhaseMatrix N hp B j c := by
      apply Finset.sum_bij (fun z hz => (⟨phaseMidIndex p r.val z,
        by have := (Finset.mem_filter.mp hz).2; omega⟩ : Fin (N + 1)))
      · intro z hz
        have hzR := (Finset.mem_filter.mp hz).1
        have hq := hzq hzR
        have hmid := (phaseMidIndex_divmod (r := r.val) (z := z) hp).1
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change c.val / p ≤ phaseMidIndex p r.val z / p ∧
          phaseMidIndex p r.val z / p ≤ r.val / p
        rw [hmid]
        have hkey : ∀ a b q : ℕ, b ≤ a → q ≤ a - b → b ≤ a - q := by omega
        exact ⟨hkey _ _ _ hblocks hq.1, Nat.sub_le _ _⟩
      · intro z hz z' hz' he
        have hzq1 := (hzq (Finset.mem_filter.mp hz).1).2
        have hzq2 := (hzq (Finset.mem_filter.mp hz').1).2
        have hv := congrArg (fun i : Fin (N + 1) => i.val) he
        exact phaseMidIndex_injective hp hzq1 hzq2 hv
      · intro j hj
        obtain ⟨_, hjlow, hjhigh⟩ := Finset.mem_filter.mp hj
        let q := r.val / p - j.val / p
        let z := q * p + j.val % p
        have hq : q ≤ d := by dsimp [q, d]; omega
        have hzdiv : z / p = q := by
          dsimp [z]
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp,
            Nat.div_eq_of_lt (Nat.mod_lt _ hp), zero_add]
        have hzmod : z % p = j.val % p := by
          dsimp [z]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
        have hzrange : z ∈ Finset.range ((d + 1) * p) := by
          apply Finset.mem_range.mpr
          apply (Nat.div_lt_iff_lt_mul hp).mp
          rw [hzdiv]
          omega
        have hmid : phaseMidIndex p r.val z = j.val := by
          unfold phaseMidIndex
          rw [hzdiv, hzmod]
          have hsub : r.val / p - q = j.val / p := by
            dsimp [q]
            exact Nat.sub_sub_self hjhigh
          rw [hsub, Nat.mul_comm]
          exact Nat.div_add_mod j.val p
        refine ⟨z, Finset.mem_filter.mpr ⟨hzrange, ?_⟩, ?_⟩
        · rw [hmid]
          have := j.isLt
          omega
        · exact Fin.ext hmid
      · intro z hz
        have hzR := (Finset.mem_filter.mp hz).1
        have hq := hzq hzR
        have hmidD := (phaseMidIndex_divmod (r := r.val) (z := z) hp).1
        have hmidM := (phaseMidIndex_divmod (r := r.val) (z := z) hp).2
        have ha : phaseMidIndex p r.val z / p ≤ r.val / p := by
          rw [hmidD]
          exact Nat.sub_le _ _
        have hb : c.val / p ≤ phaseMidIndex p r.val z / p := by
          rw [hmidD]
          have hkey : ∀ a b q : ℕ, b ≤ a → q ≤ a - b → b ≤ a - q := by omega
          exact hkey _ _ _ hblocks hq.1
        simp only [f, unrollPhaseMatrix, ha, hb, ↓reduceIte]
        have hphase : (⟨phaseMidIndex p r.val z % p, Nat.mod_lt _ hp⟩ : Fin p) =
            ⟨z % p, Nat.mod_lt _ hp⟩ := Fin.ext hmidM
        have hA : r.val / p - (r.val / p - z / p) = z / p := Nat.sub_sub_self hq.2
        have hB : r.val / p - z / p - c.val / p = d - z / p := by dsimp [d]; omega
        simp only [hmidD, hphase, hA, hB]
    rw [unrollPhaseMatrix, ite_eq_left hblocks]
    change coeff d ((A * B) ⟨r.val % p, Nat.mod_lt _ hp⟩
      ⟨c.val % p, Nat.mod_lt _ hp⟩) =
      (unrollPhaseMatrix N hp A * unrollPhaseMatrix N hp B) r c
    rw [coeff_phase_matrix_mul_flat hp, Matrix.mul_apply]
    exact hdiscard.trans (hsum.trans hrestrict.symm)
  · have hlt : r.val / p < c.val / p := by omega
    rw [unrollPhaseMatrix, ite_eq_right hblocks, unroll_mul_zero_of_later_block hp A B r c hlt]

/-- Unrolling the phase identity gives the identity on the finite physical board. -/
theorem unrollPhaseMatrix_one (N : ℕ) {p : ℕ} (hp : 0 < p) :
    unrollPhaseMatrix N hp (1 : Matrix (Fin p) (Fin p) K⟦X⟧) = 1 := by
  ext r c
  by_cases he : r = c
  · subst c
    simp [unrollPhaseMatrix, coeff_one]
  · by_cases hq : c.val / p ≤ r.val / p
    · by_cases hm : r.val % p = c.val % p
      · have hqne : r.val / p ≠ c.val / p := by
          intro heq
          apply he
          apply Fin.ext
          have hr := Nat.div_add_mod r.val p
          have hc := Nat.div_add_mod c.val p
          rw [heq, hm] at hr
          omega
        have hd : r.val / p - c.val / p ≠ 0 := by omega
        simp [unrollPhaseMatrix, hq, Matrix.one_apply, hm, coeff_one, hd, he]
      · simp [unrollPhaseMatrix, hq, Fin.ext_iff, hm, he]
    · simp [unrollPhaseMatrix, hq, he]

/-- The head data of either canonical strip supply the cyclic inverse's actual last-head cut. -/
theorem canonical_cyclic_inverse_head_cut {k w : ℕ}
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hS : HeadData w S)
    {r c : Fin (k + 1)} (hr : r.val ≤ w) (hc : w < c.val) :
    coeff 0 (S.L r c) = 0 := by
  cases S with
  | inp T => exact cyclic_inverse_constant_head_cut T.hL hS.2.2.2 hr hc
  | out T => exact cyclic_inverse_constant_head_cut T.hL hS.2.2.2 hr hc

/-- At every selected column, the cyclic inverse times the heat is the identity column. -/
theorem cyclic_selected_column {T L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse T L C I) {j : Fin p} (hj : j ∈ C)
    (i : Fin p) : (L * T) i j = (1 : Matrix (Fin p) (Fin p) K⟦X⟧) i j := by
  rw [hL.mul_apply_left, Matrix.one_apply]
  by_cases hi : i ∈ C
  · exact hL.left i hi j hj
  · have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
    rw [ite_eq_right hne]
    exact Finset.sum_eq_zero fun t _ => by rw [hL.row_eq_zero i hi t, zero_mul]

/-- A phase-matrix identity column remains an identity column after finite unrolling. -/
theorem unrollPhaseMatrix_of_identity_column {N p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (r c : Fin (N + 1))
    (hcol : ∀ i : Fin p, A i ⟨c.val % p, Nat.mod_lt _ hp⟩ =
      (1 : Matrix (Fin p) (Fin p) K⟦X⟧) i ⟨c.val % p, Nat.mod_lt _ hp⟩) :
    unrollPhaseMatrix N hp A r c = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K) r c := by
  have he : unrollPhaseMatrix N hp A r c =
      unrollPhaseMatrix N hp (1 : Matrix (Fin p) (Fin p) K⟦X⟧) r c := by
    unfold unrollPhaseMatrix
    split_ifs
    · rw [hcol]
    · rfl
  rw [he, unrollPhaseMatrix_one]

/-- A phase-matrix identity row remains an identity row after finite unrolling. -/
theorem unrollPhaseMatrix_of_identity_row {N p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (r c : Fin (N + 1))
    (hrow : ∀ j : Fin p, A ⟨r.val % p, Nat.mod_lt _ hp⟩ j =
      (1 : Matrix (Fin p) (Fin p) K⟦X⟧) ⟨r.val % p, Nat.mod_lt _ hp⟩ j) :
    unrollPhaseMatrix N hp A r c = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K) r c := by
  have he : unrollPhaseMatrix N hp A r c =
      unrollPhaseMatrix N hp (1 : Matrix (Fin p) (Fin p) K⟦X⟧) r c := by
    unfold unrollPhaseMatrix
    split_ifs
    · rw [hrow]
    · rfl
  rw [he, unrollPhaseMatrix_one]

/-- Unrolling a cyclic padded inverse through a balanced final head gives the genuine finite
padded inverse on all repeated seats. -/
theorem unrollPhaseMatrix_isPaddedInverse {N k : ℕ}
    {H : K⟦X⟧} {L : Matrix (Fin (k + 1)) (Fin (k + 1)) K⟦X⟧}
    {C I : Finset (Fin (k + 1))}
    (hL : IsPaddedInverse (phaseMat (k + 1) H) L C I)
    (hcut : cnt I (N % (k + 1)) = cnt C (N % (k + 1))) :
    IsPaddedInverse (mulMat N H) (unrollPhaseMatrix N (by omega) L)
      (repeatedPhaseSeats N (by omega) C) (repeatedPhaseSeats N (by omega) I) := by
  let hp : 0 < k + 1 := by omega
  let M := phaseMat (k + 1) H
  let Lf := unrollPhaseMatrix N hp L
  let Cf := repeatedPhaseSeats N hp C
  let If := repeatedPhaseSeats N hp I
  have hcutL : ∀ i j : Fin (k + 1), i.val ≤ N % (k + 1) → N % (k + 1) < j.val →
      coeff 0 (L i j) = 0 := fun i j hi hj =>
    cyclic_inverse_constant_head_cut hL hcut hi hj
  have hcutM : ∀ i j : Fin (k + 1), i.val ≤ N % (k + 1) → N % (k + 1) < j.val →
      coeff 0 (M i j) = 0 := by
    intro i j hi hj
    change coeff 0 (phaseMat (k + 1) H i j) = 0
    rw [coeff_phaseMat]
    split_ifs with h
    · have : j.val ≤ i.val := by simpa using h
      omega
    · rfl
  have hLM : Lf * mulMat N H = unrollPhaseMatrix N hp (L * M) := by
    rw [← unrollPhaseMat_eq_mulMat N hp H, unrollPhaseMatrix_mul hp L M hcutL]
  have hML : mulMat N H * Lf = unrollPhaseMatrix N hp (M * L) := by
    rw [← unrollPhaseMat_eq_mulMat N hp H, unrollPhaseMatrix_mul hp M L hcutM]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr c
    exact unrollPhaseMatrix_row_zero hp hL r c hr
  · intro r c hc
    exact unrollPhaseMatrix_col_zero hp hL r c hc
  · intro r hr c hc
    have hcphase : (⟨c.val % (k + 1), Nat.mod_lt _ hp⟩ : Fin (k + 1)) ∈ C :=
      (Finset.mem_filter.mp hc).2
    have hentry : (Lf * mulMat N H) r c = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K) r c := by
      rw [hLM]
      apply unrollPhaseMatrix_of_identity_column hp
      intro i
      exact cyclic_selected_column hL hcphase i
    rw [Matrix.one_apply] at hentry
    change (∑ i ∈ If, Lf r i * mulMat N H i c) = _
    rw [← hentry, Matrix.mul_apply]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    change unrollPhaseMatrix N hp L r i * mulMat N H i c = 0
    rw [unrollPhaseMatrix_col_zero hp hL r i hi, zero_mul]
  · intro r hr c hc
    have hrphase : (⟨r.val % (k + 1), Nat.mod_lt _ hp⟩ : Fin (k + 1)) ∈ I :=
      (Finset.mem_filter.mp hr).2
    have hentry : (mulMat N H * Lf) r c = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K) r c := by
      rw [hML]
      apply unrollPhaseMatrix_of_identity_row hp
      intro j
      exact cyclic_selected_row hL hrphase j
    rw [Matrix.one_apply] at hentry
    change (∑ i ∈ Cf, mulMat N H r i * Lf i c) = _
    rw [← hentry, Matrix.mul_apply]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    change mulMat N H r i * unrollPhaseMatrix N hp L i c = 0
    rw [unrollPhaseMatrix_row_zero hp hL i c hi, mul_zero]

/-- Both strip kinds carry their own cyclic padded inverse for their phase masks. -/
theorem stripPhase_paddedInverse {k : ℕ} (S : AnyStrip LambdaField (k + 1) jtSeries) :
    IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L (stripPhaseCols S) (stripPhaseRows S) := by
  cases S with
  | inp T => exact T.hL
  | out T => exact T.hL

/-- The canonical cyclic inverse produces the actual finite inverse through the final head. -/
theorem canonicalFinitePadded {N k w : ℕ} (S : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData w S) (hmod : N % (k + 1) = w) :
    IsPaddedInverse (mulMat N jtSeries) (unrollPhaseMatrix N (by omega) S.L)
      (repeatedPhaseSeats N (by omega) (stripPhaseCols S))
      (repeatedPhaseSeats N (by omega) (stripPhaseRows S)) := by
  apply unrollPhaseMatrix_isPaddedInverse (stripPhase_paddedInverse S)
  rw [hmod]
  exact stripPhase_balance S hS

/-- The finite neutral reading obtained from the actual cyclic strip and its balanced head. -/
noncomputable def canonicalFiniteReading {N k w : ℕ}
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hS : HeadData w S)
    (hmod : N % (k + 1) = w) : Reading N jtSeries :=
  readingOfRepeatedInverse N (by omega) S (unrollPhaseMatrix N (by omega) S.L)
    (canonicalFinitePadded S hS hmod)

/-- The constant phase block of a multiplication operator is lower triangular at every cut. -/
theorem phaseMat_constant_cut {N p : ℕ} (u : K⟦X⟧)
    (i j : Fin p) (hi : i.val ≤ N % p) (hj : N % p < j.val) :
    coeff 0 (phaseMat p u i j) = 0 := by
  rw [coeff_phaseMat]
  split_ifs with h
  · have h' : j.val ≤ i.val := by simpa using h
    omega
  · rfl

/-- Constant-block cuts are preserved by multiplying phase matrices. -/
theorem phaseMatrix_mul_constant_cut {N p : ℕ}
    (A B : Matrix (Fin p) (Fin p) K⟦X⟧)
    (hA : ∀ i j, i.val ≤ N % p → N % p < j.val → coeff 0 (A i j) = 0)
    (hB : ∀ i j, i.val ≤ N % p → N % p < j.val → coeff 0 (B i j) = 0)
    (i j : Fin p) (hi : i.val ≤ N % p) (hj : N % p < j.val) :
    coeff 0 ((A * B) i j) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, Matrix.mul_apply, map_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [map_mul]
  by_cases ht : t.val ≤ N % p
  · have hz : constantCoeff (B t j) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hB t j ht hj
    rw [hz, mul_zero]
  · have hz : constantCoeff (A i t) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hA i t hi (by omega)
    rw [hz, zero_mul]

/-- Unrolling a cyclic inverse between two multiplication gauges gives the actual finite
gauged matrix through the balanced final head. -/
theorem unrollPhaseMatrix_gauged {N p : ℕ} (hp : 0 < p)
    (L : Matrix (Fin p) (Fin p) K⟦X⟧) (u v : K⟦X⟧)
    (hcut : ∀ i j : Fin p, i.val ≤ N % p → N % p < j.val → coeff 0 (L i j) = 0) :
    unrollPhaseMatrix N hp (phaseMat p u * L * phaseMat p v) =
      mulMat N u * unrollPhaseMatrix N hp L * mulMat N v := by
  have hA := phaseMat_constant_cut (N := N) (p := p) u
  have hAL := phaseMatrix_mul_constant_cut (N := N) (phaseMat p u) L hA hcut
  rw [unrollPhaseMatrix_mul hp (phaseMat p u * L) (phaseMat p v) hAL,
    unrollPhaseMatrix_mul hp (phaseMat p u) L hA,
    unrollPhaseMat_eq_mulMat, unrollPhaseMat_eq_mulMat]

/-- The compensated cyclic operator in the two actual restored signal gauges. -/
noncomputable def cyclicCompensatedMatrix {k : ℕ}
    (S S' : AnyStrip LambdaField (k + 1) jtSeries) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) LambdaField⟦X⟧ :=
  phaseMat (k + 1) (PowerSeries.C S.a * S.û)⁻¹ * S.L *
    phaseMat (k + 1) (PowerSeries.C S'.a * S'.û)⁻¹

/-- The cyclic compensated operator unrolls to the actual finite reading's compensated matrix. -/
theorem canonicalFiniteReading_compensated_eq_unroll {N k w : ℕ}
    (S S' : AnyStrip LambdaField (k + 1) jtSeries) (hS : HeadData w S) (hS' : HeadData w S')
    (hmod : N % (k + 1) = w) :
    (canonicalFiniteReading S hS hmod).compensated (canonicalFiniteReading S' hS' hmod) =
      unrollPhaseMatrix N (by omega) (cyclicCompensatedMatrix S S') := by
  have hcut : ∀ i j : Fin (k + 1), i.val ≤ N % (k + 1) → N % (k + 1) < j.val →
      coeff 0 (S.L i j) = 0 := by
    intro i j hi hj
    rw [hmod] at hi hj
    exact canonical_cyclic_inverse_head_cut S hS hi hj
  change mulMat N (PowerSeries.C S.a * S.û)⁻¹ * unrollPhaseMatrix N (by omega) S.L *
    mulMat N (PowerSeries.C S'.a * S'.û)⁻¹ =
      unrollPhaseMatrix N (by omega) (cyclicCompensatedMatrix S S')
  unfold cyclicCompensatedMatrix
  exact (unrollPhaseMatrix_gauged (by omega) S.L _ _ hcut).symm

/-- The phase of a signed physical index. -/
def integerPhase (p : ℕ) (hp : 0 < p) (z : ℤ) : Fin p :=
  ⟨(z % (p : ℤ)).toNat, by
    have h0 := Int.emod_nonneg z (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne')
    have h1 := Int.emod_lt_of_pos z (show (0 : ℤ) < p by exact_mod_cast hp)
    have he := Int.toNat_of_nonneg h0
    omega⟩

/-- The bilateral block-Toeplitz entry of a cyclic phase matrix. -/
noncomputable def bilateralPhaseEntry (p : ℕ) (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (r c : ℤ) : K :=
  if c / (p : ℤ) ≤ r / (p : ℤ) then
    coeff (r / (p : ℤ) - c / (p : ℤ)).toNat (A (integerPhase p hp r) (integerPhase p hp c))
  else 0

/-- The causal block unrolling has upper bandwidth `p - 1` on the whole integer line. -/
theorem bilateralPhaseEntry_upperBand (p : ℕ) (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (r c : ℤ)
    (hfar : r - c < 1 - (p : ℤ)) : bilateralPhaseEntry p hp A r c = 0 := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hr0 := Int.emod_nonneg r (ne_of_gt hpZ)
  have hrl := Int.emod_lt_of_pos r hpZ
  have hc0 := Int.emod_nonneg c (ne_of_gt hpZ)
  have hcl := Int.emod_lt_of_pos c hpZ
  have hr := Int.emod_add_mul_ediv r p
  have hc := Int.emod_add_mul_ediv c p
  have horder : ¬ c / (p : ℤ) ≤ r / (p : ℤ) := by
    intro h
    have hprod := mul_nonneg (le_of_lt hpZ) (show 0 ≤ r / (p : ℤ) - c / (p : ℤ) by omega)
    nlinarith
  simp [bilateralPhaseEntry, horder]

/-- The signed-depth strip read from the bilateral cyclic block matrix. -/
noncomputable def cyclicMatrixStrip (p : ℕ) (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) : PeriodPromotion.Strip K :=
  PeriodPromotion.ofMatrix p (bilateralPhaseEntry p hp A)

/-- Every signed-depth entry of the cyclic strip is the actual bilateral block entry. -/
theorem cyclicMatrixStrip_entry (p : ℕ) (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (r c : ℤ) :
    PeriodPromotion.matrixEntry p (cyclicMatrixStrip p hp A) r c =
      bilateralPhaseEntry p hp A r c :=
  PeriodPromotion.matrixEntry_ofMatrix p (bilateralPhaseEntry p hp A)
    (bilateralPhaseEntry_upperBand p hp A) r c

/-- At nonnegative physical positions the bilateral and finite phase unrollings agree. -/
theorem bilateralPhaseEntry_eq_unroll {N p : ℕ} (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) K⟦X⟧) (r c : Fin (N + 1)) :
    bilateralPhaseEntry p hp A r.val c.val = unrollPhaseMatrix N hp A r c := by
  simp only [bilateralPhaseEntry, unrollPhaseMatrix, integerPhase, ← Int.natCast_ediv,
    ← Int.natCast_emod, Int.toNat_sub, Int.toNat_natCast, Int.ofNat_le]

/-- The genuine bilateral cyclic compensated operator reads the actual finite compensated matrix. -/
theorem canonicalFiniteReading_upperCompensatedReadout {N k w : ℕ}
    (S S' : AnyStrip LambdaField (k + 1) jtSeries) (hS : HeadData w S) (hS' : HeadData w S')
    (hmod : N % (k + 1) = w) :
    UpperCompensatedReadout (p := k + 1)
      (canonicalFiniteReading S hS hmod) (canonicalFiniteReading S' hS' hmod)
      (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S S')) := by
  intro r c hr hrc hc
  have hrN : r ≤ N := by omega
  let ri : Fin (N + 1) := ⟨r, by omega⟩
  let ci : Fin (N + 1) := ⟨c, by omega⟩
  change PeriodPromotion.matrixEntry (k + 1)
      (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S S')) ri.val ci.val = _
  rw [cyclicMatrixStrip_entry]
  rw [bilateralPhaseEntry_eq_unroll (N := N) (by omega) (cyclicCompensatedMatrix S S') ri ci]
  exact congrArg (fun M => M ri ci)
    (canonicalFiniteReading_compensated_eq_unroll S S' hS hS' hmod).symm

/-- The actual finite reading has the canonical first-window masks and signal. -/
theorem canonicalFiniteReading_prefixMatch {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (houter : span χ.D = 2)
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hS : HeadData χ.ω.width S)
    (hL : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hproper : S.U = (properReading (cellProfile B).2).signal) :
    CanonicalPrefixMatch hB hχ hch hper
      (canonicalFiniteReading S hS (show Prof.span (cellProfile B).2 % (k + 1) = χ.ω.width by
        have hN := domino_chart_profile_span hB hχ hch hper houter
        have hw : χ.ω.width < k + 1 := (chart_numerics (p := k + 1) hper.symm hχ).2.2.2.1
        rw [hN]
        simp [twoCopySpan, Nat.add_mod, Nat.mod_eq_of_lt hw])) S := by
  apply readingOfRepeatedInverse_prefixMatch hB hχ hch hper S hL hproper

/-- A canonical finite reading is unchanged by transport between equal board sizes. -/
theorem canonicalFiniteReading_cast {m N k w : ℕ} (hm : m = N)
    (S : AnyStrip LambdaField (k + 1) jtSeries) (hS : HeadData w S)
    (hmod : N % (k + 1) = w) :
    (hm.symm ▸ canonicalFiniteReading S hS hmod) =
      canonicalFiniteReading S hS (show m % (k + 1) = w by rw [hm]; exact hmod) := by
  cases hm
  rfl

/-- The actual cyclic neutral reading supplies the promoted-period rank input once its own
compensated bilateral strip has the promoted private-row period. -/
noncomputable def promotedPeriodInputOfActualCyclic {B : Diagram} {χ : Chart} {k g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (houter : span χ.D = 2)
    (S S' : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData χ.ω.width S) (hS' : HeadData χ.ω.width S')
    (hL : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hproper : S.U = (properReading (cellProfile B).2).signal)
    (hperiod : PeriodPromotion.PrivatePeriodThrough (k + 1) g g 0
      (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S S'))) :
    PromotedPeriodInput (1 - chartRankMatrix hB hχ hch hper) g
      (twoCopySpan (k + 1) χ.ω.width) := by
  let N := twoCopySpan (k + 1) χ.ω.width
  have hw : χ.ω.width < k + 1 := (chart_numerics (p := k + 1) hper.symm hχ).2.2.2.1
  have hmod : N % (k + 1) = χ.ω.width := by
    dsimp [N, twoCopySpan]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hw]
  let F := canonicalFiniteReading S hS hmod
  let F' := canonicalFiniteReading S' hS' hmod
  let C := cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S S')
  have hm : Prof.span (cellProfile B).2 = N :=
    domino_chart_profile_span hB hχ hch hper houter
  have hmatch : CanonicalPrefixMatch hB hχ hch hper (hm.symm ▸ F) S := by
    rw [canonicalFiniteReading_cast hm S hS hmod]
    exact canonicalFiniteReading_prefixMatch hB hχ hch hper houter S hS hL hproper
  have hread : UpperCompensatedReadout (p := k + 1) F F' C :=
    canonicalFiniteReading_upperCompensatedReadout S S' hS hS' hmod
  exact promotedPeriodInputOfCanonicalReading hB hχ hch hper houter F F' S hS C hperiod
    hread hmatch

/-- Promoted private periods of the two genuine cyclic compensated strips give divisor charts. -/
theorem divisor_charts_of_actual_cyclic_periods {B : Diagram} {χ : Chart} {k g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = k + 1) (houter : span χ.D = 2)
    (hg : 2 ≤ g) (hgp : g < k + 1) (hdiv : g ∣ k + 1)
    (S S' : AnyStrip LambdaField (k + 1) jtSeries)
    (hS : HeadData χ.ω.width S) (hS' : HeadData χ.ω.width S')
    (hL : IsPaddedInverse (phaseMat (k + 1) jtSeries) S.L
      (neutralC (cellProfile B).2 (k + 1)) (neutralI (cellProfile B).2 (k + 1)))
    (hL' : IsPaddedInverse (phaseMat (k + 1) jtSeries) S'.L
      (neutralC (cellProfile (rotate B)).2 (k + 1))
      (neutralI (cellProfile (rotate B)).2 (k + 1)))
    (hproper : S.U = (properReading (cellProfile B).2).signal)
    (hproper' : S'.U = (properReading (cellProfile (rotate B)).2).signal)
    (hperiod : PeriodPromotion.PrivatePeriodThrough (k + 1) g g 0
      (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S S')))
    (hperiod' : PeriodPromotion.PrivatePeriodThrough (k + 1) g g 0
      (cyclicMatrixStrip (k + 1) (by omega) (cyclicCompensatedMatrix S' S))) :
    HasProperPitch B g ∧ HasProperPitch χ.ω.E g := by
  have hperR : χ.rotate.period = k + 1 := by
    change χ.ω.rotate.period = k + 1
    rw [MarkedInner.period_rotate]
    exact hper
  have houterR : span χ.rotate.D = 2 := by
    change span (rotate χ.D) = 2
    rw [SkewGluing.span_rotate]
    exact houter
  have hwR : χ.rotate.ω.width = χ.ω.width := MarkedInner.width_rotate χ.ω
  have hSR : HeadData χ.rotate.ω.width S' := by rw [hwR]; exact hS'
  have hS'R : HeadData χ.rotate.ω.width S := by rw [hwR]; exact hS
  let plus := promotedPeriodInputOfActualCyclic hB hχ hch hper houter
    S S' hS hS' hL hproper hperiod
  have minus := promotedPeriodInputOfActualCyclic (isConnectedSkew_rotate hB) hχ.rotate
    (TwoRoots.chart_rotate hχ hch) hperR houterR S' S hSR hS'R hL' hproper' hperiod'
  rw [hwR] at minus
  apply divisor_charts_of_promoted_period hB hχ hch hper hg hgp hdiv
    (N := twoCopySpan (k + 1) χ.ω.width) (by unfold twoCopySpan; omega) plus minus

end SkewRestorationTensor
