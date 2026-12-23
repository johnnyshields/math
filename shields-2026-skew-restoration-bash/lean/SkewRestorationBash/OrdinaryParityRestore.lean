/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinarySeatGeometry
import SkewRestorationBash.GlobalWholeQ
import SkewRestorationBash.PhysicalField

/-!
# HH parity at the first genuine changing private edge

The ordinary Euler obstruction in `rs:cap-log-gradients` can use a single
changing adjacent edge. The independent positive-raw comparisons at that edge
supply the upper row as soon as the aggregate adjacent square gives a nonzero
count change. The isolated `h_p` derivative supplies the signed unit bias.
There is no need to order the rational-function field or to extend the signed
bias to every stride in this ordinary contradiction.
-/

open scoped Matrix BigOperators
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing (Diagram IsConnectedSkew cellProfile cellSchur rotate span)
open SkewCoframeRigidity.Coframe (CohField)

private abbrev ModTwoRing := MvPolynomial ℕ+ (ZMod 2)
private abbrev ModTwoField := FractionRing ModTwoRing

section FirstEdge

variable {R : Type*} [CommRing R] {M : ℕ}

/-- Binary variation gives a genuine adjacent change. This form needs no order on
the coefficient ring: the two bit values are encoded by their Boolean occupants. -/
theorem ordinary_binary_adjacent_change (u : Fin M → R)
    (hb : ∀ i, u i = 0 ∨ u i = 1) (hv : ∃ i j, u i ≠ u j) :
    ∃ i j : Fin M, j.val = i.val + 1 ∧ u i ≠ u j := by
  classical
  let v (i : Fin M) : ℕ := if u i = 0 then 0 else 1
  have hv₀ (i : Fin M) : u i = (v i : R) := by
    rcases hb i with h | h
    · simp [v, h]
    · by_cases hz : u i = 0
      · simp [v, hz]
      · simp [v, h]
  obtain ⟨a, b, hab⟩ := hv
  have hneq : v a ≠ v b := fun he => hab ((hv₀ a).trans ((congrArg (fun n : ℕ => (n : R)) he).trans
    (hv₀ b).symm))
  obtain ⟨i, j, hstep, hne⟩ := exists_fin_adjacent_ne v ⟨a, b, hneq⟩
  exact ⟨i, j, hstep, fun he => hne (by simp [v, he])⟩

/-- On a changing scalar seat the exact isolated edge already determines a signed
unit bias. In the ordinary parity argument no more than this one edge is needed. -/
theorem ordinary_binary_bias_at_changing_edge (a b c : R)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hne : a ≠ b)
    (hEdge : 1 = b * a + (1 - b) * (1 - a) - c * (b - a)) : c = -1 ∨ c = 1 := by
  have h := binary_strain_of_complementary_edge a b c ha hb hEdge
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hne (ha.trans hb.symm)).elim
  · have hc : (1 : R) = -c := by simpa [ha, hb] using h
    exact Or.inl (by simpa using congrArg Neg.neg hc.symm)
  · exact Or.inr (by simpa [ha, hb, pow_two] using h.symm)
  · exact (hne (ha.trans hb.symm)).elim

end FirstEdge

section AggregateZero

variable {d : ℕ} {K : Type*} [CommRing K]
local notation "LMat" => Matrix (Fin d) (Fin d) K

private theorem ordinary_lower_increment (A B : LMat) (P : OrdinaryPrivatePartition A B) :
    ∀ i j, i < j → (B - A) i j = 0 := by
  intro i j hij
  rcases lt_or_eq_of_le (P.ordered hij.le) with he | he
  · rw [Matrix.sub_apply, P.lowerA i j he, P.lowerB i j he, sub_self]
  · by_cases hs : P.block i ∈ P.stationary
    · rw [Matrix.sub_apply, P.same i j he hs, sub_self]
    · exact (hij.ne (P.scalar i j he hs)).elim

private theorem ordinary_stride_zero_is_one :
    ordinaryStrideShift K d 0 = (1 : LMat) := by
  apply Matrix.ext
  intro i j
  by_cases he : i = j
  · subst j
    simp [ordinaryStrideShift]
  · have hval : i.val ≠ j.val := fun h => he (Fin.ext h)
    simp [ordinaryStrideShift, hval, he]

private theorem ordinary_zero_edge_trace (A B : LMat) (P : OrdinaryPrivatePartition A B)
    (c : ℕ → K) :
    Matrix.trace (pathEdge (ordinaryStrideShift K d 0) (Shields.toeplitzLower c d) A B) =
      Matrix.trace (B * A) + c 0 * Matrix.trace (B - A) := by
  let W := Shields.toeplitzLower c d
  have hw (i j : Fin d) (hij : i < j) : W i j = 0 := by
    have hn := not_le_of_gt (Fin.lt_def.mp hij)
    simp [W, hn]
  have hc : Matrix.trace ((B - A) * W) = c 0 * Matrix.trace (B - A) := by
    rw [trace_mul_lower _ _ (ordinary_lower_increment A B P) hw, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [W, Matrix.diag_apply, mul_comm]
  change Matrix.trace (pathEdge (ordinaryStrideShift K d 0) W A B) = _
  rw [ordinary_stride_zero_is_one, pathEdge, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_mul_comm W A]
  rw [sub_mul, Matrix.trace_sub] at hc
  linear_combination hc

/-- The exact paired zero-shift aggregate square. Both independently observed
self traces are inputs; an edge trace alone does not pay them. The factor two
is canceled only when it is nonzero in the physical field. -/
theorem ordinary_adjacent_aggregate_square {K : Type*} [Field K] [CharZero K]
    (Am Bm Ap Bp Sm Sp : Matrix (Fin d) (Fin d) K)
    (Pm : OrdinaryPrivatePartition Am Bm) (Pp : OrdinaryPrivatePartition Ap Bp)
    (cm cp : ℕ → K) (Wm Wp : Matrix (Fin d) (Fin d) K)
    (hSame : Bm + Bp = Am + Ap)
    (hEdge : Matrix.trace
          (pathEdge (ordinaryStrideShift K d 0) (Shields.toeplitzLower cm d) Am Bm) +
        Matrix.trace (pathEdge (ordinaryStrideShift K d 0) (Shields.toeplitzLower cp d) Ap Bp) =
      Matrix.trace (pathEdge (ordinaryStrideShift K d 0) Wm Sm Sm) +
        Matrix.trace (pathEdge (ordinaryStrideShift K d 0) Wp Sp Sp))
    (hSelfA : Matrix.trace (Am * Am) + Matrix.trace (Ap * Ap) =
      Matrix.trace (Sm * Sm) + Matrix.trace (Sp * Sp))
    (hSelfB : Matrix.trace (Bm * Bm) + Matrix.trace (Bp * Bp) =
      Matrix.trace (Sm * Sm) + Matrix.trace (Sp * Sp)) :
    (∑ i, (Bm i i - Am i i) ^ 2) = (cm 0 - cp 0) * Matrix.trace (Bm - Am) := by
  have hOpp : Bp - Ap = -(Bm - Am) := by
    calc
      _ = (Bm + Bp) - (Am + Ap) - (Bm - Am) := by abel
      _ = _ := by rw [hSame, sub_self, zero_sub]
  have htr : Matrix.trace (Bp - Ap) = -Matrix.trace (Bm - Am) := by
    rw [hOpp, Matrix.trace_neg]
  have hQ : Matrix.trace ((Bp - Ap) * (Bp - Ap)) =
      Matrix.trace ((Bm - Am) * (Bm - Am)) := by
    rw [hOpp, neg_mul_neg]
  have hExpand (A B : Matrix (Fin d) (Fin d) K) :
      Matrix.trace ((B - A) * (B - A)) =
        Matrix.trace (B * B) + Matrix.trace (A * A) - 2 * Matrix.trace (B * A) := by
    simp only [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm A B]
    ring
  have hE := hEdge
  rw [ordinary_zero_edge_trace Am Bm Pm cm, ordinary_zero_edge_trace Ap Bp Pp cp, htr] at hE
  simp only [ordinary_stride_zero_is_one, pathEdge, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_mul_comm Wm Sm, Matrix.trace_mul_comm Wp Sp,
    add_sub_cancel_right] at hE
  have hDouble : 2 * Matrix.trace ((Bm - Am) * (Bm - Am)) =
      2 * ((cm 0 - cp 0) * Matrix.trace (Bm - Am)) := by
    rw [Matrix.trace_sub]
    linear_combination hExpand Am Bm + hExpand Ap Bp - hQ + hSelfA + hSelfB - 2 * hE
  have hResult := mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0) hDouble
  rw [trace_mul_lower _ _ (ordinary_lower_increment Am Bm Pm)
    (ordinary_lower_increment Am Bm Pm)] at hResult
  simpa only [Matrix.sub_apply, pow_two] using hResult


/-- The local zero-shift self comparison uses the actual physical raw matrix
and the genuine positive self comparisons. There is no original derivative
at an independent unit. Here `raw` lists exactly the positive terms of the
actual fixed-unit Toeplitz matrix. -/
theorem ordinary_zero_self_of_positive_self {J : Type*} [Fintype J]
    (Hm Hp Fm Fp : LMat) (raw : J → K) (T : J → LMat)
    (hWhole : Hm + Hp = Fm + Fp)
    (hm : Hm * (1 + ∑ j, raw j • T j) * Hm = -Hm)
    (hp : Hp * (1 + ∑ j, raw j • T j) * Hp = -Hp)
    (fm : Fm * (1 + ∑ j, raw j • T j) * Fm = -Fm)
    (fp : Fp * (1 + ∑ j, raw j • T j) * Fp = -Fp)
    (hPos : ∀ j, Matrix.trace (Hm * T j * Hm) + Matrix.trace (Hp * T j * Hp) =
      Matrix.trace (Fm * T j * Fm) + Matrix.trace (Fp * T j * Fp)) :
    Matrix.trace (Hm * Hm) + Matrix.trace (Hp * Hp) =
      Matrix.trace (Fm * Fm) + Matrix.trace (Fp * Fp) := by
  have contract (A : LMat) (hA : A * (1 + ∑ j, raw j • T j) * A = -A) :
      Matrix.trace (A * A) + ∑ j, raw j * Matrix.trace (A * T j * A) =
        -Matrix.trace A := by
    have h := congrArg Matrix.trace hA
    simpa only [mul_add, mul_one, add_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_neg] using h
  have hRaw :
      (∑ j, raw j * Matrix.trace (Hm * T j * Hm)) +
        (∑ j, raw j * Matrix.trace (Hp * T j * Hp)) =
      (∑ j, raw j * Matrix.trace (Fm * T j * Fm)) +
        (∑ j, raw j * Matrix.trace (Fp * T j * Fp)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add, ← mul_add, hPos j]
  have htr := congrArg Matrix.trace hWhole
  simp only [Matrix.trace_add] at htr
  linear_combination contract Hm hm + contract Hp hp - contract Fm fm - contract Fp fp -
    hRaw - htr
end AggregateZero
/-- The nonzero change in one literal binary coordinate makes the actual sum of
squares nonzero on that edge. Thus its physical aggregate square gives a nonzero
total count change without choosing an order on `CohField`. -/
theorem ordinary_count_change_at_actual_edge {I : Type*} [Fintype I]
    (x : I → CohField) (i : I) (hi : x i ≠ 0) (β a b : CohField)
    (hSquare : (∑ k, x k ^ 2) = β * (b - a)) : b - a ≠ 0 := by
  let : IsFormallyReal CohField := coh_field_isFormallyReal
  classical
  intro hzero
  rw [hzero, mul_zero] at hSquare
  simp only [pow_two] at hSquare
  rw [← Finset.add_sum_erase Finset.univ (fun k => x k * x k) (Finset.mem_univ i)] at hSquare
  have hi' := IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self (x i))
    (IsSumSq.sum_mul_self (Finset.univ.erase i) x) hSquare
  exact hi (mul_self_eq_zero.mp hi')

/-- Restrict the intact paired inverse identity and then differentiate in a
genuine positive raw. The four motion terms must use that same derivative and
the same actual window. -/
theorem ordinary_paired_self_of_actual_derivative {N a d : ℕ}
    (h : a + d ≤ N + 1) (q : Fin (N + 1))
    (Hm Hp Fm Fp : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField)
    (hWhole : Hm + Hp = Fm + Fp)
    (wm wp vm vp : Matrix (Fin d) (Fin d) CohField) :
    let win := strideWindow h
    let dRaw := rawLetterDerivation q.val
    let Am := Hm.submatrix win win
    let Ap := Hp.submatrix win win
    let Sm := Fm.submatrix win win
    let Sp := Fp.submatrix win win
    let T := ordinaryStrideShift CohField d q.val
    (matrixDerivative dRaw Hm).submatrix win win = pathEdge T wm Am Am →
    (matrixDerivative dRaw Hp).submatrix win win = pathEdge T wp Ap Ap →
    (matrixDerivative dRaw Fm).submatrix win win = pathEdge T vm Sm Sm →
    (matrixDerivative dRaw Fp).submatrix win win = pathEdge T vp Sp Sp →
    Matrix.trace (Am * T * Am) + Matrix.trace (Ap * T * Ap) =
      Matrix.trace (Sm * T * Sm) + Matrix.trace (Sp * T * Sp) := by
  dsimp only
  intro hm hp fm fp
  let win := strideWindow h
  let T := ordinaryStrideShift CohField d q.val
  have hpair :
      (matrixDerivative (rawLetterDerivation q.val) Hm).submatrix win win +
        (matrixDerivative (rawLetterDerivation q.val) Hp).submatrix win win =
      (matrixDerivative (rawLetterDerivation q.val) Fm).submatrix win win +
        (matrixDerivative (rawLetterDerivation q.val) Fp).submatrix win win := by
    apply Matrix.ext
    intro i j
    have he := congrArg (fun A : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
      rawLetterDerivation q.val (A (win i) (win j))) hWhole
    simpa only [matrixDerivative, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply,
      map_add] using he
  have ht (W A : Matrix (Fin d) (Fin d) CohField) :
      Matrix.trace (pathEdge T W A A) = Matrix.trace (A * T * A) := by
    simp only [pathEdge, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm W A,
      add_sub_cancel_right]
  have he := congrArg Matrix.trace (show _ from hpair)
  change Matrix.trace
      ((matrixDerivative (rawLetterDerivation q.val) Hm).submatrix win win +
        (matrixDerivative (rawLetterDerivation q.val) Hp).submatrix win win) =
    Matrix.trace
      ((matrixDerivative (rawLetterDerivation q.val) Fm).submatrix win win +
        (matrixDerivative (rawLetterDerivation q.val) Fp).submatrix win win) at he
  rw [hm, hp, fm, fp, Matrix.trace_add, Matrix.trace_add] at he
  dsimp only [T] at ht
  simpa only [ht] using he

/-- The local fixed-unit contraction follows by the two actual cuts from the
original matrix contraction. There is no appeal to a new local normalizer. -/
theorem ordinary_projected_private_contract {N a d : ℕ} {K : Type*} [CommRing K]
    (h : a + d ≤ N) (Q H : Matrix (Fin N) (Fin N) K)
    (hContract : Q * H * Q = -Q)
    (hL : ordinarySeatCut Q a) (hR : ordinarySeatCut Q (a + d))
    (hHL : ordinarySeatCut H a) (hHR : ordinarySeatCut H (a + d)) :
    let win := strideWindow h
    let A := Q.submatrix win win
    A * H.submatrix win win * A = -A := by
  dsimp only
  have hQR : ordinarySeatCut (Q * H) (a + d) := by
    intro i j hi hj
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : a + d ≤ k.val
    · rw [hR i k hi hk, zero_mul]
    · rw [hHR k j (Nat.lt_of_not_ge hk) hj, mul_zero]
  have he := congrArg
    (fun A : Matrix (Fin N) (Fin N) K => A.submatrix (strideWindow h) (strideWindow h)) hContract
  rw [ordinary_window_product (Q * H) Q h hQR hL, ordinary_window_product Q H h hR hHL] at he
  exact he

/-- Ordinary parity on four actual marked windows at one stride. The complete
first-row agreement comes from the intact paired whole, not an assumed paired
logarithmic gradient. Balanced native ranks and inclusions are the source
mark calibration required by the Euler comparison. -/
theorem ordinary_hh_signed_bias_impossible_of_original_windows {N ell w m n am bm ap bp : ℕ}
    (Hm Hp Fm Fp : Matrix (Fin N) (Fin N) CohField) (h : ell + (w + 1) ≤ N)
    (Sm Sp : BiasLocalRead w m n) (Lm : BiasLocalRead w am bm) (Lp : BiasLocalRead w ap bp)
    (hWhole : Hm + Hp = Fm + Fp)
    (hHm : Hm.submatrix (strideWindow h) (strideWindow h) =
      Lm.normalizedHead ordinaryPhysicalBiasEval)
    (hHp : Hp.submatrix (strideWindow h) (strideWindow h) =
      Lp.normalizedHead ordinaryPhysicalBiasEval)
    (hFm : Fm.submatrix (strideWindow h) (strideWindow h) =
      Sm.normalizedHead ordinaryPhysicalBiasEval)
    (hFp : Fp.submatrix (strideWindow h) (strideWindow h) =
      Sp.normalizedHead ordinaryPhysicalBiasEval)
    (hrm : Set.range Sm.cap.rows ⊆ Set.range Sm.head.rows)
    (hrp : Set.range Sp.cap.rows ⊆ Set.range Sp.head.rows)
    (hcm : ∀ i ∈ Set.range Sm.head.cols, i ≠ 0 → i ∈ Set.range Sm.cap.cols)
    (hcp : ∀ i ∈ Set.range Sp.head.cols, i ≠ 0 → i ∈ Set.range Sp.cap.cols)
    (c : CohField) (hc : c = -1 ∨ c = 1)
    (h0 : Lm.normalizedHead ordinaryPhysicalBiasEval 0 0 -
      Lp.normalizedHead ordinaryPhysicalBiasEval 0 0 = c)
    (hPos : ∀ q ≠ 0, Lm.normalizedHead ordinaryPhysicalBiasEval 0 q =
      Lp.normalizedHead ordinaryPhysicalBiasEval 0 q) : False := by
  let f := ordinaryPhysicalBiasEval
  have hf : Function.Injective f := ordinary_physical_bias_eval_injective
  let : CharP ModTwoField 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    have h := congrArg (algebraMap ModTwoRing ModTwoField)
      (CharTwo.two_eq_zero : (2 : ModTwoRing) = 0)
    simpa only [map_ofNat, map_zero] using h)
  have hSame := ordinary_marked_same_index_first_row Hm Hp Fm Fp h Sm Sp Lm Lp f
    hWhole hHm hHp hFm hFp
  obtain ⟨A, B, D, hd, ha, hb⟩ := bias_pair_first_rows Lm Lp f hf
  apply ordinary_hh_bias_obstruction f hf (algebraMap ModTwoRing ModTwoField)
    (IsFractionRing.injective ModTwoRing ModTwoField) Sm.cap Sp.cap Sm.head Sp.head A B D hd c hc
  · intro q
    rw [← ha q, ← hb q, hSame q]
    exact native_paired_head_logGradient Sm Sp f hf hrm hrp hcm hcp q
  · intro q
    rw [← ha q, ← hb q]
    by_cases hq : q = 0
    · subst q
      simpa only [ite_true] using h0
    · rw [hPos q hq, sub_self, ite_eq_right hq]

/-- Eliminate a varying isolated private seat once the two original adjacent
comparisons have been projected. `hSquare` is the aggregate zero-shift edge
comparison; `hPos` is the separately observed positive-raw comparison. -/
theorem OrdinaryUnitPath.hh_stationary_at_original_adjacent
    {N M w m n am bm ap bp : ℕ} {I : Type*} [Fintype I]
    (P : OrdinaryUnitPath N M CohField)
    (D : OrdinaryUnitDriverReceipt P (fun k => rawLetterDerivation k.val))
    (Sm Sp : BiasLocalRead w m n) (Lm : BiasLocalRead w am bm) (Lp : BiasLocalRead w ap bp)
    (p : Fin M) (hp : p.val = 1) (hW : (P.driver p).val + (w + 1) ≤ N)
    (wHm : P.Hm.submatrix (strideWindow hW) (strideWindow hW) =
      Lm.normalizedHead ordinaryPhysicalBiasEval)
    (wHp : P.Hp.submatrix (strideWindow hW) (strideWindow hW) =
      Lp.normalizedHead ordinaryPhysicalBiasEval)
    (wFm : P.Fm.submatrix (strideWindow hW) (strideWindow hW) =
      Sm.normalizedHead ordinaryPhysicalBiasEval)
    (wFp : P.Fp.submatrix (strideWindow hW) (strideWindow hW) =
      Sp.normalizedHead ordinaryPhysicalBiasEval)
    (hrm : Set.range Sm.cap.rows ⊆ Set.range Sm.head.rows)
    (hrp : Set.range Sp.cap.rows ⊆ Set.range Sp.head.rows)
    (hcm : ∀ i ∈ Set.range Sm.head.cols, i ≠ 0 → i ∈ Set.range Sm.cap.cols)
    (hcp : ∀ i ∈ Set.range Sp.head.cols, i ≠ 0 → i ∈ Set.range Sp.cap.cols)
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
  exact ordinary_hh_signed_bias_impossible_of_original_windows P.Hm P.Hp P.Fm P.Fp hW
    Sm Sp Lm Lp P.whole wHm wHp wFm wFp hrm hrp hcm hcp (P.bias p) hBias
    (P.bias_of_matched_heads p hW Lm Lp ordinaryPhysicalBiasEval wHm wHp) hUpper

section WholeAssembly

variable {N : ℕ}
local notation "Mat" => Matrix (Fin (N + 1)) (Fin (N + 1)) CohField

private theorem original_whole_raw_inverse_eq {r : ℕ} (S : SkewGluing.Profile r)
    (hS : S.xi 0 = ((N + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap S hS).negativeInverse =
      embeddedNegativeInverse (wholeProperRows S hS) (wholeProperCols S hS)
        (wholeProperInverse S) :=
  (physical_coframe_cap_of_embeddings_preserves (wholeProperRows S hS) (wholeProperCols S hS)
    (wholeProperInverse S) (fun ⟨i, hi⟩ => whole_proper_rows_ne_zero S hS i hi)
    (fun ⟨i, hi⟩ => whole_proper_cols_ne_zero S hS i hi) (whole_proper_inverse_laws S hS).1
    (whole_proper_inverse_laws S hS).2).2.2

private theorem original_whole_normalized_eq {r : ℕ} (S : SkewGluing.Profile r)
    (hS : S.xi 0 = ((N + 1 : ℕ) : ℤ)) :
    let P := embeddedNegativeInverse (wholeProperRows S hS) (wholeProperCols S hS)
      (wholeProperInverse S)
    (wholePhysicalCoframeCap S hS).normalized =
      normalizedInverse
        (toeplitzGaugeUnit (N + 1) (a := wholeCreationCoefficients S hS)
          (embedded_creation_coefficient_zero (wholeProperRows S hS)
            (wholeProperCols S hS) (wholeProperInverse S) (whole_proper_cols_ne_zero S hS))) P := by
  let B := wholePhysicalCoframeCap S hS
  have hp := original_whole_raw_inverse_eq S hS
  have hc : B.coefficients = wholeCreationCoefficients S hS := by
    unfold PhysicalCoframeCap.coefficients wholeCreationCoefficients
    rw [hp]
  have hG :
      B.gauge = toeplitzGaugeUnit (N + 1) (a := wholeCreationCoefficients S hS)
        (embedded_creation_coefficient_zero (wholeProperRows S hS)
          (wholeProperCols S hS) (wholeProperInverse S) (whole_proper_cols_ne_zero S hS)) := by
    apply Units.ext
    change Shields.toeplitzLower B.coefficients (N + 1) =
      Shields.toeplitzLower (wholeCreationCoefficients S hS) (N + 1)
    rw [hc]
  dsimp only
  change normalizedInverse B.gauge B.negativeInverse = _
  rw [hG, hp]

/-- The same whole normalized matrix used by the paired whole theorem
satisfies the physical positive stride motion, with no extra gauge. -/
theorem ordinary_whole_unit_motion {r : ℕ} (S : SkewGluing.Profile r)
    (hS : S.xi 0 = ((N + 1 : ℕ) : ℤ)) (u : Fin (N + 1)) (hu : 0 < u.val) :
    matrixDerivative (rawLetterDerivation u.val) (wholePhysicalCoframeCap S hS).normalized =
      ordinaryUnitMotion (wholePhysicalCoframeCap S hS).normalized u := by
  rw [original_whole_normalized_eq S hS]
  exact ordinary_unit_motion_of_embedded_derivative (wholeProperRows S hS) (wholeProperCols S hS)
    (wholeProperInverse S) (whole_proper_cols_ne_zero S hS) u hu
    (whole_proper_inverse_laws S hS).1 (whole_proper_inverse_laws S hS).2

/-- The physical finite paired sum and the four actual positive-raw equations
pay an arbitrary tested entry before any scalar projection. -/
theorem ordinary_unit_pair_from_profile_whole {r s : ℕ}
    (F : SkewGluing.Profile r) (H : SkewGluing.Profile s)
    (hF : F.xi 0 = ((N + 1 : ℕ) : ℤ)) (hH : H.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hWhole : F.schur = H.schur) (a b u : Fin (N + 1)) (hu : 0 < u.val) :
    let Hm := (wholePhysicalCoframeCap H hH).normalized
    let Hp := (wholePhysicalCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized
    let Fm := (wholePhysicalCoframeCap F hF).normalized
    let Fp := (wholePhysicalCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized
    ordinaryUnitMotion Hm u b a + ordinaryUnitMotion Hp u b a =
      ordinaryUnitMotion Fm u b a + ordinaryUnitMotion Fp u b a := by
  dsimp only
  exact ordinary_unit_motion_pair (rawLetterDerivation u.val) _ _ _ _ a b u
    (whole_global_normalized_sum F H hF hH hWhole).symm
    (ordinary_whole_unit_motion H hH u hu)
    (ordinary_whole_unit_motion H.rotate ((profile_rotate_top H).trans hH) u hu)
    (ordinary_whole_unit_motion F hF u hu)
    (ordinary_whole_unit_motion F.rotate ((profile_rotate_top F).trans hF) u hu)

/-- Projection of any genuine positive raw of the complete whole matrix,
including a same-index comparison (`ell = 0`) or a zero residual shift
(`q = 0`, `ell > 0`). All three physical cuts are expressed on this same
owned normalized matrix. -/
theorem ordinary_whole_edge_projection {r a d ell : ℕ} (S : SkewGluing.Profile r)
    (hS : S.xi 0 = ((N + 1 : ℕ) : ℤ)) (u : Fin (N + 1)) (hu : 0 < u.val)
    (q : ℕ) (hraw : u.val = ell + q) (ha : a + d ≤ N + 1) (hb : a + ell + d ≤ N + 1) :
    let Q := (wholePhysicalCoframeCap S hS).normalized
    let c := columnCoefficients (Q *ᵥ Pi.single u 1)
    ordinarySeatCut Q a → ordinarySeatCut Q (a + ell + d) → ordinarySeatCut Q ell →
    (matrixDerivative (rawLetterDerivation u.val) Q).submatrix (strideWindow hb) (strideWindow ha) =
      pathEdge (ordinaryStrideShift CohField d q)
        (Shields.toeplitzLower (fun j => c (ell + j)) d)
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb)) := by
  dsimp only
  intro hL hR hD
  let Q := (wholePhysicalCoframeCap S hS).normalized
  rw [ordinary_whole_unit_motion S hS u hu]
  change (Q * ordinaryStrideShift CohField (N + 1) u.val * Q +
      Q * Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single u 1)) (N + 1) -
      Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single u 1)) (N + 1) * Q).submatrix
      (strideWindow hb) (strideWindow ha) = _
  apply ordinary_stride_project_driver Q u q ha hb hraw
  · intro k j hk
    apply hL k (strideWindow ha j) hk
    change a ≤ a + j.val
    omega
  · intro i k hk
    apply hR (strideWindow hb i) k _ hk
    change a + ell + i.val < a + ell + d
    exact Nat.add_lt_add_left i.isLt _
  · intro k hk
    apply hD k u hk
    omega

/-- Differentiate the intact paired whole on a genuine positive raw and
restrict the result to one physical rectangle. This is the comparison used
for both the positive stride and the zero-residual stride. -/
theorem ordinary_paired_whole_edge_of_projection {r s a d ell : ℕ}
    (F : SkewGluing.Profile r) (H : SkewGluing.Profile s)
    (hF : F.xi 0 = ((N + 1 : ℕ) : ℤ)) (hH : H.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hWhole : F.schur = H.schur) (u : Fin (N + 1)) (hu : 0 < u.val)
    (q : ℕ) (hraw : u.val = ell + q)
    (ha : a + d ≤ N + 1) (hb : a + ell + d ≤ N + 1) :
    let Hm := (wholePhysicalCoframeCap H hH).normalized
    let Hp := (wholePhysicalCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized
    let Fm := (wholePhysicalCoframeCap F hF).normalized
    let Fp := (wholePhysicalCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized
    let Cuts (Q : Mat) :=
      ordinarySeatCut Q a ∧ ordinarySeatCut Q (a + ell + d) ∧ ordinarySeatCut Q ell
    let edge (Q : Mat) :=
      pathEdge (ordinaryStrideShift CohField d q)
        (Shields.toeplitzLower (fun j => columnCoefficients (Q *ᵥ Pi.single u 1) (ell + j)) d)
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb))
    Cuts Hm → Cuts Hp → Cuts Fm → Cuts Fp →
    Matrix.trace (edge Hm) + Matrix.trace (edge Hp) =
      Matrix.trace (edge Fm) + Matrix.trace (edge Fp) := by
  intro Hm Hp Fm Fp Cuts edge cm cp fm fp
  have eM : (matrixDerivative (rawLetterDerivation u.val) Hm).submatrix
      (strideWindow hb) (strideWindow ha) = edge Hm :=
    ordinary_whole_edge_projection H hH u hu q hraw ha hb cm.1 cm.2.1 cm.2.2
  have eP : (matrixDerivative (rawLetterDerivation u.val) Hp).submatrix
      (strideWindow hb) (strideWindow ha) = edge Hp :=
    ordinary_whole_edge_projection H.rotate ((profile_rotate_top H).trans hH)
      u hu q hraw ha hb cp.1 cp.2.1 cp.2.2
  have fM : (matrixDerivative (rawLetterDerivation u.val) Fm).submatrix
      (strideWindow hb) (strideWindow ha) = edge Fm :=
    ordinary_whole_edge_projection F hF u hu q hraw ha hb fm.1 fm.2.1 fm.2.2
  have fP : (matrixDerivative (rawLetterDerivation u.val) Fp).submatrix
      (strideWindow hb) (strideWindow ha) = edge Fp :=
    ordinary_whole_edge_projection F.rotate ((profile_rotate_top F).trans hF)
      u hu q hraw ha hb fp.1 fp.2.1 fp.2.2
  have dSum :
      (matrixDerivative (rawLetterDerivation u.val) Hm).submatrix
        (strideWindow hb) (strideWindow ha) +
      (matrixDerivative (rawLetterDerivation u.val) Hp).submatrix
        (strideWindow hb) (strideWindow ha) =
      (matrixDerivative (rawLetterDerivation u.val) Fm).submatrix
        (strideWindow hb) (strideWindow ha) +
      (matrixDerivative (rawLetterDerivation u.val) Fp).submatrix
        (strideWindow hb) (strideWindow ha) := by
    apply Matrix.ext
    intro i j
    have he := congrArg (fun A : Mat =>
      rawLetterDerivation u.val (A (strideWindow hb i) (strideWindow ha j)))
      (whole_global_normalized_sum F H hF hH hWhole).symm
    simpa only [matrixDerivative, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply,
      map_add] using he
  rw [eM, eP, fM, fP] at dSum
  simpa only [Matrix.trace_add] using congrArg (Matrix.trace (n := Fin d)) dSum

/-- The unit-path derivative fields are filled by the four complete normalized
matrices themselves. Only the real driver cuts are an input to this adapter;
it never requests a replacement derivative for the isolated board. -/
theorem ordinary_unit_receipt_of_original_profiles {r s M : ℕ}
    (F : SkewGluing.Profile r) (H : SkewGluing.Profile s)
    (hF : F.xi 0 = ((N + 1 : ℕ) : ℤ)) (hH : H.xi 0 = ((N + 1 : ℕ) : ℤ))
    (P : OrdinaryUnitPath (N + 1) M CohField)
    (hm : P.Hm = (wholePhysicalCoframeCap H hH).normalized)
    (hp : P.Hp = (wholePhysicalCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized)
    (fm : P.Fm = (wholePhysicalCoframeCap F hF).normalized)
    (fp : P.Fp = (wholePhysicalCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized)
    (hcutm : ∀ t, 0 < (P.driver t).val → ordinarySeatCut P.Hm (P.driver t).val)
    (hcutp : ∀ t, 0 < (P.driver t).val → ordinarySeatCut P.Hp (P.driver t).val)
    (fcutm : ∀ t, 0 < (P.driver t).val → ordinarySeatCut P.Fm (P.driver t).val)
    (fcutp : ∀ t, 0 < (P.driver t).val → ordinarySeatCut P.Fp (P.driver t).val) :
    OrdinaryUnitDriverReceipt P (fun u => rawLetterDerivation u.val) where
  cutHm := hcutm
  cutHp := hcutp
  cutFm := fcutm
  cutFp := fcutp
  dHm t ht := by rw [hm]; exact ordinary_whole_unit_motion H hH (P.driver t) ht
  dHp t ht := by
    rw [hp]
    exact ordinary_whole_unit_motion H.rotate ((profile_rotate_top H).trans hH) (P.driver t) ht
  dFm t ht := by rw [fm]; exact ordinary_whole_unit_motion F hF (P.driver t) ht
  dFp t ht := by
    rw [fp]
    exact ordinary_whole_unit_motion F.rotate ((profile_rotate_top F).trans hF) (P.driver t) ht

end WholeAssembly

end SkewRestorationBash
