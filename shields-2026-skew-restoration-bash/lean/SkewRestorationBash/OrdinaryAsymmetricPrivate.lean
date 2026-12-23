/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAsymmetricChart
import SkewRestorationBash.OrdinaryBalancedSource
import SkewRestorationBash.PhysicalField

/-!
# Private energy at an asymmetric stride

The actual comparison uses the two independently projected derivative tests in
`rs:path-polarization`. The nonwrapped adjacent and endpoint paths eliminate
all offsets at or above the marked width. One asymmetric stride then gives a
closed path representing every adjacent upper entry, including the diagonal.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

variable {d : ℕ}

local notation "PMat" => Matrix (Fin d) (Fin d) CohField
local notation:max "T" q:max => ordinaryStrideShift CohField d q

private def UpperCut (q : ℕ) (X : PMat) : Prop :=
  ∀ i j, i.val + q < j.val → X i j = 0

private theorem private_shift_entry (q : ℕ) (X : PMat) (i j : Fin d) (h : q ≤ i.val) :
    (T q * X) i j = X ⟨i.val - q, by have := i.isLt; omega⟩ j := by
  classical
  let k : Fin d := ⟨i.val - q, by have := i.isLt; omega⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · have hk : i.val = k.val + q := by change i.val = i.val - q + q; omega
    simp [ordinaryStrideShift, hk]
  · intro a _ ha
    have hn : i.val ≠ a.val + q := by
      intro he
      apply ha
      apply Fin.ext
      change a.val = i.val - q
      omega
    simp [ordinaryStrideShift, hn]
  · simp

private theorem private_shift_entry_of_lt (q : ℕ) (X : PMat) (i j : Fin d) (h : i.val < q) :
    (T q * X) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hn : i.val ≠ k.val + q := by omega
  simp [ordinaryStrideShift, hn]

private theorem private_shift_lower {q : ℕ} {X : PMat} (h : UpperCut q X) :
    ∀ i j, i < j → (T q * X) i j = 0 := by
  intro i j hij
  have hij' := Fin.lt_def.mp hij
  by_cases hi : q ≤ i.val
  · rw [private_shift_entry q X i j hi]
    exact h _ _ (by change i.val - q + q < j.val; omega)
  · exact private_shift_entry_of_lt q X i j (Nat.lt_of_not_ge hi)

private theorem private_shift_strict_lower {v q : ℕ} {X : PMat}
    (h : UpperCut v X) (hvq : v < q) : ∀ i j, i ≤ j → (T q * X) i j = 0 := by
  intro i j hij
  have hij' := Fin.le_def.mp hij
  by_cases hi : q ≤ i.val
  · rw [private_shift_entry q X i j hi]
    exact h _ _ (by change i.val - q + v < j.val; omega)
  · exact private_shift_entry_of_lt q X i j (Nat.lt_of_not_ge hi)

private theorem private_entry_of_shift_diagonal {q : ℕ} (X : PMat) (i j : Fin d)
    (hij : j.val = i.val + q) (hz : (T q * X) j j = 0) : X i j = 0 := by
  have hq : q ≤ j.val := by omega
  rw [private_shift_entry q X j j hq] at hz
  have he : (⟨j.val - q, by have := j.isLt; omega⟩ : Fin d) = i :=
    Fin.ext (by change j.val - q = i.val; omega)
  simpa only [he] using hz

private theorem private_squares_zero {ι : Type*} [Fintype ι]
    (x : ι → CohField) (hx : ∑ i, (x i) ^ 2 = 0) (i : ι) : x i = 0 := by
  classical
  let : IsFormallyReal CohField := coh_field_isFormallyReal
  have h : ∑ j, x j * x j = 0 := by simpa only [pow_two] using hx
  rw [← Finset.add_sum_erase Finset.univ (fun j => x j * x j) (Finset.mem_univ i)] at h
  exact mul_self_eq_zero.mp <| IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self (x i))
    (IsSumSq.sum_mul_self (Finset.univ.erase i) x) h

private theorem private_greatest_offset {J : Type*} (X : J → PMat) (a : J) (i j : Fin d)
    (hij : i.val ≤ j.val) (hne : X a i j ≠ 0) :
    ∃ v < d, (∀ b, UpperCut v (X b)) ∧ j.val - i.val ≤ v ∧
      ∃ b r s, s.val = r.val + v ∧ X b r s ≠ 0 := by
  classical
  let P (q : ℕ) := ∃ (b : J) (r s : Fin d), s.val = r.val + q ∧ X b r s ≠ 0
  have hj := j.isLt
  have hu : P (j.val - i.val) := ⟨a, i, j, by omega, hne⟩
  let v := Nat.findGreatest P d
  have hv : P v := Nat.findGreatest_spec (P := P) (by omega) hu
  have huv : j.val - i.val ≤ v := Nat.le_findGreatest (P := P) (by omega) hu
  have hlt : v < d := by
    obtain ⟨_, r, s, hrs, _⟩ := hv
    have := s.isLt
    omega
  refine ⟨v, hlt, ?_, huv, hv⟩
  intro b r s hrs
  by_contra hs
  have hs' := s.isLt
  have hP : P (s.val - r.val) := ⟨b, r, s, by omega, hs⟩
  have hle : s.val - r.val ≤ v := Nat.le_findGreatest (P := P) (by omega) hP
  omega

private theorem private_sum_trace (A : ℕ → PMat) (q L : ℕ) :
    (∑ j : Fin L, Matrix.trace (T q * (A (j.val + 1) - A j.val))) =
      Matrix.trace (T q * (A L - A 0)) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => Matrix.trace (T q * (A (j + 1) - A j)))]
  simpa only [mul_sub, Matrix.trace_sub] using
    Finset.sum_range_sub (fun j => Matrix.trace (T q * A j)) L

private theorem private_trace_of_closed {A B : PMat} {q : ℕ}
    (h : ∀ i j : Fin d, i.val ≤ j.val → B i j = A i j) :
    Matrix.trace (T q * (B - A)) = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply]
  by_cases hi : q ≤ i.val
  · rw [private_shift_entry q _ i i hi, Matrix.sub_apply, h _ _ (Nat.sub_le _ _), sub_self]
  · exact private_shift_entry_of_lt q _ i i (Nat.lt_of_not_ge hi)

/-- The pointwise square observation comes from the two separate traced tests,
with actual connection matrices. Its scalar reduction uses only the lower
support of the shifted increment, not any stationarity of the endpoints. -/
theorem ordinary_private_square_from_crossed_observations
    (q : ℕ) (Wm Wp Am Ap Bm Bp : PMat) (source c : CohField)
    (hWm : Commute (T q) Wm) (hWp : Commute (T q) Wp)
    (hNode : Bm + Bp = Am + Ap)
    (hEdge : crossedEdgeTrace (T q) (T q) Wm Wm Am Bm +
      crossedEdgeTrace (T q) (T q) Wp Wp Ap Bp = source)
    (hSelf : crossedSelfTrace (T q) (T q) Am Bm +
      crossedSelfTrace (T q) (T q) Ap Bp = source)
    (hW : ∀ i j, i < j → (Wm - Wp) i j = 0) (hDiag : ∀ i, (Wm - Wp) i i = c)
    (hX : ∀ i j : Fin d, i.val + q < j.val → (Bm - Am) i j = 0) :
    (∑ i, ((T q * (Bm - Am)) i i) ^ 2) = c * Matrix.trace (T q * (Bm - Am)) := by
  let X := Bm - Am
  let W := Wm - Wp
  have hL : ∀ i j, i < j → (T q * X) i j = 0 := private_shift_lower hX
  have h := paired_crossed_polarization (T q) (T q) Wm Wp Wm Wp Am Ap Bm Bp source
    hWm hWp hWm hWp hNode hEdge hSelf
  change 2 * tracePair (T q) (T q) X X = Matrix.trace (T q * X * W) +
    Matrix.trace (T q * X * W) at h
  change _ = c * Matrix.trace (T q * X)
  rw [← tracePair_self_eq_sum_squares (T q) X hL]
  rw [trace_mul_lower _ W hL hW] at h
  have ht : (∑ i, (T q * X) i i * W i i) = c * Matrix.trace (T q * X) := by
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hWi : W i i = c := hDiag i
    rw [hWi, Matrix.diag_apply, mul_comm]
  rw [ht] at h
  have hz : (2 : CohField) * (tracePair (T q) (T q) X X - c * Matrix.trace (T q * X)) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by norm_num))

/-- At a genuine asymmetric stride the crossed projection kills the greatest
remaining shifted trace. The full-width connection is retained even when its
private shift is zero because the private interval is shorter. -/
theorem ordinary_private_crossed_trace_of_observations {v w : ℕ} (hvw : v < w)
    (Wm Wp Vm Vp Am Ap Bm Bp : PMat) (source c : CohField)
    (hSWm : Commute (T v) Wm) (hSWp : Commute (T v) Wp)
    (hTVm : Commute (T w) Vm) (hTVp : Commute (T w) Vp)
    (hNode : Bm + Bp = Am + Ap)
    (hEdge : crossedEdgeTrace (T v) (T w) Wm Vm Am Bm +
      crossedEdgeTrace (T v) (T w) Wp Vp Ap Bp = source)
    (hSelf : crossedSelfTrace (T v) (T w) Am Bm +
      crossedSelfTrace (T v) (T w) Ap Bp = source)
    (hW : ∀ i j, i < j → (Wm - Wp) i j = 0)
    (hV : ∀ i j, i < j → (Vm - Vp) i j = 0)
    (hDiag : ∀ i, (Wm - Wp) i i = c)
    (hX : ∀ i j : Fin d, i.val + v < j.val → (Bm - Am) i j = 0) :
    c * Matrix.trace (T v * (Bm - Am)) = 0 :=
  crossed_trace_zero_of_support (T v) (T w) (Bm - Am) (Wm - Wp) (Vm - Vp) c
    (private_shift_lower hX) (private_shift_strict_lower hX hvw) hW hV hDiag
    (paired_crossed_polarization (T v) (T w) Wm Wp Vm Vp Am Ap Bm Bp source
      hSWm hSWp hTVm hTVp hNode hEdge hSelf)

/-- Close the nonwrapped private path in `rs:asymmetric-two-tail`. The square
and crossed inputs retain their physical origins, including the endpoint edge
and the zero residual shift. This argument needs only one available asymmetric
stride; it does not impose a width bound on the private interval or a cap/head
allocation on the mate. -/
theorem ordinary_asymmetric_private_upper_stationary {M w t : ℕ}
    (A : ℕ → PMat) (c : ℕ → ℕ → CohField) (ht : 0 < t) (htM : t < M) (hw : 0 < w)
    (hOutside : ∀ q, w < q → c 1 q = 0)
    (hTurn : c (M - 1) w = -c 1 w) (hAsym : c t w ≠ 0)
    (hSquare : ∀ j s q, 0 < s → j + s < M → q < d →
      (∀ i k : Fin d, i.val + q < k.val → (A (j + s) - A j) i k = 0) →
      (∑ i, ((T q * (A (j + s) - A j)) i i) ^ 2) =
        c s q * Matrix.trace (T q * (A (j + s) - A j)))
    (hCross : ∀ j v, j + t < M → v < d → v < w →
      (∀ i k : Fin d, i.val + v < k.val → (A (j + t) - A j) i k = 0) →
      c t w * Matrix.trace (T v * (A (j + t) - A j)) = 0) :
    ∀ j < M, ∀ i k : Fin d, i ≤ k → A j i k = A 0 i k := by
  let L := M - 1
  have hL : 0 < L := by dsimp [L]; omega
  have hLM : L < M := by dsimp [L]; omega
  have hsum (q : ℕ) (n : ℕ) (hn : n < M) (hq : q < d)
      (hB : ∀ j, j + 1 < M → UpperCut q (A (j + 1) - A j)) :
      (∑ j : Fin n, ∑ i, ((T q * (A (j.val + 1) - A j.val)) i i) ^ 2) =
        c 1 q * Matrix.trace (T q * (A n - A 0)) := by
    rw [← private_sum_trace A q n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    exact hSquare j.val 1 q (by decide) (by omega) hq (hB j.val (by omega))
  have hpath (q : ℕ) (hB : ∀ j, j + 1 < M → UpperCut q (A (j + 1) - A j)) :
      ∀ j < M, UpperCut q (A j - A 0) := by
    intro j
    induction j with
    | zero => simp [UpperCut]
    | succ j ih =>
      intro hj i k hik
      have h1 := sub_eq_zero.mp (hB j (by omega) i k hik)
      have h0 := sub_eq_zero.mp (ih (by omega) i k hik)
      exact sub_eq_zero.mpr (h1.trans h0)
  have hhigh : ∀ j, j + 1 < M → ∀ i k : Fin d, i.val + w ≤ k.val →
      (A (j + 1) - A j) i k = 0 := by
    intro j hj i k hik
    by_contra hne
    let X (a : Fin L) := A (a.val + 1) - A a.val
    let j' : Fin L := ⟨j, by dsimp [L]; omega⟩
    obtain ⟨v, hvd, hB, hle, a, r, s, hrs, hs⟩ :=
      private_greatest_offset X j' i k (by omega) hne
    have hwv : w ≤ v := by omega
    have hB' (l : ℕ) (hl : l + 1 < M) : UpperCut v (A (l + 1) - A l) :=
      hB ⟨l, by dsimp [L]; omega⟩
    have ha : a.val + 1 < M := by have := a.isLt; dsimp [L] at this; omega
    rcases lt_or_eq_of_le hwv with hwv | heq
    · have he := hSquare a.val 1 v (by decide) ha hvd (hB a)
      rw [hOutside v hwv, zero_mul] at he
      exact hs (private_entry_of_shift_diagonal _ r s hrs (private_squares_zero _ he s))
    · subst v
      have he := hSquare 0 L w hL (by omega) hvd (by
        rw [zero_add]
        exact hpath w hB' L hLM)
      rw [zero_add, show c L w = -c 1 w from hTurn] at he
      let z : (Fin L × Fin d) ⊕ Fin d → CohField := Sum.elim
        (fun b => (T w * X b.1) b.2 b.2) (fun k => (T w * (A L - A 0)) k k)
      have hz : ∑ b, (z b) ^ 2 = 0 := by
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        change (∑ j : Fin L, ∑ k, ((T w * (A (j.val + 1) - A j.val)) k k) ^ 2) +
          (∑ k, ((T w * (A L - A 0)) k k) ^ 2) = 0
        rw [hsum w L hLM hvd hB', he, neg_mul, add_neg_cancel]
      exact hs (private_entry_of_shift_diagonal _ r s hrs
        (private_squares_zero z hz (Sum.inl (a, s))))
  have htw : ∀ j, j + t < M → ∀ i k : Fin d, i.val + w ≤ k.val →
      A (j + t) i k = A j i k := by
    intro j hj i k hik
    have hp : ∀ l < M, A l i k = A 0 i k := by
      intro l
      induction l with
      | zero => exact fun _ => rfl
      | succ l ih =>
        intro hl
        exact (sub_eq_zero.mp (hhigh l hl i k hik)).trans (ih (by omega))
    exact (hp _ hj).trans (hp _ (by omega)).symm
  have hstride : ∀ j, j + t < M → ∀ i k : Fin d, i.val ≤ k.val →
      A (j + t) i k = A j i k := by
    intro j hj i k hik
    by_contra hn
    let X (_ : Unit) := A (j + t) - A j
    obtain ⟨v, hvd, hB, _, a, r, s, hrs, hs⟩ :=
      private_greatest_offset X () i k hik (fun h => hn (sub_eq_zero.mp h))
    have hvw : v < w := by
      by_contra! hwv
      exact hs (sub_eq_zero.mpr (htw j hj r s (by omega)))
    have htrace : Matrix.trace (T v * (A (j + t) - A j)) = 0 :=
      (mul_eq_zero.mp (hCross j v hj hvd hvw (hB a))).resolve_left hAsym
    have he := hSquare j t v ht hj hvd (hB a)
    rw [htrace, mul_zero] at he
    exact hs (private_entry_of_shift_diagonal _ r s hrs (private_squares_zero _ he s))
  have hadj : ∀ j, j + 1 < M → ∀ i k : Fin d, i.val ≤ k.val →
      (A (j + 1) - A j) i k = 0 := by
    intro j hj i k hik
    by_contra hne
    let X (a : Fin L) := A (a.val + 1) - A a.val
    let j' : Fin L := ⟨j, by dsimp [L]; omega⟩
    obtain ⟨v, hvd, hB, _, a, r, s, hrs, hs⟩ :=
      private_greatest_offset X j' i k hik hne
    have hclosed : Matrix.trace (T v * (A t - A 0)) = 0 := by
      apply private_trace_of_closed
      intro i k hik
      simpa only [zero_add] using hstride 0 (by omega) i k hik
    have hB' (l : ℕ) (hl : l + 1 < M) : UpperCut v (A (l + 1) - A l) :=
      hB ⟨l, by dsimp [L]; omega⟩
    have he := hsum v t htM hvd hB'
    rw [hclosed, mul_zero] at he
    let z : Fin t × Fin d → CohField := fun b =>
      (T v * (A (b.1.val + 1) - A b.1.val)) b.2 b.2
    have hz : ∑ b, (z b) ^ 2 = 0 := by rw [Fintype.sum_prod_type]; exact he
    have hbase (l : ℕ) (hl : l < t) : (A (l + 1) - A l) r s = 0 :=
      private_entry_of_shift_diagonal _ r s hrs (private_squares_zero z hz (⟨l, hl⟩, s))
    have hcl (l : ℕ) : l + 1 < M → (A (l + 1) - A l) r s = 0 := by
      induction l using Nat.strong_induction_on with
      | h l ih =>
        intro hl
        by_cases hlt : l < t
        · exact hbase l hlt
        · have h₀ := hstride (l - t) (by omega) r s (by omega)
          have h₁ := hstride (l - t + 1) (by omega) r s (by omega)
          rw [show l - t + t = l by omega] at h₀
          rw [show l - t + 1 + t = l + 1 by omega] at h₁
          rw [Matrix.sub_apply, h₀, h₁]
          exact ih (l - t) (by omega) (by omega)
    exact hs (hcl a.val (by have := a.isLt; dsimp [L] at this; omega))
  intro j
  induction j with
  | zero => exact fun _ _ _ _ => rfl
  | succ j ih =>
    intro hj i k hik
    exact (sub_eq_zero.mp (hadj j hj i k (Fin.le_def.mp hik))).trans (ih (by omega) i k hik)

/-- At an original asymmetric full-width driver, the exact two moving
connection constants are the two native corner values in either order.
In particular their difference is nonzero for both a split and a spanning
native zero board. -/
theorem ordinary_asymmetric_driver_contrast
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
      Sp.normalizedHead ordinaryPhysicalBiasEval)
    (u : Fin N) (hu : u.val = ell + w) :
    columnCoefficients (Hm *ᵥ Pi.single u 1) ell -
      columnCoefficients (Hp *ᵥ Pi.single u 1) ell ≠ 0 := by
  have ht := ordinary_asymmetric_original_full_width_transfer hw Hm Hp Fm Fp h
    Sm Sp Lm Lp nativeM nativeP hAsym hWhole hHm hHp hFm hFp
  rw [ordinary_stride_constant_of_marked_head Hm u (Fin.last w) h hu
      Lm ordinaryPhysicalBiasEval hHm,
    ordinary_stride_constant_of_marked_head Hp u (Fin.last w) h hu
      Lp ordinaryPhysicalBiasEval hHp]
  exact sub_ne_zero.mpr ht.2

/-- Outside the marked block the original driver coefficient is zero by
the actual square cut ending that block, regardless of the private width. -/
theorem ordinary_private_connection_beyond_mark
    {N ell w q : ℕ} (Q : Matrix (Fin N) (Fin N) CohField)
    (hcut : ordinarySeatCut Q (ell + (w + 1)))
    (u : Fin N) (hu : u.val = ell + q) (hwq : w < q) :
    columnCoefficients (Q *ᵥ Pi.single u 1) ell = 0 := by
  have hN : ell < N := by have := u.isLt; omega
  rw [ordinary_stride_driver_constant Q u hN]
  exact hcut ⟨ell, hN⟩ u (by change ell < ell + (w + 1); omega) (by omega)

end SkewRestorationBash
