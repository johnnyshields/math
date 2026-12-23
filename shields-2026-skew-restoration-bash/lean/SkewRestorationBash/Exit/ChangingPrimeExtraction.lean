/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.WindowEntryForm
import SkewRestorationBash.Exit.PoleOfEntries
import SkewRestorationBash.Exit.CapGradientEmbedding
import SkewRestorationBash.Exit.BalancedLocalEnergy

/-!
# The changing prime of a nonzero offset-`B` window change

Let the adjacent private windows of a read have upper support at most `B`, with a nonzero entry on
the offset-`B` diagonal of some adjacent change, and let the stride-one coefficient at `B` be the
cap log-gradient of two caps whose log-gradient vanishes above `B`.  Then some connected prime of
span exactly `B` has a changing placed-prime indicator on the offset-`B` corners of the windows.

Proof.  Each offset-`B` entry of an adjacent change is a difference of numerators over the common
proper determinant, a product of connected Schur primes.  The numerators are homogeneous of weight
`properWeight - B`, below the weight of the determinant, and not all zero, so some entry has a pole
at a component prime.  The adjacent energy identity `∑ x² = cc ∑ x` holds in the original rational
field, and `cc` is the original log-gradient, regular at every component prime whose top raw is
not `B`; at such a prime every entry is regular.  So the pole is at a prime of top `B`, hence of
span `B`.  The monic-cleared entries there have residue the change of the placed-prime indicators;
a vanishing residue would make the entry regular.

The statement is unconditional given its hypotheses, which include `B > 0`: the offset-zero
diagonal carries the weight of the determinant itself, so the weight comparison does not apply
there, and that diagonal is not read here.

Sorry-free.
-/

open scoped Matrix
open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
  SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

-- TODO-COPIED: `shift_diagonal`, `shift_diagonal_zero` and `sum_trace` of `BalancedLocalEnergy.lean`,
-- where they are private.
private theorem shift_diagonal' {d : ℕ} (q : ℕ) (X : Matrix (Fin d) (Fin d) CohField) (i j : Fin d)
    (h : j.val = i.val + q) : (ordinaryStrideShift CohField d q * X) j j = X i j := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [ordinaryStrideShift, h]
  · intro k _ hk
    have hk' : j.val ≠ k.val + q := by
      intro h'
      apply hk
      exact Fin.ext (by omega)
    simp [ordinaryStrideShift, hk']
  · simp

private theorem shift_diagonal_zero' {d : ℕ} (q : ℕ) (X : Matrix (Fin d) (Fin d) CohField)
    (j : Fin d) (h : j.val < q) : (ordinaryStrideShift CohField d q * X) j j = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk' : j.val ≠ k.val + q := by omega
  simp [ordinaryStrideShift, hk']

private theorem sum_trace' {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) CohField) (q L : ℕ) :
    (∑ j : Fin L, Matrix.trace (ordinaryStrideShift CohField d q * (A (j.val + 1) - A j.val))) =
      Matrix.trace (ordinaryStrideShift CohField d q * (A L - A 0)) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => Matrix.trace (ordinaryStrideShift CohField d q * (A (j + 1) - A j)))]
  simpa only [mul_sub, Matrix.trace_sub] using
    Finset.sum_range_sub (fun j => Matrix.trace (ordinaryStrideShift CohField d q * A j)) L

/-- **The changing prime of a nonzero offset-`B` window change.** -/
theorem changing_prime_extraction {N M w' w B : ℕ} (R : NoTailRead N)
    (hR : IsConnectedSkew R.diagram) (a : ℕ → ℕ)
    (ha : ∀ j < M, a j + (w' + 1) ≤ N + 1) (ha0 : ∀ j < M, 0 < a j)
    (hc0 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j))
    (hc1 : ∀ j < M, HasPhysicalSquareCutBefore R.diagram (a j + (w' + 1)))
    (hB0 : 0 < B) (hBd : B < w' + 1) (hBw : B ≤ w) (cc : ℕ → ℕ → CohField)
    (obs : BalancedPrivateTraces (fun j => noTailWindow R (a j) (w' + 1)) cc M w)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut B
      (noTailWindow R (a (j + 1)) (w' + 1) - noTailWindow R (a j) (w' + 1)))
    (Ca Cb : OrdinaryGapBoard (rawBeforePole w))
    (hcc : cc 1 B = capLogGradient Ca Cb ⟨B, by omega⟩)
    (hAbove : ∀ q (hq : q < w + 1), B < q → capLogGradient Ca Cb ⟨q, hq⟩ = 0)
    (hnz : ∃ j, j + 1 < M ∧ ∃ i k : Fin (w' + 1), k.val = i.val + B ∧
      (noTailWindow R (a (j + 1)) (w' + 1) - noTailWindow R (a j) (w' + 1)) i k ≠ 0) :
    ∃ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (_ : SelectedCoordinate P hP), CornerGluing.span P = B ∧
      ∃ (j : Fin (M - 1)) (k : Fin (w' + 1)),
        windowBit R (CornerGluing.cellSchur P hP.1) (a j.val) (CornerGluing.span P) k.val ≠
          windowBit R (CornerGluing.cellSchur P hP.1) (a (j.val + 1)) (CornerGluing.span P)
            k.val := by
  classical
  set T := ordinaryStrideShift CohField (w' + 1) B with hT
  let A : ℕ → Matrix (Fin (w' + 1)) (Fin (w' + 1)) CohField :=
    fun j => noTailWindow R (a j) (w' + 1)
  let det := (properJT R).det
  -- every diagonal entry of the energy is a numerator over the common determinant
  have hent : ∀ (j : Fin (M - 1)) (i : Fin (w' + 1)), ∃ Num : Lambda,
      (T * (A (j.val + 1) - A j.val)) i i =
        positiveRawEmbedding (originalMap Num / originalMap det) ∧
      (∀ d : ℕ, (d : ℤ) = properWeight R - B → IsWeightedHomogeneous rawWeight Num d) ∧
      (properWeight R - B < 0 → Num = 0) := by
    intro j i
    have hj : j.val + 1 < M := by have := j.isLt; omega
    by_cases hi : B ≤ i.val
    · have hisz : i.val - B < w' + 1 := by omega
      obtain ⟨Num, h1, h2, h3⟩ := window_entry_form R (ha j.val (by omega)) (ha (j.val + 1) hj)
        (hc0 j.val (by omega)) (hc1 j.val (by omega)) (hc0 _ hj) (hc1 _ hj) (hUpper j.val hj)
        ⟨i.val - B, hisz⟩ i (by simp only; omega)
      refine ⟨Num, ?_, h2, h3⟩
      rw [shift_diagonal' B _ ⟨i.val - B, hisz⟩ i (by simp only; omega)]
      exact h1
    · refine ⟨0, ?_, fun d _ => isWeightedHomogeneous_zero _ _ _, fun _ => rfl⟩
      rw [shift_diagonal_zero' B _ i (by omega)]
      simp
  choose Xn hXe hXh hXneg using hent
  let K := (Ca.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w)).toBias.coherentDet
  let L := (Cb.mapBy (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
    (one_tail_raw_before_pole_map w)).toBias.coherentDet
  let x : Fin (M - 1) × Fin (w' + 1) → actualField :=
    fun q => originalMap (Xn q.1 q.2) / originalMap det
  let cc₀ : actualField := logGradient₀ (capRational K) (capRational L) ⟨B, hB0⟩
  have hcc₀ : positiveRawEmbedding cc₀ = cc 1 B := by
    rw [hcc]
    exact positive_logGradient₀ K L ⟨B, by omega⟩ ⟨B, hB0⟩ rfl
  have hid : ∑ q : Fin (M - 1) × Fin (w' + 1), x q ^ 2 = cc₀ * ∑ q, x q := by
    have hE := ordinary_balanced_adjacent_private_energy (d := w' + 1) A cc obs B hBd hUpper
    have htr : Matrix.trace (T * (A (M - 1) - A 0)) =
        ∑ j : Fin (M - 1), ∑ i : Fin (w' + 1), (T * (A (j.val + 1) - A j.val)) i i := by
      rw [← sum_trace' A B (M - 1)]
      simp only [Matrix.trace, Matrix.diag_apply]
      rfl
    rw [htr] at hE
    apply positiveRawEmbedding.injective
    have hq : ∀ q : Fin (M - 1) × Fin (w' + 1), positiveRawEmbedding (x q) =
        (T * (A (q.1.val + 1) - A q.1.val)) q.2 q.2 := fun q => (hXe q.1 q.2).symm
    simp only [map_sum, map_pow, map_mul, hcc₀, hq, Fintype.sum_prod_type]
    exact hE
  obtain ⟨comps, p, hdetp, hprime, hsel, hdet0⟩ := properDet_factor R
  -- a nonzero numerator
  obtain ⟨j₀, hj₀, i₀, k₀, hk₀, hne⟩ := hnz
  have hj₀' : j₀ < M - 1 := by omega
  have hX0 : ∃ q ∈ (Finset.univ : Finset (Fin (M - 1) × Fin (w' + 1))), Xn q.1 q.2 ≠ 0 := by
    refine ⟨(⟨j₀, hj₀'⟩, k₀), Finset.mem_univ _, fun h0 => hne ?_⟩
    have h := hXe ⟨j₀, hj₀'⟩ k₀
    rw [h0, map_zero, zero_div, map_zero, shift_diagonal' B _ i₀ k₀ hk₀] at h
    exact h
  -- the weights
  have hpw : 0 ≤ properWeight R := by
    by_contra hneg
    push Not at hneg
    exact hdet0 (det_hh_zero (wholeProperRowFlags (cellProfile R.diagram).2)
      (wholeProperColFlags (cellProfile R.diagram).2) hneg)
  have hBpw : (B : ℤ) ≤ properWeight R := by
    by_contra hlt
    push Not at hlt
    obtain ⟨q, -, hq0⟩ := hX0
    exact hq0 (hXneg q.1 q.2 (by omega))
  have hn : (((properWeight R - B).toNat : ℕ) : ℤ) = properWeight R - B :=
    Int.toNat_of_nonneg (by omega)
  have hm : (((properWeight R).toNat : ℕ) : ℤ) = properWeight R := Int.toNat_of_nonneg hpw
  have hnm : (properWeight R - B).toNat < (properWeight R).toNat := by omega
  have hdetW : IsWeightedHomogeneous rawWeight det (properWeight R).toNat :=
    det_hh_weighted (wholeProperRowFlags (cellProfile R.diagram).2)
      (wholeProperColFlags (cellProfile R.diagram).2) _ hm
  have hX : ∀ q ∈ (Finset.univ : Finset (Fin (M - 1) × Fin (w' + 1))),
      IsWeightedHomogeneous rawWeight (Xn q.1 q.2) (properWeight R - B).toNat :=
    fun q _ => hXh q.1 q.2 _ hn
  obtain ⟨C, hC, D, hD, c, hcD, q, hq, hirr⟩ := pole_of_entries Finset.univ
    (fun q : Fin (M - 1) × Fin (w' + 1) => Xn q.1 q.2) det hdetW hX hnm comps p hprime hdetp hsel
    hX0
  -- the pole is at a prime of top `B`
  have hKne : capRational K ≠ 0 := capRational_ne_zero (cap_fixUnit_ne_zero Ca)
  have hLne : capRational L ≠ 0 := capRational_ne_zero (cap_fixUnit_ne_zero Cb)
  have hAbove' : ∀ t : ℕ+, (⟨B, hB0⟩ : ℕ+) < t →
      logGradient₀ (capRational K) (capRational L) t = 0 := by
    intro t ht
    have htB : B < t.val := ht
    by_cases htw : t.val < w + 1
    · apply positiveRawEmbedding.injective
      rw [positive_logGradient₀ K L ⟨t.val, htw⟩ t rfl, map_zero]
      exact hAbove t.val htw htB
    · unfold logGradient₀
      rw [pderiv_capRational_of_gt K t (by omega), pderiv_capRational_of_gt L t (by omega)]
      simp
  have htop : c.top = ⟨B, hB0⟩ := by
    by_contra hne
    exact hirr (regular_of_square_identity c Finset.univ x cc₀
      (logGradient_regular c hKne hLne ⟨B, hB0⟩ hne hAbove') hid q hq)
  have hspan : CornerGluing.span D = B := by
    have h := c.span_eq
    rw [htop] at h
    exact h.symm
  refine ⟨D, hD, c, hspan, ?_⟩
  rw [hspan]
  by_contra hno
  push Not at hno
  obtain ⟨j, k⟩ := q
  apply hirr
  by_cases hk : B ≤ k.val
  · have hk' : k.val - B < w' + 1 := by omega
    have hj : j.val + 1 < M := by have := j.isLt; omega
    have hjM : j.val < M := by omega
    obtain ⟨z, hz1, hz2⟩ := window_diag_residue c R hR (w := w') (a := a j.val)
      (b := a (j.val + 1)) (ha j.val hjM) (ha (j.val + 1) hj) (ha0 j.val hjM) (ha0 _ hj)
      (hc0 j.val hjM) (hc1 j.val hjM) (hc0 _ hj) (hc1 _ hj)
      (by rw [hspan]; exact hUpper j.val hj) ⟨k.val - B, hk'⟩ k (by rw [hspan]; simp only; omega)
    have hxk : positiveRawEmbedding (x (j, k)) =
        (noTailWindow R (a (j.val + 1)) (w' + 1) - noTailWindow R (a j.val) (w' + 1))
          ⟨k.val - B, hk'⟩ k :=
      (hXe j k).symm.trans (shift_diagonal' B _ ⟨k.val - B, hk'⟩ k (by simp only; omega))
    refine regular_of_residue_zero c (x (j, k)) z ?_ ?_
    · apply positiveRawEmbedding.injective
      rw [map_mul, hxk]
      exact hz1
    · rw [hz2]
      have e1 : windowBit R (CornerGluing.cellSchur D hD.1) (a j.val) B k.val =
          placedBit R (strideWindow (ha j.val hjM) ⟨k.val - B, hk'⟩)
            (strideWindow (ha j.val hjM) k) (CornerGluing.cellSchur D hD.1) := by
        unfold windowBit
        have hh : B ≤ k.val ∧ a j.val + k.val < N + 1 := ⟨hk, by
          have := ha j.val hjM; omega⟩
        simp only [hh, and_self, ↓reduceDIte]
        rfl
      have e2 : windowBit R (CornerGluing.cellSchur D hD.1) (a (j.val + 1)) B k.val =
          placedBit R (strideWindow (ha (j.val + 1) hj) ⟨k.val - B, hk'⟩)
            (strideWindow (ha (j.val + 1) hj) k) (CornerGluing.cellSchur D hD.1) := by
        unfold windowBit
        have hh : B ≤ k.val ∧ a (j.val + 1) + k.val < N + 1 := ⟨hk, by
          have := ha (j.val + 1) hj; omega⟩
        simp only [hh, and_self, ↓reduceDIte]
        rfl
      have heq := hno j k
      rw [e1, e2] at heq
      rw [heq]
      simp
  · have hx0 : x (j, k) = 0 := by
      apply positiveRawEmbedding.injective
      rw [map_zero, ← hXe j k]
      exact shift_diagonal_zero' B _ k (by omega)
    exact ⟨0, by rw [map_zero]; exact hx0.symm⟩

end SkewRestorationBash
