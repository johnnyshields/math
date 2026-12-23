/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativePrefixPowerCuts

/-!
# Native prefix powers of weak caps (`a26prefix:native-power`)

Weak caps `B_i` with positive weights `λ_i` and a reference cap `B_0` supported below `m = l + 1`
with `∏ g_i^{λ_i} = g_0^Λ` modulo `z^m` have square cuts before `m`, literal flag lists below `m`
equal to those of `B_0`, and coframes equal to `g_0` modulo `z^m`.
-/

open scoped BigOperators Matrix Polynomial

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity (IsNorm)
open SkewCoframeRigidity.CapRecognition (WeakCap)
open SkewCoframeRigidity.Coframe
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters physicalCoframe
  physicalEmbed physicalCoframe_map)

noncomputable section

local notation "K" => PhysicalCoframeField

section Bounded

variable {r : ℕ}

theorem bounded_beta_connected (B : WeakCap r) (N : ℕ) (hN : 0 < N)
    (hB : ∀ i, B.X i < (N : ℤ)) : (boundedWeakCapBeta B N hN hB).Connected := by
  refine ⟨Nat.succ_pos r, fun i hi => ?_⟩
  cases i using Fin.lastCases with
  | last =>
    have hi' : r + 1 < r + 1 := hi
    omega
  | cast i =>
    have h1 : (boundedWeakCapBeta B N hN hB).row i.succ = B.X i := rfl
    have h2 : (boundedWeakCapBeta B N hN hB).col i.castSucc = B.Y i := B.cols_castSucc i
    change (boundedWeakCapBeta B N hN hB).col i.castSucc ≤
      (boundedWeakCapBeta B N hN hB).row i.succ
    rw [h1, h2]
    exact B.Y_le i

theorem bounded_beta_norm (B : WeakCap r) (N : ℕ) (hN : 0 < N)
    (hB : ∀ i, B.X i < (N : ℤ)) : IsNorm (boundedWeakCapBeta B N hN hB) :=
  B.cols_last

theorem bounded_beta_rowPos (B : WeakCap r) (N : ℕ) (hN : 0 < N)
    (hB : ∀ i, B.X i < (N : ℤ)) :
    rowPos (boundedWeakCapBeta B N hN hB) = fun i => (B.X i).toNat := by
  funext i
  have h1 : (boundedWeakCapBeta B N hN hB).row i.succ = B.X i := rfl
  have h2 : (boundedWeakCapBeta B N hN hB).col (Fin.last r) = 0 := B.cols_last
  simp only [rowPos, h1, h2, sub_zero]

theorem bounded_beta_colPos (B : WeakCap r) (N : ℕ) (hN : 0 < N)
    (hB : ∀ i, B.X i < (N : ℤ)) :
    colPos (boundedWeakCapBeta B N hN hB) = fun i => (B.Y i).toNat := by
  funext i
  have h2 : (boundedWeakCapBeta B N hN hB).col (Fin.last r) = 0 := B.cols_last
  have h3 : (boundedWeakCapBeta B N hN hB).col i.castSucc = B.Y i := B.cols_castSucc i
  simp only [colPos, h3, h2, sub_zero]

theorem bounded_beta_coframe (B : WeakCap r) (N : ℕ) (hN : 0 < N)
    (hB : ∀ i, B.X i < (N : ℤ)) :
    physicalCoframe (boundedWeakCapBeta B N hN hB) = weakCapPhysicalCoframe B := by
  let D := boundedWeakCapBeta B N hN hB
  have hA : properMatrixOf physicalCoframeLetters D =
      (fun i j => letterOf physicalCoframeLetters (B.X i - B.Y j) : Matrix (Fin r) (Fin r) K) := by
    ext i j
    have h1 : D.row i.succ = B.X i := rfl
    have h3 : D.col j.castSucc = B.Y j := B.cols_castSucc j
    simp only [properMatrixOf, Matrix.of_apply, h1, h3]
  have hb : topVecOf physicalCoframeLetters D =
      fun i => letterOf physicalCoframeLetters (B.X i) := by
    funext i
    have h1 : D.row i.succ = B.X i := rfl
    have h2 : D.col (Fin.last r) = 0 := B.cols_last
    simp only [topVecOf, h1, h2, sub_zero]
  change physicalCoframe D = weakCapPhysicalCoframe B
  unfold physicalCoframe coframeOf coframeVecOf weakCapPhysicalCoframe
  rw [hA, hb]
  simp only [D, bounded_beta_colPos]

end Bounded

section Coefficients

variable {n : ℕ} {ι : Type*}

theorem coframeCoefficients_one (k : Fin (n + 1)) :
    coframeCoefficients (1 : (Matrix (Fin (n + 1)) (Fin (n + 1)) CohField)ˣ) k =
      (1 : Polynomial CohField).coeff k.val := by
  unfold coframeCoefficients
  rw [Units.val_one, Matrix.one_mulVec, Polynomial.coeff_one, Pi.single_apply]
  by_cases hk : k = 0
  · subst hk; simp
  · have hk' : k.val ≠ 0 := fun h => hk (Fin.ext (by simpa using h))
    simp [hk, hk']

/-- The retained coefficients of a power of a cap's multiplier are those of the power of any
polynomial with the same retained coefficients. -/
theorem coframe_power_coeff (C : PhysicalCoframeCap n) (Q : Polynomial CohField)
    (hC : ∀ k : Fin (n + 1), coframeCoefficients C.gauge k = Q.coeff k.val) (w : ℕ) :
    ∀ k : Fin (n + 1), coframeCoefficients (C.gauge ^ w) k = (Q ^ w).coeff k.val := by
  induction w with
  | zero =>
    intro k
    rw [pow_zero, pow_zero]
    exact coframeCoefficients_one k
  | succ w ih =>
    intro k
    rw [coframe_power_coefficients_succ, pow_succ]
    have e : truncatedMul (coframeCoefficients (C.gauge ^ w)) (coframeCoefficients C.gauge) =
        truncatedMul (fun j : Fin (n + 1) => (Q ^ w).coeff j.val)
          (fun j : Fin (n + 1) => Q.coeff j.val) := by
      congr 1
      · funext j; exact ih j
      · funext j; exact hC j
    rw [e]
    exact truncated_mul_polynomial_coeff _ _ k

/-- The retained coefficients of a weighted product of cap multipliers are those of the weighted
product of the polynomials. -/
theorem weighted_product_coeff [DecidableEq ι] (s : Finset ι) (weight : ι → ℕ)
    (caps : ι → PhysicalCoframeCap n) (P : ι → Polynomial CohField)
    (hP : ∀ i k, coframeCoefficients (caps i).gauge k = (P i).coeff k.val) :
    ∀ k : Fin (n + 1), coframeCoefficients (weightedCoframeProduct s weight caps) k =
      (∏ i ∈ s, (P i) ^ weight i).coeff k.val := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    have : weightedCoframeProduct ∅ weight caps = 1 := by
      unfold weightedCoframeProduct
      simp
    rw [this, Finset.prod_empty]
    exact coframeCoefficients_one k
  | insert a s ha ih =>
    intro k
    rw [weighted_coframe_coefficients_insert s a ha weight caps, Finset.prod_insert ha]
    have e : truncatedMul (coframeCoefficients ((caps a).gauge ^ weight a))
        (coframeCoefficients (weightedCoframeProduct s weight caps)) =
        truncatedMul (fun j : Fin (n + 1) => ((P a) ^ weight a).coeff j.val)
          (fun j : Fin (n + 1) => (∏ i ∈ s, (P i) ^ weight i).coeff j.val) := by
      congr 1
      · funext j; exact coframe_power_coeff (caps a) (P a) (hP a) (weight a) j
      · funext j; exact ih j
    rw [e]
    exact truncated_mul_polynomial_coeff _ _ k

end Coefficients

theorem gauge_eq_of_flags' {n : ℕ} (B base : PhysicalCoframeCap n)
    (hr : B.rows = base.rows) (hc : B.cols = base.cols) : B.gauge = base.gauge := by
  have hP : B.negativeInverse = base.negativeInverse :=
    embedded_inverse_eq_of_flag_ranges B.rowEmbedding B.colEmbedding base.rowEmbedding
      base.colEmbedding (physicalRawMatrix (n + 1)) B.inverse base.inverse B.inverse_mul_raw
      base.raw_mul_inverse
      (by simp only [PhysicalCoframeCap.range_rowEmbedding, hr])
      (by simp only [PhysicalCoframeCap.range_colEmbedding, hc])
  apply Units.ext
  change Shields.toeplitzLower B.coefficients (n + 1) =
    Shields.toeplitzLower base.coefficients (n + 1)
  simp only [PhysicalCoframeCap.coefficients, hP]

/-- **`a26prefix:native-power`** for weak caps.  Weak caps `B_i` with positive weights `λ_i` and a
reference cap supported below `l + 1`, with `∏ g_i^{λ_i} = g_0^Λ` modulo `z^{l+1}`, have square
cuts before `l + 1`, literal row and column flags below `l + 1` equal to those of the reference,
and coframes equal to the reference modulo `z^{l+1}`.  No cut is assumed at the entrance. -/
theorem weak_cap_native_prefix_power {ι : Type*} [Fintype ι] {r : ι → ℕ} {r₀ l N : ℕ}
    (hN : 0 < N) (B : ∀ i, WeakCap (r i)) (B₀ : WeakCap r₀) (lam : ι → ℕ)
    (hlam : ∀ i, 0 < lam i) (hbd : ∀ i j, (B i).X j < (N : ℤ))
    (hbd₀ : ∀ j, B₀.X j < ((l + 1 : ℕ) : ℤ))
    (hobs : ∀ k < l + 1,
      (∏ i, weakCapPhysicalCoframe (B i) ^ lam i).coeff k =
        (weakCapPhysicalCoframe B₀ ^ (∑ i, lam i)).coeff k) :
    (∀ i, HasSquareCutBefore (fun j => ((B i).X j).toNat) (fun j => ((B i).Y j).toNat)
      (l + 1)) ∧
    ∀ i, ∀ k < l + 1,
      (k ∈ Set.range (fun j => ((B i).X j).toNat) ↔ k ∈ Set.range (fun j => (B₀.X j).toNat)) ∧
      (k ∈ Set.range (fun j => ((B i).Y j).toNat) ↔ k ∈ Set.range (fun j => (B₀.Y j).toNat)) ∧
      (weakCapPhysicalCoframe (B i)).coeff k = (weakCapPhysicalCoframe B₀).coeff k := by
  classical
  have hcut := weak_cap_power_cuts B B₀ lam hlam (l + 1) hbd₀ hobs
  let D : ∀ i, BetaDiagram (r i + 1) := fun i => boundedWeakCapBeta (B i) N hN (hbd i)
  let D₀ : BetaDiagram (r₀ + 1) := boundedWeakCapBeta B₀ (l + 1) (Nat.succ_pos l) hbd₀
  have hD : ∀ i, (D i).Connected := fun i => bounded_beta_connected _ _ _ _
  have hD₀ : D₀.Connected := bounded_beta_connected _ _ _ _
  have cu : ∀ i, HasSquareCutBefore (rowPos (D i)) (colPos (D i)) (l + 1) := by
    intro i
    show HasSquareCutBefore (rowPos (boundedWeakCapBeta (B i) N hN (hbd i)))
      (colPos (boundedWeakCapBeta (B i) N hN (hbd i))) (l + 1)
    rw [bounded_beta_rowPos, bounded_beta_colPos]
    intro j
    show ((B i).X j).toNat < l + 1 ↔ ((B i).Y j).toNat < l + 1
    have h1 := hcut i j
    have h2 := (B i).Y_le j
    have h3 := (B i).Y_pos j
    push_cast at h1
    omega
  have cu₀ : HasSquareCutBefore (rowPos D₀) (colPos D₀) (l + 1) := by
    show HasSquareCutBefore (rowPos (boundedWeakCapBeta B₀ (l + 1) (Nat.succ_pos l) hbd₀))
      (colPos (boundedWeakCapBeta B₀ (l + 1) (Nat.succ_pos l) hbd₀)) (l + 1)
    rw [bounded_beta_rowPos, bounded_beta_colPos]
    intro j
    show (B₀.X j).toNat < l + 1 ↔ (B₀.Y j).toNat < l + 1
    have h1 := hbd₀ j
    have h2 := B₀.Y_le j
    have h3 := B₀.Y_pos j
    push_cast at h1
    omega
  let caps : ι → PhysicalCoframeCap l := fun i => prefixPhysicalCap (D i) (hD i) (cu i)
  let base : PhysicalCoframeCap l := prefixPhysicalCap D₀ hD₀ cu₀
  let P : ι → Polynomial CohField := fun i =>
    (weakCapPhysicalCoframe (B i)).map positiveRawEmbedding
  let P₀ : Polynomial CohField := (weakCapPhysicalCoframe B₀).map positiveRawEmbedding
  have hP : ∀ i (k : Fin (l + 1)), coframeCoefficients (caps i).gauge k = (P i).coeff k.val := by
    intro i k
    change coframeCoefficients (prefixPhysicalCap (D i) (hD i) (cu i)).gauge k = _
    rw [prefix_physical_cap_coframe]
    simp only [P, Polynomial.coeff_map]
    rw [show physicalCoframe (D i) = weakCapPhysicalCoframe (B i) from bounded_beta_coframe _ _ _ _]
  have hbase : ∀ k : Fin (l + 1), coframeCoefficients base.gauge k = P₀.coeff k.val := by
    intro k
    change coframeCoefficients (prefixPhysicalCap D₀ hD₀ cu₀).gauge k = _
    rw [prefix_physical_cap_coframe]
    simp only [P₀, Polynomial.coeff_map]
    rw [show physicalCoframe D₀ = weakCapPhysicalCoframe B₀ from bounded_beta_coframe _ _ _ _]
  have hproduct : coframeCoefficients (weightedCoframeProduct Finset.univ lam caps) =
      coframeCoefficients (base.gauge ^ (∑ i, lam i)) := by
    funext k
    rw [weighted_product_coeff Finset.univ lam caps P hP k,
      coframe_power_coeff base P₀ hbase (∑ i, lam i) k]
    have e1 : (∏ i, (P i) ^ lam i) =
        (∏ i, weakCapPhysicalCoframe (B i) ^ lam i).map positiveRawEmbedding := by
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [P, Polynomial.map_pow]
    have e2 : P₀ ^ (∑ i, lam i) =
        (weakCapPhysicalCoframe B₀ ^ (∑ i, lam i)).map positiveRawEmbedding := by
      simp only [P₀, Polynomial.map_pow]
    rw [e1, e2, Polynomial.coeff_map, Polynomial.coeff_map]
    exact congrArg positiveRawEmbedding (hobs k.val k.isLt)
  have hflags := native_power_flags_of_coframe_product lam hlam base caps hproduct
  have hrow : ∀ i, rowPos (D i) = fun j => ((B i).X j).toNat := fun i =>
    bounded_beta_rowPos _ _ _ _
  have hcol : ∀ i, colPos (D i) = fun j => ((B i).Y j).toNat := fun i =>
    bounded_beta_colPos _ _ _ _
  refine ⟨fun i => ?_, fun i k hk => ?_⟩
  · have := cu i
    rw [hrow, hcol] at this
    exact this
  · let j : Fin (l + 1) := ⟨k, hk⟩
    have hu := prefix_flag_membership (D i) (hD i) (cu i) j
    have hg := prefix_flag_membership D₀ hD₀ cu₀ j
    rw [hrow, hcol] at hu
    have hg' : (j ∈ base.rows ↔ k ∈ Set.range (fun j => (B₀.X j).toNat)) ∧
        (j ∈ base.cols ↔ k ∈ Set.range (fun j => (B₀.Y j).toNat)) := by
      have h := hg
      rw [bounded_beta_rowPos, bounded_beta_colPos] at h
      exact h
    have hr := (hflags i).1
    have hc := (hflags i).2
    refine ⟨hu.1.symm.trans ((by rw [hr] : j ∈ (caps i).rows ↔ j ∈ base.rows).trans hg'.1),
      hu.2.symm.trans ((by rw [hc] : j ∈ (caps i).cols ↔ j ∈ base.cols).trans hg'.2), ?_⟩
    have hgauge := gauge_eq_of_flags' (caps i) base hr hc
    have hco := congrFun (congrArg coframeCoefficients hgauge) j
    rw [hP i j, hbase j] at hco
    simp only [P, P₀, Polynomial.coeff_map] at hco
    exact RingHom.injective positiveRawEmbedding hco

/-- **`a26prefix:square`** as the two-factor weight-one case of `weak_cap_native_prefix_power`. -/
theorem weak_cap_native_prefix_square_of_power {r₁ r₂ r₀ l N : ℕ} (hN : 0 < N)
    (U : WeakCap r₁) (V : WeakCap r₂) (G : WeakCap r₀)
    (hU : ∀ j, U.X j < (N : ℤ)) (hV : ∀ j, V.X j < (N : ℤ))
    (hG : ∀ j, G.X j < ((l + 1 : ℕ) : ℤ))
    (hobs : ∀ k < l + 1, (weakCapPhysicalCoframe U * weakCapPhysicalCoframe V).coeff k =
      (weakCapPhysicalCoframe G * weakCapPhysicalCoframe G).coeff k) :
    HasSquareCutBefore (fun j => (U.X j).toNat) (fun j => (U.Y j).toNat) (l + 1) ∧
    HasSquareCutBefore (fun j => (V.X j).toNat) (fun j => (V.Y j).toNat) (l + 1) := by
  let B : ∀ b : Bool, WeakCap (Bool.rec r₂ r₁ b) := fun b => Bool.rec V U b
  have h := weak_cap_native_prefix_power (r := fun b : Bool => Bool.rec r₂ r₁ b) (l := l)
    (N := N) hN B G (fun _ => 1) (fun _ => Nat.one_pos)
    (fun b j => by cases b; exact hV j; exact hU j) hG
    (fun k hk => by
      simp only [Fintype.prod_bool, pow_one, Fintype.sum_bool]
      have := hobs k hk
      rw [pow_two]
      show (weakCapPhysicalCoframe U * weakCapPhysicalCoframe V).coeff k = _
      exact this)
  exact ⟨h.1 true, h.1 false⟩

/-- The full conclusion of `weak_cap_native_prefix_square`, derived from the weighted power: both
cuts, the literal flags of both caps below `l + 1`, and both coframe prefixes. -/
theorem weak_cap_native_prefix_square_full {r₁ r₂ r₀ l n : ℕ}
    (U : WeakCap r₁) (V : WeakCap r₂) (G : WeakCap r₀)
    (hU : ∀ i, U.X i < ((n + 1 : ℕ) : ℤ)) (hV : ∀ i, V.X i < ((n + 1 : ℕ) : ℤ))
    (hG : ∀ i, G.X i < ((l + 1 : ℕ) : ℤ))
    (hprod : ∀ k < l + 1,
      (weakCapPhysicalCoframe U * weakCapPhysicalCoframe V).coeff k =
      (weakCapPhysicalCoframe G * weakCapPhysicalCoframe G).coeff k) :
    HasSquareCutBefore (fun i => (U.X i).toNat) (fun i => (U.Y i).toNat) (l + 1) ∧
    HasSquareCutBefore (fun i => (V.X i).toNat) (fun i => (V.Y i).toNat) (l + 1) ∧
    ∀ k < l + 1,
      (k ∈ Set.range (fun i => (U.X i).toNat) ↔ k ∈ Set.range (fun i => (G.X i).toNat)) ∧
      (k ∈ Set.range (fun i => (U.Y i).toNat) ↔ k ∈ Set.range (fun i => (G.Y i).toNat)) ∧
      (k ∈ Set.range (fun i => (V.X i).toNat) ↔ k ∈ Set.range (fun i => (G.X i).toNat)) ∧
      (k ∈ Set.range (fun i => (V.Y i).toNat) ↔ k ∈ Set.range (fun i => (G.Y i).toNat)) ∧
      (weakCapPhysicalCoframe U).coeff k = (weakCapPhysicalCoframe G).coeff k ∧
      (weakCapPhysicalCoframe V).coeff k = (weakCapPhysicalCoframe G).coeff k := by
  let B : ∀ b : Bool, WeakCap (Bool.rec r₂ r₁ b) := fun b => Bool.rec V U b
  have h := weak_cap_native_prefix_power (r := fun b : Bool => Bool.rec r₂ r₁ b) (l := l)
    (N := n + 1) (Nat.succ_pos n) B G (fun _ => 1) (fun _ => Nat.one_pos)
    (fun b j => by cases b; exact hV j; exact hU j) hG
    (fun k hk => by
      simp only [Fintype.prod_bool, pow_one, Fintype.sum_bool]
      rw [pow_two]
      exact hprod k hk)
  exact ⟨h.1 true, h.1 false, fun k hk =>
    ⟨(h.2 true k hk).1, (h.2 true k hk).2.1, (h.2 false k hk).1, (h.2 false k hk).2.1,
      (h.2 true k hk).2.2, (h.2 false k hk).2.2⟩⟩

/-- **`a26prefix:native-power`** with no bound hypothesis: the rows of a finite family of weak
caps are bounded by the sum of their absolute values. -/
theorem weak_cap_native_prefix_power_unbounded {ι : Type*} [Fintype ι] {r : ι → ℕ} {r₀ l : ℕ}
    (B : ∀ i, WeakCap (r i)) (B₀ : WeakCap r₀) (lam : ι → ℕ) (hlam : ∀ i, 0 < lam i)
    (hbd₀ : ∀ j, B₀.X j < ((l + 1 : ℕ) : ℤ))
    (hobs : ∀ k < l + 1,
      (∏ i, weakCapPhysicalCoframe (B i) ^ lam i).coeff k =
        (weakCapPhysicalCoframe B₀ ^ (∑ i, lam i)).coeff k) :
    (∀ i, HasSquareCutBefore (fun j => ((B i).X j).toNat) (fun j => ((B i).Y j).toNat)
      (l + 1)) ∧
    ∀ i, ∀ k < l + 1,
      (k ∈ Set.range (fun j => ((B i).X j).toNat) ↔ k ∈ Set.range (fun j => (B₀.X j).toNat)) ∧
      (k ∈ Set.range (fun j => ((B i).Y j).toNat) ↔ k ∈ Set.range (fun j => (B₀.Y j).toNat)) ∧
      (weakCapPhysicalCoframe (B i)).coeff k = (weakCapPhysicalCoframe B₀).coeff k := by
  classical
  refine weak_cap_native_prefix_power (N := (1 + ∑ i, ∑ j, |(B i).X j|).toNat) ?_ B B₀ lam hlam
    (fun i j => ?_) hbd₀ hobs
  · have : 0 ≤ ∑ i, ∑ j, |(B i).X j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    omega
  · have h1 : |(B i).X j| ≤ ∑ j', |(B i).X j'| :=
      Finset.single_le_sum (f := fun j' => |(B i).X j'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h2 : ∑ j', |(B i).X j'| ≤ ∑ i', ∑ j', |(B i').X j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j', |(B i').X j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 := le_abs_self ((B i).X j)
    have h4 : 0 ≤ ∑ i, ∑ j, |(B i).X j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    omega

end

end SkewRestorationBash
