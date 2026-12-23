/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/NonspanningShortRibbon.lean (private cut lemma `short_internal_cut_of_corner_zero`)
import SkewRestorationTensor.MixedShortHeads
import SkewRestorationTensor.OperatorTurn

/-!
# Width-one ribbon heads with spanning members

Formalizes `lem:ribbon` (inclusion of each internal head in the initial support when some pair of
heads spans) at overlap width one, and the reflection and edge identities of `sec:paths` that it
consumes (`eq:edge`, `lem:path`, `eq:reflection`) in the scalar coordinates of a two-seat head.

Part 1 is a scalar chain lemma on binary terminal diagonals.  Part 2 gives the pulse readouts of the
unit input `z^p` and of the pivot input `z^{p+1}` at a two-seat edge, with the sender corner term
retained, and the corner and diagonal reflections of a head isolated by cuts (the corner reflection
at every overlap width).  Part 3 reads the paired edges of an actual width-one ribbon mate: the
pivot edge vanishes on every adjacent pair of heads, and the unit edge vanishes when the two
sender corners are equal.  Part 4 reflects the end heads.  Part 5 assembles the stationarity of both
terminal diagonals and the restoration of every short width-one ribbon, with no hypothesis on the
spanning pattern.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries

/-! ### Part 1.  The scalar chain -/

/-- One edge between binary terminal diagonals with complementary partners moves only when the two
first-head diagonals are crossed.  The direction of the move fixes which crossing occurs. -/
theorem short_binary_transition {K : Type*} [Field K] [CharZero K]
    (x x' y y' z zr : K)
    (hx : x = 0 ∨ x = 1) (hx' : x' = 0 ∨ x' = 1) (hz : z = 0 ∨ z = 1) (hzr : zr = 0 ∨ zr = 1)
    (h : x + y = 1) (h' : x' + y' = 1)
    (hE : (x' * (1 - x) + z * (x - x')) + (y' * (1 - y) + zr * (y - y')) = 0)
    (hne : x ≠ x') :
    (x = 0 ∧ z = 1 ∧ zr = 0) ∨ (x = 1 ∧ z = 0 ∧ zr = 1) := by
  have hy : y = 1 - x := by linear_combination h
  have hy' : y' = 1 - x' := by linear_combination h'
  subst hy hy'
  rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;>
    rcases hz with rfl | rfl <;> rcases hzr with rfl | rfl <;>
    first | (norm_num at hE; done) | (norm_num at hne; done) | norm_num

/-- Two binary pairs with equal entries in the second pair and equal sums are equal. -/
theorem short_binary_sum_cancel {K : Type*} [Field K] [CharZero K] (a b c d : K)
    (ha : a = 0 ∨ a = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (hab : a = b)
    (h : c + d = a + b) : c = a ∧ d = b := by
  subst hab
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    first | (norm_num at h; done) | norm_num

/-- The scalar chain of a width-one mixed ribbon.  Terminal diagonals `x`, `y` of the two readings
are binary with constant sum, equal to their initial values at a head with a nonzero corner `cp`,
`cm`; `z`, `zr` are the first diagonals of head one.  An edge from a sender with equal corners
has zero paired motion; the pivot edge from head one is the corner identity `pivot`; the corners
of heads one and `M - 1` are exchanged by reflection, and the first diagonals of head one are the
reflected terminal diagonals when both heads have zero corners.  Then both terminal diagonals are
stationary. -/
theorem short_mixed_binary_chain_stationary {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (hM : 2 ≤ M) (x y cp cm : ℕ → K) (z zr : K)
    (hx : ∀ i, i < M → x i = 0 ∨ x i = 1) (hy : ∀ i, i < M → y i = 0 ∨ y i = 1)
    (hz : z = 0 ∨ z = 1) (hzr : zr = 0 ∨ zr = 1)
    (hsum : ∀ i, i < M → x i + y i = x 0 + y 0)
    (hc0 : cp 0 = 0 ∧ cm 0 = 0)
    (hspan : ∀ i, 0 < i → i < M → (cp i ≠ 0 ∨ cm i ≠ 0) → x i = x 0 ∧ y i = y 0)
    (hrank : (cp 1 ≠ 0 → z + x 1 = 1) ∧ (cm 1 ≠ 0 → zr + y 1 = 1))
    (edge : ∀ i, i + 1 < M → cp i = cm i →
      (x (i + 1) * (1 - x i) + z * (x i - x (i + 1))) +
        (y (i + 1) * (1 - y i) + zr * (y i - y (i + 1))) = 0)
    (pivot : ∀ i, i + 1 < M →
      ((x 1 - x (i + 1)) * cp i + cp 1 * (x i - x (i + 1))) +
        ((y 1 - y (i + 1)) * cm i + cm 1 * (y i - y (i + 1))) = 0)
    (reflect : cm (M - 1) = cp 1 ∧ cp (M - 1) = cm 1)
    (diag : cp 1 = 0 → cm 1 = 0 → cp (M - 1) = 0 → cm (M - 1) = 0 →
      z = y (M - 1) ∧ zr = x (M - 1)) :
    ∀ i, 0 < i → i < M → x i = x 0 ∧ y i = y 0 := by
  classical
  have hM1 : M - 1 < M := by omega
  have hx0 := hx 0 (by omega)
  have hy0 := hy 0 (by omega)
  by_cases hS : x 0 = y 0
  · intro i _ hi
    exact short_binary_sum_cancel _ _ _ _ hx0 (hx i hi) (hy i hi) hS (hsum i hi)
  have hy0' : y 0 = 1 - x 0 := by
    rcases hx0 with h0 | h0 <;> rcases hy0 with h1 | h1 <;> simp_all
  have hsumy (i : ℕ) (hi : i < M) : y i = 1 - x i := by
    have := hsum i hi
    linear_combination this + hy0'
  -- the exchanged diagonal takes the initial partner's value
  have hflip (i : ℕ) (hi : i < M) (hne : x i ≠ x 0) : x i = y 0 ∧ y i = x 0 := by
    have hyi := hsumy i hi
    rcases hx0 with h0 | h0 <;> rcases hx i hi with h1 | h1 <;> simp_all
  -- a head whose diagonal moved has no corner
  have hnc (i : ℕ) (h0 : 0 < i) (hi : i < M) (hne : x i ≠ x 0) : cp i = 0 ∧ cm i = 0 := by
    by_contra hcon
    rw [not_and_or] at hcon
    apply hne
    apply (hspan i h0 hi _).1
    rcases hcon with h | h
    · exact Or.inl h
    · exact Or.inr h
  -- crossing of the first diagonals along an edge from an equal-corner sender
  have up (i : ℕ) (hi : i + 1 < M) (hc : cp i = cm i) (h1 : x i = x 0) (h2 : x (i + 1) = y 0) :
      z = y 0 ∧ zr = x 0 := by
    have hne : x i ≠ x (i + 1) := by
      rw [h1, h2]; exact hS
    have hs1 := hsumy i (by omega)
    have hs2 := hsumy (i + 1) hi
    rcases short_binary_transition (x i) (x (i + 1)) (y i) (y (i + 1)) z zr
      (hx i (by omega)) (hx (i + 1) hi) hz hzr (by rw [hs1]; ring) (by rw [hs2]; ring)
      (edge i hi hc) hne with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · have e0 : x 0 = 0 := h1 ▸ a
      have e1 : y 0 = 1 := by rw [hy0', e0]; norm_num
      exact ⟨by rw [e1, b], by rw [e0, c]⟩
    · have e0 : x 0 = 1 := h1 ▸ a
      have e1 : y 0 = 0 := by rw [hy0', e0]; norm_num
      exact ⟨by rw [e1, b], by rw [e0, c]⟩
  have down (i : ℕ) (hi : i + 1 < M) (hc : cp i = cm i) (h1 : x i = y 0) (h2 : x (i + 1) = x 0) :
      z = x 0 ∧ zr = y 0 := by
    have hne : x i ≠ x (i + 1) := by
      rw [h1, h2]; exact fun h => hS h.symm
    have hs1 := hsumy i (by omega)
    have hs2 := hsumy (i + 1) hi
    rcases short_binary_transition (x i) (x (i + 1)) (y i) (y (i + 1)) z zr
      (hx i (by omega)) (hx (i + 1) hi) hz hzr (by rw [hs1]; ring) (by rw [hs2]; ring)
      (edge i hi hc) hne with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · have e1 : y 0 = 0 := h1 ▸ a
      have e0 : x 0 = 1 := by linear_combination hy0' - e1
      exact ⟨by rw [e0, b], by rw [e1, c]⟩
    · have e1 : y 0 = 1 := h1 ▸ a
      have e0 : x 0 = 0 := by linear_combination hy0' - e1
      exact ⟨by rw [e0, b], by rw [e1, c]⟩
  have key : ∀ i, 0 < i → i < M → x i = x 0 := by
    by_contra hcon
    push Not at hcon
    have hex : ∃ k, 0 < k ∧ k < M ∧ x k ≠ x 0 := hcon
    obtain ⟨k0, hk0, hmin⟩ : ∃ k0, (0 < k0 ∧ k0 < M ∧ x k0 ≠ x 0) ∧
        ∀ m, 0 < m → m < k0 → x m = x 0 := by
      refine ⟨Nat.find hex, Nat.find_spec hex, fun m hm0 hm => ?_⟩
      by_contra hne
      exact Nat.find_min hex hm ⟨hm0, by have := (Nat.find_spec hex).2.1; omega, hne⟩
    -- the first diagonals of head one cross
    have hcross : z = x 0 ∧ zr = y 0 := by
      have run : ∀ n, k0 + n < M → x (k0 + n) ≠ x 0 ∨ (z = x 0 ∧ zr = y 0) := by
        intro n
        induction n with
        | zero => intro _; exact Or.inl hk0.2.2
        | succ n ih =>
          intro hn
          rcases ih (by omega) with h | h
          · have hc := hnc (k0 + n) (by omega) (by omega) h
            have hflip' := hflip (k0 + n) (by omega) h
            by_cases hnext : x (k0 + n + 1) = x 0
            · right
              exact down (k0 + n) (by omega) (hc.1.trans hc.2.symm) hflip'.1 hnext
            · left
              rw [show k0 + (n + 1) = k0 + n + 1 by ring]
              exact hnext
          · exact Or.inr h
      rcases run (M - 1 - k0) (by omega) with h | h
      · rw [show k0 + (M - 1 - k0) = M - 1 by omega] at h
        have hc := hnc (M - 1) (by omega) hM1 h
        have hc1 : cp 1 = 0 := by rw [← reflect.1]; exact hc.2
        have hc2 : cm 1 = 0 := by rw [← reflect.2]; exact hc.1
        have hd := diag hc1 hc2 hc.1 hc.2
        have hf := hflip (M - 1) hM1 h
        exact ⟨by rw [hd.1, hf.2], by rw [hd.2, hf.1]⟩
      · exact h
    -- head one has no corner
    have h1c : cp 1 = 0 ∧ cm 1 = 0 := by
      constructor
      · by_contra hne
        have h2 := hrank.1 hne
        have h3 := ((hspan 1 (by omega) (by omega)) (Or.inl hne)).1
        rw [h3, hcross.1] at h2
        rcases hx0 with h | h <;> rw [h] at h2 <;> norm_num at h2
      · by_contra hne
        have h2 := hrank.2 hne
        have h3 := ((hspan 1 (by omega) (by omega)) (Or.inr hne)).2
        rw [h3, hcross.2] at h2
        rcases hy0 with h | h <;> rw [h] at h2 <;> norm_num at h2
    have hflipk := hflip k0 hk0.2.1 hk0.2.2
    by_cases hk1 : k0 = 1
    · subst hk1
      have hu := up 0 (by omega) (hc0.1.trans hc0.2.symm) rfl (by simpa using hflipk.1)
      exact hS (hcross.1.symm.trans hu.1)
    · have hp0 : 0 < k0 - 1 := by have := hk0.1; omega
      have hxp : x (k0 - 1) = x 0 := hmin _ hp0 (by omega)
      have hcp : cp (k0 - 1) ≠ cm (k0 - 1) := by
        intro heq
        have hu := up (k0 - 1) (by omega) heq hxp
          (by rw [show k0 - 1 + 1 = k0 by omega]; exact hflipk.1)
        exact hS (hcross.1.symm.trans hu.1)
      have pv := pivot (k0 - 1) (by omega)
      rw [show k0 - 1 + 1 = k0 by omega] at pv
      have hx1 : x 1 = x 0 := hmin 1 (by omega) (by omega)
      have hy1 : y 1 = y 0 := by rw [hsumy 1 (by omega), hy0', hx1]
      have hyp : y (k0 - 1) = y 0 := by rw [hsumy _ (by omega), hy0', hxp]
      rw [h1c.1, h1c.2, hx1, hy1, hxp, hyp, hflipk.1, hflipk.2] at pv
      have hm : (x 0 - y 0) * (cp (k0 - 1) - cm (k0 - 1)) = 0 := by linear_combination pv
      rcases mul_eq_zero.mp hm with h | h
      · exact hS (sub_eq_zero.mp h)
      · exact hcp (sub_eq_zero.mp h)
  intro i h0 hi
  exact ⟨key i h0 hi, by
    have := hsum i hi
    linear_combination this - key i h0 hi⟩

/-! ### Part 2.  Profile-level readouts -/

/-- The drive of a constant input at position `s` has the entries of the column `s` of the
projection as coefficients. -/
theorem short_drive_one_coeff {n s k : ℕ} (P : Profile n) (hs : s ≤ Prof.span P)
    (hk : k ≤ Prof.span P) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    coeff k (drive Q (1 : LambdaField⟦X⟧) s) = ext Q k s := by
  classical
  intro Q
  rw [drive, coeff_ofVec_of_lt _ (show k < Prof.span P + 1 by omega)]
  simp only [mul_one, Matrix.mulVec, dotProduct, coeffVec_apply]
  rw [Finset.sum_eq_single ⟨s, by omega⟩]
  · rw [ext_fin Q ⟨k, by omega⟩ ⟨s, by omega⟩]
    simp [coeff_X_pow]
  · intro j _ hj
    have hne : (j : ℕ) ≠ s := fun h => hj (Fin.ext h)
    simp [coeff_X_pow, hne]
  · simp

/-- The drive of the input `z^(s+1)` has the entries of the column `s + 1` of the projection as
coefficients. -/
theorem short_drive_pivot_coeff {n s k : ℕ} (P : Profile n) (hs : s + 1 ≤ Prof.span P)
    (hk : k ≤ Prof.span P) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    coeff k (drive Q (X : LambdaField⟦X⟧) s) = ext Q k (s + 1) := by
  classical
  intro Q
  rw [drive, coeff_ofVec_of_lt _ (show k < Prof.span P + 1 by omega)]
  simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
  have hpow : (X : LambdaField⟦X⟧) ^ s * X = X ^ (s + 1) := (pow_succ _ _).symm
  rw [Finset.sum_eq_single ⟨s + 1, by omega⟩]
  · rw [ext_fin Q ⟨k, by omega⟩ ⟨s + 1, by omega⟩, hpow]
    simp [coeff_X_pow]
  · intro j _ hj
    have hne : (j : ℕ) ≠ s + 1 := fun h => hj (Fin.ext h)
    rw [hpow]
    simp [coeff_X_pow, hne]
  · simp

/-- The `(1,1)` entry of the pivot edge of two-seat windows. -/
theorem short_pivot_edge_diagonal {K : Type*} [Field K]
    (A B : Matrix (Fin 2) (Fin 2) K) (z₀ z₁ : K) :
    let T : Matrix (Fin 2) (Fin 2) K := !![0, 0; 1, 0]
    let Z : Matrix (Fin 2) (Fin 2) K := !![z₀, 0; z₁, z₀]
    (A * T * (1 - B) + Z * B - A * Z) 1 1 = (z₁ - A 1 1) * B 0 1 + z₀ * (B 1 1 - A 1 1) := by
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.one_apply]
  ring

/-- Exact pulse readout of the pivot input `z^(s+1)` at a two-seat cut edge. -/
theorem short_actual_edge_pivot_full {n a s : ℕ} (P : Profile n)
    (hs : 0 < s) (hfit : a + s + 2 ≤ Prof.span P + 1)
    (hinput : heightB P.cells (s - 1) = 1)
    (hsender : a = 0 ∨ heightB P.cells (a - 1) = 1)
    (hreceiver : a + s + 1 < Prof.span P →
      heightB P.cells (a + s + 1) = 1) :
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ s * X)
    let A := blk Q (a + s) (a + s) 2
    let B := blk Q a a 2
    blk (matD D Q) (a + s) a 2 1 1 =
      (ext Q (s + 1) (s + 1) - A 1 1) * B 0 1 + ext Q s (s + 1) * (B 1 1 - A 1 1) := by
  intro Q D A B
  have h := proper_edge_motion P (X : LambdaField⟦X⟧) hs (by omega : 0 < 2) hfit hinput hsender
    (by simpa using hreceiver)
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) LambdaField => M 1 1) h
  have hT : Tmat (X : LambdaField⟦X⟧) 2 = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Tmat, coeff_X]
  have e0 : coeff s (drive Q (X : LambdaField⟦X⟧) s) = ext Q s (s + 1) :=
    short_drive_pivot_coeff P (by omega) (by omega)
  have e1 : coeff (1 + s) (drive Q (X : LambdaField⟦X⟧) s) = ext Q (s + 1) (s + 1) := by
    rw [add_comm]
    exact short_drive_pivot_coeff P (by omega) (by omega)
  have hZ : Zmat Q (X : LambdaField⟦X⟧) s 2 =
      !![ext Q s (s + 1), 0; ext Q (s + 1) (s + 1), ext Q s (s + 1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Zmat, e0, e1]
  change blk (matD D Q) (a + s) a 2 1 1 =
    (A * Tmat (X : LambdaField⟦X⟧) 2 * (1 - B) + Zmat Q (X : LambdaField⟦X⟧) s 2 * B -
      A * Zmat Q (X : LambdaField⟦X⟧) s 2) 1 1 at he
  rw [hT, hZ] at he
  rw [he]
  exact short_pivot_edge_diagonal A B _ _

/-- A two-seat head isolated by cuts on both outer sides has the corner of the padded inverse as the
corner of its actual projection. -/
theorem proper_cut_corner_entry {n a : ℕ} (P : Profile n) (ha : 0 < a) (hb : a + 1 < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells (a + 1) = 1) :
    let L := Prof.properPaddedInverse P
    let i : Fin (Prof.span P + 1) := ⟨a, by omega⟩
    let j : Fin (Prof.span P + 1) := ⟨a + 1, by omega⟩
    projOp (Prof.span P) L jtSeries i j = L i j := by
  classical
  intro L i j
  let m := Prof.span P
  let U := unitU m L jtSeries
  let V := valueV m L jtSeries
  let A := mulMat m U⁻¹
  let B := mulMat m V
  have hU : constantCoeff U = 1 := constantCoeff_unitU _ _
    ((Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero 0
      (Prof.properPadded_zero_notMem P))
  have hV : constantCoeff V = 1 := by
    change constantCoeff (jtSeries * U) = 1
    rw [map_mul, hU, constantCoeff_jtSeries, one_mul]
  have hA : A i i = 1 := by
    change mulMat m U⁻¹ i i = 1
    rw [mulMat_apply, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_inv, hU, inv_one]
  have hB : B j j = 1 := by
    change mulMat m V j j = 1
    rw [mulMat_apply, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hV]
  have hAup (k : Fin (m + 1)) (hk : i < k) : A i k = 0 := by
    have hv := Fin.lt_def.mp hk
    change mulMat m U⁻¹ i k = 0
    rw [mulMat_apply, ite_eq_right (by change ¬ k.val ≤ a; exact not_le.mpr hv)]
  have hBlow (l : Fin (m + 1)) (hl : l < j) : B l j = 0 := by
    have hv := Fin.lt_def.mp hl
    change mulMat m V l j = 0
    rw [mulMat_apply, ite_eq_right (by change ¬ (j : ℕ) ≤ l.val; exact not_le.mpr hv)]
  have hAL (l : Fin (m + 1)) (hl : j < l) : (A * L) i l = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val ≤ a
    · have hz : L k l = 0 := proper_inverse_crossing P (k := a + 1) hb hright k l
        (by omega) (Fin.lt_def.mp hl)
      rw [hz, mul_zero]
    · rw [hAup k (by change a < k.val; omega), zero_mul]
  have hAL1 : (A * L) i j = L i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i, hA, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · have hz : L k j = 0 := proper_inverse_crossing P (k := a - 1) (by omega) hleft
          k j (by have := Fin.lt_def.mp h; change k.val < a at this; omega)
          (by change a - 1 < a + 1; omega)
        rw [hz, mul_zero]
      · rw [hAup k h, zero_mul]
    · simp
  change projOp m L jtSeries i j = L i j
  rw [projOp_eq]
  change ((A * L) * B) i j = L i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j, hB, mul_one, hAL1]
  · intro l _ hlj
    rcases lt_or_gt_of_ne hlj with h | h
    · rw [hBlow l h, mul_zero]
    · rw [hAL l h, zero_mul]
  · simp

/-- The corner of a head isolated by cuts equals the corner of the reflected head of the half-turn
reading. -/
theorem proper_cut_corner_reflect {n a : ℕ} (P : Profile n) (ha : 0 < a)
    (hb : a + 1 < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells (a + 1) = 1)
    (hleft' : heightB P.rotate.cells (Prof.span P - a - 2) = 1)
    (hright' : heightB P.rotate.cells (Prof.span P - a) = 1) :
    ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a (a + 1) =
      ext (projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries)
        (Prof.span P - a - 1) (Prof.span P - a) := by
  have hm : Prof.span P.rotate = Prof.span P := operator_span_rotate P
  have h1 := proper_cut_corner_entry P ha hb hleft hright
  have h2 := proper_cut_corner_entry P.rotate (a := Prof.span P - a - 1) (by omega)
    (by omega) (by rw [show Prof.span P - a - 1 - 1 = Prof.span P - a - 2 by omega]; exact hleft')
    (by rw [show Prof.span P - a - 1 + 1 = Prof.span P - a by omega]; exact hright')
  let i' : Fin (Prof.span P.rotate + 1) := ⟨Prof.span P - a - 1, by omega⟩
  let j' : Fin (Prof.span P.rotate + 1) := ⟨Prof.span P - a - 1 + 1, by omega⟩
  have cast_entry {u v : ℕ} (e : u = v) (X : Matrix (Fin (u + 1)) (Fin (u + 1)) LambdaField)
      (r c : Fin (u + 1)) :
      (e ▸ X) (Fin.cast (congrArg (· + 1) e) r) (Fin.cast (congrArg (· + 1) e) c) = X r c := by
    subst v
    rfl
  have he := congrArg (fun X : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1))
      LambdaField => X (Fin.cast (congrArg (· + 1) hm) i') (Fin.cast (congrArg (· + 1) hm) j'))
    (proper_padded_inverse_rotate P)
  change (hm ▸ Prof.properPaddedInverse P.rotate) (Fin.cast (congrArg (· + 1) hm) i')
    (Fin.cast (congrArg (· + 1) hm) j') = _ at he
  rw [cast_entry, antiT_apply] at he
  have hr1 : (Fin.cast (congrArg (· + 1) hm) j').rev = ⟨a, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_cast, j']
    omega
  have hr2 : (Fin.cast (congrArg (· + 1) hm) i').rev = ⟨a + 1, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_cast, i']
    omega
  rw [hr1, hr2] at he
  have e1 : ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a (a + 1) =
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries ⟨a, by omega⟩
        ⟨a + 1, by omega⟩ := ext_fin _ ⟨a, by omega⟩ ⟨a + 1, by omega⟩
  have e2 : ext (projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries)
      (Prof.span P - a - 1) (Prof.span P - a - 1 + 1) =
      projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries i' j' :=
    ext_fin _ i' j'
  rw [show Prof.span P - a - 1 + 1 = Prof.span P - a by omega] at e2
  rw [e1, e2]
  exact h1.trans (he.symm.trans h2.symm)

/-- A head window of width `w + 1` isolated by cuts on both outer sides has the corner of the
padded inverse as the corner of its actual projection. -/
theorem proper_cut_window_corner_entry {n a w : ℕ} (P : Profile n) (ha : 0 < a)
    (hb : a + w < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells (a + w) = 1) :
    let L := Prof.properPaddedInverse P
    let i : Fin (Prof.span P + 1) := ⟨a, by omega⟩
    let j : Fin (Prof.span P + 1) := ⟨a + w, by omega⟩
    projOp (Prof.span P) L jtSeries i j = L i j := by
  classical
  intro L i j
  let m := Prof.span P
  let U := unitU m L jtSeries
  let V := valueV m L jtSeries
  let A := mulMat m U⁻¹
  let B := mulMat m V
  have hU : constantCoeff U = 1 := constantCoeff_unitU _ _
    ((Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero 0
      (Prof.properPadded_zero_notMem P))
  have hV : constantCoeff V = 1 := by
    change constantCoeff (jtSeries * U) = 1
    rw [map_mul, hU, constantCoeff_jtSeries, one_mul]
  have hA : A i i = 1 := by
    change mulMat m U⁻¹ i i = 1
    rw [mulMat_apply, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_inv, hU, inv_one]
  have hB : B j j = 1 := by
    change mulMat m V j j = 1
    rw [mulMat_apply, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hV]
  have hAup (k : Fin (m + 1)) (hk : i < k) : A i k = 0 := by
    have hv := Fin.lt_def.mp hk
    change mulMat m U⁻¹ i k = 0
    rw [mulMat_apply, ite_eq_right (by change ¬ k.val ≤ a; exact not_le.mpr hv)]
  have hBlow (l : Fin (m + 1)) (hl : l < j) : B l j = 0 := by
    have hv := Fin.lt_def.mp hl
    change mulMat m V l j = 0
    rw [mulMat_apply, ite_eq_right (by change ¬ (j : ℕ) ≤ l.val; exact not_le.mpr hv)]
  have hAL (l : Fin (m + 1)) (hl : j < l) : (A * L) i l = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.val ≤ a
    · have hz : L k l = 0 := proper_inverse_crossing P (k := a + w) hb hright k l
        (by omega) (Fin.lt_def.mp hl)
      rw [hz, mul_zero]
    · rw [hAup k (by change a < k.val; omega), zero_mul]
  have hAL1 : (A * L) i j = L i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i, hA, one_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · have hz : L k j = 0 := proper_inverse_crossing P (k := a - 1) (by omega) hleft
          k j (by have := Fin.lt_def.mp h; change k.val < a at this; omega)
          (by change a - 1 < a + w; omega)
        rw [hz, mul_zero]
      · rw [hAup k h, zero_mul]
    · simp
  change projOp m L jtSeries i j = L i j
  rw [projOp_eq]
  change ((A * L) * B) i j = L i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j, hB, mul_one, hAL1]
  · intro l _ hlj
    rcases lt_or_gt_of_ne hlj with h | h
    · rw [hBlow l h, mul_zero]
    · rw [hAL l h, zero_mul]
  · simp

/-- The corner of a head window isolated by cuts equals the corner of the reflected window of the
half-turn reading. -/
theorem proper_cut_window_corner_reflect {n a w : ℕ} (P : Profile n) (ha : 0 < a)
    (hb : a + w < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells (a + w) = 1)
    (hleft' : heightB P.rotate.cells (Prof.span P - a - w - 1) = 1)
    (hright' : heightB P.rotate.cells (Prof.span P - a) = 1) :
    ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a (a + w) =
      ext (projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries)
        (Prof.span P - a - w) (Prof.span P - a) := by
  have hm : Prof.span P.rotate = Prof.span P := operator_span_rotate P
  have h1 := proper_cut_window_corner_entry (w := w) P ha hb hleft hright
  have h2 := proper_cut_window_corner_entry (w := w) P.rotate (a := Prof.span P - a - w)
    (by omega) (by omega) hleft'
    (by rw [show Prof.span P - a - w + w = Prof.span P - a by omega]; exact hright')
  let i' : Fin (Prof.span P.rotate + 1) := ⟨Prof.span P - a - w, by omega⟩
  let j' : Fin (Prof.span P.rotate + 1) := ⟨Prof.span P - a - w + w, by omega⟩
  have cast_entry {u v : ℕ} (e : u = v) (X : Matrix (Fin (u + 1)) (Fin (u + 1)) LambdaField)
      (r c : Fin (u + 1)) :
      (e ▸ X) (Fin.cast (congrArg (· + 1) e) r) (Fin.cast (congrArg (· + 1) e) c) = X r c := by
    subst v
    rfl
  have he := congrArg (fun X : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1))
      LambdaField => X (Fin.cast (congrArg (· + 1) hm) i') (Fin.cast (congrArg (· + 1) hm) j'))
    (proper_padded_inverse_rotate P)
  change (hm ▸ Prof.properPaddedInverse P.rotate) (Fin.cast (congrArg (· + 1) hm) i')
    (Fin.cast (congrArg (· + 1) hm) j') = _ at he
  rw [cast_entry, antiT_apply] at he
  have hr1 : (Fin.cast (congrArg (· + 1) hm) j').rev = ⟨a, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_cast, j']
    omega
  have hr2 : (Fin.cast (congrArg (· + 1) hm) i').rev = ⟨a + w, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_cast, i']
    omega
  rw [hr1, hr2] at he
  have e1 : ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a (a + w) =
      projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries ⟨a, by omega⟩
        ⟨a + w, by omega⟩ := ext_fin _ ⟨a, by omega⟩ ⟨a + w, by omega⟩
  have e2 : ext (projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries)
      (Prof.span P - a - w) (Prof.span P - a - w + w) =
      projOp (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries i' j' :=
    ext_fin _ i' j'
  rw [show Prof.span P - a - w + w = Prof.span P - a by omega] at e2
  rw [e1, e2]
  exact h1.trans (he.symm.trans h2.symm)

/-- The cuts around heads one and `M - 1` of a ribbon mate of any positive overlap width. -/
theorem ribbon_end_cuts_window {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    let P := (cellProfile H).2
    let M := span χ.D
    let w := χ.ω.width
    0 < p ∧ 2 ≤ M ∧ Prof.span P = M * p + w ∧
      heightB P.cells (p - 1) = 1 ∧ heightB P.cells (p + w) = 1 ∧
      heightB P.rotate.cells ((M - 1) * p - 1) = 1 ∧
      heightB P.rotate.cells ((M - 1) * p + w) = 1 := by
  intro P M w
  have hp0 : 0 < p := by
    have h := (chart_numerics hp.symm hχ).2.2.2.1
    omega
  have hM : 2 ≤ M := (chart_numerics hp.symm hχ).2.2.1
  have hspan : Prof.span P = M * p + w := by
    rw [diagram_profile_operator_span H hH,
      (span_eq_of_cellSchur_eq hF hH hS).symm,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1]
  have c0 := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon 0 (by omega)
  have c1 := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon 1 (by omega)
  have c2 := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (M - 2) (by omega)
  have c3 := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (M - 1) (by omega)
  refine ⟨hp0, hM, hspan, ?_, ?_, ?_, ?_⟩
  · rw [diagram_profile_height H hH]
    simpa using c0.2.1
  · rw [diagram_profile_height H hH]
    simpa using c1.1.1
  · have e : M - 2 + 1 = M - 1 := by omega
    rw [e] at c2
    have h := diagram_profile_height (rotate H) (isConnectedSkew_rotate hH) ((M - 1) * p - 1)
    rw [c2.2.2, cellProfile_rotate hH] at h
    exact h
  · have h := diagram_profile_height (rotate H) (isConnectedSkew_rotate hH) ((M - 1) * p + w)
    rw [c3.1.2, cellProfile_rotate hH] at h
    exact h

/-- At any positive overlap width, the corner block entry of head `M - 1` of the half-turn
reading is that of head one of the forward reading. -/
theorem ribbon_mate_corner_reflect_window {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    ribbonActualHead (cellProfile (rotate H)).2 p χ.ω.width (span χ.D - 1) 0
        (Fin.last χ.ω.width) =
      ribbonActualHead (cellProfile H).2 p χ.ω.width 1 0 (Fin.last χ.ω.width) := by
  obtain ⟨hp0, hM, hspan, c0, c1, c2, c3⟩ :=
    ribbon_end_cuts_window hF hH hS hχ hch hp ribbon
  have hmid : (span χ.D - 1) * p + p = span χ.D * p := by
    calc (span χ.D - 1) * p + p = (span χ.D - 1 + 1) * p := by rw [Nat.add_mul, one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (by omega)]
  have hpp : p < span χ.D * p := by
    have := Nat.mul_le_mul_right p hM
    omega
  have h := proper_cut_window_corner_reflect (cellProfile H).2 (w := χ.ω.width) hp0 (by omega)
    c0 c1
    (by rw [show Prof.span (cellProfile H).2 - p - χ.ω.width - 1 = (span χ.D - 1) * p - 1 by omega]
        exact c2)
    (by rw [show Prof.span (cellProfile H).2 - p = (span χ.D - 1) * p + χ.ω.width by omega]
        exact c3)
  rw [cellProfile_rotate hH]
  simp only [ribbonActualHead, SkewRestorationClock.Operators.blk, Matrix.of_apply, one_mul,
    Fin.val_last, Fin.val_zero, add_zero]
  have e1 : Prof.span (cellProfile H).2 - p - χ.ω.width = (span χ.D - 1) * p := by omega
  have e2 : Prof.span (cellProfile H).2 - p = (span χ.D - 1) * p + χ.ω.width := by omega
  rw [e1, e2] at h
  exact h.symm

/-! ### Part 3.  Edge readouts on the actual heads -/

/-- The four physical readings of a derivative block have a common paired sum, with the direction
`properDirection n f` taken on each board of the same span. -/
theorem short_paired_pulse_read {n n' : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur) (f : LambdaField⟦X⟧) (a b : ℕ) :
    let obs := fun {k : ℕ} (R : Profile k) =>
      blk (matD (properDirection (Prof.span R) f)
        (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries)) a b 2 1 1
    obs P + obs P.rotate = obs Q + obs Q.rotate := by
  intro obs
  have hd := operator_span_eq_of_schur_eq P Q hs
  have hpair := paired_proper_derivative_blocks_eq P Q hs (properDirection (Prof.span P) f) a b 2
  have read := congrArg (fun T : Matrix (Fin 2) (Fin 2) LambdaField => T 1 1) hpair
  dsimp only at read
  simp only [Matrix.add_apply] at read
  have e1 : properDirection (Prof.span P.rotate) f = properDirection (Prof.span P) f := by
    rw [operator_span_rotate P]
  have e2 : properDirection (Prof.span Q) f = properDirection (Prof.span P) f := by
    rw [hd]
  have e3 : properDirection (Prof.span Q.rotate) f = properDirection (Prof.span P) f := by
    rw [operator_span_rotate Q, hd]
  simp only [obs]
  rw [e1, e2, e3]
  exact read

/-- The half-turned chart of a width-one ribbon has the same period, width and ribbon outer. -/
theorem short_ribbon_rotate_data {χ : Chart} {p : ℕ} (hχ : χ.IsProperLegal)
    (hp : χ.period = p) (hw : χ.ω.width = 1)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    χ.rotate.period = p ∧ χ.rotate.ω.width = 1 ∧ span χ.rotate.D = span χ.D ∧
      ∀ j, j < span χ.rotate.D → heightB χ.rotate.D j = 1 := by
  have hpR : χ.rotate.period = p := chart_turn_period hp
  have hwR : χ.rotate.ω.width = 1 := (MarkedInner.width_rotate χ.ω).trans hw
  have spanR : span χ.rotate.D = span χ.D := span_rotate
  refine ⟨hpR, hwR, spanR, ?_⟩
  intro j hj
  rw [spanR] at hj
  change heightB (rotate χ.D) j = 1
  rw [heightB_rotate_reflect hχ.1 hj]
  exact ribbon _ (by omega)

/-- Exact pivot-input readout at every adjacent pair of actual mate heads. -/
theorem short_ribbon_mate_edge_pivot {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi : i + 1 < span χ.D) :
    let P := (cellProfile H).2
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ p * X)
    blk (matD D Q) ((i + 1) * p) (i * p) 2 1 1 =
      (ribbonActualHead P p 1 1 1 1 - ribbonActualHead P p 1 (i + 1) 1 1) *
          ribbonActualHead P p 1 i 0 1 +
        ribbonActualHead P p 1 1 0 1 *
          (ribbonActualHead P p 1 i 1 1 - ribbonActualHead P p 1 (i + 1) 1 1) := by
  intro P Q D
  have hp0 : 0 < p := by
    have h := (chart_numerics hp.symm hχ).2.2.2.1
    omega
  have hspan : Prof.span P = span χ.D * p + 1 := by
    rw [diagram_profile_operator_span H hH,
      (span_eq_of_cellSchur_eq hF hH hS).symm,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  have hfit : i * p + p + 2 ≤ Prof.span P + 1 := by
    rw [hspan]
    have hmul := Nat.mul_le_mul_right p (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hc0 := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon 0 (by omega)
  have hinput : heightB P.cells (p - 1) = 1 := by
    rw [diagram_profile_height H hH]
    simpa using hc0.2.1
  have hsender : i * p = 0 ∨ heightB P.cells (i * p - 1) = 1 := by
    by_cases hi0 : i = 0
    · left
      simp [hi0]
    · right
      have hc := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (i - 1) (by omega)
      have he : i - 1 + 1 = i := Nat.sub_add_cancel (by omega)
      rw [he] at hc
      rw [diagram_profile_height H hH]
      exact hc.2.1
  have hc := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (i + 1) hi
  have hreceiver : i * p + p + 1 < Prof.span P →
      heightB P.cells (i * p + p + 1) = 1 := by
    intro _
    rw [diagram_profile_height H hH]
    simpa [hw, Nat.add_mul] using hc.1.1
  have he := short_actual_edge_pivot_full P hp0 hfit hinput hsender hreceiver
  simpa [ribbonActualHead, SkewRestorationClock.Operators.blk, Nat.add_mul] using he

/-- The pivot edge expression of one reading at the adjacent heads `i`, `i + 1`. -/
noncomputable def shortPivotEdge {n : ℕ} (P : Profile n) (p i : ℕ) : LambdaField :=
  (ribbonActualHead P p 1 1 1 1 - ribbonActualHead P p 1 (i + 1) 1 1) *
      ribbonActualHead P p 1 i 0 1 +
    ribbonActualHead P p 1 1 0 1 *
      (ribbonActualHead P p 1 i 1 1 - ribbonActualHead P p 1 (i + 1) 1 1)

/-- The paired pivot edge of a width-one mate vanishes at every adjacent pair of heads, whatever
the corners.  The source readings contribute nothing because their terminal diagonals are
stationary. -/
theorem short_ribbon_mate_pivot_identity {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi : i + 1 < span χ.D) :
    shortPivotEdge (cellProfile H).2 p i + shortPivotEdge (cellProfile (rotate H)).2 p i = 0 := by
  obtain ⟨hpR, hwR, spanR, ribbonR⟩ := short_ribbon_rotate_data hχ hp hw ribbon
  have hSR : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  have hiR : i + 1 < span χ.rotate.D := by rw [spanR]; exact hi
  have hs : (cellProfile F).2.schur = (cellProfile H).2.schur := by
    rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH]
    exact hS
  have read := short_paired_pulse_read (cellProfile F).2 (cellProfile H).2 hs
    ((X : LambdaField⟦X⟧) ^ p * X) ((i + 1) * p) (i * p)
  have hF0 := short_ribbon_mate_edge_pivot hF hF rfl hχ hch hp ribbon hw i hi
  have hFR0 := short_ribbon_mate_edge_pivot (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hF) rfl hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR
    i hiR
  have hH0 := short_ribbon_mate_edge_pivot hF hH hS hχ hch hp ribbon hw i hi
  have hHR0 := short_ribbon_mate_edge_pivot (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hH) hSR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR
    i hiR
  dsimp only at read hF0 hFR0 hH0 hHR0
  rw [cellProfile_rotate hF] at hFR0
  rw [cellProfile_rotate hH] at hHR0
  dsimp only at hFR0 hHR0
  rw [hF0, hFR0, hH0, hHR0] at read
  -- source readings vanish
  have st (j : ℕ) (hj : j < span χ.D) :
      ribbonActualHead (cellProfile F).2 p 1 j 1 1 = ribbonActualHead (cellProfile F).2 p 1 0 1 1 :=
    short_ribbon_source_diagonal_stationary hF hχ hch hp ribbon hw j hj
  have stR (j : ℕ) (hj : j < span χ.D) :
      ribbonActualHead (cellProfile (rotate F)).2 p 1 j 1 1 =
        ribbonActualHead (cellProfile (rotate F)).2 p 1 0 1 1 :=
    short_ribbon_source_diagonal_stationary (isConnectedSkew_rotate hF) hχ.rotate
      (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR j (by rw [spanR]; exact hj)
  rw [cellProfile_rotate hF] at stR
  dsimp only at stR
  have hM1 : 1 < span χ.D := by omega
  rw [st 1 hM1, st (i + 1) hi, st i (by omega), stR 1 hM1, stR (i + 1) hi, stR i (by omega)] at read
  rw [cellProfile_rotate hH]
  dsimp only
  unfold shortPivotEdge
  linear_combination -read

/-- The unit-input edge expression of one reading, without the sender-corner term. -/
noncomputable def shortUnitMain {n : ℕ} (P : Profile n) (p i : ℕ) : LambdaField :=
  ribbonActualHead P p 1 (i + 1) 1 1 * (1 - ribbonActualHead P p 1 i 1 1) +
    ribbonActualHead P p 1 1 0 0 *
      (ribbonActualHead P p 1 i 1 1 - ribbonActualHead P p 1 (i + 1) 1 1)

/-- The sender-corner term of the unit-input edge of one reading. -/
noncomputable def shortUnitCorr {n : ℕ} (P : Profile n) (p i : ℕ) : LambdaField :=
  (ribbonActualHead P p 1 1 1 0 - ribbonActualHead P p 1 (i + 1) 1 0) *
    ribbonActualHead P p 1 i 0 1

/-- Exact unit-input readout at every adjacent pair of actual mate heads, in head coordinates. -/
theorem short_ribbon_mate_edge_unit {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi : i + 1 < span χ.D) :
    let P := (cellProfile H).2
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let D := properDirection (Prof.span P) ((X : LambdaField⟦X⟧) ^ p)
    blk (matD D Q) ((i + 1) * p) (i * p) 2 1 1 = shortUnitMain P p i + shortUnitCorr P p i := by
  intro P Q D
  have hp0 : 0 < p := by
    have h := (chart_numerics hp.symm hχ).2.2.2.1
    omega
  have hspan : Prof.span P = span χ.D * p + 1 := by
    rw [diagram_profile_operator_span H hH,
      (span_eq_of_cellSchur_eq hF hH hS).symm,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  have hMp : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p (by omega)
  have he := short_ribbon_mate_edge_bottom_full hF hH hS hχ hch hp ribbon hw i hi
  have h00 : ext Q p p = ribbonActualHead P p 1 1 0 0 := by
    simp [ribbonActualHead, SkewRestorationClock.Operators.blk]
    try rfl
  have h10 : coeff (1 + p) (drive Q (1 : LambdaField⟦X⟧) p) = ribbonActualHead P p 1 1 1 0 := by
    rw [short_drive_one_coeff P (by omega) (by omega)]
    simp [ribbonActualHead, SkewRestorationClock.Operators.blk, add_comm]
    try rfl
  dsimp only at he
  rw [h00, h10] at he
  rw [he]
  unfold shortUnitMain shortUnitCorr
  ring

set_option maxHeartbeats 1000000 in
-- The four readings are rewritten through the half-turn profile indices.
/-- A zero or equal pair of mate corners at the sender gives a zero paired unit edge. -/
theorem short_ribbon_mate_unit_edge_equal_corner {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) (i : ℕ) (hi : i + 1 < span χ.D)
    (heq : ribbonActualHead (cellProfile H).2 p 1 i 0 1 =
      ribbonActualHead (cellProfile (rotate H)).2 p 1 i 0 1) :
    shortUnitMain (cellProfile H).2 p i + shortUnitMain (cellProfile (rotate H)).2 p i = 0 := by
  obtain ⟨hpR, hwR, spanR, ribbonR⟩ := short_ribbon_rotate_data hχ hp hw ribbon
  have hSR : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  have hiR : i + 1 < span χ.rotate.D := by rw [spanR]; exact hi
  have hs : (cellProfile F).2.schur = (cellProfile H).2.schur := by
    rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH]
    exact hS
  have read := short_paired_pulse_read (cellProfile F).2 (cellProfile H).2 hs
    ((X : LambdaField⟦X⟧) ^ p) ((i + 1) * p) (i * p)
  have hF0 := short_ribbon_mate_edge_unit hF hF rfl hχ hch hp ribbon hw i hi
  have hFR0 := short_ribbon_mate_edge_unit (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hF) rfl hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR
    i hiR
  have hH0 := short_ribbon_mate_edge_unit hF hH hS hχ hch hp ribbon hw i hi
  have hHR0 := short_ribbon_mate_edge_unit (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hH) hSR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR
    i hiR
  dsimp only at read hF0 hFR0 hH0 hHR0
  rw [cellProfile_rotate hF] at hFR0
  rw [cellProfile_rotate hH] at hHR0
  dsimp only at hFR0 hHR0
  rw [hF0, hFR0, hH0, hHR0] at read
  -- stationary source diagonals
  have st (j : ℕ) (hj : j < span χ.D) :
      ribbonActualHead (cellProfile F).2 p 1 j 1 1 = ribbonActualHead (cellProfile F).2 p 1 0 1 1 :=
    short_ribbon_source_diagonal_stationary hF hχ hch hp ribbon hw j hj
  have stR (j : ℕ) (hj : j < span χ.D) :
      ribbonActualHead (cellProfile (rotate F)).2 p 1 j 1 1 =
        ribbonActualHead (cellProfile (rotate F)).2 p 1 0 1 1 :=
    short_ribbon_source_diagonal_stationary (isConnectedSkew_rotate hF) hχ.rotate
      (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR j (by rw [spanR]; exact hj)
  rw [cellProfile_rotate hF] at stR
  dsimp only at stR
  have hM1 : 1 < span χ.D := by omega
  -- binary source diagonals
  have bu := (short_ribbon_mate_head_cases hF hF rfl hχ hch hp ribbon hw 1 (by omega) hM1).1
  have buR := (short_ribbon_mate_head_cases (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hF) rfl hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR
    1 (by omega) (by rw [spanR]; exact hM1)).1
  rw [cellProfile_rotate hF] at buR
  dsimp only at bu buR
  -- paired lower-left entries
  have hlow (j : ℕ) :
      ribbonActualHead (cellProfile F).2 p 1 j 1 0 +
          ribbonActualHead (cellProfile (rotate F)).2 p 1 j 1 0 =
        ribbonActualHead (cellProfile H).2 p 1 j 1 0 +
          ribbonActualHead (cellProfile (rotate H)).2 p 1 j 1 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) LambdaField => A 1 0)
      (ribbon_mate_paired_heads (p := p) (w := 1) hF hH hS j)
    simpa only [Matrix.add_apply] using h
  have hl1 := hlow 1
  have hlk := hlow (i + 1)
  rw [cellProfile_rotate hF, cellProfile_rotate hH] at hl1 hlk
  dsimp only at hl1 hlk
  -- the four corners agree
  have hcorner : ribbonActualHead (cellProfile F).2 p 1 i 0 1 =
        ribbonActualHead (cellProfile H).2 p 1 i 0 1 ∧
      ribbonActualHead (cellProfile (rotate F)).2 p 1 i 0 1 =
        ribbonActualHead (cellProfile H).2 p 1 i 0 1 := by
    by_cases hi0 : i = 0
    · subst i
      have e1 := ribbon_initial_head_row_zero (cellProfile F).2 p 1 1
      have e2 := ribbon_initial_head_row_zero (cellProfile (rotate F)).2 p 1 1
      have e3 := ribbon_initial_head_row_zero (cellProfile H).2 p 1 1
      exact ⟨e1.trans e3.symm, e2.trans e3.symm⟩
    · have hc := ribbon_mate_internal_corner_unordered hF hH hS hχ hch hp ribbon
        (by omega) i (by omega) (by omega)
      dsimp only at hc
      have last : Fin.last 1 = (1 : Fin 2) := by decide
      rw [hw, last] at hc
      rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨ha, hb.trans heq.symm⟩
      · exact ⟨ha.trans heq.symm, hb⟩
  rw [cellProfile_rotate hF] at hcorner
  rw [cellProfile_rotate hH] at heq ⊢
  dsimp only at hcorner heq ⊢
  have hu : ribbonActualHead (cellProfile F).2 p 1 0 1 1 *
      (1 - ribbonActualHead (cellProfile F).2 p 1 0 1 1) = 0 := by
    rcases bu with h | h <;> rw [h] <;> ring
  have huR : ribbonActualHead (cellProfile F).2.rotate p 1 0 1 1 *
      (1 - ribbonActualHead (cellProfile F).2.rotate p 1 0 1 1) = 0 := by
    rcases buR with h | h <;> rw [h] <;> ring
  unfold shortUnitMain shortUnitCorr at read
  unfold shortUnitMain
  rw [st (i + 1) hi, st i (by omega), stR (i + 1) hi, stR i (by omega)] at read
  rw [hcorner.1, hcorner.2, ← heq] at read
  linear_combination (-1 : LambdaField) * read + hu + huR +
      ribbonActualHead (cellProfile H).2 p 1 i 0 1 * hl1 -
        ribbonActualHead (cellProfile H).2 p 1 i 0 1 * hlk

/-! ### Part 4.  Reflection of the end heads -/

/-- A zero corner at a head between the transferred outer cuts is an inner cut. -/
theorem short_cut_of_corner_zero {n a : ℕ} (P : Profile n)
    (ha : 0 < a) (hb : a + 1 < Prof.span P)
    (left : heightB P.cells (a - 1) = 1) (right : heightB P.cells (a + 1) = 1)
    (hz : blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a a 2 0 1 = 0) :
    heightB P.cells a = 1 := by
  let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
  let r : Fin (Prof.span P + 1) := ⟨a, by omega⟩
  let c : Fin (Prof.span P + 1) := ⟨a + 1, by omega⟩
  have he : Q r c = 0 := by
    change ext Q a (a + 1) = 0 at hz
    exact (ext_fin Q r c).symm.trans hz
  have hbt := (closedWord_wordX_wordY P.isConnectedSkew_cells)
  have hspan : span P.cells = Prof.span P := by
    simpa [Prof.span] using congrArg Int.toNat P.span_cells
  have ht : 0 < heightB P.cells a := hbt.height_pos _ (by omega)
  by_contra hn
  have hp : ∀ k, r.val ≤ k → k < c.val → 1 < heightB P.cells k := by
    intro j hj hj'
    have heq : j = a := by change a ≤ j at hj; change j < a + 1 at hj'; omega
    rw [heq]
    omega
  have hr : r.val = a := rfl
  have hc : c.val = a + 1 := rfl
  have hCorner := proper_component_corner_law P r c ha (Fin.lt_def.mpr (by omega)) hb left right hp
  have hEQ := proper_inverse_eq_projection_at_maximal_crossing P (p := a) (r := r) (c := c)
    (by omega) (by change a < a + 1; omega) (by
      intro i j hi hj hf
      by_cases hil : i.val < a
      · exact proper_proj_crossing_zero P (p := a - 1) (by omega) left (by omega) (by omega)
      · have hji : a + 1 < j.val := by omega
        exact proper_proj_crossing_zero P hb right (by omega) hji)
  obtain ⟨k, R, hR, hχ⟩ := hCorner
  have hnz : coeff (Prof.span R) (valueV (Prof.span R) (Prof.properPaddedInverse R) jtSeries) ≠ 0 :=
    (borderChi_eq_coeff (H := jtSeries) (Prof.properPaddedInverse R)) ▸
      Prof.borderChi_properPaddedInverse_ne_zero R
  rw [hEQ] at hχ
  change Q r c = _ at hχ
  rw [he] at hχ
  exact (inv_ne_zero hnz) hχ.symm

/-- The transferred cuts around heads one and `M - 1` of a width-one mate, in profile form. -/
theorem short_ribbon_end_cuts {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) :
    let P := (cellProfile H).2
    let M := span χ.D
    0 < p ∧ 2 ≤ M ∧ Prof.span P = M * p + 1 ∧
      heightB P.cells (p - 1) = 1 ∧ heightB P.cells (p + 1) = 1 ∧
      heightB P.rotate.cells ((M - 1) * p - 1) = 1 ∧
      heightB P.rotate.cells ((M - 1) * p + 1) = 1 := by
  intro P M
  have hp0 : 0 < p := by
    have h := (chart_numerics hp.symm hχ).2.2.2.1
    omega
  have hM : 2 ≤ M := (chart_numerics hp.symm hχ).2.2.1
  have hspan : Prof.span P = M * p + 1 := by
    rw [diagram_profile_operator_span H hH,
      (span_eq_of_cellSchur_eq hF hH hS).symm,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1, hw]
  have c0 := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon 0 (by omega)
  have c1 := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon 1 (by omega)
  have c2 := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (M - 2) (by omega)
  have c3 := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (M - 1) (by omega)
  refine ⟨hp0, hM, hspan, ?_, ?_, ?_, ?_⟩
  · rw [diagram_profile_height H hH]
    simpa using c0.2.1
  · rw [diagram_profile_height H hH]
    simpa [hw] using c1.1.1
  · have e : M - 2 + 1 = M - 1 := by omega
    rw [e] at c2
    have h := diagram_profile_height (rotate H) (isConnectedSkew_rotate hH) ((M - 1) * p - 1)
    rw [c2.2.2, cellProfile_rotate hH] at h
    exact h
  · rw [hw] at c3
    have h := diagram_profile_height (rotate H) (isConnectedSkew_rotate hH) ((M - 1) * p + 1)
    rw [c3.1.2, cellProfile_rotate hH] at h
    exact h

/-- The corner of head `M - 1` of the half-turn reading is the corner of head one of the forward
reading. -/
theorem short_ribbon_mate_corner_reflect_one {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) :
    ribbonActualHead (cellProfile (rotate H)).2 p 1 (span χ.D - 1) 0 1 =
      ribbonActualHead (cellProfile H).2 p 1 1 0 1 := by
  obtain ⟨hp0, hM, hspan, c0, c1, c2, c3⟩ :=
    short_ribbon_end_cuts hF hH hS hχ hch hp ribbon hw
  have hmid : (span χ.D - 1) * p + p = span χ.D * p := by
    calc (span χ.D - 1) * p + p = (span χ.D - 1 + 1) * p := by rw [Nat.add_mul, one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (by omega)]
  have hpp : p < span χ.D * p := by
    have := Nat.mul_le_mul_right p hM
    omega
  have h := proper_cut_corner_reflect (cellProfile H).2 hp0 (by omega) c0 c1
    (by rw [show Prof.span (cellProfile H).2 - p - 2 = (span χ.D - 1) * p - 1 by omega]; exact c2)
    (by rw [show Prof.span (cellProfile H).2 - p = (span χ.D - 1) * p + 1 by omega]; exact c3)
  rw [cellProfile_rotate hH]
  simp only [ribbonActualHead, SkewRestorationClock.Operators.blk, Matrix.of_apply, one_mul]
  have e1 : Prof.span (cellProfile H).2 - p - 1 = (span χ.D - 1) * p := by omega
  have e2 : Prof.span (cellProfile H).2 - p = (span χ.D - 1) * p + 1 := by omega
  rw [e1, e2] at h
  simpa using h.symm

/-- The corner of head `M - 1` of the forward reading is the corner of head one of the half-turn
reading. -/
theorem short_ribbon_mate_corner_reflect_two {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) :
    ribbonActualHead (cellProfile H).2 p 1 (span χ.D - 1) 0 1 =
      ribbonActualHead (cellProfile (rotate H)).2 p 1 1 0 1 := by
  obtain ⟨hpR, hwR, spanR, ribbonR⟩ := short_ribbon_rotate_data hχ hp hw ribbon
  have hSR : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  have h := short_ribbon_mate_corner_reflect_one (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hH) hSR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR
  rw [rotate_rotate, spanR] at h
  exact h

/-- When the corners of head one and of the reflected head vanish, the first diagonal of head one
is the terminal diagonal of head `M - 1` of the half-turn reading. -/
theorem short_ribbon_mate_diag_reflect_one {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1)
    (hz1 : ribbonActualHead (cellProfile H).2 p 1 1 0 1 = 0)
    (hz2 : ribbonActualHead (cellProfile (rotate H)).2 p 1 (span χ.D - 1) 0 1 = 0) :
    ribbonActualHead (cellProfile H).2 p 1 1 0 0 =
      ribbonActualHead (cellProfile (rotate H)).2 p 1 (span χ.D - 1) 1 1 := by
  obtain ⟨hp0, hM, hspan, c0, c1, c2, c3⟩ :=
    short_ribbon_end_cuts hF hH hS hχ hch hp ribbon hw
  have hmid : (span χ.D - 1) * p + p = span χ.D * p := by
    calc (span χ.D - 1) * p + p = (span χ.D - 1 + 1) * p := by rw [Nat.add_mul, one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (by omega)]
  have hpp : p < span χ.D * p := by
    have := Nat.mul_le_mul_right p hM
    omega
  have hMp : 0 < (span χ.D - 1) * p := Nat.mul_pos (by omega) hp0
  have hcut1 : heightB (cellProfile H).2.cells p = 1 := by
    apply short_cut_of_corner_zero (cellProfile H).2 hp0 (by omega) c0 c1
    simpa [ribbonActualHead] using hz1
  rw [cellProfile_rotate hH] at hz2
  dsimp only at hz2
  have hrot : Prof.span (cellProfile H).2.rotate = Prof.span (cellProfile H).2 :=
    operator_span_rotate _
  have hcut2 : heightB (cellProfile H).2.rotate.cells ((span χ.D - 1) * p) = 1 := by
    apply short_cut_of_corner_zero (cellProfile H).2.rotate hMp (by omega) c2 c3
    simpa [ribbonActualHead] using hz2
  have h := short_actual_reflected_singleton (cellProfile H).2 hp0 (by omega) c0 hcut1
    (by rw [show Prof.span (cellProfile H).2 - p - 1 = (span χ.D - 1) * p by omega]; exact hcut2)
    (by rw [show Prof.span (cellProfile H).2 - p = (span χ.D - 1) * p + 1 by omega]; exact c3)
  rw [cellProfile_rotate hH]
  simp only [ribbonActualHead, SkewRestorationClock.Operators.blk, Matrix.of_apply, one_mul]
  have e2 : Prof.span (cellProfile H).2 - p = (span χ.D - 1) * p + 1 := by omega
  rw [e2] at h
  simpa [SkewRestorationClock.Operators.blk] using h

/-- The mirror of `short_ribbon_mate_diag_reflect_one`: the first diagonal of head one of the
half-turn reading is the terminal diagonal of head `M - 1` of the forward reading. -/
theorem short_ribbon_mate_diag_reflect_two {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1)
    (hz1 : ribbonActualHead (cellProfile (rotate H)).2 p 1 1 0 1 = 0)
    (hz2 : ribbonActualHead (cellProfile H).2 p 1 (span χ.D - 1) 0 1 = 0) :
    ribbonActualHead (cellProfile (rotate H)).2 p 1 1 0 0 =
      ribbonActualHead (cellProfile H).2 p 1 (span χ.D - 1) 1 1 := by
  obtain ⟨hpR, hwR, spanR, ribbonR⟩ := short_ribbon_rotate_data hχ hp hw ribbon
  have hSR : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  have h := short_ribbon_mate_diag_reflect_one (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hH) hSR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR
    hz1 (by rw [rotate_rotate, spanR]; exact hz2)
  rw [rotate_rotate, spanR] at h
  exact h

/-! ### Part 5.  Stationarity and restoration -/

set_option maxHeartbeats 1000000 in
-- Eight hypotheses of the scalar chain are produced from the four readings.
/-- Both terminal diagonals of a width-one ribbon mate are stationary, whatever the spanning
pattern of its heads. -/
theorem short_ribbon_mate_diagonals_stationary {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : χ.ω.width = 1) :
    ∀ i, 0 < i → i < span χ.D →
      ribbonActualHead (cellProfile H).2 p 1 i 1 1 = ribbonActualHead (cellProfile H).2 p 1 0 1 1 ∧
      ribbonActualHead (cellProfile (rotate H)).2 p 1 i 1 1 =
        ribbonActualHead (cellProfile (rotate H)).2 p 1 0 1 1 := by
  obtain ⟨hpR, hwR, spanR, ribbonR⟩ := short_ribbon_rotate_data hχ hp hw ribbon
  have hSR : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  have hM : 2 ≤ span χ.D := (chart_numerics hp.symm hχ).2.2.1
  have headsF (j : ℕ) (hj0 : 0 < j) (hj : j < span χ.D) :=
    short_ribbon_mate_head_cases hF hH hS hχ hch hp ribbon hw j hj0 hj
  have headsR (j : ℕ) (hj0 : 0 < j) (hj : j < span χ.D) :=
    short_ribbon_mate_head_cases (isConnectedSkew_rotate hF) (isConnectedSkew_rotate hH) hSR
      hχ.rotate (TwoRoots.chart_rotate hχ hch) hpR ribbonR hwR j hj0 (by rw [spanR]; exact hj)
  have stat (j : ℕ) (hj0 : 0 < j) (hj : j < span χ.D)
      (hne : ribbonActualHead (cellProfile H).2 p 1 j 0 1 ≠ 0 ∨
        ribbonActualHead (cellProfile (rotate H)).2 p 1 j 0 1 ≠ 0) :=
    short_ribbon_mate_pair_spanning_stationary hF hH hS hχ hch hp ribbon hw j hj0 hj hne
  have bx0 := (headsF 1 (by omega) (by omega)).1
  have by0 := (headsR 1 (by omega) (by omega)).1
  have bx (j : ℕ) (hj : j < span χ.D) :
      ribbonActualHead (cellProfile H).2 p 1 j 1 1 = 0 ∨
        ribbonActualHead (cellProfile H).2 p 1 j 1 1 = 1 := by
    by_cases hj0 : j = 0
    · subst hj0; exact bx0
    · rcases (headsF j (by omega) hj).2 with ⟨_, _, hb⟩ | ⟨hne, _⟩
      · exact hb
      · rw [(stat j (by omega) hj (Or.inl hne)).1]; exact bx0
  have byy (j : ℕ) (hj : j < span χ.D) :
      ribbonActualHead (cellProfile (rotate H)).2 p 1 j 1 1 = 0 ∨
        ribbonActualHead (cellProfile (rotate H)).2 p 1 j 1 1 = 1 := by
    by_cases hj0 : j = 0
    · subst hj0; exact by0
    · rcases (headsR j (by omega) hj).2 with ⟨_, _, hb⟩ | ⟨hne, _⟩
      · exact hb
      · have hne' : ribbonActualHead (cellProfile (rotate H)).2 p 1 j 0 1 ≠ 0 := hne
        rw [(stat j (by omega) hj (Or.inr hne')).2]; exact by0
  -- the first diagonals of head one
  have bz : ribbonActualHead (cellProfile H).2 p 1 1 0 0 = 0 ∨
      ribbonActualHead (cellProfile H).2 p 1 1 0 0 = 1 := by
    rcases (headsF 1 (by omega) (by omega)).2 with ⟨_, hb, _⟩ | ⟨hne, hsum⟩
    · exact hb
    · have hst := (stat 1 (by omega) (by omega) (Or.inl hne)).1
      have e : ribbonActualHead (cellProfile H).2 p 1 1 0 0 =
          1 - ribbonActualHead (cellProfile H).2 p 1 0 1 1 := by
        rw [← hst]; linear_combination hsum
      rw [e]
      rcases bx0 with h | h <;> rw [h] <;> norm_num
  have bzr : ribbonActualHead (cellProfile (rotate H)).2 p 1 1 0 0 = 0 ∨
      ribbonActualHead (cellProfile (rotate H)).2 p 1 1 0 0 = 1 := by
    rcases (headsR 1 (by omega) (by omega)).2 with ⟨_, hb, _⟩ | ⟨hne, hsum⟩
    · exact hb
    · have hne' : ribbonActualHead (cellProfile (rotate H)).2 p 1 1 0 1 ≠ 0 := hne
      have hst := (stat 1 (by omega) (by omega) (Or.inr hne')).2
      have e : ribbonActualHead (cellProfile (rotate H)).2 p 1 1 0 0 =
          1 - ribbonActualHead (cellProfile (rotate H)).2 p 1 0 1 1 := by
        rw [← hst]; linear_combination hsum
      rw [e]
      rcases by0 with h | h <;> rw [h] <;> norm_num
  have key := short_mixed_binary_chain_stationary (span χ.D) hM
    (fun j => ribbonActualHead (cellProfile H).2 p 1 j 1 1)
    (fun j => ribbonActualHead (cellProfile (rotate H)).2 p 1 j 1 1)
    (fun j => ribbonActualHead (cellProfile H).2 p 1 j 0 1)
    (fun j => ribbonActualHead (cellProfile (rotate H)).2 p 1 j 0 1)
    (ribbonActualHead (cellProfile H).2 p 1 1 0 0)
    (ribbonActualHead (cellProfile (rotate H)).2 p 1 1 0 0)
    (fun j hj => bx j hj) (fun j hj => byy j hj) bz bzr
    (fun j hj => short_ribbon_mate_paired_diagonal_stationary hF hH hS hχ hch hp ribbon hw j hj)
    ⟨ribbon_initial_head_row_zero _ p 1 1, ribbon_initial_head_row_zero _ p 1 1⟩
    (fun j hj0 hj hne => stat j hj0 hj hne)
    ⟨fun hne => by
        rcases (headsF 1 (by omega) (by omega)).2 with ⟨h, _⟩ | ⟨_, hsum⟩
        · exact absurd h hne
        · exact hsum,
      fun hne => by
        rcases (headsR 1 (by omega) (by omega)).2 with ⟨h, _⟩ | ⟨_, hsum⟩
        · exact absurd h hne
        · exact hsum⟩
    (fun j hj heq => by
      have h := short_ribbon_mate_unit_edge_equal_corner hF hH hS hχ hch hp ribbon hw j hj heq
      unfold shortUnitMain at h
      exact h)
    (fun j hj => by
      have h := short_ribbon_mate_pivot_identity hF hH hS hχ hch hp ribbon hw j hj
      unfold shortPivotEdge at h
      exact h)
    ⟨(short_ribbon_mate_corner_reflect_one hF hH hS hχ hch hp ribbon hw),
      (short_ribbon_mate_corner_reflect_two hF hH hS hχ hch hp ribbon hw)⟩
    (fun h1 h2 h3 h4 =>
      ⟨short_ribbon_mate_diag_reflect_one hF hH hS hχ hch hp ribbon hw h1 h4,
        short_ribbon_mate_diag_reflect_two hF hH hS hχ hch hp ribbon hw h2 h3⟩)
  exact key

/-- A width-one ribbon with at most one private site per period restores on every Schur mate,
whatever the spanning pattern of its internal head pairs. -/
theorem restore_short_ribbon {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (hw : χ.ω.width = 1) (hlen : p - χ.ω.width - 1 ≤ 1)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    (diagramVariesSet H p).card = 2 ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
        ψ.ω.width = χ.ω.width ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p + χ.ω.width ∧
        2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card :=
  restore_short_ribbon_of_diagonals hF hH hS hχ hch hp hw hlen ribbon
    (short_ribbon_mate_diagonals_stationary hF hH hS hχ hch hp ribbon hw)

/-- The connected class of a short width-one ribbon is its prescribed marked fiber.  The only
possible pitches are two and three. -/
theorem short_ribbon_fiber_class_eq {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hw : χ.ω.width = 1)
    (hlen : p - χ.ω.width - 1 ≤ 1)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hp2 := (chart_numerics hp.symm hχ).2.1
  have prime : p.Prime := by
    have h : p = 2 ∨ p = 3 := by omega
    rcases h with rfl | rfl <;> decide
  apply prime_pitch_fiber_class_eq prime hχ hp
  intro H hH
  have hF := hχ.2.2.2.isConnectedSkew_compose hχ.1
  obtain ⟨_, ψ, hψ, hψH, hψp, _⟩ := restore_short_ribbon hF hH.1 hH.2.symm hχ
    ⟨0, translate_zero.symm⟩ hp hw hlen ribbon
  exact ⟨ψ, hψ, hψH, hψp⟩

end SkewRestorationTensor
