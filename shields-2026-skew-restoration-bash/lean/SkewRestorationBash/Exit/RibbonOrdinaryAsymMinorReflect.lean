/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymTurnAlgebra
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkJacobi

/-!
# The embedded minor inverse and the half-turn

Deleting one row flag and one column flag of a board changes its embedded inverse by a rank-one
matrix supported on the positions of the deleted flags.  The half-turn of that matrix is the same
operation on the half-turn of the embedded inverse, at the reflected positions.
-/

open scoped Matrix

namespace SkewRestorationBash

section Minor

variable {ι s K : Type*} [Fintype ι] [DecidableEq ι] [Fintype s] [DecidableEq s] [Field K]

/-- The embedded inverse of a board with the output position `u` and the input position `v`
deleted, as a matrix over the positions. -/
noncomputable def xyMinor (P : Matrix ι ι K) (u v : ι) : Matrix ι ι K :=
  P - (P u v)⁻¹ • Matrix.vecMulVec (fun a => P a v) (fun b => P u b)

/-- **The embedded minor inverse is the rank-one update of the embedded inverse.** -/
theorem embedded_minor_eq_xyMinor (r c : s ↪ ι) (V : Matrix s s K) (t bot : s)
    (hne : V bot t ≠ 0) :
    embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot) =
      xyMinor (embeddedNegativeInverse r c V) (c bot) (r t) := by
  have hcb : embeddedNegativeInverse r c V (c bot) (r t) = -V bot t := embed_apply_flags r c V bot t
  have hne' : embeddedNegativeInverse r c V (c bot) (r t) ≠ 0 := by
    rw [hcb]; exact neg_ne_zero.mpr hne
  ext a b
  simp only [xyMinor, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  by_cases ha : ∃ j, j ≠ bot ∧ c j = a
  · obtain ⟨j, hj, rfl⟩ := ha
    by_cases hb : ∃ i, i ≠ t ∧ r i = b
    · obtain ⟨i, hi, rfl⟩ := hb
      have e1 := embed_apply_flags (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)
        ⟨j, hj⟩ ⟨i, hi⟩
      have e2 := embed_apply_flags r c V j i
      have e3 := embed_apply_flags r c V j t
      have e4 := embed_apply_flags r c V bot i
      change embeddedNegativeInverse (rowsWithout r t) (colsWithout c bot) (minorInverse V t bot)
        (c j) (r i) = _ at e1
      rw [e1, e2, e3, e4, hcb]
      simp only [minorInverse, Matrix.of_apply]
      field_simp
      ring
    · have hb' : b ∉ Set.range (rowsWithout r t) := by
        rintro ⟨⟨i, hi⟩, rfl⟩
        exact hb ⟨i, hi, rfl⟩
      rw [embed_apply_not_row _ _ _ _ hb']
      by_cases hbr : b ∈ Set.range r
      · obtain ⟨i, rfl⟩ := hbr
        have hit : i = t := by
          by_contra h; exact hb ⟨i, h, rfl⟩
        subst hit
        rw [hcb, embed_apply_flags r c V j i]
        field_simp
        ring
      · simp [embed_apply_not_row _ _ _ _ hbr]
  · have ha2 : a ∉ Set.range (colsWithout c bot) := by
      rintro ⟨⟨j, hj⟩, rfl⟩
      exact ha ⟨j, hj, rfl⟩
    rw [embed_apply_not_col _ _ _ ha2]
    by_cases hac : a ∈ Set.range c
    · obtain ⟨j, rfl⟩ := hac
      have hjb : j = bot := by
        by_contra h; exact ha ⟨j, h, rfl⟩
      subst hjb
      by_cases hbr : b ∈ Set.range r
      · obtain ⟨i, rfl⟩ := hbr
        rw [hcb, embed_apply_flags r c V j i]
        field_simp
        ring
      · simp [embed_apply_not_row _ _ _ _ hbr]
    · simp [embed_apply_not_col _ _ _ hac]

end Minor

section Reflect

variable {n : ℕ} {K : Type*} [Field K]

/-- **The half-turn of the minor is the minor of the half-turn at the reflected positions.** -/
theorem wturn_xyMinor (P : Matrix (Fin n) (Fin n) K) (u v : Fin n) :
    wturn (xyMinor P u v) = xyMinor (wturn P) v.rev u.rev := by
  ext a b
  simp only [xyMinor, wturn_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Fin.rev_rev]
  ring

end Reflect

section TwoRow

variable {K : Type*} [Field K] {w : ℕ}

/-- **Two row-zero rank-one gaps exchanged by the conjugated half-turn.**  If the half-turn of
`e₀ ⊗ z` is the conjugate of `e₀ ⊗ z'` in a lower Toeplitz gauge, then `z` is a multiple of the
reversed gauge series, with multiplier the last entry of `z'`. -/
theorem rank_one_turn_two (b : ℕ → K) (hb : b 0 = 1)
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ)
    (hGv : G.val = Shields.toeplitzLower b (w + 1)) (z z' : Fin (w + 1) → K)
    (h : wturn (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) z) =
      G.val * Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) z' * G⁻¹.val) :
    ∀ k : Fin (w + 1), z k = z' (Fin.last w) * b (w - k.val) := by
  have h2 : wturn (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) z) * G.val =
      G.val * Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) z' := by
    rw [h, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have key : ∀ (a j : Fin (w + 1)), z a.rev * b (w - j.val) = b a.val * z' j := by
    intro a j
    have e := congrFun (congrFun h2 a) j
    simp only [Matrix.mul_apply, wturn_apply, Matrix.vecMulVec_apply, hGv,
      Shields.toeplitzLower_apply] at e
    rw [Finset.sum_eq_single (Fin.last w)] at e
    · rw [Finset.sum_eq_single (0 : Fin (w + 1))] at e
      · simp only [Fin.rev_last, Pi.single_eq_same, one_mul, Fin.val_last, Fin.val_zero,
          Nat.zero_le, if_true, Nat.sub_zero] at e
        rw [if_pos (by have := j.isLt; omega)] at e
        simpa [mul_comm] using e
      · intro c _ hc
        simp [Pi.single_apply, hc]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro c _ hc
      have : c.rev ≠ 0 := fun h0 => hc (by
        have := congrArg Fin.rev h0
        simpa using this)
      simp [Pi.single_apply, this]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  intro k
  have h3 := key k.rev (Fin.last w)
  simp only [Fin.rev_rev, Fin.val_last, Nat.sub_self, hb, mul_one, Fin.val_rev] at h3
  have hk : (w + 1 - (k.val + 1)) = w - k.val := by omega
  rw [hk] at h3
  rw [h3, mul_comm]

end TwoRow

section Gap

variable {K : Type*} [Field K] {w : ℕ}

/-- **The e₀-gaps of the minor and of its half-turn force the gap row to be a multiple of the
reversed product series.**  The gap of the forward minor against the live band is `e₀ ⊗ z`, and
the gap of the turned minor (the half-turn of the minor, at the reflected positions) against the
turned live band is `e₀ ⊗ z'`; then `z k = z' last · b (w − k)` with `b` the product of the two
gauge series. -/
theorem minor_gap_rev_b {a a' : ℕ → K} (ha : a 0 = 1) (ha' : a' 0 = 1)
    (P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u v : Fin (w + 1))
    (z z' : Fin (w + 1) → K)
    (hf : normalizedInverse (toeplitzGaugeUnit (w + 1) ha) (xyMinor P u v) -
        normalizedInverse (toeplitzGaugeUnit (w + 1) ha) P =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) z)
    (ht : normalizedInverse (toeplitzGaugeUnit (w + 1) ha') (xyMinor (wturn P) v.rev u.rev) -
        normalizedInverse (toeplitzGaugeUnit (w + 1) ha') (wturn P) =
      Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) z') :
    ∀ k : Fin (w + 1), z k = z' (Fin.last w) * Shields.convCoeff a a' (w - k.val) := by
  set Gf := toeplitzGaugeUnit (w + 1) ha with hGf
  set Gt := toeplitzGaugeUnit (w + 1) ha' with hGt
  have tE := turn_relation_single ha ha' (xyMinor P u v)
    (normalizedInverse Gf (xyMinor P u v))
    (normalizedInverse Gt (xyMinor (wturn P) v.rev u.rev)) rfl (by rw [wturn_xyMinor])
  have tP := turn_relation_single ha ha' P (normalizedInverse Gf P) (normalizedInverse Gt (wturn P))
    rfl rfl
  have hrel : Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) z' =
      (Gf * Gt)⁻¹.val * wturn (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) z) *
        (Gf * Gt).val := by
    rw [← ht, ← hf, tE, tP, wturn_sub]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    rfl
  have hGv : (Gf * Gt).val = Shields.toeplitzLower (Shields.convCoeff a a') (w + 1) := by
    rw [Units.val_mul]
    change Shields.toeplitzLower _ _ * Shields.toeplitzLower _ _ = _
    exact Shields.toeplitzLower_mul _ _ _
  have hb : Shields.convCoeff a a' 0 = 1 := by simp [Shields.convCoeff, ha, ha']
  refine rank_one_turn_two (Shields.convCoeff a a') hb (Gf * Gt) hGv z z' ?_
  rw [hrel]
  have h1 : (Gf * Gt).val * (Gf * Gt)⁻¹.val = 1 := Units.mul_inv _
  have h2 : (Gf * Gt)⁻¹.val * (Gf * Gt).val = 1 := Units.inv_mul _
  calc _ = ((Gf * Gt).val * (Gf * Gt)⁻¹.val) *
        wturn (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) z) *
        ((Gf * Gt).val * (Gf * Gt)⁻¹.val) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

end Gap

end SkewRestorationBash
