/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkEmbed
import SkewRestorationBash.Exit.RibbonOrdinaryAsymZeroLiveNorm

/-!
# The half-turn of a matrix: transposition across the anti-diagonal

The half-turn `wturn A = J Aᵀ J` commutes with products in reverse order, fixes lower Toeplitz
matrices, turns an embedded inverse into the embedded inverse of the transposed reflected board,
and turns a gauge-normalized matrix into the matrix conjugated by the inverse gauge.
-/

open scoped Matrix

namespace SkewRestorationBash

/-- The half-turn `J Aᵀ J`. -/
def wturn {R : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  A.transpose.submatrix Fin.revPerm Fin.revPerm

section Turn

variable {R : Type*} {n : ℕ}

theorem wturn_apply (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    wturn A i j = A j.rev i.rev := rfl

theorem wturn_wturn (A : Matrix (Fin n) (Fin n) R) : wturn (wturn A) = A := by
  ext i j
  simp [wturn_apply]

theorem wturn_mul [CommRing R] (A B : Matrix (Fin n) (Fin n) R) :
    wturn (A * B) = wturn B * wturn A := by
  simp only [wturn, Matrix.transpose_mul, Matrix.submatrix_mul_equiv]

theorem wturn_one [CommRing R] : wturn (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [wturn_apply, Matrix.one_apply]
  · have h' : ¬ j = i := fun e => h e.symm
    simp [wturn_apply, Matrix.one_apply, h, h']

theorem wturn_sub [CommRing R] (A B : Matrix (Fin n) (Fin n) R) :
    wturn (A - B) = wturn A - wturn B := by
  ext i j
  simp [wturn_apply]

theorem wturn_toeplitz [CommRing R] (a : ℕ → R) :
    wturn (Shields.toeplitzLower a n) = Shields.toeplitzLower a n := by
  ext i j
  simp only [wturn_apply, Shields.toeplitzLower_apply, Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : (j : ℕ) ≤ i
  · rw [if_pos (by omega), if_pos h]
    congr 1
    omega
  · rw [if_neg (by omega), if_neg h]

/-- The half-turn fixes a Toeplitz gauge and its inverse. -/
theorem wturn_gauge_inv [CommRing R] {a : ℕ → R} (ha : a 0 = 1) :
    wturn (toeplitzGaugeUnit n ha)⁻¹.val = (toeplitzGaugeUnit n ha)⁻¹.val := by
  set G := toeplitzGaugeUnit n ha with hG
  have hGv : G.val = Shields.toeplitzLower a n := rfl
  have h1 : wturn G⁻¹.val * G.val = 1 := by
    have := congrArg wturn (Units.mul_inv G)
    rw [wturn_mul, wturn_one] at this
    rwa [hGv, wturn_toeplitz] at this
    all_goals first | exact this | (rw [← hGv] at this; exact this)
  calc wturn G⁻¹.val = wturn G⁻¹.val * (G.val * G⁻¹.val) := by rw [Units.mul_inv, Matrix.mul_one]
    _ = (wturn G⁻¹.val * G.val) * G⁻¹.val := by rw [Matrix.mul_assoc]
    _ = G⁻¹.val := by rw [h1, Matrix.one_mul]

/-- The half-turn of a normalized matrix. -/
theorem wturn_normalized [CommRing R] {a : ℕ → R} (ha : a 0 = 1)
    (P : Matrix (Fin n) (Fin n) R) :
    wturn (normalizedInverse (toeplitzGaugeUnit n ha) P) =
      (toeplitzGaugeUnit n ha).val * wturn P * (toeplitzGaugeUnit n ha)⁻¹.val := by
  have hGv : (toeplitzGaugeUnit n ha).val = Shields.toeplitzLower a n := rfl
  unfold normalizedInverse
  rw [wturn_mul, wturn_mul, wturn_gauge_inv ha, hGv, wturn_toeplitz, ← Matrix.mul_assoc]

end Turn

section Embedded

variable {ι s K : Type*} [Field K] [Fintype s] [DecidableEq s] {n : ℕ}

/-- The half-turn of an embedded inverse is the embedded inverse of the transposed, reflected
board. -/
theorem wturn_embedded (r c : s ↪ Fin n) (V : Matrix s s K) :
    wturn (embeddedNegativeInverse r c V) =
      embeddedNegativeInverse (c.trans Fin.revPerm.toEmbedding)
        (r.trans Fin.revPerm.toEmbedding) V.transpose := by
  ext a b
  rw [wturn_apply, embed_apply, embed_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.revPerm_apply,
    Matrix.transpose_apply]
  have e1 : (r i = a.rev) ↔ (r i).rev = a := by
    constructor
    · intro h; rw [h, Fin.rev_rev]
    · intro h; rw [← h, Fin.rev_rev]
  have e2 : (c j = b.rev) ↔ (c j).rev = b := by
    constructor
    · intro h; rw [h, Fin.rev_rev]
    · intro h; rw [← h, Fin.rev_rev]
  simp only [e1, e2]
  by_cases hp : (r i).rev = a <;> by_cases hq : (c j).rev = b <;> simp [hp, hq]

end Embedded

section RankOne

variable {K : Type*} [Field K] {w : ℕ}

/-- If the half-turn of a row-zero rank-one matrix is its conjugate by a unit Toeplitz gauge, the
two rows agree. -/
theorem rank_one_turn_eq (b : ℕ → K) (hb : b 0 = 1) (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ)
    (hGv : G.val = Shields.toeplitzLower b (w + 1)) (yf yt : Fin (w + 1) → K)
    (h : wturn (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) yf) =
      G.val * Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) yt * G⁻¹.val) :
    yf = yt := by
  have h2 : wturn (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) yf) * G.val =
      G.val * Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) yt := by
    rw [h, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have key : ∀ (a j : Fin (w + 1)), yf a.rev * b (w - j.val) = b a.val * yt j := by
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
  have hyt : ∀ j : Fin (w + 1), yt j = yf (Fin.last w) * b (w - j.val) := by
    intro j
    have h1 := key 0 j
    simp only [Fin.rev_zero, Fin.val_zero, hb, one_mul] at h1
    exact h1.symm
  have hlast : yt (Fin.last w) = yf (Fin.last w) := by
    rw [hyt, Fin.val_last, Nat.sub_self, hb, mul_one]
  have hyf : ∀ a : Fin (w + 1), yf a.rev = b a.val * yf (Fin.last w) := by
    intro a
    have h3 := key a (Fin.last w)
    simp only [Fin.val_last, Nat.sub_self, hb, mul_one] at h3
    rw [h3, hlast]
  funext j
  have h5 := hyf j.rev
  rw [Fin.rev_rev, Fin.val_rev] at h5
  rw [h5, hyt j, mul_comm]
  congr 2
  omega

end RankOne

section Relation

variable {K : Type*} [Field K] {n : ℕ}

theorem conj_cancel (G : (Matrix (Fin n) (Fin n) K)ˣ) (X : Matrix (Fin n) (Fin n) K) :
    G.val * (G⁻¹.val * X * G.val) * G⁻¹.val = X := by
  simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem conj_cancel' (G : (Matrix (Fin n) (Fin n) K)ˣ) (X : Matrix (Fin n) (Fin n) K) :
    G⁻¹.val * (G.val * X * G⁻¹.val) * G.val = X := by
  simpa using conj_cancel G⁻¹ X

/-- The relation between the half-turned gaps of the two readings. -/
theorem turn_relation {a a' : ℕ → K} (ha : a 0 = 1) (ha' : a' 0 = 1)
    (E₁ E₀ Uf Ut : Matrix (Fin n) (Fin n) K)
    (h1 : normalizedInverse (toeplitzGaugeUnit n ha) E₁ -
        normalizedInverse (toeplitzGaugeUnit n ha) E₀ = -Uf)
    (h2 : normalizedInverse (toeplitzGaugeUnit n ha') (wturn E₁) -
        normalizedInverse (toeplitzGaugeUnit n ha') (wturn E₀) = -Ut) :
    wturn Uf = (toeplitzGaugeUnit n ha * toeplitzGaugeUnit n ha').val * Ut *
      (toeplitzGaugeUnit n ha * toeplitzGaugeUnit n ha')⁻¹.val := by
  set Gf := toeplitzGaugeUnit n ha with hGf
  set Gt := toeplitzGaugeUnit n ha' with hGt
  have hf : wturn Gf.val = Gf.val := wturn_toeplitz a
  have hfi : wturn Gf⁻¹.val = Gf⁻¹.val := wturn_gauge_inv ha
  have e1 : E₁ - E₀ = -(Gf.val * Uf * Gf⁻¹.val) := by
    have h : Gf⁻¹.val * (E₁ - E₀) * Gf.val = -Uf := by
      rw [← h1]; simp only [normalizedInverse, Matrix.mul_sub, Matrix.sub_mul]
    calc E₁ - E₀ = Gf.val * (Gf⁻¹.val * (E₁ - E₀) * Gf.val) * Gf⁻¹.val := (conj_cancel Gf _).symm
      _ = _ := by rw [h]; simp [Matrix.mul_neg, Matrix.neg_mul]
  have e2 : wturn (E₁ - E₀) = -(Gf⁻¹.val * wturn Uf * Gf.val) := by
    rw [e1]
    have : wturn (-(Gf.val * Uf * Gf⁻¹.val)) = -(wturn (Gf.val * Uf * Gf⁻¹.val)) := by
      ext i j; simp [wturn_apply]
    rw [this, wturn_mul, wturn_mul, hf, hfi, Matrix.mul_assoc]
  have h3 : Gt⁻¹.val * wturn (E₁ - E₀) * Gt.val = -Ut := by
    rw [← h2, wturn_sub]; simp only [normalizedInverse, Matrix.mul_sub, Matrix.sub_mul]
  have hUt : Ut = (Gf * Gt)⁻¹.val * wturn Uf * (Gf * Gt).val := by
    rw [e2] at h3
    have : Ut = Gt⁻¹.val * (Gf⁻¹.val * wturn Uf * Gf.val) * Gt.val := by
      have := congrArg (fun X => -X) h3
      simpa [Matrix.mul_neg, Matrix.neg_mul] using this.symm
    rw [this, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_assoc]
  rw [hUt]
  exact (conj_cancel (Gf * Gt) _).symm

end Relation

section Formula

variable {K : Type*} [Field K] {w : ℕ}

/-- A row-zero rank-one matrix fixed by the conjugated half-turn has the row `y last · rev b`. -/
theorem rank_one_turn_formula (b : ℕ → K) (hb : b 0 = 1)
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ)
    (hGv : G.val = Shields.toeplitzLower b (w + 1)) (y : Fin (w + 1) → K)
    (h : wturn (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) y) =
      G.val * Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) y * G⁻¹.val) :
    ∀ k : Fin (w + 1), y k = y (Fin.last w) * b (w - k.val) := by
  have h2 : wturn (Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) y) * G.val =
      G.val * Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : K)) y := by
    rw [h, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have key : ∀ (a j : Fin (w + 1)), y a.rev * b (w - j.val) = b a.val * y j := by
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
  -- `h3 : y k = b (w - k) * y last`
  have hk : (w + 1 - (k.val + 1)) = w - k.val := by omega
  rw [hk] at h3
  rw [h3, mul_comm]

end Formula

section Single

variable {K : Type*} [Field K] {n : ℕ}

/-- The relation between one window and its half-turned mirror in the product gauge. -/
theorem turn_relation_single {a a' : ℕ → K} (ha : a 0 = 1) (ha' : a' 0 = 1)
    (E Zf Zt : Matrix (Fin n) (Fin n) K)
    (h1 : normalizedInverse (toeplitzGaugeUnit n ha) E = Zf)
    (h2 : normalizedInverse (toeplitzGaugeUnit n ha') (wturn E) = Zt) :
    Zt = (toeplitzGaugeUnit n ha * toeplitzGaugeUnit n ha')⁻¹.val * wturn Zf *
      (toeplitzGaugeUnit n ha * toeplitzGaugeUnit n ha').val := by
  set Gf := toeplitzGaugeUnit n ha with hGf
  set Gt := toeplitzGaugeUnit n ha' with hGt
  have hf : wturn Gf.val = Gf.val := wturn_toeplitz a
  have hfi : wturn Gf⁻¹.val = Gf⁻¹.val := wturn_gauge_inv ha
  have hE : E = Gf.val * Zf * Gf⁻¹.val := by
    rw [← h1]; unfold normalizedInverse
    exact (conj_cancel Gf E).symm
  have hwE : wturn E = Gf⁻¹.val * wturn Zf * Gf.val := by
    rw [hE, wturn_mul, wturn_mul, hf, hfi]; simp [Matrix.mul_assoc]
  rw [← h2]
  unfold normalizedInverse
  rw [hwE, mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc]

end Single

end SkewRestorationBash
