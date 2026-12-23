/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairBoardSplitSub.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairBoardSplit
import SkewRestorationClock.Operators.HeadsPairFirstRow

/-!
# The head split of the boards of a mate over a reflection-closed set of heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`eq:head-split`) for a mate with large components, where not every internal window is a free square.

`boardHeadSplit_sub` is `boardHeadSplit` with the cuts and the source inclusions required only at the
internal indices of a set `J` closed under `i ↦ M - i`.  The heads outside `J` are replaced by the
reference `A` and its adjoint `A^*`, which satisfy the star duality and the paired form trivially; the
heads in `J` are the actual blocks.  The index `s₀` of the reference is in `J`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem boardHeadSplit_sub {m w M p : ℕ} (hmM : m = M * p + w) (hp : 1 ≤ p)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ m + 1)
    (J : ℕ → Prop) (hJ : ∀ i, 1 ≤ i → i < M → J i → J (M - i))
    (hcutF : ∀ i, 1 ≤ i → i < M → J i → IsCut LF (i * p) ∧ IsCut LF (i * p + (w + 1)) ∧
      IsCut (antiT LF) (i * p) ∧ IsCut (antiT LF) (i * p + (w + 1)))
    (hcutH : ∀ i, 1 ≤ i → i < M → J i → IsCut LH (i * p) ∧ IsCut LH (i * p + (w + 1)) ∧
      IsCut (antiT LH) (i * p) ∧ IsCut (antiT LH) (i * p + (w + 1)))
    (hcut0 : IsCut LF (w + 1) ∧ IsCut (antiT LF) (w + 1) ∧ IsCut LH (w + 1) ∧
      IsCut (antiT LH) (w + 1))
    (hincl : ∀ (i : ℕ) (h1 : 1 ≤ i) (h2 : i < M), J i →
      Incl w (i * p) (by omega) (hwin i h2) CF IF ∧
      Incl w (i * p) (by omega) (hwin i h2) (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M) (hJs : J s₀)
    (c : LambdaField) {r₁ r₂ : Fin (w + 1) → LambdaField}
    (hC : blk (projOp m LH jtSeries) (s₀ * p) (s₀ * p) (w + 1) -
        blk (projOp m LH jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) r₁)
    (hD : blk (projOp m (antiT LH) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1) -
        blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) r₂) :
    ∃ S : HeadSplit w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) M,
      S.A = blk (projOp m LH jtSeries) (s₀ * p) (s₀ * p) (w + 1) -
          c • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ∧
        (∀ i, 1 ≤ i → i < M → J i →
          S.Bp i = blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1) ∧
          S.Bm i = blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1)) ∧
        S.X 0 = 0 ∧ S.X M = 0 ∧
        (∀ i, i ≤ M → S.X (M - i) = -adj (gram w
          (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)) (S.X i)) := by
  classical
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  set W : LambdaField⟦X⟧ := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries with hWdef
  have hW : constantCoeff W ≠ 0 := by
    rw [hWdef, map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  set P : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
    fun i => blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1) with hPdef
  set T : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
    fun i => blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1) with hTdef
  set A₀ := P s₀ with hA₀
  set Bp' : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
    fun i => if 1 ≤ i ∧ i < M ∧ J i then P i else A₀ with hBp'
  set Bm' : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
    fun i => if 1 ≤ i ∧ i < M ∧ J i then T i else adj (gram w W) A₀ with hBm'
  -- star duality of the actual blocks on `J`
  have hstarJ : ∀ i, 1 ≤ i → i < M → J i → P (M - i) = adj (gram w W) (T i) := by
    intro i hi1 hi2 hJi
    have hmwa : i * p + (w + 1) + (M - i) * p = m + 1 := by
      have : (M - i) * p + i * p = M * p := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    obtain ⟨c1, c2, k1, k2⟩ := hcutH i hi1 hi2 hJi
    obtain ⟨d1, d2, l1, l2⟩ := hcutH (M - i) (by omega) (by omega) (hJ i hi1 hi2 hJi)
    exact blk_projOp_adj_antiT hmwa d1 d2 l1 l2 k1 k2 hU hU'
  have hstar' : ∀ i, 1 ≤ i → i < M → Bp' (M - i) = adj (gram w W) (Bm' i) := by
    intro i hi1 hi2
    by_cases hJi : J i
    · have h1 : 1 ≤ i ∧ i < M ∧ J i := ⟨hi1, hi2, hJi⟩
      have h2 : 1 ≤ M - i ∧ M - i < M ∧ J (M - i) := ⟨by omega, by omega, hJ i hi1 hi2 hJi⟩
      simp only [hBp', hBm', if_pos h1, if_pos h2]
      exact hstarJ i hi1 hi2 hJi
    · have h1 : ¬ (1 ≤ i ∧ i < M ∧ J i) := fun h => hJi h.2.2
      have hJm : ¬ J (M - i) := by
        intro h
        have := hJ (M - i) (by omega) (by omega) h
        rw [show M - (M - i) = i by omega] at this
        exact hJi this
      have h2 : ¬ (1 ≤ M - i ∧ M - i < M ∧ J (M - i)) := fun h => hJm h.2.2
      simp only [hBp', hBm', if_neg h1, if_neg h2, adj_adj hGu hsym]
  -- first-row form of the paired sums
  have hrowJ : ∀ i, 1 ≤ i → i < M → J i →
      ∃ r : Fin (w + 1) → LambdaField, P i + T i =
        blk (projOp m LH jtSeries) 0 0 (w + 1) + blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) +
          Matrix.vecMulVec (e0 w) r := by
    intro i hi1 hi2 hJi
    have hsp : 1 ≤ i * p := Nat.mul_pos hi1 hp
    obtain ⟨c1, c2, g1, g2⟩ := hcutF i hi1 hi2 hJi
    obtain ⟨d1, d2, k1, k2⟩ := hcutH i hi1 hi2 hJi
    obtain ⟨f0, g0, d0, k0⟩ := hcut0
    obtain ⟨i1, i3⟩ := hincl i hi1 hi2 hJi
    exact paired_sum_first_row_blk hF hH h0F h0H hlastF hlastH hχ (hwin i hi2) c1 c2 f0 g1 g2 g0
      d1 d2 d0 k1 k2 k0 i1.1 i1.2 i3.1 i3.2 hsp hvar
  have hs0 : 1 ≤ s₀ ∧ s₀ < M ∧ J s₀ := ⟨hs1, hs2, hJs⟩
  have hm0 : 1 ≤ M - s₀ ∧ M - s₀ < M ∧ J (M - s₀) := ⟨by omega, by omega, hJ s₀ hs1 hs2 hJs⟩
  have hadjA : adj (gram w W) A₀ = T (M - s₀) := by
    have := hstarJ (M - s₀) (by omega) (by omega) hm0.2.2
    rw [show M - (M - s₀) = s₀ by omega] at this
    rw [hA₀, this, adj_adj hGu hsym]
  have hrow' : ∀ i, 1 ≤ i → i < M → ∃ r : Fin (w + 1) → LambdaField, Bp' i + Bm' i =
      blk (projOp m LH jtSeries) 0 0 (w + 1) + blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) +
        Matrix.vecMulVec (e0 w) r := by
    intro i hi1 hi2
    by_cases hJi : J i
    · have h1 : 1 ≤ i ∧ i < M ∧ J i := ⟨hi1, hi2, hJi⟩
      simp only [hBp', hBm', if_pos h1]
      exact hrowJ i hi1 hi2 hJi
    · have h1 : ¬ (1 ≤ i ∧ i < M ∧ J i) := fun h => hJi h.2.2
      simp only [hBp', hBm', if_neg h1]
      refine ⟨r₁ + r₂, ?_⟩
      have e1 : A₀ = blk (projOp m LH jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) r₁ := by
        rw [hA₀, ← hC]; simp only [hPdef]; abel
      have e2 : adj (gram w W) A₀ = blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) +
          Matrix.vecMulVec (e0 w) r₂ := by
        rw [hadjA, ← hD]; simp only [hTdef]; abel
      rw [e2, e1]
      ext a b
      simp [Matrix.vecMulVec_apply, mul_add]
      ring
  have hpair := pair_first_row (M := M) hW (blk (projOp m LH jtSeries) 0 0 (w + 1))
    (blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) Bp' Bm' hstar' hrow' hs1 hs2 c
    (r₁ := r₁) (r₂ := r₂)
    (by simp only [hBp', if_pos hs0]; exact hC)
    (by
      have : Bm' (M - s₀) = T (M - s₀) := by simp only [hBm', if_pos hm0]
      rw [this]; exact hD)
  choose! μ hμ using hpair
  have hBps : Bp' s₀ = A₀ := by simp only [hBp', if_pos hs0, hA₀]
  obtain ⟨S, hSA, hSB, hS0, hSM, hSr⟩ := internalSplit hW M (A₀ - c • E0 w W) Bp' Bm' μ hstar'
    (by
      intro i hi1 hi2
      have := hμ i hi1 hi2
      rw [hBps] at this
      exact this)
  refine ⟨S, hSA, ?_, hS0, hSM, hSr⟩
  intro i hi1 hi2 hJi
  have h1 : 1 ≤ i ∧ i < M ∧ J i := ⟨hi1, hi2, hJi⟩
  obtain ⟨b1, b2⟩ := hSB i hi1 hi2
  refine ⟨?_, ?_⟩
  · rw [b1]; simp only [hBp', if_pos h1, hPdef]
  · rw [b2]; simp only [hBm', if_pos h1, hTdef]

end SkewRestorationClock.Compensation
