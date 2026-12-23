/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedEnergy
import SkewRestorationBash.OrdinaryNoTails

/-!
# The same-index square trace on a window of the padded wholes

For the four padded normalized wholes of an original pair, and a window of width \(w+1\) at \(a\)
whose two ends are genuine cuts, the sum of the self traces of the two readings of the mate
equals that of the source, at every shift \(q\le w\).  A positive shift is the trace of the
projected same-window derivative.  The zero shift is the fixed-unit contraction of the window.

Sorry-free.
-/

-- TODO-COPIED: `no_tail_window_contract` and its helpers (`no_tail_mul_cut`,
-- `no_tail_raw_window`) from `OrdinaryNoTailsPhysical.lean`, where they are private and read the
-- unpadded whole; `toeplitz_commute_product` from `CoframeProductGradient.lean`.

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

section PaddedSelf

variable {n r s : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)
local notation "Mat₊" => Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) CohField

theorem pst_toeplitz_commute {N : ℕ} (a b : ℕ → CohField) :
    Commute (Shields.toeplitzLower a N) (Shields.toeplitzLower b N) := by
  change Shields.toeplitzLower a N * Shields.toeplitzLower b N = _
  rw [Shields.toeplitzLower_mul, Shields.toeplitzLower_mul]
  congr 1
  funext k
  simp only [Shields.convCoeff]
  rw [← Finset.sum_range_reflect (fun j => b (k - j) * a j) (k + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk := Finset.mem_range_succ_iff.1 hj
  rw [show k + 1 - 1 - j = k - j from by omega, show k - (k - j) = j from by omega, mul_comm]

theorem pst_mul_cut {N : ℕ} (A B : Matrix (Fin N) (Fin N) CohField) (a : ℕ)
    (hA : ordinarySeatCut A a) (hB : ordinarySeatCut B a) : ordinarySeatCut (A * B) a := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : k.val < a
  · rw [hB k j h hj, mul_zero]
  · rw [hA i k hi (by omega), zero_mul]

theorem pst_raw_cut (N b : ℕ) : ordinarySeatCut (physicalRawMatrix N) b := by
  intro i j hi hj
  change Shields.toeplitzLower physicalLetters N i j = 0
  rw [Shields.toeplitzLower_apply, ite_eq_right (by omega)]

theorem pst_raw_window {N a d : ℕ} (h : a + d ≤ N) :
    (physicalRawMatrix N).submatrix (strideWindow h) (strideWindow h) = physicalRawMatrix d := by
  apply Matrix.ext
  intro i j
  simp only [physicalRawMatrix, Matrix.submatrix_apply, Shields.toeplitzLower_apply]
  change (if a + j.val ≤ a + i.val then physicalLetters (a + i.val - (a + j.val))
    else 0) = _
  have hi : a + j.val ≤ a + i.val ↔ j.val ≤ i.val := by omega
  have hj : a + i.val - (a + j.val) = i.val - j.val := by omega
  simp only [hi, hj]

/-- Any physical coframe cap has the contracted inverse identity for its normalized matrix. -/
theorem physical_cap_normalized_contract {N : ℕ} (B : PhysicalCoframeCap N) :
    B.normalized * physicalRawMatrix (N + 1) * B.normalized = -B.normalized := by
  change normalizedInverse B.gauge B.negativeInverse * physicalRawMatrix (N + 1) *
    normalizedInverse B.gauge B.negativeInverse = -normalizedInverse B.gauge B.negativeInverse
  apply normalized_inverse_contract B.gauge B.negativeInverse (physicalRawMatrix (N + 1))
  · exact pst_toeplitz_commute B.coefficients physicalLetters
  · exact embedded_negative_inverse_contract B.rowEmbedding B.colEmbedding
      (physicalRawMatrix (N + 1)) B.inverse B.raw_mul_inverse

/-- The contraction restricted to a window with genuine cuts at both ends. -/
theorem window_contract {N a d : ℕ} (Q : Matrix (Fin N) (Fin N) CohField)
    (hc : Q * physicalRawMatrix N * Q = -Q) (h : a + d ≤ N)
    (hl : ordinarySeatCut Q a) (hr : ordinarySeatCut Q (a + d)) :
    let A := Q.submatrix (strideWindow h) (strideWindow h)
    A * physicalRawMatrix d * A = -A := by
  intro A
  have hQR : ordinarySeatCut (Q * physicalRawMatrix N) (a + d) :=
    pst_mul_cut Q _ _ hr (pst_raw_cut N _)
  have he := congrArg (fun X : Matrix (Fin N) (Fin N) CohField =>
    X.submatrix (strideWindow h) (strideWindow h)) hc
  rw [ordinary_window_product (Q * physicalRawMatrix N) Q h hQR hl,
    ordinary_window_product Q _ h hr (pst_raw_cut N _)] at he
  change A * (physicalRawMatrix N).submatrix (strideWindow h) (strideWindow h) * A = -A at he
  rw [pst_raw_window h] at he
  exact he

/-- The window-restricted mixed trace of the four padded wholes at a positive shift. -/
theorem padded_window_mixed_trace {a w : ℕ} (F : Profile r) (H : Profile s)
    (hF : F.xi 0 = Top) (hH : H.xi 0 = Top) (hwhole : F.schur = H.schur)
    (ha : a + (w + 1) ≤ n + 1 + 1)
    (cF : ordinarySeatCut (paddedWholeCoframeCap F hF).normalized a ∧
      ordinarySeatCut (paddedWholeCoframeCap F hF).normalized (a + (w + 1)))
    (cFr : ordinarySeatCut (paddedWholeCoframeCap F.rotate
        ((profile_rotate_top F).trans hF)).normalized a ∧
      ordinarySeatCut (paddedWholeCoframeCap F.rotate
        ((profile_rotate_top F).trans hF)).normalized (a + (w + 1)))
    (cH : ordinarySeatCut (paddedWholeCoframeCap H hH).normalized a ∧
      ordinarySeatCut (paddedWholeCoframeCap H hH).normalized (a + (w + 1)))
    (cHr : ordinarySeatCut (paddedWholeCoframeCap H.rotate
        ((profile_rotate_top H).trans hH)).normalized a ∧
      ordinarySeatCut (paddedWholeCoframeCap H.rotate
        ((profile_rotate_top H).trans hH)).normalized (a + (w + 1)))
    {q : ℕ} (hq : q < w + 1) (hpos : 0 < q) (v : ℕ) :
    let T := ordinaryStrideShift CohField (w + 1) q
    let V := ordinaryStrideShift CohField (w + 1) v
    let read (Q : Mat₊) := Q.submatrix (strideWindow ha) (strideWindow ha)
    tracePair V T (read (paddedWholeCoframeCap H hH).normalized)
        (read (paddedWholeCoframeCap H hH).normalized) +
      tracePair V T (read (paddedWholeCoframeCap H.rotate
        ((profile_rotate_top H).trans hH)).normalized)
        (read (paddedWholeCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized) =
    tracePair V T (read (paddedWholeCoframeCap F hF).normalized)
        (read (paddedWholeCoframeCap F hF).normalized) +
      tracePair V T (read (paddedWholeCoframeCap F.rotate
        ((profile_rotate_top F).trans hF)).normalized)
        (read (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized) := by
  intro T V read
  have hu : q < n + 1 + 1 := by omega
  let u : Fin (n + 1 + 1) := ⟨q, hu⟩
  have h0 (Q : Mat₊) : ordinarySeatCut Q 0 := fun i j hi _ => absurd hi (Nat.not_lt_zero _)
  have hb : a + 0 + (w + 1) ≤ n + 1 + 1 := ha
  have he := balanced_inclusive_projected_edge (N := n + 1) (a := a) (k := w + 1) (ell := 0) u q
    (by change q = 0 + q; omega) ha hb _ _ _ _
    (balanced_inclusive_whole_motion_of_profiles F H hF hH hwhole u hpos)
    ⟨cF.1, cF.2, h0 _⟩ ⟨cFr.1, cFr.2, h0 _⟩ ⟨cH.1, cH.2, h0 _⟩ ⟨cHr.1, cHr.2, h0 _⟩
  have ht := congrArg (fun X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField =>
    Matrix.trace (V * X)) he
  simp only [mul_add, Matrix.trace_add] at ht
  rw [trace_pathEdge V T _ _ _ (no_tail_shift_commute v _),
    trace_pathEdge V T _ _ _ (no_tail_shift_commute v _),
    trace_pathEdge V T _ _ _ (no_tail_shift_commute v _),
    trace_pathEdge V T _ _ _ (no_tail_shift_commute v _)] at ht
  simp only [sub_self, mul_zero, zero_mul, Matrix.trace_zero, add_zero] at ht
  exact ht

/-- **The same-index square trace on a window of the padded wholes**, at every shift
\(q\le w\). -/
theorem padded_window_self_trace {a w : ℕ} (F : Profile r) (H : Profile s)
    (hF : F.xi 0 = Top) (hH : H.xi 0 = Top) (hwhole : F.schur = H.schur)
    (ha : a + (w + 1) ≤ n + 1 + 1)
    (cF : ordinarySeatCut (paddedWholeCoframeCap F hF).normalized a ∧
      ordinarySeatCut (paddedWholeCoframeCap F hF).normalized (a + (w + 1)))
    (cFr : ordinarySeatCut (paddedWholeCoframeCap F.rotate
        ((profile_rotate_top F).trans hF)).normalized a ∧
      ordinarySeatCut (paddedWholeCoframeCap F.rotate
        ((profile_rotate_top F).trans hF)).normalized (a + (w + 1)))
    (cH : ordinarySeatCut (paddedWholeCoframeCap H hH).normalized a ∧
      ordinarySeatCut (paddedWholeCoframeCap H hH).normalized (a + (w + 1)))
    (cHr : ordinarySeatCut (paddedWholeCoframeCap H.rotate
        ((profile_rotate_top H).trans hH)).normalized a ∧
      ordinarySeatCut (paddedWholeCoframeCap H.rotate
        ((profile_rotate_top H).trans hH)).normalized (a + (w + 1)))
    {q : ℕ} (hq : q < w + 1) :
    let T := ordinaryStrideShift CohField (w + 1) q
    let read (Q : Mat₊) := Q.submatrix (strideWindow ha) (strideWindow ha)
    tracePair T T (read (paddedWholeCoframeCap H hH).normalized)
        (read (paddedWholeCoframeCap H hH).normalized) +
      tracePair T T (read (paddedWholeCoframeCap H.rotate
        ((profile_rotate_top H).trans hH)).normalized)
        (read (paddedWholeCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized) =
    tracePair T T (read (paddedWholeCoframeCap F hF).normalized)
        (read (paddedWholeCoframeCap F hF).normalized) +
      tracePair T T (read (paddedWholeCoframeCap F.rotate
        ((profile_rotate_top F).trans hF)).normalized)
        (read (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized) := by
  intro T read
  by_cases hz : q = 0
  · subst hz
    have hnode : read (paddedWholeCoframeCap H hH).normalized +
        read (paddedWholeCoframeCap H.rotate ((profile_rotate_top H).trans hH)).normalized =
        read (paddedWholeCoframeCap F hF).normalized +
        read (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hF)).normalized := by
      have := padded_whole_normalized_pair F H hF hH hwhole
      apply Matrix.ext
      intro i j
      exact congrArg (fun X : Mat₊ => X (strideWindow ha i) (strideWindow ha j)) this
    have hc (P : Σ k, Profile k) (hP : P.2.xi 0 = Top)
        (hcut : ordinarySeatCut (paddedWholeCoframeCap P.2 hP).normalized a ∧
          ordinarySeatCut (paddedWholeCoframeCap P.2 hP).normalized (a + (w + 1))) :
        read (paddedWholeCoframeCap P.2 hP).normalized * physicalRawMatrix (w + 1) *
          read (paddedWholeCoframeCap P.2 hP).normalized =
        -read (paddedWholeCoframeCap P.2 hP).normalized :=
      window_contract _ (physical_cap_normalized_contract _) ha hcut.1 hcut.2
    exact balanced_fixed_unit_trace (w := w) (ordinaryStrideShift CohField (w + 1) 0) _ _ _ _
      (hc ⟨s, H⟩ hH cH) (hc ⟨s, H.rotate⟩ ((profile_rotate_top H).trans hH) cHr)
      (hc ⟨r, F⟩ hF cF) (hc ⟨r, F.rotate⟩ ((profile_rotate_top F).trans hF) cFr) hnode
      (fun q' hp hle => padded_window_mixed_trace F H hF hH hwhole ha cF cFr cH cHr
        (Nat.lt_succ_of_le hle) hp 0)
  · exact padded_window_mixed_trace F H hF hH hwhole ha cF cFr cH cHr hq (Nat.pos_of_ne_zero hz) q

end PaddedSelf

end SkewRestorationBash
