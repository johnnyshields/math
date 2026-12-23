/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsWindowEntry
import SkewRestorationBash.Exit.CellsThreeBandFForm
import SkewRestorationBash.Exit.StraightHeadProperWindows
import SkewRestorationBash.Exit.CellsCentralEnergy
import SkewRestorationBash.CentralActualR2Pair

/-!
# The three-band equation for the head windows

The pair sum of the four normalized whole inverses is differentiated in the raw
`h_{sp+a}` and read at the entry `(m p + k, t p + l)`.  The cuts before the `s`- and
`t`-boards and after the `m`-board make each read's derivative the window expression
`Q_m T_a Q_t + Q_m M_{Q_s e_a} − M_{Q_s e_a} Q_t`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The normalized whole inverse of a read is block lower triangular for any set of its
physical square cuts. -/
theorem whole_cap_cutLower {D : Diagram} {n : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {Cs : Finset ℕ}
    (hcut : ∀ c ∈ Cs, HasPhysicalSquareCutBefore D c) :
    CutLower Cs (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized := by
  apply cap_normalized_cutLower
  obtain ⟨h1, h2⟩ := whole_proper_inverse_laws (cellProfile D).2 hT
  have hneg := (physical_coframe_cap_of_embeddings_preserves (wholeProperRows (cellProfile D).2 hT)
    (wholeProperCols (cellProfile D).2 hT) (wholeProperInverse (cellProfile D).2)
    (fun ⟨i, hi⟩ => whole_proper_rows_ne_zero (cellProfile D).2 hT i hi)
    (fun ⟨j, hj⟩ => whole_proper_cols_ne_zero (cellProfile D).2 hT j hj) h1 h2).2.2
  change CutLower Cs (physicalCoframeCapOfEmbeddings _ _ _ _ _ _ _).negativeInverse
  rw [hneg]
  apply cutLower_of_label
  exact cells_cuts_inverse_label_vanishes (wholeProperRows (cellProfile D).2 hT)
    (wholeProperCols (cellProfile D).2 hT)
    (fun i => (wholeProperRows (cellProfile D).2 hT i).val)
    (fun i => (wholeProperCols (cellProfile D).2 hT i).val) (fun _ => rfl) (fun _ => rfl) Cs
    (fun L hL i => properFlags_cut hT (hcut L hL) i) _ h1 h2

/-- The derivative of a cap's normalized inverse in a positive raw. -/
theorem cap_normalized_derivative {n : ℕ} (B : PhysicalCoframeCap n) (x : Fin (n + 1))
    (hx : 0 < x.val) :
    matrixDerivative (rawLetterDerivation x.val) B.normalized =
      B.normalized * physicalShift (n + 1) x.val * B.normalized +
        (B.normalized * Shields.toeplitzLower
            (columnCoefficients (B.normalized *ᵥ Pi.single x 1)) (n + 1) -
          Shields.toeplitzLower (columnCoefficients (B.normalized *ᵥ Pi.single x 1)) (n + 1) *
            B.normalized) :=
  (physical_embedded_inverse_identities B.rowEmbedding B.colEmbedding B.inverse
    B.colEmbedding_ne_zero x hx B.raw_mul_inverse B.inverse_mul_raw).2.2.1


/-- The derivative of a read's normalized inverse in `h_{sp+a}`, at the entry `(m p + k, t p + l)`,
is the window expression of the three-band equation. -/
theorem read_entry_derivative {D : Diagram} {n p w s t : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hsp : 0 < s * p)
    (hs : s * p + 0 + (w + 1) ≤ n + 1) (ht : t * p + 0 + (w + 1) ≤ n + 1)
    (hm : (s + t) * p + 0 + (w + 1) ≤ n + 1)
    (hcut : ∀ c ∈ ({s * p, t * p, (s + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore D c)
    (a k l : Fin (w + 1)) :
    matrixDerivative (rawLetterDerivation (strideWindow hs a).val)
        (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized
        (strideWindow hm k) (strideWindow ht l) =
      (headWin hT p w (s + t) * ordinaryStrideShift CohField (w + 1) a.val * headWin hT p w t +
        (headWin hT p w (s + t) * connMat (fun j => headWin hT p w s j a) -
          connMat (fun j => headWin hT p w s j a) * headWin hT p w t)) k l := by
  have hx : 0 < (strideWindow hs a).val := by
    show 0 < s * p + 0 + a.val
    omega
  rw [cap_normalized_derivative _ _ hx]
  have hmo : (s + t) * p = s * p + t * p := Nat.add_mul s t p
  have := entry_derivative_window (Q := (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized)
    hmo hs ht hm (whole_cap_cutLower hT hcut) a k l
  rw [this]
  unfold headWin
  rw [cellsWin_pos hT hs, cellsWin_pos hT ht, cellsWin_pos hT hm]


theorem full_symbol_split {A : Type*} [Ring A] (T Lm Rm Lt Rt ML MR : A) :
    fullSymbol T Lm Rm Lt Rt ML MR =
      (Lm * T * Lt + (Lm * ML - ML * Lt)) + (Rm * T * Rt + (Rm * MR - MR * Rt)) +
        (ML + MR) * (Lt + Rt) := by
  unfold fullSymbol
  noncomm_ring

/-- The three-band equation for the head windows at grids `s`, `t`, `s + t`, from the cuts before
the `s`- and `t`-boards and after the `m`-board of each of the four reads.

**Differs from the paper's route.**  The paper forms the complete paired product and reads its mixed symbol.  Here the
first derivative of the normalized pair sum in the raw at the entry gives each read, using
`∂Q = Q T Q + (Q Γ - Γ Q)`.  The paper's route is valid and every consumer there has all three
cuts, so it is kept. -/
theorem cells_three_band {F H : Diagram} {n p w s t : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1)) (hsp : 0 < s * p)
    (hs : s * p + 0 + (w + 1) ≤ n + 1) (ht : t * p + 0 + (w + 1) ≤ n + 1)
    (hm : (s + t) * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({s * p, t * p, (s + t) * p + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({s * p, t * p, (s + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({s * p, t * p, (s + t) * p + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({s * p, t * p, (s + t) * p + w + 1} : Finset ℕ),
      HasPhysicalSquareCutBefore (rotate F) c) :
    ThreeBandEquation hFT hFrT hHT hHrT p w s t a := by
  have hS : ∀ i ∈ [s, t, s + t],
      headWin hHT p w i + headWin hHrT p w i = headWin hFT p w i + headWin hFrT p w i := by
    intro i hi
    have hb : i * p + 0 + (w + 1) ≤ n + 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    exact cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hb
  apply three_band_of_headFullSymbol hFT hFrT hHT hHrT p w s t a hS
  -- the derivative of the pair sum at the entry
  have hsum := original_four_read_normalized_sum hF hH hwhole hFT hFrT hHT hHrT
  have hd := congrArg (matrixDerivativeAdd (strideWindow hs a).val) hsum
  simp only [map_add, matrix_derivative_add_apply] at hd
  have hmat : (headWin hHT p w (s + t) * ordinaryStrideShift CohField (w + 1) a.val *
        headWin hHT p w t +
      (headWin hHT p w (s + t) * connMat (fun j => headWin hHT p w s j a) -
        connMat (fun j => headWin hHT p w s j a) * headWin hHT p w t)) +
      (headWin hHrT p w (s + t) * ordinaryStrideShift CohField (w + 1) a.val *
        headWin hHrT p w t +
      (headWin hHrT p w (s + t) * connMat (fun j => headWin hHrT p w s j a) -
        connMat (fun j => headWin hHrT p w s j a) * headWin hHrT p w t)) =
    (headWin hFT p w (s + t) * ordinaryStrideShift CohField (w + 1) a.val *
        headWin hFT p w t +
      (headWin hFT p w (s + t) * connMat (fun j => headWin hFT p w s j a) -
        connMat (fun j => headWin hFT p w s j a) * headWin hFT p w t)) +
      (headWin hFrT p w (s + t) * ordinaryStrideShift CohField (w + 1) a.val *
        headWin hFrT p w t +
      (headWin hFrT p w (s + t) * connMat (fun j => headWin hFrT p w s j a) -
        connMat (fun j => headWin hFrT p w s j a) * headWin hFrT p w t)) := by
    ext k l
    have h2 := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField =>
      A (strideWindow hm k) (strideWindow ht l)) hd
    simp only [Matrix.add_apply] at h2
    rw [read_entry_derivative hHT hsp hs ht hm cH a k l,
      read_entry_derivative hHrT hsp hs ht hm cHr a k l,
      read_entry_derivative hFT hsp hs ht hm cF a k l,
      read_entry_derivative hFrT hsp hs ht hm cFr a k l] at h2
    simpa only [Matrix.add_apply] using h2
  unfold headFullSymbol
  rw [full_symbol_split, full_symbol_split, hmat]
  have hSs := hS s (by simp)
  have hSt := hS t (by simp)
  have hconn : connMat (fun j => headWin hHT p w s j a) + connMat (fun j => headWin hHrT p w s j a) =
      connMat (fun j => headWin hFT p w s j a) + connMat (fun j => headWin hFrT p w s j a) := by
    rw [← connMat_add, ← connMat_add]
    refine congrArg connMat (funext fun j => ?_)
    exact congrFun (congrFun hSs j) a
  rw [hconn, hSt]

end SkewRestorationBash
