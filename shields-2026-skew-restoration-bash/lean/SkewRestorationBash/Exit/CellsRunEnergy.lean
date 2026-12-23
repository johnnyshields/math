/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFreeCuts
import SkewRestorationBash.Exit.CellsPathInterface
import SkewRestorationBash.Exit.MultipleRunEnergy
import SkewRestorationBash.Exit.CellsSameIndexZero

/-!
# The energy of a run of head windows

A segment of grids `b, ..., b + L` at which the four reads are free, together with grid `1`, carries
the paired node sums, the edge responses with the first connection, and the self responses of the
head windows.  If the source windows are constant on the segment and the mate agrees with the source
at both ends, the difference increments of the mate's windows have total energy zero.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem run_stride_toeplitz {d : ℕ} (q : ℕ) :
    ordinaryStrideShift CohField d q =
      Shields.toeplitzLower (fun k => if k = q then 1 else 0) d := by
  apply Matrix.ext
  intro i j
  simp only [ordinaryStrideShift, Matrix.of_apply, Shields.toeplitzLower_apply]
  by_cases hji : j.val ≤ i.val
  · have he : i.val = j.val + q ↔ i.val - j.val = q := by omega
    simp only [ite_eq_left hji, he]
  · have he : i.val ≠ j.val + q := by omega
    rw [ite_eq_right he, ite_eq_right hji]

theorem run_toeplitz_pair_commutes {d : ℕ} (a b : ℕ → CohField) :
    Commute (Shields.toeplitzLower a d) (Shields.toeplitzLower b d) := by
  change Shields.toeplitzLower a d * Shields.toeplitzLower b d = _
  rw [Shields.toeplitzLower_mul, Shields.toeplitzLower_mul]
  congr 1
  funext k
  unfold Shields.convCoeff
  rw [← Finset.sum_range_reflect (fun j => b (k - j) * a j) (k + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Finset.mem_range_succ_iff.mp hj
  rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega, mul_comm]

/-- The stride shift commutes with every connection matrix. -/
theorem stride_commute_connMat {w : ℕ} (q : ℕ) (v : Fin (w + 1) → CohField) :
    Commute (ordinaryStrideShift CohField (w + 1) q) (connMat v) := by
  rw [run_stride_toeplitz]
  exact run_toeplitz_pair_commutes _ _

/-- The self responses at one grid at the raw zero, summed over the four reads. -/
theorem cells_self_sum_zero {F H : Diagram} {n p w g : ℕ} (hn : 0 < n)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hs : 0 * p + 0 + (w + 1) ≤ n + 1) (hg : g * p + 0 + (w + 1) ≤ n + 1)
    (cH : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore H c)
    (cHr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate H) c)
    (cF : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore F c)
    (cFr : ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore (rotate F) c) :
    let T := ordinaryStrideShift CohField (w + 1) 0
    pathEdge T (connMat fun j => headWin hHT p w 0 j 0) (headWin hHT p w g) (headWin hHT p w g) +
        pathEdge T (connMat fun j => headWin hHrT p w 0 j 0) (headWin hHrT p w g)
          (headWin hHrT p w g) =
      pathEdge T (connMat fun j => headWin hFT p w 0 j 0) (headWin hFT p w g) (headWin hFT p w g) +
        pathEdge T (connMat fun j => headWin hFrT p w 0 j 0) (headWin hFrT p w g)
          (headWin hFrT p w g) := by
  intro T
  have hsum := original_four_read_normalized_sum hF hH hwhole hFT hFrT hHT hHrT
  have hd := four_read_defect_zero hn _ _ _ _ hsum
  simp only [pathEdge_eq_form]
  ext k l
  have h2 := congrArg (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField =>
    A (strideWindow hg k) (strideWindow hg l)) hd
  simp only [Matrix.add_apply] at h2
  rw [read_entry_same_index_zero hHT hs hg cH k l, read_entry_same_index_zero hHrT hs hg cHr k l,
    read_entry_same_index_zero hFT hs hg cF k l, read_entry_same_index_zero hFrT hs hg cFr k l]
    at h2
  simpa only [Matrix.add_apply] using h2

/-- **Energy of a run of head windows.**  On a segment of grids `b, ..., b + L` (and at grid `1`) at
which the four reads are free, with constant source windows and the mate equal to the source at the
two ends, the difference increments of the mate's windows have total energy zero against the shift
by `a`. -/
theorem cells_run_energy {F H : Diagram} {n p w b L : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1)) (hp : 0 < p) (hb : 1 ≤ b)
    (hsz : (b + L) * p + 0 + (w + 1) ≤ n + 1)
    (hfree : ∀ g, (g = 1 ∨ (b ≤ g ∧ g ≤ b + L)) →
      FreeAt H p w g ∧ FreeAt (rotate H) p w g ∧ FreeAt F p w g ∧ FreeAt (rotate F) p w g)
    (hF₁ : ∀ i ≤ L, headWin hFT p w (b + i) = headWin hFT p w b)
    (hF₂ : ∀ i ≤ L, headWin hFrT p w (b + i) = headWin hFrT p w b)
    (h₀ : headWin hHT p w b = headWin hFT p w b)
    (h₁ : headWin hHT p w (b + L) = headWin hFT p w (b + L)) :
    let T := ordinaryStrideShift CohField (w + 1) a.val
    (∑ i ∈ Finset.range L, tracePair T T
        ((headWin hHT p w (b + i + 1) - headWin hFT p w (b + i + 1)) -
          (headWin hHT p w (b + i) - headWin hFT p w (b + i)))
        ((headWin hHT p w (b + i + 1) - headWin hFT p w (b + i + 1)) -
          (headWin hHT p w (b + i) - headWin hFT p w (b + i)))) = 0 := by
  intro T
  have hmono (g : ℕ) (hg : g ≤ b + L) : g * p + 0 + (w + 1) ≤ n + 1 :=
    le_trans (by have := Nat.mul_le_mul_right p hg; omega) hsz
  have hfree' (D : Diagram) (hD : ∀ g, (g = 1 ∨ (b ≤ g ∧ g ≤ b + L)) → FreeAt D p w g)
      {s t : ℕ} (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) (hg : ∀ g ∈ [s, t, s + t], (g = 1 ∨ (b ≤ g ∧ g ≤ b + L))) :
      ∀ c ∈ ({s * p, t * p, (s + t) * p + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore D c :=
    freeAt_cutSet hs1 ht1 fun g hgm => hD g (hg g hgm)
  have hselfcut (D : Diagram) (hD : ∀ g, (g = 1 ∨ (b ≤ g ∧ g ≤ b + L)) → FreeAt D p w g)
      (g : ℕ) (hg1 : 1 ≤ g) (hg : g = 1 ∨ (b ≤ g ∧ g ≤ b + L)) :
      ∀ c ∈ ({g * p, g * p + 0 + w + 1} : Finset ℕ), HasPhysicalSquareCutBefore D c := by
    intro c hc
    obtain ⟨c1, c2⟩ := freeAt_cuts hg1 (hD g hg)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact c1
    · simpa only [Nat.add_zero] using c2
  let W₁ := connMat fun j => headWin hHT p w 1 j a
  let W₂ := connMat fun j => headWin hHrT p w 1 j a
  let V₁ := connMat fun j => headWin hFT p w 1 j a
  let V₂ := connMat fun j => headWin hFrT p w 1 j a
  have hSelfKey : ∀ i ≤ L,
      tracePair T T (headWin hHT p w (b + i)) (headWin hHT p w (b + i)) +
        tracePair T T (headWin hHrT p w (b + i)) (headWin hHrT p w (b + i)) =
      tracePair T T (headWin hFT p w (b + i)) (headWin hFT p w (b + i)) +
        tracePair T T (headWin hFrT p w (b + i)) (headWin hFrT p w (b + i)) := by
    intro i hi
    have hg : b + i = 1 ∨ (b ≤ b + i ∧ b + i ≤ b + L) := Or.inr ⟨by omega, by omega⟩
    have hn0 : 0 < n := by
      have h1 := hmono (b + i) (by omega)
      have h2 : p ≤ (b + i) * p := by nlinarith
      omega
    have hm : pathEdge T (connMat fun j => headWin hHT p w 0 j a) (headWin hHT p w (b + i))
          (headWin hHT p w (b + i)) +
        pathEdge T (connMat fun j => headWin hHrT p w 0 j a) (headWin hHrT p w (b + i))
          (headWin hHrT p w (b + i)) =
      pathEdge T (connMat fun j => headWin hFT p w 0 j a) (headWin hFT p w (b + i))
          (headWin hFT p w (b + i)) +
        pathEdge T (connMat fun j => headWin hFrT p w 0 j a) (headWin hFrT p w (b + i))
          (headWin hFrT p w (b + i)) := by
      have c1 := hselfcut H (fun g hg => (hfree g hg).1) (b + i) (by omega) hg
      have c2 := hselfcut (rotate H) (fun g hg => (hfree g hg).2.1) (b + i) (by omega) hg
      have c3 := hselfcut F (fun g hg => (hfree g hg).2.2.1) (b + i) (by omega) hg
      have c4 := hselfcut (rotate F) (fun g hg => (hfree g hg).2.2.2) (b + i) (by omega) hg
      by_cases ha : 0 < a.val
      · exact cells_self_sum hF hH hwhole hFT hFrT hHT hHrT (p := p) a ha
          (hmono 0 (Nat.zero_le _)) (hmono (b + i) (by omega)) c1 c2 c3 c4
      · have h0 : a = 0 := Fin.ext (by have := a.isLt; simp only [Fin.val_zero]; omega)
        subst h0
        exact cells_self_sum_zero hn0 hF hH hwhole hFT hFrT hHT hHrT (hmono 0 (Nat.zero_le _))
          (hmono (b + i) (by omega)) c1 c2 c3 c4
    have ht := congrArg (fun M => Matrix.trace (T * M)) hm
    have hs (X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (v : Fin (w + 1) → CohField) :
        Matrix.trace (T * pathEdge T (connMat v) X X) = tracePair T T X X := by
      rw [pathEdge_eq_form]
      exact trace_self_response T _ _ (stride_commute_connMat _ _)
    simp only [Matrix.mul_add, Matrix.trace_add] at ht
    rw [hs, hs, hs, hs] at ht
    exact ht
  refine run_paired_path_energy (R := CohField) T W₁ W₂ V₁ V₂ (fun g => headWin hHT p w g)
    (fun g => headWin hHrT p w g) (fun g => headWin hFT p w g) (fun g => headWin hFrT p w g) b L
    (stride_commute_connMat _ _) (stride_commute_connMat _ _) (stride_commute_connMat _ _)
    (stride_commute_connMat _ _) (mul_right_injective₀ two_ne_zero) ?_ ?_ ?_ ?_ ?_ h₀ h₁
  · intro i hi
    exact cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT (hmono (b + i) (by omega))
  · unfold pathEdgeTrace
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have e : 1 + (b + i) = b + i + 1 := by omega
    have hg : ∀ g ∈ [1, b + i, 1 + (b + i)], (g = 1 ∨ (b ≤ g ∧ g ≤ b + L)) := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      omega
    have hm := cells_edge_sum hF hH hwhole hFT hFrT hHT hHrT (p := p) (s := 1) (t := b + i) a
      (by simpa using hp) (by simpa using hmono 1 (by omega)) (hmono (b + i) (by omega))
      (by rw [e]; exact hmono (b + i + 1) (by omega))
      (hfree' H (fun g hg => (hfree g hg).1) (by omega) (by omega) hg)
      (hfree' (rotate H) (fun g hg => (hfree g hg).2.1) (by omega) (by omega) hg)
      (hfree' F (fun g hg => (hfree g hg).2.2.1) (by omega) (by omega) hg)
      (hfree' (rotate F) (fun g hg => (hfree g hg).2.2.2) (by omega) (by omega) hg)
    rw [e] at hm
    have ht := congrArg (fun M => Matrix.trace (T * M)) hm
    simp only [Matrix.mul_add, Matrix.trace_add] at ht
    exact ht
  · unfold pathSelfTrace
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have k0 := hSelfKey i (by omega)
    have k1 := hSelfKey (i + 1) (by omega)
    simp only [← add_assoc] at k0 k1 ⊢
    linear_combination k0 + k1
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have e1 := hF₁ (i + 1) (by omega)
    have e0 := hF₁ i (by omega)
    have e3 := hF₂ (i + 1) (by omega)
    have e2 := hF₂ i (by omega)
    simp only [← add_assoc] at e1 e3
    rw [e1, e0, e3, e2]
    simp [tracePair]
  · have e1 := hF₁ L le_rfl
    have e2 := hF₂ L le_rfl
    rw [e1, e2]
    simp

end SkewRestorationBash
