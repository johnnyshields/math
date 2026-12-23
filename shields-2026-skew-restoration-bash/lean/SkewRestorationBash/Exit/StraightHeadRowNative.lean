/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadRow
import SkewRestorationBash.Exit.StraightHeadFreeEval
import SkewRestorationBash.Exit.StraightHeadCentralWindow

/-!
# Straight-row marks: the source's head windows
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- A free head grid of a diagram with grid returns has a balanced head window. -/
theorem free_head_window_balanced {D : Diagram} {n M p w₀ j : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀) (hw : w₀ < p)
    (hG : ∀ j, j < M → GridBoundaryReturn D (j * p) (p + w₀) (w₀ + 1) ∧
      GridBoundaryReturn D (j * p) (p + w₀) p) (hj : j < M)
    (hv : ¬ PlacedPositiveComponent (chartBeta D) (j * p) (j * p + (p + w₀)))
    (hv' : j = 0 ∨ ¬ PlacedPositiveComponent (chartBeta D) ((j - 1) * p)
      ((j - 1) * p + (p + w₀))) :
    ∀ i, (j * p ≤ (wholeProperRows (cellProfile D).2 hT i).val ∧
        (wholeProperRows (cellProfile D).2 hT i).val < j * p + (w₀ + 1)) ↔
      (j * p ≤ (wholeProperCols (cellProfile D).2 hT i).val ∧
        (wholeProperCols (cellProfile D).2 hT i).val < j * p + (w₀ + 1)) := by
  have cut1 : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hT i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hT i).val) (j * p) := by
    by_cases h0 : j = 0
    · subst h0
      intro i; simp
    · have hv1 := hv'.resolve_left h0
      have := actual_vacant_grid_cut' (hG (j - 1) (by omega)).2 hv1
      have e : (j - 1) * p + p = j * p := by
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      rw [e] at this
      exact properFlags_cut hT this
  have cut2 : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hT i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hT i).val) (j * p + (w₀ + 1)) :=
    properFlags_cut hT (by
      have := actual_vacant_grid_cut' (hG j hj).1 hv
      simpa [Nat.add_assoc] using this)
  exact window_balanced_of_cuts cut1 cut2

theorem setDetK_single {N : ℕ} (x y : Fin N) (h1 : ({x} : Finset (Fin N)).card = 1)
    (h2 : ({y} : Finset (Fin N)).card = 1) :
    setDetK ({x} : Finset (Fin N)) {y} 1 h1 h2 = physicalRawMatrix N x y := by
  unfold setDetK
  rw [Matrix.det_unique]
  simp [Finset.orderEmbOfFin_singleton]

theorem setDetK_empty {N : ℕ} (h1 : (∅ : Finset (Fin N)).card = 0) (h2 : (∅ : Finset (Fin N)).card = 0) :
    setDetK (∅ : Finset (Fin N)) ∅ 0 h1 h2 = 1 := by
  unfold setDetK
  exact Matrix.det_isEmpty

open scoped Classical in
theorem row_source_window {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    (hne : η.W.Nonempty) (hHH : η.case = .a) {w : ℕ} (hwid : η.width = w) (hRW : RowWords η.W w)
    (hwpos : 1 ≤ w) {C : Diagram} (hC : IsConnectedSkew C) {n M : ℕ} (hMC : M = span C)
    (hN : n + 1 = M * η.period.toNat + η.width)
    (hw : η.width < η.period.toNat)
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M)
    (hbal : ∀ i, (j * η.period.toNat ≤
          (wholeProperRows (cellProfile (η.compose C)).2 hTF i).val ∧
        (wholeProperRows (cellProfile (η.compose C)).2 hTF i).val <
          j * η.period.toNat + (η.width + 1)) ↔
      (j * η.period.toNat ≤ (wholeProperCols (cellProfile (η.compose C)).2 hTF i).val ∧
        (wholeProperCols (cellProfile (η.compose C)).2 hTF i).val <
          j * η.period.toNat + (η.width + 1))) :
    ((coarseX C j = 1 ∧ coarseY C j = 1) →
      properWindowDet (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) = physEval (MvPolynomial.X w) ∧
        properWindowRank (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) = 1) ∧
    ((coarseX C j = 0 ∧ coarseY C j = 0) →
      properWindowDet (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) = 1 ∧
        properWindowRank (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) = 0) := by
  have hF : IsConnectedSkew (η.compose C) := hη.isConnectedSkew_compose hC
  have hLN : η.IsLegalNonempty := ⟨hη, hne⟩
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hpp : 0 < η.period.toNat := by omega
  have hapos : 0 < j * η.period.toNat := Nat.mul_pos (by omega) hpp
  have hb : j * η.period.toNat + (η.width + 1) ≤ n + 1 := by
    have : (j + 1) * η.period.toNat ≤ M * η.period.toNat := Nat.mul_le_mul_right _ hjM
    have h2 : (j + 1) * η.period.toNat = j * η.period.toNat + η.period.toNat := by ring
    omega
  obtain ⟨k, hR, hC', hrk, hdet⟩ := properWindow_words_flags hF hTF hapos hb hbal
  have hwords : ∀ i : Fin (η.width + 1),
      Xw (η.compose C) ((j * η.period.toNat + i.val : ℕ) : ℤ) =
        (if i.val = w then Xw C j else 0) ∧
      Yw (η.compose C) ((j * η.period.toNat + i.val : ℕ) : ℤ) =
        (if i.val = 0 then Yw C j else 0) := by
    intro i
    have hi := i.isLt
    have := row_band_words hLN hHH hq hC hwid hRW hwpos (j := (j : ℤ)) (x := (i.val : ℤ))
      (by positivity) (by exact_mod_cast hMC ▸ hjM.le) (by positivity) (by omega)
    push_cast
    rw [hpZ]
    simpa using this
  constructor
  · rintro ⟨hx1, hy1⟩
    have hX1 : Xw C j = 1 := by
      have b := Xw_bit hC (show (0 : ℤ) ≤ j by positivity) (by exact_mod_cast hMC ▸ hjM.le)
      have e : (Xw C (j : ℤ)).toNat = 1 := hx1
      omega
    have hY1 : Yw C j = 1 := by
      have b := Yw_bit hC (show (0 : ℤ) ≤ j by positivity) (by exact_mod_cast hMC ▸ hjM.le)
      have e : (Yw C (j : ℤ)).toNat = 1 := hy1
      omega
    have eR : (Finset.univ.filter fun i : Fin (η.width + 1) =>
        Xw (η.compose C) ((j * η.period.toNat + i.val : ℕ) : ℤ) = 1) =
        {⟨w, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [(hwords i).1]
      by_cases h : i.val = w
      · simp [h, hX1, Fin.ext_iff]
      · simp [h, Fin.ext_iff]
    have eC : (Finset.univ.filter fun i : Fin (η.width + 1) =>
        Yw (η.compose C) ((j * η.period.toNat + i.val : ℕ) : ℤ) = 1) =
        {⟨0, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [(hwords i).2]
      by_cases h : i.val = 0
      · simp [h, hY1, Fin.ext_iff]
      · simp [h, Fin.ext_iff]
    have hk1 : k = 1 := by
      have h := hR
      rw [eR] at h
      simpa using h.symm
    subst hk1
    refine ⟨?_, hrk⟩
    rw [hdet, setDetK_of_eq eR eC hR hC' (by simp) (by simp), setDetK_single]
    rw [physical_raw_matrix_apply]
    have hx : physEval (MvPolynomial.X w) = physicalLetters w := by
      have := physEval_hGen w
      simpa [hGen, show w ≠ 0 by omega] using this
    rw [hx]
    simp [SkewCoframeRigidity.Coframe.letterOf]
  · rintro ⟨hx0, hy0⟩
    have hX0 : Xw C j = 0 := by
      have b := Xw_bit hC (show (0 : ℤ) ≤ j by positivity) (by exact_mod_cast hMC ▸ hjM.le)
      have e : (Xw C (j : ℤ)).toNat = 0 := hx0
      omega
    have hY0 : Yw C j = 0 := by
      have b := Yw_bit hC (show (0 : ℤ) ≤ j by positivity) (by exact_mod_cast hMC ▸ hjM.le)
      have e : (Yw C (j : ℤ)).toNat = 0 := hy0
      omega
    have eR : (Finset.univ.filter fun i : Fin (η.width + 1) =>
        Xw (η.compose C) ((j * η.period.toNat + i.val : ℕ) : ℤ) = 1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [(hwords i).1]
      by_cases h : i.val = w <;> simp [h, hX0]
    have eC : (Finset.univ.filter fun i : Fin (η.width + 1) =>
        Yw (η.compose C) ((j * η.period.toNat + i.val : ℕ) : ℤ) = 1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [(hwords i).2]
      by_cases h : i.val = 0 <;> simp [h, hY0]
    have hk0 : k = 0 := by
      have h := hR
      rw [eR] at h
      simpa using h.symm
    subst hk0
    refine ⟨?_, hrk⟩
    rw [hdet]
    exact (setDetK_of_eq eR eC hR hC' Finset.card_empty Finset.card_empty).trans
      (setDetK_empty Finset.card_empty Finset.card_empty)

end SkewRestorationBash
