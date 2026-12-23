/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderWindow.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Windows.BordersBoard
import SkewRestorationClock.Grid.PrefixKernel

/-!
# The window board with its selection

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): the window of the proper board of a mate on `[a, a + m]` is a board of `M_H` of
span `m`.

`Windows.MateData.border_board` and the lemma `window_det` behind it return the padded inverse of the
window board with the selection hidden in an existential.  `window_board_sel` returns the same
padded inverse with its selection: the selected columns are the positions `x` with `a + x ∈ W'`, the
selected rows those with `a + x ∈ W`, for the row set `W` and column set `W'` of the window.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows PowerSeries

/-- **The window board with its selection.**  For row and column sets `W`, `W'` of equal
cardinality inside `[a, a + m]` with nonzero sorted minor, the shifted selection is the selection
of a padded inverse `L` of `M_H` of span `m`. -/
theorem window_board_sel {W W' : Finset ℕ} {n m a : ℕ} (hW : W.card = n) (hW' : W'.card = n)
    (h1 : ∀ w ∈ W, a ≤ w ∧ w - a ≤ m) (h1' : ∀ w ∈ W', a ≤ w ∧ w - a ≤ m)
    (hne : bd toep W W' ≠ 0) :
    ∃ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField, ∃ C I : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) L C I ∧
      (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C ↔ a + x ∈ W') ∧
      ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I ↔ a + x ∈ W := by
  set rW : Fin n → ℕ := fun i => W.orderEmbOfFin hW i with hrW
  set cW : Fin n → ℕ := fun i => W'.orderEmbOfFin hW' i with hcW
  have hrmem : ∀ i, rW i ∈ W := fun i => Finset.orderEmbOfFin_mem W hW i
  have hcmem : ∀ i, cW i ∈ W' := fun i => Finset.orderEmbOfFin_mem W' hW' i
  have hr1 : ∀ i, a ≤ rW i := fun i => (h1 _ (hrmem i)).1
  have hc1 : ∀ i, a ≤ cW i := fun i => (h1' _ (hcmem i)).1
  have hr' : ∀ i, rW i - a ≤ m := fun i => (h1 _ (hrmem i)).2
  have hc' : ∀ i, cW i - a ≤ m := fun i => (h1' _ (hcmem i)).2
  have hrmono : StrictMono rW := (W.orderEmbOfFin hW).strictMono
  have hcmono : StrictMono cW := (W'.orderEmbOfFin hW').strictMono
  have hu := winU_injective hrmono hr1 hr'
  have hv := winV_injective hcmono hc1 hc'
  have hP : properSel (winU rW a hr') (winV cW a hc') =
      (Matrix.of fun i j => toep (rW i) (cW j)).map (algebraMap Lambda LambdaField) :=
    properSel_eq hr1 hc1 hr' hc'
  have hPdet : (properSel (winU rW a hr') (winV cW a hc')).det =
      algebraMap Lambda LambdaField (bd toep W W') := by
    rw [hP, ← RingHom.mapMatrix_apply, ← RingHom.map_det, bd_eq_det toep hW hW']
  have hdet : (properSel (winU rW a hr') (winV cW a hc')).det ≠ 0 := by
    rw [hPdet]
    exact fun h => hne ((IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm))
  have hsq : (squareOf (mulMat m jtSeries) (selectEquiv (winU rW a hr') (winV cW a hc') hu hv)).det
      ≠ 0 := by
    rw [det_squareOf_selectEquiv]; exact hdet
  refine ⟨paddedInv (mulMat m jtSeries) (selectEquiv (winU rW a hr') (winV cW a hc') hu hv),
    Finset.univ.image (winV cW a hc'), Finset.univ.image (winU rW a hr'),
    isPaddedInverse_paddedInv _ _ hsq, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      simp only [winV, shiftIdx_val] at this
      have := hc1 i
      have h2 : a + x = cW i := by omega
      rw [h2]; exact hcmem i
    · intro hmem
      have hrange : W' = Finset.univ.image cW := by
        ext y
        constructor
        · intro hy
          have : y ∈ Set.range (W'.orderEmbOfFin hW') := by
            rw [Finset.range_orderEmbOfFin]; exact hy
          obtain ⟨i, hi⟩ := this
          exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
        · intro hy
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
          exact hcmem i
      rw [hrange] at hmem
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
      refine ⟨i, Fin.ext ?_⟩
      simp only [winV, shiftIdx_val]
      have := hc1 i
      omega
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      simp only [winU, shiftIdx_val] at this
      have := hr1 i
      have h2 : a + x = rW i := by omega
      rw [h2]; exact hrmem i
    · intro hmem
      have hrange : W = Finset.univ.image rW := by
        ext y
        constructor
        · intro hy
          have : y ∈ Set.range (W.orderEmbOfFin hW) := by
            rw [Finset.range_orderEmbOfFin]; exact hy
          obtain ⟨i, hi⟩ := this
          exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
        · intro hy
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
          exact hrmem i
      rw [hrange] at hmem
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
      refine ⟨i, Fin.ext ?_⟩
      simp only [winU, shiftIdx_val]
      have := hr1 i
      omega

/-- **The bordered window board with its selection and `χ`.**  `window_det` with the selection of
the returned padded inverse exposed: the columns are the positions `x` with `a + x ∈ W'`, the rows
those with `a + x ∈ W`. -/
theorem window_det_sel {W W' : Finset ℕ} {n m : ℕ} (hW : W.card = n) (hW' : W'.card = n) {e a : ℕ}
    (hm : e - a = m) (hae : a ≤ e) (h1 : ∀ w ∈ W, a ≤ w) (h1' : ∀ w ∈ W', a ≤ w)
    (h2 : ∀ w ∈ W, w < e) (h2' : ∀ w ∈ W', w ≤ e) (hb : ∀ w ∈ W', a < w)
    (hne : bd toep W W' ≠ 0) :
    ∃ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField, ∃ C I : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) L C I ∧
      (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ C ↔ a + x ∈ W') ∧
      (∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ I ↔ a + x ∈ W) ∧
      algebraMap Lambda LambdaField (bd toep (insert e W) (insert a W')) =
        (-1) ^ n * algebraMap Lambda LambdaField (bd toep W W') *
          coeff m (valueV m L jtSeries) := by
  set rW : Fin n → ℕ := fun i => W.orderEmbOfFin hW i with hrW
  set cW : Fin n → ℕ := fun i => W'.orderEmbOfFin hW' i with hcW
  have hrmem : ∀ i, rW i ∈ W := fun i => Finset.orderEmbOfFin_mem W hW i
  have hcmem : ∀ i, cW i ∈ W' := fun i => Finset.orderEmbOfFin_mem W' hW' i
  have hr1 : ∀ i, a ≤ rW i := fun i => h1 _ (hrmem i)
  have hc1 : ∀ i, a ≤ cW i := fun i => h1' _ (hcmem i)
  have hr' : ∀ i, rW i - a ≤ m := fun i => by have := h2 _ (hrmem i); omega
  have hc' : ∀ i, cW i - a ≤ m := fun i => by have := h2' _ (hcmem i); omega
  have hrmono : StrictMono rW := (W.orderEmbOfFin hW).strictMono
  have hcmono : StrictMono cW := (W'.orderEmbOfFin hW').strictMono
  have hu := winU_injective hrmono hr1 hr'
  have hv := winV_injective hcmono hc1 hc'
  have hP : properSel (winU rW a hr') (winV cW a hc') =
      (Matrix.of fun i j => toep (rW i) (cW j)).map (algebraMap Lambda LambdaField) :=
    properSel_eq hr1 hc1 hr' hc'
  have hPdet : (properSel (winU rW a hr') (winV cW a hc')).det =
      algebraMap Lambda LambdaField (bd toep W W') := by
    rw [hP, ← RingHom.mapMatrix_apply, ← RingHom.map_det, bd_eq_det toep hW hW']
  have hdet : (properSel (winU rW a hr') (winV cW a hc')).det ≠ 0 := by
    rw [hPdet]
    exact fun h => hne ((IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm))
  have hF : fullSel (winU rW a hr') (winV cW a hc') =
      (Matrix.of fun (i j : Fin (n + 1)) => toep (Fin.cons (α := fun _ => ℕ) e rW i)
        (Fin.snoc (α := fun _ => ℕ) cW a j)).map (algebraMap Lambda LambdaField) :=
    fullSel_eq hm hae hr1 hc1 hr' hc'
  have hFdet : (fullSel (winU rW a hr') (winV cW a hc')).det =
      algebraMap Lambda LambdaField (bd toep (insert e W) (insert a W')) := by
    rw [hF, ← RingHom.mapMatrix_apply, ← RingHom.map_det, cons_snoc_eq_submatrix, det_rot,
      bd_border_eq_det hW hW' h2 hb]
  have hsq : (squareOf (mulMat m jtSeries) (selectEquiv (winU rW a hr') (winV cW a hc') hu hv)).det
      ≠ 0 := by
    rw [det_squareOf_selectEquiv]; exact hdet
  have hrange : ∀ (S : Finset ℕ) (hS : S.card = n), S = Finset.univ.image (fun i => S.orderEmbOfFin hS i) := by
    intro S hS
    ext y
    constructor
    · intro hy
      have : y ∈ Set.range (S.orderEmbOfFin hS) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      obtain ⟨i, hi⟩ := this
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    · intro hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.orderEmbOfFin_mem S hS i
  refine ⟨paddedInv (mulMat m jtSeries) (selectEquiv (winU rW a hr') (winV cW a hc') hu hv),
    Finset.univ.image (winV cW a hc'), Finset.univ.image (winU rW a hr'),
    isPaddedInverse_paddedInv _ _ hsq, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      simp only [winV, shiftIdx_val] at this
      have := hc1 i
      have h2 : a + x = cW i := by omega
      rw [h2]; exact hcmem i
    · intro hmem
      rw [hrange W' hW'] at hmem
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
      refine ⟨i, Fin.ext ?_⟩
      simp only [winV, shiftIdx_val]
      have := hc1 i
      have : cW i = (W'.orderEmbOfFin hW') i := rfl
      omega
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      have := congrArg Fin.val hi
      simp only [winU, shiftIdx_val] at this
      have := hr1 i
      have h2 : a + x = rW i := by omega
      rw [h2]; exact hrmem i
    · intro hmem
      rw [hrange W hW] at hmem
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
      refine ⟨i, Fin.ext ?_⟩
      simp only [winU, shiftIdx_val]
      have := hr1 i
      have : rW i = (W.orderEmbOfFin hW) i := rfl
      omega
  · have := border_det_select hu hv hdet
    rw [hFdet, hPdet, borderChi_eq_coeff] at this
    exact this

end SkewRestorationClock.Grid
