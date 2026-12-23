/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WindowShift.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WindowLink

/-!
# The starts of a color in a cut window are those of the local board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, «The actual end counts»): the starts of one color in a head or a
private interval.

For a board with cuts at the ends of a window `[a, a + w + 1)`, the local board (the selected
columns and rows of the window shifted to `[0, w]`, paired by `winPair`) has the starts of the global
board in the window (`isStart_win`), the global block index is the local one plus the number of starts
before the window (`compIdx_window`), and the determinant of the block of a start is the local one
(`bdet_window`).  Hence `startsColor` of the global board restricted to the window is `a +`
`startsColor` of the local board (`startsColor_window`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

section Shift

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I} {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)

open Classical in
/-- The starts of a color of a board: the opening columns of its blocks whose determinant is an
associate of `s`. -/
noncomputable def startsColor {n : ℕ} {C I : Finset (Fin (n + 1))} (e : C ≃ I) (s : Lambda) :
    Finset ℕ :=
  (Finset.univ.filter fun c : C => IsStart e c ∧ Associated s (bdet e (compIdx e c))).image
    fun c : C => ((c : Fin (n + 1)) : ℕ)

open Classical in
theorem mem_startsColor {n : ℕ} {C I : Finset (Fin (n + 1))} (e : C ≃ I) (s : Lambda) (x : ℕ) :
    x ∈ startsColor e s ↔ ∃ c : C, (IsStart e c ∧ Associated s (bdet e (compIdx e c))) ∧
      ((c : Fin (n + 1)) : ℕ) = x := by
  unfold startsColor
  rw [Finset.mem_image]
  refine exists_congr fun c => ?_
  rw [Finset.mem_filter]
  simp

theorem isStart_win
    (hwin : ∀ c : C, (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) ↔
      (a ≤ ((e c : Fin (m + 1)) : ℕ) ∧ ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)))
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (j : Finset.univ.filter fun j => winEmb a w hw j ∈ C) :
    IsStart (winPair hw e hwin) j ↔ IsStart e ((colWinEquiv hw C j).1) := by
  have hv := colWinEquiv_val hw C
  have hs := winPair_spec hw e hwin
  constructor
  · intro h d hd
    have hdv : ((d : Fin (m + 1)) : ℕ) < a + ((j.1 : Fin (w + 1)) : ℕ) := by
      have := hv j; omega
    by_cases hda : a ≤ ((d : Fin (m + 1)) : ℕ)
    · have hdw : a ≤ ((d : Fin (m + 1)) : ℕ) ∧ ((d : Fin (m + 1)) : ℕ) < a + (w + 1) := by
        refine ⟨hda, ?_⟩
        have := j.1.2; omega
      set j' := (colWinEquiv hw C).symm ⟨d, hdw⟩ with hj'
      have hd' : (colWinEquiv hw C j').1 = d := by simp [hj']
      have h1 : ((j'.1 : Fin (w + 1)) : ℕ) < ((j.1 : Fin (w + 1)) : ℕ) := by
        have := hv j'; rw [hd'] at this; omega
      have h2 := h j' h1
      have h3 := hs j'
      rw [hd'] at h3
      have := hv j
      omega
    · have := hb1 d (by omega)
      have := hv j
      omega
  · intro h j' hj'
    have h1 := h (colWinEquiv hw C j').1 (by
      have := hv j; have := hv j'; omega)
    have := hs j'
    have := hv j
    omega

open Classical in
/-- The number of starts before the window. -/
noncomputable def startsBefore (e : C ≃ I) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun s : C => ((s : Fin (m + 1)) : ℕ) < a ∧ IsStart e s).card

open Classical in
theorem compIdx_window
    (hwin : ∀ c : C, (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) ↔
      (a ≤ ((e c : Fin (m + 1)) : ℕ) ∧ ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)))
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (j : Finset.univ.filter fun j => winEmb a w hw j ∈ C) :
    compIdx e ((colWinEquiv hw C j).1) = startsBefore e a + compIdx (winPair hw e hwin) j := by
  have hv := colWinEquiv_val hw C
  set c := (colWinEquiv hw C j).1 with hc
  have hcv : ((c : Fin (m + 1)) : ℕ) = a + ((j.1 : Fin (w + 1)) : ℕ) := hv j
  have hca : a ≤ ((c : Fin (m + 1)) : ℕ) := by omega
  unfold compIdx startsBefore
  have hsplit : (Finset.univ.filter fun s : C => ((s : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1)) ∧
      IsStart e s) =
      (Finset.univ.filter fun s : C => ((s : Fin (m + 1)) : ℕ) < a ∧ IsStart e s) ∪
      (Finset.univ.filter fun s : C => a ≤ ((s : Fin (m + 1)) : ℕ) ∧
        ((s : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1)) ∧ IsStart e s) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : ((s : Fin (m + 1)) : ℕ) < a
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨by omega, h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨h2, h3⟩
  have hdisj : Disjoint (Finset.univ.filter fun s : C => ((s : Fin (m + 1)) : ℕ) < a ∧ IsStart e s)
      (Finset.univ.filter fun s : C => a ≤ ((s : Fin (m + 1)) : ℕ) ∧
        ((s : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1)) ∧ IsStart e s) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  refine (Finset.card_bij (fun j' _ => (colWinEquiv hw C j').1) ?_ ?_ ?_).symm
  · intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
    have h1 := hv j'
    have h2 := (isStart_win hw hwin hb1 j').mp hj'.2
    have h4 : ((j'.1 : Fin (w + 1)) : ℕ) ≤ ((j.1 : Fin (w + 1)) : ℕ) := hj'.1
    refine ⟨by omega, by omega, h2⟩
  · intro j1 _ j2 _ h
    exact (colWinEquiv hw C).injective (Subtype.ext h)
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have hdw : a ≤ ((d : Fin (m + 1)) : ℕ) ∧ ((d : Fin (m + 1)) : ℕ) < a + (w + 1) := by
      refine ⟨hd.1, ?_⟩
      have := j.1.2; omega
    refine ⟨(colWinEquiv hw C).symm ⟨d, hdw⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h5 : (colWinEquiv hw C ((colWinEquiv hw C).symm ⟨d, hdw⟩)).1 = d := by simp
    have h1 := hv ((colWinEquiv hw C).symm ⟨d, hdw⟩)
    rw [h5] at h1
    refine ⟨by omega, ?_⟩
    rw [isStart_win hw hwin hb1, h5]
    exact hd.2.2

/-- Two increasing pairings of the same two sets coincide. -/
theorem pairing_unique {n : ℕ} {C I : Finset (Fin (n + 1))} (e e' : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (n + 1)) : ℕ) < (d : Fin (n + 1)) →
      ((e c : Fin (n + 1)) : ℕ) < ((e d : Fin (n + 1)) : ℕ))
    (he' : ∀ c d : C, ((c : Fin (n + 1)) : ℕ) < (d : Fin (n + 1)) →
      ((e' c : Fin (n + 1)) : ℕ) < ((e' d : Fin (n + 1)) : ℕ)) : e = e' := by
  have h1 : StrictMono e := fun c d h => by
    exact Fin.lt_def.mpr (he c d (Fin.lt_def.mp h))
  have h2 : StrictMono e' := fun c d h => Fin.lt_def.mpr (he' c d (Fin.lt_def.mp h))
  have := Subsingleton.elim (h1.orderIsoOfSurjective e e.surjective)
    (h2.orderIsoOfSurjective e' e'.surjective)
  exact Equiv.ext fun c => by
    have := DFunLike.congr_fun this c
    simpa using this

open Classical in
/-- The block determinants of the local board of a cut window are those of the global board. -/
theorem bdet_window
    (hwin : ∀ c : C, (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) ↔
      (a ≤ ((e c : Fin (m + 1)) : ℕ) ∧ ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)))
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a + (w + 1))
    (j0 : Finset.univ.filter fun j => winEmb a w hw j ∈ C) :
    bdet (winPair hw e hwin) (compIdx (winPair hw e hwin) j0) =
      bdet e (compIdx e ((colWinEquiv hw C j0).1)) := by
  have hv := colWinEquiv_val hw C
  set P := winPair hw e hwin with hP
  have hent : ∀ j j', matΛ P j j' = matΛ e (colWinEquiv hw C j).1 (colWinEquiv hw C j').1 := by
    intro j j'
    rw [matΛ_apply, matΛ_apply]
    have h1 : a + (((P j).1 : Fin (w + 1)) : ℕ) =
        ((e ((colWinEquiv hw C j).1) : Fin (m + 1)) : ℕ) := winPair_spec hw e hwin j
    have h2 := colWinEquiv_val hw C j'
    congr 1
    omega
  have hcw := compIdx_window hw hwin hb1
  have hwinc : ∀ c : C, compIdx e c = compIdx e (colWinEquiv hw C j0).1 →
      (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) := by
    intro c hc
    have hc0 := ((colWinEquiv hw C j0).2)
    constructor
    · by_contra hn
      push Not at hn
      have := compIdx_lt_of_cut (e := e) hb1 hn hc0.1
      omega
    · by_contra hn
      push Not at hn
      have := compIdx_lt_of_cut (e := e) hb2 hc0.2 hn
      omega
  let F : {j // compIdx P j = compIdx P j0} ≃
      {c : C // compIdx e c = compIdx e (colWinEquiv hw C j0).1} :=
    Equiv.ofBijective (fun j => ⟨(colWinEquiv hw C j.1).1, by
        rw [hcw, hcw]; exact congrArg _ j.2⟩)
      ⟨fun j j' h => Subtype.ext ((colWinEquiv hw C).injective (Subtype.ext
        (congrArg Subtype.val h : _))), fun c => by
        obtain ⟨c, hc⟩ := c
        refine ⟨⟨(colWinEquiv hw C).symm ⟨c, hwinc c hc⟩, ?_⟩, ?_⟩
        · have h1 := hcw ((colWinEquiv hw C).symm ⟨c, hwinc c hc⟩)
          have h2 := hcw j0
          simp only [Equiv.apply_symm_apply] at h1
          rw [← hP] at h1 h2
          omega
        · exact Subtype.ext (by simp)⟩
  unfold bdet
  rw [← Matrix.det_submatrix_equiv_self F]
  congr 1
  refine Matrix.ext fun j j' => ?_
  simp only [Matrix.toSquareBlock_def, Matrix.submatrix_apply]
  exact hent j.1 j'.1

open Classical in
/-- The starts of a color inside a cut window are the shift by `a` of the starts of the same color
of the local board. -/
theorem startsColor_window
    (hwin : ∀ c : C, (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) ↔
      (a ≤ ((e c : Fin (m + 1)) : ℕ) ∧ ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)))
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)) (s : Lambda) (x : ℕ) :
    (x ∈ startsColor e s ∧ a ≤ x ∧ x < a + (w + 1)) ↔
      ∃ y ∈ startsColor (winPair hw e hwin) s, x = a + y := by
  have hv := colWinEquiv_val hw C
  constructor
  · rintro ⟨hx, hax, hxw⟩
    rw [mem_startsColor] at hx
    obtain ⟨c, ⟨hc1, hc2⟩, rfl⟩ := hx
    have hcw : a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1) := ⟨hax, hxw⟩
    set j := (colWinEquiv hw C).symm ⟨c, hcw⟩ with hj
    have hjc : (colWinEquiv hw C j).1 = c := by simp [hj]
    refine ⟨((j.1 : Fin (w + 1)) : ℕ), ?_, ?_⟩
    · rw [mem_startsColor]
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rw [isStart_win hw hwin hb1, hjc]; exact hc1
      · rw [bdet_window hw hwin hb1 hb2, hjc]; exact hc2
    · have := hv j
      rw [hjc] at this
      omega
  · rintro ⟨y, hy, rfl⟩
    rw [mem_startsColor] at hy
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hy
    have h1 := hv j
    have h2 := j.1.2
    refine ⟨?_, by omega, by omega⟩
    rw [mem_startsColor]
    refine ⟨(colWinEquiv hw C j).1, ⟨(isStart_win hw hwin hb1 j).mp hj1, ?_⟩, ?_⟩
    · rw [← bdet_window hw hwin hb1 hb2]; exact hj2
    · omega

/-- The local pairing of a cut window is increasing. -/
theorem winPair_mono
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hwin : ∀ c : C, (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) ↔
      (a ≤ ((e c : Fin (m + 1)) : ℕ) ∧ ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)))
    (j j' : Finset.univ.filter fun j => winEmb a w hw j ∈ C)
    (h : ((j.1 : Fin (w + 1)) : ℕ) < ((j'.1 : Fin (w + 1)) : ℕ)) :
    (((winPair hw e hwin j).1 : Fin (w + 1)) : ℕ) < (((winPair hw e hwin j').1 : Fin (w + 1)) : ℕ) := by
  have h1 := winPair_spec hw e hwin j
  have h2 := winPair_spec hw e hwin j'
  have h3 := colWinEquiv_val hw C j
  have h4 := colWinEquiv_val hw C j'
  have := he (colWinEquiv hw C j).1 (colWinEquiv hw C j').1 (by omega)
  omega

/-- A color's starts depend only on the two selected sets when the pairing is increasing. -/
theorem startsColor_congr {n : ℕ} {C C' I I' : Finset (Fin (n + 1))} (hC : C = C') (hI : I = I')
    (e : C ≃ I) (e' : C' ≃ I')
    (he : ∀ c d : C, ((c : Fin (n + 1)) : ℕ) < (d : Fin (n + 1)) →
      ((e c : Fin (n + 1)) : ℕ) < ((e d : Fin (n + 1)) : ℕ))
    (he' : ∀ c d : C', ((c : Fin (n + 1)) : ℕ) < (d : Fin (n + 1)) →
      ((e' c : Fin (n + 1)) : ℕ) < ((e' d : Fin (n + 1)) : ℕ)) (s : Lambda) :
    startsColor e s = startsColor e' s := by
  subst hC hI
  rw [pairing_unique e e' he he']

open Classical in
/-- **Equal local flags give equal starts.**  Two boards with cut windows of the same length, whose
local column and row sets agree, have the same starts of each color in the window, up to the shift by
the window offsets. -/
theorem startsColor_window_shift {m' : ℕ} {C' I' : Finset (Fin (m' + 1))} {e' : C' ≃ I'} {a' : ℕ}
    (hw' : a' + (w + 1) ≤ m' + 1)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (he' : ∀ c d : C', ((c : Fin (m' + 1)) : ℕ) < (d : Fin (m' + 1)) →
      ((e' c : Fin (m' + 1)) : ℕ) < ((e' d : Fin (m' + 1)) : ℕ))
    (hwin : ∀ c : C, (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) ↔
      (a ≤ ((e c : Fin (m + 1)) : ℕ) ∧ ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)))
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a + (w + 1))
    (hwin' : ∀ c : C', (a' ≤ ((c : Fin (m' + 1)) : ℕ) ∧ ((c : Fin (m' + 1)) : ℕ) < a' + (w + 1)) ↔
      (a' ≤ ((e' c : Fin (m' + 1)) : ℕ) ∧ ((e' c : Fin (m' + 1)) : ℕ) < a' + (w + 1)))
    (hb1' : ∀ c : C', ((c : Fin (m' + 1)) : ℕ) < a' → ((e' c : Fin (m' + 1)) : ℕ) < a')
    (hb2' : ∀ c : C', ((c : Fin (m' + 1)) : ℕ) < a' + (w + 1) →
      ((e' c : Fin (m' + 1)) : ℕ) < a' + (w + 1))
    (hC : (Finset.univ.filter fun j => winEmb a w hw j ∈ C) =
      (Finset.univ.filter fun j => winEmb a' w hw' j ∈ C'))
    (hI : (Finset.univ.filter fun j => winEmb a w hw j ∈ I) =
      (Finset.univ.filter fun j => winEmb a' w hw' j ∈ I'))
    (s : Lambda) (y : ℕ) (hy : y < w + 1) :
    a + y ∈ startsColor e s ↔ a' + y ∈ startsColor e' s := by
  have hcg := startsColor_congr hC hI (winPair hw e hwin) (winPair hw' e' hwin')
    (fun c d h => winPair_mono hw he hwin c d h) (fun c d h => winPair_mono hw' he' hwin' c d h) s
  have h1 := startsColor_window hw hwin hb1 hb2 s (a + y)
  have h2 := startsColor_window hw' hwin' hb1' hb2' s (a' + y)
  rw [hcg] at h1
  constructor
  · intro hx
    obtain ⟨y', hy', hyy⟩ := h1.mp ⟨hx, by omega, by omega⟩
    exact (h2.mpr ⟨y', hy', by omega⟩).1
  · intro hx
    obtain ⟨y', hy', hyy⟩ := h2.mp ⟨hx, by omega, by omega⟩
    exact (h1.mpr ⟨y', hy', by omega⟩).1

end Shift

end SkewRestorationClock.Ribbon
