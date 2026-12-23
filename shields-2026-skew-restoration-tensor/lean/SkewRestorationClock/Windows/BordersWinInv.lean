/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinInv.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Windows.BordersWinProf
import SkewRestorationClock.Windows.AssemblyConcrete
import SkewRestorationClock.Operators.ConjBoards

/-!
# The end inputs of the board of a window are those of a connected diagram

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`, `lem:windows`).  For a positive component `[a, b]` of the flags `(Pr, Pc)` and the
window `W` (rows in `[a, b)`), `W'` (columns in `(a, b]`), the explicit padded inverse `winInv` of
the window board is `Prof.properPaddedInverse` of the connected diagram `compProfile`
(`winInv_eq_proper`).  Hence the forward and turned inputs `winFwd`, `winTurn` are the end inputs
of that diagram, with constant coefficient `1` and exact supports:

* `coeff_winFwd_ne_zero_iff`: for `0 < j ≤ b - a`, the coefficient of `winFwd` at `j` is nonzero
  exactly when `a + j` is a column of the flags;
* `coeff_winTurn_ne_zero_iff`: the coefficient of `winTurn` at `j` is nonzero exactly when `b - j`
  is a row of the flags.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon Finset PowerSeries

section Sel

/-- The selection of the positions of `S` (increasing) in a board placed at `a`. -/
def selGen (m a : ℕ) (S : Finset ℕ) (n : ℕ) : Fin n → Fin (m + 1) := fun i =>
  selIdx m a ((S.sort (· ≤ ·)).getD i 0)

theorem selU_eq (m a : ℕ) (W : Finset ℕ) : selU m a W = selGen m a W W.card := rfl

theorem selV_eq (m a : ℕ) (W W' : Finset ℕ) : selV m a W W' = selGen m a W' W.card := rfl

theorem selIdx_val {m a x : ℕ} (h1 : a ≤ x) (h2 : x ≤ a + m) :
    ((selIdx m a x : Fin (m + 1)) : ℕ) = x - a := by
  simp only [selIdx]; omega

theorem selGen_injective {m a n : ℕ} (S : Finset ℕ) (hk : S.card = n)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ a + m) : Function.Injective (selGen m a S n) := by
  intro i j hij
  have h1 := hS _ (getD_sort_mem' S hk i)
  have h2 := hS _ (getD_sort_mem' S hk j)
  have e := congrArg Fin.val hij
  simp only [selGen] at e
  rw [selIdx_val h1.1 h1.2, selIdx_val h2.1 h2.2] at e
  have : (S.sort (· ≤ ·)).getD i 0 = (S.sort (· ≤ ·)).getD j 0 := by omega
  exact getD_sort_inj' S hk this

theorem mem_image_selGen {m a n : ℕ} (S : Finset ℕ) (hk : S.card = n)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ a + m) (k : Fin (m + 1)) :
    k ∈ Finset.univ.image (selGen m a S n) ↔ a + (k : ℕ) ∈ S := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    have h1 := hS _ (getD_sort_mem' S hk i)
    simp only [selGen]
    rw [selIdx_val h1.1 h1.2, show a + ((S.sort (· ≤ ·)).getD i 0 - a) =
      (S.sort (· ≤ ·)).getD i 0 by omega]
    exact getD_sort_mem' S hk i
  · intro hx
    obtain ⟨i, hi⟩ := exists_getD_sort' S hk hx
    refine ⟨i, Fin.ext ?_⟩
    have hk2 := k.2
    simp only [selGen]
    rw [hi, selIdx_val (by omega) (by omega)]
    omega

end Sel

section Window

variable {Pr Pc : Finset ℕ} {a b : ℕ} (h : IsPosComp (Pr, Pc) a b) (W W' : Finset ℕ)
  (hW : ∀ x, x ∈ W ↔ x ∈ Pr ∧ a ≤ x ∧ x < b) (hW' : ∀ x, x ∈ W' ↔ x ∈ Pc ∧ a < x ∧ x ≤ b)

include h hW in
theorem card_window_rows : W.card = (compSet Pc a b).card - 1 := by
  have hW1 : W = Finset.univ.image fun j : Fin ((compSet Pc a b).card - 1) =>
      a + ((Prof.properRow (compProfile h) j : Fin _) : ℕ) := by
    ext x
    rw [hW]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, h1, h2⟩
      have hsp := span_compProfile h
      have hk : x - a < Prof.span (compProfile h) + 1 := by omega
      obtain ⟨j, hj⟩ := (properRow_iff h ⟨x - a, hk⟩).2
        ⟨mem_compSet_iff.2 ⟨by omega, by rwa [show a + (x - a) = x by omega]⟩, by
          simp only; omega⟩
      refine ⟨j, ?_⟩
      rw [hj]; simp only; omega
    · rintro ⟨j, rfl⟩
      obtain ⟨hk1, hk2⟩ := (properRow_iff h _).1 ⟨j, rfl⟩
      have hk := mem_compSet_iff.1 hk1
      have hsp := span_compProfile h
      exact ⟨hk.2, by omega, by omega⟩
  rw [hW1, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  have h1 : a + ((Prof.properRow (compProfile h) i : Fin _) : ℕ) =
      a + ((Prof.properRow (compProfile h) j : Fin _) : ℕ) := hij
  exact (Prof.properRow_injective (compProfile h)) (Fin.ext (by omega))

include h hW' in
theorem card_window_cols : W'.card = (compSet Pc a b).card - 1 := by
  have hW1 : W' = Finset.univ.image fun j : Fin ((compSet Pc a b).card - 1) =>
      a + ((Prof.properCol (compProfile h) j : Fin _) : ℕ) := by
    ext x
    rw [hW']
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, h1, h2⟩
      have hsp := span_compProfile h
      have hk : x - a < Prof.span (compProfile h) + 1 := by omega
      obtain ⟨j, hj⟩ := (properCol_iff h ⟨x - a, hk⟩).2
        ⟨mem_compSet_iff.2 ⟨by omega, by rwa [show a + (x - a) = x by omega]⟩, by
          simp only; omega⟩
      refine ⟨j, ?_⟩
      rw [hj]; simp only; omega
    · rintro ⟨j, rfl⟩
      obtain ⟨hk1, hk2⟩ := (properCol_iff h _).1 ⟨j, rfl⟩
      have hk := mem_compSet_iff.1 hk1
      have hsp := span_compProfile h
      exact ⟨hk.2, by omega, by omega⟩
  rw [hW1, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  have h1 : a + ((Prof.properCol (compProfile h) i : Fin _) : ℕ) =
      a + ((Prof.properCol (compProfile h) j : Fin _) : ℕ) := hij
  exact (Prof.properCol_injective (compProfile h)) (Fin.ext (by omega))

include h hW hW' in
/-- **The padded inverse of the board of a window is that of the connected diagram of the
component.** -/
theorem winInv_eq_proper :
    winInv (Prof.span (compProfile h)) a W W' = Prof.properPaddedInverse (compProfile h) := by
  have hsp := span_compProfile h
  have hWb : ∀ x ∈ W, a ≤ x ∧ x ≤ a + Prof.span (compProfile h) := fun x hx => by
    have := (hW x).1 hx; omega
  have hWb' : ∀ x ∈ W', a ≤ x ∧ x ≤ a + Prof.span (compProfile h) := fun x hx => by
    have := (hW' x).1 hx; omega
  have hc : W'.card = W.card := (card_window_cols h W' hW').trans (card_window_rows h W hW).symm
  have hu : Function.Injective (selU (Prof.span (compProfile h)) a W) := by
    rw [selU_eq]; exact selGen_injective W rfl hWb
  have hv : Function.Injective (selV (Prof.span (compProfile h)) a W W') := by
    rw [selV_eq]; exact selGen_injective W' hc hWb'
  have hI : Finset.univ.image (selU (Prof.span (compProfile h)) a W) =
      Finset.univ.image (Prof.properRow (compProfile h)) := by
    ext k
    rw [selU_eq, mem_image_selGen W rfl hWb]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [properRow_iff h, mem_compSet_iff, hW]
    have := k.2
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, h1⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, by omega, by omega⟩
  have hC : Finset.univ.image (selV (Prof.span (compProfile h)) a W W') =
      Finset.univ.image (Prof.properCol (compProfile h)) := by
    ext k
    rw [selV_eq, mem_image_selGen W' hc hWb']
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [properCol_iff h, mem_compSet_iff, hW']
    have := k.2
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h3, h1⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, by omega, h1⟩
  have hP : IsPaddedInverse (mulMat (Prof.span (compProfile h)) jtSeries)
      (Prof.properPaddedInverse (compProfile h))
      (Finset.univ.image (selV (Prof.span (compProfile h)) a W W'))
      (Finset.univ.image (selU (Prof.span (compProfile h)) a W)) := by
    rw [hI, hC]; exact Prof.isPaddedInverse_properPaddedInverse _
  have hdet := (exists_isPaddedInverse_iff (mulMat (Prof.span (compProfile h)) jtSeries)
    (selectEquiv (selU (Prof.span (compProfile h)) a W) (selV (Prof.span (compProfile h)) a W W')
      hu hv)).1 ⟨_, hP⟩
  unfold winInv
  rw [dite_cond_eq_true (eq_true ⟨hu, hv⟩)]
  exact padded_unique (isPaddedInverse_paddedInv _ _ hdet) hP

include h hW hW' in
theorem winFwd_eq :
    winFwd (b - a) a W W' =
      unitU (Prof.span (compProfile h)) (Prof.properPaddedInverse (compProfile h)) jtSeries := by
  rw [← span_compProfile h]
  unfold winFwd
  rw [winInv_eq_proper h W W' hW hW']

include h hW hW' in
theorem winTurn_eq :
    winTurn (b - a) a W W' =
      unitU (Prof.span (compProfile h).rotate)
        (Prof.properPaddedInverse (compProfile h).rotate) jtSeries := by
  rw [← span_compProfile h]
  unfold winTurn
  rw [winInv_eq_proper h W W' hW hW']
  exact (Domino.unitU_rotate (compProfile h)).symm

include h hW hW' in
theorem coeff_winFwd_zero : coeff 0 (winFwd (b - a) a W W') = 1 := by
  rw [winFwd_eq h W W' hW hW', PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact Prof.unitU_zero (compProfile h)

include h hW hW' in
/-- **Exact support of the forward end input of a window.** -/
theorem coeff_winFwd_ne_zero_iff {j : ℕ} (hj0 : 0 < j) (hjm : j ≤ b - a) :
    coeff j (winFwd (b - a) a W W') ≠ 0 ↔ a + j ∈ Pc := by
  have hsp := span_compProfile h
  rw [winFwd_eq h W W' hW hW']
  have := Prof.coeff_unitU_ne_zero_iff (compProfile h) (s := ⟨j, by omega⟩) hj0
  simp only at this
  rw [this, properCol_iff h, mem_compSet_iff]
  simp only [Fin.val_mk]
  constructor
  · rintro ⟨⟨-, h2⟩, -⟩; exact h2
  · intro h2; exact ⟨⟨by omega, h2⟩, by omega⟩

include h hW hW' in
theorem coeff_winTurn_zero : coeff 0 (winTurn (b - a) a W W') = 1 := by
  rw [winTurn_eq h W W' hW hW', PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact Prof.unitU_zero _

include h hW hW' in
/-- **Exact support of the turned end input of a window.** -/
theorem coeff_winTurn_ne_zero_iff {j : ℕ} (hj0 : 0 < j) (hjm : j ≤ b - a) :
    coeff j (winTurn (b - a) a W W') ≠ 0 ↔ b - j ∈ Pr := by
  have hsp := span_compProfile h
  have hrot := Domino.span_rotate_eq (compProfile h)
  rw [winTurn_eq h W W' hW hW']
  have := Prof.coeff_unitU_ne_zero_iff (compProfile h).rotate
    (s := ⟨j, by omega⟩) hj0
  simp only at this
  rw [this]
  have hcol : (∃ i, Prof.properCol (compProfile h).rotate i = (⟨j, by omega⟩ : Fin _)) ↔
      ∃ i : Fin ((compSet Pc a b).card - 1),
        (((compProfile h).xi i.succ).toNat + j = ((compProfile h).xi 0).toNat) := by
    rw [← Domino.col_rotate_iff]
    simp only [Fin.ext_iff]
    rfl
  rw [hcol]
  have hrow : (∃ i : Fin ((compSet Pc a b).card - 1),
        (((compProfile h).xi i.succ).toNat + j = ((compProfile h).xi 0).toNat)) ↔
      ∃ i, Prof.properRow (compProfile h) i = (⟨Prof.span (compProfile h) - j, by omega⟩ :
        Fin (Prof.span (compProfile h) + 1)) := by
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, Fin.ext ?_⟩
      have : Prof.span (compProfile h) = ((compProfile h).xi 0).toNat := rfl
      change ((compProfile h).xi i.succ).toNat = Prof.span (compProfile h) - j
      omega
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h1 := congrArg Fin.val hi
      have : Prof.span (compProfile h) = ((compProfile h).xi 0).toNat := rfl
      change ((compProfile h).xi i.succ).toNat = Prof.span (compProfile h) - j at h1
      omega
  rw [hrow, properRow_iff h, mem_compSet_iff]
  simp only [Fin.val_mk, hsp]
  clear hrow hcol this hrot
  constructor
  · rintro ⟨⟨-, h2⟩, -⟩
    convert h2 using 1
    omega
  · intro h2
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    convert h2 using 1
    omega

end Window

end SkewRestorationClock.Windows
