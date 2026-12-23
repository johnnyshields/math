/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersPeel.lean (border matching and window readout)
import SkewRestorationClock.Windows.BordersTop
import SkewRestorationClock.Windows.BordersMates
import SkewRestorationClock.Windows.BordersOcc

/-!
# The proper board factors over the occurrences

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): the proper determinant is the product of the occurrence determinants and of the
intervening blocks, and the eliminated block `Q` is the same with the proper parts of the
occurrences.

For `BorderData` with `r` closings `e 0, …, e (r-1)` and openings `a 1, …, a r` (occurrence `k + 1`
is the window `[a (k+1), e k]`), `rowsB k` and `colsB k` are `Q` with the first `k` closing rows and
opening columns added.  `peel`:
`det(B_{k+1}) · Qwin_k = det(B_k) · occ_k`, where `occ_k` is the occurrence determinant and `Qwin_k`
the minor of `Q` on its window.  `proper_factor`:
`det(proper) · ∏ Qwin_k = det Q · ∏ occ_k`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing Finset

section Sets

theorem below_union (X Y : Finset ℕ) (t : ℕ) : below (X ∪ Y) t = below X t ∪ below Y t :=
  Finset.filter_union _ _ _

theorem above_union (X Y : Finset ℕ) (t : ℕ) : above (X ∪ Y) t = above X t ∪ above Y t :=
  Finset.filter_union _ _ _

theorem above_union_of_lt {X Y : Finset ℕ} {t : ℕ} (h : ∀ y ∈ Y, y < t) :
    above (X ∪ Y) t = above X t := by
  rw [above_union]
  have : above Y t = ∅ := by
    ext x
    simp only [above, mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hx hxt
    exact absurd (h x hx) (not_lt.2 hxt)
  rw [this, Finset.union_empty]

theorem window_union_of_lt {X Y : Finset ℕ} {lo hi : ℕ} (h : ∀ y ∈ Y, y < lo) :
    window (X ∪ Y) lo hi = window X lo hi := by
  unfold window
  rw [above_union_of_lt h]

theorem card_below_union {X Y : Finset ℕ} {t : ℕ} (hd : Disjoint X Y) (h : ∀ y ∈ Y, y < t) :
    (below (X ∪ Y) t).card = (below X t).card + Y.card := by
  rw [below_union, Finset.card_union_of_disjoint]
  · congr 1
    have : below Y t = Y := by
      ext x
      simp only [below, mem_filter, and_iff_left_iff_imp]
      exact h x
    rw [this]
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact Finset.disjoint_left.1 hd (mem_filter.1 h1).1 (mem_filter.1 h2).1

end Sets

section Peel

variable {Qr Qc : Finset ℕ} {r : ℕ} {a e : ℕ → ℕ}

/-- `Q` with the first `k` closing rows added. -/
def rowsB (Qr : Finset ℕ) (e : ℕ → ℕ) (k : ℕ) : Finset ℕ := Qr ∪ (range k).image e

/-- `Q` with the first `k` opening columns `a 1, …, a k` added. -/
def colsB (Qc : Finset ℕ) (a : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  Qc ∪ (range k).image fun j => a (j + 1)

/-- The occurrence determinant of occurrence `k + 1`. -/
noncomputable def occMinor (Qr Qc : Finset ℕ) (a e : ℕ → ℕ) (k : ℕ) : Lambda :=
  bd toep (window (insert (e k) Qr) (a (k + 1)) (e k + 1))
    (window (insert (a (k + 1)) Qc) (a (k + 1)) (e k + 1))

/-- The minor of `Q` on the window of occurrence `k + 1`. -/
noncomputable def qwinMinor (Qr Qc : Finset ℕ) (a e : ℕ → ℕ) (k : ℕ) : Lambda :=
  bd toep (window Qr (a (k + 1)) (e k + 1)) (window Qc (a (k + 1)) (e k + 1))

theorem rowsB_succ (k : ℕ) : rowsB Qr e (k + 1) = insert (e k) (rowsB Qr e k) := by
  unfold rowsB
  rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert]

theorem colsB_succ (k : ℕ) : colsB Qc a (k + 1) = insert (a (k + 1)) (colsB Qc a k) := by
  unfold colsB
  rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert]

namespace BorderData

variable (D : BorderData toep Qr Qc r a e)

include D in
theorem rows_extra_lt {k : ℕ} (hk : k < r) {y : ℕ} (hy : y ∈ (range k).image e) : y < a (k + 1) := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
  have hj' := Finset.mem_range.1 hj
  have := D.e_lt_a (i := j) (j := k + 1) (by omega) (by omega)
  exact this

include D in
theorem cols_extra_lt {k : ℕ} (hk : k < r) {y : ℕ} (hy : y ∈ (range k).image fun j => a (j + 1)) :
    y < a (k + 1) := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
  have hj' := Finset.mem_range.1 hj
  exact D.a_lt (i := j + 1) (j := k + 1) (by omega) (by omega)

include D in
theorem rows_extra_lt_e {k : ℕ} (hk : k ≤ r) {y : ℕ} (hy : y ∈ (range k).image e) : y < e k := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
  exact D.e_lt (i := j) (j := k) (by have := Finset.mem_range.1 hj; omega) hk

include D in
theorem rows_card {k : ℕ} (hk : k ≤ r) : ((range k).image e).card = k := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  by_contra hne
  have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
  have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
  rcases lt_or_gt_of_ne hne with h | h
  · have := D.e_lt (i := i) (j := j) h (by omega); omega
  · have := D.e_lt (i := j) (j := i) h (by omega); omega

include D in
theorem cols_card {k : ℕ} (hk : k ≤ r) : ((range k).image fun j => a (j + 1)).card = k := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  by_contra hne
  have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
  have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
  rcases lt_or_gt_of_ne hne with h | h
  · have := D.a_lt (i := i + 1) (j := j + 1) (by omega) (by omega); simp only at hij; omega
  · have := D.a_lt (i := j + 1) (j := i + 1) (by omega) (by omega); simp only at hij; omega

include D in
theorem rows_disj {k : ℕ} (hk : k ≤ r) : Disjoint Qr ((range k).image e) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx'
  exact D.e_not_mem j (by have := Finset.mem_range.1 hj; omega) hx

include D in
theorem cols_disj {k : ℕ} (hk : k ≤ r) : Disjoint Qc ((range k).image fun j => a (j + 1)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx'
  exact D.a_not_mem (j + 1) (by have := Finset.mem_range.1 hj; omega) hx

include D in
theorem rowsB_card {k : ℕ} (hk : k ≤ r) : (rowsB Qr e k).card = Qr.card + k := by
  unfold rowsB
  rw [Finset.card_union_of_disjoint (D.rows_disj hk), D.rows_card hk]

include D in
theorem colsB_card {k : ℕ} (hk : k ≤ r) : (colsB Qc a k).card = Qc.card + k := by
  unfold colsB
  rw [Finset.card_union_of_disjoint (D.cols_disj hk), D.cols_card hk]

include D in
/-- **One occurrence peeled off the proper board.** -/
theorem peel {k : ℕ} (hk : k < r) :
    bd toep (rowsB Qr e (k + 1)) (colsB Qc a (k + 1)) * qwinMinor Qr Qc a e k =
      bd toep (rowsB Qr e k) (colsB Qc a k) * occMinor Qr Qc a e k := by
  set t1 := a (k + 1) with ht1
  set t2 := e k + 1 with ht2
  have hlt : a (k + 1) < e k := D.open_lt k hk
  have h12 : t1 ≤ t2 := by omega
  have hek : e k ∉ Qr := D.e_not_mem k (by omega)
  have hak : a (k + 1) ∉ Qc := D.a_not_mem (k + 1) (by omega)
  have hR : (rowsB Qr e k).card = (colsB Qc a k).card := by
    rw [D.rowsB_card (by omega), D.colsB_card (by omega), D.card_eq]
  have hY : ∀ y ∈ (range k).image e, y < t1 := fun y hy => D.rows_extra_lt hk hy
  have hZ : ∀ y ∈ (range k).image (fun j => a (j + 1)), y < t1 := fun y hy =>
    D.cols_extra_lt hk hy
  -- balances of B_k
  have bal1 : Bal (rowsB Qr e k) (colsB Qc a k) t1 := by
    unfold Bal rowsB colsB
    rw [card_below_union (D.rows_disj (by omega)) hY, card_below_union (D.cols_disj (by omega)) hZ,
      D.rows_card (by omega), D.cols_card (by omega)]
    have := D.bal_a (k + 1) (by omega)
    unfold Bal at this
    rw [← ht1] at this
    omega
  have bal2 : Bal (rowsB Qr e k) (colsB Qc a k) t2 := by
    unfold Bal rowsB colsB
    rw [card_below_union (D.rows_disj (by omega)) (fun y hy => by have := hY y hy; omega),
      card_below_union (D.cols_disj (by omega)) (fun y hy => by have := hZ y hy; omega),
      D.rows_card (by omega), D.cols_card (by omega)]
    have := D.bal_e k (by omega)
    unfold Bal at this
    rw [← ht2] at this
    omega
  have hnotR : e k ∉ rowsB Qr e k := by
    unfold rowsB
    rw [Finset.mem_union]
    rintro (h | h)
    · exact hek h
    · have := D.rows_extra_lt_e (k := k) (by omega) h
      omega
  have hnotC : a (k + 1) ∉ colsB Qc a k := by
    unfold colsB
    rw [Finset.mem_union]
    rintro (h | h)
    · exact hak h
    · have := hZ _ h
      omega
  have hS' : (insert (e k) (rowsB Qr e k)).card = (insert (a (k + 1)) (colsB Qc a k)).card := by
    rw [Finset.card_insert_of_notMem hnotR, Finset.card_insert_of_notMem hnotC, hR]
  have bal1' : Bal (insert (e k) (rowsB Qr e k)) (insert (a (k + 1)) (colsB Qc a k)) t1 :=
    BorderData.bal_insert_le (by omega) le_rfl bal1
  have bal2' : Bal (insert (e k) (rowsB Qr e k)) (insert (a (k + 1)) (colsB Qc a k)) t2 :=
    BorderData.bal_insert_lt (by omega) (by omega) hnotR hnotC bal2
  have c1 := bd_cut3 toep (fun ρ c h => toep_lower ρ c h) (rowsB Qr e k) (colsB Qc a k) h12 hR
    bal1 bal2
  have c2 := bd_cut3 toep (fun ρ c h => toep_lower ρ c h) _ _ h12 hS' bal1' bal2'
  rw [← rowsB_succ, ← colsB_succ] at c2
  have eR : ∀ x : ℕ, window (rowsB Qr e k) t1 t2 = window Qr t1 t2 := fun _ =>
    window_union_of_lt hY
  have eC : window (colsB Qc a k) t1 t2 = window Qc t1 t2 := window_union_of_lt hZ
  have eR2 : above (rowsB Qr e k) t2 = above Qr t2 :=
    above_union_of_lt (fun y hy => by have := hY y hy; omega)
  have eC2 : above (colsB Qc a k) t2 = above Qc t2 :=
    above_union_of_lt (fun y hy => by have := hZ y hy; omega)
  have eb1 : below (rowsB Qr e (k + 1)) t1 = below (rowsB Qr e k) t1 := by
    rw [rowsB_succ]; exact below_insert_of_le (by omega)
  have eb2 : below (colsB Qc a (k + 1)) t1 = below (colsB Qc a k) t1 := by
    rw [colsB_succ]; exact below_insert_of_le le_rfl
  have ew1 : window (rowsB Qr e (k + 1)) t1 t2 = window (insert (e k) Qr) t1 t2 := by
    rw [rowsB_succ]
    unfold rowsB
    rw [← Finset.insert_union]
    exact window_union_of_lt hY
  have ew2 : window (colsB Qc a (k + 1)) t1 t2 = window (insert (a (k + 1)) Qc) t1 t2 := by
    rw [colsB_succ]
    unfold colsB
    rw [← Finset.insert_union]
    exact window_union_of_lt hZ
  have ea1 : above (rowsB Qr e (k + 1)) t2 = above Qr t2 := by
    rw [rowsB_succ]
    unfold rowsB
    rw [← Finset.insert_union, above_union_of_lt]
    · rw [above_insert_of_lt (by omega)]
    · exact fun y hy => by have := hY y hy; omega
  have ea2 : above (colsB Qc a (k + 1)) t2 = above Qc t2 := by
    rw [colsB_succ]
    unfold colsB
    rw [← Finset.insert_union, above_union_of_lt]
    · rw [above_insert_of_lt (by omega)]
    · exact fun y hy => by have := hZ y hy; omega
  rw [c2, eb1, eb2, ew1, ew2, ea1, ea2, c1, eR 0, eC, eR2, eC2]
  unfold qwinMinor occMinor
  ring

include D in
/-- **The proper board factors over the occurrences.** -/
theorem proper_factor {n : ℕ} (hn : n ≤ r) :
    bd toep (rowsB Qr e n) (colsB Qc a n) * ∏ k ∈ range n, qwinMinor Qr Qc a e k =
      bd toep Qr Qc * ∏ k ∈ range n, occMinor Qr Qc a e k := by
  induction n with
  | zero => simp [rowsB, colsB]
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 := ih (by omega)
    have h2 := D.peel (k := n) (by omega)
    calc bd toep (rowsB Qr e (n + 1)) (colsB Qc a (n + 1)) *
          ((∏ k ∈ range n, qwinMinor Qr Qc a e k) * qwinMinor Qr Qc a e n)
        = (bd toep (rowsB Qr e (n + 1)) (colsB Qc a (n + 1)) * qwinMinor Qr Qc a e n) *
          ∏ k ∈ range n, qwinMinor Qr Qc a e k := by ring
      _ = (bd toep (rowsB Qr e n) (colsB Qc a n) * occMinor Qr Qc a e n) *
          ∏ k ∈ range n, qwinMinor Qr Qc a e k := by rw [h2]
      _ = (bd toep (rowsB Qr e n) (colsB Qc a n) * ∏ k ∈ range n, qwinMinor Qr Qc a e k) *
          occMinor Qr Qc a e n := by ring
      _ = _ := by rw [h1]; ring

end BorderData

end Peel

end SkewRestorationClock.Windows
