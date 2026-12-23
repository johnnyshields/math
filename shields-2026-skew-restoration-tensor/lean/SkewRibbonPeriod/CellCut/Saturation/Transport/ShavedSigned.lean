-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/ShavedSigned.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/ShavedSigned.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/ShavedSigned.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.TopFrame
import SkewRibbonPeriod.CellCut.Saturation.Transport.ShavedTop
import SkewRibbonPeriod.CellCut.Saturation.Contraction.MinimumChild

/-!
# The signed top statement on the shaved board

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the subsection "The original unit records and
simultaneous cut signs": `ShavedTopSigned` on the shaved board `B_t`.

Deleting the window rows `W` and their unit columns `W - 1` pairs each retained row `ρ k` with the
retained column `γ k = ρ (k + 1) - 1`, and the last retained row with the last column
(`shaved_col`).  So every subdiagonal entry of `B_t` is an original subdiagonal entry at a
retained row; `B_t` is again a strictly decreasing upper Hessenberg board with gaps in `{0, 1}`,
it has no zero-gap edge in the window, and its gap-one edges are exactly the original ones
(`shaved_gOne`).  `topCut_dom` and `cofC_eq_window` then give `ShavedTopSigned` with the sign
`(-1)` to the number of gap-one lower betas in `[t, L + t - 1]` (`shavedTopSigned`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

/-- The lower betas of the gap-one edges of a board. -/
def BoardG {s : ℕ} (X Y : Fin s → ℤ) (v : ℤ) : Prop := ∃ j ∈ gapOne X Y, Y j = v

/-- The column paired with the retained row `k`. -/
def shavedCol {s d : ℕ} (ρ : Fin d → Fin s) (hs : 1 ≤ s) (k : Fin d) : Fin s :=
  if h : k.val + 1 < d then ⟨(ρ ⟨k.val + 1, h⟩).val - 1, by have := (ρ ⟨k.val + 1, h⟩).2; omega⟩
  else ⟨s - 1, by omega⟩

section Shaved

variable {s L : ℕ} {X Y : Fin s → ℤ} {t : ℤ} {d : ℕ} {ρ γ : Fin d → Fin s}
  (hρ : StrictMono ρ) (hγ : StrictMono γ) (hd : d + (windowRows L X Y t).card = s)
  (hρr : ∀ x, x ∈ Set.range ρ ↔ x ∉ windowRows L X Y t)
  (hγr : ∀ x, x ∈ Set.range γ ↔ x ∉ (windowRows L X Y t).image ucol)

include hρ hρr in
theorem shaved_row_zero (hs : 1 ≤ s) : ∃ h : 0 < d, ρ ⟨0, h⟩ = ⟨0, hs⟩ := by
  have h0 : (⟨0, hs⟩ : Fin s) ∉ windowRows L X Y t := fun h => by
    have := windowRows_pos X Y t h; simp at this
  obtain ⟨m, hm⟩ := (hρr _).mpr h0
  have hd0 : 0 < d := by have := m.2; omega
  refine ⟨hd0, ?_⟩
  have : ρ ⟨0, hd0⟩ ≤ ρ m := hρ.monotone (by rw [Fin.le_def]; simp)
  rw [hm] at this
  exact Fin.ext (by rw [Fin.le_def] at this; simp at this ⊢; omega)

include hρ hρr in
theorem shaved_row_pos (k : Fin d) (hk : 0 < k.val) : 1 ≤ (ρ k).val := by
  have hs : 1 ≤ s := by have := (ρ k).2; omega
  obtain ⟨hd0, h0⟩ := shaved_row_zero hρ hρr hs
  have := hρ (show (⟨0, hd0⟩ : Fin d) < k from by rw [Fin.lt_def]; simpa using hk)
  rw [h0, Fin.lt_def] at this
  simp only at this; omega

include hρ hγ hd hρr hγr in
/-- **The column of a retained row.** -/
theorem shaved_col (hs : 1 ≤ s) : γ = shavedCol ρ hs := by
  classical
  have hcard : ((windowRows L X Y t).image ucol)ᶜ.card = d := by
    rw [card_compl, Fintype.card_fin, card_image_of_injOn (ucol_injOn (L := L) X Y t)]
    have := hd; omega
  have hmem : ∀ k, shavedCol ρ hs k ∈ ((windowRows L X Y t).image ucol)ᶜ := by
    intro k
    rw [mem_compl, mem_image]
    rintro ⟨r, hr, hu⟩
    have hr1 := windowRows_pos X Y t hr
    unfold shavedCol at hu
    split_ifs at hu with h
    · have hp := shaved_row_pos hρ hρr ⟨k.val + 1, h⟩ (by simp)
      have hrv : r = ρ ⟨k.val + 1, h⟩ := by
        apply Fin.ext
        have := congrArg Fin.val hu
        simp only [ucol] at this; omega
      exact (hρr _).mp ⟨_, hrv.symm⟩ hr
    · have := congrArg Fin.val hu
      simp only [ucol] at this
      have := r.2; omega
  have hmono : StrictMono (shavedCol ρ hs) := by
    intro a b hab
    rw [Fin.lt_def] at hab ⊢
    unfold shavedCol
    have hb : (b : ℕ) < d := b.2
    split_ifs with h1 h2 h2
    · have := hρ (show (⟨a.val + 1, h1⟩ : Fin d) < ⟨b.val + 1, h2⟩ from by
        rw [Fin.lt_def]; simp; omega)
      rw [Fin.lt_def] at this
      have := shaved_row_pos hρ hρr ⟨a.val + 1, h1⟩ (by simp)
      simp only; omega
    · have := (ρ ⟨a.val + 1, h1⟩).2
      have := shaved_row_pos hρ hρr ⟨a.val + 1, h1⟩ (by simp)
      simp only; omega
    · omega
    · omega
  have hγm : ∀ k, γ k ∈ ((windowRows L X Y t).image ucol)ᶜ := fun k => by
    rw [mem_compl]; exact (hγr _).mp ⟨k, rfl⟩
  rw [orderEmbOfFin_unique hcard hγm hγ, orderEmbOfFin_unique hcard hmem hmono]

end Shaved

section Board

variable {s L : ℕ} {X Y : Fin s → ℤ} {t : ℤ}
  (hX : StrictAnti X) (hY : StrictAnti Y) (hr : ∀ i, Y i < X i)
  (hH : ∀ i j : Fin s, j.val + 1 < i.val → X i < Y j)
  (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1)
  (hL : 2 ≤ L)

theorem extX_comp {d : ℕ} (ρ : Fin d → Fin s) {k : ℕ} (hk : k < d) :
    extX (X ∘ ρ) k = X (ρ ⟨k, hk⟩) := by simp [extX, hk]

theorem extY_comp {d : ℕ} (γ : Fin d → Fin s) {k : ℕ} (hk : k < d) :
    extY (Y ∘ γ) k = Y (γ ⟨k, hk⟩) := by simp [extY, hk]

include hX hY hr hH hg hL in
/-- **`ShavedTopSigned` on the shaved board of a live cut.** -/
theorem shavedTopSigned (hs : 1 ≤ s) (hX0 : (L : ℤ) + t ≤ X ⟨0, hs⟩)
    (hYl : Y ⟨s - 1, by omega⟩ < t)
    (hdown : BoardG X Y ((L : ℤ) + t - 1) → BoardG X Y (t - 1))
    (hup : BoardG X Y (t - 1) → BoardG X Y ((L : ℤ) + t - 1))
    {d : ℕ} {ρ γ : Fin d → Fin s} (hρ : StrictMono ρ) (hγ : StrictMono γ)
    (hd : d + (windowRows L X Y t).card = s)
    (hρr : ∀ x, x ∈ Set.range ρ ↔ x ∉ windowRows L X Y t)
    (hγr : ∀ x, x ∈ Set.range γ ↔ x ∉ (windowRows L X Y t).image ucol) :
    ShavedTopSigned L (X ∘ ρ) (Y ∘ γ) t (gCount (BoardG X Y) t ((L : ℤ) + t - 1)) := by
  classical
  have hcol := shaved_col hρ hγ hd hρr hγr hs
  obtain ⟨hd0, hρ0⟩ := shaved_row_zero hρ hρr hs
  set x := extX (X ∘ ρ) with hxdef
  set y := extY (Y ∘ γ) with hydef
  have hxk : ∀ k (hk : k < d), x k = X (ρ ⟨k, hk⟩) := fun k hk => extX_comp ρ hk
  have hyk : ∀ k (hk : k < d), y k = Y (γ ⟨k, hk⟩) := fun k hk => extY_comp γ hk
  -- the paired column
  have hγin : ∀ k (h : k + 1 < d), (γ ⟨k, by omega⟩).val = (ρ ⟨k + 1, h⟩).val - 1 := by
    intro k h; rw [hcol]; simp [shavedCol, h]
  have hγlast : (γ ⟨d - 1, by omega⟩).val = s - 1 := by
    rw [hcol]; simp [shavedCol, show ¬ (d - 1 + 1 < d) by omega]
  have hρpos : ∀ k (hk : k < d), 0 < k → 1 ≤ (ρ ⟨k, hk⟩).val :=
    fun k hk h => shaved_row_pos hρ hρr ⟨k, hk⟩ h
  have hρlt : ∀ a b (ha : a < d) (hb : b < d), a < b → (ρ ⟨a, ha⟩).val < (ρ ⟨b, hb⟩).val :=
    fun a b ha hb h => hρ (show (⟨a, ha⟩ : Fin d) < ⟨b, hb⟩ from h)
  have hγge : ∀ k (hk : k < d), (ρ ⟨k, hk⟩).val ≤ (γ ⟨k, hk⟩).val := by
    intro k hk
    by_cases h : k + 1 < d
    · rw [hγin k h]; have := hρlt k (k + 1) hk h (by omega); omega
    · have e : (⟨k, hk⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [e, hγlast]; have := (ρ ⟨d - 1, by omega⟩).2; omega
  -- the board hypotheses of `topCut_dom` on the shaved board
  have hxa : ∀ i j, i < j → j < d → x j < x i := by
    intro i j hij hj
    rw [hxk i (by omega), hxk j hj]
    exact hX (hρ (show (⟨i, by omega⟩ : Fin d) < ⟨j, hj⟩ from hij))
  have hya : ∀ i j, i < j → j < d → y j < y i := by
    intro i j hij hj
    rw [hyk i (by omega), hyk j hj]
    exact hY (hγ (show (⟨i, by omega⟩ : Fin d) < ⟨j, hj⟩ from hij))
  have hrs : ∀ i, i < d → y i < x i := by
    intro i hi
    rw [hxk i hi, hyk i hi]
    have := hY.antitone (show ρ ⟨i, hi⟩ ≤ γ ⟨i, hi⟩ from hγge i hi)
    have := hr (ρ ⟨i, hi⟩); omega
  -- an edge of the shaved board is the original edge at a retained row
  have hedge : ∀ k (h : k + 1 < d), ∃ j : Fin s, (j.val + 1 = (ρ ⟨k + 1, h⟩).val) ∧
      x (k + 1) = X (ρ ⟨k + 1, h⟩) ∧ y k = Y j := by
    intro k h
    refine ⟨γ ⟨k, by omega⟩, ?_, hxk _ h, hyk k (by omega)⟩
    rw [hγin k h]; have := hρpos (k + 1) h (by omega); omega
  have hgs : ∀ k, k + 1 < d → x (k + 1) - y k = 0 ∨ x (k + 1) - y k = 1 := by
    intro k h
    obtain ⟨j, hj, hx, hy⟩ := hedge k h
    rw [hx, hy]; exact hg j _ hj.symm
  have hHs : ∀ r c, c + 1 < r → r < d → x r < y c := by
    intro r c hcr hr'
    rw [hxk r hr', hyk c (by omega)]
    apply hH
    rw [hγin c (by omega)]
    have := hρlt (c + 1) r (by omega) hr' hcr
    have := hρpos (c + 1) (by omega) (by omega)
    omega
  have hzs : ∀ k, k + 1 < d → x (k + 1) = y k → ¬ (t ≤ y k ∧ y k < L + t) := by
    intro k h he hw
    obtain ⟨j, hj, hx, hy⟩ := hedge k h
    rw [hx, hy] at he
    rw [hy] at hw
    apply (hρr (ρ ⟨k + 1, h⟩)).mp ⟨_, rfl⟩
    simp only [windowRows, mem_filter, mem_univ, true_and]
    exact ⟨j, hj, he, hw⟩
  -- the marked block `[p, q]`
  have hP : ((range d).filter fun i => (L : ℤ) + t ≤ x i).Nonempty :=
    ⟨0, by simp [hd0, hxk 0 hd0, hρ0, hX0]⟩
  have hQ : ((range d).filter fun j => y j < t).Nonempty := by
    refine ⟨d - 1, ?_⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    rw [hyk (d - 1) (by omega)]
    have : γ ⟨d - 1, by omega⟩ = ⟨s - 1, by omega⟩ := Fin.ext hγlast
    rw [this]; exact hYl
  set p := ((range d).filter fun i => (L : ℤ) + t ≤ x i).max' hP
  set q := ((range d).filter fun j => y j < t).min' hQ
  have hpmem := (mem_filter.mp (max'_mem _ hP))
  have hqmem := (mem_filter.mp (min'_mem _ hQ))
  have hpd : p < d := mem_range.mp hpmem.1
  have hqd : q < d := mem_range.mp hqmem.1
  have hxp : (L : ℤ) + t ≤ x p := hpmem.2
  have hyq : y q < t := hqmem.2
  have hxp' : ∀ i, p < i → i < d → x i < L + t := by
    intro i hpi hi
    by_contra hc
    have : i ≤ p := le_max' _ i (mem_filter.mpr ⟨mem_range.mpr hi, by omega⟩)
    omega
  have hyq' : ∀ j, j < q → t ≤ y j := by
    intro j hj
    by_contra hc
    have : q ≤ j := min'_le _ j (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩)
    omega
  have hpq : p ≤ q := by
    by_contra hc
    have h1 : x p ≤ x (q + 1) := by
      rcases Nat.eq_or_lt_of_le (show q + 1 ≤ p by omega) with h | h
      · rw [h]
      · exact (hxa _ _ h hpd).le
    rcases hgs q (by omega) with h | h <;> omega
  obtain ⟨hdom, hcoef⟩ := topCut_dom hxa hya hrs hgs hHs hL hpq hqd hxp hxp' hyq hyq' hzs d
    (by omega) le_rfl
  -- the gap-one edges of the shaved board are the original ones
  have hG : ∀ v, GOne x y d v ↔ BoardG X Y v := by
    intro v
    constructor
    · rintro ⟨k, hk, h1, hv⟩
      obtain ⟨j, hj, hx, hy⟩ := hedge k hk
      refine ⟨j, ?_, by rw [← hy]; exact hv⟩
      rw [mem_gapOne (by have := (ρ ⟨k + 1, hk⟩).2; omega)]
      have e : (⟨j.val + 1, by have := (ρ ⟨k + 1, hk⟩).2; omega⟩ : Fin s) = ρ ⟨k + 1, hk⟩ :=
        Fin.ext hj
      rw [e, ← hx, ← hy]; exact h1
    · rintro ⟨j, hj, hv⟩
      have hjs := gapOne_lt hj
      have h1 := (mem_gapOne hjs).mp hj
      have hnot : (⟨j.val + 1, hjs⟩ : Fin s) ∉ windowRows L X Y t := by
        simp only [windowRows, mem_filter, mem_univ, true_and, not_exists, not_and]
        intro k hk hXk
        have : k = j := Fin.ext (by simp at hk; omega)
        subst this
        omega
      obtain ⟨m, hm⟩ := (hρr _).mpr hnot
      have hm0 : 0 < m.val := by
        by_contra hc
        have : m = ⟨0, hd0⟩ := Fin.ext (by simp; omega)
        rw [this, hρ0] at hm
        have := congrArg Fin.val hm; simp at this
      obtain ⟨k, hk⟩ : ∃ k, m.val = k + 1 := ⟨m.val - 1, by omega⟩
      have hkd : k + 1 < d := by have := m.2; omega
      have em : m = ⟨k + 1, hkd⟩ := Fin.ext hk
      refine ⟨k, hkd, ?_, ?_⟩
      · obtain ⟨j', hj', hx, hy⟩ := hedge k hkd
        rw [← em, hm] at hj' hx
        have : j' = j := Fin.ext (by simp at hj'; omega)
        rw [hx, hy, this]; exact h1
      · obtain ⟨j', hj', hx, hy⟩ := hedge k hkd
        rw [← em, hm] at hj'
        have : j' = j := Fin.ext (by simp at hj'; omega)
        rw [hy, this]; exact hv
  have hdown' : GOne x y d ((L : ℤ) + t - 1) → GOne x y d (t - 1) := by
    rw [hG, hG]; exact hdown
  have hup' : GOne x y d (t - 1) → GOne x y d ((L : ℤ) + t - 1) := by
    rw [hG, hG]; exact hup
  have hsign := cofC_eq_window hxa hya hgs hpq hqd hxp hxp' hyq hyq' hzs hdown' hup' (by omega)
  have hGeq : GOne x y d = BoardG X Y := funext fun v => propext (hG v)
  rw [hGeq] at hsign
  have hcut : physCut L (X ∘ ρ) (Y ∘ γ) t = topCut L x y t d := (topCut_eq_physCut _ _).symm
  have hdegτ := degree_tauC (L := L) (x := x) (y := y) hpq (show q + 1 ≤ d by omega)
  refine ⟨⟨tauC L x y p q d, hdegτ, ?_⟩, tauC L x y p q d, hdegτ, ?_, ?_⟩
  · rw [hcut, hcoef, hsign]; exact pow_ne_zero _ (by norm_num)
  · rw [hcut, hcoef, hsign]
  · intro e he hc hne
    rw [hcut] at hc
    exact hdom.2 e he hc hne

end Board

end SkewRibbonPeriod
