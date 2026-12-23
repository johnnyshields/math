/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PoleStarts.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.WindowShift
import SkewRestorationClock.Ribbon.BoardChain

/-!
# The pole list of a color is the set of its starts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): the increasing start list `x_1 < ⋯ < x_q` of
`board_poleData` is the set `startsColor e s` of the starts of the color `s` of the board
(`startsColor_eq_image`, `board_poleData_starts`).  A column is a start iff it is the least column
of its block (`isStart_iff_min`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- A column is a start iff it is the least column of its block. -/
theorem isStart_iff_min (c : C) :
    IsStart e c ↔ ∀ d : C, compIdx e d = compIdx e c → c ≤ d := by
  classical
  constructor
  · intro hst d hd
    by_contra hn
    have hlt : ((d : Fin (m + 1)) : ℕ) < (c : Fin (m + 1)) := not_le.mp hn
    have := compIdx_lt_of_cut (e := e) (d := ((c : Fin (m + 1)) : ℕ)) (fun c' hc' => hst c' hc')
      (c := d) (c₀ := c) hlt le_rfl
    omega
  · intro hmin
    by_contra hns
    -- the largest start below `c`
    obtain ⟨t, ht, htmax⟩ := (Finset.univ.filter fun s : C =>
      ((s : Fin (m + 1)) : ℕ) ≤ (c : Fin (m + 1)) ∧ IsStart e s).exists_max_image
      (fun s => ((s : Fin (m + 1)) : ℕ)) (by
        refine ⟨⟨(C.min' ⟨c.1, c.2⟩), Finset.min'_mem _ _⟩, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.min'_le _ _ c.2, fun d hd => ?_⟩
        exact absurd (Finset.min'_le C d.1 d.2) (not_le.mpr hd))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht htmax
    have htc : ((t : Fin (m + 1)) : ℕ) < (c : Fin (m + 1)) := by
      rcases ht.1.lt_or_eq with h | h
      · exact h
      · exact absurd (by have : t = c := Subtype.ext (Fin.ext h); rw [← this]; exact ht.2) hns
    have hcomp : compIdx e t = compIdx e c := by
      apply le_antisymm (compIdx_mono ht.1)
      unfold compIdx
      refine Finset.card_le_card fun u hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨htmax u hu, hu.2⟩
    have := hmin t hcomp
    have : ((c : Fin (m + 1)) : ℕ) ≤ (t : Fin (m + 1)) := this
    omega

open Classical in
/-- **The start list of a color.**  Strictly increasing data `x` whose entries `x_1, …, x_q` are the
opening columns of the blocks associated to `s` (and every such opening column occurs) list the set
`startsColor e s`. -/
theorem startsColor_eq_image {s : Lambda} {q : ℕ} {x : ℕ → ℕ}
    (h5 : ∀ i, 1 ≤ i → i ≤ q → ∃ c : C, ((c : Fin (m + 1)) : ℕ) = x i ∧
      Associated s (bdet e (compIdx e c)) ∧ ∀ d : C, compIdx e d = compIdx e c → c ≤ d)
    (h6 : ∀ c : C, Associated s (bdet e (compIdx e c)) →
      (∀ d : C, compIdx e d = compIdx e c → c ≤ d) →
        ∃ i, 1 ≤ i ∧ i ≤ q ∧ x i = ((c : Fin (m + 1)) : ℕ)) :
    startsColor e s = (Finset.Icc 1 q).image x := by
  ext y
  rw [mem_startsColor]
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨c, ⟨hst, hass⟩, rfl⟩
    obtain ⟨i, h1, h2, h3⟩ := h6 c hass ((isStart_iff_min c).mp hst)
    exact ⟨i, ⟨h1, h2⟩, h3⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    obtain ⟨c, hc, hass, hmin⟩ := h5 i h1 h2
    exact ⟨c, ⟨(isStart_iff_min c).mpr hmin, hass⟩, hc⟩

/-- **`board_poleData` in terms of starts.**  The pole data of the board along the color `s`: the
strictly increasing list `x_1 < ⋯ < x_q` is `startsColor e s`, with `x_0 = 0`, the pole bounds of
`U` and the leading coefficient at each `x_i`. -/
theorem board_poleData_starts
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (h0 : 0 ∉ C)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p) :
    ∃ (q : ℕ) (x : ℕ → ℕ), x 0 = 0 ∧ (∀ i j, i < j → j ≤ q → x i < x j) ∧
      startsColor e s = (Finset.Icc 1 q).image x ∧
      (∀ p, p ≤ m → PoleLE (ι (coeff p (unitU m L jtSeries))) ((poleOrd q x p : ℕ) : ℤ)) ∧
      (∀ i, i ≤ q → x i ≤ m → LeadS (ι (coeff (x i) (unitU m L jtSeries))) i) := by
  obtain ⟨q, x, hx0, hxm, hUB, hUE, h5, h6⟩ := board_poleData he hweak h0 hL hs hirr ι hι
  exact ⟨q, x, hx0, hxm, startsColor_eq_image h5 h6, hUB, hUE⟩

end SkewRestorationClock.Ribbon
