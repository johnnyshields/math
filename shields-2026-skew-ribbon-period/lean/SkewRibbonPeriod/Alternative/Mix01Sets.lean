/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.CapSets

/-!
# The modified cap table on the full beta lists, mixed state `01`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `eq:modified-cap-table`, row `mixed 01`, and the proof of
`prop:alternative-scalar`, "Mixed `01` follows from the row-extension mirror and the same outward
exclusions").

For the full beta lists `X`, `Y` of the source of span `N`, the small period `q`, the cap size `c`
and the active indices `σ`, `τ`, put `a = N - q - c`, `m = N - q`, `r = a + σ`.  In state `01` the
modified upper coface `Ê` is the one of the ordinary state, with rows `{r} ∪ (X ∩ [1, m])` and
columns `Y ∩ [0, m]` (`rowsEg X r m`, `colsE Y m`), and the modified lower coface `F̂` has rows the
`q`-shifted rows of the source with the row `τ` deleted (`rowsF X q`, erased at `τ`) and columns the
`q`-shifted columns of the source (`colsFs Y q`).

`AltMix01` collects what the source supplies in the mixed state `01`: the cap profile
(`eq:cap-height-pole`), the `q`-periodic increments of the open middle, the upper ordinary Boolean
state (`σ` a return column only if a cap column), the mixed one limit of the lower end (`τ` a lower
return row, `q + τ ∈ X`, that is not a cap row, `τ ∉ X`), and the end-pole filter in state `01`
(missing lower cap columns at or above `τ`, added upper return columns below `σ`).  Its
consequences are the geometric statements of the proof:

* `AltMix01.core_eq`: `Ê` and `F̂` have the same zero-free core;
* `AltMix01.core_heights`: the core has the height data of a connected diagram of span `m`;
* `AltMix01.hE_dom`: the filter gives the row-extension domain `Z_Ê ∖ Z_F̂ ⊂ (τ, r)`.

The standing data of the row-extension lemma (`r` a row and `0` a column of both windows) are
consequences of the same data (`AltMix01.r_mem_F`, `AltMix01.zero_mem_F`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts

namespace Alt

/-- The rows of the modified lower coface `F̂` in state `01`: the row `τ` is deleted. -/
def rowsF01 (X : Finset ℤ) (q τ : ℤ) : Finset ℤ := (rowsF X q).erase τ

/-- The columns of the modified lower coface `F̂` in state `01`: the `q`-shifted columns. -/
def colsFs (Y : Finset ℤ) (q : ℤ) : Finset ℤ := (Y.filter (q ≤ ·)).image (· - q)

theorem mem_rowsF01 {X : Finset ℤ} {q τ p : ℤ} :
    p ∈ rowsF01 X q τ ↔ p ≠ τ ∧ 0 ≤ p ∧ p + q ∈ X := by
  simp [rowsF01, mem_erase, mem_rowsF']

theorem mem_colsFs {Y : Finset ℤ} {q p : ℤ} : p ∈ colsFs Y q ↔ 0 ≤ p ∧ p + q ∈ Y := by
  unfold colsFs
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, h1⟩, rfl⟩
    exact ⟨by omega, by rwa [sub_add_cancel]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p + q, ⟨h2, by omega⟩, by omega⟩

/-- The data of the source in the mixed state `01`: the cap profile, the upper Boolean state, the
mixed one limit of the lower end (`τ` a lower return row that is not a cap row), and the end-pole
filter on the windows of state `01`. -/
structure AltMix01 (X Y : Finset ℤ) (N q c σ τ : ℤ) : Prop extends AltBase X Y N q c σ τ where
  bool1 : N - q - c + σ ∈ Y → N - c + σ ∈ Y
  hτq : q + τ ∈ X
  hτX : τ ∉ X
  f1 : ∀ v, 0 ≤ v → v ≤ c → v ∈ Y → q + v ∉ Y → τ ≤ v
  f2 : ∀ v, 0 ≤ v → v ≤ c → N - q - c + v ∈ Y → N - c + v ∉ Y → v < σ

namespace AltMix01

variable {X Y : Finset ℤ} {N q c σ τ : ℤ} (h : AltMix01 X Y N q c σ τ)

include h

/-- `σ` is not an upper return row: `a + σ ∉ I_R`. -/
theorem r_notX : N - q - c + σ ∉ X := by
  intro hr
  have e := h.δE (u := σ) h.σ0 h.σc
  have b := h.bool1
  have hD : ∀ S : Finset ℤ, ∀ x, bit S x = 0 ∨ bit S x = 1 := fun S x => by
    unfold bit; split_ifs <;> simp
  by_cases h1 : N - q - c + σ ∈ Y
  · have h2 := b h1
    simp only [bit, if_pos hr, if_pos h1, if_pos h2, if_true] at e
    have := hD X (N - c + σ)
    simp only [bit] at this
    split_ifs at this e <;> omega
  · simp only [bit, if_pos hr, if_neg h1, if_true] at e
    have := hD X (N - c + σ)
    have := hD Y (N - c + σ)
    simp only [bit] at *
    split_ifs at * <;> omega

theorem rq_X : N - c + σ ∈ X := by
  have e := h.δE (u := σ) h.σ0 h.σc
  have hr := h.r_notX
  have b := h.bool1
  simp only [bit] at e
  split_ifs at e <;> first | assumption | (exfalso; first | omega | exact absurd (b ‹_›) ‹_›)

/-- The column `q` is a column of the source: the column `0` of `F̂`. -/
theorem q_Y : q ∈ Y := by
  have e := h.δF (u := 0) le_rfl h.c_nonneg
  have hX0 : (0 : ℤ) ∉ X := fun hx => by have := (h.X_range hx).1; omega
  have hY0 := h.h0
  have hτq := h.hτq
  simp only [bit] at e
  by_cases hτ : τ = 0
  · subst hτ
    simp only [add_zero] at hτq
    split_ifs at e <;> first | omega | simp_all
  · split_ifs at e <;> first | omega | simp_all

/-- The two windows `Ê`, `F̂` have the same zero-free core. -/
theorem core_eq :
    rowsEg X (N - q - c + σ) (N - q) \ colsE Y (N - q) = rowsF01 X q τ \ colsFs Y q ∧
    colsE Y (N - q) \ rowsEg X (N - q - c + σ) (N - q) = colsFs Y q \ rowsF01 X q τ := by
  have rX := h.r_notX
  have hrp := h.r_pos
  have hrl := h.r_le
  have hτr := h.τ_lt_r
  have hτ0 := h.τ0
  have hτc := h.τc
  have hca := h.c_lt_a
  have hq := h.q_pos
  have hτq := h.hτq
  have hτX := h.hτX
  have hXr : ∀ x ∈ X, 1 ≤ x ∧ x ≤ N := fun x hx => h.X_range hx
  have hYr : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ N := fun y hy => h.Y_range hy
  have b1 := h.bool1
  have eτ : q + τ ∈ Y ↔ τ ∈ Y := by
    have e := h.δF (u := τ) h.τ0 h.τc
    simp only [bit] at e
    split_ifs at e <;> first | omega | simp_all
  have hτq' : τ + q ∈ X := by rwa [add_comm]
  have eτ' : τ + q ∈ Y ↔ τ ∈ Y := by rwa [add_comm]
  have main : ∀ p : ℤ, ((p = N - q - c + σ ∨ p ∈ X ∧ p ≤ N - q) ∧ ¬(p ∈ Y ∧ p ≤ N - q) ↔
        (p ≠ τ ∧ 0 ≤ p ∧ p + q ∈ X) ∧ ¬(0 ≤ p ∧ p + q ∈ Y)) ∧
      ((p ∈ Y ∧ p ≤ N - q) ∧ ¬(p = N - q - c + σ ∨ p ∈ X ∧ p ≤ N - q) ↔
        (0 ≤ p ∧ p + q ∈ Y) ∧ ¬(p ≠ τ ∧ 0 ≤ p ∧ p + q ∈ X)) := by
    intro p
    by_cases h0 : 0 ≤ p
    · by_cases h1 : p ≤ N - q
      · have d := h.Dper h0 h1
        simp only [bit] at d
        by_cases a1 : p ∈ X <;> by_cases a2 : p ∈ Y <;> by_cases a3 : p + q ∈ X <;>
          by_cases a4 : p + q ∈ Y <;> by_cases a5 : p = τ <;>
          by_cases a6 : p = N - q - c + σ <;> simp_all <;> omega
      · have e1 : p + q ∉ X := fun hx => by have := (hXr _ hx).2; omega
        have e2 : p + q ∉ Y := fun hx => by have := (hYr _ hx).2; omega
        have e3 : p ≠ N - q - c + σ := by omega
        simp [e1, e2, e3, h1]
    · have e1 : p ∉ X := fun hx => by have := (hXr _ hx).1; omega
      have e2 : p ∉ Y := fun hx => by have := (hYr _ hx).1; omega
      have e3 : p ≠ N - q - c + σ := by omega
      simp [e1, e2, e3, h0]
  exact ⟨Finset.ext fun p => by
      simp only [mem_sdiff, mem_rowsEg, mem_colsE, mem_rowsF01, mem_colsFs]; exact (main p).1,
    Finset.ext fun p => by
      simp only [mem_sdiff, mem_rowsEg, mem_colsE, mem_rowsF01, mem_colsFs]; exact (main p).2⟩

/-- The first window's rows and columns: the counts above `x`. -/
theorem cnt_diff_E {x : ℤ} (hx : x ≤ N - q + 1) :
    (cnt (rowsEg X (N - q - c + σ) (N - q)) x : ℤ) - cnt (colsE Y (N - q)) x =
      (if x ≤ N - q - c + σ then 1 else 0) + ht X Y (x - 1) - ht X Y (N - q) := by
  have hr := h.r_notX
  have e1 : (cnt (rowsEg X (N - q - c + σ) (N - q)) x : ℤ) =
      cnt (X.filter (· ≤ N - q)) x + (if x ≤ N - q - c + σ then 1 else 0 : ℤ) := by
    unfold rowsEg
    rw [cnt_insert (fun hm => hr (mem_filter.mp hm).1) x]
    push_cast
    split_ifs <;> simp
  have e2 : cnt (colsE Y (N - q)) x = cnt (Y.filter (· ≤ N - q)) x := rfl
  have f1 := cnt_filter_le X (m := N - q) (x := x) hx
  have f2 := cnt_filter_le Y (m := N - q) (x := x) hx
  unfold ht
  rw [show x - 1 + 1 = x by ring]
  have := h.ht_m
  unfold ht at this
  omega

/-- **The common core is a connected zero-free diagram of span `N - q`.** -/
theorem core_heights :
    Heights (rowsEg X (N - q - c + σ) (N - q) \ colsE Y (N - q))
      (colsE Y (N - q) \ rowsEg X (N - q - c + σ) (N - q)) (N - q) := by
  have hrp := h.r_pos
  have hrl := h.r_le
  have hca := h.c_lt_a
  have hq := h.q_pos
  set A := rowsEg X (N - q - c + σ) (N - q) with hA
  set C := colsE Y (N - q) with hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs1 : ∀ y ∈ A \ C, 0 ≤ y := fun y hy => by
      have := (mem_sdiff.mp hy).1
      rw [hA, mem_rowsEg] at this
      rcases this with rfl | ⟨hx, -⟩
      · omega
      · have := (h.X_range hx).1; omega
    have hs2 : ∀ y ∈ C \ A, 0 ≤ y := fun y hy => by
      have := (mem_sdiff.mp hy).1
      rw [hC, mem_colsE] at this
      exact (h.Y_range this.1).1
    have d := cnt_sdiff_sub A C 0
    rw [cnt_zero _ hs1, cnt_zero _ hs2] at d
    have e := h.cnt_diff_E (x := 0) (by omega)
    rw [← hA, ← hC] at e
    have h0 := h.ht_neg_one
    rw [if_pos (by omega)] at e
    rw [show (0 : ℤ) - 1 = -1 by ring, h0, h.ht_m] at e
    omega
  · intro x hx
    have := (mem_sdiff.mp hx).1
    rw [hA, mem_rowsEg] at this
    rcases this with rfl | ⟨hx', h2⟩
    · exact ⟨by omega, hrl⟩
    · exact ⟨(h.X_range hx').1, h2⟩
  · intro y hy
    have := (mem_sdiff.mp hy).1
    rw [hC, mem_colsE] at this
    exact ⟨(h.Y_range this.1).1, this.2⟩
  · intro x hx1 hxm
    have d := cnt_sdiff_sub A C x
    have e := h.cnt_diff_E (x := x) (by omega)
    rw [← hA, ← hC] at e
    rw [h.ht_m] at e
    suffices hh : (1 : ℤ) ≤ (cnt (A \ C) x : ℤ) - cnt (C \ A) x by omega
    rw [d, e]
    by_cases hxr : x ≤ N - q - c + σ
    · rw [if_pos hxr]
      have := h.ht_pos (u := x - 1) (by omega) (by omega)
      omega
    · rw [if_neg hxr]
      have := h.σ0
      have := h.σc
      have hP := h.P1 (u := x - 1 - (N - q - c)) (by omega) (by omega)
      rw [if_pos (by omega), show N - c + (x - 1 - (N - q - c)) = x - 1 + q by ring,
        show N - q - c + (x - 1 - (N - q - c)) = x - 1 by ring] at hP
      have := h.ht_pos (u := x - 1 + q) (by omega) (by omega)
      omega

/-- `eq:extension-domain`, row mirror: the `Ê`-only units lie in `(τ, r)`. -/
theorem hE_dom :
    ∀ z ∈ (rowsEg X (N - q - c + σ) (N - q) ∩ colsE Y (N - q)) \
      (rowsF01 X q τ ∩ colsFs Y q), τ < z ∧ z < N - q - c + σ := by
  intro z hz
  simp only [mem_sdiff, mem_inter, mem_rowsEg, mem_colsE, mem_rowsF01, mem_colsFs] at hz
  obtain ⟨⟨hA, hC⟩, hn⟩ := hz
  have hz0 : 0 ≤ z := (h.Y_range hC.1).1
  have hzm : z ≤ N - q := hC.2
  have d := h.Dper hz0 hzm
  simp only [bit] at d
  have rX := h.r_notX
  have rq := h.rq_X
  have b1 := h.bool1
  have hrp := h.r_pos
  have hτr := h.τ_lt_r
  have hca := h.c_lt_a
  have hσ := h.σ0
  have hσc := h.σc
  have hτc := h.τc
  have hτ0 := h.τ0
  have hq := h.q_pos
  have hτq := h.hτq
  have hτX := h.hτX
  have hXr : ∀ x ∈ X, 1 ≤ x ∧ x ≤ N := fun x hx => h.X_range hx
  have hYr : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ N := fun y hy => h.Y_range hy
  have f1z := h.f1 z hz0
  rw [add_comm q z] at f1z
  have f2z := h.f2 (z - (N - q - c))
  rw [show N - q - c + (z - (N - q - c)) = z by ring,
    show N - c + (z - (N - q - c)) = z + q by ring] at f2z
  have eτ : q + τ ∈ Y ↔ τ ∈ Y := by
    have e := h.δF (u := τ) h.τ0 h.τc
    simp only [bit] at e
    split_ifs at e <;> first | omega | simp_all
  have hτq' : τ + q ∈ X := by rwa [add_comm]
  have eτ' : τ + q ∈ Y ↔ τ ∈ Y := by rwa [add_comm]
  by_cases a1 : z ∈ X <;> by_cases a2 : z ∈ Y <;> by_cases a3 : z + q ∈ X <;>
    by_cases a4 : z + q ∈ Y <;> by_cases a5 : z = τ <;>
    by_cases a6 : z = N - q - c + σ <;> simp_all <;>
    first | omega | (have := (hXr z a1).1; omega)

end AltMix01

end Alt

end SkewRibbonPeriod
