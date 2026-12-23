/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.CapSets

/-!
# The modified cap table on the full beta lists, mixed state `10`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `eq:modified-cap-table`, row `mixed 10`, and the proof of
`prop:alternative-scalar`, "For mixed `10` put `v = a + σ` and `t = τ`").

For the full beta lists `X`, `Y` of the source of span `N`, the small period `q`, the cap size `c`
and the active indices `σ`, `τ`, put `a = N - q - c`, `m = N - q`, `v = a + σ`.  In state `10` the
modified upper coface `Ê` has rows `X ∩ [1, m]` and columns `(Y ∩ [0, m]) ∖ {v}` (`rowsE10`,
`colsE10`), and the modified lower coface `F̂` has rows and columns the `q`-shifts of the rows and
columns of the source, with the extra column `τ` (`rowsF X q`, `colsFg Y q τ`).

`AltMix10` collects what the source supplies in the mixed state `10`: the cap profile
(`eq:cap-height-pole`), the `q`-periodic increments of the open middle, the mixed one limit
(`v ∈ Y`, `v + q ∉ Y`: `σ` is a return column that is not a cap column), the Boolean state of the
lower end, and the end-pole filter in state `10` (added lower return rows above `τ`, missing upper
cap rows at or below `σ`).  Its consequences are the geometric statements of the proof:

* `AltMix10.core_eq`: `Ê` and `F̂` have the same zero-free core;
* `AltMix10.core_heights`: the core has the height data of a connected diagram of span `m`;
* `AltMix10.v_cases`: `v` is a common core row (`v ∈ X`, `v + q ∈ X`) or absent from every list;
* `AltMix10.hF_dom`: the filter gives the extension domain `Z_F̂ ∖ Z_Ê ⊂ (τ, v)`
  (`eq:extension-domain`).

The standing hypothesis `m ∈ X ∪ Z_Ê` of the extension lemma is not a separate input: the core is a
connected diagram of span `m`, so `m` is one of its rows.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts

namespace Alt

/-- The rows of the modified upper coface `Ê` in state `10`. -/
def rowsE10 (X : Finset ℤ) (m : ℤ) : Finset ℤ := X.filter (· ≤ m)

/-- The columns of the modified upper coface `Ê` in state `10`: the column `v` is deleted. -/
def colsE10 (Y : Finset ℤ) (m v : ℤ) : Finset ℤ := (colsE Y m).erase v

theorem mem_rowsE10 {X : Finset ℤ} {m p : ℤ} : p ∈ rowsE10 X m ↔ p ∈ X ∧ p ≤ m := by
  simp [rowsE10, mem_filter]

theorem mem_colsE10 {Y : Finset ℤ} {m v p : ℤ} :
    p ∈ colsE10 Y m v ↔ p ≠ v ∧ p ∈ Y ∧ p ≤ m := by
  simp [colsE10, mem_erase, mem_colsE]

/-- The data of the source in the mixed state `10`: the cap profile, the mixed one limit
(`σ` a return column that is not a cap column), the Boolean state of the lower end, and the
end-pole filter on the windows of state `10`. -/
structure AltMix10 (X Y : Finset ℤ) (N q c σ τ : ℤ) : Prop extends AltBase X Y N q c σ τ where
  hv : N - q - c + σ ∈ Y
  hvq : N - c + σ ∉ Y
  bool2 : q + τ ∈ X → 1 ≤ τ ∧ τ ∈ X
  f1 : ∀ v, 0 ≤ v → v ≤ c → v + q ∈ X → v ∉ X → τ < v
  f2 : ∀ v, 0 ≤ v → v ≤ c → N - c + v ∈ X → N - q - c + v ∉ X → v ≤ σ

namespace AltMix10

variable {X Y : Finset ℤ} {N q c σ τ : ℤ} (h : AltMix10 X Y N q c σ τ)

include h

theorem τ_noq : q + τ ∉ Y := by
  intro hy
  have e := h.δF (u := τ) h.τ0 h.τc
  have b := h.bool2
  simp only [bit] at e
  split_ifs at e <;> first | omega | skip
  all_goals (have := b ‹_›; simp_all)

theorem τ_Y : τ ∈ Y := by
  by_contra hτ
  have e := h.δF (u := τ) h.τ0 h.τc
  have b := h.bool2
  simp only [bit] at e
  split_ifs at e <;> first | omega | (have := b ‹_›; exact hτ (by simp_all))

/-- `v` is a common row of the two cofaces or absent from all lists. -/
theorem v_cases : (N - q - c + σ ∈ X ∧ N - c + σ ∈ X) ∨
    (N - q - c + σ ∉ X ∧ N - c + σ ∉ X) := by
  have d := h.Dper (p := N - q - c + σ) h.r_pos.le h.r_le
  have hτr := h.τ_lt_r
  have hv := h.hv
  have hvq := h.hvq
  rw [show N - q - c + σ + q = N - c + σ by ring, ite_eq_right_iff.mpr (fun h => by omega),
    ite_eq_left_iff.mpr (fun h => absurd rfl h)] at d
  simp only [bit] at d
  by_cases a1 : N - q - c + σ ∈ X <;> by_cases a2 : N - c + σ ∈ X <;> simp_all

/-- The two windows `Ê`, `F̂` have the same zero-free core. -/
theorem core_eq :
    rowsE10 X (N - q) \ colsE10 Y (N - q) (N - q - c + σ) = rowsF X q \ colsFg Y q τ ∧
    colsE10 Y (N - q) (N - q - c + σ) \ rowsE10 X (N - q) = colsFg Y q τ \ rowsF X q := by
  have nq := h.τ_noq
  have hrp := h.r_pos
  have hrl := h.r_le
  have hτr := h.τ_lt_r
  have hτ0 := h.τ0
  have hτc := h.τc
  have hca := h.c_lt_a
  have hq := h.q_pos
  have hv := h.hv
  have hvq : N - q - c + σ + q ∉ Y := by
    rw [show N - q - c + σ + q = N - c + σ by ring]; exact h.hvq
  have hXr : ∀ x ∈ X, 1 ≤ x ∧ x ≤ N := fun x hx => h.X_range hx
  have hYr : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ N := fun y hy => h.Y_range hy
  have b2 : τ + q ∈ X → τ ∈ X := fun hx => (h.bool2 (by rwa [add_comm])).2
  have nq' : τ + q ∉ Y := by rwa [add_comm]
  have τY := h.τ_Y
  have hvc := h.v_cases
  have main : ∀ p : ℤ, ((p ∈ X ∧ p ≤ N - q) ∧ ¬(p ≠ N - q - c + σ ∧ p ∈ Y ∧ p ≤ N - q) ↔
        (0 ≤ p ∧ p + q ∈ X) ∧ ¬(p = τ ∨ 0 ≤ p ∧ p + q ∈ Y)) ∧
      ((p ≠ N - q - c + σ ∧ p ∈ Y ∧ p ≤ N - q) ∧ ¬(p ∈ X ∧ p ≤ N - q) ↔
        (p = τ ∨ 0 ≤ p ∧ p + q ∈ Y) ∧ ¬(0 ≤ p ∧ p + q ∈ X)) := by
    intro p
    by_cases h0 : 0 ≤ p
    · by_cases h1 : p ≤ N - q
      · have d := h.Dper h0 h1
        simp only [bit] at d
        by_cases a1 : p ∈ X <;> by_cases a2 : p ∈ Y <;> by_cases a3 : p + q ∈ X <;>
          by_cases a4 : p + q ∈ Y <;> by_cases a5 : p = τ <;>
          by_cases a6 : p = N - q - c + σ <;> simp_all
      · have e1 : p + q ∉ X := fun hx => by have := (hXr _ hx).2; omega
        have e2 : p + q ∉ Y := fun hx => by have := (hYr _ hx).2; omega
        have e4 : p ≠ τ := by omega
        simp [e1, e2, e4, h1]
    · have e1 : p ∉ X := fun hx => by have := (hXr _ hx).1; omega
      have e2 : p ∉ Y := fun hx => by have := (hYr _ hx).1; omega
      have e4 : p ≠ τ := by omega
      simp [e1, e2, e4, h0]
  exact ⟨Finset.ext fun p => by
      simp only [mem_sdiff, mem_rowsE10, mem_colsE10, mem_rowsF', mem_colsFg']; exact (main p).1,
    Finset.ext fun p => by
      simp only [mem_sdiff, mem_rowsE10, mem_colsE10, mem_rowsF', mem_colsFg']; exact (main p).2⟩

/-- The first window's rows and columns: the counts above `x`. -/
theorem cnt_diff_E {x : ℤ} (hx : x ≤ N - q + 1) :
    (cnt (rowsE10 X (N - q)) x : ℤ) - cnt (colsE10 Y (N - q) (N - q - c + σ)) x =
      (if x ≤ N - q - c + σ then 1 else 0) + ht X Y (x - 1) - ht X Y (N - q) := by
  have hr := h.r_le
  have hrp := h.r_pos
  have hmem : N - q - c + σ ∈ colsE Y (N - q) := by
    rw [mem_colsE]; exact ⟨h.hv, hr⟩
  have e1 : (cnt (colsE Y (N - q)) x : ℤ) =
      cnt (colsE10 Y (N - q) (N - q - c + σ)) x + (if x ≤ N - q - c + σ then 1 else 0 : ℤ) := by
    conv_lhs => rw [← insert_erase hmem]
    rw [cnt_insert (notMem_erase _ _) x]
    push_cast
    split_ifs <;> simp [colsE10]
  have e2 : cnt (rowsE10 X (N - q)) x = cnt (X.filter (· ≤ N - q)) x := rfl
  have e3 : cnt (colsE Y (N - q)) x = cnt (Y.filter (· ≤ N - q)) x := rfl
  have f1 := cnt_filter_le X (m := N - q) (x := x) hx
  have f2 := cnt_filter_le Y (m := N - q) (x := x) hx
  unfold ht
  rw [show x - 1 + 1 = x by ring]
  have := h.ht_m
  unfold ht at this
  omega

/-- **The common core is a connected zero-free diagram of span `N - q`.** -/
theorem core_heights :
    Heights (rowsE10 X (N - q) \ colsE10 Y (N - q) (N - q - c + σ))
      (colsE10 Y (N - q) (N - q - c + σ) \ rowsE10 X (N - q)) (N - q) := by
  have hrp := h.r_pos
  have hrl := h.r_le
  have hca := h.c_lt_a
  have hq := h.q_pos
  set A := rowsE10 X (N - q) with hA
  set C := colsE10 Y (N - q) (N - q - c + σ) with hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs1 : ∀ y ∈ A \ C, 0 ≤ y := fun y hy => by
      have := (mem_sdiff.mp hy).1
      rw [hA, mem_rowsE10] at this
      have := (h.X_range this.1).1; omega
    have hs2 : ∀ y ∈ C \ A, 0 ≤ y := fun y hy => by
      have := (mem_sdiff.mp hy).1
      rw [hC, mem_colsE10] at this
      exact (h.Y_range this.2.1).1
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
    rw [hA, mem_rowsE10] at this
    exact ⟨(h.X_range this.1).1, this.2⟩
  · intro y hy
    have := (mem_sdiff.mp hy).1
    rw [hC, mem_colsE10] at this
    exact ⟨(h.Y_range this.2.1).1, this.2.2⟩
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

/-- `eq:extension-domain`: the `F̂`-only units lie in `(τ, v)`. -/
theorem hF_dom :
    ∀ z ∈ (rowsF X q ∩ colsFg Y q τ) \
      (rowsE10 X (N - q) ∩ colsE10 Y (N - q) (N - q - c + σ)),
      τ < z ∧ z < N - q - c + σ := by
  intro z hz
  simp only [mem_sdiff, mem_inter, mem_rowsE10, mem_colsE10, mem_rowsF', mem_colsFg'] at hz
  obtain ⟨⟨hA, hC⟩, hn⟩ := hz
  have hz0 : 0 ≤ z := hA.1
  have hqX : z + q ∈ X := hA.2
  have hXr : ∀ x ∈ X, 1 ≤ x ∧ x ≤ N := fun x hx => h.X_range hx
  have hYr : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ N := fun y hy => h.Y_range hy
  have hzm : z ≤ N - q := by have := (hXr _ hqX).2; omega
  have d := h.Dper hz0 hzm
  simp only [bit] at d
  have hrp := h.r_pos
  have hτr := h.τ_lt_r
  have hca := h.c_lt_a
  have hσ := h.σ0
  have hσc := h.σc
  have hτc := h.τc
  have hτ0 := h.τ0
  have hq := h.q_pos
  have hv := h.hv
  have hvq : N - q - c + σ + q ∉ Y := by
    rw [show N - q - c + σ + q = N - c + σ by ring]; exact h.hvq
  have τY := h.τ_Y
  have b2 : τ + q ∈ X → τ ∈ X := fun hx => (h.bool2 (by rwa [add_comm])).2
  have nq' : τ + q ∉ Y := by have := h.τ_noq; rwa [add_comm]
  have f1z := h.f1 z
  have f2z := h.f2 (z - (N - q - c))
  rw [show N - q - c + (z - (N - q - c)) = z by ring,
    show N - c + (z - (N - q - c)) = z + q by ring] at f2z
  by_cases a1 : z ∈ X <;> by_cases a2 : z ∈ Y <;> by_cases a4 : z + q ∈ Y <;>
    by_cases a5 : z = τ <;> by_cases a6 : z = N - q - c + σ <;> simp_all <;> omega

end AltMix10

end Alt

end SkewRibbonPeriod
