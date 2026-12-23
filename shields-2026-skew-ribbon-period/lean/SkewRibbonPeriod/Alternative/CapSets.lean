/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Clock.SpliceFeas

/-!
# The modified cap table on the full beta lists

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `eq:modified-cap-table`, ordinary row `00`).

For the full beta lists `X`, `Y` of the source of span `N`, the small period `q`, the cap size `c`
and the active indices `σ`, `τ`, put `a = N - q - c` and `m = N - q`.  The modified upper coface
`Ê` has rows `{a + σ} ∪ (X ∩ [1, m])` and columns `Y ∩ [0, m]` (`rowsEg X (a + σ) m`, `colsE Y m`),
and the modified lower coface `F̂` has rows and columns the `q`-shifts of the rows and columns of
the source, with the extra column `τ` (`rowsF X q`, `colsFg Y q τ`).

`AltOrd` collects what the source supplies in the ordinary state `00`: the cap profile
(`eq:cap-height-pole`), the `g`-periodic heights of the open middle, the Boolean state
(`lem:boolean`) and the end-pole filter (`thm:end-filter`).  Its consequences are the geometric
statements of the proof of `prop:alternative-scalar`:

* `AltOrd.core_eq`: `Ê` and `F̂` have the same zero-free core;
* `AltOrd.core_heights`: the core has the height data of a connected diagram of span `m`;
* `AltOrd.hE`, `AltOrd.hF`: the end-pole filter makes the restored sets satisfy the directional
  domain `Z_Ê ∖ Z_F̂ ⊂ (0, r)`, `Z_F̂ ∖ Z_Ê ⊂ (τ, m)` (`eq:directional-domain`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts

namespace Alt

/-- The indicator of membership. -/
def bit (S : Finset ℤ) (x : ℤ) : ℤ := if x ∈ S then 1 else 0

/-- The source height `#{X > u} - #{Y > u}`. -/
def ht (X Y : Finset ℤ) (u : ℤ) : ℤ := (cnt X (u + 1) : ℤ) - cnt Y (u + 1)

theorem cnt_pred (S : Finset ℤ) (u : ℤ) :
    (cnt S u : ℤ) = cnt S (u + 1) + bit S u := by
  unfold cnt bit
  by_cases hu : u ∈ S
  · have e : S.filter (fun y => u ≤ y) = insert u (S.filter (fun y => u + 1 ≤ y)) := by
      ext y
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hy : y = u
        · exact Or.inl hy
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hu, le_refl _⟩
        · exact ⟨h1, by omega⟩
    rw [e, card_insert_of_notMem (by simp), if_pos hu]
    push_cast; ring
  · have e : S.filter (fun y => u ≤ y) = S.filter (fun y => u + 1 ≤ y) := by
      ext y
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by
          rcases h2.lt_or_eq with h | h
          · omega
          · exact absurd (h ▸ h1) hu⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
    rw [e, if_neg hu]
    push_cast; ring

theorem ht_step (X Y : Finset ℤ) (u : ℤ) :
    ht X Y (u - 1) - ht X Y u = bit X u - bit Y u := by
  unfold ht
  rw [show u - 1 + 1 = u by ring, cnt_pred X u, cnt_pred Y u]
  ring

theorem cnt_zero (S : Finset ℤ) (hS : ∀ y ∈ S, 0 ≤ y) : cnt S 0 = S.card := by
  unfold cnt
  rw [filter_true_of_mem hS]

theorem cnt_above (S : Finset ℤ) {m : ℤ} (hS : ∀ y ∈ S, y ≤ m) {x : ℤ} (hx : m < x) :
    cnt S x = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro y hy
  have := hS y hy
  omega

/-- The cap data of a source of span `N` at the period `q`, in the relative coordinates of the cap:
the height data of a connected diagram, the cap profile (`eq:cap-height-pole`) and the
`q`-periodic boundary increments of the open middle. -/
structure AltBase (X Y : Finset ℤ) (N q c σ τ : ℤ) : Prop where
  H : Heights X Y N
  hN : N ∈ X
  h0 : 0 ∈ Y
  q_pos : 0 < q
  c_nonneg : 0 ≤ c
  c_lt_a : c < N - q - c
  σ0 : 0 ≤ σ
  σc : σ ≤ c
  τ0 : 0 ≤ τ
  τc : τ ≤ c
  P1 : ∀ u, -1 ≤ u → u ≤ c →
    ht X Y (N - c + u) - ht X Y (N - q - c + u) = -(if σ ≤ u then 1 else 0)
  P2 : ∀ u, -1 ≤ u → u ≤ c → ht X Y u - ht X Y (q + u) = -(if u < τ then 1 else 0)
  per : ∀ p, c < p → p + q < N - c → bit X p - bit Y p = bit X (p + q) - bit Y (p + q)

/-- The data of the source in the ordinary state `00`: the Boolean state (`lem:boolean`, `σ` not an
added upper column and `τ` not an added lower row of the `q`-returns) and the end-pole filter
(`thm:end-filter`) on the windows. -/
structure AltOrd (X Y : Finset ℤ) (N q c σ τ : ℤ) : Prop extends AltBase X Y N q c σ τ where
  bool1 : N - q - c + σ ∈ Y → N - c + σ ∈ Y
  bool2 : q + τ ∈ X → 1 ≤ τ ∧ τ ∈ X
  f1 : ∀ v, 0 ≤ v → v ≤ c → v + q ∈ X → v ∉ X → τ < v
  f2 : ∀ v, 0 ≤ v → v ≤ c → N - q - c + v ∈ Y → N - c + v ∉ Y → v < σ

namespace AltBase

variable {X Y : Finset ℤ} {N q c σ τ : ℤ} (h : AltBase X Y N q c σ τ)

include h

theorem X_range {x : ℤ} (hx : x ∈ X) : 1 ≤ x ∧ x ≤ N := h.H.X_sub x hx

theorem Y_range {y : ℤ} (hy : y ∈ Y) : 0 ≤ y ∧ y ≤ N := h.H.Y_sub y hy

theorem cnt_X_N : cnt X N = 1 := by
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨N, ?_⟩
  ext y
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hy, h1⟩
    have := (h.X_range hy).2
    omega
  · rintro rfl
    exact ⟨h.hN, le_refl _⟩

theorem N_not_Y : N ∉ Y := by
  intro hY
  have h1 := h.H.pos N (by have := h.H.X_sub N h.hN; omega) le_rfl
  have h2 : 1 ≤ cnt Y N := by
    unfold cnt
    exact Finset.card_pos.mpr ⟨N, mem_filter.mpr ⟨hY, le_refl _⟩⟩
  have := h.cnt_X_N
  omega

theorem ht_neg_one : ht X Y (-1) = 0 := by
  unfold ht
  rw [show (-1 : ℤ) + 1 = 0 by ring, cnt_zero X (fun x hx => by have := h.X_range hx; omega),
    cnt_zero Y (fun y hy => (h.Y_range hy).1), h.H.card_eq]
  ring

theorem ht_top {u : ℤ} (hu : N ≤ u) : ht X Y u = 0 := by
  unfold ht
  rw [cnt_above X (fun x hx => (h.X_range hx).2) (by omega),
    cnt_above Y (fun y hy => (h.Y_range hy).2) (by omega)]
  simp

theorem ht_pos {u : ℤ} (h0 : 0 ≤ u) (h1 : u < N) : 1 ≤ ht X Y u := by
  have := h.H.pos (u + 1) (by omega) (by omega)
  unfold ht
  omega

/-- The first window: the rows and columns of `Ê`. -/
theorem δE {u : ℤ} (h0 : 0 ≤ u) (h1 : u ≤ c) :
    (bit X (N - c + u) - bit Y (N - c + u)) - (bit X (N - q - c + u) - bit Y (N - q - c + u)) =
      if σ = u then 1 else 0 := by
  have a := h.P1 (u - 1) (by omega) (by omega)
  have b := h.P1 u (by omega) h1
  have s1 := ht_step X Y (N - c + u)
  have s2 := ht_step X Y (N - q - c + u)
  rw [show N - c + u - 1 = N - c + (u - 1) by ring] at s1
  rw [show N - q - c + u - 1 = N - q - c + (u - 1) by ring] at s2
  split_ifs at a b ⊢ <;> omega

theorem δF {u : ℤ} (h0 : 0 ≤ u) (h1 : u ≤ c) :
    (bit X u - bit Y u) - (bit X (q + u) - bit Y (q + u)) = -(if u = τ then 1 else 0) := by
  have a := h.P2 (u - 1) (by omega) (by omega)
  have b := h.P2 u (by omega) h1
  have s1 := ht_step X Y u
  have s2 := ht_step X Y (q + u)
  rw [show q + u - 1 = q + (u - 1) by ring] at s2
  split_ifs at a b ⊢ <;> omega

/-- The difference of the boundary bits at `p` and `p + q`, on the range `[0, N - q]` of the first
window: it records exactly the two active indices. -/
theorem Dper {p : ℤ} (h0 : 0 ≤ p) (h1 : p ≤ N - q) :
    (bit X p - bit Y p) - (bit X (p + q) - bit Y (p + q)) =
      -(if p = τ then 1 else 0) - (if p = N - q - c + σ then 1 else 0) := by
  have hc := h.c_lt_a
  have hτ := h.τc
  have hσ := h.σ0
  have hσc := h.σc
  by_cases hp : p ≤ c
  · have e := h.δF (u := p) h0 hp
    rw [show q + p = p + q by ring] at e
    rw [if_neg (by omega : ¬ p = N - q - c + σ)]
    linarith
  · by_cases hp2 : p < N - q - c
    · have e := h.per p (by omega) (by omega)
      rw [if_neg (by omega : ¬ p = τ), if_neg (by omega : ¬ p = N - q - c + σ)]
      linarith
    · have e := h.δE (u := p - (N - q - c)) (by omega) (by omega)
      rw [show N - c + (p - (N - q - c)) = p + q by ring,
        show N - q - c + (p - (N - q - c)) = p by ring] at e
      rw [if_neg (by omega : ¬ p = τ)]
      by_cases hs : σ = p - (N - q - c)
      · rw [if_pos hs] at e
        rw [if_pos (by omega)]
        linarith
      · rw [if_neg hs] at e
        rw [if_neg (by omega)]
        linarith

theorem r_pos : 0 < N - q - c + σ := by
  have := h.c_lt_a; have := h.σ0; have := h.c_nonneg; omega

theorem r_le : N - q - c + σ ≤ N - q := by
  have := h.σc; omega

theorem τ_lt_r : τ < N - q - c + σ := by
  have := h.c_lt_a; have := h.τc; have := h.σ0; omega

theorem ht_m : ht X Y (N - q) = 1 := by
  have e := h.P1 (u := c) (by have := h.c_nonneg; omega) le_rfl
  rw [if_pos h.σc, show N - c + c = N by ring, show N - q - c + c = N - q by ring,
    h.ht_top le_rfl] at e
  omega

end AltBase

namespace AltOrd

variable {X Y : Finset ℤ} {N q c σ τ : ℤ} (h : AltOrd X Y N q c σ τ)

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

theorem τ_noq : q + τ ∉ Y := by
  intro hy
  have e := h.δF (u := τ) h.τ0 h.τc
  have b := h.bool2
  simp only [bit] at e
  split_ifs at e <;> first | omega | (have := b ‹_›; omega) | skip
  all_goals (have := b ‹_›; simp_all)


theorem rq_X : N - c + σ ∈ X := by
  have e := h.δE (u := σ) h.σ0 h.σc
  have hr := h.r_notX
  have b := h.bool1
  simp only [bit] at e
  split_ifs at e <;> first | assumption | (exfalso; first | omega | exact absurd (b ‹_›) ‹_›)

theorem τ_Y : τ ∈ Y := by
  by_contra hτ
  have e := h.δF (u := τ) h.τ0 h.τc
  have b := h.bool2
  simp only [bit] at e
  split_ifs at e <;> first | omega | (have := b ‹_›; exact hτ (by simp_all))

/-- The two windows `Ê`, `F̂` have the same zero-free core. -/
theorem core_eq :
    rowsEg X (N - q - c + σ) (N - q) \ colsE Y (N - q) = rowsF X q \ colsFg Y q τ ∧
    colsE Y (N - q) \ rowsEg X (N - q - c + σ) (N - q) = colsFg Y q τ \ rowsF X q := by
  have rX := h.r_notX
  have nq := h.τ_noq
  have hrp := h.r_pos
  have hrl := h.r_le
  have hτr := h.τ_lt_r
  have hτ0 := h.τ0
  have hτc := h.τc
  have hca := h.c_lt_a
  have hq := h.q_pos
  have hXr : ∀ x ∈ X, 1 ≤ x ∧ x ≤ N := fun x hx => h.X_range hx
  have hYr : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ N := fun y hy => h.Y_range hy
  have b1 := h.bool1
  have b2 : τ + q ∈ X → τ ∈ X := fun hx => (h.bool2 (by rwa [add_comm])).2
  have nq' : τ + q ∉ Y := by rwa [add_comm]
  have main : ∀ p : ℤ, ((p = N - q - c + σ ∨ p ∈ X ∧ p ≤ N - q) ∧ ¬(p ∈ Y ∧ p ≤ N - q) ↔
        (0 ≤ p ∧ p + q ∈ X) ∧ ¬(p = τ ∨ 0 ≤ p ∧ p + q ∈ Y)) ∧
      ((p ∈ Y ∧ p ≤ N - q) ∧ ¬(p = N - q - c + σ ∨ p ∈ X ∧ p ≤ N - q) ↔
        (p = τ ∨ 0 ≤ p ∧ p + q ∈ Y) ∧ ¬(0 ≤ p ∧ p + q ∈ X)) := by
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
        have e4 : p ≠ τ := by omega
        simp [e1, e2, e3, e4, h1]
    · have e1 : p ∉ X := fun hx => by have := (hXr _ hx).1; omega
      have e2 : p ∉ Y := fun hx => by have := (hYr _ hx).1; omega
      have e3 : p ≠ N - q - c + σ := by omega
      have e4 : p ≠ τ := by omega
      simp [e1, e2, e3, e4, h0]
  exact ⟨Finset.ext fun p => by
      simp only [mem_sdiff, mem_rowsEg, mem_colsE, mem_rowsF', mem_colsFg']; exact (main p).1,
    Finset.ext fun p => by
      simp only [mem_sdiff, mem_rowsEg, mem_colsE, mem_rowsF', mem_colsFg']; exact (main p).2⟩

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

/-- `eq:directional-domain`, upper side: the `Ê`-only units lie in `(0, r)`. -/
theorem hE_dom :
    ∀ z ∈ (rowsEg X (N - q - c + σ) (N - q) ∩ colsE Y (N - q)) \
      (rowsF X q ∩ colsFg Y q τ), 0 < z ∧ z < N - q - c + σ := by
  intro z hz
  simp only [mem_sdiff, mem_inter, mem_rowsEg, mem_colsE, mem_rowsF', mem_colsFg'] at hz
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
  have hq := h.q_pos
  have hXr : ∀ x ∈ X, 1 ≤ x ∧ x ≤ N := fun x hx => h.X_range hx
  have hYr : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ N := fun y hy => h.Y_range hy
  have f2z := h.f2 (z - (N - q - c))
  rw [show N - q - c + (z - (N - q - c)) = z by ring,
    show N - c + (z - (N - q - c)) = z + q by ring] at f2z
  have b2 : τ + q ∈ X → τ ∈ X := fun hx => (h.bool2 (by rwa [add_comm])).2
  have nq' : τ + q ∉ Y := by have := h.τ_noq; rwa [add_comm]
  have τY := h.τ_Y
  by_cases a1 : z ∈ X <;> by_cases a2 : z ∈ Y <;> by_cases a3 : z + q ∈ X <;>
    by_cases a4 : z + q ∈ Y <;> by_cases a5 : z = τ <;>
    by_cases a6 : z = N - q - c + σ <;> simp_all <;>
    first | omega | (have := (hXr z a1).1; omega)

/-- `eq:directional-domain`, lower side: the `F̂`-only units lie in `(τ, N - q)`. -/
theorem hF_dom :
    ∀ z ∈ (rowsF X q ∩ colsFg Y q τ) \
      (rowsEg X (N - q - c + σ) (N - q) ∩ colsE Y (N - q)), τ < z ∧ z < N - q := by
  intro z hz
  simp only [mem_sdiff, mem_inter, mem_rowsEg, mem_colsE, mem_rowsF', mem_colsFg'] at hz
  obtain ⟨⟨hA, hC⟩, hn⟩ := hz
  have hz0 : 0 ≤ z := hA.1
  have hqX : z + q ∈ X := hA.2
  have hXr : ∀ x ∈ X, 1 ≤ x ∧ x ≤ N := fun x hx => h.X_range hx
  have hYr : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ N := fun y hy => h.Y_range hy
  have hzm : z ≤ N - q := by have := (hXr _ hqX).2; omega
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
  have NY := h.N_not_Y
  have τY := h.τ_Y
  have b2 : τ + q ∈ X → τ ∈ X := fun hx => (h.bool2 (by rwa [add_comm])).2
  have nq' : τ + q ∉ Y := by have := h.τ_noq; rwa [add_comm]
  have hYlt : ∀ y ∈ Y, y < N := fun y hy =>
    lt_of_le_of_ne (hYr y hy).2 (fun e => NY (e ▸ hy))
  have f1z := h.f1 z
  have zτ : z ≠ τ := by
    rintro rfl
    exact hn ⟨Or.inr ⟨b2 hA.2, hzm⟩, τY, hzm⟩
  by_cases a1 : z ∈ X <;> by_cases a2 : z ∈ Y <;> by_cases a4 : z + q ∈ Y <;>
    by_cases a6 : z = N - q - c + σ <;> simp_all <;> try (first | omega | (have := hYlt _ a4; omega))

end AltOrd

end Alt

end SkewRibbonPeriod
