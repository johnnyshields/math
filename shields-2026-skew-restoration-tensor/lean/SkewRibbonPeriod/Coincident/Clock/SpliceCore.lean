-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/SpliceCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/SpliceCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/SpliceCore.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.SpliceMatch

/-!
# The two splices of the source have the same zero-free core

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Their private height words agree, so their
zero-free cores are identical.  Every differing unit is strictly between the actual contacts
`R_0 = r g + τ` and `C_0 = τ`."

`SpliceParent` collects what the argument reads from the full label sets of the source: the marked
windows are literal (`eq:coincident-full-flags`), and at every private position `i g + d` with
`i < r` the difference of the row and column indicators equals the one at `(i + B) g + d` (height
periodicity).  For the first window `E` (rows `rowsEg`, columns `colsE`, contact row `r g + τ`) and
the last window `F` (rows `rowsF`, columns `colsFg`, contact column `τ`) at the shift `B g`,
`core_eq` shows that the rows only `E` carries are the rows only `F` carries, and likewise for the
columns, and `diff_units` that every position where the two windows differ in being a unit is a
private position `i g + d`, `i < r`, so lies strictly between the contacts.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset

/-- The label sets of the source as the splices read them: the marked windows `J`, `K` are the
same at every band `0 ≤ i ≤ r + B`, with the extra top mark row `(r + B) g + τ` and the extra
bottom mark column `τ`, and the private records of band `i` and band `i + B` have equal indicator
differences for `i < r`. -/
structure SpliceParent (rowsH colsH J K : Finset ℤ) (g u r B τ : ℕ) : Prop where
  u_lt : u < g
  tau_pos : 0 < τ
  tau_lt : τ < u
  r_pos : 1 ≤ r
  B_pos : 1 ≤ B
  row_sub : ∀ x ∈ rowsH, 0 ≤ x ∧ x ≤ (((r + B) * g + u : ℕ) : ℤ)
  col_sub : ∀ y ∈ colsH, 0 ≤ y ∧ y ≤ (((r + B) * g + u : ℕ) : ℤ)
  tau_notin_J : (τ : ℤ) ∉ J
  tau_notin_K : (τ : ℤ) ∉ K
  mark_row : ∀ i ≤ r + B, ∀ d ≤ u,
    (((i * g + d : ℕ) : ℤ) ∈ rowsH ↔ ((d : ℤ) ∈ J ∨ (i = r + B ∧ d = τ)))
  mark_col : ∀ i ≤ r + B, ∀ d ≤ u,
    (((i * g + d : ℕ) : ℤ) ∈ colsH ↔ ((d : ℤ) ∈ K ∨ (i = 0 ∧ d = τ)))
  priv : ∀ i d : ℕ, i < r → u < d → d < g →
    ((((i * g + d : ℕ) : ℤ) ∈ colsH ∧ ((i * g + d : ℕ) : ℤ) ∉ rowsH) ↔
        ((((i + B) * g + d : ℕ) : ℤ) ∈ colsH ∧ (((i + B) * g + d : ℕ) : ℤ) ∉ rowsH)) ∧
    ((((i * g + d : ℕ) : ℤ) ∈ rowsH ∧ ((i * g + d : ℕ) : ℤ) ∉ colsH) ↔
        ((((i + B) * g + d : ℕ) : ℤ) ∈ rowsH ∧ (((i + B) * g + d : ℕ) : ℤ) ∉ colsH))

section Membership

variable {rowsH colsH : Finset ℤ} {s m rc t p : ℤ}

theorem mem_rowsEg : p ∈ rowsEg rowsH rc m ↔ p = rc ∨ (p ∈ rowsH ∧ p ≤ m) := by
  simp [rowsEg, mem_insert, mem_filter]

theorem mem_colsE : p ∈ colsE colsH m ↔ p ∈ colsH ∧ p ≤ m := by
  simp [colsE, mem_filter]

theorem mem_rowsF : p ∈ rowsF rowsH s ↔ ∃ x ∈ rowsH, s ≤ x ∧ x - s = p := by
  simp [rowsF, mem_image, mem_filter, and_assoc]

theorem mem_rowsF' : p ∈ rowsF rowsH s ↔ 0 ≤ p ∧ p + s ∈ rowsH := by
  rw [mem_rowsF]
  constructor
  · rintro ⟨x, hx, h1, rfl⟩
    refine ⟨by omega, ?_⟩
    rwa [sub_add_cancel]
  · rintro ⟨h1, h2⟩
    exact ⟨p + s, h2, by omega, by omega⟩

theorem mem_colsFg : p ∈ colsFg colsH s t ↔ p = t ∨ ∃ y ∈ colsH, s ≤ y ∧ y - s = p := by
  simp [colsFg, mem_insert, mem_image, mem_filter, and_assoc]

theorem mem_colsFg' : p ∈ colsFg colsH s t ↔ p = t ∨ (0 ≤ p ∧ p + s ∈ colsH) := by
  rw [mem_colsFg]
  refine or_congr_right ?_
  constructor
  · rintro ⟨x, hx, h1, rfl⟩
    refine ⟨by omega, ?_⟩
    rwa [sub_add_cancel]
  · rintro ⟨h1, h2⟩
    exact ⟨p + s, h2, by omega, by omega⟩

end Membership

theorem pos_inj {g i d i' d' : ℕ} (hd : d < g) (hd' : d' < g) :
    i * g + d = i' * g + d' ↔ i = i' ∧ d = d' := by
  have hg : 0 < g := by omega
  constructor
  · intro h
    have h1 : (i * g + d) / g = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hd, zero_add]
    have h2 : (i' * g + d') / g = i' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hd', zero_add]
    have h3 : (i * g + d) % g = d := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
    have h4 : (i' * g + d') % g = d' := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd']
    rw [h] at h1 h3
    exact ⟨h1.symm.trans h2, h3.symm.trans h4⟩
  · rintro ⟨rfl, rfl⟩; rfl

section Core

variable {rowsH colsH J K : Finset ℤ} {g u r B τ : ℕ}

/-- The first window's rows are all of `rc`, and the parent rows up to `m`. -/
theorem cast_shift (i d B g : ℕ) :
    ((i * g + d : ℕ) : ℤ) + ((B * g : ℕ) : ℤ) = (((i + B) * g + d : ℕ) : ℤ) := by
  push_cast; ring

theorem outside (H : SpliceParent rowsH colsH J K g u r B τ) {p : ℤ}
    (hp : p < 0 ∨ ((r * g + u : ℕ) : ℤ) < p) :
    p ∉ rowsEg rowsH ((r * g + τ : ℕ) : ℤ) ((r * g + u : ℕ) : ℤ) ∧
    p ∉ colsE colsH ((r * g + u : ℕ) : ℤ) ∧
    p ∉ rowsF rowsH ((B * g : ℕ) : ℤ) ∧
    p ∉ colsFg colsH ((B * g : ℕ) : ℤ) (τ : ℤ) := by
  have hτ := H.tau_lt
  have hτ0 := H.tau_pos
  have hrc : ((r * g + τ : ℕ) : ℤ) ≤ ((r * g + u : ℕ) : ℤ) := by exact_mod_cast (by omega)
  have hN : ((r * g + u : ℕ) : ℤ) + ((B * g : ℕ) : ℤ) = (((r + B) * g + u : ℕ) : ℤ) := by
    push_cast; ring
  have hBg : (0 : ℤ) ≤ ((B * g : ℕ) : ℤ) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_rowsEg]
    rintro (h | ⟨h1, h2⟩)
    · rcases hp with hp | hp <;> omega
    · rcases hp with hp | hp
      · have := (H.row_sub p h1).1; omega
      · omega
  · rw [mem_colsE]
    rintro ⟨h1, h2⟩
    rcases hp with hp | hp
    · have := (H.col_sub p h1).1; omega
    · omega
  · rw [mem_rowsF']
    rintro ⟨h1, h2⟩
    have := (H.row_sub _ h2).2
    rcases hp with hp | hp <;> omega
  · rw [mem_colsFg']
    rintro (h | ⟨h1, h2⟩)
    · rcases hp with hp | hp <;> omega
    · have := (H.col_sub _ h2).2
      rcases hp with hp | hp <;> omega

/-- In a marked window the two splices have the same rows and the same columns. -/
theorem marked (H : SpliceParent rowsH colsH J K g u r B τ) {i d : ℕ} (hi : i ≤ r) (hd : d ≤ u) :
    (((i * g + d : ℕ) : ℤ) ∈ rowsEg rowsH ((r * g + τ : ℕ) : ℤ) ((r * g + u : ℕ) : ℤ) ↔
      ((i * g + d : ℕ) : ℤ) ∈ rowsF rowsH ((B * g : ℕ) : ℤ)) ∧
    (((i * g + d : ℕ) : ℤ) ∈ colsE colsH ((r * g + u : ℕ) : ℤ) ↔
      ((i * g + d : ℕ) : ℤ) ∈ colsFg colsH ((B * g : ℕ) : ℤ) (τ : ℤ)) := by
  have hug := H.u_lt
  have hτ := H.tau_lt
  have hB := H.B_pos
  have hdg : d < g := by omega
  have hpm : i * g + d ≤ r * g + u := by
    have := Nat.mul_le_mul_right g hi
    omega
  have hpm' : ((i * g + d : ℕ) : ℤ) ≤ ((r * g + u : ℕ) : ℤ) := by exact_mod_cast hpm
  have e1 : (((i * g + d : ℕ) : ℤ) = ((r * g + τ : ℕ) : ℤ)) ↔ (i = r ∧ d = τ) := by
    rw [Nat.cast_inj]; exact pos_inj hdg (by omega)
  have e2 : (((i * g + d : ℕ) : ℤ) = (τ : ℤ)) ↔ (i = 0 ∧ d = τ) := by
    have := @pos_inj g i d 0 τ hdg (by omega)
    rw [zero_mul, zero_add] at this
    rw [← Nat.cast_inj (R := ℤ)] at this
    exact_mod_cast this
  have hnn : (0 : ℤ) ≤ ((i * g + d : ℕ) : ℤ) := by positivity
  have hs := cast_shift i d B g
  constructor
  · rw [mem_rowsEg, mem_rowsF', hs, e1, H.mark_row i (by omega) d hd,
      H.mark_row (i + B) (by omega) d hd]
    have : (i = r + B) ↔ False := ⟨fun h => by omega, False.elim⟩
    have h2 : (i + B = r + B) ↔ i = r := ⟨fun h => by omega, fun h => by omega⟩
    simp only [this, false_and, or_false, h2, hnn, true_and, hpm', and_true]
    tauto
  · rw [mem_colsE, mem_colsFg', hs, e2, H.mark_col i (by omega) d hd,
      H.mark_col (i + B) (by omega) d hd]
    have h2 : (i + B = 0) ↔ False := ⟨fun h => by omega, False.elim⟩
    simp only [h2, false_and, or_false, hnn, true_and, hpm', and_true]
    tauto

/-- In a private position the windows read the parent at `p` and at `p + B g`. -/
theorem private_pos (H : SpliceParent rowsH colsH J K g u r B τ) {i d : ℕ} (hi : i < r)
    (hd : u < d) (hdg : d < g) :
    (((i * g + d : ℕ) : ℤ) ∈ rowsEg rowsH ((r * g + τ : ℕ) : ℤ) ((r * g + u : ℕ) : ℤ) ↔
      ((i * g + d : ℕ) : ℤ) ∈ rowsH) ∧
    (((i * g + d : ℕ) : ℤ) ∈ colsE colsH ((r * g + u : ℕ) : ℤ) ↔
      ((i * g + d : ℕ) : ℤ) ∈ colsH) ∧
    (((i * g + d : ℕ) : ℤ) ∈ rowsF rowsH ((B * g : ℕ) : ℤ) ↔
      (((i + B) * g + d : ℕ) : ℤ) ∈ rowsH) ∧
    (((i * g + d : ℕ) : ℤ) ∈ colsFg colsH ((B * g : ℕ) : ℤ) (τ : ℤ) ↔
      (((i + B) * g + d : ℕ) : ℤ) ∈ colsH) := by
  have hτ := H.tau_lt
  have hpm : i * g + d ≤ r * g + u := by
    have := Nat.mul_le_mul_right g (show i + 1 ≤ r by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hpm' : ((i * g + d : ℕ) : ℤ) ≤ ((r * g + u : ℕ) : ℤ) := by exact_mod_cast hpm
  have e1 : ¬ (((i * g + d : ℕ) : ℤ) = ((r * g + τ : ℕ) : ℤ)) := by
    rw [Nat.cast_inj, pos_inj hdg (by omega)]; omega
  have e2 : ¬ (((i * g + d : ℕ) : ℤ) = (τ : ℤ)) := by
    have := @pos_inj g i d 0 τ hdg (by omega)
    rw [zero_mul, zero_add] at this
    rw [← Nat.cast_inj (R := ℤ)] at this
    intro h; have := this.mp (by exact_mod_cast h); omega
  have hnn : (0 : ℤ) ≤ ((i * g + d : ℕ) : ℤ) := by positivity
  have hs := cast_shift i d B g
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_rowsEg]; simp only [e1, false_or, hpm', and_true]
  · rw [mem_colsE]; simp only [hpm', and_true]
  · rw [mem_rowsF', hs]; simp only [hnn, true_and]
  · rw [mem_colsFg', hs]; simp only [e2, false_or, hnn, true_and]

/-- Every position of `[0, r g + u]` is a marked position `i g + d`, `i ≤ r`, `d ≤ u`, or a private
position `i g + d`, `i < r`, `u < d < g`. -/
theorem decompose (hug : u < g) {p : ℤ} (h0 : 0 ≤ p) (hm : p ≤ ((r * g + u : ℕ) : ℤ)) :
    ∃ i d : ℕ, p = ((i * g + d : ℕ) : ℤ) ∧ d < g ∧ ((i ≤ r ∧ d ≤ u) ∨ (i < r ∧ u < d)) := by
  have hg : 0 < g := by omega
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n : ℤ) := ⟨p.toNat, by omega⟩
  have hn : n ≤ r * g + u := by exact_mod_cast hm
  refine ⟨n / g, n % g, ?_, Nat.mod_lt n hg, ?_⟩
  · congr 1; have := Nat.div_add_mod n g; rw [mul_comm] at this; exact this.symm
  · have hdm := Nat.div_add_mod n g
    have hmod := Nat.mod_lt n hg
    by_cases hd : n % g ≤ u
    · left
      refine ⟨?_, hd⟩
      by_contra hcon
      have := Nat.mul_le_mul_right g (show r + 1 ≤ n / g by omega)
      rw [Nat.add_mul, one_mul] at this
      rw [mul_comm] at hdm
      omega
    · right
      refine ⟨?_, by omega⟩
      by_contra hcon
      have := Nat.mul_le_mul_right g (show r ≤ n / g by omega)
      rw [mul_comm] at hdm
      omega

end Core

section Result

variable {rowsH colsH J K : Finset ℤ} {g u r B τ : ℕ}

theorem pointwise (H : SpliceParent rowsH colsH J K g u r B τ) (p : ℤ) :
    ((p ∈ rowsF rowsH ((B * g : ℕ) : ℤ) ∧ p ∉ colsFg colsH ((B * g : ℕ) : ℤ) (τ : ℤ)) ↔
      (p ∈ rowsEg rowsH ((r * g + τ : ℕ) : ℤ) ((r * g + u : ℕ) : ℤ) ∧
        p ∉ colsE colsH ((r * g + u : ℕ) : ℤ))) ∧
    ((p ∈ colsFg colsH ((B * g : ℕ) : ℤ) (τ : ℤ) ∧ p ∉ rowsF rowsH ((B * g : ℕ) : ℤ)) ↔
      (p ∈ colsE colsH ((r * g + u : ℕ) : ℤ) ∧
        p ∉ rowsEg rowsH ((r * g + τ : ℕ) : ℤ) ((r * g + u : ℕ) : ℤ))) := by
  by_cases hp : p < 0 ∨ ((r * g + u : ℕ) : ℤ) < p
  · obtain ⟨a, b, c, d⟩ := outside H hp
    exact ⟨by tauto, by tauto⟩
  · push Not at hp
    obtain ⟨i, d, rfl, hdg, hcase⟩ := decompose H.u_lt hp.1 hp.2
    rcases hcase with ⟨hi, hd⟩ | ⟨hi, hdu⟩
    · obtain ⟨h1, h2⟩ := marked H hi hd
      rw [h1, h2]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · obtain ⟨a, b, c, e⟩ := private_pos H hi hdu hdg
      obtain ⟨p1, p2⟩ := H.priv i d hi hdu hdg
      rw [a, b, c, e]
      exact ⟨p2.symm, p1.symm⟩

/-- **The two splices have the same zero-free core.**  The rows only the first window carries are
the rows only the last window carries, and likewise for the columns. -/
theorem core_eq (H : SpliceParent rowsH colsH J K g u r B τ) :
    rowsF rowsH ((B * g : ℕ) : ℤ) \ colsFg colsH ((B * g : ℕ) : ℤ) (τ : ℤ) =
      rowsEg rowsH ((r * g + τ : ℕ) : ℤ) ((r * g + u : ℕ) : ℤ) \ colsE colsH ((r * g + u : ℕ) : ℤ) ∧
    colsFg colsH ((B * g : ℕ) : ℤ) (τ : ℤ) \ rowsF rowsH ((B * g : ℕ) : ℤ) =
      colsE colsH ((r * g + u : ℕ) : ℤ) \ rowsEg rowsH ((r * g + τ : ℕ) : ℤ) ((r * g + u : ℕ) : ℤ) := by
  constructor <;> ext p <;> simp only [mem_sdiff]
  · exact (pointwise H p).1
  · exact (pointwise H p).2

/-- **Every unit on which the two splices differ is a private position strictly between the
contacts.** -/
theorem diff_units (H : SpliceParent rowsH colsH J K g u r B τ) (p : ℤ)
    (hp : ¬ ((p ∈ rowsEg rowsH ((r * g + τ : ℕ) : ℤ) ((r * g + u : ℕ) : ℤ) ∧
        p ∈ colsE colsH ((r * g + u : ℕ) : ℤ)) ↔
      (p ∈ rowsF rowsH ((B * g : ℕ) : ℤ) ∧ p ∈ colsFg colsH ((B * g : ℕ) : ℤ) (τ : ℤ)))) :
    (τ : ℤ) < p ∧ p < ((r * g + τ : ℕ) : ℤ) := by
  have hτ := H.tau_lt
  have hug := H.u_lt
  by_cases hq : p < 0 ∨ ((r * g + u : ℕ) : ℤ) < p
  · obtain ⟨a, b, c, d⟩ := outside H hq
    exact absurd (by tauto) hp
  · push Not at hq
    obtain ⟨i, d, rfl, hdg, hcase⟩ := decompose H.u_lt hq.1 hq.2
    rcases hcase with ⟨hi, hd⟩ | ⟨hi, hd⟩
    · obtain ⟨h1, h2⟩ := marked H hi hd
      exact absurd (by rw [h1, h2]) hp
    · have hpm : (i + 1) * g ≤ r * g := Nat.mul_le_mul_right g (by omega)
      rw [Nat.add_mul, one_mul] at hpm
      have hlt : (τ : ℕ) < i * g + d := by omega
      have hlt2 : i * g + d < r * g + τ := by omega
      exact ⟨by exact_mod_cast hlt, by exact_mod_cast hlt2⟩

end Result

end SkewRibbonPeriod
