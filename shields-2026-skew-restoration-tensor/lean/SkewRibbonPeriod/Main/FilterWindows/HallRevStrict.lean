-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HallRevStrict.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HallRevStrict.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HallRevStrict.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.QReturn

/-!
# The returns at a horizon beyond the template period

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `eq:vacancy-template`) for the reverse ordered case of `prop:clocks`.

A template whose reference lists are the `a g`-translate bands of `S` has, under `𝒫(g, c)`, the
same strict core at the horizon `h g` for every `h` with `2 h ≤ L`, whether the horizon is below
the template period (`qReturn_strict`) or above it (`qReturn_strict_rev`): only the
`g`-periodicity of the heights between the two bands enters.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing Response

set_option maxHeartbeats 800000 in
/-- **The returns at a horizon `h g` above the template period `a g` have the strict core of the
template.** -/
theorem qReturn_strict_rev {S : Diagram} (hS : IsConnectedSkew S) {g r L a h : ℕ}
    (hP : HasPHeights S g r) (hspan : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hah : a < h) (hhL : 2 * h ≤ L) (ha : 1 ≤ a) {T : CapTemplate} (hc : T.c = r)
    (e1 : T.refRows = refRowsOf S ((a * g : ℕ) : ℤ) r)
    (e2 : T.refCols = refColsOf S ((a * g : ℕ) : ℤ) r)
    (e3 : T.lowRefRows = lowRowsOf S ((a * g : ℕ) : ℤ) r)
    (e4 : T.lowRefCols = lowColsOf S ((a * g : ℕ) : ℤ) r) :
    refRowsOf S ((h * g : ℕ) : ℤ) r \ refColsOf S ((h * g : ℕ) : ℤ) r = T.I₀ ∧
    refColsOf S ((h * g : ℕ) : ℤ) r \ refRowsOf S ((h * g : ℕ) : ℤ) r = T.C₀ ∧
    lowRowsOf S ((h * g : ℕ) : ℤ) r \ lowColsOf S ((h * g : ℕ) : ℤ) r = T.I₀ ∧
    lowColsOf S ((h * g : ℕ) : ℤ) r \ lowRowsOf S ((h * g : ℕ) : ℤ) r = T.C₀ := by
  have hg : 0 < g := by omega
  have hdiv : span S / g = L := by
    rw [hspan, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hrg, zero_add]
  have hpz : ((a * g : ℕ) : ℤ) = (a : ℤ) * g := by push_cast; ring
  have hqz : ((h * g : ℕ) : ℤ) = (h : ℤ) * g := by push_cast; ring
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspan
  have hrg' : (r : ℤ) < g := by exact_mod_cast hrg
  have hr0' : (0 : ℤ) < r := by exact_mod_cast hr0
  have hBg : (g : ℤ) ≤ (a : ℤ) * g := by
    have : (1 : ℤ) ≤ a := by exact_mod_cast ha
    nlinarith
  have hAB : (a : ℤ) * g + g ≤ (h : ℤ) * g := by
    have : (a : ℤ) + 1 ≤ h := by exact_mod_cast hah
    nlinarith
  have hLA : 2 * ((h : ℤ) * g) ≤ (L : ℤ) * g := by
    have : (2 * h : ℤ) ≤ L := by exact_mod_cast hhL
    nlinarith
  have sing1 : ∀ j : ℕ, j < L →
      SkewGluing.height S (minContent S + ((r : ℤ) + (j : ℤ) * g)) = 1 := fun j hj => by
    have := (hP.2.2.2.2 j (by rw [hdiv]; exact hj)).1
    rw [isSingletonAt_iff_height] at this
    push_cast at this; exact this
  have shift : ∀ x : ℤ, (r : ℤ) ≤ x → x + ((h : ℤ) * g - (a : ℤ) * g) < (L : ℤ) * g →
      SkewGluing.height S (minContent S + (x + ((h : ℤ) * g - (a : ℤ) * g))) =
        SkewGluing.height S (minContent S + x) := fun x hx hxL => by
    have hx0 : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have ex : ((x.toNat + (h - a) * g : ℕ) : ℤ) = x + ((h : ℤ) * g - (a : ℤ) * g) := by
      push_cast [Nat.cast_sub hah.le]; rw [hx0]; ring
    have h' := heights_shift hP (h - a) x.toNat (by omega) (by
      rw [hdiv]
      have : ((x.toNat + (h - a) * g : ℕ) : ℤ) < ((L * g : ℕ) : ℤ) := by
        rw [ex]; push_cast; exact hxL
      exact_mod_cast this)
    rw [ex, hx0] at h'
    exact h'
  have hH : ∀ u, -1 ≤ u → u ≤ (r : ℤ) → T.hD u =
      (((refRowsOf S ((h * g : ℕ) : ℤ) r).filter fun i => u < i).card : ℤ) -
        (((refColsOf S ((h * g : ℕ) : ℤ) r).filter fun j => u < j).card : ℤ) := by
    intro u hu0 hu1
    have hlo : (1 : ℤ) ≤ span S - ((a * g : ℕ) : ℤ) - r := by rw [hpz, hNz]; linarith
    have hloq : (1 : ℤ) ≤ span S - ((h * g : ℕ) : ℤ) - r := by rw [hqz, hNz]; linarith
    have hbp := band_height hS hlo hu0 (hi := (span S : ℤ) - ((a * g : ℕ) : ℤ))
      (by linarith) (by rw [hpz]; linarith)
    have hbq := band_height hS hloq hu0 (hi := (span S : ℤ) - ((h * g : ℕ) : ℤ))
      (by linarith) (by rw [hqz]; linarith)
    have hr := CapTemplate.refHeight_eq (T := T) u
    rw [e1, e2] at hr
    unfold refRowsOf refColsOf at hr ⊢
    have htopp : SkewGluing.height S (minContent S + ((span S : ℤ) - ((a * g : ℕ) : ℤ))) = 1 := by
      have := sing1 (L - a) (by omega)
      rw [show (r : ℤ) + ((L - a : ℕ) : ℤ) * g = (span S : ℤ) - ((a * g : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show a ≤ L by omega)]; rw [hNz]; ring] at this
      exact this
    have htopq : SkewGluing.height S (minContent S + ((span S : ℤ) - ((h * g : ℕ) : ℤ))) = 1 := by
      have := sing1 (L - h) (by omega)
      rw [show (r : ℤ) + ((L - h : ℕ) : ℤ) * g = (span S : ℤ) - ((h * g : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show h ≤ L by omega)]; rw [hNz]; ring] at this
      exact this
    have hsh := shift ((span S : ℤ) - ((h * g : ℕ) : ℤ) - r + u) (by rw [hqz, hNz]; linarith)
      (by rw [hqz, hNz]; linarith)
    rw [show (span S : ℤ) - ((h * g : ℕ) : ℤ) - r + u + ((h : ℤ) * g - (a : ℤ) * g) =
      (span S : ℤ) - ((a * g : ℕ) : ℤ) - r + u by rw [hpz, hqz, hNz]; ring] at hsh
    simp only [hpz, hqz] at hbp hbq hr htopp htopq hsh ⊢
    linarith
  have hHL : ∀ u, -1 ≤ u → u ≤ (r : ℤ) → T.hD u =
      (((lowRowsOf S ((h * g : ℕ) : ℤ) r).filter fun i => u < i).card : ℤ) -
        (((lowColsOf S ((h * g : ℕ) : ℤ) r).filter fun j => u < j).card : ℤ) := by
    intro u hu0 hu1
    have hbp := band_height hS (lo := ((a * g : ℕ) : ℤ)) (hi := ((a * g : ℕ) : ℤ) + r)
      (by rw [hpz]; linarith) hu0 (by linarith) (by rw [hpz, hNz]; linarith)
    have hbq := band_height hS (lo := ((h * g : ℕ) : ℤ)) (hi := ((h * g : ℕ) : ℤ) + r)
      (by rw [hqz]; linarith) hu0 (by linarith) (by rw [hqz, hNz]; linarith)
    have hr := CapTemplate.lowRefHeight_eq (T := T) u
    rw [e3, e4] at hr
    unfold lowRowsOf lowColsOf at hr ⊢
    have htopp : SkewGluing.height S (minContent S + (((a * g : ℕ) : ℤ) + r)) = 1 := by
      have := sing1 a (by omega)
      rw [show (r : ℤ) + (a : ℤ) * g = ((a * g : ℕ) : ℤ) + r by rw [hpz]; ring] at this
      exact this
    have htopq : SkewGluing.height S (minContent S + (((h * g : ℕ) : ℤ) + r)) = 1 := by
      have := sing1 h (by omega)
      rw [show (r : ℤ) + (h : ℤ) * g = ((h * g : ℕ) : ℤ) + r by rw [hqz]; ring] at this
      exact this
    have hsh := shift ((a : ℤ) * g + u) (by linarith) (by linarith)
    rw [show (a : ℤ) * g + u + ((h : ℤ) * g - (a : ℤ) * g) = ((h * g : ℕ) : ℤ) + u by
      rw [hqz]; ring] at hsh
    simp only [hpz, hqz] at hbp hbq hr htopp htopq hsh ⊢
    linarith
  have hI : ∀ x ∈ T.I₀, 0 ≤ x ∧ x ≤ (r : ℤ) := fun x hx => by
    have := T.core_range x (Finset.mem_union_left _ hx); rw [hc] at this; exact this
  have hC : ∀ x ∈ T.C₀, 0 ≤ x ∧ x ≤ (r : ℤ) := fun x hx => by
    have := T.core_range x (Finset.mem_union_right _ hx); rw [hc] at this; exact this
  obtain ⟨a1, a2⟩ := strict_eq_of_height (fun x hx => refRowsOf_range hx)
    (fun x hx => refColsOf_range hx) hI hC T.core_disjoint (fun u h0 h1 => by
      have := hH u h0 h1; simp only [CapTemplate.hD] at this; linarith)
  obtain ⟨b1, b2⟩ := strict_eq_of_height (fun x hx => lowRowsOf_range hx)
    (fun x hx => lowColsOf_range hx) hI hC T.core_disjoint (fun u h0 h1 => by
      have := hHL u h0 h1; simp only [CapTemplate.hD] at this; linarith)
  exact ⟨a1, a2, b1, b2⟩

end SkewRibbonPeriod
