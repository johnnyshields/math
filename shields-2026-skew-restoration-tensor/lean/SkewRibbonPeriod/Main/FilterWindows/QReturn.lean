-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/QReturn.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/QReturn.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/QReturn.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.CapFilter
import SkewRibbonPeriod.Main.Filter.ActualInstance

/-!
# The `q`-return lists against the strict core of the cap template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `eq:reference-differences`, `eq:vacancy-template`: "the strict core is
shared; the return sets may differ in their common betas").

A pair of lists in `[0, c]` is determined, up to common elements, by its height function
`#{X > u} - #{Y > u}`: the strict rows `X ∖ Y` are the down-jumps and the strict columns `Y ∖ X`
the up-jumps (`strict_eq_of_height`).  Hence a `q`-return pair whose height is the core height
`h_D` of the cap template has strict part `(I₀, C₀)` and is the core joined to its common
elements (`return_eq_core_union`).  `qUpperUnits` and `qLowerUnits` are those common elements for
the upper and lower `q`-returns, `upperUnits_disjoint` and `lowerUnits_disjoint` the disjointness
the response setup asks of a unit set.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Finset

/-- The one-step change of the height of a list. -/
theorem ind_of_height_step (S : Finset ℤ) (x : ℤ) :
    (if x ∈ S then (1 : ℤ) else 0) =
      ((S.filter (fun y => x - 1 < y)).card : ℤ) - (S.filter (fun y => x < y)).card := by
  have := CapTemplate.card_filter_pred_gt S x
  omega

/-- **A pair of lists in `[0, c]` is its height function's jump set, up to common elements.** -/
theorem strict_eq_of_height {X Y I C : Finset ℤ} {c : ℤ}
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x ≤ c) (hY : ∀ x ∈ Y, 0 ≤ x ∧ x ≤ c)
    (hI : ∀ x ∈ I, 0 ≤ x ∧ x ≤ c) (hC : ∀ x ∈ C, 0 ≤ x ∧ x ≤ c) (hIC : Disjoint I C)
    (h : ∀ u, -1 ≤ u → u ≤ c →
      ((X.filter fun i => u < i).card : ℤ) - (Y.filter fun j => u < j).card =
        ((I.filter fun i => u < i).card : ℤ) - (C.filter fun j => u < j).card) :
    X \ Y = I ∧ Y \ X = C := by
  have key : ∀ x : ℤ, (if x ∈ X then (1 : ℤ) else 0) - (if x ∈ Y then 1 else 0) =
      (if x ∈ I then 1 else 0) - (if x ∈ C then 1 else 0) := by
    intro x
    by_cases hx : 0 ≤ x ∧ x ≤ c
    · rw [ind_of_height_step X, ind_of_height_step Y, ind_of_height_step I, ind_of_height_step C]
      have h1 := h (x - 1) (by omega) (by omega)
      have h2 := h x (by omega) hx.2
      omega
    · have a : x ∉ X := fun hm => hx (hX x hm)
      have b : x ∉ Y := fun hm => hx (hY x hm)
      have c' : x ∉ I := fun hm => hx (hI x hm)
      have d : x ∉ C := fun hm => hx (hC x hm)
      simp [a, b, c', d]
  constructor
  · ext x
    have k := key x
    have hd : x ∈ I → x ∉ C := fun hm hm' => Finset.disjoint_left.mp hIC hm hm'
    simp only [Finset.mem_sdiff]
    by_cases a : x ∈ X <;> by_cases b : x ∈ Y <;> by_cases c' : x ∈ I <;> by_cases d : x ∈ C <;>
      simp_all
  · ext x
    have k := key x
    have hd : x ∈ I → x ∉ C := fun hm hm' => Finset.disjoint_left.mp hIC hm hm'
    simp only [Finset.mem_sdiff]
    by_cases a : x ∈ X <;> by_cases b : x ∈ Y <;> by_cases c' : x ∈ I <;> by_cases d : x ∈ C <;>
      simp_all

/-- A pair with strict part `(I, C)` is the core joined to its common elements. -/
theorem return_eq_core_union {X Y I C : Finset ℤ} (h : X \ Y = I ∧ Y \ X = C) :
    X = I ∪ X ∩ Y ∧ Y = C ∪ X ∩ Y := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [← h1]; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  · rw [← h2]; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto

/-- The common elements of a pair are disjoint from its strict part. -/
theorem inter_disjoint_strict {X Y I C : Finset ℤ} (h : X \ Y = I ∧ Y \ X = C) :
    Disjoint I (X ∩ Y) ∧ Disjoint C (X ∩ Y) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [← h1, Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hx').2
  · rw [← h2, Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hx').1

end SkewRibbonPeriod.Response

namespace SkewRibbonPeriod

open SkewGluing Response

set_option maxHeartbeats 800000 in
/-- **The `q`-return pairs have the strict core of the cap template** (`eq:vacancy-template`).  A
template whose reference lists are the `p`-translate bands of `S` has, under `𝒫(g, c)`, the same
strict core at the `q`-translate bands: the upper return `(refRowsOf S q c, refColsOf S q c)` and
the lower return `(lowRowsOf S q c, lowColsOf S q c)` both have strict rows `I₀` and strict
columns `C₀`, the returned heights moving from `p` to `q` by the periodicity of the middle. -/
theorem qReturn_strict {S : Diagram} (hS : IsConnectedSkew S) {g r L A B : ℕ}
    (hP : HasPHeights S g r) (hspan : span S = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hBA : B < A) (hAL : 2 * A ≤ L) (hB : 1 ≤ B) {T : CapTemplate} (hc : T.c = r)
    (e1 : T.refRows = refRowsOf S ((A * g : ℕ) : ℤ) r)
    (e2 : T.refCols = refColsOf S ((A * g : ℕ) : ℤ) r)
    (e3 : T.lowRefRows = lowRowsOf S ((A * g : ℕ) : ℤ) r)
    (e4 : T.lowRefCols = lowColsOf S ((A * g : ℕ) : ℤ) r) :
    refRowsOf S ((B * g : ℕ) : ℤ) r \ refColsOf S ((B * g : ℕ) : ℤ) r = T.I₀ ∧
    refColsOf S ((B * g : ℕ) : ℤ) r \ refRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀ ∧
    lowRowsOf S ((B * g : ℕ) : ℤ) r \ lowColsOf S ((B * g : ℕ) : ℤ) r = T.I₀ ∧
    lowColsOf S ((B * g : ℕ) : ℤ) r \ lowRowsOf S ((B * g : ℕ) : ℤ) r = T.C₀ := by
  have hg : 0 < g := by omega
  have hdiv : span S / g = L := by
    rw [hspan, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hrg, zero_add]
  have hpz : ((A * g : ℕ) : ℤ) = (A : ℤ) * g := by push_cast; ring
  have hqz : ((B * g : ℕ) : ℤ) = (B : ℤ) * g := by push_cast; ring
  have hNz : (span S : ℤ) = (L : ℤ) * g + r := by exact_mod_cast hspan
  have hrg' : (r : ℤ) < g := by exact_mod_cast hrg
  have hr0' : (0 : ℤ) < r := by exact_mod_cast hr0
  have hBg : (g : ℤ) ≤ (B : ℤ) * g := by
    have : (1 : ℤ) ≤ B := by exact_mod_cast hB
    nlinarith
  have hAB : (B : ℤ) * g + g ≤ (A : ℤ) * g := by
    have : (B : ℤ) + 1 ≤ A := by exact_mod_cast hBA
    nlinarith
  have hLA : 2 * ((A : ℤ) * g) ≤ (L : ℤ) * g := by
    have : (2 * A : ℤ) ≤ L := by exact_mod_cast hAL
    nlinarith
  have sing1 : ∀ j : ℕ, j < L →
      SkewGluing.height S (minContent S + ((r : ℤ) + (j : ℤ) * g)) = 1 := fun j hj => by
    have := (hP.2.2.2.2 j (by rw [hdiv]; exact hj)).1
    rw [isSingletonAt_iff_height] at this
    push_cast at this; exact this
  have shift : ∀ x : ℤ, (r : ℤ) ≤ x → x + ((A : ℤ) * g - (B : ℤ) * g) < (L : ℤ) * g →
      SkewGluing.height S (minContent S + (x + ((A : ℤ) * g - (B : ℤ) * g))) =
        SkewGluing.height S (minContent S + x) := fun x hx hxL => by
    have hx0 : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (by omega)
    have ex : ((x.toNat + (A - B) * g : ℕ) : ℤ) = x + ((A : ℤ) * g - (B : ℤ) * g) := by
      push_cast [Nat.cast_sub hBA.le]; rw [hx0]; ring
    have h := heights_shift hP (A - B) x.toNat (by omega) (by
      rw [hdiv]
      have : ((x.toNat + (A - B) * g : ℕ) : ℤ) < ((L * g : ℕ) : ℤ) := by
        rw [ex]; push_cast; exact hxL
      exact_mod_cast this)
    rw [ex, hx0] at h
    exact h
  have hH : ∀ u, -1 ≤ u → u ≤ (r : ℤ) → T.hD u =
      (((refRowsOf S ((B * g : ℕ) : ℤ) r).filter fun i => u < i).card : ℤ) -
        (((refColsOf S ((B * g : ℕ) : ℤ) r).filter fun j => u < j).card : ℤ) := by
    intro u hu0 hu1
    have hlo : (1 : ℤ) ≤ span S - ((A * g : ℕ) : ℤ) - r := by rw [hpz, hNz]; linarith
    have hloq : (1 : ℤ) ≤ span S - ((B * g : ℕ) : ℤ) - r := by rw [hqz, hNz]; linarith
    have hbp := band_height hS hlo hu0 (hi := (span S : ℤ) - ((A * g : ℕ) : ℤ))
      (by linarith) (by rw [hpz]; linarith)
    have hbq := band_height hS hloq hu0 (hi := (span S : ℤ) - ((B * g : ℕ) : ℤ))
      (by linarith) (by rw [hqz]; linarith)
    have hr := CapTemplate.refHeight_eq (T := T) u
    rw [e1, e2] at hr
    unfold refRowsOf refColsOf at hr ⊢
    have htopp : SkewGluing.height S (minContent S + ((span S : ℤ) - ((A * g : ℕ) : ℤ))) = 1 := by
      have := sing1 (L - A) (by omega)
      rw [show (r : ℤ) + ((L - A : ℕ) : ℤ) * g = (span S : ℤ) - ((A * g : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show A ≤ L by omega)]; rw [hNz]; ring] at this
      exact this
    have htopq : SkewGluing.height S (minContent S + ((span S : ℤ) - ((B * g : ℕ) : ℤ))) = 1 := by
      have := sing1 (L - B) (by omega)
      rw [show (r : ℤ) + ((L - B : ℕ) : ℤ) * g = (span S : ℤ) - ((B * g : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show B ≤ L by omega)]; rw [hNz]; ring] at this
      exact this
    have hsh := shift ((span S : ℤ) - ((A * g : ℕ) : ℤ) - r + u) (by rw [hpz, hNz]; linarith)
      (by rw [hpz, hNz]; linarith)
    rw [show (span S : ℤ) - ((A * g : ℕ) : ℤ) - r + u + ((A : ℤ) * g - (B : ℤ) * g) =
      (span S : ℤ) - ((B * g : ℕ) : ℤ) - r + u by rw [hpz, hqz, hNz]; ring] at hsh
    simp only [hpz, hqz] at hbp hbq hr htopp htopq hsh ⊢
    linarith
  have hHL : ∀ u, -1 ≤ u → u ≤ (r : ℤ) → T.hD u =
      (((lowRowsOf S ((B * g : ℕ) : ℤ) r).filter fun i => u < i).card : ℤ) -
        (((lowColsOf S ((B * g : ℕ) : ℤ) r).filter fun j => u < j).card : ℤ) := by
    intro u hu0 hu1
    have hbp := band_height hS (lo := ((A * g : ℕ) : ℤ)) (hi := ((A * g : ℕ) : ℤ) + r)
      (by rw [hpz]; linarith) hu0 (by linarith) (by rw [hpz, hNz]; linarith)
    have hbq := band_height hS (lo := ((B * g : ℕ) : ℤ)) (hi := ((B * g : ℕ) : ℤ) + r)
      (by rw [hqz]; linarith) hu0 (by linarith) (by rw [hqz, hNz]; linarith)
    have hr := CapTemplate.lowRefHeight_eq (T := T) u
    rw [e3, e4] at hr
    unfold lowRowsOf lowColsOf at hr ⊢
    have htopp : SkewGluing.height S (minContent S + (((A * g : ℕ) : ℤ) + r)) = 1 := by
      have := sing1 A (by omega)
      rw [show (r : ℤ) + (A : ℤ) * g = ((A * g : ℕ) : ℤ) + r by rw [hpz]; ring] at this
      exact this
    have htopq : SkewGluing.height S (minContent S + (((B * g : ℕ) : ℤ) + r)) = 1 := by
      have := sing1 B (by omega)
      rw [show (r : ℤ) + (B : ℤ) * g = ((B * g : ℕ) : ℤ) + r by rw [hqz]; ring] at this
      exact this
    have hsh := shift ((B : ℤ) * g + u) (by linarith) (by linarith)
    rw [show (B : ℤ) * g + u + ((A : ℤ) * g - (B : ℤ) * g) = ((A * g : ℕ) : ℤ) + u by
      rw [hpz]; ring] at hsh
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
