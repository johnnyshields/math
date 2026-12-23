-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionJTSigns.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionJTSigns.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionJTSigns.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionJTZero

/-!
# The sorted-insertion counts of a marked source

Formalizes `a_x = #{b ∈ I_M : b > r x + s} = i_s + (M - x) n₀` (and its column analog) of
`shields-2026-skew-ribbon-recognition.tex`, `rt:principal-star`, in the ascending convention of
this development: the number of native rows below the inserted row `r x + s` is
`#{b ∈ B₊ : b < s} + x n₀`, with `n₀ = #B₊ + #B₋`.  The position of an inserted value in the
sorted list equals the number of smaller elements.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

/-- The position of an inserted value in the sorted list is the number of elements below it. -/
theorem pos_eq_card_lt {I : Finset ℤ} {k : ℕ} (hI : I.card = k) {ρ : ℤ}
    (hs : (insert ρ I).card = k + 1) (p : Fin (k + 1))
    (hp : (insert ρ I).orderEmbOfFin hs p = ρ) : (p : ℕ) = (I.filter (· < ρ)).card := by
  set e := (insert ρ I).orderEmbOfFin hs with he
  have h1 : (Finset.univ.filter fun i : Fin (k + 1) => e i < ρ) = Finset.Iio p := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    rw [← hp]
    exact e.lt_iff_lt
  have h2 : (Finset.univ.filter fun i : Fin (k + 1) => e i < ρ).image e =
      (insert ρ I).filter (· < ρ) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ hs i, hi⟩
    · rintro ⟨hx, hxc⟩
      have : x ∈ Set.range e := by
        rw [he, Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, hxc, rfl⟩
  have h3 : (insert ρ I).filter (· < ρ) = I.filter (· < ρ) := by
    rw [Finset.filter_insert]; simp
  have := Finset.card_image_of_injective (Finset.univ.filter fun i : Fin (k + 1) => e i < ρ)
    e.injective
  rw [h2, h3, h1, Fin.card_Iio] at this
  exact this.symm

section count

variable {r v : ℤ} {Bp Bm : Finset ℤ}

theorem sum_card_native (r : ℤ) (Bp Bm : Finset ℤ) (x : ℕ) :
    ∑ a ∈ Finset.range (2 * x), (nativeBlock r Bp Bm a).card = x * (Bp.card + Bm.card) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [show 2 * (x + 1) = 2 * x + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have e1 : (2 * x + 1) % 2 = 1 := by omega
    have e2 : (2 * x) % 2 = 0 := by omega
    simp only [nativeBlock, e1, e2, one_ne_zero, if_false, if_true, card_shiftSet]
    ring

theorem chain_lt_rx (hv : v < r) (hv0 : 0 ≤ v) (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v)
    (hm : ∀ x ∈ Bm, v < x ∧ x ≤ r - 1) (x : ℕ) :
    ∀ z ∈ chainUnion (nativeBlock r Bp Bm) (2 * x), z < r * (x : ℤ) := by
  intro z hz
  obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.1 hz
  have ha' := Finset.mem_range.1 ha
  have h1 := (nativeBlock_bounds hv hp hm a z hza).2
  have hr : 0 < r := by linarith
  rcases Nat.mod_two_eq_zero_or_one a with e | e
  · simp only [e, if_true] at h1
    have : ((a / 2 : ℕ) : ℤ) + 1 ≤ x := by exact_mod_cast (by omega : a / 2 + 1 ≤ x)
    nlinarith
  · simp only [e, one_ne_zero, if_false] at h1
    have : ((a / 2 : ℕ) : ℤ) + 1 ≤ x := by exact_mod_cast (by omega : a / 2 + 1 ≤ x)
    nlinarith

/-- **`a_x`** (ascending form): the number of native rows below the inserted row `r x + s` is
`#{b ∈ B₊ : b < s} + x n₀`. -/
theorem card_filter_lt_native (hv : v < r) (hv0 : 0 ≤ v) (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v)
    (hm : ∀ x ∈ Bm, v < x ∧ x ≤ r - 1) {s : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) {x M : ℕ} (hxM : x ≤ M) :
    ((chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).filter (· < r * (x : ℤ) + s)).card =
      (Bp.filter (· < s)).card + x * (Bp.card + Bm.card) := by
  have hset : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).filter (· < r * (x : ℤ) + s) =
      chainUnion (nativeBlock r Bp Bm) (2 * x) ∪ shiftSet (r * x) (Bp.filter (· < s)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hz, hzlt⟩
      obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.1 hz
      by_cases h2 : a < 2 * x
      · exact Or.inl (Finset.mem_biUnion.2 ⟨a, Finset.mem_range.2 h2, hza⟩)
      · by_cases h3 : a = 2 * x
        · subst h3
          right
          simp only [nativeBlock, show (2 * x) % 2 = 0 by omega, if_true,
            show 2 * x / 2 = x by omega] at hza
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hza
          exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, by linarith⟩, rfl⟩
        · exfalso
          have := rho_lt_block hv hv0 hp hm hs (x := x) (b := a) (by omega) z hza
          linarith
    · rintro (hz | hz)
      · have h1 := chain_lt_rx hv hv0 hp hm x z hz
        refine ⟨?_, by linarith⟩
        obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.1 hz
        exact Finset.mem_biUnion.2 ⟨a, Finset.mem_range.2 (by
          have := Finset.mem_range.1 ha; omega), hza⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
        refine ⟨Finset.mem_biUnion.2 ⟨2 * x, Finset.mem_range.2 (by omega), ?_⟩, by linarith⟩
        simp only [nativeBlock, show (2 * x) % 2 = 0 by omega, if_true,
          show 2 * x / 2 = x by omega]
        exact Finset.mem_image.2 ⟨b, hb1, rfl⟩
  rw [hset, Finset.card_union_of_disjoint, chainUnion_card _
    (fun a b hab => nativeBlock_lt hv hp hm hp hm hv0 hab), sum_card_native, card_shiftSet]
  · ring
  · refine Finset.disjoint_left.2 fun z hz hz' => ?_
    have h1 := chain_lt_rx hv hv0 hp hm x z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz'
    have := (hp b (Finset.mem_filter.1 hb).1).1
    linarith

end count

end SkewRibbonRecognition
