-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/FusionWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/FusionWindows.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/FusionWindows.lean (dependency closure of the cell admission)
import SkewCornerDescent.CyclicWindows
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

/-!
# Fusion windows

Formalizes `shields-2026-skew-period-comparison.tex`, «Primitive least-common-multiple
comparison» (`sec:lcm`, `lem:fusion-average`, `lem:equal-fusions`, `lem:end-spread`), on words.

The parent span word of an empty ribbon composition is modeled on its virtual word: `c` copies
of an inner span word `e` of length `A`, read as `e (z % A)`, with the copy junctions `k * A`,
`k ∈ F ⊆ (0, c)`, fused.  Every other position of `[0, c * A]` is a *cut*, and the parent atoms
are the intervals between consecutive cuts.  A window of `j` successive atoms is a pair of cuts
`x ≤ y` with exactly `j` cuts in `[x, y)`; its span is the sum of the virtual entries in
`[x, y)`, `windowMax` is the maximum `M_j`, and `maxCount` is the number of windows attaining it.
The source has `c = b` copies of `e` with fused set `F`, the candidate `c = a` copies of `u` with
fused set `H`, and `f = #F`, `h = #H`.

Proved: the second and third assertions of `lem:fusion-average`, from the single comparison of
`M_{A-1}` (`fusion_average`); the diameter bound and `a > 2 b` of `lem:end-spread`
(`end_spread_diameter`, `end_spread_two_mul_lt`); and `lem:equal-fusions` (`equal_fusions`),
with the selected multiplicity of `lem:atom-inventory` replaced by the number of maximizing
windows, which is what it equals at every length the proof uses.  Not covered: the
identification of that count with the selected multiplicity, the second paragraph of
`lem:end-spread` (opposite end edges), and every link to diagrams and Schur functions.

Sorry-free.
-/

namespace SkewPeriodComparison.FusionWindows

open Finset SkewCornerDescent.CyclicWindows

/-- Position `x` of the virtual word is a cut: it lies in `[0, c * A]` and is not a fused copy
junction `k * A`, `k ∈ F`. -/
def IsCut (A c : ℕ) (F : Finset ℕ) (x : ℕ) : Prop :=
  x ≤ c * A ∧ ∀ k ∈ F, k * A ≠ x

instance (A c : ℕ) (F : Finset ℕ) : DecidablePred (IsCut A c F) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The span of the virtual entries in `[x, y)`. -/
def span (e : ℕ → ℕ) (A x y : ℕ) : ℕ :=
  ∑ z ∈ Ico x y, e (z % A)

/-- The number of atoms starting in `[x, y)`. -/
def atomsIn (A c : ℕ) (F : Finset ℕ) (x y : ℕ) : ℕ :=
  #{z ∈ Ico x y | IsCut A c F z}

/-- A window of `j` successive parent atoms, from cut `x` to cut `y`. -/
def IsWindow (A c : ℕ) (F : Finset ℕ) (j x y : ℕ) : Prop :=
  IsCut A c F x ∧ IsCut A c F y ∧ x ≤ y ∧ atomsIn A c F x y = j

instance (A c : ℕ) (F : Finset ℕ) (j x y : ℕ) : Decidable (IsWindow A c F j x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The maximum span `M_j` of `j` successive atoms of the parent. -/
def windowMax (e : ℕ → ℕ) (A c : ℕ) (F : Finset ℕ) (j : ℕ) : ℕ :=
  {p ∈ range (c * A + 1) ×ˢ range (c * A + 1) | IsWindow A c F j p.1 p.2}.sup
    fun p => span e A p.1 p.2

/-- The number of windows of `j` atoms attaining the maximum `M_j`. -/
def maxCount (e : ℕ → ℕ) (A c : ℕ) (F : Finset ℕ) (j : ℕ) : ℕ :=
  #{p ∈ range (c * A + 1) ×ˢ range (c * A + 1) |
    IsWindow A c F j p.1 p.2 ∧ span e A p.1 p.2 = windowMax e A c F j}

section Basic

variable {A c : ℕ} {F : Finset ℕ}

theorem span_mono (e : ℕ → ℕ) {x y x' y' : ℕ} (hx : x' ≤ x) (hy : y ≤ y') :
    span e A x y ≤ span e A x' y' :=
  Finset.sum_le_sum_of_subset (Ico_subset_Ico hx hy)

theorem le_windowMax (e : ℕ → ℕ) {j x y : ℕ} (h : IsWindow A c F j x y) :
    span e A x y ≤ windowMax e A c F j := by
  unfold windowMax
  have hmem : (x, y) ∈ {p ∈ range (c * A + 1) ×ˢ range (c * A + 1) | IsWindow A c F j p.1 p.2} :=
    mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le h.1.1),
      mem_range.2 (Nat.lt_succ_of_le h.2.1.1)⟩, h⟩
  exact Finset.le_sup (f := fun p : ℕ × ℕ => span e A p.1 p.2) hmem

theorem windowMax_le (e : ℕ → ℕ) {j M : ℕ}
    (h : ∀ x y, IsWindow A c F j x y → span e A x y ≤ M) : windowMax e A c F j ≤ M :=
  Finset.sup_le fun _ hp => h _ _ (mem_filter.1 hp).2

theorem atomsIn_add {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    atomsIn A c F x z = atomsIn A c F x y + atomsIn A c F y z := by
  unfold atomsIn
  rw [← Ico_union_Ico_eq_Ico hxy hyz, filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive x y z)

/-- Every position of `[x, y)` is a cut or a fused junction. -/
theorem length_eq {x y : ℕ} :
    y - x = atomsIn A c F x y + #{z ∈ Ico x y | ¬ IsCut A c F z} := by
  unfold atomsIn
  rw [card_filter_add_card_filter_not, Nat.card_Ico]

theorem atomsIn_eq_one {x y : ℕ} (hxy : x < y) (hx : IsCut A c F x)
    (h : ∀ z, x < z → z < y → ¬ IsCut A c F z) : atomsIn A c F x y = 1 := by
  unfold atomsIn
  rw [card_eq_one]
  refine ⟨x, ?_⟩
  ext z
  simp only [mem_filter, mem_Ico, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_contra hne
    exact h z (by omega) h2 h3
  · rintro rfl
    exact ⟨⟨le_rfl, hxy⟩, hx⟩

theorem atomsIn_eq_zero {x y : ℕ} (h : ∀ z, x ≤ z → z < y → ¬ IsCut A c F z) :
    atomsIn A c F x y = 0 := by
  unfold atomsIn
  rw [card_eq_zero, filter_eq_empty_iff]
  intro z hz
  exact h z (mem_Ico.1 hz).1 (mem_Ico.1 hz).2

theorem atomsIn_le {x y : ℕ} : atomsIn A c F x y ≤ y - x := by
  rw [length_eq (A := A) (c := c) (F := F) (x := x) (y := y)]
  omega

variable (hA : 0 < A) (hF : F ⊆ Ioo 0 c)
include hA hF

theorem isCut_zero : IsCut A c F 0 := by
  refine ⟨Nat.zero_le _, fun k hk h => ?_⟩
  have := Nat.mul_pos (mem_Ioo.1 (hF hk)).1 hA
  omega

theorem isCut_top : IsCut A c F (c * A) := by
  refine ⟨le_rfl, fun k hk h => ?_⟩
  have := Nat.mul_lt_mul_of_pos_right (mem_Ioo.1 (hF hk)).2 hA
  omega

/-- The parent has `c * A - #F` atoms. -/
theorem atomsIn_total : atomsIn A c F 0 (c * A) = c * A - #F := by
  have hnc : {z ∈ Ico 0 (c * A) | ¬ IsCut A c F z} = F.image (· * A) := by
    ext z
    simp only [mem_filter, mem_Ico, mem_image, IsCut, not_and, not_forall, not_not]
    constructor
    · rintro ⟨⟨-, hz⟩, h⟩
      obtain ⟨k, hk, h⟩ := h hz.le
      exact ⟨k, hk, h⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨Nat.zero_le _, Nat.mul_lt_mul_of_pos_right (mem_Ioo.1 (hF hk)).2 hA⟩,
        fun _ => ⟨k, hk, rfl⟩⟩
  have hcard : #(F.image (· * A)) = #F :=
    card_image_of_injective _ (mul_left_injective₀ hA.ne')
  have := length_eq (A := A) (c := c) (F := F) (x := 0) (y := c * A)
  rw [hnc, hcard] at this
  omega

theorem exists_cut_le (x : ℕ) :
    ∃ x', x' ≤ x ∧ IsCut A c F x' ∧ ∀ z, x' < z → z ≤ x → ¬ IsCut A c F z :=
  ⟨Nat.findGreatest (IsCut A c F) x, Nat.findGreatest_le x,
    Nat.findGreatest_spec (Nat.zero_le x) (isCut_zero hA hF),
    fun _ h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩

theorem exists_cut_ge {y : ℕ} (hy : y ≤ c * A) :
    ∃ y', y ≤ y' ∧ IsCut A c F y' ∧ ∀ z, y ≤ z → z < y' → ¬ IsCut A c F z := by
  classical
  have hex : ∃ z, y ≤ z ∧ IsCut A c F z := ⟨c * A, hy, isCut_top hA hF⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun z h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩⟩

theorem exists_next_cut {y : ℕ} (hy : IsCut A c F y) (hyN : y < c * A) :
    ∃ y', y < y' ∧ IsCut A c F y' ∧ atomsIn A c F y y' = 1 := by
  obtain ⟨y', h1, h2, h3⟩ := exists_cut_ge hA hF (y := y + 1) (by omega)
  exact ⟨y', by omega, h2, atomsIn_eq_one (by omega) hy fun z hz1 hz2 => h3 z (by omega) hz2⟩

theorem exists_prev_cut {x : ℕ} (hx0 : 0 < x) :
    ∃ x', x' < x ∧ IsCut A c F x' ∧ atomsIn A c F x' x = 1 := by
  obtain ⟨x', h1, h2, h3⟩ := exists_cut_le hA hF (x - 1)
  exact ⟨x', by omega, h2, atomsIn_eq_one (by omega) h2 fun z hz1 hz2 => h3 z hz1 (by omega)⟩

/-- **Padding.**  A cut pair with at most `j ≤ n` atoms extends to a window of exactly `j`
atoms. -/
theorem exists_window_of_le {j x y : ℕ} (hx : IsCut A c F x) (hy : IsCut A c F y)
    (hxy : x ≤ y) (hj : atomsIn A c F x y ≤ j) (hjn : j ≤ c * A - #F) :
    ∃ x' y', x' ≤ x ∧ y ≤ y' ∧ IsWindow A c F j x' y' := by
  obtain ⟨d, hd⟩ : ∃ d, atomsIn A c F x y + d = j := ⟨j - atomsIn A c F x y, by omega⟩
  clear hj
  induction d generalizing x y with
  | zero => exact ⟨x, y, le_rfl, le_rfl, hx, hy, hxy, by omega⟩
  | succ d ih =>
    by_cases hyN : y < c * A
    · obtain ⟨y', hyy', hy', h1⟩ := exists_next_cut hA hF hy hyN
      obtain ⟨x'', y'', h1', h2', hw⟩ :=
        ih hx hy' (by omega) (by rw [atomsIn_add hxy hyy'.le]; omega)
      exact ⟨x'', y'', h1', by omega, hw⟩
    · have hyN' : y = c * A := le_antisymm hy.1 (not_lt.1 hyN)
      have hx0 : 0 < x := by
        rcases Nat.eq_zero_or_pos x with h0 | h0
        · subst h0 hyN'
          rw [atomsIn_total hA hF] at hd
          omega
        · exact h0
      obtain ⟨x', hx'x, hx', h1⟩ := exists_prev_cut hA hF hx0
      obtain ⟨x'', y'', h1', h2', hw⟩ :=
        ih hx' hy (by omega) (by rw [atomsIn_add hx'x.le hxy]; omega)
      exact ⟨x'', y'', by omega, h2', hw⟩

/-- **Closure and padding.**  An interval `[x, y)` of the virtual word whose interior holds at
most `j - 1` cuts lies inside a window of `j` atoms, so its span is at most `M_j`. -/
theorem span_le_windowMax (e : ℕ → ℕ) {j x y : ℕ} (hxy : x < y) (hy : y ≤ c * A)
    (hj : 1 + atomsIn A c F (x + 1) y ≤ j) (hjn : j ≤ c * A - #F) :
    span e A x y ≤ windowMax e A c F j := by
  obtain ⟨x', hx'x, hx', hx'max⟩ := exists_cut_le hA hF x
  obtain ⟨y', hyy', hy', hy'min⟩ := exists_cut_ge hA hF hy
  have h1 : atomsIn A c F x' (x + 1) = 1 :=
    atomsIn_eq_one (by omega) hx' fun z h1 h2 => hx'max z h1 (by omega)
  have h0 : atomsIn A c F y y' = 0 := atomsIn_eq_zero hy'min
  have hc : atomsIn A c F x' y' = 1 + atomsIn A c F (x + 1) y := by
    rw [atomsIn_add (show x' ≤ x + 1 by omega) (show x + 1 ≤ y' by omega),
      atomsIn_add (show x + 1 ≤ y by omega) hyy']
    omega
  obtain ⟨x'', y'', h1', h2', hw⟩ :=
    exists_window_of_le hA hF hx' hy' (by omega) (by omega) hjn
  calc span e A x y ≤ span e A x'' y'' := span_mono e (by omega) (by omega)
    _ ≤ windowMax e A c F j := le_windowMax e hw

end Basic

section Cyclic

/-- A linear window of the virtual word is a cyclic window of the inner word. -/
theorem windowSum_zmod (u : ℕ → ℕ) {B : ℕ} [NeZero B] (j x : ℕ) :
    windowSum (fun i : ZMod B => u i.val) 1 j (x : ZMod B) = span u B x (x + j) := by
  unfold windowSum span
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine sum_congr rfl fun k _ => ?_
  simp only [nsmul_one, ← Nat.cast_add, ZMod.val_natCast]

theorem sum_zmod (u : ℕ → ℕ) {B : ℕ} [NeZero B] :
    ∑ i : ZMod B, u i.val = ∑ i ∈ range B, u i := by
  rw [← zmod_windowSum_cycle _ 0, ← Nat.cast_zero, windowSum_zmod, span, zero_add,
    Nat.Ico_zero_eq_range]
  exact sum_congr rfl fun z hz => by rw [Nat.mod_eq_of_lt (mem_range.1 hz)]

/-- `A` consecutive virtual entries carry the whole inner span. -/
theorem span_period (e : ℕ → ℕ) {A : ℕ} (hA : 0 < A) (x : ℕ) :
    span e A x (x + A) = ∑ i ∈ range A, e i := by
  have : NeZero A := ⟨hA.ne'⟩
  rw [← windowSum_zmod, zmod_windowSum_cycle, sum_zmod]

end Cyclic

section Source

variable {A c : ℕ} {F : Finset ℕ}

/-- An `(A - 1)`-atom window covers at most `A` virtual entries: it meets at most one fused
junction. -/
theorem window_length_le {x y : ℕ} (hw : IsWindow A c F (A - 1) x y) : y - x ≤ A := by
  obtain ⟨hx, hy, hxy, hj⟩ := hw
  by_contra hlt
  have hsub := atomsIn_add (A := A) (c := c) (F := F) (show x ≤ x + A + 1 by omega)
    (show x + A + 1 ≤ y by omega)
  have hle : #{z ∈ Ico x (x + A + 1) | ¬ IsCut A c F z} ≤ 1 := by
    rw [card_le_one]
    intro z₁ hz₁ z₂ hz₂
    simp only [mem_filter, mem_Ico] at hz₁ hz₂
    have key : ∀ z, x ≤ z → z < x + A + 1 → ¬ IsCut A c F z → ∃ k, k * A = z ∧ x < z := by
      intro z h1 h2 h3
      have hzN : z ≤ c * A := by have := hy.1; omega
      simp only [IsCut, not_and, not_forall, not_not] at h3
      obtain ⟨k, hkF, hk⟩ := h3 hzN
      refine ⟨k, hk, lt_of_le_of_ne h1 ?_⟩
      rintro rfl
      exact hx.2 k hkF hk
    obtain ⟨k₁, rfl, h₁⟩ := key z₁ hz₁.1.1 hz₁.1.2 hz₁.2
    obtain ⟨k₂, rfl, h₂⟩ := key z₂ hz₂.1.1 hz₂.1.2 hz₂.2
    have e₁ : k₁ < k₂ + 1 := Nat.lt_of_mul_lt_mul_right (a := A) (by rw [Nat.succ_mul]; omega)
    have e₂ : k₂ < k₁ + 1 := Nat.lt_of_mul_lt_mul_right (a := A) (by rw [Nat.succ_mul]; omega)
    have : k₁ = k₂ := by omega
    rw [this]
  have hl := length_eq (A := A) (c := c) (F := F) (x := x) (y := x + A + 1)
  have hA' : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · exfalso
      have hxin : x ∈ {z ∈ Ico x (x + A + 1) | IsCut A c F z} :=
        mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, by omega⟩, hx⟩
      have : 1 ≤ atomsIn A c F x (x + A + 1) := card_pos.2 ⟨x, hxin⟩
      omega
    · exact h0
  omega

/-- **`lem:fusion-average`, the source bound.**  Every `(A - 1)`-atom window of the source has
span at most the inner span. -/
theorem windowMax_pred_le (e : ℕ → ℕ) (hA : 0 < A) :
    windowMax e A c F (A - 1) ≤ ∑ i ∈ range A, e i := by
  refine windowMax_le e fun x y hw => ?_
  have := window_length_le hw
  calc span e A x y ≤ span e A x (x + A) := span_mono e le_rfl (by omega)
    _ = _ := span_period e hA x

end Source

section Spans

variable {A c : ℕ} {F : Finset ℕ}

theorem span_add (e : ℕ → ℕ) {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    span e A x z = span e A x y + span e A y z :=
  (sum_Ico_consecutive _ hxy hyz).symm

theorem span_one (e : ℕ → ℕ) (x : ℕ) : span e A x (x + 1) = e (x % A) := by
  simp [span]

/-- A span splits into consecutive blocks of length `t`. -/
theorem span_blocks (e : ℕ → ℕ) (t x k : ℕ) :
    span e A x (x + k * t) = ∑ i ∈ range k, span e A (x + i * t) (x + i * t + t) := by
  induction k with
  | zero => simp [span]
  | succ k ih =>
    rw [sum_range_succ, ← ih, ← span_add e (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    congr 1
    ring

theorem span_mul_of_block (e : ℕ → ℕ) {t s : ℕ} (h : ∀ x, span e A x (x + t) = s) (x k : ℕ) :
    span e A x (x + k * t) = k * s := by
  rw [span_blocks]
  simp only [h, sum_const, card_range, smul_eq_mul]

theorem span_mul_period (e : ℕ → ℕ) (hA : 0 < A) (x k : ℕ) :
    span e A x (x + k * A) = k * ∑ i ∈ range A, e i :=
  span_mul_of_block e (fun x => span_period e hA x) x k

/-- Translating by whole copies leaves a span unchanged. -/
theorem span_shift (e : ℕ → ℕ) (x y k : ℕ) :
    span e A (x + k * A) (y + k * A) = span e A x y := by
  unfold span
  rw [← sum_Ico_add']
  simp only [Nat.add_mul_mod_self_right]

/-- A `t`-periodic virtual word has one span on every `t` consecutive entries. -/
theorem span_of_period (u : ℕ → ℕ) {t : ℕ} (hper : ∀ z, u ((z + t) % A) = u (z % A)) (x : ℕ) :
    span u A x (x + t) = span u A 0 t := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h1 := span_add (A := A) u (show x ≤ x + 1 by omega) (show x + 1 ≤ x + 1 + t by omega)
    have h2 := span_add (A := A) u (show x ≤ x + t by omega) (show x + t ≤ x + t + 1 by omega)
    rw [span_one, hper] at h2
    rw [show x + 1 + t = x + t + 1 by omega] at h1 ⊢
    rw [span_one] at h1
    omega

/-- Every position of a cut pair `[x, y)` that is not a cut is a fused junction. -/
theorem noncut_card_le {x y : ℕ} (hy : y ≤ c * A) :
    #{z ∈ Ico x y | ¬ IsCut A c F z} ≤ #F := by
  have hsub : {z ∈ Ico x y | ¬ IsCut A c F z} ⊆ F.image (· * A) := by
    intro z hz
    simp only [mem_filter, mem_Ico, IsCut, not_and, not_forall, not_not] at hz
    obtain ⟨k, hk, hkz⟩ := hz.2 (by omega)
    exact mem_image.2 ⟨k, hk, hkz⟩
  exact (card_le_card hsub).trans card_image_le

/-- A window of `j` atoms covers at most `j + #F` virtual entries. -/
theorem window_length_le_add {j x y : ℕ} (hw : IsWindow A c F j x y) : y - x ≤ j + #F := by
  obtain ⟨-, hy, -, hj⟩ := hw
  have h1 := length_eq (A := A) (c := c) (F := F) (x := x) (y := y)
  have h2 := noncut_card_le (A := A) (c := c) (F := F) (x := x) hy.1
  omega

/-- Fused junctions inside `[x, y)` are not cuts. -/
theorem atoms_le_of_junctions {S : Finset ℕ} (hS : S ⊆ F) (hA : 0 < A) {x y : ℕ}
    (hin : ∀ k ∈ S, x ≤ k * A ∧ k * A < y) : atomsIn A c F x y + #S ≤ y - x := by
  have hsub : S.image (· * A) ⊆ {z ∈ Ico x y | ¬ IsCut A c F z} := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
    simp only [mem_filter, mem_Ico, IsCut, not_and, not_forall, not_not]
    exact ⟨hin k hk, fun _ => ⟨k, hS hk, rfl⟩⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ (mul_left_injective₀ hA.ne')] at hc
  have := length_eq (A := A) (c := c) (F := F) (x := x) (y := y)
  omega

/-- The source bound: a window of `j` atoms with `j + #F ≤ k A` has span at most `k` inner
spans. -/
theorem windowMax_le_mul (e : ℕ → ℕ) (hA : 0 < A) {j k : ℕ} (h : j + #F ≤ k * A) :
    windowMax e A c F j ≤ k * ∑ i ∈ range A, e i :=
  windowMax_le e fun x y hw => by
    have := window_length_le_add hw
    calc span e A x y ≤ span e A x (x + k * A) := span_mono e le_rfl (by omega)
      _ = _ := span_mul_period e hA x k

/-- `B` consecutive starts of length-`ℓ` spans bounded by `M` bound the cyclic average. -/
theorem sum_le_of_cover (u : ℕ → ℕ) {B : ℕ} (hB : 0 < B) (s ℓ M : ℕ)
    (h : ∀ x, s ≤ x → x < s + B → span u B x (x + ℓ) ≤ M) :
    ℓ * ∑ i ∈ range B, u i ≤ B * M := by
  have : NeZero B := ⟨hB.ne'⟩
  have hcyc : ∀ r : ZMod B, windowSum (fun i : ZMod B => u i.val) 1 ℓ r ≤ M := by
    intro r
    set x := s + (r - (s : ZMod B)).val
    have hxr : (x : ZMod B) = r := by
      simp only [x, Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have hv : (r - (s : ZMod B)).val < B := ZMod.val_lt _
    rw [← hxr, windowSum_zmod]
    exact h x (by omega) (by omega)
  have := inventory_le_of_window_bound _ 1 ℓ M hcyc
  rwa [sum_zmod, ZMod.card] at this

end Spans

/-- **`lem:fusion-average`, the core.**  If `#H ≤ #F`, the candidate's `M_{A-1}` is at most
the source's, and `#H ≥ 1`, then `b A = a B` and every cyclic `A`-window of `u` has span `a g`.
-/
theorem fusion_core {a b A B g : ℕ} {e u : ℕ → ℕ} {F H : Finset ℕ}
    (hab : b < a) (hb : 2 ≤ b) (hA : 0 < A) (hB : 0 < B) (hg : 0 < g)
    (hF : F ⊆ Ioo 0 b) (hH : H ⊆ Ioo 0 a)
    (he : ∑ i ∈ range A, e i = a * g) (hu : ∑ i ∈ range B, u i = b * g)
    (hn : b * A - #F = a * B - #H) (hh : 1 ≤ #H) (hle : #H ≤ #F)
    (hM : windowMax u B a H (A - 1) ≤ windowMax e A b F (A - 1)) :
    b * A = a * B ∧ ∀ x : ℕ, span u B x (x + A) = a * g := by
  have : NeZero B := ⟨hB.ne'⟩
  have hFc : #F ≤ b - 1 := by simpa using card_le_card hF
  have hHc : #H ≤ a - 1 := by simpa using card_le_card hH
  have hbA : b ≤ b * A := Nat.le_mul_of_pos_right b hA
  have haB : a ≤ a * B := Nat.le_mul_of_pos_right a hB
  have hge : a * B ≤ b * A := by omega
  have hAB : B < A := by
    by_contra h
    have : b * A ≤ b * B := Nat.mul_le_mul_left b (not_lt.1 h)
    have : b * B < a * B := Nat.mul_lt_mul_of_pos_right hab hB
    omega
  have hAa : A + B ≤ a * B := by
    have h1 : b * A + b * B ≤ b * (a * B) := by
      have : (b : ℤ) * A ≤ a * B + b - 2 := by zify [hbA, haB, hFc, hHc] at hn hh ⊢; omega
      have h2 : ((a : ℤ) - 2) * (b - 1) ≥ 0 := by
        apply mul_nonneg <;> omega
      have h3 : ((B : ℤ) - 1) * (a * b - a - b) ≥ 0 := by
        apply mul_nonneg
        · omega
        · nlinarith
      zify
      nlinarith
    have : b * (A + B) ≤ b * (a * B) := by rw [mul_add]; exact h1
    exact Nat.le_of_mul_le_mul_left this (by omega)
  obtain ⟨k, hk⟩ := card_pos.1 (by omega : 0 < #H)
  have hk' := mem_Ioo.1 (hH hk)
  have hkB : B ≤ k * B := Nat.le_mul_of_pos_left B hk'.1
  have hkB' : k * B + B ≤ a * B := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B hk'.2
  -- every interval of `A` entries around the fused pair at `k * B` is short
  have hvalid : ∀ x, x < k * B → k * B < x + A → x + A ≤ a * B →
      span u B x (x + A) ≤ a * g := by
    intro x h1 h2 h3
    have hat : atomsIn B a H (x + 1) (x + A) < A - 1 := by
      unfold atomsIn
      calc #{z ∈ Ico (x + 1) (x + A) | IsCut B a H z} < #(Ico (x + 1) (x + A)) := by
            refine card_lt_card (filter_ssubset.2 ⟨k * B, mem_Ico.2 ⟨by omega, h2⟩, ?_⟩)
            exact fun hc => hc.2 k hk rfl
        _ = A - 1 := by rw [Nat.card_Ico]; omega
    calc span u B x (x + A) ≤ windowMax u B a H (A - 1) :=
          span_le_windowMax hB hH u (by omega) h3 (by omega) (by
            have h1 : b * (A - 1) + b = b * A := by
              rw [← Nat.mul_succ]; congr 1; omega
            have h2 : A - 1 ≤ b * (A - 1) := Nat.le_mul_of_pos_left _ (by omega)
            omega)
      _ ≤ windowMax e A b F (A - 1) := hM
      _ ≤ a * g := he ▸ windowMax_pred_le e hA
  -- `B` consecutive valid starts cover every residue
  set s := k * B + 1 - A with hs
  have hcyc : ∀ r : ZMod B, windowSum (fun i : ZMod B => u i.val) 1 A r ≤ a * g := by
    intro r
    set x := s + (r - (s : ZMod B)).val
    have hxr : (x : ZMod B) = r := by
      simp only [x, Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have hv : (r - (s : ZMod B)).val < B := ZMod.val_lt _
    rw [← hxr, windowSum_zmod]
    exact hvalid x (by omega) (by omega) (by omega)
  have hinv := inventory_le_of_window_bound _ 1 A (a * g) hcyc
  rw [sum_zmod, hu, ZMod.card] at hinv
  have hle' : b * A ≤ a * B := by
    have : b * A * g ≤ a * B * g := by
      calc b * A * g = A * (b * g) := by ring
        _ ≤ B * (a * g) := hinv
        _ = a * B * g := by ring
    exact Nat.le_of_mul_le_mul_right this hg
  have heq : b * A = a * B := le_antisymm hle' hge
  refine ⟨heq, fun x => ?_⟩
  have hall := windows_constant_of_maximum_eq_average _ 1 A (a * g) hcyc (by
    rw [sum_zmod, hu, ZMod.card]
    calc A * (b * g) = b * A * g := by ring
      _ = a * B * g := by rw [heq]
      _ = B * (a * g) := by ring)
  rw [← windowSum_zmod]
  exact hall _

/-- **`lem:fusion-average`, second and third assertions.**  If the candidate has a fused
junction and its maximum `(A - 1)`-window span is at most the source's, then `f ≤ h`; at
`f = h`, `A = a t`, `B = b t`, and `u` is `t`-periodic.  The paper's hypothesis `f ≥ 1` is not
needed. -/
theorem fusion_average {a b A B g : ℕ} {e u : ℕ → ℕ} {F H : Finset ℕ}
    (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (hA : 0 < A) (hB : 0 < B) (hg : 0 < g)
    (hF : F ⊆ Ioo 0 b) (hH : H ⊆ Ioo 0 a)
    (he : ∑ i ∈ range A, e i = a * g) (hu : ∑ i ∈ range B, u i = b * g)
    (hn : b * A - #F = a * B - #H) (hh : 1 ≤ #H)
    (hM : windowMax u B a H (A - 1) ≤ windowMax e A b F (A - 1)) :
    #F ≤ #H ∧ (#F = #H → ∃ t, A = a * t ∧ B = b * t ∧ ∀ i, u ((i + t) % B) = u (i % B)) := by
  have hbA : #F ≤ b * A := by
    have : #F ≤ b - 1 := by simpa using card_le_card hF
    have : b ≤ b * A := Nat.le_mul_of_pos_right b hA
    omega
  have haB : #H ≤ a * B := by
    have : #H ≤ a - 1 := by simpa using card_le_card hH
    have : a ≤ a * B := Nat.le_mul_of_pos_right a hB
    omega
  refine ⟨?_, fun hfh => ?_⟩
  · by_contra hlt
    obtain ⟨heq, -⟩ := fusion_core hab hb hA hB hg hF hH he hu hn hh (by omega) hM
    omega
  obtain ⟨heq, hall⟩ := fusion_core hab hb hA hB hg hF hH he hu hn hh hfh.ge hM
  have : NeZero B := ⟨hB.ne'⟩
  -- the cyclic word has period `A`, hence `gcd A B`
  have hconst : ∀ r : ZMod B, windowSum (fun i : ZMod B => u i.val) 1 A r = a * g := by
    intro r
    rw [← ZMod.natCast_zmod_val r, windowSum_zmod]
    exact hall _
  have hp := periodic_of_constant_windows _ 1 A (a * g) hconst
  rw [nsmul_one] at hp
  have hpg := zmod_periodic_gcd _ hp
  -- `A = a t`, `B = b t`
  have hdA : a ∣ A := hcop.dvd_of_dvd_mul_left ⟨B, heq⟩
  obtain ⟨t, rfl⟩ := hdA
  have hBt : B = b * t := by
    have ha : 0 < a := by omega
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [← heq]
    ring
  subst hBt
  have hgcd : Nat.gcd (a * t) (b * t) = t := by
    rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  refine ⟨t, rfl, rfl, fun i => ?_⟩
  have := hpg (i : ZMod (b * t))
  rw [hgcd] at this
  simpa only [← Nat.cast_add, ZMod.val_natCast] using this

/-- **`lem:fusion-average`**, with equality of all window maxima. -/
theorem fusion_average_of_eq {a b A B g : ℕ} {e u : ℕ → ℕ} {F H : Finset ℕ}
    (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (hA : 0 < A) (hB : 0 < B) (hg : 0 < g)
    (hF : F ⊆ Ioo 0 b) (hH : H ⊆ Ioo 0 a)
    (he : ∑ i ∈ range A, e i = a * g) (hu : ∑ i ∈ range B, u i = b * g)
    (hn : b * A - #F = a * B - #H) (hh : 1 ≤ #H)
    (hM : ∀ j, windowMax u B a H j = windowMax e A b F j) :
    #F ≤ #H ∧ (#F = #H → ∃ t, A = a * t ∧ B = b * t ∧ ∀ i, u ((i + t) % B) = u (i % B)) :=
  fusion_average hab hb hcop hA hB hg hF hH he hu hn hh (hM (A - 1)).le

/-- The fused junction set has span-closure: a candidate interval of `ℓ` virtual entries holding
every fused junction of `H` strictly inside lies in a window of `ℓ - #H` atoms. -/
theorem span_le_windowMax_of_junctions {B a : ℕ} {H : Finset ℕ} (hB : 0 < B)
    (hH : H ⊆ Ioo 0 a) (u : ℕ → ℕ) {x ℓ : ℕ} (hℓ : x + ℓ ≤ a * B)
    (hin : ∀ k ∈ H, x < k * B ∧ k * B < x + ℓ) (hpos : #H < ℓ) :
    span u B x (x + ℓ) ≤ windowMax u B a H (ℓ - #H) := by
  have hj := atoms_le_of_junctions (c := a) (F := H) (S := H) subset_rfl hB (x := x + 1)
    (y := x + ℓ) fun k hk => ⟨hin k hk |>.1, hin k hk |>.2⟩
  have hHle : #H ≤ a - 1 := by simpa using card_le_card hH
  have haB : a ≤ a * B := Nat.le_mul_of_pos_right a hB
  exact span_le_windowMax hB hH u (by omega) hℓ (by omega) (by omega)

/-- **`lem:end-spread`, the diameter bound.**  If `#F < #H`, the candidate's maximum
`(n - A)`-window span is at most the source's, and `H` is nonempty, then the diameter
`d_H = max H - min H` satisfies `d_H ≥ a - j₀` with `j₀ = ⌈(A + 1) / B⌉ = (A + B) / B`.
The paper's hypothesis `f ≥ 1` is not needed. -/
theorem end_spread_diameter {a b A B g : ℕ} {e u : ℕ → ℕ} {F H : Finset ℕ}
    (hab : b < a) (hb : 2 ≤ b) (hA : 0 < A) (hB : 0 < B) (hg : 0 < g)
    (hF : F ⊆ Ioo 0 b) (hH : H ⊆ Ioo 0 a) (hHne : H.Nonempty)
    (he : ∑ i ∈ range A, e i = a * g) (hu : ∑ i ∈ range B, u i = b * g)
    (hn : b * A - #F = a * B - #H) (hlt : #F < #H)
    (hM : windowMax u B a H (b * A - #F - A) ≤ windowMax e A b F (b * A - #F - A)) :
    a - (A + B) / B ≤ H.max' hHne - H.min' hHne := by
  have hFc : #F ≤ b - 1 := by simpa using card_le_card hF
  have hHc : #H ≤ a - 1 := by simpa using card_le_card hH
  have hbA : (b - 1) * A + A = b * A := by
    rw [← Nat.succ_mul]; congr 1; omega
  have hbA' : b - 1 ≤ (b - 1) * A := Nat.le_mul_of_pos_right _ hA
  have haB : a ≤ a * B := Nat.le_mul_of_pos_right a hB
  have hBA : B ≤ A := by
    by_contra h
    have h1 : a * (A + 1) ≤ a * B := Nat.mul_le_mul_left a (by omega)
    have h2 : b * A ≤ a * A := Nat.mul_le_mul_right A hab.le
    rw [Nat.mul_succ] at h1
    omega
  set k₀ := H.min' hHne
  set k₁ := H.max' hHne
  have hk₀ := mem_Ioo.1 (hH (H.min'_mem hHne))
  have hk₁ := mem_Ioo.1 (hH (H.max'_mem hHne))
  have hk01 : k₀ ≤ k₁ := H.min'_le_max' hHne
  suffices hkey : a * B < (k₁ - k₀ + 1) * B + A + 1 by
    have hdiv : (A + B) / B = A / B + 1 := Nat.add_div_right A hB
    rw [hdiv]
    by_contra hcon
    have hk : (k₁ - k₀ + 1 + 1 + A / B) * B ≤ a * B := Nat.mul_le_mul_right B (by omega)
    have hq : A < (A / B + 1) * B := by
      rw [Nat.succ_mul]; have := Nat.lt_div_mul_add (a := A) hB; omega
    have : (k₁ - k₀ + 1 + 1 + A / B) * B = (k₁ - k₀ + 1) * B + (A / B + 1) * B := by ring
    omega
  by_contra hcon
  push Not at hcon
  set ℓ := a * B - A with hℓdef
  have hsrc : windowMax e A b F (b * A - #F - A) ≤ (b - 1) * (a * g) := by
    rw [← he]
    exact windowMax_le_mul e hA (by omega)
  have hk₀B : k₀ * B ≤ k₁ * B := Nat.mul_le_mul_right B hk01
  have hd : (k₁ - k₀ + 1) * B + k₀ * B = k₁ * B + B := by
    rw [← Nat.add_mul, show k₁ - k₀ + 1 + k₀ = k₁ + 1 by omega, Nat.succ_mul]
  have hHd : #H ≤ (k₁ - k₀ + 1) * B := by
    have h1 : H ⊆ Icc k₀ k₁ := fun k hk => mem_Icc.2 ⟨H.min'_le k hk, H.le_max' k hk⟩
    have h2 := card_le_card h1
    rw [Nat.card_Icc] at h2
    have h3 : k₁ - k₀ + 1 ≤ (k₁ - k₀ + 1) * B := Nat.le_mul_of_pos_right _ hB
    omega
  have hk₁B : k₁ * B + B ≤ a * B := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B hk₁.2
  have hBk : B ≤ k₀ * B := Nat.le_mul_of_pos_left B hk₀.1
  have hcover : ∀ x, k₁ * B + 1 - ℓ ≤ x → x < k₁ * B + 1 - ℓ + B →
      span u B x (x + ℓ) ≤ (b - 1) * (a * g) := by
    intro x h1 h2
    have hin : ∀ k ∈ H, x < k * B ∧ k * B < x + ℓ := by
      intro k hk
      have h0 : k₀ * B ≤ k * B := Nat.mul_le_mul_right B (H.min'_le k hk)
      have h1' : k * B ≤ k₁ * B := Nat.mul_le_mul_right B (H.le_max' k hk)
      omega
    have hl : ℓ - #H = b * A - #F - A := by omega
    calc span u B x (x + ℓ) ≤ windowMax u B a H (ℓ - #H) :=
          span_le_windowMax_of_junctions hB hH u (by omega) hin (by omega)
      _ ≤ _ := by rw [hl]; exact hM.trans hsrc
  have := sum_le_of_cover u hB _ ℓ _ hcover
  rw [hu] at this
  have h3 : ℓ * b ≤ B * ((b - 1) * a) := by
    refine Nat.le_of_mul_le_mul_right (show ℓ * b * g ≤ B * ((b - 1) * a) * g from ?_) hg
    calc ℓ * b * g = ℓ * (b * g) := by ring
      _ ≤ B * ((b - 1) * (a * g)) := this
      _ = _ := by ring
  have h4 : (b - 1) * a + a = b * a := by rw [← Nat.succ_mul]; congr 1; omega
  have h5 : ℓ * b + A * b = a * B * b := by
    rw [← Nat.add_mul]; congr 1; omega
  have h6 : B * ((b - 1) * a) + a * B = a * B * b := by
    calc B * ((b - 1) * a) + a * B = B * ((b - 1) * a + a) := by ring
      _ = a * B * b := by rw [h4]; ring
  have h7 : a * B ≤ b * A := by
    have : a * B ≤ A * b := by omega
    linarith
  omega

/-- A diameter of at least `a - 2` inside `(0, a)` forces both end junctions. -/
theorem ends_of_diameter {a : ℕ} {H : Finset ℕ} (hH : H ⊆ Ioo 0 a) (hHne : H.Nonempty)
    (hd : a - 2 ≤ H.max' hHne - H.min' hHne) : 1 ∈ H ∧ a - 1 ∈ H := by
  have hk₀ := mem_Ioo.1 (hH (H.min'_mem hHne))
  have hk₁ := mem_Ioo.1 (hH (H.max'_mem hHne))
  have e₀ : H.min' hHne = 1 := by omega
  have e₁ : H.max' hHne = a - 1 := by omega
  exact ⟨e₀ ▸ H.min'_mem hHne, e₁ ▸ H.max'_mem hHne⟩

/-- **`lem:end-spread`, `j₀ = 2` below `2 b`.**  With `b A - f = a B - h`, `f < h`, `A ≥ B`
and `a < 2 b`, one has `(A + B) / B = 2`. -/
theorem j_zero_eq_two {a b A B f h : ℕ} (hB : 0 < B) (hBA : B ≤ A) (ha2 : a < 2 * b)
    (hn : b * A - f = a * B - h) (hlt : f < h) (hfA : f ≤ b * A) (hhB : h ≤ a * B) :
    (A + B) / B = 2 := by
  rw [Nat.add_div_right A hB]
  have h1 : b * A < b * (2 * B) := by
    have : b * A < a * B := by omega
    have : a * B ≤ 2 * b * B := Nat.mul_le_mul_right B ha2.le
    have : 2 * b * B = b * (2 * B) := by ring
    omega
  have h2 : A < 2 * B := Nat.lt_of_mul_lt_mul_left h1
  have : A / B < 2 := (Nat.div_lt_iff_lt_mul hB).2 (by omega)
  have : 1 ≤ A / B := (Nat.le_div_iff_mul_le hB).2 (by omega)
  omega

/-- **`lem:end-spread`, `a > 2 b`.**  A comparison strict in both orientations, the transposed
orientation carrying the complementary fused sets, has `a > 2 b` when `a, b` are coprime. -/
theorem end_spread_two_mul_lt {a b A B g A' B' g' : ℕ} {e u e' u' : ℕ → ℕ}
    {F H : Finset ℕ} (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hA : 0 < A) (hB : 0 < B) (hg : 0 < g) (hA' : 0 < A') (hB' : 0 < B') (hg' : 0 < g')
    (hF : F ⊆ Ioo 0 b) (hH : H ⊆ Ioo 0 a)
    (he : ∑ i ∈ range A, e i = a * g) (hu : ∑ i ∈ range B, u i = b * g)
    (he' : ∑ i ∈ range A', e' i = a * g') (hu' : ∑ i ∈ range B', u' i = b * g')
    (hn : b * A - #F = a * B - #H) (hlt : #F < #H)
    (hn' : b * A' - #(Ioo 0 b \ F) = a * B' - #(Ioo 0 a \ H))
    (hlt' : #(Ioo 0 b \ F) < #(Ioo 0 a \ H))
    (hM : windowMax u B a H (b * A - #F - A) ≤ windowMax e A b F (b * A - #F - A))
    (hM' : windowMax u' B' a (Ioo 0 a \ H) (b * A' - #(Ioo 0 b \ F) - A') ≤
      windowMax e' A' b (Ioo 0 b \ F) (b * A' - #(Ioo 0 b \ F) - A')) :
    2 * b < a := by
  rcases lt_trichotomy a (2 * b) with h2 | h2 | h2
  · exfalso
    have hHne : H.Nonempty := card_pos.1 (by omega)
    have hHne' : (Ioo 0 a \ H).Nonempty := card_pos.1 (by omega)
    have hBA : ∀ {A B f h : ℕ}, 0 < B → f ≤ b - 1 → h ≤ a - 1 → b * A - f = a * B - h →
        B ≤ A := by
      intro A B f h hB hf hh hn
      by_contra hc
      have h1 : a * (A + 1) ≤ a * B := Nat.mul_le_mul_left a (by omega)
      have h2 : b * A ≤ a * A := Nat.mul_le_mul_right A hab.le
      have : a ≤ a * B := Nat.le_mul_of_pos_right a hB
      rw [Nat.mul_succ] at h1
      omega
    have cF : ∀ S : Finset ℕ, S ⊆ Ioo 0 b → #S ≤ b - 1 := fun S hS => by
      simpa using card_le_card hS
    have cH : ∀ S : Finset ℕ, S ⊆ Ioo 0 a → #S ≤ a - 1 := fun S hS => by
      simpa using card_le_card hS
    have hsF : Ioo 0 b \ F ⊆ Ioo 0 b := sdiff_subset
    have hsH : Ioo 0 a \ H ⊆ Ioo 0 a := sdiff_subset
    have hd := end_spread_diameter hab hb hA hB hg hF hH hHne he hu hn hlt hM
    have hd' := end_spread_diameter hab hb hA' hB' hg' hsF hsH hHne' he' hu' hn' hlt' hM'
    have hbA : b ≤ b * A := Nat.le_mul_of_pos_right b hA
    have hbA' : b ≤ b * A' := Nat.le_mul_of_pos_right b hA'
    have haB : a ≤ a * B := Nat.le_mul_of_pos_right a hB
    have haB' : a ≤ a * B' := Nat.le_mul_of_pos_right a hB'
    have hFc := cF F hF
    have hHc := cH H hH
    have hFc' := cF _ hsF
    have hHc' := cH _ hsH
    rw [j_zero_eq_two hB (hBA hB hFc hHc hn) h2 hn hlt (by omega) (by omega)] at hd
    rw [j_zero_eq_two hB' (hBA hB' hFc' hHc' hn') h2 hn' hlt' (by omega) (by omega)] at hd'
    have h1 := (ends_of_diameter hH hHne hd).1
    have h1' := (ends_of_diameter hsH hHne' hd').1
    exact (mem_sdiff.1 h1').2 h1
  · exfalso
    have := Nat.Coprime.coprime_dvd_left (Dvd.intro_left 2 h2.symm) hcop
    rw [Nat.coprime_self] at this
    omega
  · exact h2

/-- **`lem:equal-fusions`, the block step.**  At `f = h = m ≥ 1`, comparisons of the maxima at
`A - 1` and at `L₊ = n - (A - t)` force `A = a t`, `B = b t`, `u` `t`-periodic, every linear
`t`-window of `e` of span at most `g`, every aligned `t`-block of `e` of span exactly `g`, and
the prefixes of aligned blocks to decrease. -/
theorem equal_fusions_blocks {a b A B g : ℕ} {e u : ℕ → ℕ} {F H : Finset ℕ}
    (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (hA : 0 < A) (hB : 0 < B)
    (hg : 0 < g) (hF : F ⊆ Ioo 0 b) (hH : H ⊆ Ioo 0 a)
    (he : ∑ i ∈ range A, e i = a * g) (hu : ∑ i ∈ range B, u i = b * g)
    (hn : b * A - #F = a * B - #H) (hh : 1 ≤ #H) (hfh : #F = #H)
    (hM₁ : windowMax u B a H (A - 1) ≤ windowMax e A b F (A - 1))
    (hM₂ : ∀ t, windowMax e A b F (b * A - #F - (A - t)) ≤
      windowMax u B a H (b * A - #F - (A - t))) :
    ∃ t, A = a * t ∧ B = b * t ∧ (∀ i, u ((i + t) % B) = u (i % B)) ∧
      (∀ i, i + t ≤ A → ∑ z ∈ Ico i (i + t), e z ≤ g) ∧
      (∀ k < a, ∑ z ∈ Ico (k * t) (k * t + t), e z = g) ∧
      (∀ k r, k + 1 < a → r ≤ t →
        ∑ z ∈ Ico ((k + 1) * t) ((k + 1) * t + r), e z ≤ ∑ z ∈ Ico (k * t) (k * t + r), e z) := by
  obtain ⟨-, hper⟩ := fusion_average hab hb hcop hA hB hg hF hH he hu hn hh hM₁
  obtain ⟨t, rfl, rfl, hp⟩ := hper hfh
  have ht : 0 < t := Nat.pos_of_mul_pos_left hA
  have hFc : #F ≤ b - 1 := by simpa using card_le_card hF
  have hlin : ∀ x y, y ≤ a * t → span e (a * t) x y = ∑ z ∈ Ico x y, e z := by
    intro x y hy
    refine sum_congr rfl fun z hz => ?_
    rw [Nat.mod_eq_of_lt (by have := (mem_Ico.1 hz).2; omega)]
  have hblock : ∀ x, span u (b * t) x (x + t) = g := by
    intro x
    rw [span_of_period u hp x]
    have h1 := span_mul_of_block u (fun x => span_of_period u hp x) 0 b
    have hP := span_period u hB 0
    rw [zero_add] at h1 hP
    rw [hP, hu] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1.symm
  have hat : (b - 1) * (a * t) + (a * t) = b * (a * t) := by
    rw [← Nat.succ_mul]; congr 1; omega
  have hbt : b - 1 ≤ (b - 1) * (a * t) := Nat.le_mul_of_pos_right _ hA
  have hta : t ≤ a * t := Nat.le_mul_of_pos_left t (by omega)
  have hcand : windowMax u (b * t) a H (b * (a * t) - #F - (a * t - t)) ≤
      ((b - 1) * a + 1) * g := by
    refine windowMax_le u fun x y hw => ?_
    have := window_length_le_add hw
    have hk : ((b - 1) * a + 1) * t = (b - 1) * (a * t) + t := by ring
    calc span u (b * t) x y ≤ span u (b * t) x (x + ((b - 1) * a + 1) * t) :=
          span_mono u le_rfl (by omega)
      _ = _ := span_mul_of_block u hblock x _
  have hwin : ∀ i, i + t ≤ a * t → ∑ z ∈ Ico i (i + t), e z ≤ g := by
    intro i hi
    have hsrc : (b - 1) * (a * g) + ∑ z ∈ Ico i (i + t), e z ≤
        windowMax e (a * t) b F (b * (a * t) - #F - (a * t - t)) := by
      have hspan : span e (a * t) i (i + t + (b - 1) * (a * t)) =
          (b - 1) * (a * g) + ∑ z ∈ Ico i (i + t), e z := by
        rw [span_add e (Nat.le_add_right _ _) (Nat.le_add_right _ _), span_mul_period e hA,
          he, hlin _ _ hi, add_comm]
      rw [← hspan]
      have hj := atoms_le_of_junctions (c := b) (F := F) (S := F) subset_rfl hA (x := i + 1)
        (y := i + t + (b - 1) * (a * t)) fun k hk => by
          have hk' := mem_Ioo.1 (hF hk)
          have h1 : a * t ≤ k * (a * t) := Nat.le_mul_of_pos_left _ hk'.1
          have h2 : k * (a * t) ≤ (b - 1) * (a * t) := Nat.mul_le_mul_right _ (by omega)
          omega
      have hFn : #F ≤ b * (a * t) := by omega
      exact span_le_windowMax hA hF e (by omega) (by omega) (by omega) (by omega)
    have := (hsrc.trans (hM₂ t)).trans hcand
    have h2 : ((b - 1) * a + 1) * g = (b - 1) * (a * g) + g := by ring
    omega
  have hblk : ∀ k, k < a → k * t + t ≤ a * t := fun k hk => by
    rw [show k * t + t = (k + 1) * t by ring]; exact Nat.mul_le_mul_right t hk
  have hsum : ∑ k ∈ range a, ∑ z ∈ Ico (k * t) (k * t + t), e z = ∑ _k ∈ range a, g := by
    have h1 := span_blocks (A := a * t) e t 0 a
    have hP := span_period e hA 0
    rw [zero_add] at hP
    rw [show (0 : ℕ) + a * t = a * t from zero_add _, hP, he] at h1
    have h2 : ∑ i ∈ range a, span e (a * t) (0 + i * t) (0 + i * t + t) =
        ∑ k ∈ range a, ∑ z ∈ Ico (k * t) (k * t + t), e z := by
      refine sum_congr rfl fun k hk => ?_
      rw [zero_add, hlin _ _ (hblk k (mem_range.1 hk))]
    rw [sum_const, card_range, smul_eq_mul, ← h2, ← h1]
  have hle : ∀ k ∈ range a, ∑ z ∈ Ico (k * t) (k * t + t), e z ≤ g := fun k hk =>
    hwin _ (hblk k (mem_range.1 hk))
  have hall := (sum_eq_sum_iff_of_le hle).1 hsum
  refine ⟨t, rfl, rfl, hp, hwin, fun k hk => hall k (mem_range.2 hk), fun k r hk hr => ?_⟩
  have hk2 : k * t + t + t ≤ a * t := by
    rw [show k * t + t + t = (k + 2) * t by ring]; exact Nat.mul_le_mul_right t (by omega)
  have hst := hwin (k * t + r) (by omega)
  have hgk := hall k (mem_range.2 (by omega))
  have hs1 : k * t + t = (k + 1) * t := by ring
  rw [← sum_Ico_consecutive _ (show k * t + r ≤ (k + 1) * t by omega)
    (show (k + 1) * t ≤ k * t + r + t by omega)] at hst
  rw [← sum_Ico_consecutive _ (show k * t ≤ k * t + r by omega)
    (show k * t + r ≤ k * t + t by omega), hs1] at hgk
  rw [show k * t + r + t = (k + 1) * t + r by ring] at hst
  omega

/-- A decreasing chain of aligned block prefixes whose first and last blocks agree entrywise is
constant, so the word is `t`-periodic. -/
theorem period_of_chain {a t : ℕ} {e : ℕ → ℕ}
    (hchain : ∀ k r, k + 1 < a → r ≤ t →
      ∑ z ∈ Ico ((k + 1) * t) ((k + 1) * t + r), e z ≤ ∑ z ∈ Ico (k * t) (k * t + r), e z)
    (hend : ∀ r, r < t → e ((a - 1) * t + r) = e r) :
    ∀ i, i + t < a * t → e (i + t) = e i := by
  set P : ℕ → ℕ → ℕ := fun k r => ∑ z ∈ Ico (k * t) (k * t + r), e z with hP
  have hlast : ∀ r, r ≤ t → P (a - 1) r = P 0 r := by
    intro r hr
    simp only [hP, zero_mul, zero_add]
    rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.sub_zero]
    exact sum_congr rfl fun z hz => by rw [hend z (by have := mem_range.1 hz; omega), zero_add]
  have hdown : ∀ k r, k < a → r ≤ t → P k r ≤ P 0 r := by
    intro k r hk hr
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hchain k r hk hr).trans (ih (by omega))
  have hup : ∀ d r, d < a → r ≤ t → P (a - 1) r ≤ P (a - 1 - d) r := by
    intro d r hd hr
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have := hchain (a - 1 - (d + 1)) r (by omega) hr
      rw [show a - 1 - (d + 1) + 1 = a - 1 - d by omega] at this
      exact (ih (by omega)).trans this
  have hconst : ∀ k r, k < a → r ≤ t → P k r = P 0 r := by
    intro k r hk hr
    have h1 := hup (a - 1 - k) r (by omega) hr
    rw [show a - 1 - (a - 1 - k) = k by omega, hlast r hr] at h1
    exact le_antisymm (hdown k r hk hr) h1
  have hentry : ∀ k r, k < a → r < t → e (k * t + r) = e r := by
    intro k r hk hr
    have h1 := hconst k (r + 1) hk hr
    have h0 := hconst k r hk hr.le
    simp only [hP, zero_mul, zero_add] at h1 h0
    rw [← add_assoc, sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), h0] at h1
    exact Nat.add_left_cancel h1
  intro i hi
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at hi
    · exact h
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < t ∧ i = k * t + r :=
    ⟨i / t, i % t, Nat.mod_lt _ ht, (Nat.div_add_mod' i t).symm⟩
  have hk : k + 1 < a := by
    by_contra hc
    have : a * t ≤ (k + 1) * t := Nat.mul_le_mul_right t (by omega)
    rw [Nat.succ_mul] at this
    omega
  rw [show k * t + r + t = (k + 1) * t + r by ring, hentry _ _ hk hr, hentry _ _ (by omega) hr]

/-- **`lem:equal-fusions`, the second step.**  If every source window of `n - t` atoms attains
the maximum `M_{n-t}`, with `A = a t` and the aligned block prefixes decreasing, then `e` is
`t`-periodic.  In the paper, "every source window maximizes" is what the selected multiplicity
`t + 1` transfers from the candidate. -/
theorem equal_fusions_period {a b t : ℕ} {e : ℕ → ℕ} {F : Finset ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ht : 0 < t) (hF : F ⊆ Ioo 0 b)
    (hchain : ∀ k r, k + 1 < a → r ≤ t →
      ∑ z ∈ Ico ((k + 1) * t) ((k + 1) * t + r), e z ≤ ∑ z ∈ Ico (k * t) (k * t + r), e z)
    (hmax : ∀ x y, IsWindow (a * t) b F (b * (a * t) - #F - t) x y →
      windowMax e (a * t) b F (b * (a * t) - #F - t) ≤ span e (a * t) x y) :
    ∀ i, i + t < a * t → e (i + t) = e i := by
  set A := a * t with hAdef
  have hA : 0 < A := Nat.mul_pos (by omega) ht
  have htA : 2 * t ≤ A := Nat.mul_le_mul_right t ha
  have hFc : #F ≤ b - 1 := by simpa using card_le_card hF
  have hbA : (b - 1) * A + A = b * A := by rw [← Nat.succ_mul]; congr 1; omega
  have hbA' : b - 1 ≤ (b - 1) * A := Nat.le_mul_of_pos_right _ hA
  have hjunc : ∀ k ∈ F, A ≤ k * A ∧ k * A ≤ (b - 1) * A := fun k hk => by
    have hk' := mem_Ioo.1 (hF hk)
    exact ⟨Nat.le_mul_of_pos_left _ hk'.1, Nat.mul_le_mul_right _ (by omega)⟩
  have hwin : ∀ i, i ≤ t → IsWindow A b F (b * A - #F - t) i (b * A - t + i) := by
    intro i hi
    have hcut : ∀ x, x ≤ b * A → (x < A ∨ (b - 1) * A < x) → IsCut A b F x := by
      intro x hx h
      refine ⟨hx, fun k hk he => ?_⟩
      have := hjunc k hk
      omega
    refine ⟨hcut i (by omega) (by omega), hcut _ (by omega) (by omega), by omega, ?_⟩
    have h1 := atoms_le_of_junctions (c := b) (F := F) (S := F) subset_rfl hA (x := i)
      (y := b * A - t + i) fun k hk => by have := hjunc k hk; omega
    have h2 := length_eq (A := A) (c := b) (F := F) (x := i) (y := b * A - t + i)
    have h3 := noncut_card_le (A := A) (c := b) (F := F) (x := i) (y := b * A - t + i)
      (by omega)
    omega
  have hspan : ∀ i, i ≤ t → span e A i (b * A - t + i) =
      windowMax e A b F (b * A - #F - t) := fun i hi =>
    le_antisymm (le_windowMax e (hwin i hi)) (hmax _ _ (hwin i hi))
  have hend : ∀ r, r < t → e ((a - 1) * t + r) = e r := by
    intro r hr
    have hs0 := hspan r hr.le
    have hs1 := hspan (r + 1) hr
    have hsplit0 := span_add e (show r ≤ r + 1 by omega)
      (show r + 1 ≤ b * A - t + r + 1 by omega) (A := A)
    have hsplit1 := span_add e (show r ≤ b * A - t + r by omega)
      (show b * A - t + r ≤ b * A - t + r + 1 by omega) (A := A)
    rw [span_one] at hsplit0 hsplit1
    rw [show b * A - t + (r + 1) = b * A - t + r + 1 by omega] at hs1
    have hat : (a - 1) * t + t = A := by rw [hAdef, ← Nat.succ_mul]; congr 1; omega
    have hmod : (b * A - t + r) % A = (a - 1) * t + r := by
      rw [show b * A - t + r = (A - t + r) + (b - 1) * A by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hmod] at hsplit1
    rw [Nat.mod_eq_of_lt (by omega)] at hsplit0
    omega
  exact period_of_chain hchain hend

section Gaps

variable {A c : ℕ} {F : Finset ℕ}

/-- A position of a cut pair that is not a cut is a fused junction. -/
theorem junction_of_not_cut {z : ℕ} (hz : z ≤ c * A) (h : ¬ IsCut A c F z) :
    ∃ k ∈ F, k * A = z := by
  simp only [IsCut, not_and, not_forall, not_not] at h
  obtain ⟨k, hk, hkz⟩ := h hz
  exact ⟨k, hk, hkz⟩

/-- If any two fused junctions are more than `j` apart, a window of `j` atoms covers at most
`j + 1` entries. -/
theorem window_length_le_succ {j x y : ℕ}
    (hgap : ∀ k₁ ∈ F, ∀ k₂ ∈ F, k₁ < k₂ → j + 1 ≤ k₂ * A - k₁ * A)
    (hw : IsWindow A c F j x y) : y - x ≤ j + 1 := by
  obtain ⟨hx, hy, hxy, hj⟩ := hw
  have hl := length_eq (A := A) (c := c) (F := F) (x := x) (y := y)
  by_contra hcon
  have h2 : 1 < #{z ∈ Ico x y | ¬ IsCut A c F z} := by omega
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq⟩ := one_lt_card.1 h2
  obtain ⟨p, q, hp, hq, hlt⟩ : ∃ p q, p ∈ {z ∈ Ico x y | ¬ IsCut A c F z} ∧
      q ∈ {z ∈ Ico x y | ¬ IsCut A c F z} ∧ p < q := by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact ⟨p₀, q₀, hp₀, hq₀, h⟩
    · exact ⟨q₀, p₀, hq₀, hp₀, h⟩
  simp only [mem_filter, mem_Ico] at hp hq
  obtain ⟨k₁, hk₁, rfl⟩ := junction_of_not_cut (by have := hy.1; omega) hp.2
  obtain ⟨k₂, hk₂, rfl⟩ := junction_of_not_cut (by have := hy.1; omega) hq.2
  have hk : k₁ < k₂ := Nat.lt_of_mul_lt_mul_right hlt
  have hg := hgap k₁ hk₁ k₂ hk₂ hk
  have hxp : x < k₁ * A := lt_of_le_of_ne hp.1.1 fun h => hp.2 (h ▸ hx)
  -- the `j` positions after the first junction are cuts
  have hcuts : atomsIn A c F (k₁ * A + 1) (k₁ * A + 1 + j) = j := by
    have hl' := length_eq (A := A) (c := c) (F := F) (x := k₁ * A + 1) (y := k₁ * A + 1 + j)
    have h0 : #{z ∈ Ico (k₁ * A + 1) (k₁ * A + 1 + j) | ¬ IsCut A c F z} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro z hz hnc
      rw [mem_Ico] at hz
      obtain ⟨k, hk, rfl⟩ := junction_of_not_cut (by have := hy.1; omega) hnc
      have h1 : k₁ < k := Nat.lt_of_mul_lt_mul_right (a := A) (by omega)
      have := hgap k₁ hk₁ k hk h1
      omega
    omega
  have hfirst : 1 ≤ atomsIn A c F x (k₁ * A + 1) :=
    card_pos.2 ⟨x, mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, by omega⟩, hx⟩⟩
  have := atomsIn_add (A := A) (c := c) (F := F) (show x ≤ k₁ * A + 1 by omega)
    (show k₁ * A + 1 ≤ k₁ * A + 1 + j by omega)
  have := atomsIn_add (A := A) (c := c) (F := F) (show x ≤ k₁ * A + 1 + j by omega)
    (show k₁ * A + 1 + j ≤ y by omega)
  omega

/-- With `t`-blocks of span `g` and fused junctions at least `k t` apart, every window of
`k t - 1` atoms has span at most `k g`. -/
theorem windowMax_le_of_gap (e : ℕ → ℕ) {t g k : ℕ} (hblock : ∀ x, span e A x (x + t) = g)
    (hk : 1 ≤ k * t) (hgap : ∀ k₁ ∈ F, ∀ k₂ ∈ F, k₁ < k₂ → k * t ≤ k₂ * A - k₁ * A) :
    windowMax e A c F (k * t - 1) ≤ k * g :=
  windowMax_le e fun x y hw => by
    have := window_length_le_succ (fun k₁ h₁ k₂ h₂ h => by
      have := hgap k₁ h₁ k₂ h₂ h; omega) hw
    calc span e A x y ≤ span e A x (x + k * t) := span_mono e le_rfl (by omega)
      _ = k * g := span_mul_of_block e hblock x k

/-- With `t`-blocks of span `g`, positive entries, and two fused junctions at most `k t - 1`
apart, some window of `k t - 1` atoms has span exceeding `k g`. -/
theorem lt_windowMax_of_pair (e : ℕ → ℕ) (hA : 0 < A) (hF : F ⊆ Ioo 0 c) {t g k : ℕ}
    (hblock : ∀ x, span e A x (x + t) = g) (hpos : ∀ z, 0 < e (z % A))
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ F) (hk₂ : k₂ ∈ F) (hlt : k₁ < k₂) (hd : k₂ * A - k₁ * A + 1 ≤ k * t)
    (hfit : k * t + 1 ≤ c * A) (hn : k * t - 1 ≤ c * A - #F) :
    k * g < windowMax e A c F (k * t - 1) := by
  have hk₁A : A ≤ k₁ * A := Nat.le_mul_of_pos_left A (mem_Ioo.1 (hF hk₁)).1
  have hk₂A : k₂ * A + A ≤ c * A := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right A (mem_Ioo.1 (hF hk₂)).2
  have h12 : k₁ * A < k₂ * A := Nat.mul_lt_mul_of_pos_right hlt hA
  set x₀ := min (k₁ * A - 1) (c * A - (k * t + 1)) with hx₀
  have hx1 : x₀ < k₁ * A := by omega
  have hx2 : k₂ * A < x₀ + (k * t + 1) := by omega
  have hx3 : x₀ + (k * t + 1) ≤ c * A := by omega
  have hj := atoms_le_of_junctions (c := c) (F := F) (S := {k₁, k₂})
    (by intro k hk; rcases mem_insert.1 hk with rfl | hk <;> simp_all) hA
    (x := x₀ + 1) (y := x₀ + (k * t + 1)) fun k hk => by
      rcases mem_insert.1 hk with rfl | hk
      · omega
      · rw [mem_singleton.1 hk]; omega
  rw [card_pair hlt.ne] at hj
  have hle := span_le_windowMax hA hF e (j := k * t - 1) (x := x₀) (y := x₀ + (k * t + 1))
    (by omega) hx3 (by omega) hn
  have hsplit := span_add e (A := A) (show x₀ ≤ x₀ + k * t by omega)
    (show x₀ + k * t ≤ x₀ + (k * t + 1) by omega)
  rw [span_mul_of_block e hblock, show x₀ + (k * t + 1) = x₀ + k * t + 1 by omega,
    span_one] at hsplit
  have := hpos (x₀ + k * t)
  rw [show x₀ + (k * t + 1) = x₀ + k * t + 1 by omega] at hle
  omega

end Gaps

/-- The smallest gap between two fused copy junctions. -/
theorem exists_min_gap {F : Finset ℕ} (hF : 2 ≤ #F) :
    ∃ α, (∃ k₁ ∈ F, ∃ k₂ ∈ F, k₁ < k₂ ∧ k₂ - k₁ = α) ∧
      ∀ k₁ ∈ F, ∀ k₂ ∈ F, k₁ < k₂ → α ≤ k₂ - k₁ := by
  classical
  have hex : ∃ α, ∃ k₁ ∈ F, ∃ k₂ ∈ F, k₁ < k₂ ∧ k₂ - k₁ = α := by
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (by omega : 1 < #F)
    rcases lt_or_gt_of_ne hpq with h | h
    · exact ⟨q - p, p, hp, q, hq, h, rfl⟩
    · exact ⟨p - q, q, hq, p, hp, h, rfl⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k₁ h₁ k₂ h₂ h =>
    Nat.find_min' hex ⟨k₁, h₁, k₂, h₂, h, rfl⟩⟩

/-- One side of the threshold comparison: if the parent built from `e` has two fused junctions
`α` copies apart and every two fused junctions of the parent built from `u` are at least `β`
copies apart with `a α < b β`, then the maxima at length `(a α + 1) t - 1` differ. -/
theorem windowMax_ne_of_threshold {a b t g α β : ℕ} {e u : ℕ → ℕ} {F H : Finset ℕ}
    (ht : 0 < t) (ha : 0 < a) (hF : F ⊆ Ioo 0 b)
    (heb : ∀ x, span e (a * t) x (x + t) = g) (hub : ∀ x, span u (b * t) x (x + t) = g)
    (hepos : ∀ z, 0 < e (z % (a * t)))
    (hα : ∃ k₁ ∈ F, ∃ k₂ ∈ F, k₁ < k₂ ∧ k₂ - k₁ = α)
    (hβ : ∀ k₁ ∈ H, ∀ k₂ ∈ H, k₁ < k₂ → β ≤ k₂ - k₁) (hlt : a * α < b * β)
    (hn : (a * α + 1) * t - 1 ≤ b * (a * t) - #F) :
    windowMax u (b * t) a H ((a * α + 1) * t - 1) ≠
      windowMax e (a * t) b F ((a * α + 1) * t - 1) := by
  obtain ⟨k₁, hk₁, k₂, hk₂, h12, rfl⟩ := hα
  have hk₂b := (mem_Ioo.1 (hF hk₂)).2
  have hk₁0 := (mem_Ioo.1 (hF hk₁)).1
  have hd : k₂ * (a * t) - k₁ * (a * t) = a * (k₂ - k₁) * t := by
    rw [← Nat.sub_mul]; ring
  have h1 : 1 ≤ (a * (k₂ - k₁) + 1) * t := Nat.mul_pos (by omega) ht
  have hcand := windowMax_le_of_gap (A := b * t) (c := a) (F := H) u hub h1 fun h₁ m₁ h₂ m₂ h =>
    by
      have hβ' := hβ h₁ m₁ h₂ m₂ h
      have e1 : h₂ * (b * t) - h₁ * (b * t) = b * (h₂ - h₁) * t := by rw [← Nat.sub_mul]; ring
      rw [e1]
      exact Nat.mul_le_mul_right t (by
        have : b * β ≤ b * (h₂ - h₁) := Nat.mul_le_mul_left b hβ'
        omega)
  have hfit : (a * (k₂ - k₁) + 1) * t + 1 ≤ b * (a * t) := by
    have : (a * (k₂ - k₁) + 1) * t + 1 ≤ (a * (k₂ - k₁) + 2) * t := by
      rw [show a * (k₂ - k₁) + 2 = a * (k₂ - k₁) + 1 + 1 by ring, Nat.succ_mul (a * (k₂ - k₁) + 1)]
      omega
    have h2 : a * (k₂ - k₁) + 2 ≤ a * b := by
      have : a * (k₂ - k₁ + 2) ≤ a * b := Nat.mul_le_mul_left a (by omega)
      rw [Nat.mul_add] at this
      omega
    calc (a * (k₂ - k₁) + 1) * t + 1 ≤ (a * (k₂ - k₁) + 2) * t := this
      _ ≤ a * b * t := Nat.mul_le_mul_right t h2
      _ = b * (a * t) := by ring
  have hsrc := lt_windowMax_of_pair (A := a * t) (c := b) e (Nat.mul_pos (by omega) ht) hF heb
    hepos hk₁ hk₂ h12 (by rw [hd, Nat.add_mul, one_mul]; omega) hfit hn
  omega

/-- **`lem:equal-fusions`, the case `m ≥ 2`.**  Once both inner words are `t`-periodic with
`t`-blocks of span `g` and positive entries, `A = a t`, `B = b t`, and `f = h ≥ 2`, the window
maxima of the two parents cannot all agree.  The smallest gaps `α, β` between fused copy junctions
give the thresholds `a α + 1` and `b β + 1`, which differ by coprimality. -/
theorem equal_fusions_two {a b t g : ℕ} {e u : ℕ → ℕ} {F H : Finset ℕ}
    (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (ht : 0 < t)
    (hF : F ⊆ Ioo 0 b) (hH : H ⊆ Ioo 0 a) (hF2 : 2 ≤ #F) (hfh : #F = #H)
    (heb : ∀ x, span e (a * t) x (x + t) = g) (hub : ∀ x, span u (b * t) x (x + t) = g)
    (hepos : ∀ z, 0 < e (z % (a * t))) (hupos : ∀ z, 0 < u (z % (b * t)))
    (hM : ∀ j, windowMax u (b * t) a H j = windowMax e (a * t) b F j) : False := by
  obtain ⟨α, hαw, hαm⟩ := exists_min_gap hF2
  obtain ⟨β, hβw, hβm⟩ := exists_min_gap (F := H) (by omega)
  have hαb : 1 ≤ α ∧ α ≤ b - 2 := by
    obtain ⟨k₁, h₁, k₂, h₂, h, rfl⟩ := hαw
    have := mem_Ioo.1 (hF h₁); have := mem_Ioo.1 (hF h₂); omega
  have hβa : 1 ≤ β ∧ β ≤ a - 2 := by
    obtain ⟨k₁, h₁, k₂, h₂, h, rfl⟩ := hβw
    have := mem_Ioo.1 (hH h₁); have := mem_Ioo.1 (hH h₂); omega
  have hne : a * α ≠ b * β := by
    intro h
    have hd : b ∣ a * α := ⟨β, h⟩
    have := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_left hd)
    omega
  have hFc : #F ≤ b - 1 := by simpa using card_le_card hF
  -- the earlier threshold fits inside the parent
  have hfitα : (a * α + 1) * t - 1 ≤ b * (a * t) - #F := by
    have h1 : (a * α + 1) * t ≤ (a * (b - 2) + 1) * t :=
      Nat.mul_le_mul_right t (by have := Nat.mul_le_mul_left a hαb.2; omega)
    have h2 : (a * (b - 2) + 1) * t + (b - 1) ≤ b * (a * t) + 1 := by
      have e1 : (a * (b - 2) + 1) * t + (2 * a - 1) * t = b * (a * t) := by
        rw [← Nat.add_mul]; rw [show a * (b - 2) + 1 + (2 * a - 1) = a * b by
          have : a * (b - 2) + 2 * a = a * b := by
            rw [show 2 * a = a * 2 by ring, ← Nat.mul_add]; congr 1; omega
          omega]; ring
      have : b - 1 ≤ (2 * a - 1) * t := le_trans (by omega) (Nat.le_mul_of_pos_right _ ht)
      omega
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact windowMax_ne_of_threshold ht (by omega) hF heb hub hepos hαw hβm h hfitα (hM _)
  · have hfitβ : (b * β + 1) * t - 1 ≤ a * (b * t) - #H := by
      have : (b * β + 1) * t ≤ (a * α + 1) * t := Nat.mul_le_mul_right t (by omega)
      have e1 : a * (b * t) = b * (a * t) := by ring
      omega
    exact windowMax_ne_of_threshold ht (by omega) hH hub heb hupos hβw hαm h hfitβ (hM _).symm


section Counts

variable {A c : ℕ} {F : Finset ℕ}

theorem atomsIn_of_cuts {p q : ℕ} (h : ∀ z, p ≤ z → z < q → IsCut A c F z) :
    atomsIn A c F p q = q - p := by
  have hl := length_eq (A := A) (c := c) (F := F) (x := p) (y := q)
  have h0 : #{z ∈ Ico p q | ¬ IsCut A c F z} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun z hz hn => hn (h z (mem_Ico.1 hz).1 (mem_Ico.1 hz).2)
  omega

variable (hA : 0 < A) (hF : F ⊆ Ioo 0 c)
include hA hF

omit hA in
theorem isCut_low {z : ℕ} (hz : z < A) (hzN : z ≤ c * A) : IsCut A c F z :=
  ⟨hzN, fun k hk he => by
    have := Nat.le_mul_of_pos_left A (mem_Ioo.1 (hF hk)).1
    omega⟩

omit hA in
theorem isCut_high {z : ℕ} (hz : c * A < z + A) (hzN : z ≤ c * A) : IsCut A c F z :=
  ⟨hzN, fun k hk he => by
    have : k * A + A ≤ c * A := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right A (mem_Ioo.1 (hF hk)).2
    omega⟩

/-- **Tail windows.**  For `t < A`, the windows of `n - t` atoms are exactly the `t + 1` windows
omitting `i` leading and `t - i` trailing entries. -/
theorem window_tail_iff {t : ℕ} (htA : t < A) (hc : 1 ≤ c) {x y : ℕ} :
    IsWindow A c F (c * A - #F - t) x y ↔ x ≤ t ∧ y = c * A - t + x := by
  have hAN : A ≤ c * A := Nat.le_mul_of_pos_left A hc
  have hFc : #F ≤ c - 1 := by simpa using card_le_card hF
  have hcA : c - 1 ≤ c * A - A := by
    have : (c - 1) * A + A = c * A := by rw [← Nat.succ_mul]; congr 1; omega
    have : c - 1 ≤ (c - 1) * A := Nat.le_mul_of_pos_right _ hA
    omega
  have htot := atomsIn_total hA hF
  constructor
  · rintro ⟨hx, hy, hxy, hj⟩
    have hxt : x ≤ t := by
      by_contra hcon
      have h1 := atomsIn_add (A := A) (c := c) (F := F) (show 0 ≤ t + 1 by omega)
        (show t + 1 ≤ x by omega)
      have h2 : atomsIn A c F 0 (t + 1) = t + 1 :=
        (atomsIn_of_cuts fun z _ hz => isCut_low hF (by omega) (by omega)).trans (by omega)
      have h3 := atomsIn_add (A := A) (c := c) (F := F) (Nat.zero_le x) hxy
      have h4 := atomsIn_add (A := A) (c := c) (F := F) (Nat.zero_le y) hy.1
      have h5 := atomsIn_add (A := A) (c := c) (F := F) hxy hy.1
      omega
    have hyt : c * A - t ≤ y := by
      by_contra hcon
      have h1 := atomsIn_add (A := A) (c := c) (F := F) (show y ≤ c * A - t by omega)
        (show c * A - t ≤ c * A by omega)
      have h2 : atomsIn A c F (c * A - t) (c * A) = t :=
        (atomsIn_of_cuts fun z hz _ => isCut_high hF (by omega) (by omega)).trans (by omega)
      have h3 : 1 ≤ atomsIn A c F y (c * A - t) :=
        card_pos.2 ⟨y, mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, by omega⟩, hy⟩⟩
      have h4 := atomsIn_add (A := A) (c := c) (F := F) (Nat.zero_le x) hxy
      have h5 := atomsIn_add (A := A) (c := c) (F := F) (Nat.zero_le y) hy.1
      omega
    have h0x : atomsIn A c F 0 x = x :=
      (atomsIn_of_cuts fun z _ hz => isCut_low hF (by omega) (by omega)).trans (by omega)
    have hyN : atomsIn A c F y (c * A) = c * A - y :=
      atomsIn_of_cuts fun z hz hz' => isCut_high hF (by omega) (by omega)
    have h1 := atomsIn_add (A := A) (c := c) (F := F) hxy hy.1
    have h2 := atomsIn_add (A := A) (c := c) (F := F) (Nat.zero_le x) (hxy.trans hy.1)
    have hyc : y ≤ c * A := hy.1
    refine ⟨hxt, ?_⟩
    rw [h1, hj, hyN, ← htot, h0x] at h2
    omega
  · rintro ⟨hx, rfl⟩
    refine ⟨isCut_low hF (by omega) (by omega), isCut_high hF (by omega) (by omega),
      by omega, ?_⟩
    have h0x : atomsIn A c F 0 x = x :=
      (atomsIn_of_cuts fun z _ hz => isCut_low hF (by omega) (by omega)).trans (by omega)
    have hyN : atomsIn A c F (c * A - t + x) (c * A) = t - x :=
      (atomsIn_of_cuts fun z hz hz' => isCut_high hF (by omega) (by omega)).trans
        (by omega)
    have h1 := atomsIn_add (A := A) (c := c) (F := F) (Nat.zero_le x)
      (show x ≤ c * A - t + x by omega)
    have h2 := atomsIn_add (A := A) (c := c) (F := F) (Nat.zero_le (c * A - t + x))
      (show c * A - t + x ≤ c * A by omega)
    omega

theorem maximizers_subset_tail (e : ℕ → ℕ) {t : ℕ} (htA : t < A) (hc : 1 ≤ c) :
    {p ∈ range (c * A + 1) ×ˢ range (c * A + 1) | IsWindow A c F (c * A - #F - t) p.1 p.2 ∧
      span e A p.1 p.2 = windowMax e A c F (c * A - #F - t)} ⊆
      (range (t + 1)).image fun i => (i, c * A - t + i) := by
  intro p hp
  obtain ⟨-, hw, -⟩ := mem_filter.1 hp
  obtain ⟨h1, h2⟩ := (window_tail_iff hA hF htA hc).1 hw
  exact mem_image.2 ⟨p.1, mem_range.2 (by omega), Prod.ext rfl h2.symm⟩

omit hA hF in
theorem card_tail (t : ℕ) : #((range (t + 1)).image fun i => (i, c * A - t + i)) = t + 1 := by
  rw [card_image_of_injective _ fun i j h => (Prod.ext_iff.1 h).1, card_range]

/-- If at least `t + 1` windows of `n - t` atoms attain the maximum, every one does. -/
theorem all_tail_maximize (e : ℕ → ℕ) {t : ℕ} (htA : t < A) (hc : 1 ≤ c)
    (hcount : t + 1 ≤ maxCount e A c F (c * A - #F - t)) {x y : ℕ}
    (hw : IsWindow A c F (c * A - #F - t) x y) :
    windowMax e A c F (c * A - #F - t) ≤ span e A x y := by
  have hsub := maximizers_subset_tail hA hF e htA hc
  have heq := eq_of_subset_of_card_le hsub (by rw [card_tail]; exact hcount)
  obtain ⟨h1, h2⟩ := (window_tail_iff hA hF htA hc).1 hw
  have hmem : (x, y) ∈ (range (t + 1)).image fun i => (i, c * A - t + i) :=
    mem_image.2 ⟨x, mem_range.2 (by omega), by rw [h2]⟩
  rw [← heq] at hmem
  exact (mem_filter.1 hmem).2.2.ge

/-- A virtually `t`-periodic word has all its `t + 1` tail windows maximal. -/
theorem maxCount_tail_of_period (u : ℕ → ℕ) {t : ℕ} (htA : t < A) (hc : 1 ≤ c)
    (hp : ∀ z, u ((z + t) % A) = u (z % A)) :
    maxCount u A c F (c * A - #F - t) = t + 1 := by
  have hAN : A ≤ c * A := Nat.le_mul_of_pos_left A hc
  have hconst : ∀ i, i ≤ t → span u A i (c * A - t + i) = span u A 0 (c * A - t) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have h1 := span_add (A := A) u (show i ≤ i + 1 by omega)
        (show i + 1 ≤ c * A - t + i + 1 by omega)
      have h2 := span_add (A := A) u (show i ≤ c * A - t + i by omega)
        (show c * A - t + i ≤ c * A - t + i + 1 by omega)
      rw [span_one] at h1 h2
      have hm : u ((c * A - t + i) % A) = u (i % A) := by
        rw [← hp, show c * A - t + i + t = i + c * A by omega, Nat.add_mul_mod_self_right]
      rw [hm] at h2
      rw [show c * A - t + (i + 1) = c * A - t + i + 1 by omega]
      have := ih (by omega)
      omega
  have hmax : windowMax u A c F (c * A - #F - t) = span u A 0 (c * A - t) := by
    refine le_antisymm (windowMax_le u fun x y hw => ?_) ?_
    · obtain ⟨h1, rfl⟩ := (window_tail_iff hA hF htA hc).1 hw
      exact (hconst x h1).le
    · have := le_windowMax u ((window_tail_iff hA hF htA hc (x := 0) (y := c * A - t)).2
        ⟨Nat.zero_le _, by omega⟩)
      exact this
  have hsup : ((range (t + 1)).image fun i => (i, c * A - t + i)) ⊆
      {p ∈ range (c * A + 1) ×ˢ range (c * A + 1) | IsWindow A c F (c * A - #F - t) p.1 p.2 ∧
        span u A p.1 p.2 = windowMax u A c F (c * A - #F - t)} := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    have hi' := mem_range.1 hi
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩,
      (window_tail_iff hA hF htA hc).2 ⟨by omega, rfl⟩, ?_⟩
    rw [hmax]
    exact hconst i (by omega)
  have h1 := card_le_card hsup
  have h2 := card_le_card (maximizers_subset_tail hA hF u htA hc)
  rw [card_tail] at h1 h2
  unfold maxCount
  omega

end Counts

section Single

variable {A c k₀ : ℕ}

theorem noncut_single {x y : ℕ} (hy : y ≤ c * A) :
    {z ∈ Ico x y | ¬ IsCut A c {k₀} z} = (Ico x y).filter (· = k₀ * A) := by
  ext z
  simp only [mem_filter, mem_Ico, IsCut, mem_singleton, not_and, forall_eq, not_not]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (h2 (by omega)).symm⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨h1, fun _ => rfl⟩

/-- With a single fused junction `K = k₀ A`, a cut pair is a window of `j` atoms exactly when
it spans `j + 1` entries across `K` or `j` entries elsewhere. -/
theorem window_single_iff {j x y : ℕ} (hx : IsCut A c {k₀} x) (hy : IsCut A c {k₀} y)
    (hxy : x ≤ y) :
    IsWindow A c {k₀} j x y ↔ (x < k₀ * A ∧ k₀ * A < y ∧ y - x = j + 1) ∨
      (¬ (x < k₀ * A ∧ k₀ * A < y) ∧ y - x = j) := by
  have hl := length_eq (A := A) (c := c) (F := {k₀}) (x := x) (y := y)
  rw [noncut_single hy.1, filter_eq'] at hl
  have hl' : y - x = atomsIn A c {k₀} x y + if x ≤ k₀ * A ∧ k₀ * A < y then 1 else 0 := by
    rw [hl]; split_ifs <;> simp_all
  clear hl
  have hxK : x ≠ k₀ * A := fun h => hx.2 k₀ (mem_singleton_self _) h.symm
  have hyK : y ≠ k₀ * A := fun h => hy.2 k₀ (mem_singleton_self _) h.symm
  unfold IsWindow
  constructor
  · rintro ⟨-, -, -, hj⟩
    split_ifs at hl' with h
    · left; omega
    · right; refine ⟨fun h' => h ⟨h'.1.le, h'.2⟩, by omega⟩
  · intro hh
    refine ⟨hx, hy, hxy, ?_⟩
    split_ifs at hl' with h
    · rcases hh with hh | hh
      · omega
      · exfalso; exact hh.1 ⟨lt_of_le_of_ne h.1 hxK, h.2⟩
    · rcases hh with hh | hh
      · exact absurd ⟨hh.1.le, hh.2.1⟩ h
      · omega

theorem isCut_single {z : ℕ} (hz : z ≤ c * A) (hzK : z ≠ k₀ * A) : IsCut A c {k₀} z :=
  ⟨hz, fun k hk' h => hzK (by rw [mem_singleton.1 hk'] at h; exact h.symm)⟩

variable (hA : 0 < A) (hk : k₀ ∈ Ioo 0 c)
include hA hk

/-- **Single fusion count.**  With one fused junction `K = k₀ A`, `t`-blocks of span `g` and
positive entries, the windows of `q t - 1` atoms attaining the maximum are exactly the
`(q t)`-entry intervals across `K`; there are `min K (N + 1 - q t) - (K + 1 - q t)` of them. -/
theorem maxCount_single (e : ℕ → ℕ) {t g q : ℕ} (hblock : ∀ x, span e A x (x + t) = g)
    (hpos : ∀ z, 0 < e (z % A)) (hq : 2 ≤ q * t)
    (hex : k₀ * A + 1 - q * t < min (k₀ * A) (c * A + 1 - q * t)) :
    maxCount e A c {k₀} (q * t - 1) =
      min (k₀ * A) (c * A + 1 - q * t) - (k₀ * A + 1 - q * t) := by
  have hk' := mem_Ioo.1 hk
  have hKN : k₀ * A + A ≤ c * A := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right A hk'.2
  have hspan : ∀ x, span e A x (x + q * t) = q * g := fun x => span_mul_of_block e hblock x q
  have hPw : ∀ x ∈ Ico (k₀ * A + 1 - q * t) (min (k₀ * A) (c * A + 1 - q * t)),
      IsWindow A c {k₀} (q * t - 1) x (x + q * t) := by
    intro x hx
    rw [mem_Ico] at hx
    exact (window_single_iff (isCut_single (by omega) (by omega))
      (isCut_single (by omega) (by omega)) (by omega)).2 (Or.inl ⟨by omega, by omega,
        by omega⟩)
  have hle : ∀ x y, IsWindow A c {k₀} (q * t - 1) x y → span e A x y ≤ q * g := by
    intro x y hw
    have := window_length_le_add hw
    rw [card_singleton] at this
    calc span e A x y ≤ span e A x (x + q * t) := span_mono e le_rfl (by omega)
      _ = q * g := hspan x
  have hmax : windowMax e A c {k₀} (q * t - 1) = q * g := by
    refine le_antisymm (windowMax_le e hle) ?_
    rw [← hspan (k₀ * A + 1 - q * t)]
    exact le_windowMax e (hPw _ (mem_Ico.2 ⟨le_rfl, hex⟩))
  have hset : {p ∈ range (c * A + 1) ×ˢ range (c * A + 1) |
      IsWindow A c {k₀} (q * t - 1) p.1 p.2 ∧
        span e A p.1 p.2 = windowMax e A c {k₀} (q * t - 1)} =
      (Ico (k₀ * A + 1 - q * t) (min (k₀ * A) (c * A + 1 - q * t))).image
        fun x => (x, x + q * t) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_range, mem_image, mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨-, hw, hs⟩
      rw [hmax] at hs
      obtain ⟨hx, hy, hxy, -⟩ := id hw
      rcases (window_single_iff hx hy hxy).1 hw with ⟨h1, h2, h3⟩ | ⟨h1, h3⟩
      · exact ⟨x, ⟨by omega, by have := hy.1; omega⟩, rfl, by omega⟩
      · exfalso
        have hsp := span_add e (A := A) (show x ≤ y by omega) (show y ≤ y + 1 by omega)
        rw [span_one, show y + 1 = x + q * t by omega, hspan] at hsp
        have := hpos y
        omega
    · rintro ⟨x', hx', rfl, rfl⟩
      have hw := hPw x' (mem_Ico.2 hx')
      exact ⟨⟨by omega, by omega⟩, hw, by rw [hmax, hspan]⟩
  unfold maxCount
  rw [hset, card_image_of_injective _ fun x y h => (Prod.ext_iff.1 h).1, Nat.card_Ico]

end Single

/-- Linear `t`-periodicity of a word of length `A = a t` is virtual periodicity of its copies. -/
theorem virtual_period {A t : ℕ} {e : ℕ → ℕ} (hA : 0 < A) (ht : t ∣ A) (htA : t < A)
    (hlin : ∀ i, i + t < A → e (i + t) = e i) : ∀ z, e ((z + t) % A) = e (z % A) := by
  have hiter : ∀ k s, s + k * t < A → e (s + k * t) = e s := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro s hs
      rw [Nat.succ_mul] at hs ⊢
      rw [← add_assoc, hlin _ (by omega), ih s (by omega)]
  obtain ⟨a, rfl⟩ := ht
  intro z
  have hr := Nat.mod_lt z hA
  rw [Nat.add_mod, Nat.mod_eq_of_lt htA]
  rcases Nat.lt_or_ge (z % (t * a) + t) (t * a) with h | h
  · rw [Nat.mod_eq_of_lt h, hlin _ h]
  · have hs : z % (t * a) + t - t * a < t := by omega
    rw [show (z % (t * a) + t) % (t * a) = z % (t * a) + t - t * a by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]]
    have ha : 1 ≤ a := Nat.pos_of_mul_pos_left hA
    have he : z % (t * a) = (z % (t * a) + t - t * a) + (a - 1) * t := by
      have : (a - 1) * t + t = t * a := by rw [← Nat.succ_mul, mul_comm]; congr 1; omega
      omega
    conv_rhs => rw [he]
    rw [hiter _ _ (by omega)]

/-- Block spans of a virtually `t`-periodic word of length `a t` and total `a g`. -/
theorem block_span {a t g : ℕ} {e : ℕ → ℕ} (ha : 0 < a) (ht : 0 < t)
    (he : ∑ i ∈ range (a * t), e i = a * g) (hp : ∀ z, e ((z + t) % (a * t)) = e (z % (a * t))) :
    ∀ x, span e (a * t) x (x + t) = g := by
  intro x
  rw [span_of_period e hp x]
  have h1 := span_mul_of_block e (fun x => span_of_period e hp x) 0 a
  have hP := span_period e (Nat.mul_pos ha ht) 0
  rw [zero_add] at h1 hP
  rw [hP, he] at h1
  exact Nat.eq_of_mul_eq_mul_left ha h1.symm

/-- The nearer-end distance of the fused junction `j M` in `c` copies of length `M` is a
multiple `x M` with `1 ≤ x < c`. -/
theorem exists_end_distance {j c M : ℕ} (hj : j ∈ Ioo 0 c) :
    ∃ x, 1 ≤ x ∧ x < c ∧ min (j * M) (c * M - j * M) = x * M := by
  have hj' := mem_Ioo.1 hj
  rcases le_total j (c - j) with h | h
  · refine ⟨j, hj'.1, hj'.2, min_eq_left ?_⟩
    rw [← Nat.sub_mul]; exact Nat.mul_le_mul_right M h
  · refine ⟨c - j, by omega, by omega, ?_⟩
    rw [← Nat.sub_mul]
    exact min_eq_right (Nat.mul_le_mul_right M h)

/-- **`lem:equal-fusions`, the count comparison at `m = 1`.**  Two parents of one length `N`,
each with a single fused junction, `t`-blocks of span `g` and positive entries, whose
nearer-end distances `s t < r t` are multiples of `t`, have different numbers of maximizing
windows at `s t + t - 1` atoms if `t > 1`, and at `s t + 1` atoms if `t = 1`. -/
theorem single_counts_differ {A c k A' c' k' t g g' : ℕ} {e e' : ℕ → ℕ} (hA : 0 < A)
    (hA' : 0 < A') (ht : 0 < t) (hk : k ∈ Ioo 0 c) (hk' : k' ∈ Ioo 0 c')
    (hN : c * A = c' * A')
    (heb : ∀ x, span e A x (x + t) = g) (heb' : ∀ x, span e' A' x (x + t) = g')
    (hepos : ∀ z, 0 < e (z % A)) (hepos' : ∀ z, 0 < e' (z % A'))
    {s r : ℕ} (hs : min (k * A) (c * A - k * A) = s * t)
    (hr : min (k' * A') (c' * A' - k' * A') = r * t) (hsr : s < r) :
    ∃ q, maxCount e A c {k} (q * t - 1) ≠ maxCount e' A' c' {k'} (q * t - 1) := by
  have hk1 := mem_Ioo.1 hk
  have hk1' := mem_Ioo.1 hk'
  have hKA : A ≤ k * A := Nat.le_mul_of_pos_left A hk1.1
  have hKN : k * A + A ≤ c * A := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right A hk1.2
  have hKA' : A' ≤ k' * A' := Nat.le_mul_of_pos_left A' hk1'.1
  have hKN' : k' * A' + A' ≤ c' * A' := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right A' hk1'.2
  have hrs : s * t + t ≤ r * t := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right t hsr
  have hs1 : 1 ≤ s * t := by
    rw [← hs]; exact le_min (by omega) (by omega)
  rcases Nat.lt_or_ge 1 t with ht1 | ht1
  · refine ⟨s + 1, fun h => ?_⟩
    have hL : (s + 1) * t = s * t + t := Nat.succ_mul s t
    rw [maxCount_single hA hk e heb hepos (by omega) (by rw [hL]; omega),
      maxCount_single hA' hk' e' heb' hepos' (by omega) (by rw [hL]; omega), hL] at h
    omega
  · have ht1 : t = 1 := by omega
    subst ht1
    refine ⟨s + 2, fun h => ?_⟩
    simp only [mul_one] at hs hr hrs hs1
    have e1 := maxCount_single hA hk e heb hepos (q := s + 2) (by omega)
      (by simp only [mul_one]; omega)
    have e2 := maxCount_single hA' hk' e' heb' hepos' (q := s + 2) (by omega)
      (by simp only [mul_one]; omega)
    rw [e1, e2] at h
    simp only [mul_one] at h
    omega

/-- **`lem:equal-fusions`, the case `m = 1`.**  Once both inner words have `t`-blocks of span
`g` and positive entries, `A = a t`, `B = b t`, and each parent has one fused junction, the
numbers of maximizing windows at the lengths `q t - 1` cannot all agree. -/
theorem equal_fusions_one {a b t g : ℕ} {e u : ℕ → ℕ} {j k : ℕ}
    (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (ht : 0 < t)
    (hj : j ∈ Ioo 0 b) (hk : k ∈ Ioo 0 a)
    (heb : ∀ x, span e (a * t) x (x + t) = g) (hub : ∀ x, span u (b * t) x (x + t) = g)
    (hepos : ∀ z, 0 < e (z % (a * t))) (hupos : ∀ z, 0 < u (z % (b * t)))
    (hC : ∀ q, maxCount u (b * t) a {k} (q * t - 1) = maxCount e (a * t) b {j} (q * t - 1)) :
    False := by
  obtain ⟨x, hx1, hxb, hx⟩ := exists_end_distance (M := a * t) hj
  obtain ⟨y, hy1, hya, hy⟩ := exists_end_distance (M := b * t) hk
  have ha : 0 < a := by have := mem_Ioo.1 hk; omega
  have hA : 0 < a * t := Nat.mul_pos ha ht
  have hB : 0 < b * t := Nat.mul_pos (by omega) ht
  have hN : b * (a * t) = a * (b * t) := by ring
  rw [show x * (a * t) = (x * a) * t by ring] at hx
  rw [show y * (b * t) = (y * b) * t by ring] at hy
  have hne : x * a ≠ y * b := by
    intro h
    have hd : b ∣ a * x := ⟨y, by rw [mul_comm a x, h, mul_comm]⟩
    have := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_left hd)
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨q, hq⟩ := single_counts_differ hA hB ht hj hk hN heb hub hepos hupos hx hy h
    exact hq (hC q).symm
  · obtain ⟨q, hq⟩ := single_counts_differ hB hA ht hk hj hN.symm hub heb hupos hepos hy hx h
    exact hq (hC q)

/-- **`lem:equal-fusions`.**  At `f = h = m ≥ 1` the window data of the two parents cannot
agree.  The data compared are all window maxima `M_j` and the numbers `maxCount` of maximizing
windows.

**Differs from the paper's route.**  The paper compares the multiplicity of the
lexicographically smallest maximizing span-count vector (`lem:atom-inventory`).  The proof uses
it only at lengths where every maximizing window carries one inventory: at `n - t` the
candidate's `t + 1` tail windows, and at a sampled length `q t - 1` with `m = 1` the windows
containing the single fusion.  There the selected multiplicity is the number of maximizing
windows, which is the hypothesis encoded here; that identification is not formalized. -/
theorem equal_fusions {a b A B g : ℕ} {e u : ℕ → ℕ} {F H : Finset ℕ}
    (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (hA : 0 < A) (hB : 0 < B)
    (hg : 0 < g) (hF : F ⊆ Ioo 0 b) (hH : H ⊆ Ioo 0 a)
    (he : ∑ i ∈ range A, e i = a * g) (hu : ∑ i ∈ range B, u i = b * g)
    (hepos : ∀ i, 0 < e i) (hupos : ∀ i, 0 < u i)
    (hn : b * A - #F = a * B - #H) (hh : 1 ≤ #H) (hfh : #F = #H)
    (hM : ∀ j, windowMax u B a H j = windowMax e A b F j)
    (hC : ∀ j, maxCount u B a H j = maxCount e A b F j) : False := by
  obtain ⟨t, rfl, rfl, hp, -, -, hchain⟩ := equal_fusions_blocks hab hb hcop hA hB hg hF
    hH he hu hn hh hfh (hM _).le fun t => (hM _).ge
  have ht : 0 < t := Nat.pos_of_mul_pos_left hA
  have hta : t < a * t := by
    have : 2 * t ≤ a * t := Nat.mul_le_mul_right t (by omega)
    omega
  have htb : t < b * t := by
    have : 2 * t ≤ b * t := Nat.mul_le_mul_right t hb
    omega
  have hvu : ∀ z, u ((z + t) % (b * t)) = u (z % (b * t)) := hp
  have hcu := maxCount_tail_of_period hB hH u htb (by omega) hvu
  have hlen : a * (b * t) - #H - t = b * (a * t) - #F - t := by
    rw [hfh, show a * (b * t) = b * (a * t) by ring]
  rw [hlen, hC] at hcu
  have hlin := equal_fusions_period (by omega) hb ht hF hchain fun x y hw =>
    all_tail_maximize hA hF e hta (by omega) hcu.ge hw
  have hve := virtual_period hA (dvd_mul_left t a) hta hlin
  have heb := block_span (by omega) ht he hve
  have hub := block_span (by omega) ht hu hvu
  rcases Nat.lt_or_ge 1 #F with h2 | h1
  · exact equal_fusions_two hab hb hcop ht hF hH h2 hfh heb hub (fun z => hepos _)
      (fun z => hupos _) hM
  · obtain ⟨j, rfl⟩ := card_eq_one.1 (show #F = 1 by omega)
    obtain ⟨k, rfl⟩ := card_eq_one.1 (show #H = 1 by omega)
    exact equal_fusions_one hb hcop ht (hF (mem_singleton_self j))
      (hH (mem_singleton_self k)) heb hub (fun z => hepos _) (fun z => hupos _) fun q => hC _

end SkewPeriodComparison.FusionWindows
