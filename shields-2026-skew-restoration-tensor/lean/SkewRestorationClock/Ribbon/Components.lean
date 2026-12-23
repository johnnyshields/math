/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Components.lean (border matching and window readout)
import Mathlib

/-!
# Weak components of a flag-list pair and the suffix statement

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, «The actual end counts», `eq:suffix`) and the definitions of
`sec:clock` (weak height, cuts, positive components, units and vacancies).

A flag pair `F = (R, C)` is a row set and a column set of positions.  The weak step at a position
`k` is `[k ∈ C] - [k ∈ R]`, the weak height `hAt F k` before the position `k` is the sum of the
steps at the positions `< k`.  A positive component is an interval `[a, b]`, `a < b`, with
`hAt F a = 0`, positive height after every position of `[a, b)` and zero after `b`
(`IsPosComp`).  Its local flags are the flags in `[a, b]` shifted to start at `0`
(`localFlags`).  A color is a function `κ` of the local flags that determines the span
(`SpanDetermined`: equal colors have equal spans, here the largest flag position).  `startsOf`
is the set of starts of the components of a color.

* `suffix_sets`: let `N` be a neutral head and `I` the initial head with `N` obtained from `I` by
  restoring the column `0` and adding a row or removing a column at `a` (the height increases by
  one on `[1, a]` and the flags agree beyond `a`).  Let `[0, B]` be the first component of `N`.
  Then for every color, the starts in `I` and in `N` agree beyond `B`; the starts of `N` in
  `[0, B]` are `{0}` or empty, those of `I` lie in `[1, B]`, and the first is nonempty only if
  `I` has no component of that color starting in `[0, B]`.
* `suffix_lists`: the consequence `y_l = z_{q - r_0 + l}` for the increasing start lists
  (`eq:suffix`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open Finset

/-- A pair of flag lists: rows and columns. -/
abbrev Flags := Finset ℕ × Finset ℕ

/-- The weak step `[k ∈ C] - [k ∈ R]` at the position `k`. -/
def step (F : Flags) (k : ℕ) : ℤ := (if k ∈ F.2 then 1 else 0) - (if k ∈ F.1 then 1 else 0)

/-- The weak height before the position `k`. -/
def hAt (F : Flags) (k : ℕ) : ℤ := ∑ j ∈ Finset.range k, step F j

theorem hAt_succ (F : Flags) (k : ℕ) : hAt F (k + 1) = hAt F k + step F k := by
  simp [hAt, Finset.sum_range_succ]

/-- A positive component `[a, b]` of the flag pair. -/
def IsPosComp (F : Flags) (a b : ℕ) : Prop :=
  a < b ∧ hAt F a = 0 ∧ (∀ j, a ≤ j → j < b → 0 < hAt F (j + 1)) ∧ hAt F (b + 1) = 0

/-- The flags of `F` in `[a, b]`, shifted to start at `0`. -/
def localFlags (F : Flags) (a b : ℕ) : Flags :=
  (((F.1.filter fun k => a ≤ k ∧ k ≤ b)).image (· - a),
    ((F.2.filter fun k => a ≤ k ∧ k ≤ b)).image (· - a))

/-- The largest flag position. -/
def spanOf (F : Flags) : ℕ := (F.1 ∪ F.2).sup id

/-- A color: a function of the local flags that determines the span. -/
def SpanDetermined {γ : Type*} (κ : Flags → γ) : Prop :=
  ∀ f g : Flags, κ f = κ g → spanOf f = spanOf g

open scoped Classical in
/-- The starts of the positive components of the color `c`. -/
noncomputable def startsOf {γ : Type*} (κ : Flags → γ) (F : Flags) (c : γ) (L : ℕ) : Finset ℕ :=
  (Finset.range L).filter fun a => ∃ b, IsPosComp F a b ∧ κ (localFlags F a b) = c

theorem localFlags_congr {F G : Flags} {a b : ℕ}
    (h1 : ∀ k, a ≤ k → k ≤ b → (k ∈ F.1 ↔ k ∈ G.1))
    (h2 : ∀ k, a ≤ k → k ≤ b → (k ∈ F.2 ↔ k ∈ G.2)) : localFlags F a b = localFlags G a b := by
  classical
  unfold localFlags
  refine Prod.ext ?_ ?_
  · ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hya, hyb⟩, rfl⟩; exact ⟨y, ⟨(h1 y hya hyb).mp hy, hya, hyb⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hya, hyb⟩, rfl⟩; exact ⟨y, ⟨(h1 y hya hyb).mpr hy, hya, hyb⟩, rfl⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hya, hyb⟩, rfl⟩; exact ⟨y, ⟨(h2 y hya hyb).mp hy, hya, hyb⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hya, hyb⟩, rfl⟩; exact ⟨y, ⟨(h2 y hya hyb).mpr hy, hya, hyb⟩, rfl⟩

theorem step_le_one (F : Flags) (k : ℕ) : -1 ≤ step F k ∧ step F k ≤ 1 := by
  unfold step; split_ifs <;> simp

/-- The span of a positive component is its length. -/
theorem spanOf_localFlags {F : Flags} {a b : ℕ} (h : IsPosComp F a b) :
    spanOf (localFlags F a b) = b - a := by
  obtain ⟨hab, -, hpos, hend⟩ := h
  have hb : 0 < hAt F b := hpos (b - 1) (by omega) (by omega) |> fun h => by
    rwa [show b - 1 + 1 = b by omega] at h
  have hbR : b ∈ F.1 := by
    have h1 := hAt_succ F b
    have h2 := step_le_one F b
    unfold step at h1 h2
    by_contra hnot
    simp only [hnot, ite_false, sub_zero] at h1
    split_ifs at h1 <;> omega
  apply le_antisymm
  · unfold spanOf
    refine Finset.sup_le fun k hk => ?_
    simp only [localFlags, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hk
    rcases hk with ⟨x, ⟨-, hx⟩, rfl⟩ | ⟨x, ⟨-, hx⟩, rfl⟩ <;> simp only [id] <;> omega
  · unfold spanOf
    refine le_trans ?_ (Finset.le_sup (f := id) (b := b - a) ?_)
    · exact le_rfl
    · simp only [localFlags, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inl ⟨b, ⟨hbR, by omega, le_rfl⟩, rfl⟩

section Suffix

variable {γ : Type*} {κ : Flags → γ} {N I : Flags} {a B : ℕ}

/-- **The suffix statement, sets of starts** (`eq:suffix`). -/
theorem suffix_sets (hκ : SpanDetermined κ) (hI0 : ∀ k, 0 ≤ hAt I k)
    (hh : ∀ k, hAt N k = hAt I k + (if 1 ≤ k ∧ k ≤ a then 1 else 0))
    (hflag : ∀ k, a < k → (k ∈ N.1 ↔ k ∈ I.1) ∧ (k ∈ N.2 ↔ k ∈ I.2))
    (hcol0 : 0 ∉ I.2) (hN : IsPosComp N 0 B) (c : γ) (L : ℕ) :
    (∀ s, B < s → s < L → (s ∈ startsOf κ I c L ↔ s ∈ startsOf κ N c L)) ∧
    (∀ s ∈ startsOf κ N c L, s ≤ B → s = 0) ∧
    (∀ s ∈ startsOf κ I c L, s ≤ B → 1 ≤ s) ∧
    (0 ∈ startsOf κ N c L → ∀ s ∈ startsOf κ I c L, B < s) := by
  classical
  obtain ⟨hB0, hN0, hNpos, hNend⟩ := hN
  have haB : a ≤ B := by
    by_contra hlt
    have := hh (B + 1)
    have h1 := hI0 (B + 1)
    simp only [show 1 ≤ B + 1 ∧ B + 1 ≤ a from ⟨by omega, by omega⟩, and_self, ↓reduceIte] at this
    omega
  have hNp : ∀ k, 1 ≤ k → k ≤ B → 0 < hAt N k := fun k h1 h2 => by
    have := hNpos (k - 1) (by omega) (by omega)
    rwa [show k - 1 + 1 = k by omega] at this
  have heq : ∀ k, a < k → hAt N k = hAt I k := fun k hk => by
    simp only [hh k, show ¬ (1 ≤ k ∧ k ≤ a) by omega, ↓reduceIte, add_zero]
  -- components of `N` starting in `[0, B]`
  have hN2 : ∀ s b, IsPosComp N s b → s ≤ B → s = 0 ∧ b = B := by
    rintro s b ⟨hsb, hs0, hpos, hend⟩ hsB
    have hs : s = 0 := by
      by_contra hne
      have := hNp s (by omega) hsB
      omega
    subst hs
    refine ⟨rfl, ?_⟩
    by_contra hbB
    rcases lt_or_gt_of_ne hbB with h | h
    · have := hNp (b + 1) (by omega) (by omega)
      omega
    · have := hpos B (by omega) h
      omega
  have hI3 : ∀ s b, IsPosComp I s b → s ≤ B → 1 ≤ s ∧ b ≤ B := by
    rintro s b ⟨hsb, hs0, hpos, hend⟩ hsB
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hs : s = 0 := by omega
      subst hs
      have := hpos 0 le_rfl hsb
      rw [hAt_succ, hs0] at this
      have h2 : step I 0 ≤ 0 := by
        unfold step; simp [hcol0]; split_ifs <;> omega
      omega
    · by_contra hb
      have h1 := hpos B (by omega) (by omega)
      have h2 := heq (B + 1) (by omega)
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs hsL
    simp only [startsOf, Finset.mem_filter, Finset.mem_range]
    have hsa : a < s := by omega
    have hcomp : ∀ b, IsPosComp I s b ↔ IsPosComp N s b := by
      intro b
      unfold IsPosComp
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, by rw [heq s hsa]; exact h2, fun j hj1 hj2 => ?_, by
          rw [heq (b + 1) (by omega)]; exact h4⟩
        rw [heq (j + 1) (by omega)]; exact h3 j hj1 hj2
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, by rw [← heq s hsa]; exact h2, fun j hj1 hj2 => ?_, by
          rw [← heq (b + 1) (by omega)]; exact h4⟩
        rw [← heq (j + 1) (by omega)]; exact h3 j hj1 hj2
    have hloc : ∀ b, localFlags I s b = localFlags N s b := fun b =>
      localFlags_congr (fun k hk _ => (hflag k (by omega)).1.symm)
        (fun k hk _ => (hflag k (by omega)).2.symm)
    refine and_congr Iff.rfl (exists_congr fun b => and_congr (hcomp b) ?_)
    rw [hloc b]
  · intro s hs hsB
    simp only [startsOf, Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨-, b, hb, -⟩ := hs
    exact (hN2 s b hb hsB).1
  · intro s hs hsB
    simp only [startsOf, Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨-, b, hb, -⟩ := hs
    exact (hI3 s b hb hsB).1
  · intro h0 s hs
    simp only [startsOf, Finset.mem_filter, Finset.mem_range] at h0 hs
    obtain ⟨-, b0, hb0, hc0⟩ := h0
    obtain ⟨-, b, hb, hc⟩ := hs
    by_contra hsB
    have hsB' : s ≤ B := by omega
    obtain ⟨-, hbB⟩ := hI3 s b hb hsB'
    have hs1 := (hI3 s b hb hsB').1
    have hb0B := (hN2 0 b0 hb0 (by omega)).2
    have hspan := hκ _ _ (hc.trans hc0.symm)
    rw [spanOf_localFlags hb, spanOf_localFlags hb0] at hspan
    have := hb.1
    omega

end Suffix

/-- The increasing list of a union of two finite sets of naturals, one entirely below the other. -/
theorem sort_union_of_lt {A T : Finset ℕ} (h : ∀ a ∈ A, ∀ t ∈ T, a < t) :
    (A ∪ T).sort (· ≤ ·) = A.sort (· ≤ ·) ++ T.sort (· ≤ ·) := by
  classical
  have hnd : (A.sort (· ≤ ·) ++ T.sort (· ≤ ·)).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have := h x (by simpa using hx) x (by simpa using hy)
    omega
  have hpw : (A.sort (· ≤ ·) ++ T.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨(Finset.sortedLT_sort A).pairwise.imp le_of_lt, (Finset.sortedLT_sort T).pairwise.imp
      le_of_lt, ?_⟩
    intro x hx y hy
    exact (h x (by simpa using hx) y (by simpa using hy)).le
  have e : (A.sort (· ≤ ·) ++ T.sort (· ≤ ·)).toFinset = A ∪ T := by
    rw [List.toFinset_append, Finset.sort_toFinset, Finset.sort_toFinset]
  have := (List.toFinset_sort (r := (· ≤ ·)) hnd).mpr hpw
  rw [e] at this
  exact this

section SuffixLists

variable {γ : Type*} {κ : Flags → γ} {N I : Flags} {a B : ℕ}

/-- **`eq:suffix`.**  For the increasing start lists `y` (in `I`) and `z` (in `N`) of one color,
`y_l = z_{q - r_0 + l}` for `1 ≤ l ≤ r_0` with `1 ≤ q - r_0 + l ≤ q`, where `r_0` and `q` are the
lengths. -/
theorem suffix_lists (hκ : SpanDetermined κ) (hI0 : ∀ k, 0 ≤ hAt I k)
    (hh : ∀ k, hAt N k = hAt I k + (if 1 ≤ k ∧ k ≤ a then 1 else 0))
    (hflag : ∀ k, a < k → (k ∈ N.1 ↔ k ∈ I.1) ∧ (k ∈ N.2 ↔ k ∈ I.2))
    (hcol0 : 0 ∉ I.2) (hN : IsPosComp N 0 B) (c : γ) (L : ℕ) :
    ∀ l : ℕ, 1 ≤ l → l ≤ ((startsOf κ I c L).sort (· ≤ ·)).length →
      ((startsOf κ I c L).sort (· ≤ ·)).length <
        ((startsOf κ N c L).sort (· ≤ ·)).length + l →
      ((startsOf κ I c L).sort (· ≤ ·))[l - 1]? =
        ((startsOf κ N c L).sort (· ≤ ·))[((startsOf κ N c L).sort (· ≤ ·)).length + l -
          ((startsOf κ I c L).sort (· ≤ ·)).length - 1]? := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := suffix_sets hκ hI0 hh hflag hcol0 hN c L
  set SI := startsOf κ I c L with hSI
  set SN := startsOf κ N c L with hSN
  have hsubI : ∀ s ∈ SI, s < L := fun s hs => by
    simp only [hSI, startsOf, Finset.mem_filter, Finset.mem_range] at hs; exact hs.1
  have hsubN : ∀ s ∈ SN, s < L := fun s hs => by
    simp only [hSN, startsOf, Finset.mem_filter, Finset.mem_range] at hs; exact hs.1
  set A := SI.filter (· ≤ B) with hA
  set T := SI.filter (B < ·) with hT
  set Z := SN.filter (· ≤ B) with hZ
  have hTN : SN.filter (B < ·) = T := by
    ext s
    simp only [hT, Finset.mem_filter]
    constructor
    · rintro ⟨hs, hB⟩; exact ⟨(h1 s hB (hsubN s hs)).mpr hs, hB⟩
    · rintro ⟨hs, hB⟩; exact ⟨(h1 s hB (hsubI s hs)).mp hs, hB⟩
  have hSIeq : SI = A ∪ T := by
    ext s
    simp only [hA, hT, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      by_cases hsB : s ≤ B
      · exact Or.inl ⟨hs, hsB⟩
      · exact Or.inr ⟨hs, by omega⟩
    · rintro (⟨hs, -⟩ | ⟨hs, -⟩) <;> exact hs
  have hSNeq : SN = Z ∪ T := by
    rw [← hTN]
    ext s
    simp only [hZ, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      by_cases hsB : s ≤ B
      · exact Or.inl ⟨hs, hsB⟩
      · exact Or.inr ⟨hs, by omega⟩
    · rintro (⟨hs, -⟩ | ⟨hs, -⟩) <;> exact hs
  have hAT : ∀ x ∈ A, ∀ t ∈ T, x < t := fun x hx t ht => by
    simp only [hA, hT, Finset.mem_filter] at hx ht; omega
  have hZT : ∀ x ∈ Z, ∀ t ∈ T, x < t := fun x hx t ht => by
    simp only [hZ, hT, Finset.mem_filter] at hx ht; omega
  have hy : SI.sort (· ≤ ·) = A.sort (· ≤ ·) ++ T.sort (· ≤ ·) := by
    rw [hSIeq]; exact sort_union_of_lt hAT
  have hz : SN.sort (· ≤ ·) = Z.sort (· ≤ ·) ++ T.sort (· ≤ ·) := by
    rw [hSNeq]; exact sort_union_of_lt hZT
  have hZsub : Z ⊆ {0} := fun s hs => by
    simp only [hZ, Finset.mem_filter] at hs
    simpa using h2 s hs.1 hs.2
  intro l hl1 hlr hlt
  rw [hy] at hlr
  rw [hy, hz] at hlt ⊢
  simp only [List.length_append, Finset.length_sort] at hlr hlt ⊢
  rcases Finset.subset_singleton_iff.mp hZsub with hZe | hZe
  · rw [hZe] at hlt ⊢
    simp only [Finset.card_empty, Finset.sort_empty, List.nil_append, zero_add] at hlt ⊢
    have hl : A.card < l := by omega
    rw [List.getElem?_append_right (by simp [Finset.length_sort]; omega),
      show T.card + l - (A.card + T.card) - 1 = l - 1 - A.card by omega]
    simp [Finset.length_sort]
  · have h0 : 0 ∈ SN := by
      have : 0 ∈ Z := by rw [hZe]; simp
      exact (Finset.mem_filter.mp this).1
    have hAe : A = ∅ := by
      ext s
      simp only [hA, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hs, hsB⟩
      have := h4 h0 s hs
      omega
    simp only [hAe, hZe, Finset.card_empty, Finset.sort_empty, List.nil_append, zero_add,
      Finset.card_singleton, Finset.sort_singleton, List.singleton_append] at hlr hlt ⊢
    rw [show 1 + T.card + l - T.card - 1 = l by omega]
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    simp

end SuffixLists

section Alteration

variable {N I : Flags} {a : ℕ}

theorem hAt_alteration (hstep : ∀ j, step N j = step I j + (if j = 0 then 1 else 0) -
    (if j = a then 1 else 0)) (k : ℕ) :
    hAt N k = hAt I k + (if 1 ≤ k ∧ k ≤ a then 1 else 0) := by
  unfold hAt
  simp only [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_range]
  by_cases h : 1 ≤ k ∧ k ≤ a
  · simp [h.1, show ¬ a < k by omega, h.2]; omega
  · by_cases h1 : 1 ≤ k
    · have h2 : 0 < k := h1
      have h3 : ¬ k ≤ a := by omega
      have h4 : a < k := by omega
      simp [h2, h3, h4]
    · have : k = 0 := by omega
      subst this; simp

/-- **Adding a row at `a`.**  The neutral head is the initial head with the column `0` restored
and a row added at `a`. -/
theorem alteration_addRow (h0 : 0 ∉ I.2) (ha : a ∉ I.1) (hC : N.2 = insert 0 I.2)
    (hR : N.1 = insert a I.1) :
    (∀ k, hAt N k = hAt I k + (if 1 ≤ k ∧ k ≤ a then 1 else 0)) ∧
      ∀ k, a < k → (k ∈ N.1 ↔ k ∈ I.1) ∧ (k ∈ N.2 ↔ k ∈ I.2) := by
  refine ⟨hAt_alteration fun j => ?_, fun k hk => ?_⟩
  · unfold step
    rw [hC, hR]
    by_cases hj0 : j = 0
    · subst hj0
      by_cases ha0 : a = 0
      · subst ha0; simp [h0, ha]
      · simp [h0, Ne.symm ha0]
        by_cases hh : 0 ∈ I.1 <;> simp [hh]
    · by_cases hja : j = a
      · subst hja; simp [ha, hj0]
      · simp [hj0, hja]
  · rw [hC, hR]
    simp only [Finset.mem_insert]
    constructor
    · constructor
      · rintro (h | h)
        · omega
        · exact h
      · exact Or.inr
    · constructor
      · rintro (h | h)
        · omega
        · exact h
      · exact Or.inr

/-- **Removing a column at `a`.**  The neutral head is the initial head with the column `0`
restored and the column `a` removed. -/
theorem alteration_removeCol (h0 : 0 ∉ I.2) (ha : a ∈ I.2) (hC : N.2 = insert 0 (I.2.erase a))
    (hR : N.1 = I.1) :
    (∀ k, hAt N k = hAt I k + (if 1 ≤ k ∧ k ≤ a then 1 else 0)) ∧
      ∀ k, a < k → (k ∈ N.1 ↔ k ∈ I.1) ∧ (k ∈ N.2 ↔ k ∈ I.2) := by
  have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
  refine ⟨hAt_alteration fun j => ?_, fun k hk => ?_⟩
  · unfold step
    rw [hC, hR]
    by_cases hj0 : j = 0
    · subst hj0
      simp [h0, Ne.symm ha0]
      by_cases hh : 0 ∈ I.1 <;> simp [hh]
    · by_cases hja : j = a
      · subst hja; simp [ha, hj0]
      · simp [hj0, hja]
  · rw [hC, hR]
    simp only [Finset.mem_insert, Finset.mem_erase]
    refine ⟨trivial, ?_⟩
    constructor
    · rintro (h | ⟨-, h⟩)
      · omega
      · exact h
    · intro h; exact Or.inr ⟨by omega, h⟩

end Alteration

/-! ## Non-vacuity

`I = (rows {2}, columns {1})` has the component `[1, 2]`; removing the column at `a = 1` and
restoring the column `0` gives `N = (rows {2}, columns {0})` with the first component `[0, 2]`. -/

example : IsPosComp (({2}, {0}) : Flags) 0 2 ∧ IsPosComp (({2}, {1}) : Flags) 1 2 := by
  constructor
  · refine ⟨by norm_num, by simp [hAt], fun j _ hj => ?_, by simp [hAt, step]⟩
    interval_cases j <;> simp [hAt, step]
  · refine ⟨by norm_num, by simp [hAt, step], fun j hj1 hj => ?_,
      by simp [hAt, step]⟩
    interval_cases j; simp [hAt, step]

end SkewRestorationClock.Ribbon
