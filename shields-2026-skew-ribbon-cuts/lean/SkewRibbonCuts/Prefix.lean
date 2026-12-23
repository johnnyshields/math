/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Graph
import SkewRibbonCoarsenings.Nonlinear

/-!
# Prefixes, contexts and the marked-block formula

Formalizes `shields-2026-skew-ribbon-cuts.tex`, section `sec:exchange` (prefixes on a word, the
families `C_P`, `J_P`, `eq:marked`).

A prefix of weight `a` on the cut set `P` is a list of positive integers with sum `a` all of whose
nonempty partial sums, the last included, are cuts of `P`; it is determined by the set `U ⊆ P`,
`U < a`, of its proper partial sums when `a ∈ P`.  `prefPoly P a` is the sum, over the prefixes, of
the monomial of their multiset of parts, in the polynomial semiring `Poly` of finitely supported
`ℕ`-valued functions on multisets with the convolution product.  The coefficient `.coeff M` counts
the prefixes with multiset `M`.  `markedPoly n P t a` does the same for the coarsenings of the
ribbon with a marked gap of length `n - t` starting at `a`, with the exterior as the multiset.

`ctxPoly n P t K` is `C_P(K)`, the contexts `[P, P^*]` with first weight in `K`; `joinPoly P Q t K`
is `J_P(K)`, the pairs `[P, Q]`.

The marked-block formula is a bijection between the coarsenings with a marked gap and pairs of
prefixes (`markedPoly_eq_sum`).  Gap multisets are compared through their multiplicities, which
count consecutive pairs of the endpoint set `T ∪ {0, n}` (`count_gaps`); the count is additive
over a split at the marked gap (`consecCount_union`) and invariant under the reflection
`y ↦ n - y` (`consecCount_image_reflect`).
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- Polynomials in the exterior lengths: finitely supported `ℕ`-valued functions on multisets of
lengths, with the convolution product (`M₁ * M₂ = M₁ + M₂`). -/
abbrev Poly : Type := AddMonoidAlgebra ℕ (Multiset ℕ)

/-- The monomial of one part of length `k`. -/
noncomputable def part (k : ℕ) : Poly := AddMonoidAlgebra.single {k} 1

lemma part_mul_single (m : ℕ) (M : Multiset ℕ) :
    part m * (AddMonoidAlgebra.single M 1 : Poly) = AddMonoidAlgebra.single (m ::ₘ M) 1 := by
  rw [part, AddMonoidAlgebra.single_mul_single, Multiset.singleton_add, mul_one]

open Classical in
/-- The generating polynomial of the prefixes of weight `a` on `P`. -/
noncomputable def prefPoly (P : Finset ℕ) (a : ℕ) : Poly :=
  if a = 0 then 1
  else if a ∈ P then
    ∑ U ∈ (P.filter (fun x => 0 < x ∧ x < a)).powerset, AddMonoidAlgebra.single (gaps a U) 1
  else 0

open Classical in
/-- The generating polynomial, in the exterior, of the coarsenings of the ribbon `P` of weight `n`
with a marked gap of length `n - t` starting at `a`. -/
noncomputable def markedPoly (n : ℕ) (P : Finset ℕ) (t a : ℕ) : Poly :=
  ∑ T ∈ P.powerset.filter (fun T => IsGap n T a (n - t)),
    AddMonoidAlgebra.single ((gaps n T).erase (n - t)) 1

/-- `C_P(K)`: the contexts `[P, P^*]` of total weight `t` with first weight in `K`. -/
noncomputable def ctxPoly (n : ℕ) (P : Finset ℕ) (t : ℕ) (K : Finset ℕ) : Poly :=
  ∑ a ∈ K, prefPoly P a * prefPoly (revCuts n P) (t - a)

/-- `J_P(K)`: the pairs `[P, Q]` of total weight `t` with first weight in `K`. -/
noncomputable def joinPoly (P Q : Finset ℕ) (t : ℕ) (K : Finset ℕ) : Poly :=
  ∑ a ∈ K, prefPoly P a * prefPoly Q (t - a)

/-! ### Counting gaps through consecutive pairs -/

/-- `b` and `b + j` are consecutive elements of `E`, with `j` positive. -/
def IsConsec (E : Finset ℕ) (b j : ℕ) : Prop :=
  0 < j ∧ b ∈ E ∧ b + j ∈ E ∧ ∀ y ∈ E, ¬ (b < y ∧ y < b + j)

open Classical in
/-- The number of pairs of consecutive elements of `E` at distance `j`. -/
noncomputable def consecCount (E : Finset ℕ) (j : ℕ) : ℕ :=
  (E.filter fun b => IsConsec E b j).card

/-- The consecutive pairs of `E₁ ∪ E₂` at distance `j`, where `E₁` ends at `a` and `E₂` starts at
`e > a`, are those of `E₁`, those of `E₂`, and the pair `(a, e)`. -/
lemma consecCount_union {E₁ E₂ : Finset ℕ} {a e : ℕ} (hae : a < e) (ha : a ∈ E₁) (he : e ∈ E₂)
    (h₁ : ∀ y ∈ E₁, y ≤ a) (h₂ : ∀ y ∈ E₂, e ≤ y) (j : ℕ) :
    consecCount (E₁ ∪ E₂) j =
      consecCount E₁ j + consecCount E₂ j + if j = e - a then 1 else 0 := by
  classical
  have key : ∀ b, IsConsec (E₁ ∪ E₂) b j ↔
      IsConsec E₁ b j ∨ IsConsec E₂ b j ∨ (b = a ∧ j = e - a) := by
    intro b
    constructor
    · rintro ⟨hj, hb, hbj, hno⟩
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · have hba := h₁ b hb1
        rcases Finset.mem_union.mp hbj with hbj1 | hbj2
        · left
          refine ⟨hj, hb1, hbj1, fun y hy => hno y (Finset.mem_union_left _ hy)⟩
        · right; right
          have h2 := h₂ _ hbj2
          have hb' : b = a := by
            by_contra hne
            exact hno a (Finset.mem_union_left _ ha) ⟨by omega, by omega⟩
          subst hb'
          refine ⟨rfl, ?_⟩
          by_contra hne
          exact hno e (Finset.mem_union_right _ he) ⟨by omega, by omega⟩
      · have hbe := h₂ b hb2
        rcases Finset.mem_union.mp hbj with hbj1 | hbj2
        · have := h₁ _ hbj1; omega
        · right; left
          refine ⟨hj, hb2, hbj2, fun y hy => hno y (Finset.mem_union_right _ hy)⟩
    · rintro (⟨hj, hb, hbj, hno⟩ | ⟨hj, hb, hbj, hno⟩ | ⟨rfl, hj⟩)
      · refine ⟨hj, Finset.mem_union_left _ hb, Finset.mem_union_left _ hbj, ?_⟩
        intro y hy
        rcases Finset.mem_union.mp hy with hy1 | hy2
        · exact hno y hy1
        · have := h₂ y hy2; have := h₁ _ hbj; omega
      · refine ⟨hj, Finset.mem_union_right _ hb, Finset.mem_union_right _ hbj, ?_⟩
        intro y hy
        rcases Finset.mem_union.mp hy with hy1 | hy2
        · have := h₁ y hy1; have := h₂ _ hb; omega
        · exact hno y hy2
      · refine ⟨by omega, Finset.mem_union_left _ ha, ?_, ?_⟩
        · have : b + j = e := by omega
          rw [this]; exact Finset.mem_union_right _ he
        · intro y hy
          rcases Finset.mem_union.mp hy with hy1 | hy2
          · have := h₁ y hy1; omega
          · have := h₂ y hy2; omega
  unfold consecCount
  have hset : (E₁ ∪ E₂).filter (fun b => IsConsec (E₁ ∪ E₂) b j) =
      ((E₁.filter fun b => IsConsec E₁ b j) ∪ (E₂.filter fun b => IsConsec E₂ b j)) ∪
        (if j = e - a then {a} else ∅) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_union, key]
    constructor
    · rintro ⟨_, h | h | h⟩
      · exact Or.inl (Or.inl ⟨h.2.1, h⟩)
      · exact Or.inl (Or.inr ⟨h.2.1, h⟩)
      · right; simp [h.2, h.1]
    · rintro ((⟨_, h⟩ | ⟨_, h⟩) | h)
      · exact ⟨Or.inl h.2.1, Or.inl h⟩
      · exact ⟨Or.inr h.2.1, Or.inr (Or.inl h)⟩
      · by_cases hj : j = e - a
        · simp only [hj, ite_true] at h
          have hb : b = a := by simpa using h
          exact ⟨Or.inl (hb ▸ ha), Or.inr (Or.inr ⟨hb, hj⟩)⟩
        · simp [hj] at h
  rw [hset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · by_cases hj : j = e - a <;> simp [hj]
  · rw [Finset.disjoint_left]
    intro b h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have := h₁ _ h1.2.2.2.1; have := h₂ _ h2.2.2.1; omega
  · rw [Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_left]
      intro b h1 h2
      by_cases hj : j = e - a
      · simp only [hj, ite_true] at h2
        have hb : b = a := by simpa using h2
        simp only [Finset.mem_filter] at h1
        have := h₁ _ h1.2.2.2.1; omega
      · simp [hj] at h2
    · rw [Finset.disjoint_left]
      intro b h1 h2
      by_cases hj : j = e - a
      · simp only [hj, ite_true] at h2
        have hb : b = a := by simpa using h2
        simp only [Finset.mem_filter] at h1
        have := h₂ _ h1.2.2.1; omega
      · simp [hj] at h2


/-- Membership in the reflection `y ↦ n - y` of a set of elements `≤ n`. -/
lemma mem_image_reflect {E : Finset ℕ} {n : ℕ} (hE : ∀ y ∈ E, y ≤ n) (x : ℕ) :
    x ∈ E.image (n - ·) ↔ x ≤ n ∧ n - x ∈ E := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := hE y hy
    exact ⟨by omega, by rwa [show n - (n - y) = y by omega]⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨n - x, hx', by omega⟩

/-- Consecutive pairs of the reflection of `E` are the reflected consecutive pairs of `E`. -/
lemma isConsec_image_reflect {E : Finset ℕ} {n : ℕ} (hE : ∀ y ∈ E, y ≤ n) (c j : ℕ) :
    IsConsec (E.image (n - ·)) c j ↔ c + j ≤ n ∧ IsConsec E (n - (c + j)) j := by
  have hm := mem_image_reflect hE
  constructor
  · rintro ⟨hj, hc, hcj, hno⟩
    rw [hm] at hc hcj
    refine ⟨hcj.1, hj, hcj.2, ?_, ?_⟩
    · rw [show n - (c + j) + j = n - c by omega]; exact hc.2
    · intro y hy ⟨h1, h2⟩
      have := hE y hy
      exact hno (n - y) ((hm _).mpr ⟨by omega, by rwa [show n - (n - y) = y by omega]⟩)
        ⟨by omega, by omega⟩
  · rintro ⟨hcn, hj, hb, hbj, hno⟩
    refine ⟨hj, (hm _).mpr ⟨by omega, ?_⟩, (hm _).mpr ⟨hcn, hb⟩, ?_⟩
    · rwa [show n - c = n - (c + j) + j by omega]
    · intro y hy ⟨h1, h2⟩
      rw [hm] at hy
      exact hno (n - y) hy.2 ⟨by omega, by omega⟩

/-- The count of consecutive pairs is invariant under the reflection `y ↦ n - y`. -/
lemma consecCount_image_reflect {E : Finset ℕ} {n : ℕ} (hE : ∀ y ∈ E, y ≤ n) (j : ℕ) :
    consecCount (E.image (n - ·)) j = consecCount E j := by
  classical
  unfold consecCount
  have hE' : ∀ y ∈ E.image (n - ·), y ≤ n := fun y hy => ((mem_image_reflect hE y).mp hy).1
  refine Finset.card_nbij' (fun c => n - (c + j)) (fun b => n - (b + j)) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc ⊢
    have := (isConsec_image_reflect hE c j).mp hc.2
    exact ⟨this.2.2.1, this.2⟩
  · intro b hb
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb ⊢
    have hbn := hE _ hb.2.2.2.1
    have h2 : IsConsec (E.image (n - ·)) (n - (b + j)) j := by
      rw [isConsec_image_reflect hE]
      refine ⟨by omega, ?_⟩
      rw [show n - (n - (b + j) + j) = b by omega]; exact hb.2
    exact ⟨h2.2.1, h2⟩
  · intro c hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc
    have := (isConsec_image_reflect hE c j).mp hc.2
    change n - (n - (c + j) + j) = c
    omega
  · intro b hb
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
    have hbn := hE _ hb.2.2.2.1
    change n - (n - (b + j) + j) = b
    omega


/-- The supremum of the elements of `T` below `y` is `0` or lies in `T`. -/
lemma sup_filter_lt_mem (T : Finset ℕ) (y : ℕ) :
    (T.filter (· < y)).sup id = 0 ∨ (T.filter (· < y)).sup id ∈ T := by
  classical
  rcases (T.filter (· < y)).eq_empty_or_nonempty with h | h
  · left; simp [h]
  · right
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ h id
    rw [he]; exact (Finset.mem_filter.mp hi).1

/-- An element of `T` below `y` is at most the supremum of those elements. -/
lemma le_sup_filter_lt {T : Finset ℕ} {y z : ℕ} (hz : z ∈ T) (hzy : z < y) :
    z ≤ (T.filter (· < y)).sup id := by
  classical
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hz, hzy⟩)

/-- A bound on the elements of `T` below `y` bounds their supremum. -/
lemma sup_filter_lt_le {T : Finset ℕ} {y b : ℕ} (h : ∀ z ∈ T, z < y → z ≤ b) :
    (T.filter (· < y)).sup id ≤ b := by
  classical
  refine Finset.sup_le fun z hz => ?_
  obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
  exact h z hz1 hz2

/-- The multiplicity of `j` among the gaps of `T` is the number of consecutive pairs at distance
`j` in `T ∪ {0, n}`. -/
lemma count_gaps {n : ℕ} (hn : 0 < n) {T : Finset ℕ} (hT : IsCutSet n T) (j : ℕ) :
    (gaps n T).count j = consecCount (insert 0 (insert n T)) j := by
  classical
  by_cases hj : j = 0
  · subst hj
    rw [Multiset.count_eq_zero.mpr (fun h => absurd (gaps_pos hn hT 0 h) (lt_irrefl 0))]
    unfold consecCount
    simp [IsConsec]
  · have hTn : ∀ y ∈ T, 0 < y ∧ y < n := fun y hy => Finset.mem_Ioo.mp (hT hy)
    have hyn : ∀ y ∈ insert n T, 0 < y ∧ y ≤ n := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact ⟨hn, le_rfl⟩
      · have := hTn y h; omega
    have hlt : ∀ y ∈ insert n T, (T.filter (· < y)).sup id < y := by
      intro y hy
      rw [Finset.sup_lt_iff (hyn y hy).1]
      intro b hb
      exact (Finset.mem_filter.mp hb).2
    unfold gaps consecCount
    rw [Multiset.count_map]
    change (Finset.filter (fun y => j = y - (T.filter (· < y)).sup id) (insert n T)).card = _
    refine Finset.card_nbij' (fun y => y - j) (fun b => b + j) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy ⊢
      obtain ⟨hy1, hy2⟩ := hy
      have h1 := hlt y hy1
      have h2 := hyn y hy1
      have hs : (T.filter (· < y)).sup id = y - j := by omega
      have hmem : y - j ∈ insert 0 (insert n T) := by
        rw [← hs]
        rcases sup_filter_lt_mem T y with h | h
        · rw [h]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
      refine ⟨hmem, by omega, hmem, ?_, ?_⟩
      · rw [show y - j + j = y by omega]
        exact Finset.mem_insert_of_mem hy1
      · intro z hz ⟨hz1, hz2⟩
        rw [show y - j + j = y by omega] at hz2
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · omega
        · rcases Finset.mem_insert.mp hz' with rfl | hzT
          · have := h2.2; omega
          · have := le_sup_filter_lt hzT hz2
            omega
    · intro b hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb ⊢
      obtain ⟨hb1, hj0, hb2, hb3, hno⟩ := hb
      have hy : b + j ∈ insert n T := by
        rcases Finset.mem_insert.mp hb3 with h | h
        · omega
        · exact h
      have hbsup : (T.filter (· < b + j)).sup id = b := by
        apply le_antisymm
        · apply sup_filter_lt_le
          intro z hz hzy
          by_contra hzb
          exact hno z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
            ⟨by omega, hzy⟩
        · rcases Finset.mem_insert.mp hb2 with h | h
          · omega
          · rcases Finset.mem_insert.mp h with h | h
            · have := (hyn _ hy).2; omega
            · exact le_sup_filter_lt h (by omega)
      exact ⟨hy, by omega⟩
    · intro y hy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy
      have := hlt y hy.1
      change y - j + j = y
      omega
    · intro b hb
      change b + j - j = b
      omega


/-- The block lengths of a prefix of weight `m` with proper partial sums `U`; empty for the empty
prefix of weight `0`. -/
def prefGaps (m : ℕ) (U : Finset ℕ) : Multiset ℕ := if m = 0 then 0 else gaps m U

/-- The multiplicities in `prefGaps` count consecutive pairs of `U ∪ {0, m}`. -/
lemma count_prefGaps {m : ℕ} {U : Finset ℕ} (hU : IsCutSet m U) (j : ℕ) :
    (prefGaps m U).count j = consecCount (insert 0 (insert m U)) j := by
  by_cases hm : m = 0
  · subst hm
    have : U = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have := Finset.mem_Ioo.mp (hU hx)
      omega
    subst this
    classical
    have h0 : consecCount ({0} : Finset ℕ) j = 0 := by
      unfold consecCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro b hb ⟨hj, -, hbj, -⟩
      simp at hb hbj
      omega
    simpa [prefGaps] using h0.symm
  · simp only [prefGaps, hm, ite_false]
    exact count_gaps (Nat.pos_of_ne_zero hm) hU j

open Classical in
/-- `prefPoly` as a sum over subsets, with the empty prefix of weight `0` as `1`. -/
lemma prefPoly_eq (P : Finset ℕ) (a : ℕ) :
    prefPoly P a = if a = 0 ∨ a ∈ P then
      ∑ U ∈ (P.filter (fun x => 0 < x ∧ x < a)).powerset,
        AddMonoidAlgebra.single (prefGaps a U) 1 else 0 := by
  by_cases h0 : a = 0
  · subst h0
    simp [prefPoly, prefGaps, AddMonoidAlgebra.one_def]
  · by_cases hP : a ∈ P
    · simp only [prefPoly, h0, hP, ite_false, ite_true, or_true]
      refine Finset.sum_congr rfl fun U _ => ?_
      simp [prefGaps, h0]
    · simp [prefPoly, h0, hP]


/-- The part of the coarsening `T` left of a marked gap starting at `a`. -/
def markLeft (a : ℕ) (T : Finset ℕ) : Finset ℕ := T.filter (· < a)

/-- The part of the coarsening `T` right of a marked gap of length `n - t` starting at `a`,
reflected by `y ↦ n - y`. -/
def markRight (n t a : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (T.filter (a + (n - t) < ·)).image (n - ·)

/-- Membership in the reflected part of a coarsening right of the marked gap. -/
lemma mem_markRight {n t a : ℕ} {T : Finset ℕ} (hT : IsCutSet n T) (x : ℕ) :
    x ∈ markRight n t a T ↔ x ≤ n ∧ n - x ∈ T ∧ a + (n - t) < n - x := by
  have hF : ∀ y ∈ T.filter (a + (n - t) < ·), y ≤ n := fun y hy =>
    (Finset.mem_Ioo.mp (hT (Finset.mem_filter.mp hy).1)).2.le
  unfold markRight
  rw [mem_image_reflect hF, Finset.mem_filter]

/-- The exterior of a coarsening with a marked gap is the union of the gaps of its left and right
parts. -/
lemma gaps_split {n t a : ℕ} {T : Finset ℕ} (hT : IsCutSet n T) (ht : t < n) (ha : a ≤ t)
    (hg : IsGap n T a (n - t)) :
    IsCutSet a (markLeft a T) ∧ IsCutSet (t - a) (markRight n t a T) ∧
      (gaps n T).erase (n - t) =
        prefGaps a (markLeft a T) + prefGaps (t - a) (markRight n t a T) := by
  classical
  obtain ⟨hj, hga, hge, hno⟩ := hg
  have hn : 0 < n := by omega
  have hTn : ∀ y ∈ T, 0 < y ∧ y < n := fun y hy => Finset.mem_Ioo.mp (hT hy)
  have hL : IsCutSet a (markLeft a T) := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Ioo.mpr ⟨(hTn x h1).1, h2⟩
  have hR : IsCutSet (t - a) (markRight n t a T) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (mem_markRight hT x).mp hx
    have := hTn _ h2
    exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  refine ⟨hL, hR, ?_⟩
  -- the endpoint set of `T` splits at the marked gap
  have hRle : ∀ y ∈ insert 0 (insert (t - a) (markRight n t a T)), y ≤ n := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · omega
    rcases Finset.mem_insert.mp h with rfl | h
    · omega
    · have := Finset.mem_Ioo.mp (hR h); omega
  have hET : insert 0 (insert n T) =
      insert 0 (insert a (markLeft a T)) ∪
        (insert 0 (insert (t - a) (markRight n t a T))).image (n - ·) := by
    ext x
    rw [Finset.mem_union, mem_image_reflect hRle]
    simp only [Finset.mem_insert, markLeft, Finset.mem_filter, mem_markRight hT]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
      · have := hTn x h
        rcases lt_trichotomy x a with h1 | h1 | h1
        · exact Or.inl (Or.inr (Or.inr ⟨h, h1⟩))
        · exact Or.inl (Or.inr (Or.inl h1))
        · rcases lt_trichotomy x (a + (n - t)) with h2 | h2 | h2
          · exact absurd ⟨h1, h2⟩ (hno x h)
          · exact Or.inr ⟨by omega, Or.inr (Or.inl (by omega))⟩
          · refine Or.inr ⟨by omega, Or.inr (Or.inr ⟨by omega, ?_, by omega⟩)⟩
            rwa [show n - (n - x) = x by omega]
    · rintro ((h | h | ⟨h, h1⟩) | ⟨hxn, h | h | ⟨h1, h2, h3⟩⟩)
      · exact Or.inl h
      · rcases hga with h0 | h0
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (h ▸ h0))
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (by omega))
      · rcases hge with h0 | h0
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by rwa [show x = a + (n - t) by omega]))
      · exact Or.inr (Or.inr (by rwa [show n - (n - x) = x by omega] at h2))
  have hu1 : ∀ y ∈ insert 0 (insert a (markLeft a T)), y ≤ a := by
    intro y hy
    simp only [Finset.mem_insert, markLeft, Finset.mem_filter] at hy
    omega
  have hu2 : ∀ y ∈ (insert 0 (insert (t - a) (markRight n t a T))).image (n - ·),
      a + (n - t) ≤ y := by
    intro y hy
    rw [mem_image_reflect hRle] at hy
    obtain ⟨hy1, hy2⟩ := hy
    simp only [Finset.mem_insert, mem_markRight hT] at hy2
    omega
  have hu3 : a + (n - t) ∈ (insert 0 (insert (t - a) (markRight n t a T))).image (n - ·) := by
    rw [mem_image_reflect hRle]
    refine ⟨by omega, ?_⟩
    rw [show n - (a + (n - t)) = t - a by omega]
    simp
  have hcount : ∀ x, (gaps n T).count x = (prefGaps a (markLeft a T)).count x +
      (prefGaps (t - a) (markRight n t a T)).count x + if x = n - t then 1 else 0 := by
    intro x
    rw [count_gaps hn hT, hET, count_prefGaps hL, count_prefGaps hR,
      consecCount_union (a := a) (e := a + (n - t)) (by omega) (by simp) hu3 hu1 hu2,
      consecCount_image_reflect hRle, show a + (n - t) - a = n - t by omega]
  have hsum : gaps n T = prefGaps a (markLeft a T) + prefGaps (t - a) (markRight n t a T) +
      {n - t} := by
    ext x
    rw [hcount, Multiset.count_add, Multiset.count_add, Multiset.count_singleton]
  rw [hsum, add_comm _ ({n - t} : Multiset ℕ), Multiset.singleton_add, Multiset.erase_cons_head]

/-- The coarsening with a marked gap of length `n - t` starting at `a`, from the cuts `U` left of
it and the reflected cuts `V` right of it. -/
def markJoin (n t a : ℕ) (U V : Finset ℕ) : Finset ℕ :=
  U ∪ (if a = 0 then ∅ else {a}) ∪ (if a + (n - t) = n then ∅ else {a + (n - t)}) ∪
    V.image (n - ·)

/-- Membership in `markJoin`. -/
lemma mem_markJoin {n t a : ℕ} {U V : Finset ℕ} (hV : ∀ y ∈ V, y ≤ n) (x : ℕ) :
    x ∈ markJoin n t a U V ↔ x ∈ U ∨ (x = a ∧ a ≠ 0) ∨ (x = a + (n - t) ∧ a + (n - t) ≠ n) ∨
      (x ≤ n ∧ n - x ∈ V) := by
  unfold markJoin
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, mem_image_reflect hV]
  have e1 : x ∈ (if a = 0 then (∅ : Finset ℕ) else {a}) ↔ x = a ∧ a ≠ 0 := by
    split_ifs with h <;> simp [h]
  have e2 : x ∈ (if a + (n - t) = n then (∅ : Finset ℕ) else {a + (n - t)}) ↔
      x = a + (n - t) ∧ a + (n - t) ≠ n := by
    split_ifs with h <;> simp [h]
  rw [e1, e2]
  tauto

/-- `markJoin` is a coarsening with the marked gap whose left and right parts are `U` and `V`. -/
lemma markJoin_props {n t a : ℕ} {U V : Finset ℕ} (ht : t < n) (ha : a ≤ t)
    (hU : ∀ x ∈ U, 0 < x ∧ x < a) (hV : ∀ x ∈ V, 0 < x ∧ x < t - a) :
    IsCutSet n (markJoin n t a U V) ∧ IsGap n (markJoin n t a U V) a (n - t) ∧
      markLeft a (markJoin n t a U V) = U ∧ markRight n t a (markJoin n t a U V) = V := by
  classical
  have hVn : ∀ y ∈ V, y ≤ n := fun y hy => by have := hV y hy; omega
  have hm := mem_markJoin (n := n) (t := t) (a := a) (U := U) hVn
  have hcut : IsCutSet n (markJoin n t a U V) := by
    intro x hx
    rw [hm] at hx
    refine Finset.mem_Ioo.mpr ?_
    rcases hx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hU x h; omega
    · omega
    · omega
    · have := hV _ h2; omega
  refine ⟨hcut, ⟨by omega, ?_, ?_, ?_⟩, ?_, ?_⟩
  · by_cases h : a = 0
    · exact Or.inl h
    · exact Or.inr ((hm a).mpr (Or.inr (Or.inl ⟨rfl, h⟩)))
  · by_cases h : a + (n - t) = n
    · exact Or.inl h
    · exact Or.inr ((hm _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))
  · intro y hy ⟨h1, h2⟩
    rw [hm] at hy
    rcases hy with h | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have := hU y h; omega
    · omega
    · omega
    · have := hV _ h4; omega
  · ext x
    unfold markLeft
    rw [Finset.mem_filter, hm]
    constructor
    · rintro ⟨h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩, hx⟩
      · exact h
      · omega
      · omega
      · have := hV _ h2; omega
    · intro h
      exact ⟨Or.inl h, (hU x h).2⟩
  · ext x
    rw [mem_markRight hcut, hm]
    constructor
    · rintro ⟨hx, h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩
      · have := hU _ h; omega
      · omega
      · omega
      · rwa [show n - (n - x) = x by omega] at h2
    · intro h
      have := hV x h
      refine ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩)), by omega⟩
      rwa [show n - (n - x) = x by omega]

/-- A coarsening with a marked gap is rebuilt from its left and right parts. -/
lemma markJoin_markLeft_markRight {n t a : ℕ} {T : Finset ℕ} (hT : IsCutSet n T)
    (hg : IsGap n T a (n - t)) :
    markJoin n t a (markLeft a T) (markRight n t a T) = T := by
  classical
  obtain ⟨hj, hga, hge, hno⟩ := hg
  have hTn : ∀ y ∈ T, 0 < y ∧ y < n := fun y hy => Finset.mem_Ioo.mp (hT hy)
  have hRn : ∀ y ∈ markRight n t a T, y ≤ n := fun y hy => ((mem_markRight hT y).mp hy).1
  ext x
  rw [mem_markJoin hRn, mem_markRight hT]
  simp only [markLeft, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hx, h1, h2, h3⟩)
    · exact h
    · rcases hga with h0 | h0
      · omega
      · exact h1 ▸ h0
    · rcases hge with h0 | h0
      · omega
      · exact h1 ▸ h0
    · rwa [show n - (n - x) = x by omega] at h2
  · intro h
    have := hTn x h
    rcases lt_trichotomy x a with h1 | h1 | h1
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr (Or.inl ⟨h1, by omega⟩)
    · rcases lt_trichotomy x (a + (n - t)) with h2 | h2 | h2
      · exact absurd ⟨h1, h2⟩ (hno x h)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by rwa [show n - (n - x) = x by omega],
          by omega⟩))

open Classical in
/-- `markedPoly` as a sum over pairs of prefixes, when both end points of the marked gap are
available. -/
lemma markedPoly_eq_sum {n : ℕ} {P : Finset ℕ} (hP : IsCutSet n P) {t a : ℕ} (ht : t < n)
    (ha : a ≤ t) (hc : (a = 0 ∨ a ∈ P) ∧ (t - a = 0 ∨ t - a ∈ revCuts n P)) :
    markedPoly n P t a =
      ∑ UV ∈ (P.filter (fun x => 0 < x ∧ x < a)).powerset ×ˢ
          ((revCuts n P).filter (fun x => 0 < x ∧ x < t - a)).powerset,
        AddMonoidAlgebra.single (prefGaps a UV.1 + prefGaps (t - a) UV.2) 1 := by
  have hPn : ∀ y ∈ P, 0 < y ∧ y < n := fun y hy => Finset.mem_Ioo.mp (hP hy)
  have hrev : ∀ x, x ∈ revCuts n P ↔ x ≤ n ∧ n - x ∈ P :=
    fun x => mem_image_reflect (fun y hy => (hPn y hy).2.le) x
  unfold markedPoly
  refine Finset.sum_nbij' (fun T => (markLeft a T, markRight n t a T))
    (fun UV => markJoin n t a UV.1 UV.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨hTP, hg⟩ := hT
    have hcut : IsCutSet n T := fun x hx => hP (hTP hx)
    simp only [Finset.mem_product, Finset.mem_powerset]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hTP h1, (Finset.mem_Ioo.mp (hcut h1)).1, h2⟩
    · obtain ⟨h1, h2, h3⟩ := (mem_markRight hcut x).mp hx
      have := Finset.mem_Ioo.mp (hcut h2)
      exact Finset.mem_filter.mpr ⟨(hrev x).mpr ⟨h1, hTP h2⟩, by omega, by omega⟩
  · rintro ⟨U, V⟩ hUV
    simp only [Finset.mem_product, Finset.mem_powerset] at hUV
    obtain ⟨hU, hV⟩ := hUV
    have hU' : ∀ x ∈ U, 0 < x ∧ x < a := fun x hx => by
      exact (Finset.mem_filter.mp (hU hx)).2
    have hV' : ∀ x ∈ V, 0 < x ∧ x < t - a := fun x hx => by
      exact (Finset.mem_filter.mp (hV hx)).2
    have hVn : ∀ y ∈ V, y ≤ n := fun y hy => by have := hV' y hy; omega
    obtain ⟨hcut, hgap, -, -⟩ := markJoin_props ht ha hU' hV'
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx => ?_, hgap⟩
    rw [mem_markJoin hVn] at hx
    rcases hx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (Finset.mem_filter.mp (hU h)).1
    · rcases hc.1 with h0 | h0
      · omega
      · exact h1 ▸ h0
    · rcases hc.2 with h0 | h0
      · omega
      · have := ((hrev _).mp h0).2
        rw [show n - (t - a) = a + (n - t) by omega] at this
        exact h1 ▸ this
    · have h3 := (hrev _).mp (Finset.mem_filter.mp (hV h2)).1
      have h4 := h3.2
      rwa [show n - (n - x) = x by omega] at h4
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    exact markJoin_markLeft_markRight (fun x hx => hP (hT.1 hx)) hT.2
  · rintro ⟨U, V⟩ hUV
    simp only [Finset.mem_product, Finset.mem_powerset] at hUV
    obtain ⟨hU, hV⟩ := hUV
    have hU' : ∀ x ∈ U, 0 < x ∧ x < a := fun x hx => by
      exact (Finset.mem_filter.mp (hU hx)).2
    have hV' : ∀ x ∈ V, 0 < x ∧ x < t - a := fun x hx => by
      exact (Finset.mem_filter.mp (hV hx)).2
    obtain ⟨-, -, h1, h2⟩ := markJoin_props ht ha hU' hV'
    exact Prod.ext h1 h2
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    have hcut : IsCutSet n T := fun x hx => hP (hT.1 hx)
    rw [(gaps_split hcut ht ha hT.2).2.2]

/-! ### The marked-block formula and `eq:marked` -/

open Classical in
/-- The count `markedCount` is the coefficient of `markedPoly`. -/
lemma markedCount_eq (n : ℕ) (P : Finset ℕ) (t : ℕ) (M : Multiset ℕ) (a : ℕ) :
    markedCount n P t M a = (markedPoly n P t a).coeff M := by
  unfold markedCount markedPoly
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, ← Finset.filter_filter,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

open Classical in
/-- The marked-block formula: a coarsening with a marked gap of length `n - t` starting at `a ≤ t`
is a prefix of weight `a` on `P` and a prefix of weight `t - a` on `P^*`. -/
lemma markedPoly_eq {n : ℕ} {P : Finset ℕ} (hP : IsCutSet n P) {t a : ℕ} (ht : t < n)
    (ha : a ≤ t) : markedPoly n P t a = prefPoly P a * prefPoly (revCuts n P) (t - a) := by
  have hPn : ∀ y ∈ P, 0 < y ∧ y < n := fun y hy => Finset.mem_Ioo.mp (hP hy)
  have hrev : ∀ x, x ∈ revCuts n P ↔ x ≤ n ∧ n - x ∈ P :=
    fun x => mem_image_reflect (fun y hy => (hPn y hy).2.le) x
  by_cases hc : (a = 0 ∨ a ∈ P) ∧ (t - a = 0 ∨ t - a ∈ revCuts n P)
  · rw [markedPoly_eq_sum hP ht ha hc, prefPoly_eq, prefPoly_eq]
    simp only [hc.1, hc.2, ↓reduceIte]
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
    rw [AddMonoidAlgebra.single_mul_single]
    simp
  · have hempty : P.powerset.filter (fun T => IsGap n T a (n - t)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT hg
      apply hc
      have hTP := Finset.mem_powerset.mp hT
      obtain ⟨hj, hga, hge, -⟩ := hg
      refine ⟨?_, ?_⟩
      · rcases hga with h | h
        · exact Or.inl h
        · exact Or.inr (hTP h)
      · rcases hge with h | h
        · left; omega
        · right
          rw [hrev]
          refine ⟨by omega, ?_⟩
          rw [show n - (t - a) = a + (n - t) by omega]
          exact hTP h
    have h0 : markedPoly n P t a = 0 := by
      unfold markedPoly
      rw [hempty, Finset.sum_empty]
    rw [h0, prefPoly_eq, prefPoly_eq]
    by_cases h1 : a = 0 ∨ a ∈ P
    · have h2 : ¬ (t - a = 0 ∨ t - a ∈ revCuts n P) := fun h => hc ⟨h1, h⟩
      simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

/-- A gap of a coarsening is a consecutive pair of the endpoint set `T ∪ {0, n}`. -/
lemma isGap_iff_isConsec {n : ℕ} {T : Finset ℕ} (hT : IsCutSet n T) (a j : ℕ) :
    IsGap n T a j ↔ IsConsec (insert 0 (insert n T)) a j := by
  have hTn : ∀ y ∈ T, 0 < y ∧ y < n := fun y hy => Finset.mem_Ioo.mp (hT hy)
  have hEn : ∀ y ∈ insert 0 (insert n T), y ≤ n := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · omega
    rcases Finset.mem_insert.mp h with rfl | h
    · exact le_rfl
    · have := hTn y h; omega
  constructor
  · rintro ⟨hj, hga, hge, hno⟩
    refine ⟨hj, ?_, ?_, ?_⟩
    · rcases hga with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    · rcases hge with h | h
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    · intro y hy ⟨h1, h2⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · omega
      rcases Finset.mem_insert.mp hy' with rfl | hy''
      · rcases hge with h | h
        · omega
        · have := hTn _ h; omega
      · exact hno y hy'' ⟨h1, h2⟩
  · rintro ⟨hj, ha, haj, hno⟩
    have h1 := hEn _ ha
    have h2 := hEn _ haj
    refine ⟨hj, ?_, ?_, fun y hy => hno y (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))⟩
    · rcases Finset.mem_insert.mp ha with h | h
      · exact Or.inl h
      rcases Finset.mem_insert.mp h with h | h
      · omega
      · exact Or.inr h
    · rcases Finset.mem_insert.mp haj with h | h
      · omega
      rcases Finset.mem_insert.mp h with h | h
      · exact Or.inl h
      · exact Or.inr h

open Classical in
/-- The marked starts of a coarsening are as many as the gaps of length `n - t`. -/
lemma card_isGap {n t : ℕ} (hn : 0 < n) {T : Finset ℕ} (hT : IsCutSet n T) (ht : t < n) :
    ((range (t + 1)).filter fun a => IsGap n T a (n - t)).card = (gaps n T).count (n - t) := by
  classical
  have hTn : ∀ y ∈ T, 0 < y ∧ y < n := fun y hy => Finset.mem_Ioo.mp (hT hy)
  have hEn : ∀ y ∈ insert 0 (insert n T), y ≤ n := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · omega
    rcases Finset.mem_insert.mp h with rfl | h
    · exact le_rfl
    · have := hTn y h; omega
  rw [count_gaps hn hT]
  unfold consecCount
  have hset : (range (t + 1)).filter (fun a => IsGap n T a (n - t)) =
      (insert 0 (insert n T)).filter (fun b => IsConsec (insert 0 (insert n T)) b (n - t)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, isGap_iff_isConsec hT]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h.2.1, h⟩
    · rintro ⟨-, h⟩
      have := hEn _ h.2.2.1
      exact ⟨by omega, h⟩
  rw [hset]

open Classical in
/-- Summed over the starts, one coarsening contributes `l + 1` marked coarsenings with exterior `M`
when its gaps are `M ⊔ {n - t}`, and none otherwise. -/
lemma sum_marked_T {n t : ℕ} (hn : 0 < n) {T : Finset ℕ} (hT : IsCutSet n T) (ht : t < n)
    (M : Multiset ℕ) :
    ∑ a ∈ range (t + 1), (if IsGap n T a (n - t) ∧ (gaps n T).erase (n - t) = M then 1 else 0) =
      if gaps n T = M + {n - t} then M.count (n - t) + 1 else 0 := by
  have herase : (M + {n - t}).erase (n - t) = M := by
    rw [add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
  by_cases he : (gaps n T).erase (n - t) = M
  · simp only [he, and_true]
    rw [← Finset.card_filter, card_isGap hn hT ht]
    by_cases hmem : n - t ∈ gaps n T
    · have hg : gaps n T = M + {n - t} := by
        rw [← he, add_comm, Multiset.singleton_add, Multiset.cons_erase hmem]
      simp only [hg, ↓reduceIte]
      simp [Multiset.count_add]
    · have hg : gaps n T ≠ M + {n - t} := fun h => hmem (h ▸ by simp)
      simp only [hg, ↓reduceIte]
      exact Multiset.count_eq_zero.mpr hmem
  · have hg : gaps n T ≠ M + {n - t} := fun h => he (h ▸ herase)
    simp [he, hg]

open Classical in
/-- `eq:marked`: summed over all starts, the marked coarsenings with exterior `M` number
`(l + 1) I_P(M ⊔ {n - t})`, `l` the multiplicity of `n - t` in `M`. -/
lemma markedPoly_sum_coeff {n : ℕ} {P : Finset ℕ} (hP : IsCutSet n P) {t : ℕ} (ht : t < n)
    (M : Multiset ℕ) :
    (∑ a ∈ range (t + 1), markedPoly n P t a).coeff M =
      (M.count (n - t) + 1) * mult n P (M + {n - t}) := by
  have hn : 0 < n := by omega
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have h1 : ∀ a ∈ range (t + 1), (markedPoly n P t a).coeff M =
      ∑ T ∈ P.powerset,
        (if IsGap n T a (n - t) ∧ (gaps n T).erase (n - t) = M then 1 else 0) := by
    intro a _
    rw [← markedCount_eq]
    unfold markedCount
    rw [Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ T ∈ P.powerset,
      ∑ a ∈ range (t + 1),
        (if IsGap n T a (n - t) ∧ (gaps n T).erase (n - t) = M then 1 else 0) =
      if gaps n T = M + {n - t} then M.count (n - t) + 1 else 0 :=
    fun T hT => sum_marked_T hn (fun x hx => hP (Finset.mem_powerset.mp hT hx)) ht M
  rw [Finset.sum_congr rfl h2]
  unfold mult
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  split_ifs <;> simp

/-- Equal coarsening polynomials give equal multiplicities at every multiset. -/
lemma mult_eq_of_G_eq {n : ℕ} (hn : 0 < n) {P Q : Finset ℕ} (hP : IsCutSet n P)
    (hQ : IsCutSet n Q) (hG : G n P = G n Q) (lam : Multiset ℕ) :
    mult n P lam = mult n Q lam := by
  by_cases hlam : ∀ x ∈ lam, 0 < x
  · have h1 := coeff_G hn hP lam hlam
    have h2 := coeff_G hn hQ lam hlam
    rw [hG] at h1
    exact_mod_cast h1.symm.trans h2
  · obtain ⟨x, hx, hx0⟩ : ∃ x ∈ lam, x = 0 := by simpa using hlam
    have hz : ∀ S, IsCutSet n S → mult n S lam = 0 := by
      intro S hS
      unfold mult
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro T hT hg
      have hT' : IsCutSet n T := fun y hy => hS (Finset.mem_powerset.mp hT hy)
      have := gaps_pos hn hT' x (hg ▸ hx)
      omega
    rw [hz P hP, hz Q hQ]

/-- `eq:marked` for ribbons with equal inventories: `C_P` over all starts is `C_Q` over all
starts. -/
lemma ctxPoly_univ_eq {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {t : ℕ} (ht : t < n) :
    ctxPoly n P t (range (t + 1)) = ctxPoly n Q t (range (t + 1)) := by
  have key : ∀ S, IsCutSet n S →
      ctxPoly n S t (range (t + 1)) = ∑ a ∈ range (t + 1), markedPoly n S t a := by
    intro S hS
    unfold ctxPoly
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [markedPoly_eq hS ht (by have := Finset.mem_range.mp ha; omega)]
  rw [key P hP, key Q hQ]
  apply AddMonoidAlgebra.ext
  ext M
  rw [markedPoly_sum_coeff hP ht M, markedPoly_sum_coeff hQ ht M,
    mult_eq_of_G_eq (by omega) hP hQ hG]

/-- Membership in the reflected cut set. -/
lemma mem_revCuts_iff {n : ℕ} {S : Finset ℕ} (hS : IsCutSet n S) {x : ℕ} (hx : x ≤ n) :
    x ∈ revCuts n S ↔ n - x ∈ S := by
  rw [revCuts_mem]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := Finset.mem_Ioo.mp (hS hy)
    rwa [show n - (n - y) = y by omega]
  · intro h
    exact ⟨n - x, h, by omega⟩

/-! ### Balance of the marked counts -/

lemma sum_markedCount_eq {n : ℕ} {P : Finset ℕ} (hP : IsCutSet n P) {t : ℕ} (ht : t < n)
    {K : Finset ℕ} (hK : K ⊆ range (t + 1)) (M : Multiset ℕ) :
    ∑ a ∈ K, markedCount n P t M a = (ctxPoly n P t K).coeff M := by
  unfold ctxPoly
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  have : a ≤ t := by
    have := hK ha
    simp only [mem_range] at this
    omega
  rw [markedCount_eq, markedPoly_eq hP ht this]

lemma sum_markedCount_sub {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q) {t : ℕ}
    (ht : t < n) {K : Finset ℕ} (hK : K ⊆ range (t + 1)) (M : Multiset ℕ) :
    ∑ a ∈ K, ((markedCount n P t M a : ℤ) - markedCount n Q t M a) =
      ((ctxPoly n P t K).coeff M : ℤ) - (ctxPoly n Q t K).coeff M := by
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ a ∈ K, (markedCount n P t M a : ℤ) = ((ctxPoly n P t K).coeff M : ℤ) := by
    rw [← sum_markedCount_eq hP ht hK]; push_cast; rfl
  have h2 : ∑ a ∈ K, (markedCount n Q t M a : ℤ) = ((ctxPoly n Q t K).coeff M : ℤ) := by
    rw [← sum_markedCount_eq hQ ht hK]; push_cast; rfl
  rw [h1, h2]

end SkewRibbonCuts
