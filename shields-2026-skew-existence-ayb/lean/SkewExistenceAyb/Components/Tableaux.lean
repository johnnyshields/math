/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import SkewGluing.Diagram

/-!
# Tableaux on a cell diagram and the descent-set expansion

Semistandard and standard fillings of a finite cell diagram, the content counts
`kostka D γ`, the exact descent-set counts `descentCount D S`, and the standardization
bijection behind the expansion of a skew Schur function in fundamental quasisymmetric functions
(`eq:descent-content`, `subsec:descent-probes`):
`kostka D γ = ∑_{S ⊆ cutSet γ} descentCount D S` for a skew diagram `D`.
Boolean inversion then shows that the content counts and the exact descent counts determine
each other (`thm:specht-descents`).

Rows increase downward (English notation).  Labels are `0, …, |D| - 1`; the index `i` of a
descent is the one of `thm:specht-descents`: the label `i` (zero based) lies in a lower row
than the label `i - 1`.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing

variable {D E : Diagram}

/-- A filling is *semistandard*: it weakly increases towards the southeast and increases
strictly down a column. -/
def IsSemistandard (D : Diagram) (T : D → ℕ) : Prop :=
  ∀ x y : D, x.1.1 ≤ y.1.1 → x.1.2 ≤ y.1.2 →
    T x ≤ T y ∧ (x.1.2 = y.1.2 → x.1.1 < y.1.1 → T x < T y)

instance (T : D → ℕ) : Decidable (IsSemistandard D T) := by
  unfold IsSemistandard
  infer_instance

/-- Semistandard fillings of `D` with the letters `0, …, m - 1`. -/
abbrev SSYT (D : Diagram) (m : ℕ) : Type :=
  {T : D → Fin m // IsSemistandard D fun x => (T x : ℕ)}

/-- The number of cells carrying the letter `i`. -/
def content {m : ℕ} (T : D → Fin m) (i : Fin m) : ℕ := #{x | T x = i}

/-- The number `K_{D,γ}` of semistandard tableaux of shape `D` and content `γ`. -/
noncomputable def kostka (D : Diagram) {m : ℕ} (γ : Fin m → ℕ) : ℕ :=
  Nat.card {T : SSYT D m // ∀ i, content T.1 i = γ i}

/-- Standard tableaux of shape `D`: injective semistandard fillings by `0, …, |D| - 1`. -/
abbrev SYT (D : Diagram) : Type :=
  {T : D → Fin D.card // (IsSemistandard D fun x => (T x : ℕ)) ∧ Function.Injective T}

/-- The descent set of a filling: the labels `i` lying in a lower row than `i - 1`. -/
def desSet (T : D → Fin D.card) : Finset ℕ :=
  {i ∈ Ico 1 D.card | ∃ x y : D, (T x : ℕ) + 1 = i ∧ (T y : ℕ) = i ∧ x.1.1 < y.1.1}

/-- The exact number `d_D(S)` of standard tableaux with descent set `S`. -/
noncomputable def descentCount (D : Diagram) (S : Finset ℕ) : ℕ :=
  Nat.card {T : SYT D // desSet T.1 = S}

theorem desSet_subset (T : D → Fin D.card) : desSet T ⊆ Ico 1 D.card := filter_subset _ _

theorem descentCount_eq_zero {S : Finset ℕ} (h : ¬ S ⊆ Ico 1 D.card) : descentCount D S = 0 := by
  have : IsEmpty {T : SYT D // desSet T.1 = S} :=
    ⟨fun T => h (T.2 ▸ desSet_subset T.1.1)⟩
  exact Nat.card_of_isEmpty

/-! ### Blocks of a weak composition -/

section Blocks

variable {m : ℕ} (γ : Fin m → ℕ)

/-- The `k`-th partial sum of `γ`. -/
def psum (k : ℕ) : ℕ := ∑ j ∈ univ.filter (fun j : Fin m => (j : ℕ) < k), γ j

/-- The proper partial sums of `γ`. -/
def cutSet : Finset ℕ := {c ∈ (range (m + 1)).image (psum γ) | 0 < c ∧ c < ∑ j, γ j}

theorem psum_zero : psum γ 0 = 0 := by simp [psum]

theorem psum_mono : Monotone (psum γ) := by
  intro a b h
  refine sum_le_sum_of_subset fun j hj => ?_
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  omega

theorem psum_top : psum γ m = ∑ j, γ j := by
  unfold psum
  rw [filter_true_of_mem fun j _ => j.2]

theorem psum_succ (i : Fin m) : psum γ (i + 1) = psum γ i + γ i := by
  unfold psum
  have h : univ.filter (fun j : Fin m => (j : ℕ) < i + 1)
      = insert i (univ.filter (fun j : Fin m => (j : ℕ) < i)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [h, sum_insert (by simp), add_comm]

/-- The block containing the label `l`. -/
def blk (l : ℕ) : ℕ := #{k : Fin m | psum γ (k + 1) ≤ l}

theorem blk_mono : Monotone (blk γ) := by
  intro a b h
  refine card_le_card fun j hj => ?_
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  omega

theorem blk_eq_iff {l : ℕ} (i : Fin m) : blk γ l = i ↔ psum γ i ≤ l ∧ l < psum γ (i + 1) := by
  have key : ∀ i : Fin m, psum γ i ≤ l → l < psum γ (i + 1) → blk γ l = i := by
    intro i h1 h2
    have : ({k : Fin m | psum γ (k + 1) ≤ l} : Finset _) = Iio i := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_Iio]
      constructor
      · intro hk
        by_contra hc
        have hik : (i : ℕ) ≤ k := not_lt.1 hc
        have := psum_mono γ (show (i : ℕ) + 1 ≤ k + 1 by omega)
        omega
      · intro hk
        have hk' : (k : ℕ) < i := hk
        have := psum_mono γ (show (k : ℕ) + 1 ≤ i by omega)
        omega
    rw [blk, this, Fin.card_Iio]
  constructor
  · intro h
    have hl : l < psum γ m := by
      by_contra hc
      have : ({k : Fin m | psum γ (k + 1) ≤ l} : Finset _) = univ := by
        refine filter_true_of_mem fun k _ => ?_
        have := psum_mono γ (show (k : ℕ) + 1 ≤ m by omega)
        omega
      rw [blk, this, card_univ, Fintype.card_fin] at h
      omega
    have ex : ∃ k, l < psum γ k := ⟨m, hl⟩
    have h0 : Nat.find ex ≠ 0 := by
      intro h0
      have := Nat.find_spec ex
      rw [h0, psum_zero] at this
      omega
    have hle : Nat.find ex ≤ m := Nat.find_le hl
    set j : Fin m := ⟨Nat.find ex - 1, by omega⟩ with hj
    have h1 : psum γ j ≤ l := not_lt.1 (Nat.find_min ex (show Nat.find ex - 1 < _ by omega))
    have h2 : l < psum γ (j + 1) := by
      have : (j : ℕ) + 1 = Nat.find ex := by simp [hj]; omega
      rw [this]
      exact Nat.find_spec ex
    have : j = i := Fin.ext (by rw [← key j h1 h2, h])
    rw [this] at h1 h2
    exact ⟨h1, h2⟩
  · exact fun h => key i h.1 h.2

theorem blk_lt {l : ℕ} (hl : l < ∑ j, γ j) : blk γ l < m := by
  refine lt_of_le_of_ne ((card_le_univ _).trans_eq (Fintype.card_fin m)) fun h => ?_
  have : ({k : Fin m | psum γ (k + 1) ≤ l} : Finset _) = univ :=
    eq_univ_of_card _ (by rw [Fintype.card_fin]; exact h)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp at hl
  · have hlast : (⟨m - 1, by omega⟩ : Fin m) ∈ ({k : Fin m | psum γ (k + 1) ≤ l} : Finset _) := by
      rw [this]; exact mem_univ _
    have h2 : psum γ (m - 1 + 1) ≤ l := (mem_filter.1 hlast).2
    rw [show m - 1 + 1 = m by omega, psum_top] at h2
    omega

/-- Two consecutive labels in different blocks are separated by a proper partial sum. -/
theorem mem_cutSet_of_blk_ne {i : ℕ} (h0 : 0 < i) (hi : i < ∑ j, γ j)
    (h : blk γ (i - 1) ≠ blk γ i) : i ∈ cutSet γ := by
  have hlt : blk γ (i - 1) < m := blk_lt γ (by omega)
  set b : Fin m := ⟨blk γ (i - 1), hlt⟩ with hb
  have hbv : (b : ℕ) = blk γ (i - 1) := rfl
  obtain ⟨h1, h2⟩ := (blk_eq_iff γ b).1 hbv.symm
  have h3 : ¬ i < psum γ (b + 1) := fun hc =>
    h (by rw [(blk_eq_iff γ b).2 ⟨by omega, hc⟩, hbv])
  have h4 : psum γ (b + 1) = i := by omega
  refine mem_filter.2 ⟨mem_image.2 ⟨b + 1, mem_range.2 (by omega), h4⟩, h0, hi⟩

theorem blk_ne_of_mem_cutSet {i : ℕ} (hi : i ∈ cutSet γ) : blk γ (i - 1) ≠ blk γ i := by
  obtain ⟨hmem, h0, hlt⟩ := mem_filter.1 hi
  obtain ⟨k, -, hk⟩ := mem_image.1 hmem
  intro h
  have hb : blk γ i < m := blk_lt γ hlt
  obtain ⟨h1, h2⟩ := (blk_eq_iff γ ⟨_, hb⟩).1 rfl
  obtain ⟨h3, h4⟩ := (blk_eq_iff γ (l := i - 1) ⟨_, hb⟩).1 h
  simp only at h1 h2 h3 h4
  rcases le_or_gt k (blk γ i) with hc | hc
  · have := psum_mono γ hc
    omega
  · have := psum_mono γ (Nat.succ_le_of_lt hc)
    simp only [Nat.succ_eq_add_one] at this
    omega

end Blocks

/-! ### Ranking cells by an injective key -/

section Rank

variable {α β : Type*} [Fintype α] [LinearOrder β] (key : α → β)

/-- The number of elements with a smaller key. -/
def rank (x : α) : ℕ := #{y | key y < key x}

theorem rank_lt_card (x : α) : rank key x < Fintype.card α :=
  card_lt_card ((ssubset_iff_of_subset (subset_univ _)).2 ⟨x, mem_univ _, by simp⟩)

theorem rank_lt_rank {x y : α} (h : key x < key y) : rank key x < rank key y := by
  refine card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, by simpa using h, by simp⟩)
  simp only [mem_filter, mem_univ, true_and] at hz ⊢
  exact hz.trans h

theorem rank_injective (hk : Function.Injective key) : Function.Injective (rank key) := by
  intro x y h
  rcases lt_trichotomy (key x) (key y) with hc | hc | hc
  · exact absurd h (rank_lt_rank key hc).ne
  · exact hk hc
  · exact absurd h (rank_lt_rank key hc).ne'

/-- An injective labelling by `Fin (card α)` compatible with the key is the rank. -/
theorem rank_eq_of_lt_imp {n : ℕ} (hn : Fintype.card α = n) (T : α → Fin n)
    (hT : Function.Injective T) (h : ∀ x y, T x < T y → key x < key y) (x : α) :
    rank key x = (T x : ℕ) := by
  have hbij : Function.Bijective T :=
    (Fintype.bijective_iff_injective_and_card T).2 ⟨hT, by rw [hn, Fintype.card_fin]⟩
  have : ({y | key y < key x} : Finset α).image T = Iio (T x) := by
    ext l
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Iio]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases lt_trichotomy (T y) (T x) with hc | hc | hc
      · exact hc
      · rw [hT hc] at hy
        exact absurd hy (lt_irrefl _)
      · exact absurd (h _ _ hc) (not_lt.2 hy.le)
    · intro hl
      obtain ⟨y, rfl⟩ := hbij.2 l
      exact ⟨y, h _ _ hl, rfl⟩
  rw [rank, ← card_image_of_injective _ hT, this, Fin.card_Iio]

end Rank

/-! ### Standardization -/

section Standardization

variable {m : ℕ} {γ : Fin m → ℕ}

theorem SYT.lt_of_le {T : D → Fin D.card}
    (hT : IsSemistandard D fun x => (T x : ℕ)) (hinj : Function.Injective T) {x y : D}
    (h1 : x.1.1 ≤ y.1.1) (h2 : x.1.2 ≤ y.1.2) (hne : x ≠ y) : T x < T y :=
  lt_of_le_of_ne (hT x y h1 h2).1 fun h => hne (hinj h)

/-- A label occupies each value once. -/
theorem card_filter_label {T : D → Fin D.card} (hinj : Function.Injective T) (p : ℕ → Prop)
    [DecidablePred p] : #{x : D | p (T x)} = #{l ∈ range D.card | p l} := by
  have hbij : Function.Bijective T :=
    (Fintype.bijective_iff_injective_and_card T).2 ⟨hinj, by rw [Fintype.card_coe, Fintype.card_fin]⟩
  refine card_bij (fun x _ => (T x : ℕ)) (fun x hx => ?_)
    (fun x _ y _ h => hinj (Fin.ext h)) fun l hl => ?_
  · simp only [mem_filter, mem_univ, true_and, mem_range] at hx ⊢
    exact ⟨(T x).2, hx⟩
  · simp only [mem_filter, mem_range] at hl
    obtain ⟨x, hx⟩ := hbij.2 ⟨l, hl.1⟩
    exact ⟨x, by simpa [hx] using hl.2, by simp [hx]⟩

/-- Merging the blocks of a standard tableau whose descents are cuts gives a semistandard
filling. -/
theorem merge_semistandard (hsum : ∑ j, γ j = D.card) (T : SYT D)
    (hdes : desSet T.1 ⊆ cutSet γ) :
    (IsSemistandard D fun x => blk γ (T.1 x)) ∧
      ∀ x y : D, T.1 x < T.1 y → blk γ (T.1 x) = blk γ (T.1 y) → x.1.2 < y.1.2 := by
  obtain ⟨T, hT, hinj⟩ := T
  have hbij : Function.Bijective T :=
    (Fintype.bijective_iff_injective_and_card T).2 ⟨hinj, by rw [Fintype.card_coe, Fintype.card_fin]⟩
  -- inside one block, rows weakly decrease and columns increase along the labels
  have chain : ∀ (k : ℕ) (x y : D), (T y : ℕ) = (T x : ℕ) + k + 1 →
      blk γ (T x) = blk γ (T y) → y.1.1 ≤ x.1.1 ∧ x.1.2 < y.1.2 := by
    have step : ∀ x y : D, (T y : ℕ) = (T x : ℕ) + 1 → blk γ (T x) = blk γ (T y) →
        y.1.1 ≤ x.1.1 ∧ x.1.2 < y.1.2 := by
      intro x y hxy hb
      have hrow : y.1.1 ≤ x.1.1 := by
        by_contra hc
        have hmem : (T y : ℕ) ∈ desSet T :=
          mem_filter.2 ⟨mem_Ico.2 ⟨by omega, (T y).2⟩, x, y, hxy.symm, rfl, not_le.1 hc⟩
        refine blk_ne_of_mem_cutSet γ (hdes hmem) ?_
        rw [show (T y : ℕ) - 1 = (T x : ℕ) by omega]
        exact hb
      refine ⟨hrow, ?_⟩
      by_contra hc
      have hne : y ≠ x := by rintro rfl; omega
      have := Fin.lt_def.1 (SYT.lt_of_le hT hinj hrow (not_lt.1 hc) hne)
      omega
    intro k
    induction k with
    | zero => exact fun x y h => step x y (by omega)
    | succ k ih =>
      intro x y hxy hb
      obtain ⟨z, hz⟩ := hbij.2 ⟨(T x : ℕ) + k + 1, by have := (T y).2; omega⟩
      have hzv : (T z : ℕ) = (T x : ℕ) + k + 1 := by rw [hz]
      have h1 : blk γ (T x) ≤ blk γ (T z) := blk_mono γ (by omega)
      have h2 : blk γ (T z) ≤ blk γ (T y) := blk_mono γ (by omega)
      obtain ⟨a1, a2⟩ := ih x z hzv (by omega)
      obtain ⟨b1, b2⟩ := step z y (by omega) (by omega)
      exact ⟨b1.trans a1, a2.trans b2⟩
  have inBlock : ∀ x y : D, T x < T y → blk γ (T x) = blk γ (T y) →
      y.1.1 ≤ x.1.1 ∧ x.1.2 < y.1.2 := by
    intro x y hlt hb
    have := Fin.lt_def.1 hlt
    exact chain ((T y : ℕ) - (T x : ℕ) - 1) x y (by omega) hb
  refine ⟨fun x y h1 h2 => ?_, fun x y hlt hb => (inBlock x y hlt hb).2⟩
  refine ⟨blk_mono γ (hT x y h1 h2).1, fun hcol hrow => ?_⟩
  have hne : x ≠ y := by rintro rfl; omega
  have hlt := SYT.lt_of_le hT hinj h1 h2 hne
  refine lt_of_le_of_ne (blk_mono γ (Fin.lt_def.1 hlt).le) fun hb => ?_
  have := (inBlock x y hlt hb).2
  omega

/-- The key ordering the cells of a filling: by letter, then by column. -/
def stdKey (U : D → Fin m) (x : D) : ℕ ×ₗ ℤ := toLex ((U x : ℕ), x.1.2)

theorem stdKey_injective {U : D → Fin m} (hU : IsSemistandard D fun x => (U x : ℕ)) :
    Function.Injective (stdKey U) := by
  intro x y h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (toLex.injective h)
  simp only at h1 h2
  have h3 : x.1.1 = y.1.1 := by
    rcases lt_trichotomy x.1.1 y.1.1 with hc | hc | hc
    · have := (hU x y hc.le h2.le).2 h2 hc
      simp only at this
      omega
    · exact hc
    · have := (hU y x hc.le h2.ge).2 h2.symm hc
      simp only at this
      omega
  exact Subtype.ext (Prod.ext h3 h2)

/-- The standardization of a semistandard filling. -/
def standardize (U : D → Fin m) (x : D) : Fin D.card :=
  ⟨rank (stdKey U) x, (rank_lt_card _ x).trans_eq (Fintype.card_coe D)⟩

theorem blk_standardize (U : SSYT D m) (hU : ∀ i, content U.1 i = γ i) (x : D) :
    blk γ (standardize U.1 x) = U.1 x := by
  have hcount : ∀ k : ℕ, #{y : D | (U.1 y : ℕ) < k} = psum γ k := by
    intro k
    rw [psum, ← sum_congr rfl fun j _ => hU j]
    rw [card_eq_sum_card_fiberwise (f := U.1) (t := univ.filter (fun j : Fin m => (j : ℕ) < k))
      (by intro y hy; simpa using hy)]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_filter, mem_univ, true_and] at hj
    unfold content
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hj
  rw [blk_eq_iff γ (U.1 x)]
  change psum γ _ ≤ rank (stdKey U.1) x ∧ rank (stdKey U.1) x < psum γ _
  rw [← hcount, ← hcount]
  constructor
  · refine card_le_card fun y hy => ?_
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact Prod.Lex.toLex_lt_toLex.2 (.inl hy)
  · refine card_lt_card ((ssubset_iff_of_subset fun y hy => ?_).2 ⟨x, by simp, by simp⟩)
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rcases Prod.Lex.toLex_lt_toLex.1 hy with h | h
    · simp only at h
      omega
    · simp only at h
      omega

theorem standardize_semistandard (hD : IsSkew D) (U : SSYT D m) :
    (IsSemistandard D fun x => (standardize U.1 x : ℕ)) ∧
      Function.Injective (standardize U.1) := by
  have hinj : Function.Injective (standardize U.1) := fun x y h =>
    rank_injective _ (stdKey_injective U.2) (by simpa [standardize, Fin.ext_iff] using h)
  refine ⟨fun x y h1 h2 => ?_, hinj⟩
  have hlt : x ≠ y → rank (stdKey U.1) x < rank (stdKey U.1) y := by
    intro hne
    refine rank_lt_rank _ (Prod.Lex.toLex_lt_toLex.2 ?_)
    obtain ⟨hle, hcol⟩ := U.2 x y h1 h2
    rcases hle.lt_or_eq with h | h
    · exact .inl h
    refine .inr ⟨h, lt_of_le_of_ne h2 fun hc => ?_⟩
    have hrow : x.1.1 < y.1.1 := lt_of_le_of_ne h1 fun hr => hne (Subtype.ext (Prod.ext hr hc))
    exact (hcol hc hrow).ne h
  refine ⟨?_, fun _ hr => hlt fun h => by subst h; exact lt_irrefl _ hr⟩
  by_cases h : x = y
  · rw [h]
  · exact (hlt h).le

theorem desSet_standardize (hD : IsSkew D) (hsum : ∑ j, γ j = D.card) (U : SSYT D m)
    (hU : ∀ i, content U.1 i = γ i) : desSet (standardize U.1) ⊆ cutSet γ := by
  intro i hi
  obtain ⟨hIco, x, y, hx, hy, hrow⟩ := mem_filter.1 hi
  obtain ⟨h1, h2⟩ := mem_Ico.1 hIco
  refine mem_cutSet_of_blk_ne γ (by omega) (by omega) fun hb => ?_
  have hUx : (U.1 x : ℕ) = blk γ (i - 1) := by
    rw [← blk_standardize U hU x, show (standardize U.1 x : ℕ) = i - 1 by omega]
  have hUy : (U.1 y : ℕ) = blk γ i := by rw [← blk_standardize U hU y, hy]
  have hv : (U.1 x : ℕ) = U.1 y := by omega
  have hkey : stdKey U.1 x < stdKey U.1 y := by
    rcases lt_trichotomy (stdKey U.1 x) (stdKey U.1 y) with h | h | h
    · exact h
    · have := stdKey_injective U.2 h
      subst this
      omega
    · have : rank (stdKey U.1) y < rank (stdKey U.1) x := rank_lt_rank _ h
      have e1 : rank (stdKey U.1) x + 1 = i := hx
      have e2 : rank (stdKey U.1) y = i := hy
      omega
  have hcol : x.1.2 < y.1.2 := by
    rcases Prod.Lex.toLex_lt_toLex.1 hkey with h | h
    · simp only at h
      omega
    · exact h.2
  have hz : (x.1.1, y.1.2) ∈ D :=
    hD x.1 x.2 y.1 y.2 hrow.le hcol.le x.1.1 (mem_Icc.2 ⟨le_rfl, hrow.le⟩) y.1.2
      (mem_Icc.2 ⟨hcol.le, le_rfl⟩)
  have a := (U.2 x ⟨_, hz⟩ le_rfl hcol.le).1
  have b := (U.2 ⟨_, hz⟩ y hrow.le le_rfl).2 rfl hrow
  simp only at a b
  omega

/-- **Standardization**: semistandard fillings of content `γ` are the standard fillings whose
descents are proper partial sums of `γ`. -/
def standardizationEquiv (hD : IsSkew D) (hsum : ∑ j, γ j = D.card) :
    {T : SSYT D m // ∀ i, content T.1 i = γ i} ≃ {T : SYT D // desSet T.1 ⊆ cutSet γ} where
  toFun U := ⟨⟨standardize U.1.1, standardize_semistandard hD U.1⟩,
    desSet_standardize hD hsum U.1 U.2⟩
  invFun T :=
    have hlt : ∀ x : D, blk γ (T.1.1 x) < m := fun x => blk_lt γ ((T.1.1 x).2.trans_eq hsum.symm)
    ⟨⟨fun x => ⟨blk γ (T.1.1 x), hlt x⟩, (merge_semistandard hsum T.1 T.2).1⟩, fun i => by
      unfold content
      simp only [Fin.ext_iff]
      rw [card_filter_label T.1.2.2 (fun l => blk γ l = i)]
      have : ({l ∈ range D.card | blk γ l = i} : Finset ℕ) = Ico (psum γ i) (psum γ (i + 1)) := by
        ext l
        rw [mem_filter, mem_range, mem_Ico, blk_eq_iff γ i, and_iff_right_iff_imp]
        intro h
        have := psum_mono γ (show (i : ℕ) + 1 ≤ m by omega)
        rw [psum_top] at this
        omega
      rw [this, Nat.card_Ico, psum_succ]
      omega⟩
  left_inv U := by
    refine Subtype.ext (Subtype.ext (funext fun x => Fin.ext ?_))
    exact blk_standardize U.1 U.2 x
  right_inv T := by
    refine Subtype.ext (Subtype.ext (funext fun x => Fin.ext ?_))
    have hmerge := merge_semistandard hsum T.1 T.2
    refine rank_eq_of_lt_imp _ (Fintype.card_coe D) T.1.1 T.1.2.2 (fun a b hab => ?_) x
    refine Prod.Lex.toLex_lt_toLex.2 ?_
    rcases (blk_mono γ (Fin.lt_def.1 hab).le).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h, hmerge.2 a b hab h⟩

/-- **The fundamental expansion**, `eq:descent-content`:
`K_{D,γ} = ∑_{S ⊆ B(γ)} d_D(S)`. -/
theorem kostka_eq_sum_descentCount (hD : IsSkew D) (hsum : ∑ j, γ j = D.card) :
    kostka D γ = ∑ S ∈ (cutSet γ).powerset, descentCount D S := by
  classical
  rw [kostka, Nat.card_congr (standardizationEquiv hD hsum), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := fun T : SYT D => desSet T.1) (t := (cutSet γ).powerset)
    (by intro T hT; simpa using hT)]
  refine sum_congr rfl fun S hS => ?_
  rw [mem_powerset] at hS
  rw [descentCount, Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter]
  congr 1
  ext T
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  exact hS

end Standardization

/-- The content counts vanish unless the content has total `|D|`. -/
theorem kostka_eq_zero {m : ℕ} {γ : Fin m → ℕ} (h : ∑ j, γ j ≠ D.card) : kostka D γ = 0 := by
  have : IsEmpty {T : SSYT D m // ∀ i, content T.1 i = γ i} := by
    refine ⟨fun T => h ?_⟩
    rw [← Fintype.card_coe D, ← card_univ,
      card_eq_sum_card_fiberwise (f := T.1.1) (t := univ) (by simp)]
    exact sum_congr rfl fun j _ => (T.2 j).symm
  exact Nat.card_of_isEmpty

/-! ### Boolean inversion -/

/-- Every set of proper cuts of `n` is the cut set of a composition of `n`. -/
theorem exists_composition {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Ico 1 n) :
    ∃ (m : ℕ) (γ : Fin m → ℕ), ∑ j, γ j = n ∧ cutSet γ = S := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Fin.elim0, by simp, ?_⟩
    rw [subset_empty.1 (by simpa using hS : S ⊆ ∅)]
    exact eq_empty_of_forall_notMem fun c hc => by simp [cutSet] at hc
  set A : Finset ℕ := insert 0 (insert n S) with hA
  have h0 : 0 ∈ A := mem_insert_self _ _
  have hnA : n ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hAle : ∀ a ∈ A, a ≤ n := by
    intro a ha
    rcases mem_insert.1 ha with rfl | ha
    · omega
    rcases mem_insert.1 ha with rfl | ha
    · exact le_rfl
    · exact (mem_Ico.1 (hS ha)).2.le
  have hApos : 0 < A.card := card_pos.2 ⟨0, h0⟩
  set m := A.card - 1 with hm
  have hcard : A.card = m + 1 := by omega
  set e := A.orderEmbOfFin hcard with he
  set p : ℕ → ℕ := fun k => if h : k < m + 1 then e ⟨k, h⟩ else n with hp
  have hrange : Set.range e = A := range_orderEmbOfFin A hcard
  have hp0 : p 0 = 0 := by
    have : e 0 = A.min' ⟨0, h0⟩ := orderEmbOfFin_zero hcard (by omega)
    simp only [hp, dite_eq_left (Nat.succ_pos m)]
    change e 0 = 0
    rw [this]
    exact Nat.le_zero.1 (min'_le _ _ h0)
  have hpm : p m = n := by
    have : e (Fin.last m) = A.max' ⟨0, h0⟩ := orderEmbOfFin_last hcard (by omega)
    simp only [hp, dite_eq_left (Nat.lt_succ_self m)]
    change e (Fin.last m) = n
    rw [this]
    exact le_antisymm (hAle _ (max'_mem _ _)) (le_max' _ _ hnA)
  have hmono : ∀ k < m, p k ≤ p (k + 1) := by
    intro k hk
    simp only [hp, dite_eq_left (show k < m + 1 by omega), dite_eq_left (show k + 1 < m + 1 by omega)]
    exact e.monotone (Fin.mk_le_mk.2 (by omega))
  set γ : Fin m → ℕ := fun j => p (j + 1) - p j with hγ
  have hpsum : ∀ k ≤ m, psum γ k = p k := by
    intro k
    induction k with
    | zero => intro _; rw [psum_zero, hp0]
    | succ k ih =>
      intro hk
      have := psum_succ γ ⟨k, by omega⟩
      simp only at this
      rw [this, ih (by omega)]
      have := hmono k (by omega)
      simp only [hγ]
      omega
  have hsum : ∑ j, γ j = n := by rw [← psum_top, hpsum m le_rfl, hpm]
  refine ⟨m, γ, hsum, ?_⟩
  ext c
  simp only [cutSet, mem_filter, mem_image, mem_range, hsum]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hpos, hlt⟩
    rw [hpsum k (by omega)] at hpos hlt ⊢
    have : p k ∈ A := by
      simp only [hp, dite_eq_left hk]
      exact orderEmbOfFin_mem _ _ _
    rcases mem_insert.1 this with h | h
    · omega
    rcases mem_insert.1 h with h | h
    · omega
    · exact h
  · intro hc
    have hcA : c ∈ (A : Set ℕ) := mem_insert_of_mem (mem_insert_of_mem hc)
    rw [← hrange] at hcA
    obtain ⟨k, hk⟩ := hcA
    refine ⟨⟨k, k.2, ?_⟩, mem_Ico.1 (hS hc) |>.imp (by omega) id⟩
    rw [hpsum k (by omega)]
    simp only [hp, dite_eq_left k.2]
    exact hk

/-- **Content counts and exact descent counts determine each other** (`thm:specht-descents`,
the descent assertion at the level of tableaux): two skew diagrams of the same area have the
same numbers of semistandard tableaux of every content if and only if they have the same exact
descent-set counts. -/
theorem kostka_eq_iff_descentCount_eq (hD : IsSkew D) (hE : IsSkew E) (hcard : D.card = E.card) :
    (∀ (m : ℕ) (γ : Fin m → ℕ), kostka D γ = kostka E γ) ↔
      ∀ S, descentCount D S = descentCount E S := by
  constructor
  · intro h S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hS : S ⊆ Ico 1 D.card
      · obtain ⟨m, γ, hsum, hcut⟩ := exists_composition hS
        have hk := h m γ
        rw [kostka_eq_sum_descentCount hD hsum, kostka_eq_sum_descentCount hE (hcard ▸ hsum),
          hcut] at hk
        have hsplit : ∀ f : Finset ℕ → ℕ, ∑ T ∈ S.powerset, f T = f S + ∑ T ∈ S.ssubsets, f T := by
          intro f
          rw [ssubsets, add_sum_erase _ _ (mem_powerset_self S)]
        rw [hsplit, hsplit, sum_congr rfl fun T hT => ih T (mem_ssubsets.1 hT)] at hk
        exact Nat.add_right_cancel hk
      · rw [descentCount_eq_zero hS, descentCount_eq_zero (hcard ▸ hS)]
  · intro h m γ
    by_cases hsum : ∑ j, γ j = D.card
    · rw [kostka_eq_sum_descentCount hD hsum, kostka_eq_sum_descentCount hE (hcard ▸ hsum)]
      exact sum_congr rfl fun S _ => h S
    · rw [kostka_eq_zero hsum, kostka_eq_zero (hcard ▸ hsum)]

end SkewExistenceAyb.Components
