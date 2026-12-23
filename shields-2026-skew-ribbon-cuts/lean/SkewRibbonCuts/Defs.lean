/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCoarsenings.Defs

/-!
# Gaps, marked coarsenings, families of start classes, births

Formalizes `shields-2026-skew-ribbon-cuts.tex`, sections `subsec:results` and `subsec:graphs`
(`eq:clip`, the balanced condition, the graphs `H_t` and the set of births, the greatest common
inner weight `D(P,Q)`).

A ribbon of weight `n` is its cut set `P ⊆ {1, …, n-1}` (`SkewRibbonCoarsenings.IsCutSet`).  A
coarsening is the subset `T ⊆ P` of retained cuts; its gaps are the blocks between successive
elements of `T ∪ {0, n}`.  A gap occurrence is determined by its start `a` and length `j`
(`IsGap`), so a coarsening with a marked occurrence of length `n - t` and start `a` is a subset
`T ⊆ P` with `IsGap n T a (n - t)`.  The exterior is the multiset of the other lengths.

A family of partitions of the possible starts is `R : ℕ → ℕ → ℕ → Prop`, with `R t` an equivalence
relation on `{0, …, t}`; only the values at `a, b ≤ t` are meaningful.  The finest coherent
balanced family of the paper is `finest P Q`, the components of the graphs `H_t`, whose edge
distances are the births (`births`).

The statements about these definitions live in `SkewRibbonCuts.Positions`.  Sorry-free.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-! ### Marked coarsenings -/

/-- The coarsening `T` of weight `n` has a gap of length `j` starting at `a`: `a` is `0` or a
retained cut, `a + j` is `n` or a retained cut, and no retained cut lies strictly between. -/
def IsGap (n : ℕ) (T : Finset ℕ) (a j : ℕ) : Prop :=
  0 < j ∧ (a = 0 ∨ a ∈ T) ∧ (a + j = n ∨ a + j ∈ T) ∧ ∀ y ∈ T, ¬ (a < y ∧ y < a + j)

open Classical in
/-- The number of coarsenings of the ribbon with cut set `P` and weight `n` with a marked gap of
length `n - t` starting at `a`, whose other gaps form the multiset `M` (the exterior). -/
noncomputable def markedCount (n : ℕ) (P : Finset ℕ) (t : ℕ) (M : Multiset ℕ) (a : ℕ) : ℕ :=
  (P.powerset.filter fun T => IsGap n T a (n - t) ∧ (gaps n T).erase (n - t) = M).card

/-! ### Families of partitions of the starts -/

/-- A family of relations `R t a b` on the possible starts `0 ≤ a, b ≤ t` of a gap of length
`n - t`. -/
abbrev Fam : Type := ℕ → ℕ → ℕ → Prop

/-- Each `R t`, `t ≤ T`, is an equivalence relation on `{0, …, t}`. -/
def IsPartitionThrough (R : Fam) (T : ℕ) : Prop :=
  ∀ t ≤ T, (∀ a ≤ t, R t a a) ∧ (∀ a ≤ t, ∀ b ≤ t, R t a b → R t b a) ∧
    ∀ a ≤ t, ∀ b ≤ t, ∀ c ≤ t, R t a b → R t b c → R t a c

/-- `eq:clip`: the partitions are coherent for `t ≤ T`. -/
def CoherentThrough (R : Fam) (T : ℕ) : Prop :=
  ∀ t ≤ T, ∀ t' ≤ T, t ≤ t' → ∀ a ≤ t, ∀ b ≤ t, R t a b → ∀ h ≤ t' - t, R t' (a + h) (b + h)

/-- The number of marked coarsenings with exterior `M` whose marked start lies in the class of `a`
at `t`. -/
noncomputable def classCount (n : ℕ) (P : Finset ℕ) (R : Fam) (t : ℕ) (M : Multiset ℕ)
    (a : ℕ) : ℕ := by
  classical
  exact ∑ b ∈ (range (t + 1)).filter (R t a), markedCount n P t M b

/-- The partitions are balanced for `P, Q` through `T`: for every `t ≤ T`, every exterior and every
class of starts, the two ribbons have the same number of marked coarsenings. -/
def BalancedThrough (n : ℕ) (P Q : Finset ℕ) (R : Fam) (T : ℕ) : Prop :=
  ∀ t ≤ T, ∀ (M : Multiset ℕ) (a : ℕ), a ≤ t → classCount n P R t M a = classCount n Q R t M a

/-- `R` refines `R'` through `T`. -/
def FinerThrough (R R' : Fam) (T : ℕ) : Prop :=
  ∀ t ≤ T, ∀ a ≤ t, ∀ b ≤ t, R t a b → R' t a b

/-! ### The graphs `H_t` and the births -/

/-- Adjacency in the graph on `{0, …, t}` whose edges join the points at a distance in `A`. -/
def Adj (A : Finset ℕ) (t : ℕ) (a b : ℕ) : Prop :=
  a ≤ t ∧ b ≤ t ∧ ∃ d ∈ A, a + d = b ∨ b + d = a

/-- Connectedness in the graph on `{0, …, t}` with edge distances `A`. -/
def Reach (A : Finset ℕ) (t : ℕ) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (Adj A t)

open Classical in
/-- The set `𝒜(P, Q) ∩ [1, t]` of births.  The length `t + 1` is a birth if `0` and `t + 1` lie in
different components of `H_{t+1}^-` (the graph on `{0, …, t+1}` with the earlier births as edge
distances) and either the words differ at `t + 1` (case (a)) or `P_{t+1-s} ≠ P_{t+1}` for an
earlier birth `s` (case (b), where the words agree at `t + 1`). -/
noncomputable def births (P Q : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | t + 1 =>
    if ¬ Reach (births P Q t) (t + 1) 0 (t + 1) ∧
        ((t + 1 ∈ P ↔ t + 1 ∉ Q) ∨ ∃ s ∈ births P Q t, (t + 1 - s ∈ P ↔ t + 1 ∉ P))
    then insert (t + 1) (births P Q t) else births P Q t

/-- The finest coherent balanced family: the components of `H_t`, the graph on `{0, …, t}` whose
edge distances are the births up to `t`. -/
def finest (P Q : Finset ℕ) : Fam := fun t a b => Reach (births P Q t) t a b

/-! ### Common inner factors -/

/-- `e` is the weight of a common inner factor of the ribbons `P, Q` of weight `n`: both are
composition products `A ∘ E`, `A' ∘ E` with the same inner word `E` of weight `e`. -/
def CommonInner (n : ℕ) (P Q : Finset ℕ) (e : ℕ) : Prop :=
  0 < e ∧ e ∣ n ∧ ∃ A A' E : Finset ℕ, IsCutSet (n / e) A ∧ IsCutSet (n / e) A' ∧ IsCutSet e E ∧
    P = compCuts (n / e) A e E ∧ Q = compCuts (n / e) A' e E

open Classical in
/-- `D(P, Q)`: the greatest weight of a common inner factor. -/
noncomputable def commonInnerWeight (n : ℕ) (P Q : Finset ℕ) : ℕ :=
  ((Nat.divisors n).filter (CommonInner n P Q)).sup id

/-- The hypotheses of `thm:positions`: ribbons `P, Q` of weight `n` with equal Schur functions
(equal inventories). -/
structure PositionHyp (n : ℕ) (P Q : Finset ℕ) : Prop where
  pos : 0 < n
  hP : IsCutSet n P
  hQ : IsCutSet n Q
  hG : G n P = G n Q

/-- The bit of the word `F` at `i`, as an integer. -/
def bit (F : Finset ℕ) (i : ℕ) : ℤ := if i ∈ F then 1 else 0

lemma bit_cases (F : Finset ℕ) (i : ℕ) : bit F i = 0 ∨ bit F i = 1 := by
  unfold bit; split_ifs <;> simp

lemma bit_eq_iff (F G' : Finset ℕ) (i : ℕ) : bit F i = bit G' i ↔ (i ∈ F ↔ i ∈ G') := by
  unfold bit
  by_cases h1 : i ∈ F <;> by_cases h2 : i ∈ G' <;> simp [h1, h2]

lemma bit_congr (F : Finset ℕ) {a b : ℕ} (h : a ∈ F ↔ b ∈ F) : bit F a = bit F b := by
  unfold bit
  by_cases ha : a ∈ F
  · simp [ha, h.1 ha]
  · have : b ∉ F := fun hb => ha (h.2 hb)
    simp [ha, this]

lemma iff_of_bit_eq (F : Finset ℕ) {a b : ℕ} (h : bit F a = bit F b) : (a ∈ F ↔ b ∈ F) := by
  unfold bit at h
  by_cases ha : a ∈ F <;> by_cases hb : b ∈ F <;> simp_all

end SkewRibbonCuts
