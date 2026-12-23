import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import EdreiRecon.Core
import EdreiRecon.PolyaFrequency

/-!
# Finite depth: the hook-bounded family, its beta sets, and its count

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, App. A (`app:spectral-tests`,
`prop:app-finite-depth`).

The proposition asserts that `T_{μ,N}` is totally nonnegative exactly when the straight-Schur
determinants `𝒮_λ(μ)` are nonnegative over the partitions of largest hook length
`h₁₁(λ) = λ₁ + ℓ(λ) - 1 ≤ N - 1`, that there are `2^{N-1} - 1` nonempty such partitions, and
that the rectangles inside that family number `H(H+1)/2` at `H = N - 1`.  Three of its four
combinatorial ingredients are proved here:

* the beta set `B(λ) = {λ_i + ℓ(λ) - i}` is a bijection from the partitions with `h₁₁(λ) ≤ H`
  onto the subsets of `{1, …, H}`, carrying the empty partition to the empty set, whence the
  count `2^H` and, on the nonempty part, `2^H - 1`;
* an initial minor of the Toeplitz matrix on rows `i₁ < ⋯ < i_r` and columns `0, …, r-1` equals
  the Jacobi--Trudi determinant of `λ_u = i_{r+1-u} - r + u`, with no sign, and the row set of
  such a minor is exactly the beta set of that partition;
* the rectangles `R_{r,k}` with `r + k - 1 ≤ H` number `H(H+1)/2`.

Partitions are Mathlib's `YoungDiagram`: `λ₁` is `rowLen 0`, `ℓ(λ)` is `colLen 0`, and the empty
partition is `⊥`, so `hookLen` is truncated subtraction and `hookLen ⊥ = 0`.

**The forward direction of the equivalence is proved** — `jacobiTrudi_nonneg_of_minorsNonneg_trunc`:
if every minor of the `N × N` truncation is nonnegative then `𝒮_λ(μ) ≥ 0` for every `λ` with
`h₁₁(λ) ≤ N - 1`.  The hook bound is exactly what puts the Jacobi--Trudi row set inside the
window: `jtRows` is bounded by `h₁₁(λ)` (`jtRows_le_hookLen`), so the minor that computes
`𝒮_λ` is a minor of the truncation rather than of the full semi-infinite matrix.

**The converse is reduced to one cited theorem.**
`minorsNonneg_toeplitzLower_of_initialMinors` derives it from `QuasiInitialCriterion` alone --
`Fallat2011TotallyNonnegative`, Lem.~3.3.4, that an invertible lower-triangular matrix is totally
nonnegative as soon as its quasi-initial minors are.  Everything else the paper's proof uses is
index bookkeeping already here: a quasi-initial minor on a row set is the straight test of the
partition that row set names (`det_initialMinor_eq_jacobiTrudi`), and the Jacobi--Trudi row set of
a straight test *is* that row set, so "inside the window" means the same on both sides.

This is **not** the Littlewood--Richardson passage that `EdreiRecon.HausdorffToeplitz` carries as
`SkewNonnegOfStraight`: the paper's route does not expand a skew shape at all.  Mathlib has no
total-nonnegativity criterion of this kind at revision `8e45b054`, and no open pull request
supplies one.

Sorry-free.
-/

namespace EdreiRecon

open Finset

/-! ### Largest hook length -/

/-- The largest hook length `h₁₁(λ) = λ₁ + ℓ(λ) - 1` of `prop:app-finite-depth`, with
`h₁₁(∅) = 0` by the truncation of `ℕ`-subtraction. -/
def hookLen (μ : YoungDiagram) : ℕ := μ.rowLen 0 + μ.colLen 0 - 1

theorem colLen_zero_eq_zero_iff {μ : YoungDiagram} : μ.colLen 0 = 0 ↔ μ = ⊥ := by
  constructor
  · intro h
    apply SetLike.ext
    rintro ⟨i, j⟩
    simp only [YoungDiagram.notMem_bot, iff_false]
    intro hc
    have h00 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hc
    rw [YoungDiagram.mem_iff_lt_colLen] at h00
    omega
  · rintro rfl
    by_contra hc
    have hpos : 0 < (⊥ : YoungDiagram).colLen 0 := Nat.pos_of_ne_zero hc
    rw [← YoungDiagram.mem_iff_lt_colLen] at hpos
    exact YoungDiagram.notMem_bot _ hpos

theorem rowLen_pos_of_lt_colLen {μ : YoungDiagram} {a : ℕ} (h : a < μ.colLen 0) :
    0 < μ.rowLen a := by
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
  exact h

@[simp] theorem hookLen_bot : hookLen (⊥ : YoungDiagram) = 0 := by
  have hc : (⊥ : YoungDiagram).colLen 0 = 0 := colLen_zero_eq_zero_iff.2 rfl
  have hr : (⊥ : YoungDiagram).rowLen 0 = 0 := by
    by_contra hc'
    have hpos : 0 < (⊥ : YoungDiagram).rowLen 0 := Nat.pos_of_ne_zero hc'
    rw [← YoungDiagram.mem_iff_lt_rowLen] at hpos
    exact YoungDiagram.notMem_bot _ hpos
  simp [hookLen, hc, hr]

/-! ### Beta sets

`B(λ) = {λ_i + ℓ(λ) - i : 1 ≤ i ≤ ℓ(λ)}`.  Rows are indexed from `0`, so the paper's
`λ_i + ℓ - i` reads `rowLen a + (ℓ - 1 - a)`; `betaList` lists these in increasing order, which
is the reverse of the row order. -/

/-- The beta set of `μ`, listed in increasing order. -/
def betaList (μ : YoungDiagram) : List ℕ :=
  (List.range (μ.colLen 0)).map fun b => μ.rowLen (μ.colLen 0 - 1 - b) + b

@[simp] theorem length_betaList (μ : YoungDiagram) : (betaList μ).length = μ.colLen 0 := by
  simp [betaList]

theorem getElem_betaList (μ : YoungDiagram) (b : ℕ) (hb : b < (betaList μ).length) :
    (betaList μ)[b] = μ.rowLen (μ.colLen 0 - 1 - b) + b := by
  simp [betaList]

theorem betaList_sortedLT (μ : YoungDiagram) : (betaList μ).SortedLT := by
  refine List.sortedLT_of_getElem_lt_getElem_of_lt ?_
  intro i j hi hj hij
  have hi' : i < μ.colLen 0 := by simpa using hi
  have hj' : j < μ.colLen 0 := by simpa using hj
  rw [getElem_betaList, getElem_betaList]
  have h1 : μ.colLen 0 - 1 - j ≤ μ.colLen 0 - 1 - i := by omega
  have h2 := μ.rowLen_anti _ _ h1
  omega

/-- The beta set `B(λ)` of `prop:app-finite-depth`. -/
def betaSet (μ : YoungDiagram) : Finset ℕ := (betaList μ).toFinset

theorem mem_betaSet {μ : YoungDiagram} {m : ℕ} :
    m ∈ betaSet μ ↔ ∃ i < μ.colLen 0, μ.rowLen i + (μ.colLen 0 - 1 - i) = m := by
  simp only [betaSet, List.mem_toFinset, betaList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨μ.colLen 0 - 1 - b, by omega, ?_⟩
    have h : μ.colLen 0 - 1 - (μ.colLen 0 - 1 - b) = b := by omega
    rw [h]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨μ.colLen 0 - 1 - i, by omega, ?_⟩
    have h : μ.colLen 0 - 1 - (μ.colLen 0 - 1 - i) = i := by omega
    rw [h]

theorem card_betaSet (μ : YoungDiagram) : (betaSet μ).card = μ.colLen 0 := by
  rw [betaSet, List.card_toFinset, List.Nodup.dedup (betaList_sortedLT μ).nodup, length_betaList]

theorem sort_betaSet (μ : YoungDiagram) : (betaSet μ).sort = betaList μ := by
  rw [betaSet]
  exact (List.toFinset_sort (· ≤ ·) (betaList_sortedLT μ).nodup).2
    ((betaList_sortedLT μ).pairwise.imp fun h => le_of_lt h)

theorem hookLen_mem_betaSet {μ : YoungDiagram} (h : μ ≠ ⊥) : hookLen μ ∈ betaSet μ := by
  have hl : 0 < μ.colLen 0 := Nat.pos_of_ne_zero fun h0 => h (colLen_zero_eq_zero_iff.1 h0)
  rw [mem_betaSet]
  exact ⟨0, hl, by simp only [hookLen]; omega⟩

theorem le_hookLen_of_mem_betaSet {μ : YoungDiagram} {m : ℕ} (hm : m ∈ betaSet μ) :
    m ≤ hookLen μ := by
  rw [mem_betaSet] at hm
  obtain ⟨i, hi, rfl⟩ := hm
  have h := μ.rowLen_anti 0 i (Nat.zero_le i)
  simp only [hookLen]
  omega

theorem one_le_of_mem_betaSet {μ : YoungDiagram} {m : ℕ} (hm : m ∈ betaSet μ) : 1 ≤ m := by
  rw [mem_betaSet] at hm
  obtain ⟨i, hi, rfl⟩ := hm
  have h := rowLen_pos_of_lt_colLen hi
  omega

/-- `B(λ) ⊆ {1, …, H}` is exactly the hook bound `h₁₁(λ) ≤ H`. -/
theorem betaSet_subset_Icc_iff {μ : YoungDiagram} {H : ℕ} :
    betaSet μ ⊆ Finset.Icc 1 H ↔ hookLen μ ≤ H := by
  constructor
  · intro h
    by_cases hb : μ = ⊥
    · subst hb; simp
    · exact (Finset.mem_Icc.1 (h (hookLen_mem_betaSet hb))).2
  · intro h m hm
    exact Finset.mem_Icc.2 ⟨one_le_of_mem_betaSet hm, (le_hookLen_of_mem_betaSet hm).trans h⟩

/-! ### The inverse map

`S = {s₁ > ⋯ > s_ℓ}` goes to `λ_i = s_i - ℓ + i`.  In increasing order and indexed from `0`
that is `λ_a = T[ℓ-1-a] - (ℓ-1-a)` for `T` the increasing enumeration of `S`. -/

private theorem getD_eq {T : List ℕ} {b : ℕ} (hb : b < T.length) : T.getD b 0 = T[b] :=
  List.getD_eq_getElem T 0 hb

private theorem getElem_congr_idx {l : List ℕ} {i j : ℕ} (h : i = j) (hi : i < l.length)
    (hj : j < l.length) : l[i]'hi = l[j]'hj := by subst h; rfl

/-- A strictly increasing list of naturals grows at least as fast as the index. -/
private theorem add_sub_le_of_sortedLT {T : List ℕ} (hT : T.SortedLT) :
    ∀ (b : ℕ) (hb : b < T.length) (b' : ℕ) (hb' : b' < T.length), b' ≤ b →
      T[b'] + (b - b') ≤ T[b] := by
  intro b
  induction b with
  | zero =>
      intro hb b' hb' hle
      obtain rfl : b' = 0 := Nat.le_zero.1 hle
      simp
  | succ n ih =>
      intro hb b' hb' hle
      rcases Nat.eq_or_lt_of_le hle with h | h
      · subst h; simp
      · have hn : n < T.length := by omega
        have h1 : b' ≤ n := by omega
        have h2 := ih hn b' hb' h1
        have h3 : T[n] < T[n + 1] := hT.getElem_lt_getElem_of_lt (by omega)
        omega

/-- The row lengths of the partition attached to an increasing list `T`. -/
def partList (T : List ℕ) : List ℕ :=
  (List.range T.length).map fun a => T.getD (T.length - 1 - a) 0 - (T.length - 1 - a)

@[simp] theorem length_partList (T : List ℕ) : (partList T).length = T.length := by
  simp [partList]

theorem getElem_partList (T : List ℕ) (a : ℕ) (ha : a < (partList T).length) :
    (partList T)[a] = T.getD (T.length - 1 - a) 0 - (T.length - 1 - a) := by
  simp [partList]

theorem partList_sortedGE {T : List ℕ} (hT : T.SortedLT) : (partList T).SortedGE := by
  refine List.sortedGE_of_getElem_ge_getElem_of_le ?_
  intro i j hi hj hji
  have hi' : i < T.length := by simpa using hi
  have hj' : j < T.length := by simpa using hj
  rw [getElem_partList, getElem_partList]
  have hb' : T.length - 1 - i < T.length := by omega
  have hb : T.length - 1 - j < T.length := by omega
  rw [getD_eq hb', getD_eq hb]
  have h1 := add_sub_le_of_sortedLT hT (T.length - 1 - j) hb (T.length - 1 - i) hb' (by omega)
  have h2 := add_sub_le_of_sortedLT hT (T.length - 1 - i) hb' 0 (by omega) (by omega)
  omega

theorem partList_pos {T : List ℕ} (hT : T.SortedLT) (hpos : ∀ x ∈ T, 0 < x) :
    ∀ x ∈ partList T, 0 < x := by
  intro x hx
  rw [partList, List.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  rw [List.mem_range] at ha
  have hb : T.length - 1 - a < T.length := by omega
  have h0 : 0 < T.length := by omega
  have h1 := add_sub_le_of_sortedLT hT (T.length - 1 - a) hb 0 h0 (Nat.zero_le _)
  have h2 : 0 < T[0] := hpos _ (List.getElem_mem h0)
  rw [getD_eq hb]
  omega

/-- The partition attached to a finite set of naturals: the inverse of `betaSet` on sets of
positive naturals. -/
def partOfBeta (S : Finset ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (partList S.sort) (partList_sortedGE (Finset.sortedLT_sort S))

private theorem ofRowLens_congr {w w' : List ℕ} (hw : w.SortedGE) (hw' : w'.SortedGE)
    (h : w = w') : YoungDiagram.ofRowLens w hw = YoungDiagram.ofRowLens w' hw' := by
  subst h; rfl

/-! ### The two round trips -/

theorem partList_betaList (μ : YoungDiagram) : partList (betaList μ) = μ.rowLens := by
  refine List.ext_getElem (by simp) ?_
  intro a h1 h2
  have ha : a < μ.colLen 0 := by simpa using h1
  have hb : μ.colLen 0 - 1 - a < (betaList μ).length := by rw [length_betaList]; omega
  rw [getElem_partList, length_betaList, getD_eq hb, getElem_betaList,
    YoungDiagram.get_rowLens]
  have h : μ.colLen 0 - 1 - (μ.colLen 0 - 1 - a) = a := by omega
  rw [h]
  omega

theorem partOfBeta_betaSet (μ : YoungDiagram) : partOfBeta (betaSet μ) = μ := by
  have h : partList ((betaSet μ).sort) = μ.rowLens := by
    rw [sort_betaSet]; exact partList_betaList μ
  exact (ofRowLens_congr _ μ.rowLens_sorted h).trans YoungDiagram.ofRowLens_to_rowLens_eq_self

theorem rowLens_partOfBeta {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) :
    (partOfBeta S).rowLens = partList S.sort :=
  YoungDiagram.rowLens_ofRowLens_eq_self
    (partList_pos (Finset.sortedLT_sort S) fun x hx => hS x (by simpa using hx))

/-- With `0 ∉ S` every part is positive, so the partition has exactly `#S` rows: this is the
paper's `ℓ(λ) = r` under `1 ≤ i₁`. -/
theorem colLen_partOfBeta {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) :
    (partOfBeta S).colLen 0 = S.card := by
  have h : (partOfBeta S).rowLens.length = (partList S.sort).length := by
    rw [rowLens_partOfBeta hS]
  rwa [YoungDiagram.length_rowLens, length_partList, Finset.length_sort] at h

theorem rowLen_partOfBeta (S : Finset ℕ) {a : ℕ} (ha : a < (partList S.sort).length) :
    (partOfBeta S).rowLen a = (partList S.sort)[a] :=
  YoungDiagram.rowLen_ofRowLens ⟨a, ha⟩

theorem betaList_partOfBeta {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) :
    betaList (partOfBeta S) = S.sort := by
  have hcol := colLen_partOfBeta hS
  have hlen : (S.sort).length = S.card := Finset.length_sort _
  rw [betaList, hcol]
  refine List.ext_getElem (by simp [hlen]) ?_
  intro b h1 h2
  have hb : b < S.card := by simpa [hlen] using h2
  simp only [List.getElem_map, List.getElem_range]
  have hidx : S.card - 1 - b < (partList S.sort).length := by simp [hlen]; omega
  have e : S.sort.length - 1 - (S.card - 1 - b) = b := by rw [hlen]; omega
  rw [rowLen_partOfBeta S hidx, getElem_partList, e]
  have hbl : b < S.sort.length := by omega
  rw [getD_eq hbl]
  have h3 := add_sub_le_of_sortedLT (Finset.sortedLT_sort S) b hbl 0 (by omega) (Nat.zero_le _)
  omega

theorem betaSet_partOfBeta {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) : betaSet (partOfBeta S) = S := by
  rw [betaSet, betaList_partOfBeta hS]
  exact Finset.sort_toFinset _ _

theorem partOfBeta_ne_bot {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) (hne : S.Nonempty) :
    partOfBeta S ≠ ⊥ := by
  intro h
  have hc := colLen_partOfBeta hS
  rw [h, colLen_zero_eq_zero_iff.2 rfl] at hc
  have hpos := Finset.card_pos.2 hne
  omega

theorem hookLen_partOfBeta_le {S : Finset ℕ} {H : ℕ} (hS : S ⊆ Finset.Icc 1 H) :
    hookLen (partOfBeta S) ≤ H := by
  have hpos : ∀ x ∈ S, 0 < x := fun _x hx => (Finset.mem_Icc.1 (hS hx)).1
  rw [← betaSet_subset_Icc_iff, betaSet_partOfBeta hpos]
  exact hS

/-! ### The bijection and the count of `prop:app-finite-depth` -/

/-- `λ ↦ B(λ)` is a bijection from the partitions of largest hook length at most `H` onto the
subsets of `{1, …, H}`, carrying `∅` to `∅`. -/
def betaEquiv (H : ℕ) :
    {μ : YoungDiagram // hookLen μ ≤ H} ≃ {S : Finset ℕ // S ⊆ Finset.Icc 1 H} where
  toFun μ := ⟨betaSet μ.1, betaSet_subset_Icc_iff.2 μ.2⟩
  invFun S := ⟨partOfBeta S.1, hookLen_partOfBeta_le S.2⟩
  left_inv μ := Subtype.ext (partOfBeta_betaSet μ.1)
  right_inv S := Subtype.ext (betaSet_partOfBeta fun _x hx => (Finset.mem_Icc.1 (S.2 hx)).1)

theorem betaSet_bot : betaSet (⊥ : YoungDiagram) = (∅ : Finset ℕ) := by
  have : (⊥ : YoungDiagram).colLen 0 = 0 := colLen_zero_eq_zero_iff.2 rfl
  simp [betaSet, betaList, this]

/-- The same bijection restricted to the nonempty partitions and the nonempty subsets. -/
def betaEquivNeBot (H : ℕ) :
    {μ : YoungDiagram // hookLen μ ≤ H ∧ μ ≠ ⊥} ≃
      {S : Finset ℕ // S ⊆ Finset.Icc 1 H ∧ S.Nonempty} where
  toFun μ := ⟨betaSet μ.1, betaSet_subset_Icc_iff.2 μ.2.1, ⟨hookLen μ.1, hookLen_mem_betaSet μ.2.2⟩⟩
  invFun S := ⟨partOfBeta S.1, hookLen_partOfBeta_le S.2.1,
    partOfBeta_ne_bot (fun _x hx => (Finset.mem_Icc.1 (S.2.1 hx)).1) S.2.2⟩
  left_inv μ := Subtype.ext (partOfBeta_betaSet μ.1)
  right_inv S := Subtype.ext (betaSet_partOfBeta fun _x hx => (Finset.mem_Icc.1 (S.2.1 hx)).1)

theorem card_hookLen_le (H : ℕ) : Nat.card {μ : YoungDiagram // hookLen μ ≤ H} = 2 ^ H := by
  have e : {S : Finset ℕ // S ⊆ Finset.Icc 1 H} ≃ {S : Finset ℕ // S ∈ (Finset.Icc 1 H).powerset} :=
    Equiv.subtypeEquivRight fun S => by simp [Finset.mem_powerset]
  rw [Nat.card_congr (betaEquiv H), Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powerset]
  simp

/-- The count of `prop:app-finite-depth`: exactly `2^{N-1} - 1` nonempty partitions have
largest hook length at most `N - 1`. -/
theorem card_hookLen_le_ne_bot (H : ℕ) :
    Nat.card {μ : YoungDiagram // hookLen μ ≤ H ∧ μ ≠ ⊥} = 2 ^ H - 1 := by
  have e : {S : Finset ℕ // S ⊆ Finset.Icc 1 H ∧ S.Nonempty} ≃
      {S : Finset ℕ // S ∈ (Finset.Icc 1 H).powerset.erase ∅} :=
    Equiv.subtypeEquivRight fun S => by
      simp [Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty, and_comm]
  rw [Nat.card_congr (betaEquivNeBot H), Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
    Finset.card_powerset]
  simp

/-- `prop:app-finite-depth` in the paper's `N`-indexed form. -/
theorem card_hook_bounded (N : ℕ) :
    Nat.card {μ : YoungDiagram // hookLen μ ≤ N - 1 ∧ μ ≠ ⊥} = 2 ^ (N - 1) - 1 :=
  card_hookLen_le_ne_bot (N - 1)

/-! ### The row-set correspondence

The paper's `λ_u = i_{r+1-u} - r + u` for a row set `0 ≤ i₁ < ⋯ < i_r ≤ N-1`, and the identity
`h₁₁(λ) = i_r - r + ℓ(λ)`.

Indexed from `0`, the paper's `i_{r+1-u}` at `u = a+1` is the `(r-1-a)`-th entry of the
increasing enumeration, and `r - u = r - 1 - a`, so the formula reads
`rowLen a + (r - 1 - a) = S.sort[r - 1 - a]` — which is `partOfBeta`, so the row set of a minor
is the beta set of its partition and the two halves of the proposition are one bijection. -/

/-- `λ_u = i_{r+1-u} - r + u`, stated additively to avoid truncated subtraction. -/
theorem rowLen_partOfBeta_eq (S : Finset ℕ) {a : ℕ} (ha : a < S.card) :
    (partOfBeta S).rowLen a + (S.card - 1 - a) = S.sort.getD (S.card - 1 - a) 0 := by
  have hlen : (S.sort).length = S.card := Finset.length_sort _
  have hidx : a < (partList S.sort).length := by simp [hlen]; omega
  have hb : S.card - 1 - a < S.sort.length := by omega
  rw [rowLen_partOfBeta S hidx, getElem_partList, hlen, getD_eq hb]
  have h := add_sub_le_of_sortedLT (Finset.sortedLT_sort S) (S.card - 1 - a) hb 0 (by omega)
    (Nat.zero_le _)
  omega

/-- `h₁₁(λ) ≤ i_r`, unconditionally: the largest hook length never exceeds the largest row
index of the minor. -/
theorem hookLen_partOfBeta_le_max' (S : Finset ℕ) (hne : S.Nonempty) :
    hookLen (partOfBeta S) ≤ S.max' hne := by
  have hlen : (S.sort).length = S.card := Finset.length_sort _
  have hr1 : 1 ≤ S.card := Finset.card_pos.2 hne
  have h0 : (0 : ℕ) < (partList S.sort).length := by simp [hlen]; omega
  have hb : S.card - 1 < S.sort.length := by omega
  have hmax : S.sort[S.card - 1]'hb = S.max' hne := by
    rw [Finset.max'_eq_sorted_last (s := S) (h := hne)]
    exact getElem_congr_idx (by omega) _ _
  have hrow : (partOfBeta S).rowLen 0 + (S.card - 1) = S.max' hne := by
    have h := rowLen_partOfBeta_eq S (a := 0) (by omega)
    simp only [Nat.sub_zero] at h
    rw [getD_eq hb, hmax] at h
    exact h
  have hcol : (partOfBeta S).colLen 0 ≤ S.card := by
    by_contra hcon
    rw [not_le] at hcon
    have hmem : (S.card, 0) ∈ partOfBeta S := YoungDiagram.mem_iff_lt_colLen.2 hcon
    rw [partOfBeta, YoungDiagram.mem_ofRowLens] at hmem
    obtain ⟨h1, _⟩ := hmem
    rw [length_partList, hlen] at h1
    omega
  simp only [hookLen]
  omega

/-- `h₁₁(λ) = i_r - r + ℓ(λ)`, the paper's identity.  It needs the resulting partition to be
nonempty, which the paper leaves implicit and which fails exactly at `S = {0, …, r-1}`: there
every part is zero, `ℓ(λ) = 0`, and `0 ≠ (r-1) - r + 0`.  Under `1 ≤ i₁` — the paper's own
restriction, in which case `ℓ(λ) = r` and the identity collapses to `h₁₁(λ) = i_r` — it holds. -/
theorem hookLen_partOfBeta_eq_max' {S : Finset ℕ} (hS : ∀ x ∈ S, 0 < x) (hne : S.Nonempty) :
    hookLen (partOfBeta S) = S.max' hne := by
  have hb := partOfBeta_ne_bot hS hne
  have hset : betaSet (partOfBeta S) = S := betaSet_partOfBeta hS
  have hm : hookLen (partOfBeta S) ∈ S := (Finset.ext_iff.1 hset _).1 (hookLen_mem_betaSet hb)
  have hm' : S.max' hne ∈ betaSet (partOfBeta S) :=
    (Finset.ext_iff.1 hset _).2 (Finset.max'_mem S hne)
  exact le_antisymm (Finset.le_max' _ _ hm) (le_hookLen_of_mem_betaSet hm')

/-- Row sets avoiding `0` realize every nonempty partition of the family, and do so bijectively:
the paper's reversibility claim. -/
def rowSetEquiv (H : ℕ) :
    {S : Finset ℕ // S ⊆ Finset.Icc 1 H ∧ S.Nonempty} ≃
      {μ : YoungDiagram // hookLen μ ≤ H ∧ μ ≠ ⊥} :=
  (betaEquivNeBot H).symm

/-! ### The determinant identification

An initial minor on rows `i₁ < ⋯ < i_r` and columns `0, …, r-1` is `det[d_{i_a - c}]`.
Reversing rows and columns turns it into the Jacobi--Trudi matrix of `λ_u = i_{r+1-u} - r + u`,
and the reversal is a single permutation applied to both indices, so the sign is `+1`. -/

/-- `λ_u = i_{r+1-u} - r + u` as a `Fin r → ℤ`, indexed from `0`. -/
def rowSetPartition {r : ℕ} (s : Fin r → ℕ) : Fin r → ℤ :=
  fun a => (s a.rev : ℤ) - (a.rev : ℕ)

variable {R : Type*} [CommRing R]

/-- The initial minor of the Toeplitz matrix `[d_{i-j}]` on rows `s 0 < ⋯ < s (r-1)` and
columns `0, …, r-1` is the Jacobi--Trudi determinant of `rowSetPartition s`, with no sign:
row and column reversal is one permutation applied on both sides, and its two sign
contributions cancel.  Monotonicity of `s` is not used. -/
theorem det_initialMinor_eq_jacobiTrudi (d : ℤ → R) {r : ℕ} (s : Fin r → ℕ) :
    (Matrix.of fun a c : Fin r => d ((s a : ℤ) - (c : ℕ))).det
      = jacobiTrudi d (rowSetPartition s) := by
  have h : (Matrix.of fun a c : Fin r => d ((s a : ℤ) - (c : ℕ))).submatrix Fin.revPerm Fin.revPerm
      = Matrix.of fun i j : Fin r => d (rowSetPartition s i - (i : ℕ) + (j : ℕ)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply, rowSetPartition]
    congr 1
    have hi : ((i.rev : ℕ) : ℤ) = (r : ℤ) - 1 - (i : ℕ) := by
      have := i.isLt; simp only [Fin.val_rev]; omega
    have hj : ((j.rev : ℕ) : ℤ) = (r : ℤ) - 1 - (j : ℕ) := by
      have := j.isLt; simp only [Fin.val_rev]; omega
    rw [hi, hj]
    ring
  rw [jacobiTrudi, ← h, Matrix.det_submatrix_equiv_self]

/-- The vector produced by the determinant identification is the row-length vector of the
partition the count is over. -/
theorem rowSetPartition_orderEmbOfFin (S : Finset ℕ) {r : ℕ} (hr : S.card = r) :
    rowSetPartition (fun b => S.orderEmbOfFin hr b)
      = fun a : Fin r => ((partOfBeta S).rowLen (a : ℕ) : ℤ) := by
  funext a
  have hlen : (S.sort).length = S.card := Finset.length_sort _
  have ha : (a : ℕ) < S.card := hr ▸ a.isLt
  have harev : (a.rev : ℕ) = S.card - 1 - (a : ℕ) := by
    have := a.isLt; simp only [Fin.val_rev]; omega
  have hb : S.card - 1 - (a : ℕ) < S.sort.length := by omega
  have hsorteq : S.orderEmbOfFin hr a.rev = S.sort.getD (S.card - 1 - (a : ℕ)) 0 := by
    rw [Finset.orderEmbOfFin_apply, getD_eq hb]
    exact getElem_congr_idx harev _ _
  have key := rowLen_partOfBeta_eq S ha
  simp only [rowSetPartition, hsorteq, harev]
  omega

/-- The initial minor on the row set `S`, in the form the count is stated in: its value is the
Jacobi--Trudi determinant of `partOfBeta S`, the partition `card_hook_bounded` counts. -/
theorem det_initialMinor_eq_jacobiTrudi_rowLen (d : ℤ → R) (S : Finset ℕ) {r : ℕ}
    (hr : S.card = r) :
    (Matrix.of fun a c : Fin r =>
        d (((S.orderEmbOfFin hr a : ℕ) : ℤ) - ((c : ℕ) : ℤ))).det
      = jacobiTrudi d (fun a : Fin r => ((partOfBeta S).rowLen (a : ℕ) : ℤ)) := by
  rw [det_initialMinor_eq_jacobiTrudi d fun b => S.orderEmbOfFin hr b,
    rowSetPartition_orderEmbOfFin S hr]

/-! ### The rectangle subfamily

`R_{r,k} = 𝒮_{(k^r)}` has `h₁₁ = r + k - 1`, so the rectangles of largest hook length at most
`H` are indexed by `{(r,k) : r,k ≥ 1, r + k - 1 ≤ H}`, and there are `H(H+1)/2` of them. -/

private theorem replicate_sortedGE (r k : ℕ) : (List.replicate r k).SortedGE := by
  refine List.sortedGE_of_getElem_ge_getElem_of_le ?_
  intro i j hi hj _
  simp

/-- The rectangle `(k^r)` as a Young diagram. -/
def rectangleDiagram (r k : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.replicate r k) (replicate_sortedGE r k)

/-- `h₁₁((k^r)) = r + k - 1`. -/
theorem hookLen_rectangleDiagram {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    hookLen (rectangleDiagram r k) = r + k - 1 := by
  have hpos : ∀ x ∈ List.replicate r k, 0 < x := by
    intro x hx; rw [List.eq_of_mem_replicate hx]; exact hk
  have hcol : (rectangleDiagram r k).colLen 0 = r := by
    rw [rectangleDiagram, ← YoungDiagram.length_rowLens,
      YoungDiagram.rowLens_ofRowLens_eq_self hpos, List.length_replicate]
  have h0 : (0 : ℕ) < (List.replicate r k).length := by simp [hr]
  have hrow : (rectangleDiagram r k).rowLen 0 = k := by
    have h := YoungDiagram.rowLen_ofRowLens (hw := replicate_sortedGE r k) ⟨0, h0⟩
    simpa [rectangleDiagram] using h
  simp only [hookLen, hcol, hrow]
  omega

/-- The index set of the rectangles of largest hook length at most `H`. -/
def rectIndex (H : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter fun p => p.1 + p.2 ≤ H + 1

theorem mem_rectIndex {H : ℕ} {p : ℕ × ℕ} :
    p ∈ rectIndex H ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 - 1 ≤ H := by
  simp only [rectIndex, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

theorem rectIndex_eq_biUnion (H : ℕ) :
    rectIndex H = (Finset.Icc 1 H).biUnion fun r => {r} ×ˢ Finset.Icc 1 (H + 1 - r) := by
  ext p
  simp only [rectIndex, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_biUnion, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, _⟩, h5⟩
    exact ⟨p.1, ⟨h1, h2⟩, rfl, h3, by omega⟩
  · rintro ⟨r', ⟨h1, h2⟩, rfl, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3, by omega⟩, by omega⟩

theorem card_rectIndex_eq_sum (H : ℕ) :
    (rectIndex H).card = ∑ r ∈ Finset.Icc 1 H, (H + 1 - r) := by
  rw [rectIndex_eq_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_product, Finset.card_singleton, Nat.card_Icc]
    omega
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hp hp'
    rw [Finset.mem_product, Finset.mem_singleton] at hp hp'
    exact hxy (hp.1.symm.trans hp'.1)

private theorem sum_reindex (H : ℕ) :
    ∑ r ∈ Finset.Icc 1 H, (H + 1 - r) = ∑ i ∈ Finset.range H, (i + 1) := by
  have h1 : Finset.Icc 1 H = (Finset.range H).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩; omega
  rw [h1, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  omega

private theorem sum_range_succ_mul_two (H : ℕ) :
    (∑ i ∈ Finset.range H, (i + 1)) * 2 = H * (H + 1) := by
  induction H with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

/-- `prop:app-finite-depth`: the rectangles of largest hook length at most `H` number
`H(H+1)/2`. -/
theorem card_rectIndex_mul_two (H : ℕ) : (rectIndex H).card * 2 = H * (H + 1) := by
  rw [card_rectIndex_eq_sum, sum_reindex, sum_range_succ_mul_two]

theorem card_rectIndex (H : ℕ) : (rectIndex H).card = H * (H + 1) / 2 := by
  have h := card_rectIndex_mul_two H
  generalize H * (H + 1) = m at h
  omega

/-! ### Instantiations

The counts at the sizes the paper works with. -/

example : (rectIndex 4).card = 10 := by decide

example : Nat.card {μ : YoungDiagram // hookLen μ ≤ 2 ∧ μ ≠ ⊥} = 3 := by
  rw [card_hookLen_le_ne_bot]; norm_num

example : Nat.card {μ : YoungDiagram // hookLen μ ≤ 3 ∧ μ ≠ ⊥} = 7 := by
  rw [card_hookLen_le_ne_bot]; norm_num

example : Nat.card {μ : YoungDiagram // hookLen μ ≤ 4 ∧ μ ≠ ⊥} = 15 := by
  rw [card_hookLen_le_ne_bot]; norm_num

/-- The rectangle `(3,3)` sits at largest hook length four, as `rectIndex 4` records. -/
example : hookLen (rectangleDiagram 2 3) = 4 := hookLen_rectangleDiagram (by norm_num) (by norm_num)

example : ((2, 3) : ℕ × ℕ) ∈ rectIndex 4 := by decide

/-! ### The converse, reduced to the criterion the paper cites

`prop:app-finite-depth`'s proof runs the equivalence backwards through the criterion of
`Fallat2011TotallyNonnegative`, Lem.~3.3.4 (also `Pinkus2010TotallyPositive`, Thm.~2.14): for an
invertible lower-triangular matrix, total nonnegativity follows from the **quasi-initial** minors
alone, those using a consecutive initial block of columns.  `T_{μ,N}` is unitriangular because
`d̂_0 = 1`, so the hypothesis applies.

Everything else in that proof is index bookkeeping this file already has.  A quasi-initial minor
on the row set `S` is the straight test of `partOfBeta S` (`det_initialMinor_eq_jacobiTrudi`), and
the Jacobi--Trudi row set of a straight test *is* that row set, so "inside the window" means the
same thing on both sides.  What is left is the criterion itself, which Mathlib does not carry at
revision `8e45b054` and which no open pull request supplies. -/

section Converse

/-- **The quasi-initial-minor criterion**, as a named hypothesis: nonnegativity of the minors of
`T_{a,N}` that use the initial column block `0, …, r-1` forces every minor to be nonnegative.

`Fallat2011TotallyNonnegative`, Lem.~3.3.4.  This was the one input `prop:app-finite-depth`'s
converse rested on; `EdreiRecon.TriangularCriterion.quasiInitialCriterion` proves it for every
normalized sequence and every window, and `minorsNonneg_toeplitzLower_iff'` there is the
converse with no hypothesis. -/
def QuasiInitialCriterion (a : ℕ → ℝ) (N : ℕ) : Prop :=
  (∀ (r : ℕ) (s : Fin r → ℕ), StrictMono s → (∀ c, s c < N) →
      0 ≤ (Matrix.of fun u c : Fin r => extendZ a ((s u : ℤ) - (c : ℕ))).det) →
    ∀ r, Shields.MinorsNonneg r (toeplitzLower a N)

/-- A strictly increasing selection of naturals dominates its own index. -/
private theorem le_of_strictMono {r : ℕ} {s : Fin r → ℕ} (hs : StrictMono s) :
    ∀ (n : ℕ) (h : n < r), n ≤ s ⟨n, h⟩ := by
  intro n
  induction n with
  | zero => intro _; exact Nat.zero_le _
  | succ m ih =>
      intro h
      have hm : m < r := by omega
      have h1 := hs (show (⟨m, hm⟩ : Fin r) < ⟨m + 1, h⟩ from by simp)
      have h2 := ih hm
      omega

/-- **`prop:app-finite-depth`, the converse, from the criterion alone.**  Nonnegativity of the
straight tests whose Jacobi--Trudi row set fits inside the window gives total nonnegativity of the
`N × N` truncation.

The row-set condition is what `eq:app-finite-depth-condition` says: `jtRows_le_hookLen` bounds the
row set by `h₁₁(λ)`, so a shape of largest hook length at most `N-1` satisfies it, and conversely
the row set of a quasi-initial minor lies in the window by construction.  No
Littlewood--Richardson expansion enters -- the paper's route does not pass through one. -/
theorem minorsNonneg_toeplitzLower_of_initialMinors {a : ℕ → ℝ} {N : ℕ}
    (hFJ : QuasiInitialCriterion a N)
    (h : ∀ (r : ℕ) (lam : Fin r → ℕ), Antitone lam → (∀ c : Fin r, jtRows lam c < N) →
      0 ≤ jacobiTrudi (extendZ a) fun i => ((lam i : ℕ) : ℤ)) :
    ∀ r, Shields.MinorsNonneg r (toeplitzLower a N) := by
  refine hFJ fun r s hs hsN => ?_
  have hdom : ∀ i : Fin r, (i : ℕ) ≤ s i := fun i => by
    have := le_of_strictMono hs (i : ℕ) i.isLt
    simpa using this
  set lam : Fin r → ℕ := fun i => s i.rev - (i.rev : ℕ) with hlam
  have hcast : rowSetPartition s = fun i => ((lam i : ℕ) : ℤ) := by
    funext i
    have := hdom i.rev
    rw [rowSetPartition, hlam]
    push_cast [Nat.cast_sub this]
    ring
  have hjt : ∀ c : Fin r, jtRows lam c = s c := by
    intro c
    have hd := hdom c
    change lam c.rev + (c : ℕ) = s c
    rw [hlam]
    simp only [Fin.rev_rev]
    omega
  have hmono : Monotone (fun i : Fin r => s i - (i : ℕ)) := by
    cases r with
    | zero => intro x; exact x.elim0
    | succ n =>
      rw [Fin.monotone_iff_le_succ]
      intro i
      have h1 := hs (show (i.castSucc : Fin (n + 1)) < i.succ from Fin.castSucc_lt_succ)
      have h2 := hdom i.castSucc
      have h3 : ((i.succ : Fin (n + 1)) : ℕ) = ((i.castSucc : Fin (n + 1)) : ℕ) + 1 := by simp
      change s i.castSucc - ((i.castSucc : Fin (n + 1)) : ℕ)
        ≤ s i.succ - ((i.succ : Fin (n + 1)) : ℕ)
      omega
  have hanti : Antitone lam := fun x y hxy => hmono (Fin.rev_le_rev.mpr hxy)
  rw [det_initialMinor_eq_jacobiTrudi, hcast]
  exact h r lam hanti fun c => (hjt c) ▸ hsN c

end Converse

/-! ### Axiom-footprint guards

Each headline result must depend on exactly `[propext, Classical.choice, Quot.sound]`.  A
`sorry` anywhere in a proof makes `#print axioms` report `sorryAx`, `#guard_msgs` then errors,
and `lake build` fails. -/

/-- info: 'EdreiRecon.betaEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms betaEquiv

/-- info: 'EdreiRecon.card_hookLen_le_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_hookLen_le_ne_bot

/-- info: 'EdreiRecon.card_hook_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_hook_bounded

/-- info: 'EdreiRecon.hookLen_partOfBeta_eq_max'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hookLen_partOfBeta_eq_max'

/-- info: 'EdreiRecon.det_initialMinor_eq_jacobiTrudi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_initialMinor_eq_jacobiTrudi

/-- info: 'EdreiRecon.det_initialMinor_eq_jacobiTrudi_rowLen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms det_initialMinor_eq_jacobiTrudi_rowLen

/-- info: 'EdreiRecon.card_rectIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_rectIndex


/-! ### The truncation and the hook-bounded tests -/

/-- The Jacobi--Trudi row set of `μ` is bounded by the largest hook length: the top row index
is `λ₁ + ℓ(λ) - 1 = h₁₁(λ)`. -/
theorem jtRows_le_hookLen (μ : YoungDiagram) (c : Fin (μ.colLen 0)) :
    jtRows (fun i : Fin (μ.colLen 0) => μ.rowLen i) c ≤ hookLen μ := by
  have hrow : μ.rowLen c.rev ≤ μ.rowLen 0 := μ.rowLen_anti 0 c.rev (Nat.zero_le _)
  have hc : (c : ℕ) + 1 ≤ μ.colLen 0 := c.isLt
  have hpos : 0 < μ.rowLen 0 :=
    rowLen_pos_of_lt_colLen (lt_of_le_of_lt (Nat.zero_le _) c.isLt)
  rw [jtRows, hookLen]
  omega

/-- **`prop:app-finite-depth`, the forward direction.**  If every minor of the `N × N`
truncation `T_{μ,N}` is nonnegative, then the straight-Schur test `𝒮_λ(μ)` is nonnegative for
every partition of largest hook length `h₁₁(λ) ≤ N - 1`.

The hook bound is what makes the statement about the truncation rather than about the whole
of `T`: `jtRows_le_hookLen` puts the Jacobi--Trudi row set inside `{0, …, h₁₁(λ)}`, and the
column block is `{0, …, ℓ(λ) - 1}`, which the same bound contains. -/
theorem jacobiTrudi_nonneg_of_minorsNonneg_trunc {a : ℕ → ℝ} {N : ℕ}
    (h : ∀ r : ℕ, Shields.MinorsNonneg r (toeplitzLower a N)) {μ : YoungDiagram}
    (hμ : hookLen μ + 1 ≤ N) :
    0 ≤ jacobiTrudi (extendZ a) fun i : Fin (μ.colLen 0) => ((μ.rowLen i : ℕ) : ℤ) := by
  set r : ℕ := μ.colLen 0 with hr
  set lam : Fin r → ℕ := fun i => μ.rowLen i with hlam
  have hanti : Antitone lam := fun x y hxy => μ.rowLen_anti x y hxy
  have hrowlt : ∀ c : Fin r, jtRows lam c < N := fun c =>
    lt_of_le_of_lt (jtRows_le_hookLen μ c) (by omega)
  have hcollt : ∀ c : Fin r, (c : ℕ) < N := by
    intro c
    have hlt : (c : ℕ) < μ.colLen 0 := hr ▸ c.isLt
    have hpos : 0 < μ.rowLen 0 :=
      rowLen_pos_of_lt_colLen (lt_of_le_of_lt (Nat.zero_le _) hlt)
    rw [hookLen] at hμ
    omega
  rw [jacobiTrudi_eq_det_submatrix]
  have hsub : ((toeplitzMat (extendZ a)).submatrix (jtRows lam) fun b : Fin r => (b : ℕ))
      = (toeplitzLower a N).submatrix (fun c : Fin r => ⟨jtRows lam c, hrowlt c⟩)
          (fun c : Fin r => ⟨(c : ℕ), hcollt c⟩) := by
    rw [← toeplitzMat_submatrix_eq_toeplitzLower a N]
    rfl
  rw [hsub]
  refine h r _ _ (Shields.mem_increasingSelections.mpr ?_)
    (Shields.mem_increasingSelections.mpr ?_)
  · exact fun x y hxy => Fin.mk_lt_mk.mpr (jtRows_strictMono hanti hxy)
  · exact fun x y hxy => Fin.mk_lt_mk.mpr hxy

/-- **The forward direction in the row-set form.**  The hook bound of
`jacobiTrudi_nonneg_of_minorsNonneg_trunc` is used only to put the Jacobi--Trudi row set inside the
window, so the statement holds of any shape whose row set is already inside it -- which is the form
the converse takes, and so the form the equivalence needs.  `jtRows_le_hookLen` is what turns it
back into `eq:app-finite-depth-condition`. -/
theorem jacobiTrudi_nonneg_of_minorsNonneg_trunc' {a : ℕ → ℝ} {N : ℕ}
    (h : ∀ r : ℕ, Shields.MinorsNonneg r (toeplitzLower a N)) {r : ℕ} (lam : Fin r → ℕ)
    (hanti : Antitone lam) (hrowlt : ∀ c : Fin r, jtRows lam c < N) :
    0 ≤ jacobiTrudi (extendZ a) fun i => ((lam i : ℕ) : ℤ) := by
  have hcollt : ∀ c : Fin r, (c : ℕ) < N := by
    intro c
    have h1 := le_of_strictMono (jtRows_strictMono hanti) (c : ℕ) c.isLt
    have h2 := hrowlt ⟨(c : ℕ), c.isLt⟩
    omega
  rw [jacobiTrudi_eq_det_submatrix]
  have hsub : ((toeplitzMat (extendZ a)).submatrix (jtRows lam) fun b : Fin r => (b : ℕ))
      = (toeplitzLower a N).submatrix (fun c : Fin r => ⟨jtRows lam c, hrowlt c⟩)
          (fun c : Fin r => ⟨(c : ℕ), hcollt c⟩) := by
    rw [← toeplitzMat_submatrix_eq_toeplitzLower a N]
    rfl
  rw [hsub]
  refine h r _ _ (Shields.mem_increasingSelections.mpr ?_)
    (Shields.mem_increasingSelections.mpr ?_)
  · exact fun x y hxy => Fin.mk_lt_mk.mpr (jtRows_strictMono hanti hxy)
  · exact fun x y hxy => Fin.mk_lt_mk.mpr hxy

/-- **`prop:app-finite-depth`, the equivalence.**  `T_{a,N}` is totally nonnegative exactly when
every straight test whose Jacobi--Trudi row set fits inside the window is nonnegative.  The forward
direction is unconditional; the converse is the one cited theorem, `QuasiInitialCriterion`. -/
theorem minorsNonneg_toeplitzLower_iff {a : ℕ → ℝ} {N : ℕ} (hFJ : QuasiInitialCriterion a N) :
    (∀ r, Shields.MinorsNonneg r (toeplitzLower a N))
      ↔ ∀ (r : ℕ) (lam : Fin r → ℕ), Antitone lam → (∀ c : Fin r, jtRows lam c < N) →
          0 ≤ jacobiTrudi (extendZ a) fun i => ((lam i : ℕ) : ℤ) :=
  ⟨fun h _ lam hanti hrow => jacobiTrudi_nonneg_of_minorsNonneg_trunc' h lam hanti hrow,
    minorsNonneg_toeplitzLower_of_initialMinors hFJ⟩

/-- The same for a finite Schoenberg--Edrei symbol, where the hypothesis is discharged: every
truncation of its Toeplitz matrix has nonnegative minors, so every hook-bounded test is
nonnegative — and in fact every test at all, since the bound plays no role once the symbol is
known to be of Schoenberg--Edrei type. -/
theorem jacobiTrudi_nonneg_trunc_seSeq {gam : ℝ} {num den : List ℝ} (hgam : 0 ≤ gam)
    (hnum : ∀ x ∈ num, 0 ≤ x) (hden : ∀ y ∈ den, 0 ≤ y) {N : ℕ} {μ : YoungDiagram}
    (hμ : hookLen μ + 1 ≤ N) :
    0 ≤ jacobiTrudi (extendZ (seSeq gam num den))
      fun i : Fin (μ.colLen 0) => ((μ.rowLen i : ℕ) : ℤ) :=
  jacobiTrudi_nonneg_of_minorsNonneg_trunc
    (fun r => minorsNonneg_toeplitzLower_seSeq hgam hnum hden N r) hμ

end EdreiRecon
