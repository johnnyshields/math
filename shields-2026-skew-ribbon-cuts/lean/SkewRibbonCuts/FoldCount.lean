/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Fold
import SkewRibbonCoarsenings.TriangleIdentity

/-!
# The counting step of `lem:fold`

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `lem:fold` (`sec:sampling`), the relation
`eq:fold` (`FoldRelation`).

A coarsening with three gaps `{a, b, c}`, `a + b + c = N`, is a pair of retained cuts `x < y` with
`(x, y - x, N - y)` an ordering of `{a, b, c}`; the pair is one of the six pairs
`(a, a+b), (a, a+c), (b, b+a), (b, b+c), (c, c+a), (c, c+b)` (`mult_three`).  For a switch `s` and
`i + j = s` with `i, j` not switches, the multiset `{i, j, N-s}` has exactly one switched length;
the equal counts of `F` and `G'` on it, together with `F_s + F_{N-s} = G'_s + G'_{N-s}`, give the
relation (`foldRelation`).
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-! ### Multisets of three -/

/-- Equality of three-element multisets: the entries are a permutation. -/
lemma tri_eq_iff {p q r a b c : ℕ} :
    ({p, q, r} : Multiset ℕ) = {a, b, c} ↔
      (p = a ∧ q = b ∧ r = c) ∨ (p = a ∧ q = c ∧ r = b) ∨ (p = b ∧ q = a ∧ r = c) ∨
      (p = b ∧ q = c ∧ r = a) ∨ (p = c ∧ q = a ∧ r = b) ∨ (p = c ∧ q = b ∧ r = a) := by
  constructor
  · intro h
    have h' : p ::ₘ ({q, r} : Multiset ℕ) = a ::ₘ ({b, c} : Multiset ℕ) := h
    rw [Multiset.cons_eq_cons] at h'
    rcases h' with ⟨rfl, h2⟩ | ⟨hne, cs, h2, h3⟩
    · rw [multiset_pair_eq_pair] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have hc : Multiset.card cs = 1 := by
        have := congrArg Multiset.card h3
        simp at this
        omega
      obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 hc
      have h2' : ({q, r} : Multiset ℕ) = {a, x} := h2
      have h3' : ({b, c} : Multiset ℕ) = {p, x} := h3
      rw [multiset_pair_eq_pair] at h2' h3'
      rcases h2' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h3' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro h
    refine Multiset.ext.2 fun z => ?_
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> split_ifs <;> omega

/-- The gaps of a coarsening with two retained cuts. -/
lemma gaps_pair {n x y : ℕ} (hx : 0 < x) (hxy : x < y) (hy : y < n) :
    gaps n {x, y} = {n - y, x, y - x} := by
  have h1 : ({x, y} : Finset ℕ) = insert y {x} := Finset.pair_comm x y
  rw [h1, gaps_insert_max hy (by simpa using hxy), gaps_singleton hxy hx]
  rfl

/-- A coarsening with the two retained cuts `x < y` has gaps `{a, b, c}` iff `(n - y, x, y - x)`
is an ordering of `(a, b, c)`. -/
lemma gaps_pair_iff {n x y a b c : ℕ} (hx : 0 < x) (hxy : x < y) (hy : y < n) :
    gaps n {x, y} = {a, b, c} ↔
      (n - y = a ∧ x = b ∧ y - x = c) ∨ (n - y = a ∧ x = c ∧ y - x = b) ∨
      (n - y = b ∧ x = a ∧ y - x = c) ∨ (n - y = b ∧ x = c ∧ y - x = a) ∨
      (n - y = c ∧ x = a ∧ y - x = b) ∨ (n - y = c ∧ x = b ∧ y - x = a) := by
  rw [gaps_pair hx hxy hy, tri_eq_iff]

/-! ### The six pairs -/

/-- The pairs of retained cuts of the coarsenings with gaps `{a, b, c}`. -/
def pairs6 (a b c : ℕ) : Finset (ℕ × ℕ) :=
  {(a, a + b), (a, a + c), (b, b + a), (b, b + c), (c, c + a), (c, c + b)}

lemma mem_pairs6 {a b c : ℕ} {q : ℕ × ℕ} :
    q ∈ pairs6 a b c ↔ q = (a, a + b) ∨ q = (a, a + c) ∨ q = (b, b + a) ∨ q = (b, b + c) ∨
      q = (c, c + a) ∨ q = (c, c + b) := by
  simp [pairs6]

/-- The six pairs are cuts of the coarsenings with gaps `{a, b, c}`. -/
lemma pairs6_gaps {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = N)
    {q : ℕ × ℕ} (hq : q ∈ pairs6 a b c) :
    0 < q.1 ∧ q.1 < q.2 ∧ q.2 < N ∧ gaps N {q.1, q.2} = {a, b, c} := by
  have h : 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < N := by
    rcases mem_pairs6.1 hq with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  rw [gaps_pair_iff h.1 h.2.1 h.2.2]
  rcases mem_pairs6.1 hq with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- Conversely a coarsening with two cuts and gaps `{a, b, c}` has one of the six pairs. -/
lemma mem_pairs6_of_gaps {N a b c x y : ℕ} (hx : 0 < x) (hxy : x < y) (hy : y < N)
    (hg : gaps N {x, y} = {a, b, c}) : (x, y) ∈ pairs6 a b c := by
  rw [mem_pairs6]
  simp only [Prod.mk.injEq]
  have := (gaps_pair_iff hx hxy hy).1 hg
  rcases this with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega

/-- The number of coarsenings with three gaps `{a, b, c}` is the number of the six pairs with both
cuts retained. -/
lemma mult_three {N : ℕ} {S : Finset ℕ} (hS : IsCutSet N S) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hsum : a + b + c = N) :
    mult N S {a, b, c} = ((pairs6 a b c).filter fun q => q.1 ∈ S ∧ q.2 ∈ S).card := by
  classical
  unfold mult
  symm
  refine Finset.card_bij (fun q _ => ({q.1, q.2} : Finset ℕ)) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hq6, hq1, hq2⟩ := hq
    obtain ⟨-, -, -, hg⟩ := pairs6_gaps ha hb hc hsum hq6
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, hg⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro q1 hq1 q2 hq2 heq
    rw [Finset.mem_filter] at hq1 hq2
    obtain ⟨h10, h11, h12, -⟩ := pairs6_gaps ha hb hc hsum hq1.1
    obtain ⟨h20, h21, h22, -⟩ := pairs6_gaps ha hb hc hsum hq2.1
    have e1 : q1.1 ∈ ({q2.1, q2.2} : Finset ℕ) := heq ▸ by simp
    have e2 : q1.2 ∈ ({q2.1, q2.2} : Finset ℕ) := heq ▸ by simp
    have e3 : q2.1 ∈ ({q1.1, q1.2} : Finset ℕ) := heq.symm ▸ by simp
    have e4 : q2.2 ∈ ({q1.1, q1.2} : Finset ℕ) := heq.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at e1 e2 e3 e4
    exact Prod.ext (by omega) (by omega)
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨hTS, hg⟩ := hT
    have hT' : T ⊆ Finset.Ioo 0 N := hTS.trans hS
    have hcard := card_gaps hT'
    rw [hg] at hcard
    have hT2 : T.card = 2 := by
      have : (({a, b, c} : Multiset ℕ)).card = 3 := by simp
      omega
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hT2
    have hxS : x ∈ S := hTS (by simp)
    have hyS : y ∈ S := hTS (by simp)
    have hxI := Finset.mem_Ioo.1 (hT' (by simp : x ∈ ({x, y} : Finset ℕ)))
    have hyI := Finset.mem_Ioo.1 (hT' (by simp : y ∈ ({x, y} : Finset ℕ)))
    rcases lt_or_gt_of_ne hxy with h | h
    · refine ⟨(x, y), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨mem_pairs6_of_gaps hxI.1 h hyI.2 hg, hxS, hyS⟩
    · have hg' : gaps N {y, x} = {a, b, c} := by rw [Finset.pair_comm]; exact hg
      refine ⟨(y, x), ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨mem_pairs6_of_gaps hyI.1 h hxI.2 hg', hyS, hxS⟩
      · show ({y, x} : Finset ℕ) = {x, y}
        exact Finset.pair_comm y x

/-- The bit as a product form: `bit S x * bit S y = 1` iff both are cuts. -/
lemma card_pairs6_distinct {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((pairs6 a b c).filter P).card =
      (if P (a, a + b) then 1 else 0) + (if P (a, a + c) then 1 else 0) +
      (if P (b, b + a) then 1 else 0) + (if P (b, b + c) then 1 else 0) +
      (if P (c, c + a) then 1 else 0) + (if P (c, c + b) then 1 else 0) := by
  unfold pairs6
  rw [Finset.card_filter, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  ring

lemma card_pairs6_two {a c : ℕ} (hac : a ≠ c) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((pairs6 a a c).filter P).card =
      (if P (a, a + a) then 1 else 0) + (if P (a, a + c) then 1 else 0) +
      (if P (c, c + a) then 1 else 0) := by
  have h : pairs6 a a c = {(a, a + a), (a, a + c), (c, c + a)} := by
    ext q
    simp only [mem_pairs6, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [h, Finset.card_filter, Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  ring

lemma bit_mul_eq (S : Finset ℕ) (p q : ℕ) :
    bit S p * bit S q = if p ∈ S ∧ q ∈ S then 1 else 0 := by
  unfold bit
  by_cases h1 : p ∈ S <;> by_cases h2 : q ∈ S <;> simp [h1, h2]

/-- The number of coarsenings with three distinct gaps, as bits. -/
lemma mult_three_int_distinct {N : ℕ} {S : Finset ℕ} (hS : IsCutSet N S) {a b c : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (mult N S {a, b, c} : ℤ) =
      bit S a * bit S (a + b) + bit S a * bit S (a + c) + bit S b * bit S (b + a) +
      bit S b * bit S (b + c) + bit S c * bit S (c + a) + bit S c * bit S (c + b) := by
  classical
  rw [mult_three hS ha hb hc hsum, card_pairs6_distinct hab hac hbc]
  push_cast
  simp only [bit_mul_eq]

/-- The number of coarsenings with gaps `{a, a, c}`, as bits. -/
lemma mult_three_int_two {N : ℕ} {S : Finset ℕ} (hS : IsCutSet N S) {a c : ℕ} (ha : 0 < a)
    (hc : 0 < c) (hsum : a + a + c = N) (hac : a ≠ c) :
    (mult N S {a, a, c} : ℤ) =
      bit S a * bit S (a + a) + bit S a * bit S (a + c) + bit S c * bit S (c + a) := by
  classical
  rw [mult_three hS ha ha hc hsum, card_pairs6_two hac]
  push_cast
  simp only [bit_mul_eq]

/-! ### The relation -/

/-- Eight bits: the distinct case. -/
lemma key_distinct (u v u' v' x y x' y' : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hx' : x' = 0 ∨ x' = 1) (hy' : y' = 0 ∨ y' = 1) (hxx : x ≠ x') (hyy : y ≠ y')
    (hsum : x + y = x' + y')
    (heq : u * x + u * v' + v * x + v * u' + y * v' + y * u' =
      u * x' + u * v' + v * x' + v * u' + y' * v' + y' * u') :
    u - u' = -(v - v') := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hx' with rfl | rfl <;>
    rcases hy' with rfl | rfl <;> omega

/-- Six bits: the case `i = j`. -/
lemma key_two (u u' x y x' y' : ℤ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hx' : x' = 0 ∨ x' = 1) (hy' : y' = 0 ∨ y' = 1) (hxx : x ≠ x') (hyy : y ≠ y')
    (hsum : x + y = x' + y') (heq : u * x + u * u' + y * u' = u * x' + u * u' + y' * u') :
    u - u' = -(u - u') := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hx' with rfl | rfl <;>
    rcases hy' with rfl | rfl <;> omega

/-- `eq:fold`. -/
theorem foldRelation : FoldRelation := by
  intro N F G' p h s hs i j hi hj hij hiS hjS
  have hmem : ∀ x, x ∈ switchSet N F G' ↔ 0 < x ∧ x < N ∧ ¬ (x ∈ F ↔ x ∈ G') :=
    fun x => h.mem_switchSet
  obtain ⟨hs0, hsN, hsw⟩ := (hmem s).1 hs
  have hcS : N - s ∈ switchSet N F G' := h.switch_symm hs
  obtain ⟨hc0, hcN, hcw⟩ := (hmem _).1 hcS
  -- bits agree off the switches
  have hagree : ∀ x, 0 < x → x < N → x ∉ switchSet N F G' → bit F x = bit G' x := by
    intro x hx0 hxN hx
    rw [hmem] at hx
    push Not at hx
    exact (bit_eq_iff F G' x).2 (hx hx0 hxN)
  have hiN : i < N := by omega
  have hjN : j < N := by omega
  have hnotsymm : ∀ x, x ∉ switchSet N F G' → 0 < x → x < N → N - x ∉ switchSet N F G' := by
    intro x hx hx0 hxN hh
    apply hx
    have := h.switch_symm hh
    rwa [Nat.sub_sub_self hxN.le] at this
  have hNi : N - i ∉ switchSet N F G' := hnotsymm i hiS hi hiN
  have hNj : N - j ∉ switchSet N F G' := hnotsymm j hjS hj hjN
  have hu := hagree i hi hiN hiS
  have hv := hagree j hj hjN hjS
  have hu' := hagree (N - i) (by omega) (by omega) hNi
  have hv' := hagree (N - j) (by omega) (by omega) hNj
  -- the switched pair
  have hsum2 := h.two s hs0 hsN
  have hsum2' := h.two (N - s) hc0 hcN
  rw [Nat.sub_sub_self hsN.le] at hsum2'
  have hxx : bit F s ≠ bit G' s := fun e => hsw ((bit_eq_iff F G' s).1 e)
  have hyy : bit F (N - s) ≠ bit G' (N - s) := fun e => hcw ((bit_eq_iff F G' (N - s)).1 e)
  -- three-part counts
  have hcount := h.three i j (N - s) hi hj hc0 (by omega) (by
    have hcard : (Multiset.filter (· ∈ switchSet N F G') ({i, j, N - s} : Multiset ℕ)) =
        {N - s} := by
      classical
      simp [hiS, hjS, hcS]
    rw [hcard]; simp)
  have hcne_i : i ≠ N - s := fun e => hiS (e ▸ hcS)
  have hcne_j : j ≠ N - s := fun e => hjS (e ▸ hcS)
  have e1 : i + (N - s) = N - j := by omega
  have e2 : N - s + i = N - j := by omega
  have e3 : j + (N - s) = N - i := by omega
  have e4 : N - s + j = N - i := by omega
  have e5 : j + i = s := by omega
  have hcnt0 : (mult N F {i, j, N - s} : ℤ) = mult N G' {i, j, N - s} := by exact_mod_cast hcount
  by_cases hij' : i = j
  · rw [← hij'] at hcnt0 ⊢
    have hF := mult_three_int_two h.hF hi hc0 (by omega) hcne_i
    have hG := mult_three_int_two h.hG hi hc0 (by omega) hcne_i
    have p1 : i + i = s := by omega
    have p2 : i + (N - s) = N - i := by omega
    have p3 : N - s + i = N - i := by omega
    rw [hF, hG, p1, p2, p3, ← hu, ← hu'] at hcnt0
    exact key_two _ _ _ _ _ _ (bit_cases _ _) (bit_cases _ _) (bit_cases _ _) (bit_cases _ _)
      hxx hyy hsum2 hcnt0
  · have hF := mult_three_int_distinct h.hF hi hj hc0 (by omega) hij' hcne_i hcne_j
    have hG := mult_three_int_distinct h.hG hi hj hc0 (by omega) hij' hcne_i hcne_j
    rw [hF, hG, hij, e1, e5, e3, e2, e4, ← hu, ← hv, ← hu', ← hv'] at hcnt0
    exact key_distinct _ _ _ _ _ _ _ _ (bit_cases _ _) (bit_cases _ _) (bit_cases _ _)
      (bit_cases _ _) hxx hyy hsum2 hcnt0

end SkewRibbonCuts
