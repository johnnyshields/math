/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Positions
import SkewRibbonCuts.LiftInner

/-!
# Computing with the graphs `H_t` on concrete words

Support for `SkewRibbonCuts.Examples`, the worked examples of `shields-2026-skew-ribbon-cuts.tex`.

`Reach A t a b` (classical connectedness in the graph on `{0, …, t}`) is computed by `t + 1` rounds
of closure from `a` (`reachC`, `reach_iff_reachC`), and the births by the same recursion as
`births` with `reachC` in place of `Reach` (`birthsC`, `births_eq_birthsC`).  On concrete words the
facts about births and classes (`finest_iff_birthsC`) are then decided by the kernel
(`decide +kernel`, no native code).  Words are lists of bits, `wordCuts w = {i | w_i = 1}`; a word of
length `n - 1` has weight `n`.  Inventories of concrete words are decided through the multiset of
gap lengths over all coarsenings (`G_eq_of_gaps`).
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

namespace Examples

/-- One step of the closure of `S` in the graph on `{0, …, t}` with edge distances `A`. -/
def reachStep (A : Finset ℕ) (t : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S ∪ (range (t + 1)).filter fun b => ∃ c ∈ S, ∃ d ∈ A, c + d = b ∨ b + d = c

/-- The points of `{0, …, t}` joined to `a` in the graph with edge distances `A`, by `t + 1`
rounds of closure. -/
def reachC (A : Finset ℕ) (t a : ℕ) : Finset ℕ := (reachStep A t)^[t + 1] {a}

lemma subset_reachStep (A : Finset ℕ) (t : ℕ) (S : Finset ℕ) : S ⊆ reachStep A t S :=
  Finset.subset_union_left

lemma iter_le (A : Finset ℕ) (t a : ℕ) (ha : a ≤ t) :
    ∀ k, (reachStep A t)^[k] {a} ⊆ range (t + 1) := by
  intro k
  induction k with
  | zero => simpa using Nat.lt_succ_of_le ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ih h
    · exact (Finset.mem_filter.1 h).1

lemma sound (A : Finset ℕ) (t a : ℕ) (ha : a ≤ t) :
    ∀ k b, b ∈ (reachStep A t)^[k] {a} → Reach A t a b := by
  intro k
  induction k with
  | zero => intro b hb; simp at hb; subst hb; exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro b hb
    rw [Function.iterate_succ_apply'] at hb
    rcases Finset.mem_union.1 hb with h | h
    · exact ih b h
    · obtain ⟨hb1, c, hc, d, hd, hcd⟩ := Finset.mem_filter.1 h
      have hct : c ≤ t := Nat.lt_succ_iff.1 (mem_range.1 (iter_le A t a ha k hc))
      exact (ih c hc).tail ⟨hct, Nat.lt_succ_iff.1 (mem_range.1 hb1), d, hd, hcd⟩

lemma stable (A : Finset ℕ) (t a : ℕ) (ha : a ≤ t) :
    reachStep A t ((reachStep A t)^[t + 1] {a}) = (reachStep A t)^[t + 1] {a} := by
  have key : ∀ k ≤ t + 1, reachStep A t ((reachStep A t)^[k] {a}) = (reachStep A t)^[k] {a} ∨
      k + 1 ≤ ((reachStep A t)^[k] {a}).card := by
    intro k
    induction k with
    | zero => intro _; right; simp
    | succ k ih =>
      intro hk
      rcases ih (by omega) with h | h
      · left
        rw [Function.iterate_succ_apply', h, h]
      · by_cases heq : reachStep A t ((reachStep A t)^[k] {a}) = (reachStep A t)^[k] {a}
        · left
          rw [Function.iterate_succ_apply', heq, heq]
        · right
          rw [Function.iterate_succ_apply']
          have hss : (reachStep A t)^[k] {a} ⊂ reachStep A t ((reachStep A t)^[k] {a}) :=
            Finset.ssubset_iff_subset_ne.2 ⟨subset_reachStep _ _ _, fun h' => heq h'.symm⟩
          have := Finset.card_lt_card hss
          omega
  rcases key (t + 1) le_rfl with h | h
  · exact h
  · have := Finset.card_le_card (iter_le A t a ha (t + 1))
    simp only [card_range] at this
    omega

lemma mem_iter_self (A : Finset ℕ) (t a : ℕ) : ∀ k, a ∈ (reachStep A t)^[k] {a} := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact Finset.mem_union_left _ ih

lemma complete (A : Finset ℕ) (t a : ℕ) (ha : a ≤ t) {b : ℕ} (h : Reach A t a b) :
    b ∈ reachC A t a := by
  induction h with
  | refl => exact mem_iter_self A t a _
  | @tail c b _ hstep ih =>
    obtain ⟨hct, hbt, d, hd, hcd⟩ := hstep
    have hfix := stable A t a ha
    have : b ∈ reachStep A t ((reachStep A t)^[t + 1] {a}) :=
      Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hbt),
        c, ih, d, hd, hcd⟩)
    rw [hfix] at this
    exact this

/-- For `a ≤ t` the points joined to `a` are the closure `reachC`. -/
lemma reach_iff_reachC (A : Finset ℕ) {t a : ℕ} (ha : a ≤ t) (b : ℕ) :
    Reach A t a b ↔ b ∈ reachC A t a :=
  ⟨complete A t a ha, sound A t a ha _ b⟩

/-- The births, computed with the closure `reachC` instead of the classical connectedness. -/
def birthsC (P Q : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | t + 1 =>
    if t + 1 ∉ reachC (birthsC P Q t) (t + 1) 0 ∧
        ((t + 1 ∈ P ↔ t + 1 ∉ Q) ∨ ∃ s ∈ birthsC P Q t, (t + 1 - s ∈ P ↔ t + 1 ∉ P))
    then insert (t + 1) (birthsC P Q t) else birthsC P Q t

open Classical in
lemma births_eq_birthsC (P Q : Finset ℕ) : ∀ t, births P Q t = birthsC P Q t := by
  intro t
  induction t with
  | zero => rw [births_zero]; rfl
  | succ t ih =>
    unfold birthsC
    rw [births]
    have hiff : ¬ Reach (births P Q t) (t + 1) 0 (t + 1) ↔ t + 1 ∉ reachC (birthsC P Q t) (t + 1) 0 := by
      rw [ih, reach_iff_reachC _ (Nat.zero_le _)]
    simp only [ih]
    refine if_congr ?_ rfl rfl
    rw [ih] at hiff
    exact and_congr hiff Iff.rfl

lemma finest_iff_birthsC (P Q : Finset ℕ) {t a : ℕ} (ha : a ≤ t) (b : ℕ) :
    finest P Q t a b ↔ b ∈ reachC (birthsC P Q t) t a := by
  unfold finest
  rw [births_eq_birthsC, reach_iff_reachC _ ha]

/-- The cut set of a word `w₁ … w_{n-1}`: the positions `i` with `w_i = 1`. -/
def wordCuts (w : List ℕ) : Finset ℕ := (Finset.Icc 1 w.length).filter fun i => w.getD (i - 1) 0 = 1

instance decidableIsCutSet (n : ℕ) (S : Finset ℕ) : Decidable (IsCutSet n S) :=
  inferInstanceAs (Decidable (S ⊆ Finset.Ioo 0 n))

instance decidableIsGap (n : ℕ) (T : Finset ℕ) (a j : ℕ) : Decidable (IsGap n T a j) :=
  inferInstanceAs (Decidable (0 < j ∧ (a = 0 ∨ a ∈ T) ∧ (a + j = n ∨ a + j ∈ T) ∧
    ∀ y ∈ T, ¬ (a < y ∧ y < a + j)))

/-- Equal multisets of gap lengths over all coarsenings give equal inventories. -/
lemma G_eq_of_gaps {n : ℕ} {S S' : Finset ℕ}
    (h : S.powerset.val.map (gaps n) = S'.powerset.val.map (gaps n)) : G n S = G n S' := by
  unfold G
  change (S.powerset.val.map fun T => ((gaps n T).map hgen).prod).sum =
    (S'.powerset.val.map fun T => ((gaps n T).map hgen).prod).sum
  have e : ∀ S : Finset ℕ, (S.powerset.val.map fun T => ((gaps n T).map hgen).prod) =
      (S.powerset.val.map (gaps n)).map fun m => (m.map hgen).prod := by
    intro S; rw [Multiset.map_map]; rfl
  rw [e, e, h]

/-- If the classes of `0` in `H_{n-1}` are `0, m, …` with `m` the least positive point joined to `0`,
the greatest common inner weight is `m`. -/
lemma commonInnerWeight_eq_of {n : ℕ} {P Q : Finset ℕ} (h : PositionHyp n P Q) (m : ℕ) (hm : 0 < m)
    (hmn : m ≤ n - 1) (h1 : finest P Q (n - 1) 0 m)
    (h2 : ∀ k, 0 < k → k < m → ¬ finest P Q (n - 1) 0 k) : commonInnerWeight n P Q = m := by
  have hres := finest_residues h
  have hd : commonInnerWeight n P Q ∣ m := by
    have := (hres 0 (Nat.zero_le _) m hmn).1 h1
    exact (Nat.modEq_zero_iff_dvd.1 this.symm)
  by_contra hne
  have hlt : commonInnerWeight n P Q < m := lt_of_le_of_ne (Nat.le_of_dvd hm hd) hne
  have hpos : 0 < commonInnerWeight n P Q := by
    rcases Nat.eq_zero_or_pos (commonInnerWeight n P Q) with h0 | h0
    · rw [h0] at hd; exact absurd (Nat.eq_zero_of_zero_dvd hd) (by omega)
    · exact h0
  apply h2 _ hpos hlt
  exact (hres 0 (Nat.zero_le _) _ (by omega)).2 (by
    exact (Nat.modEq_zero_iff_dvd.2 (dvd_refl _)).symm)

end Examples

end SkewRibbonCuts
