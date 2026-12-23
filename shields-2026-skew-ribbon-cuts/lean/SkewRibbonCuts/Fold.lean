/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.CommonInnerAux

/-!
# The profile word of two Schur-equivalent ribbons

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `lem:fold` (`sec:sampling`): the statement, and its
reduction to two statements proved in `SkewRibbonCuts.FoldCount` and `SkewRibbonCuts.FoldCore`.

For ribbons `F, G'` of weight `N` with equal two-part counts (`eq:reflected-sums`), `G'` not
`F` or `F*`, `G'` agreeing with `F` at the first asymmetric step `p` of `F`, and equal counts for
the triples with exactly one switched length, there are a divisor `d` of `gcd(N, S)`, `S` the
switches, `d ≥ 2p + 1`, and an odd word `γ` on `ℤ/dℤ` of least period `d` with
`F_i = G'_i` and `F_i - F_{N-i} = γ_{i mod d}` for `d ∤ i` (`FoldStatement`).

The proof in the paper has two parts.  `FoldRelation` is the counting step (`eq:fold`): for a
switch `s` and `i + j = s` with `i, j` not switches, the colors `F_i - F_{N-i}` and
`F_j - F_{N-j}` are opposite.  `FoldCore` is the combinatorial step: an odd `{-1,0,1}`-word that
vanishes at the switches and satisfies the relation is periodic modulo a divisor `d` of
`gcd(N, S)`, with `d ≥ 2p + 1` and `d` its least period.  `foldStatement_of_parts` derives
`FoldStatement` from the two; `SkewRibbonCuts.FoldFull` assembles `fold_statement`.

Sorry-free: `FoldRelation` and `FoldCore` are definitions of `Prop`, proved elsewhere.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

open Classical in
/-- The switches of `F, G'`: the positions where the words differ. -/
noncomputable def switchSet (N : ℕ) (F G' : Finset ℕ) : Finset ℕ :=
  (Finset.Ioo 0 N).filter fun i => ¬ (i ∈ F ↔ i ∈ G')

/-- The hypotheses of `lem:fold`, for the reading `G'` of the second ribbon that agrees with `F` at
the first asymmetric step `p`: equal two-part counts (`eq:reflected-sums`), `G' ∉ {F, F*}`, and
equal counts of the coarsenings with three gaps `{a, b, c}` when exactly one of `a, b, c` is a
switch.  (The counts for `G` and `G*` are the same.) -/
structure FoldHyp (N : ℕ) (F G' : Finset ℕ) (p : ℕ) : Prop where
  hF : IsCutSet N F
  hG : IsCutSet N G'
  asym : IsFirstAsym N F p
  agree_p : p ∈ G' ↔ p ∈ F
  two : ∀ i, 0 < i → i < N → bit F i + bit F (N - i) = bit G' i + bit G' (N - i)
  neF : G' ≠ F
  neR : G' ≠ revCuts N F
  three : ∀ a b c, 0 < a → 0 < b → 0 < c → a + b + c = N →
    (Multiset.filter (· ∈ switchSet N F G') {a, b, c}).card = 1 →
      mult N F {a, b, c} = mult N G' {a, b, c}

/-- The conclusion of `lem:fold`. -/
def FoldConcl (N : ℕ) (F G' : Finset ℕ) (p : ℕ) : Prop :=
  ∃ d : ℕ, d ∣ N ∧ (∀ s ∈ switchSet N F G', d ∣ s) ∧ 2 * p + 1 ≤ d ∧
    ∃ γ : ZMod d → ℤ, (∀ r, γ (-r) = - γ r) ∧ (∀ r, γ r = 0 ∨ γ r = 1 ∨ γ r = -1) ∧ γ 0 = 0 ∧
      (∀ e : ℕ, 0 < e → e < d → ∃ r, γ (r + e) ≠ γ r) ∧
      ∀ i, 0 < i → i < N → ¬ d ∣ i →
        (i ∈ F ↔ i ∈ G') ∧ bit F i - bit F (N - i) = γ (i : ZMod d)

/-- `lem:fold`. -/
def FoldStatement : Prop :=
  ∀ (N : ℕ) (F G' : Finset ℕ) (p : ℕ), FoldHyp N F G' p → FoldConcl N F G' p

/-- `eq:fold`: for a switch `s` and `i + j = s` with `i, j` not switches, the colors
`F_i - F_{N-i}` and `F_j - F_{N-j}` are opposite. -/
def FoldRelation : Prop :=
  ∀ (N : ℕ) (F G' : Finset ℕ) (p : ℕ), FoldHyp N F G' p →
    ∀ s ∈ switchSet N F G', ∀ i j, 0 < i → 0 < j → i + j = s → i ∉ switchSet N F G' →
      j ∉ switchSet N F G' →
        bit F i - bit F (N - i) = -(bit F j - bit F (N - j))

/-- The combinatorial core of `lem:fold`: an odd word with values in `{-1, 0, 1}` that vanishes
at the switches, satisfies the relation `eq:fold`, and is first nonzero at `p` below the least
switch, is periodic modulo a divisor `d ≥ 2p + 1` of `gcd(N, S)` off the `d`-grid, and `d` is its
least period. -/
def FoldCore : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ) (τ : ℕ → ℤ) (p : ℕ), S.Nonempty →
    (∀ s ∈ S, 0 < s ∧ s < N) → (∀ s ∈ S, N - s ∈ S) →
    (∀ i, 0 < i → i < N → τ i = 0 ∨ τ i = 1 ∨ τ i = -1) →
    (∀ i, 0 < i → i < N → τ (N - i) = - τ i) → (∀ s ∈ S, τ s = 0) →
    (∀ s ∈ S, ∀ i j, 0 < i → 0 < j → i + j = s → i ∉ S → j ∉ S → τ i = - τ j) →
    (0 < p ∧ p < N ∧ τ p ≠ 0 ∧ ∀ i, 0 < i → i < p → τ i = 0) → (∀ s ∈ S, p < s) →
      ∃ d : ℕ, d ∣ N ∧ (∀ s ∈ S, d ∣ s) ∧ 2 * p + 1 ≤ d ∧
        ∃ γ : ZMod d → ℤ, (∀ r, γ (-r) = - γ r) ∧ (∀ r, γ r = 0 ∨ γ r = 1 ∨ γ r = -1) ∧
          γ 0 = 0 ∧ (∀ e : ℕ, 0 < e → e < d → ∃ r, γ (r + e) ≠ γ r) ∧
          ∀ i, 0 < i → i < N → ¬ d ∣ i → τ i = γ (i : ZMod d)

namespace FoldHyp

variable {N : ℕ} {F G' : Finset ℕ} {p : ℕ}

lemma mem_switchSet (_h : FoldHyp N F G' p) {i : ℕ} :
    i ∈ switchSet N F G' ↔ 0 < i ∧ i < N ∧ ¬ (i ∈ F ↔ i ∈ G') := by
  classical
  unfold switchSet
  rw [Finset.mem_filter, Finset.mem_Ioo]
  tauto

/-- The switches are symmetric under `i ↦ N - i`. -/
lemma switch_symm (h : FoldHyp N F G' p) {i : ℕ} (hi : i ∈ switchSet N F G') :
    N - i ∈ switchSet N F G' := by
  rw [mem_switchSet h] at hi ⊢
  obtain ⟨h0, hN, hne⟩ := hi
  refine ⟨by omega, by omega, fun hh => hne ?_⟩
  have h2 := h.two i h0 hN
  rw [← bit_eq_iff] at hh ⊢
  rcases bit_cases F i with a | a <;> rcases bit_cases G' i with b | b <;>
    rcases bit_cases F (N - i) with c | c <;> rcases bit_cases G' (N - i) with e | e <;>
    simp_all

/-- The first switch is above the first asymmetric step. -/
lemma lt_switch (h : FoldHyp N F G' p) {s : ℕ} (hs : s ∈ switchSet N F G') : p < s := by
  rw [mem_switchSet h] at hs
  obtain ⟨h0, hN, hne⟩ := hs
  by_contra hlt
  have hp := h.asym
  by_cases hsp : s = p
  · subst hsp; exact hne h.agree_p.symm
  · have hsl : s < p := by omega
    have hsym := hp.2.2.2 s h0 hsl
    apply hne
    have h2 := h.two s h0 hN
    rw [← bit_eq_iff]
    have hFF : bit F s = bit F (N - s) := by unfold bit; by_cases h1 : s ∈ F <;> simp_all
    rcases bit_cases F s with a | a <;> rcases bit_cases G' s with b | b <;>
      rcases bit_cases G' (N - s) with e | e <;> omega

end FoldHyp

open Classical in
/-- `lem:fold` follows from the counting step and the combinatorial core. -/
theorem foldStatement_of_parts (hrel : FoldRelation) (hcore : FoldCore) : FoldStatement := by
  intro N F G' p h
  set S := switchSet N F G' with hS
  set τ : ℕ → ℤ := fun i => if i ∈ S then 0 else bit F i - bit F (N - i) with hτ
  have hmemS : ∀ i, i ∈ S ↔ 0 < i ∧ i < N ∧ ¬ (i ∈ F ↔ i ∈ G') := fun i => h.mem_switchSet
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply h.neF
    ext x
    by_cases hx : 0 < x ∧ x < N
    · have : x ∉ S := by rw [hemp]; simp
      rw [hmemS] at this
      push Not at this
      exact (this hx.1 hx.2).symm
    · constructor
      · intro hx'; exact absurd (Finset.mem_Ioo.1 (h.hG hx')) hx
      · intro hx'; exact absurd (Finset.mem_Ioo.1 (h.hF hx')) hx
  have hτ_in : ∀ i, 0 < i → i < N → τ i = 0 ∨ τ i = 1 ∨ τ i = -1 := by
    intro i _ _
    simp only [hτ]
    split_ifs
    · left; rfl
    · rcases bit_cases F i with a | a <;> rcases bit_cases F (N - i) with b | b <;>
        simp [a, b]
  have hτ_odd : ∀ i, 0 < i → i < N → τ (N - i) = - τ i := by
    intro i hi hN
    simp only [hτ]
    have hiff : N - i ∈ S ↔ i ∈ S := by
      constructor
      · intro hh
        have := h.switch_symm hh
        rwa [Nat.sub_sub_self hN.le] at this
      · exact h.switch_symm
    by_cases hiS : i ∈ S
    · rw [ite_eq_left hiS, ite_eq_left (hiff.2 hiS)]; simp
    · rw [ite_eq_right hiS, ite_eq_right (fun hh => hiS (hiff.1 hh)), Nat.sub_sub_self hN.le]; ring
  have hτ_S : ∀ s ∈ S, τ s = 0 := fun s hs => by simp only [hτ, ite_eq_left hs]
  have hfold : ∀ s ∈ S, ∀ i j, 0 < i → 0 < j → i + j = s → i ∉ S → j ∉ S → τ i = - τ j := by
    intro s hs i j hi hj hij hiS hjS
    simp only [hτ, ite_eq_right hiS, ite_eq_right hjS]
    exact hrel N F G' p h s hs i j hi hj hij hiS hjS
  have hp : 0 < p ∧ p < N ∧ τ p ≠ 0 ∧ ∀ i, 0 < i → i < p → τ i = 0 := by
    obtain ⟨hp0, hpN, hpa, hpb⟩ := h.asym
    have hpS : p ∉ S := by
      rw [hmemS]; push Not; intro _ _; exact h.agree_p.symm
    refine ⟨hp0, hpN, ?_, ?_⟩
    · simp only [hτ, ite_eq_right hpS]
      unfold bit
      by_cases h1 : p ∈ F <;> by_cases h2 : N - p ∈ F <;> simp_all
    · intro i hi hip
      simp only [hτ]
      split_ifs with hiS
      · rfl
      · unfold bit
        have := hpb i hi hip
        by_cases h1 : i ∈ F <;> by_cases h2 : N - i ∈ F <;> simp_all
  obtain ⟨d, hdN, hdS, hd, γ, hodd, hval, h0, hper, hτγ⟩ := hcore N S τ p hne
    (fun s hs => by have := (hmemS s).1 hs; exact ⟨this.1, this.2.1⟩)
    (fun s hs => h.switch_symm hs) hτ_in hτ_odd hτ_S hfold hp (fun s hs => h.lt_switch hs)
  refine ⟨d, hdN, hdS, hd, γ, hodd, hval, h0, hper, fun i hi hiN hdi => ?_⟩
  have hiS : i ∉ S := fun hh => hdi (hdS i hh)
  have := hτγ i hi hiN hdi
  simp only [hτ, ite_eq_right hiS] at this
  refine ⟨?_, this⟩
  rw [hmemS] at hiS
  push Not at hiS
  exact hiS hi hiN

end SkewRibbonCuts
