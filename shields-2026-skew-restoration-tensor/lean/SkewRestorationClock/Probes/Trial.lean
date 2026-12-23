/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Trial.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.TrialWord
import SkewRestorationClock.Probes.CompositeLow
import SkewRestorationClock.Strip.WordsPrivate
import SkewRestorationClock.Probes.FreeBetween

/-!
# The trial `T_K` is a composite, and it has the whole large blocks of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»: "The trial through `K`
therefore has precisely the same whole large blocks as `H`."

For a layout of coarse children `D i` on the disjoint intervals `[a i, a i + span (D i)]`
(`TrialLayout`) and a legal mark `ω` of period `p` and width `w`, the trial is the composite
`T_K = ω.compose (trialOuter r M a D)` of the outer of the coarse word `trialY`, `trialX`
(`trialClosedWord`, `trialOuter_words`), of span `M p + w`.

* `compose_head_words_agree`: the words of two composites on the head `[j p, j p + w]` of the block `j`
  and on the head `[k p, k p + w]` of the block `k` agree when the outer words agree at `j` and `k`
  (the head is the head of the block zero with the two slots reset to the outer bits);
* `compose_private_agree`: the private phases `w < r < p` of every block carry the words of the inner;
* `trial_words_large`: on the whole large interval `[a i p, (a i + l) p + w]` of the child `i` the trial
  has the words of the composite `ω.compose (D i)` (offset `a i p`);
* `trial_words_eq_mate`: so the trial has the words of any diagram `H` whose large block at `a i p` is
  that composite.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Ribbon

variable {ω : MarkedInner} {s t p : ℕ}

theorem eq_of_binary_iff {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (h : a = 1 ↔ b = 1) :
    a = b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all

/-- **The head of a composite is determined by the outer bits at its block.** -/
theorem compose_head_words_agree (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {j k r : ℕ} (hj : j ≤ span A) (hk : k ≤ span B) (hx : wordX A j = wordX B k)
    (hy : wordY A j = wordY B k) (hr : r ≤ ω.width) :
    wordX (ω.compose A) (j * p + r) = wordX (ω.compose B) (k * p + r) ∧
      wordY (ω.compose A) (j * p + r) = wordY (ω.compose B) (k * p + r) := by
  have hh : headListsOf (ω.compose A) p ω.width j = headListsOf (ω.compose B) p ω.width k := by
    unfold headListsOf
    rw [compose_head_eq hω hp hf hph hA hj, compose_head_eq hω hp hf hph hB hk,
      headLists_zero_compose_eq hω hp hf hph hA hB, hx, hy]
  have hCA := hω.isConnectedSkew_compose hA
  have hCB := hω.isConnectedSkew_compose hB
  have hsA := span_compose_nat hω hp hA
  have hsB := span_compose_nat hω hp hB
  have h1 : j * p ≤ span A * p := Nat.mul_le_mul_right p hj
  have h2 : k * p ≤ span B * p := Nat.mul_le_mul_right p hk
  have e1 : r ∈ (headListsOf (ω.compose A) p ω.width j).1 ↔
      r ∈ (headListsOf (ω.compose B) p ω.width k).1 := by rw [hh]
  have e2 : r ∈ (headListsOf (ω.compose A) p ω.width j).2 ↔
      r ∈ (headListsOf (ω.compose B) p ω.width k).2 := by rw [hh]
  rw [mem_headListsOf_fst, mem_headListsOf_fst] at e1
  rw [mem_headListsOf_snd, mem_headListsOf_snd] at e2
  have bA := (closedWord_wordX_wordY hCA).binary_le (k := j * p + r) (by omega)
  have bB := (closedWord_wordX_wordY hCB).binary_le (k := k * p + r) (by omega)
  exact ⟨eq_of_binary_iff bA.1 bB.1 (by simpa [hr] using e1),
    eq_of_binary_iff bA.2 bB.2 (by simpa [hr] using e2)⟩

/-- **The private phases of a block of a composite carry the words of the inner.** -/
theorem compose_private_agree (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {j k r : ℕ} (hj : j < span A) (hk : k < span B) (hr1 : ω.width < r) (hr2 : r < p) :
    wordX (ω.compose A) (j * p + r) = wordX (ω.compose B) (k * p + r) ∧
      wordY (ω.compose A) (j * p + r) = wordY (ω.compose B) (k * p + r) := by
  obtain ⟨a1, a2⟩ := privateWindowWords_compose hω hp hf hph hA hj r hr1 hr2
  obtain ⟨b1, b2⟩ := privateWindowWords_compose hω hp hf hph hB hk r hr1 hr2
  exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩

variable {r M : ℕ} {a : ℕ → ℕ} {D : ℕ → Diagram}

/-- **The trial has the words of the large composite of each child**: on `[a i p, (a i + l) p + w]`,
`l = span (D i)`, the words of `ω.compose (trialOuter r M a D)` at `a i p + j` are those of
`ω.compose (D i)` at `j`. -/
theorem trial_words_large (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hlay : TrialLayout r M a D) {i : ℕ} (hi : i < r) {j : ℕ}
    (hj : j ≤ span (D i) * p + ω.width) :
    wordX (ω.compose (trialOuter r M a D)) (a i * p + j) = wordX (ω.compose (D i)) j ∧
      wordY (ω.compose (trialOuter r M a D)) (a i * p + j) = wordY (ω.compose (D i)) j := by
  have hp0 : 0 < p := by omega
  have hw := width_lt_of_legal hω hp
  have hA := trialOuter_connected hlay
  have hspan := trialOuter_span hlay
  have hDi := hlay.conn i hi
  obtain ⟨q, ρ, hj', hρ⟩ : ∃ q ρ, j = q * p + ρ ∧ ρ < p :=
    ⟨j / p, j % p, by have := Nat.div_add_mod j p; rw [Nat.mul_comm] at this; omega,
      Nat.mod_lt _ hp0⟩
  subst hj'
  have hq : q ≤ span (D i) := by
    by_contra hcon
    have h1 : (span (D i) + 1) * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (span (D i) + 1) * p = span (D i) * p + p := by ring
    omega
  have hfin := hlay.fin i hi
  have e : a i * p + (q * p + ρ) = (a i + q) * p + ρ := by ring
  have hx' : wordX (trialOuter r M a D) (a i + q) = wordX (D i) q ∧
      wordY (trialOuter r M a D) (a i + q) = wordY (D i) q := by
    obtain ⟨u, v⟩ := trialOuter_words hlay (k := a i + q) (by omega)
    rw [u, v, trialX_of_mem hlay hi (by omega) (by omega),
      trialY_of_mem hlay hi (by omega) (by omega), Nat.add_sub_cancel_left]
    exact ⟨rfl, rfl⟩
  rw [e]
  by_cases hρw : ρ ≤ ω.width
  · exact compose_head_words_agree hω hp hf hph hA hDi (by omega) hq hx'.1 hx'.2 hρw
  · have hlt : q < span (D i) := by
      by_contra hcon
      have h1 : q = span (D i) := by omega
      rw [h1] at hj
      omega
    exact compose_private_agree hω hp hf hph hA hDi (j := a i + q) (k := q) (by omega) hlt
      (by omega) hρ

/-- **The trial has precisely the same whole large blocks as the mate**: when the mate's words at
`a i p + j`, `1 ≤ j ≤ l p + w`, are those of the composite of its child `i`. -/
theorem trial_words_eq_mate (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hlay : TrialLayout r M a D) {H : Diagram}
    (hmate : ∀ i, i < r → ∀ j, 1 ≤ j → j ≤ span (D i) * p + ω.width →
      wordX H (a i * p + j) = wordX (ω.compose (D i)) j ∧
        wordY H (a i * p + j) = wordY (ω.compose (D i)) j)
    {i : ℕ} (hi : i < r) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ span (D i) * p + ω.width) :
    wordX (ω.compose (trialOuter r M a D)) (a i * p + j) = wordX H (a i * p + j) ∧
      wordY (ω.compose (trialOuter r M a D)) (a i * p + j) = wordY H (a i * p + j) := by
  obtain ⟨t1, t2⟩ := trial_words_large hω hp hf hph hlay hi hj
  obtain ⟨m1, m2⟩ := hmate i hi j hj1 hj
  exact ⟨t1.trans m1.symm, t2.trans m2.symm⟩

/-- The trial is a composite of span `M p + w`. -/
theorem trial_span (hω : ω.IsLegal) (hp : ω.period = p) (hlay : TrialLayout r M a D) :
    span (ω.compose (trialOuter r M a D)) = M * p + ω.width := by
  rw [span_compose_nat hω hp (trialOuter_connected hlay), trialOuter_span hlay]

end SkewRestorationClock.Probes
