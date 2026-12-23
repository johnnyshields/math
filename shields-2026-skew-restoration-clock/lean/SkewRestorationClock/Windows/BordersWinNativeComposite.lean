/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinNativeHeads

/-!
# A spanning head of a composite mate is a neutral step

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:native-pair`): "a doubly free pair with a spanning member is native in both readings".

For a profile `P` whose cells are a translate of `ω ∘ A`, a head `j` of the mate (a positive
component `[j p, j p + width]` of the flags) is cut at both ends, so the heights of `ω ∘ A` before
the window and at its last head position are one.  By `heightB_compose_private` and
`heightB_compose_head` these are the heights of the outer at `j - 1` and at `j`, so the outer step
`Y_j - X_j` is zero: the head is a neutral step `x_j = y_j` (`spanning_neutral_of_composite`).
Then it is one of the two neutral choices (`spanningHead_native_of_composite`): the lists of the
head are `slotHead` of the lists of the block `0` at the bits `(0, 0)` or `(1, 1)` (`compose_head_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip

variable {n : ℕ} {ω : MarkedInner} {p : ℕ}

/-- **A spanning head of a composite mate is a neutral step of the outer.** -/
theorem spanning_neutral_of_composite (P : Profile n) (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A)
    (hv : ∃ v, ω.compose A = translate v P.cells) {j : ℕ} (hj1 : 1 ≤ j) (hjA : j < span A)
    (hc : IsPosComp (profRows P, profCols P) (j * p) (j * p + ω.width)) :
    wordX A j = wordY A j := by
  obtain ⟨v, hv'⟩ := hv
  have hspP : Prof.span P = span A * p + ω.width :=
    prof_span_of_composite hω hp hA (eq_translate_symm hv')
  have hp0 : 0 < p := by omega
  have hap : 1 ≤ j * p := Nat.mul_pos (by omega) hp0
  have hb : j * p + ω.width < Prof.span P := by
    have : (j + 1) * p ≤ span A * p := Nat.mul_le_mul_right p hjA
    have h2 : (j + 1) * p = j * p + p := by ring
    omega
  obtain ⟨h0, -, hend⟩ := Strip.heights_of_isPosComp P ⟨v, hv'⟩ hap hb hc
  have hhead := heightB_compose_head hω hp hf hA hjA
  have hpriv := heightB_compose_private hω hp hf hA (j := j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hpriv
  have e1 : heightB A j = 1 := by rw [← hhead]; exact hend
  have e2 : heightB A (j - 1) = 1 := by rw [← hpriv]; exact h0
  have hsucc : heightB A (j - 1 + 1) = heightB A (j - 1) + (wordY A (j - 1 + 1) -
      wordX A (j - 1 + 1)) := by
    unfold heightB; exact wordHeight_succ _ _ _
  rw [show j - 1 + 1 = j by omega] at hsucc
  linarith

/-- The head lists of the words of the mate are those of the composite. -/
theorem headLists_cells_eq (P : Profile n) (hω : ω.IsLegal) (hp : ω.period = p) {A : Diagram}
    (hA : IsConnectedSkew A) {v : ℤ × ℤ} (hv : ω.compose A = translate v P.cells) {j : ℕ}
    (hj : j ≤ span A) :
    headLists (wordX P.cells) (wordY P.cells) p ω.width j =
      headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width j := by
  have hC := hω.isConnectedSkew_compose hA
  have hsp := span_compose_nat hω hp hA
  have hw := width_lt_of_legal hω hp
  have hjp : j * p ≤ span A * p := Nat.mul_le_mul_right p hj
  have hcP : IsConnectedSkew P.cells := Profile.isConnectedSkew_cells P
  have key : ∀ k, k ≤ span (ω.compose A) → wordX P.cells k = wordX (ω.compose A) k ∧
      wordY P.cells k = wordY (ω.compose A) k := fun k hk => by
    have e : P.cells = translate (-v) (ω.compose A) := eq_translate_symm hv
    rw [e]
    exact ⟨wordX_translate hC (-v) hk, wordY_translate hC (-v) hk⟩
  unfold headLists
  refine Prod.ext ?_ ?_
  · refine Finset.filter_congr fun r hr => ?_
    have := Finset.mem_range.1 hr
    rw [(key (j * p + r) (by omega)).1]
  · refine Finset.filter_congr fun r hr => ?_
    have := Finset.mem_range.1 hr
    rw [(key (j * p + r) (by omega)).2]

/-- **A spanning head of a composite mate is one of the two neutral choices.** -/
theorem spanningHead_native_of_composite (P : Profile n) (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A)
    (hv : ∃ v, ω.compose A = translate v P.cells) {j : ℕ} (hj1 : 1 ≤ j) (hjA : j < span A)
    (hc : IsPosComp (profRows P, profCols P) (j * p) (j * p + ω.width)) :
    ∃ s t : ℕ, ω.HasPhases s t ∧
      (headLists (wordX P.cells) (wordY P.cells) p ω.width j =
          slotHead ω.case s t (headLists (wordX P.cells) (wordY P.cells) p ω.width 0).1
            (headLists (wordX P.cells) (wordY P.cells) p ω.width 0).2 0 0 ∨
        headLists (wordX P.cells) (wordY P.cells) p ω.width j =
          slotHead ω.case s t (headLists (wordX P.cells) (wordY P.cells) p ω.width 0).1
            (headLists (wordX P.cells) (wordY P.cells) p ω.width 0).2 1 1) := by
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s to ℕ using hs0
  lift t to ℕ using ht0
  refine ⟨s, t, hph, ?_⟩
  obtain ⟨v, hv'⟩ := hv
  have hxy := spanning_neutral_of_composite P hω hp hf hA ⟨v, hv'⟩ hj1 hjA hc
  rw [headLists_cells_eq P hω hp hA hv' hjA.le, headLists_cells_eq P hω hp hA hv' (Nat.zero_le _),
    compose_head_eq hω hp hf hph hA hjA.le]
  have hbin := (closedWord_wordX_wordY hA).binary_le (k := j) hjA.le
  rw [hxy]
  rcases hbin.2 with h | h
  · left; rw [h]
  · right; rw [h]

end SkewRestorationClock.Windows
