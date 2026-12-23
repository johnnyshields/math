/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinOrientation.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinInnerEnds

/-!
# The inner of the mate from the individual inputs of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Every such source product is `U_E U_{E^*}` to this order by the extreme windows of
the composition."

The chain compares the inputs of the occurrences of the mate with those of the mate
(`uAgreeBelow_cell`) and the products of the ends of the source with those of the matched borders.
The step from the product `U_E U_{E^*}` to the individual input is the named input

`OrientationAgree p P₁ P₂ := UAgreeBelow p P₁ P₂ ∨ UAgreeBelow p P₁ P₂.rotate`:

the forward and turned inputs of the source agree below `p` with those of the mate, or with those of
its half-turn (the paired product `G = U^* U` is symmetric under the half-turn, which swaps `U` and
`U^*`).  `InnerWords.of_uAgree` transfers the inner of the source, a row strip `ω ∘ R`, to the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Domino SkewRestorationClock.Strip

variable {n n' : ℕ}

/-- **The inputs of the source agree with those of the mate, in one of the two orientations.** -/
def OrientationAgree (p : ℕ) (P₁ : Profile n) (P₂ : Profile n') : Prop :=
  UAgreeBelow p P₁ P₂ ∨ UAgreeBelow p P₁ P₂.rotate

/-- **The inner transfers along the agreement of the inputs.**  If `K` is the inner of `A.cells`
(span `N p + w`) and the inputs of `A` and `P` agree below `p`, `w < p`, then `K` is the inner of
`P.cells` (span `M p + w`). -/
theorem InnerWords.of_uAgree {A : Profile n} {P : Profile n'} {p N M w : ℕ} {K : Diagram}
    (hU : UAgreeBelow p A P) (hwp : w < p) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hsA : Prof.span A = N * p + w) (hsP : Prof.span P = M * p + w)
    (hA : InnerWords p N w A.cells K) : InnerWords p M w P.cells K := by
  have hp0 : 0 < p := by omega
  have hNp : p ≤ N * p := Nat.le_mul_of_pos_left p hN
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p hM
  have hE : EndSelAgree A P (p - 1) :=
    endSelAgree_of_uAgree (p := p) (w := p - 1) (by omega) (by omega) (by omega) hU
  intro k hk
  have a := hA k hk
  rcases Nat.lt_or_ge k p with hkp | hkp
  · simp only [innerSel_lt hkp] at a ⊢
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [wordX_zero, wordY_zero] at a ⊢
      exact ⟨a.1, a.2⟩
    · have b := hE.words_first (by omega) (by omega) (k := k) (by omega)
      exact ⟨a.1.trans b.1, a.2.trans b.2⟩
  · simp only [innerSel_ge hkp] at a ⊢
    have b := hE.words_last (by omega) (by omega) (k := p + w - k) (by omega)
    have e1 : (N - 1) * p + k = Prof.span A - (p + w - k) := by
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_mul, one_mul] at hsA
      omega
    have e2 : (M - 1) * p + k = Prof.span P - (p + w - k) := by
      obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_mul, one_mul] at hsP
      omega
    rw [e1] at a
    rw [e2]
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩

/-- **The inner of the mate from the orientation of the inputs of the source.**  The inner of the
source (`InnerWords p N w P₁.cells K`) is the inner of the mate or of its half-turn. -/
theorem innerWords_of_orientation {P₁ : Profile n} {P₂ : Profile n'} {p N M w : ℕ} {K : Diagram}
    (h : OrientationAgree p P₁ P₂) (hwp : w < p) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hs₁ : Prof.span P₁ = N * p + w) (hs₂ : Prof.span P₂ = M * p + w)
    (hA : InnerWords p N w P₁.cells K) :
    InnerWords p M w P₂.cells K ∨ InnerWords p M w P₂.rotate.cells K := by
  rcases h with h | h
  · exact Or.inl (InnerWords.of_uAgree h hwp hN hM hs₁ hs₂ hA)
  · exact Or.inr (InnerWords.of_uAgree h hwp hN hM hs₁ (by rw [span_rotate_eq, hs₂]) hA)

end SkewRestorationClock.Windows
