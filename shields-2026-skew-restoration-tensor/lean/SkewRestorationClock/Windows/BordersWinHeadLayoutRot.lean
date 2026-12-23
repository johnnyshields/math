/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinHeadLayoutRot.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinHeadLayoutBody

/-!
# The head layout of the half-turned mates, from the flags

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and `lem:private-return`: the second reading of the mate.

`FlagCovG p w M R C a` are the word conditions of a one-cell component `[a p, a p + p + w]` of a
mate of span `M p + w` on the flags `(R, C)`; `coveredHeadAt_of_flagsG` gives `CoveredHeadAt'` at
its heads from them (the pitch, width and span being parameters), and `headLayoutG_of_flags` the
head layout from the components and `FlagFreeG` at the free heads.  The half-turn of a pair mate has
the flags `profRows_rotate`, `profCols_rotate`; `m6_rotate_headLayout`, `n6_rotate_headLayout`,
`p3_rotate_headLayout`, `q4_rotate_headLayout`, `p4_rotate_headLayout`, `p4Flip_rotate_headLayout`
check the conditions on them by `decide +kernel`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Cell

variable {n : ℕ}

/-- **The word conditions of a one-cell component `[a p, a p + (p + w)]`** of a mate of span
`M p + w`, on the flags. -/
def FlagCovG (p w M : ℕ) (R C : Finset ℕ) (a : ℕ) : Prop :=
  (∀ k < p, 1 ≤ k → ((a * p + k ∈ R ↔ k ∈ R) ∧ (a * p + k ∈ C ↔ k ∈ C))) ∧
  (∀ k < p, 1 ≤ k →
    ((a * p + (p + w) - k ∈ R ↔ M * p + w - k ∈ R) ∧
      (a * p + (p + w) - k ∈ C ↔ M * p + w - k ∈ C))) ∧
  (∀ r < w + 1, ((a * p + (p + r) ∉ R → a * p + r ∉ R) ∧ (a * p + (p + r) ∈ C → a * p + r ∈ C)))

set_option synthInstance.maxSize 1024 in
instance (p w M : ℕ) (R C : Finset ℕ) (a : ℕ) : Decidable (FlagCovG p w M R C a) := by
  unfold FlagCovG; infer_instance

/-- **`CoveredHeadAt'` at both heads of a one-cell component from the flags.** -/
theorem coveredHeadAt_of_flagsG {p w M : ℕ} (hw : w < p) (hp : 2 ≤ p) (Q : Profile n)
    (hS : Prof.span Q = M * p + w) {a : ℕ} (ha1 : 1 ≤ a) (haM : a + 1 < M)
    (h : PosCompB (profRows Q) (profCols Q) (a * p) (a * p + (p + w)))
    (hf : FlagCovG p w M (profRows Q) (profCols Q) a) {j : ℕ} (haj : a ≤ j) (hjl : j ≤ a + 1) :
    CoveredHeadAt' Q.cells p w j := by
  obtain ⟨hF, hL, hT⟩ := hf
  have h3 : (a + 2) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
  have h4 : (a + 2) * p = a * p + p + p := by ring
  have h5 : 1 * p = p := one_mul p
  have h6 : p ≤ a * p := Nat.le_mul_of_pos_left p ha1
  refine coveredHeadAt_of_mate_words Q (a := a) (p := p) (w := w) (b := a * p + (p + w))
    ((posCompB_iff _ _ _ _).1 h) (by omega) (by omega) (fun k hk1 hk2 => ?_)
    (fun k hk1 hk2 => ?_) (fun ℓ r hr hs => ?_) haj hjl
  · have e := hF k hk2 hk1
    rw [wordX_flags Q (by omega) (by omega), wordX_flags Q (by omega) (by omega),
      wordY_flags Q (by omega) (by omega), wordY_flags Q (by omega) (by omega)]
    exact ⟨by rw [if_congr e.1 rfl rfl], by rw [if_congr e.2 rfl rfl]⟩
  · have e := hL k hk2 hk1
    rw [hS, wordX_flags Q (by omega) (by omega), wordX_flags Q (by omega) (by omega),
      wordY_flags Q (by omega) (by omega), wordY_flags Q (by omega) (by omega)]
    exact ⟨by rw [if_congr e.1 rfl rfl], by rw [if_congr e.2 rfl rfl]⟩
  · have e := hT r (by omega)
    cases ℓ
    · rw [support_X_flags Q (by omega) (by omega)] at hs
      rw [support_X_flags Q (by omega) (by omega)]
      exact e.1 hs
    · rw [support_Y_flags Q (by omega) (by omega)] at hs
      rw [support_Y_flags Q (by omega) (by omega)]
      exact e.2 hs

/-- **The head layout of a mate from its flags**: the one-cell components `a ∈ A` with the word
conditions, and the selection conditions at the heads in none. -/
theorem headLayoutG_of_flags {p w M : ℕ} (hw : w < p) (hp : 2 ≤ p) (Q : Profile n)
    (hS : Prof.span Q = M * p + w) (A : Finset ℕ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a + 1 < M ∧
      PosCompB (profRows Q) (profCols Q) (a * p) (a * p + (p + w)) ∧
      FlagCovG p w M (profRows Q) (profCols Q) a)
    (hfree : ∀ j < M, 1 ≤ j → (∀ a ∈ A, ¬ (a ≤ j ∧ j ≤ a + 1)) →
      FlagFreeG p w M (profRows Q) (profCols Q) j) :
    HeadLayoutG Q.cells p w M :=
  headLayoutG_of_covered hw Q hS A (fun a ha j h1 h2 => by
    obtain ⟨a1, aM, hc, hf⟩ := hA a ha
    exact coveredHeadAt_of_flagsG hw hp Q hS a1 aM hc hf h1 h2) hfree

end SkewRestorationClock.Ribbon

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell

theorem m6_rotate_headLayout : HeadLayoutG m6Mate.rotate.cells 4 1 6 :=
  headLayoutG_of_flags (by norm_num) (by norm_num) m6Mate.rotate
    (by rw [Domino.span_rotate_eq (P := m6Mate), m6Mate_span]) {2, 4}
    (by
      rw [profRows_rotate, profCols_rotate, m6Mate_rows, m6Mate_cols, m6Mate_span]
      decide +kernel)
    (by
      rw [profRows_rotate, profCols_rotate, m6Mate_rows, m6Mate_cols, m6Mate_span]
      decide +kernel)

theorem n6_rotate_headLayout : HeadLayoutG n6Mate.rotate.cells 4 2 6 :=
  headLayoutG_of_flags (by norm_num) (by norm_num) n6Mate.rotate
    (by rw [Domino.span_rotate_eq (P := n6Mate), n6Mate_span]) {2, 4}
    (by
      rw [profRows_rotate, profCols_rotate, n6Mate_rows, n6Mate_cols, n6Mate_span]
      decide +kernel)
    (by
      rw [profRows_rotate, profCols_rotate, n6Mate_rows, n6Mate_cols, n6Mate_span]
      decide +kernel)

theorem p3_rotate_headLayout : HeadLayoutG p3Mate.rotate.cells 3 1 7 :=
  headLayoutG_of_flags (by norm_num) (by norm_num) p3Mate.rotate
    (by rw [Domino.span_rotate_eq (P := p3Mate), p3Mate_span]) {2}
    (by
      rw [profRows_rotate, profCols_rotate, p3Mate_rows, p3Mate_cols, p3Mate_span]
      decide +kernel)
    (by
      rw [profRows_rotate, profCols_rotate, p3Mate_rows, p3Mate_cols, p3Mate_span]
      decide +kernel)

theorem q4_rotate_headLayout : HeadLayoutG q4Mate.rotate.cells 4 2 4 :=
  headLayoutG_of_flags (by norm_num) (by norm_num) q4Mate.rotate
    (by rw [Domino.span_rotate_eq (P := q4Mate), q4Mate_span]) {2}
    (by
      rw [profRows_rotate, profCols_rotate, q4Mate_rows, q4Mate_cols, q4Mate_span]
      decide +kernel)
    (by
      rw [profRows_rotate, profCols_rotate, q4Mate_rows, q4Mate_cols, q4Mate_span]
      decide +kernel)

theorem p4_rotate_headLayout : HeadLayoutG p4Mate.rotate.cells 4 1 4 :=
  headLayoutG_of_flags (by norm_num) (by norm_num) p4Mate.rotate
    (by rw [Domino.span_rotate_eq (P := p4Mate), p4Mate_span]) {2}
    (by
      rw [profRows_rotate, profCols_rotate, p4Mate_rows, p4Mate_cols, p4Mate_span]
      decide +kernel)
    (by
      rw [profRows_rotate, profCols_rotate, p4Mate_rows, p4Mate_cols, p4Mate_span]
      decide +kernel)

theorem p4Flip_rotate_headLayout : HeadLayoutG p4Src.rotate.cells 4 1 4 :=
  headLayoutG_of_flags (by norm_num) (by norm_num) p4Src.rotate
    (by rw [Domino.span_rotate_eq (P := p4Src), p4Src_span]) {1}
    (by
      rw [profRows_rotate, profCols_rotate, p4Src_rows, p4Src_cols, p4Src_span]
      decide +kernel)
    (by
      rw [profRows_rotate, profCols_rotate, p4Src_rows, p4Src_cols, p4Src_span]
      decide +kernel)

end SkewRestorationClock.Windows
