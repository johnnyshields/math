/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.CoarseLayout
import SkewRestorationClock.Grid.CoarseIndependent
import SkewRestorationClock.Grid.StripCut

/-!
# The truncated coarse square from the children of the coarse word

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`, proof; `lem:calibration`, proof): the coarse square through a position consists of
whole coarse children and neutral sites.

`coarseNonsingular_of_layout`: let `bk` be a monotone block index on positions.  If every block is
empty, a neutral site (`Y = X = {a}`, one unknown and one equation, with `c_0 ≠ 0`), or a coarse
child placed at an offset `a` (the flags are those of a profile `P` shifted by `a`), then the square
is nonsingular for the independent coarse letters `c = coarseLetters φ`, `φ` injective
(`coarseNonsingular_of_blocks`, `CoarseNonsingular.shift`, `coarseNonsingular_of_injective`).
`block_of_child`, `block_of_site_both`, `block_of_site_none` identify the blocks of the flags of the
coarse word (`Y_A`, `X_A`) as a child's shifted flags (`flags_eq_of_child`), a neutral site with both
flags (`1 × 1`) and a site with none (empty).  The layout (which block index, which positions are
children) is the remaining input.
`trial_lowCoeffs_of_children` is `trial_lowCoeffs_of_layout` with this as the nonsingularity.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

/-- A neutral site is a `1 × 1` block with entry `c_0`. -/
theorem coarseNonsingular_single {K : Type*} [Field K] {c : K⟦X⟧} (hc : coeff 0 c ≠ 0) (a : ℕ) :
    CoarseNonsingular c {a} {a} := by
  intro v w h
  funext y
  have hy : y = ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext (Finset.mem_singleton.1 y.2)
  have h1 := congrFun h ⟨a, Finset.mem_singleton_self a⟩
  have hd : ∀ x : ↥({a} : Finset ℕ), (x : ℕ) = a := fun x => Finset.mem_singleton.1 x.2
  simp only [Matrix.mulVec, dotProduct, coarseSquare, Matrix.of_apply, Finset.univ_unique,
    Finset.sum_singleton, hd, le_refl, if_true, Nat.sub_self] at h1
  rw [hy]
  have h2 := mul_left_cancel₀ hc h1
  convert h2

/-- **The truncated coarse square is nonsingular when its blocks are children and neutral sites.** -/
theorem coarseNonsingular_of_layout {φ : Lambda →+* LambdaField} (hφ : Function.Injective φ)
    {Y X : Finset ℕ} {bk : ℕ → ℕ} (hbk : Monotone bk)
    (hblock : ∀ j,
      ((Y.filter fun y => bk y = j) = ∅ ∧ (X.filter fun e => bk e = j) = ∅) ∨
      (∃ a, (Y.filter fun y => bk y = j) = {a} ∧ (X.filter fun e => bk e = j) = {a}) ∨
      ∃ (a n : ℕ) (P : Profile n), (Y.filter fun y => bk y = j) = (zetaFlags P).image (· + a) ∧
        (X.filter fun e => bk e = j) = (xiFlags P).image (· + a)) :
    CoarseNonsingular (coarseLetters φ) Y X := by
  refine coarseNonsingular_of_blocks hbk fun j => ?_
  rcases hblock j with ⟨h1, h2⟩ | ⟨a, h1, h2⟩ | ⟨a, n, P, h1, h2⟩
  · rw [h1, h2]
    intro v w _
    funext y
    exact absurd y.2 (Finset.notMem_empty _)
  · rw [h1, h2]
    refine coarseNonsingular_single ?_ a
    simp [coarseLetters, hPos, φ.map_one]
  · rw [h1, h2]
    exact (coarseNonsingular_of_injective P hφ).shift a

/-- **A coarse child is a block of the flags of the coarse word.**  The column flags
`{y ≤ Q | 1 ≤ y, Y_A(y) = 1}` and the row flags `{e ≤ Q | X_A(e) = 1}` of the coarse word `A`,
restricted to the interval `[a, a + l]` of a child with profile `P` (`a ≥ 1`, `a + l ≤ Q`), are the
flags of `P` shifted by `a`.  This is the third alternative of `coarseNonsingular_of_layout`. -/
theorem block_of_child {n : ℕ} (P : Profile n) {A : Diagram} {Q a l : ℕ} (ha : 1 ≤ a)
    (hQ : a + l ≤ Q) (hspan : Prof.span P = l)
    (hY : ∀ j ≤ l, wordY P.cells j = 1 ↔ wordY A (a + j) = 1)
    (hX : ∀ j ≤ l, wordX P.cells j = 1 ↔ wordX A (a + j) = 1) {bk : ℕ → ℕ} {j : ℕ}
    (hbk : ∀ y, bk y = j ↔ a ≤ y ∧ y ≤ a + l) :
    ((((Finset.range (Q + 1)).filter fun y => 1 ≤ y ∧ wordY A y = 1).filter fun y => bk y = j) =
        (zetaFlags P).image (· + a)) ∧
      ((((Finset.range (Q + 1)).filter fun e => wordX A e = 1).filter fun e => bk e = j) =
        (xiFlags P).image (· + a)) := by
  obtain ⟨hYf, hXf⟩ := flags_eq_of_child P hspan hY hX
  constructor
  · ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hbk]
    constructor
    · rintro ⟨⟨hyQ, _, hy⟩, hay, hyl⟩
      refine ⟨y - a, ?_, by omega⟩
      rw [← hYf, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [show a + (y - a) = y by omega]; exact hy⟩
    · rintro ⟨z, hz, rfl⟩
      rw [← hYf, Finset.mem_filter, Finset.mem_range] at hz
      exact ⟨⟨by omega, by omega, by rw [add_comm]; exact hz.2⟩, by omega, by omega⟩
  · ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hbk]
    constructor
    · rintro ⟨⟨hyQ, hy⟩, hay, hyl⟩
      refine ⟨y - a, ?_, by omega⟩
      rw [← hXf, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [show a + (y - a) = y by omega]; exact hy⟩
    · rintro ⟨z, hz, rfl⟩
      rw [← hXf, Finset.mem_filter, Finset.mem_range] at hz
      exact ⟨⟨by omega, by rw [add_comm]; exact hz.2⟩, by omega, by omega⟩

/-- **A neutral site with both flags is a `1 × 1` block.** -/
theorem block_of_site_both {A : Diagram} {Q a : ℕ} (ha : 1 ≤ a) (hQ : a ≤ Q)
    (hy : wordY A a = 1) (hx : wordX A a = 1) {bk : ℕ → ℕ} {j : ℕ}
    (hbk : ∀ y, bk y = j ↔ y = a) :
    ((((Finset.range (Q + 1)).filter fun y => 1 ≤ y ∧ wordY A y = 1).filter fun y => bk y = j) =
        {a}) ∧
      ((((Finset.range (Q + 1)).filter fun e => wordX A e = 1).filter fun e => bk e = j) = {a}) := by
  constructor
  · ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hbk]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro rfl; exact ⟨⟨by omega, ha, hy⟩, rfl⟩
  · ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hbk]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro rfl; exact ⟨⟨by omega, hx⟩, rfl⟩

/-- **A neutral site with neither flag is an empty block.** -/
theorem block_of_site_none {A : Diagram} {Q a : ℕ} (hy : ¬ wordY A a = 1) (hx : ¬ wordX A a = 1)
    {bk : ℕ → ℕ} {j : ℕ} (hbk : ∀ y, bk y = j ↔ y = a) :
    ((((Finset.range (Q + 1)).filter fun y => 1 ≤ y ∧ wordY A y = 1).filter fun y => bk y = j) =
        ∅) ∧
      ((((Finset.range (Q + 1)).filter fun e => wordX A e = 1).filter fun e => bk e = j) = ∅) := by
  constructor
  · ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, hbk, iff_false]
    rintro ⟨⟨_, _, h⟩, rfl⟩; exact hy h
  · ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, hbk, iff_false]
    rintro ⟨⟨_, h⟩, rfl⟩; exact hx h

variable {ω : MarkedInner} {p : ℕ}

/-- **The trial's low coefficients, with the coarse square from the children.** -/
theorem trial_lowCoeffs_of_children (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {m t : ℕ} (hmt : m < t * p) (htN : t ≤ N)
    {S : ℕ+} (htS : t * p ≤ (S : ℕ)) {s : ℕ} (hs : s < p) {l : LambdaField⟦X⟧}
    {φ : Lambda →+* LambdaField} (hφ : Function.Injective φ)
    (hHc : ∀ i, coeff i (coarseLetters φ) =
      coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
        coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    {Y X : Finset ℕ} (hY : ∀ y ∈ Y, 1 ≤ y ∧ y ≤ m / p) (hX : ∀ e ∈ X, e ≤ m / p)
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j ≤ m / p → j ∉ Y → coeff j l = 0)
    (hlX : ∀ e ∈ X, coeff e (coarseLetters φ * l) = 0) {bk : ℕ → ℕ} (hbk : Monotone bk)
    (hblock : ∀ j,
      ((Y.filter fun y => bk y = j) = ∅ ∧ (X.filter fun e => bk e = j) = ∅) ∨
      (∃ a, (Y.filter fun y => bk y = j) = {a} ∧ (X.filter fun e => bk e = j) = {a}) ∨
      ∃ (a n : ℕ) (P : Profile n), (Y.filter fun y => bk y = j) = (zetaFlags P).image (· + a) ∧
        (X.filter fun e => bk e = j) = (xiFlags P).image (· + a)) :
    LowCoeffs S m (diagU (ω.compose R) * gridExpand p l) :=
  trial_lowCoeffs_of_layout hω hp hf hR hspR hRrow hmt htN htS hs hHc hY hX hl0 hlY hlX
    (coarseNonsingular_of_layout hφ hbk hblock)

end SkewRestorationClock.Grid
