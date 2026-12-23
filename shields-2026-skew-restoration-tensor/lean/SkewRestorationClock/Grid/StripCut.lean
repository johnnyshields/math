/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/StripCut.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Grid.StripBridge
import SkewRestorationClock.Grid.CoarseIndependent
import SkewRestorationClock.Strip.Bounds
import SkewRestorationClock.Strip.Band

/-!
# The end cut of the composite at a whole coarse interval

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`, proof: "The two actual outside cuts and invertibility of the full fine square give
uniqueness on the interval") for the composite `A ∘_ω E`.

The board of `A ∘_ω E` has height `H_A(j)` at the head end `j p + w`
(`Strip.heightB_compose_head`).  A coarse interval `[a, a + l]` of `A` whose last position has
height one (a whole coarse component closing at `a + l`, the weak square of `A` closing there) gives
the cut of the proper padded inverse at `(a + l) p + w + 1` (`isCut_compose_end`).  This discharges
`hcut` of `Grid.lem_extension_of_strip`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

variable {ω : MarkedInner} {p : ℕ}

/-- **The end cut of the composite.**  If `A` has height one at the last position `a + l < span A`
of the coarse interval, the proper padded inverse of `A ∘_ω E` is cut at `(a + l) p + w + 1`. -/
theorem isCut_compose_end (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) {a l : ℕ} (hal : a + l < span A) (hh : heightB A (a + l) = 1) :
    IsCut (Prof.properPaddedInverse (cellProfile (ω.compose A)).2)
      ((a + l) * p + ω.width + 1) := by
  have hC := hω.isConnectedSkew_compose hA
  have hsA := span_compose_nat hω hp hA
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have hMp : (a + l + 1) * p ≤ span A * p := Nat.mul_le_mul_right p hal
  rw [Nat.add_mul, one_mul] at hMp
  have hh' : heightB (cellProfile (ω.compose A)).2.cells ((a + l) * p + ω.width + 1 - 1) = 1 := by
    rw [Nat.add_sub_cancel, heightB_cellProfile hC (by omega),
      heightB_compose_head hω hp hf hA hal, hh]
  have hspan : Prof.span (cellProfile (ω.compose A)).2 = span (ω.compose A) :=
    span_cellProfile hC
  exact isCut_properPadded_generic (cellProfile (ω.compose A)).2 (by omega) (by omega) hh'

/-- **The flags of a coarse child given as a profile.**  If the profile `P` has span `l` and the
words of `P` at the positions `0, …, l` are those of `A` at `a, …, a + l`, the flags
`{j ≤ l | Y_A(a + j) = 1}`, `{j ≤ l | X_A(a + j) = 1}` of `lem_extension_of_strip` are the flags
`zetaFlags P`, `xiFlags P` of `Grid.CoarseIndependent`. -/
theorem flags_eq_of_child {n : ℕ} (P : Profile n) {A : Diagram} {a l : ℕ}
    (hspan : Prof.span P = l)
    (hY : ∀ j ≤ l, wordY P.cells j = 1 ↔ wordY A (a + j) = 1)
    (hX : ∀ j ≤ l, wordX P.cells j = 1 ↔ wordX A (a + j) = 1) :
    ((Finset.range (l + 1)).filter fun j => wordY A (a + j) = 1) = zetaFlags P ∧
      ((Finset.range (l + 1)).filter fun j => wordX A (a + j) = 1) = xiFlags P := by
  have hC := P.isConnectedSkew_cells
  have hspc : span P.cells = l := by rw [Prof.span_cells]; exact hspan
  have hYbig : ∀ k, l ≤ k → wordY P.cells k = 0 := fun k hk => by
    unfold wordY
    by_cases h0 : k = 0
    · subst h0
      have := span_eq_of_isConnectedSkew hC
      have hpos := minContent_le (maxContent_mem hC.2.1)
      omega
    · simp [h0, show ¬ k < span P.cells by omega]
  have hXbig : ∀ k, l < k → wordX P.cells k = 0 := fun k hk => by
    unfold wordX
    simp [show k ≠ 0 by omega, show ¬ k < span P.cells by omega, show k ≠ span P.cells by omega]
  constructor
  · ext j
    rw [mem_zetaFlags_iff, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h⟩
      exact (hY j (by omega)).2 h
    · intro h
      have hj : j ≤ l := by
        by_contra hno
        have := hYbig j (by omega)
        omega
      exact ⟨by omega, (hY j hj).1 h⟩
  · ext j
    rw [mem_xiFlags_iff, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h⟩
      exact (hX j (by omega)).2 h
    · intro h
      have hj : j ≤ l := by
        by_contra hno
        have := hXbig j (by omega)
        omega
      exact ⟨by omega, (hX j hj).1 h⟩

variable {s t : ℕ}

/-- **`lem:extension` for a whole coarse child with independent letters.**  The conclusion of
`lem_extension_of_strip` with `hcut` discharged by the height of `A` at the closing position
(`isCut_compose_end`), and `hcard`, `hns` by the profile `P` of the coarse child
(`flags_eq_of_child`, `card_zetaFlags`, `card_xiFlags`, `coarseNonsingular_of_injective`) and the
independence of the coarse letters `c = coarseLetters φ`, `φ` injective. -/
theorem lem_extension_of_whole_child (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    {M N a l : ℕ} (hspA : span A = M) (hspR : span R = N) (hMN : M < N) (ha : 0 < a)
    (hal : a + l < M) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {lc : LambdaField⟦X⟧}
    {φ : Lambda →+* LambdaField} (hφ : Function.Injective φ)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i (coarseLetters φ) =
      coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
        coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hlc : constantCoeff lc = 1) (hh : heightB A (a + l) = 1)
    {n : ℕ} (P : Profile n) (hspan : Prof.span P = l)
    (hY : ∀ j ≤ l, wordY P.cells j = 1 ↔ wordY A (a + j) = 1)
    (hX : ∀ j ≤ l, wordX P.cells j = 1 ↔ wordX A (a + j) = 1)
    (hbelow : GriddedBelow p (a * p) (diagU (ω.compose A) *
      (diagU (ω.compose R) * gridExpand p lc)⁻¹)) :
    GriddedBelow p ((a + l) * p + ω.width + 1) (diagU (ω.compose A) *
      (diagU (ω.compose R) * gridExpand p lc)⁻¹) := by
  obtain ⟨hYf, hXf⟩ := flags_eq_of_child P hspan hY hX
  refine lem_extension_of_strip hω hp hf hph hA hR hspA hspR hMN ha hal hRrow hσ hHc hlc
    (isCut_compose_end hω hp hf hA (by omega) hh) ?_ ?_ hbelow
  · rw [hYf, hXf, card_zetaFlags, card_xiFlags]
  · rw [hYf, hXf]
    exact coarseNonsingular_of_injective P hφ

end SkewRestorationClock.Grid
