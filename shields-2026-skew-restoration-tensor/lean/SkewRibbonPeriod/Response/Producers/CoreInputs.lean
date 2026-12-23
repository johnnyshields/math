-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/CoreInputs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/CoreInputs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/CoreInputs.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.WholeStructure
import SkewRibbonPeriod.Geometry.Propagation
import SkewRibbonPeriod.Response.Producers.WindowCards
import SkewRibbonPeriod.Response.Producers.TemplateA

/-!
# The periodic-height inputs of the cap template

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `prop:whole-structure`, the complete weak return frames and
`eq:vacancy-template`).

On an original parent `prop:whole-structure` supplies `𝒫(g, c)` (`HasP`): the boundary height
increment `A_k - B_k` is `g`-periodic on the open middle and the diagonals `c + j g`,
`(j + 1) g - 1` are singletons.  The separate boundary words are not periodic there.  Under
`𝒫(g, c)`, for `p = a g`:

* `hasP_diff_shift`: the increment is unchanged by a shift by `m g` inside the open middle;
* `refCard_of_hasP`: the upper reference window, at `N - p - c`, has as many rows as columns;
* `core_windows_of_hasP`: the upper reference window and the lower one, at `p`, have the same
  strict core: deleting their common betas leaves the same rows and the same columns.  Their
  common-beta sets may differ, which is why the template carries one per frame.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing SkewRibbonPeriod

section

variable {S : Diagram} {g c₀ : ℕ}

/-- `𝒯(D, v)` implies `𝒫(D, v)`. -/
theorem hasP_of_hasT {D v : ℕ} (h : HasT S D v) : HasP S D v := by
  obtain ⟨hS, hvD, hN, hper, hsing⟩ := h
  refine ⟨hS, hvD, hN, fun k hk hkD => ?_, hsing⟩
  obtain ⟨h1, h2⟩ := hper k hk hkD
  rw [h1, h2]

/-- `𝒫(D, v)` is invariant under antitransposition: `(A_k, B_k) ↦ (1 - B_k, 1 - A_k)` keeps the
increment. -/
theorem hasP_antitranspose {D v : ℕ} (h : HasP S D v) : HasP (antitranspose S) D v := by
  obtain ⟨hS, hvD, hN, hper, hsing⟩ := h
  have hspan : span (antitranspose S) = span S := span_antitranspose
  have hD : 0 < D := by omega
  refine ⟨isConnectedSkew_antitranspose hS, hvD, by rw [hspan]; exact hN, ?_, ?_⟩
  · intro k hk1 hk2
    rw [hspan] at hk2
    have hk := hper k hk1 hk2
    have hL : (span S / D) * D ≤ span S := by omega
    have a1 : (1 : ℤ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have a2 : (k : ℤ) < span S := by exact_mod_cast (by omega : k < span S)
    have b1 : (1 : ℤ) ≤ ((k + D : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ k + D)
    have b2 : ((k + D : ℕ) : ℤ) < span S := by exact_mod_cast (by omega : k + D < span S)
    rw [wordA_antitranspose hS a1 a2, wordA_antitranspose hS b1 b2,
      wordB_antitranspose hS a1 a2, wordB_antitranspose hS b1 b2]
    linarith
  · intro j hj
    rw [hspan] at hj
    obtain ⟨s1, s2⟩ := hsing j hj
    have hjD : (j + 1) * D ≤ (span S / D) * D := Nat.mul_le_mul_right _ hj
    have hL : (span S / D) * D ≤ span S := by omega
    have hpos : 0 < (j + 1) * D := Nat.mul_pos (by omega) hD
    have c1 : v + j * D < span S := by nlinarith
    have c2 : (j + 1) * D - 1 < span S := by omega
    exact ⟨(isSingletonAt_antitranspose hS (by positivity)
      (by exact_mod_cast c1)).mpr s1, (isSingletonAt_antitranspose hS (by positivity)
      (by exact_mod_cast c2)).mpr s2⟩

theorem hasP_span (h : HasP S g c₀) : (span S : ℤ) = ((span S / g : ℕ) : ℤ) * g + c₀ := by
  have := h.2.2.1
  exact_mod_cast this

/-- The increment `A_k - B_k` is unchanged by a shift by `m g`, inside the open middle. -/
theorem hasP_diff_shift (h : HasP S g c₀) (m : ℕ) {k : ℕ} (hk : c₀ < k)
    (hkm : k + m * g < (span S / g) * g) :
    wordA S ((k + m * g : ℕ) : ℤ) - wordB S ((k + m * g : ℕ) : ℤ) = wordA S k - wordB S k := by
  obtain ⟨-, -, -, hper, -⟩ := h
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (by nlinarith)
    have h2 := hper (k + m * g) (by omega) (by
      have : k + (m + 1) * g = k + m * g + g := by ring
      omega)
    have e : k + (m + 1) * g = (k + m * g) + g := by ring
    rw [e]
    exact h2.trans h1

/-- The integer form of `hasP_diff_shift`. -/
theorem hasP_shift_int (h : HasP S g c₀) {L : ℕ} (hL : span S / g = L) {a : ℕ} {k : ℤ}
    (hk : (c₀ : ℤ) < k) (hkp : k + a * g < (L : ℤ) * g) :
    wordA S (k + a * g) - wordB S (k + a * g) = wordA S k - wordB S k := by
  have hk0 : 0 ≤ k := by omega
  lift k to ℕ using hk0
  have := hasP_diff_shift h a (k := k) (by exact_mod_cast hk) (by
    rw [hL]; exact_mod_cast hkp)
  push_cast at this ⊢
  exact this

/-- The `p`-translate window of the upper cap has as many rows as columns: its two bounding
diagonals are singletons. -/
theorem refCard_of_hasP (h : HasP S g c₀) {a : ℕ} (ha : 1 ≤ a) (hcg : c₀ < g)
    (hL : 2 * a ≤ span S / g) :
    (refRowsOf S ((a * g : ℕ) : ℤ) c₀).card = (refColsOf S ((a * g : ℕ) : ℤ) c₀).card := by
  have hN := hasP_span h
  have hg : 0 < g := by omega
  obtain ⟨k, hk⟩ : ∃ k, span S / g = 2 * a + k := ⟨span S / g - 2 * a, by omega⟩
  have hS := h.1
  have hsing := h.2.2.2.2
  have s1 := (hsing (span S / g - a) (by omega)).1
  have s2 := (hsing (span S / g - a - 1) (by omega)).2
  have hh : ∀ {X : Diagram} {k : ℤ}, IsSingletonAt X k → height X (minContent X + k) = 1 := by
    intro X k hk; unfold IsSingletonAt height at *; omega
  have e1 : (((c₀ + (span S / g - a) * g : ℕ)) : ℤ) = (span S : ℤ) - ((a * g : ℕ) : ℤ) := by
    rw [hN, hk]; push_cast
    rw [show 2 * a + k - a = a + k by omega]; push_cast; ring
  have e2 : ((((span S / g - a - 1 + 1) * g - 1 : ℕ)) : ℤ) =
      (span S : ℤ) - ((a * g : ℕ) : ℤ) - c₀ - 1 := by
    have : (span S / g - a - 1 + 1) * g = (a + k) * g := by
      rw [show span S / g - a - 1 + 1 = a + k by omega]
    rw [this, hN, hk]
    have : 1 ≤ (a + k) * g := by nlinarith
    push_cast [Nat.cast_sub this]; ring
  rw [e1] at s1
  rw [e2] at s2
  have hlo : 1 ≤ (span S : ℤ) - ((a * g : ℕ) : ℤ) - c₀ := by
    rw [hN, hk]; push_cast; nlinarith
  have key := card_window_eq_of_singleton hS hlo (m := c₀ + 1) (by
    push_cast
    rw [hN, hk]; push_cast; nlinarith) (hh s2) (by
      have : (span S : ℤ) - ((a * g : ℕ) : ℤ) - c₀ - 1 + ((c₀ + 1 : ℕ) : ℤ) =
        (span S : ℤ) - ((a * g : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact hh s1) ((span S : ℤ) - ((a * g : ℕ) : ℤ) - c₀)
    ((span S : ℤ) - ((a * g : ℕ) : ℤ) - c₀)
  have e3 : (span S : ℤ) - ((a * g : ℕ) : ℤ) - c₀ - 1 + ((c₀ + 1 : ℕ) : ℤ) =
      (span S : ℤ) - ((a * g : ℕ) : ℤ) := by push_cast; ring
  rw [e3] at key
  exact key.symm

/-- The boundary bits of a connected diagram are `0` or `1` on `1 ≤ k < N`. -/
theorem word_bits (hS : IsConnectedSkew S) {k : ℤ} (h1 : 1 ≤ k) (h2 : k < (span S : ℤ)) :
    (wordA S k = 0 ∨ wordA S k = 1) ∧ (wordB S k = 0 ∨ wordB S k = 1) := by
  have hd := isConnectedSkew_iff_diagonal.mp hS
  have hsp := span_eq_of_isConnectedSkew hS
  have hc := hd.contents_eq
  have m1 : minContent S + k ∈ contents S := by
    rw [hc, Finset.mem_Icc]; omega
  have m2 : minContent S + k - 1 ∈ contents S := by
    rw [hc, Finset.mem_Icc]; omega
  have := hd.2.2.2.1 _ m1 m2
  unfold wordA wordB
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  exact this

/-- **The two reference windows share their strict core.**  Under `𝒫(g, c)` with `p = a g` and
`2 a ≤ L`, the upper reference window at `N - p - c` and the lower one at `p` have the same rows
outside their columns and the same columns outside their rows. -/
theorem core_windows_of_hasP (h : HasP S g c₀) {a : ℕ} (ha : 1 ≤ a) (hcg : c₀ < g)
    (hL : 2 * a ≤ span S / g) :
    refRowsOf S ((a * g : ℕ) : ℤ) c₀ \ refColsOf S ((a * g : ℕ) : ℤ) c₀
        = lowRowsOf S ((a * g : ℕ) : ℤ) c₀ \ lowColsOf S ((a * g : ℕ) : ℤ) c₀ ∧
      refColsOf S ((a * g : ℕ) : ℤ) c₀ \ refRowsOf S ((a * g : ℕ) : ℤ) c₀
        = lowColsOf S ((a * g : ℕ) : ℤ) c₀ \ lowRowsOf S ((a * g : ℕ) : ℤ) c₀ := by
  have hN := hasP_span h
  have hS := h.1
  have hg : 0 < g := by omega
  obtain ⟨L, hLe⟩ : ∃ L : ℕ, span S / g = L := ⟨_, rfl⟩
  rw [hLe] at hN hL
  have hag : (c₀ : ℤ) < (a : ℤ) * g := by
    have : (g : ℤ) ≤ (a : ℤ) * g := by nlinarith
    omega
  -- the increment at `p + y` equals the one at `N - p - c + y`
  have hshift : ∀ y : ℤ, 0 ≤ y → y ≤ c₀ →
      wordA S ((span S : ℤ) - ((a * g : ℕ) : ℤ) - c₀ + y) -
          wordB S ((span S : ℤ) - ((a * g : ℕ) : ℤ) - c₀ + y)
        = wordA S (((a * g : ℕ) : ℤ) + y) - wordB S (((a * g : ℕ) : ℤ) + y) := by
    intro y hy0 hyc
    have e : (span S : ℤ) - ((a * g : ℕ) : ℤ) - c₀ + y
        = (((a * g : ℕ) : ℤ) + y) + ((L - 2 * a : ℕ) : ℤ) * g := by
      rw [hN]; push_cast [Nat.cast_sub hL]; ring
    rw [e]
    exact hasP_shift_int h hLe (a := L - 2 * a) (by push_cast; omega) (by
      push_cast [Nat.cast_sub hL]
      have : ((a : ℤ) * g) ≥ (g : ℤ) := by nlinarith
      nlinarith)
  -- the positions of both windows lie in `[1, N)`
  have hpos : ∀ y : ℤ, 0 ≤ y → y ≤ c₀ →
      (1 ≤ ((a * g : ℕ) : ℤ) + y ∧ ((a * g : ℕ) : ℤ) + y < span S) ∧
      (1 ≤ (span S : ℤ) - ((a * g : ℕ) : ℤ) - c₀ + y ∧
        (span S : ℤ) - ((a * g : ℕ) : ℤ) - c₀ + y < span S) := by
    intro y hy0 hyc
    have h2 : (2 * a : ℤ) * g ≤ (L : ℤ) * g := by
      have : ((2 * a : ℕ) : ℤ) ≤ L := by exact_mod_cast hL
      push_cast at this; nlinarith
    push_cast
    refine ⟨⟨by omega, by rw [hN]; nlinarith⟩, ⟨by rw [hN]; nlinarith, by omega⟩⟩
  constructor
  · ext y
    simp only [Finset.mem_sdiff, refRowsOf, refColsOf, lowRowsOf, lowColsOf, mem_window,
      mem_flagI, mem_flagC]
    constructor
    · rintro ⟨⟨⟨-, -, hB⟩, hy1, hy2⟩, hn⟩
      have hy0 : 0 ≤ y := by omega
      have hyc : y ≤ c₀ := by omega
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hpos y hy0 hyc
      have bits1 := word_bits hS a1 a2
      have bits2 := word_bits hS b1 b2
      have hA : wordA S ((span S : ℤ) - ((a * g : ℕ) : ℤ) - c₀ + y) = 0 := by
        rcases bits2.1 with h0 | h0
        · exact h0
        · exact absurd ⟨⟨b1, b2, h0⟩, hy1, hy2⟩ hn
      have hd := hshift y hy0 hyc
      rw [hA, hB] at hd
      refine ⟨⟨⟨a1, a2, by omega⟩, by omega, by omega⟩, fun hc => ?_⟩
      have := hc.1.2.2
      omega
    · rintro ⟨⟨⟨-, -, hB⟩, hy1, hy2⟩, hn⟩
      have hy0 : 0 ≤ y := by omega
      have hyc : y ≤ c₀ := by omega
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hpos y hy0 hyc
      have bits1 := word_bits hS a1 a2
      have bits2 := word_bits hS b1 b2
      have hA : wordA S (((a * g : ℕ) : ℤ) + y) = 0 := by
        rcases bits1.1 with h0 | h0
        · exact h0
        · exact absurd ⟨⟨a1, a2, h0⟩, hy1, hy2⟩ hn
      have hd := hshift y hy0 hyc
      rw [hA, hB] at hd
      refine ⟨⟨⟨b1, b2, by omega⟩, by omega, by omega⟩, fun hc => ?_⟩
      have := hc.1.2.2
      omega
  · ext y
    simp only [Finset.mem_sdiff, refRowsOf, refColsOf, lowRowsOf, lowColsOf, mem_window,
      mem_flagI, mem_flagC]
    constructor
    · rintro ⟨⟨⟨-, -, hA⟩, hy1, hy2⟩, hn⟩
      have hy0 : 0 ≤ y := by omega
      have hyc : y ≤ c₀ := by omega
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hpos y hy0 hyc
      have bits1 := word_bits hS a1 a2
      have bits2 := word_bits hS b1 b2
      have hB : wordB S ((span S : ℤ) - ((a * g : ℕ) : ℤ) - c₀ + y) = 0 := by
        rcases bits2.2 with h0 | h0
        · exact h0
        · exact absurd ⟨⟨b1, b2, h0⟩, hy1, hy2⟩ hn
      have hd := hshift y hy0 hyc
      rw [hA, hB] at hd
      refine ⟨⟨⟨a1, a2, by omega⟩, by omega, by omega⟩, fun hc => ?_⟩
      have := hc.1.2.2
      omega
    · rintro ⟨⟨⟨-, -, hA⟩, hy1, hy2⟩, hn⟩
      have hy0 : 0 ≤ y := by omega
      have hyc : y ≤ c₀ := by omega
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hpos y hy0 hyc
      have bits1 := word_bits hS a1 a2
      have bits2 := word_bits hS b1 b2
      have hB : wordB S (((a * g : ℕ) : ℤ) + y) = 0 := by
        rcases bits1.2 with h0 | h0
        · exact h0
        · exact absurd ⟨⟨a1, a2, h0⟩, hy1, hy2⟩ hn
      have hd := hshift y hy0 hyc
      rw [hA, hB] at hd
      refine ⟨⟨⟨b1, b2, by omega⟩, by omega, by omega⟩, fun hc => ?_⟩
      have := hc.1.2.2
      omega

end

end SkewRibbonPeriod.Response
