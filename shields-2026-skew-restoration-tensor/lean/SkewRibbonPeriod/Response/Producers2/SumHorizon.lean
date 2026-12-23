-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers2/SumHorizon.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers2/SumHorizon.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers2/SumHorizon.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Producers.Confinement

/-!
# The sum horizon

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:sum-horizon`).

The hypothesis is the second assertion of `lem:phase-confinement`: both full boundary words of the
original parent are `p`-periodic on the open middle `𝓘 = {c + 1, …, N - c - 1}`
(`OrdBits.periodic_middle`, `MixBits.periodic_middle`).  Then a window of `c + 1` positions and its
`p`-translate, both inside `𝓘`, carry the same lists (`window_shift_p`), so the left bands
`[q, q + c]` and `[p + q, p + q + c]` agree, and so do the right bands `[a' + p, a' + p + c]` and
`[a', a' + c]` with `a' = N - p - q - c` (`sum_horizon`).  Only `a' > c` and `q > c` are used,
as in the paper, and no period-`(p + q)` chart.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing SkewRibbonPeriod

/-- A window of `c + 1` positions and its `p`-translate carry the same lists when both boundary
words are `p`-periodic along it and both lie in `[1, N)`. -/
theorem window_shift_p {S : Diagram} {p c lo : ℤ}
    (hper : ∀ x, lo ≤ x → x ≤ lo + c → wordA S (x + p) = wordA S x ∧ wordB S (x + p) = wordB S x)
    (hlo : 1 ≤ lo) (hp : 0 ≤ p) (hhi : lo + p + c < span S) :
    window (flagI S) lo (lo + c) lo = window (flagI S) (lo + p) (lo + p + c) (lo + p) ∧
      window (flagC S) lo (lo + c) lo = window (flagC S) (lo + p) (lo + p + c) (lo + p) := by
  constructor <;> ext y <;> simp only [mem_window, mem_flagI, mem_flagC]
  · constructor
    · rintro ⟨⟨-, -, hB⟩, h1, h2⟩
      have := (hper (lo + y) h1 h2).2
      refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
      rw [show lo + p + y = lo + y + p by ring, this, hB]
    · rintro ⟨⟨-, -, hB⟩, h1, h2⟩
      have := (hper (lo + y) (by omega) (by omega)).2
      refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
      rw [← this, show lo + y + p = lo + p + y by ring, hB]
  · constructor
    · rintro ⟨⟨-, -, hA⟩, h1, h2⟩
      have := (hper (lo + y) h1 h2).1
      refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
      rw [show lo + p + y = lo + y + p by ring, this, hA]
    · rintro ⟨⟨-, -, hA⟩, h1, h2⟩
      have := (hper (lo + y) (by omega) (by omega)).1
      refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
      rw [← this, show lo + y + p = lo + p + y by ring, hA]

/-- **`lem:sum-horizon`.**  If both boundary words are `p`-periodic on the open middle
`c < x`, `x + p < N - c`, and `q > c`, `a' = N - p - q - c > c`, then the left bands at `q` and
at `p + q` carry the same lists, and so do the right bands at `q` and at `p + q`. -/
theorem sum_horizon {S : Diagram} {p q c : ℤ}
    (hper : ∀ x, c < x → x + p < (span S : ℤ) - c →
      wordA S (x + p) = wordA S x ∧ wordB S (x + p) = wordB S x)
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : c < q) (ha' : c < (span S : ℤ) - p - q - c) :
    (IL S q c = IL S (p + q) c ∧ CL S q c = CL S (p + q) c) ∧
      (IR S q c = IR S (p + q) c ∧ CR S q c = CR S (p + q) c) := by
  have KL := window_shift_p (S := S) (p := p) (c := c) (lo := q)
    (fun x h1 h2 => hper x (by omega) (by omega)) (by omega) hp (by omega)
  have KR := window_shift_p (S := S) (p := p) (c := c) (lo := (span S : ℤ) - p - q - c)
    (fun x h1 h2 => hper x (by omega) (by omega)) (by omega) hp (by omega)
  have e1 : (span S : ℤ) - p - q - c + p = (span S : ℤ) - q - c := by ring
  rw [e1, show (span S : ℤ) - q - c + c = (span S : ℤ) - q by ring] at KR
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold IL; rw [KL.1, show q + p = p + q by ring, show p + q + c = p + q + c by ring]
  · unfold CL; rw [KL.2, show q + p = p + q by ring]
  · unfold IR
    rw [show (span S : ℤ) - (p + q) - c = (span S : ℤ) - p - q - c by ring,
      show (span S : ℤ) - (p + q) = (span S : ℤ) - p - q - c + c by ring, KR.1]
  · unfold CR
    rw [show (span S : ℤ) - (p + q) - c = (span S : ℤ) - p - q - c by ring,
      show (span S : ℤ) - (p + q) = (span S : ℤ) - p - q - c + c by ring, KR.2]

end SkewRibbonPeriod.Response
