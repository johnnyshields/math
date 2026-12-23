/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2SigOnce.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2SigCorner

/-!
# A largest signature occurring once is a color with exactly one start

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "If a largest signature occurs just once in the pair" and its use
`hsrc0`: "at an internal source head the two readings have `1` start of the color at local position `0`
in total".

`exactly_one_start`: for two reads (a board with its sorted pairing and the turned board with its pairing)
at the window start `a`, with cuts of both reads at `a`, if a largest positive signature occurs just once
(`LargestOnce`), there is a prime color `s` of span `d` (`ColorSpan s d`) with a start at `a` in exactly one
of the two reads.  The read carrying the signature has a start of its block (`readSig_startsColor`); a
start of the same color in the other read would be an initial signature of the same span (`startsColor_readSig`)
whose corner is that of the color (`readSig_corner_eq`), the corner of the first, contradicting `LargestOnce`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **A signature of span `d` carried by one read and not by both with equal corners is a color with
exactly one start at `a`.** -/
theorem exactly_one_start_at {m : ℕ} {C I C' I' : Finset (Fin (m + 1))} {e : C ≃ I} {e' : C' ≃ I'}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (he' : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e' c : Fin (m + 1)) : ℕ) < ((e' d : Fin (m + 1)) : ℕ))
    (hweak' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((e' c : Fin (m + 1)) : ℕ))
    {L L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) L' C' I') {a d : ℕ} (hd0 : 0 < d) (hca : IsCut L a)
    (hca' : IsCut L' a) (hcar : ReadSig L a d ∨ ReadSig L' a d)
    (hnot : ¬ (ReadSig L a d ∧ ReadSig L' a d ∧
      blk L a a (d + 1) 0 (Fin.last d) = blk L' a a (d + 1) 0 (Fin.last d))) :
    ∃ s : Lambda, Prime s ∧ ColorSpan s d ∧
      ((a ∈ startsColor e s ∧ a ∉ startsColor e' s) ∨
        (a ∉ startsColor e s ∧ a ∈ startsColor e' s)) := by
  rcases hcar with hsr | hsr
  · obtain ⟨s, hprime, haS, hCS⟩ := readSig_startsColor he hweak hL hd0 hca hsr
    refine ⟨s, hprime, hCS, Or.inl ⟨haS, fun h' => ?_⟩⟩
    obtain ⟨-, hsig'⟩ := startsColor_readSig he' hweak' hL' hprime h' hCS
    have c1 := readSig_corner_eq he hweak hL hprime hd0 hca haS hCS
    have c2 := readSig_corner_eq he' hweak' hL' hprime hd0 hca' h' hCS
    exact hnot ⟨hsr, hsig', c1.trans c2.symm⟩
  · obtain ⟨s, hprime, haS, hCS⟩ := readSig_startsColor he' hweak' hL' hd0 hca' hsr
    refine ⟨s, hprime, hCS, Or.inr ⟨fun h' => ?_, haS⟩⟩
    obtain ⟨-, hsig'⟩ := startsColor_readSig he hweak hL hprime h' hCS
    have c1 := readSig_corner_eq he hweak hL hprime hd0 hca h' hCS
    have c2 := readSig_corner_eq he' hweak' hL' hprime hd0 hca' haS hCS
    exact hnot ⟨hsig', hsr, c1.trans c2.symm⟩

/-- **A largest signature occurring once is a color with exactly one start at `a`.** -/
theorem exactly_one_start {m : ℕ} {C I C' I' : Finset (Fin (m + 1))} {e : C ≃ I} {e' : C' ≃ I'}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (he' : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e' c : Fin (m + 1)) : ℕ) < ((e' d : Fin (m + 1)) : ℕ))
    (hweak' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((e' c : Fin (m + 1)) : ℕ))
    {L L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) L' C' I') {a w : ℕ} (hca : IsCut L a)
    (hca' : IsCut L' a) (hLO : LargestOnce L L' a w) :
    ∃ (s : Lambda) (d : ℕ), Prime s ∧ 0 < d ∧ ColorSpan s d ∧
      ((a ∈ startsColor e s ∧ a ∉ startsColor e' s) ∨
        (a ∉ startsColor e s ∧ a ∈ startsColor e' s)) := by
  obtain ⟨d, hd0, hdw, hcar, -, hnot⟩ := hLO
  obtain ⟨s, h1, h2, h3⟩ := exactly_one_start_at he hweak he' hweak' hL hL' hd0 hca hca' hcar hnot
  exact ⟨s, d, h1, hd0, h2, h3⟩

end SkewRestorationClock.Operators
