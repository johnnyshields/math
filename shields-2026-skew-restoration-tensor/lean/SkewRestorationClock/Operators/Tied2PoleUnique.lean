/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2PoleUnique.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2PoleBridge
import SkewRestorationClock.Operators.Tied2SigRev
import SkewRestorationClock.Operators.PoleDataSpan

/-!
# A color of span `d` starting at local `0` of the source is the signature color

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`).

`colorSpan_of_pole`: a pole expansion `E` with a start of `E.s` has `ColorSpan E.s E.b`.
`src_start_assoc`: at a source head with exactly one of the two readings starting the signature color
`s` of span `d` at local `0`, and no signature of span `d` in the other reading, every pole expansion
`E` with `E.b = d` whose color starts at local `0` of either reading is an associate of `s`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix

/-- A color with a start has span `E.b` for a pole expansion at that color. -/
theorem colorSpan_of_pole {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (E : PoleExp) {q : ℕ}
    (hq : q ∈ startsColor e E.s) : ColorSpan E.s (E.b : ℕ) := by
  obtain ⟨σ, b, a₀, R₀, hCS, hb, hlin, -⟩ := poleData_span he hweak E.hirr.prime hq
  have := assoc_top_eq E.hs hlin (Associated.refl _)
  rw [this, hb]
  exact hCS

/-- **Source starts at local `0` of span `d` are the signature color** when the other reading has no
signature of span `d`. -/
theorem src_start_assoc {m d q : ℕ} {CF IF : Finset (Fin (m + 1))}
    {LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {eF : CF ≃ IF}
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF) (h0F : (0 : Fin (m + 1)) ∉ CF)
    (hlastF : Fin.last m ∉ IF) {s : Lambda} (hs : Prime s) (hCS : ColorSpan s d)
    (hone : (q ∈ startsColor eF s ∧ q ∉ startsColor (turnPair eF) s ∧
        ¬ ReadSig (antiT LF) q d) ∨
      (q ∉ startsColor eF s ∧ q ∈ startsColor (turnPair eF) s ∧ ¬ ReadSig LF q d))
    (E : PoleExp) (hb : (E.b : ℕ) = d)
    (hE : q ∈ startsColor eF E.s ∨ q ∈ startsColor (turnPair eF) E.s) : Associated E.s s := by
  obtain ⟨hF2, -, -⟩ := board_antiT hF h0F hlastF
  have he2 := turnPair_mono eF heF
  have hw2 := turnPair_weak eF hwF
  rcases hone with ⟨h1, -, hn⟩ | ⟨-, h1, hn⟩
  · rcases hE with h | h
    · exact startsColor_assoc_of_mem eF h h1
    · exfalso
      have hcs := colorSpan_of_pole he2 hw2 E h
      rw [hb] at hcs
      exact hn (startsColor_readSig he2 hw2 hF2 E.hirr.prime h hcs).2
  · rcases hE with h | h
    · exfalso
      have hcs := colorSpan_of_pole heF hwF E h
      rw [hb] at hcs
      exact hn (startsColor_readSig heF hwF hF E.hirr.prime h hcs).2
    · exact startsColor_assoc_of_mem (turnPair eF) h h1

end SkewRestorationClock.Operators
