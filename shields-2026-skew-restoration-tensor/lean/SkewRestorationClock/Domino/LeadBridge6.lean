/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LeadBridge6.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.LeadBridge5

/-!
# The leading lists of a lift context

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`; `sec:shifts`, `lem:leading`, `eq:split-leading`).

`leadLists_core`: for the leading levels `Z_{-h}`, `(B₀)_{-b}` (the hypotheses `LeadHyp` of
`lem:leading` over a field with a primitive `p`-th root) there are `α` odd `q`-periodic with
`Z_{-h} = α` off the class `w`, `β = (B₀)_{-b}` `q`-periodic of least period `q`, the periods sums
vanish and the translate-reflection spans of `β`, `α` are disjoint.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators PowerSeries

variable {p : ℕ} [NeZero p]

theorem leadLists_core {K' : Type} [Field K'] [Algebra LambdaField K'] {ζ : K'}
    (hζ : IsPrimitiveRoot ζ p) (hpK : (p : K') ≠ 0) (h2 : (2 : K') ≠ 0)
    {D B : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {h b w q : ℕ}
    (H : LeadHyp ζ D B h b (fun i : Fin p => (HahnSeries.C ((ζ ^ ((i : ℕ) * w))⁻¹) :
      LaurentSeries K')))
    (hh : h < p) (hb : b < p) (hBne : levelPoly (constMat B) p b ≠ 0) {m₀ : ℕ}
    (hm₀ : ∃ x ∈ levelSupport ζ (constMat D) p h, addOrderOf x = m₀ ∧
      ∀ y ∈ levelSupport ζ (constMat D) p h ∪ levelSupport ζ (constMat B) p b,
        addOrderOf y ≤ m₀)
    (hq : blueOrder (colorDataOfLeadHyp (σ := ℕ+) hζ hpK H hh hb hBne) = q) :
    ∃ A : ℤ → LambdaField, (∀ y, A (y + q) = A y) ∧
      (∀ y, ¬ y ≡ (w : ℤ) [ZMOD q] → sZ p D (-(h : ℤ)) y = A y) ∧
      (∀ y, A (2 * w - y) = -A y) ∧
      (∀ y, sZ p B (-(b : ℤ)) (y + q) = sZ p B (-(b : ℤ)) y) ∧
      (∀ t : ℤ, (∀ y, sZ p B (-(b : ℤ)) (y + t) = sZ p B (-(b : ℤ)) y) → (q : ℤ) ∣ t) ∧
      ∑ d ∈ Finset.range q, sZ p B (-(b : ℤ)) d = 0 ∧ ∑ d ∈ Finset.range q, A d = 0 ∧
      Disjoint (reflSpan (sZ p B (-(b : ℤ)))) (reflSpan A) := by
  subst hq
  set cd := colorDataOfLeadHyp (σ := ℕ+) hζ hpK H hh hb hBne with hcd
  obtain ⟨hq1, hqm, hmp⟩ := leading_arith cd hm₀
  have hqp : blueOrder cd ∣ p := hqm.trans hmp
  have hqw : ((blueOrder cd : ℕ) : ℤ) ∣ (h : ℤ) - w :=
    blueOrder_dvd_of_leadHyp (σ := ℕ+) hζ hpK h2 H hh hb hBne hm₀
  obtain ⟨s1, s2, s3, s4⟩ := split_leading_of_leadHyp (σ := ℕ+) hζ hpK h2 H hh hb hBne hm₀
  have hF : ∀ u, levelCoeff ζ D h u ≠ 0 ↔ u ∈ cd.red := fun u => Iff.rfl
  have hG : ∀ u, levelCoeff ζ B b u ≠ 0 ↔ u ∈ cd.blue := fun u => Iff.rfl
  obtain ⟨A, hAper, hAΘ, hAodd, hAsum, hAsupp⟩ := red_lists hζ hpK cd D hh hF hqp hqw
    (fun r => (p : K')⁻¹ * sumIn ζ (levelCoeff ζ D h) (AddSubgroup.closure cd.blue) r)
    (fun r => rfl) s1 s2 s3 s4
  obtain ⟨hβper, hβleast, hβsum⟩ := blue_lists hζ hpK cd B hb hG rfl hqp
  refine ⟨A, hAper, hAΘ, hAodd, hβper, hβleast, hβsum, hAsum, ?_⟩
  have hβp : ∀ y, sZ p B (-(b : ℤ)) (y + p) = sZ p B (-(b : ℤ)) y := fun y => sZ_add_p B _ y
  have hAp : ∀ y, A (y + p) = A y := fun y => per_of_dvd (c := ((blueOrder cd : ℕ) : ℤ)) (d := p)
    (by exact_mod_cast hqp) hAper y
  have hft : ∀ u : ZMod p, ftz ζ (fun a : ZMod p => sZ p B (-(b : ℤ)) ((a.val : ℕ) : ℤ)) u =
      ζ ^ (u.val * b) * levelCoeff ζ B b u := fun u => ftz_levelList hζ B hb u
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne p)
  refine reflSpan_disjoint hζ hpK hβp hAp (cd.blue) {u | u ∉ cd.blue} ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [hft u] at hu
    exact (hG u).mp (right_ne_zero_of_mul hu)
  · intro u hu hb'
    have := hAsupp u hu
    exact Set.disjoint_left.mp cd.disjoint this hb'
  · intro u hu
    exact neg_levelSupport_B hζ hpK H hu
  · intro u hu hneg
    have := neg_levelSupport_B hζ hpK H (x := -u) hneg
    rw [neg_neg] at this
    exact hu this
  · rw [Set.disjoint_left]
    intro u hu hu'
    exact hu' hu

end SkewRestorationClock.Domino
