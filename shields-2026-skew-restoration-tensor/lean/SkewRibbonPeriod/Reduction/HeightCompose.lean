-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/HeightCompose.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/HeightCompose.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/HeightCompose.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.HeightPropagation

/-!
# Heights of a composite through a zero-offset factor

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-width`): the three-line height formula of a zero-offset ordinary
lower chart, and the propagation of `𝒫(D₁, v₁)` through it.

For an ordinary nonempty mark whose two phases agree (`IsPhases s s`), the composite `S = A ∘_ω E`
has, on the internal block `j ≥ 1` at a marked residue `a < w`, the height
`h_a - ℓ_a + 1 + H_A(j - 1)` when `a < s` and `h_a - ℓ_a + H_A(j)` when `s ≤ a`; on a private
residue `a ≥ w` it has `h_a - ℓ_a + H_A(j)` in every block (`height_compose_coin`).  An empty mark
has only the private line (`height_compose_empty`).  With the private singletons
(`compose_singleton`) this is `hasP_compose`, giving `hasP_propagation`: `𝒫(D₁, v₁)` for `A`
gives `𝒫(d D₁, d v₁ + w)` for `S`.

**Differs from the paper's route.**  The paper reads the marked heights `Ω_r + H_A(j - 1)` off the
coding table; here they are the difference of the two row formulas `ordHi_formula` and
`ordLo_formula` of the composite, in which equal phases make the two corrections read the same
outer diagonal.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner} {D : Diagram}

theorem validClass_of_lt (hD : IsConnectedSkew D) {j a : ℤ} (hj0 : 0 ≤ j)
    (hj : j < (span D : ℤ)) (w : ℤ) :
    ValidClass (minContent D) (maxContent D) w (minContent D + j) a := by
  have hsp := span_eq_of_isConnectedSkew hD
  exact Or.inl ⟨by omega, by omega⟩

/-- **Marked and private heights of a zero-offset ordinary composite.** -/
theorem height_compose_coin (hl : ω.IsLegalNonempty) (hmix : ¬ ω.case.IsMixed) {s : ℤ}
    (hph : ω.IsPhases s s) (hD : IsConnectedSkew D) {j a : ℤ} (ha0 : 0 ≤ a)
    (haq : a < ω.period) (hj0 : 0 ≤ j) (hj : j < (span D : ℤ)) (hj1 : a < ω.widthZ → 1 ≤ j) :
    height (ω.compose D) (minContent (ω.compose D) + (j * ω.period + a)) =
      if a < ω.widthZ ∧ a < s then
        (ω.hi a - ω.lo a + 1) + height D (minContent D + j - 1)
      else (ω.hi a - ω.lo a) + height D (minContent D + j) := by
  have hmin := hl.1.minContent_compose hD
  have hv := validClass_of_lt hD (a := a) hj0 hj ω.widthZ
  have hpos : minContent (ω.compose D) + (j * ω.period + a) =
      minContent ω.E + ((minContent D + j) * ω.period + a) := by
    rw [hmin]; ring
  have hcl := ord_classRows hl hD hmix
  unfold height
  rw [hpos, hcl.diagLo_eq ha0 haq hv, hcl.diagHi_eq ha0 haq hv,
    ordLo_formula hl hD hmix hph ha0 hv, ordHi_formula hl hD hmix hph ha0 hv]
  have hJ : minContent D + j ≤ maxContent D := by
    have hsp := span_eq_of_isConnectedSkew hD
    omega
  unfold ordGLo ordGHi
  rcases ordT_cases hmix with ht | ht <;> simp only [ht, hJ, if_true, one_ne_zero, if_false] <;>
    by_cases ha : a < ω.widthZ ∧ a < s
  · have : minContent D < minContent D + j := by have := hj1 ha.1; omega
    simp only [this, ha, and_self, if_true]
    ring
  · rw [if_neg ha]
    have : ¬ (minContent D < minContent D + j ∧ a < ω.widthZ ∧ a < s) := fun h => ha h.2
    simp only [this, if_false]
    ring
  · have : minContent D < minContent D + j := by have := hj1 ha.1; omega
    simp only [this, ha, and_self, if_true]
    ring
  · rw [if_neg ha]
    have : ¬ (minContent D < minContent D + j ∧ a < ω.widthZ ∧ a < s) := fun h => ha h.2
    simp only [this, if_false]
    ring

/-- **Heights of an empty-mark composite**: every residue is private. -/
theorem height_compose_empty (he : ω.IsLegalEmpty) (hD : IsConnectedSkew D) {j a : ℤ}
    (ha0 : 0 ≤ a) (haq : a < ω.period) (hj0 : 0 ≤ j) (hj : j < (span D : ℤ)) :
    height (ω.compose D) (minContent (ω.compose D) + (j * ω.period + a)) =
      (ω.hi a - ω.lo a) + height D (minContent D + j) := by
  have hmin := he.1.minContent_compose hD
  have hv := validClass_of_lt hD (a := a) hj0 hj ω.widthZ
  have hpos : minContent (ω.compose D) + (j * ω.period + a) =
      minContent ω.E + ((minContent D + j) * ω.period + a) := by
    rw [hmin]; ring
  have hcl := he.classRows hD
  have hca := he.case_a
  unfold height
  rw [hpos, hcl.diagLo_eq ha0 haq hv, hcl.diagHi_eq ha0 haq hv]
  simp only [oRowLo, oRowHi, hca]
  ring

/-- A legal mark is *zero-offset ordinary* when it is empty, or ordinary with equal phases. -/
def ZeroOffsetOrd (ω : MarkedInner) : Prop :=
  ω.W = ∅ ∨ (¬ ω.case.IsMixed ∧ ∃ s, ω.IsPhases s s)

theorem heightFormula_compose (hω : ω.IsLegal) (hz : ZeroOffsetOrd ω) {A : Diagram}
    (hA : IsConnectedSkew A) {r : ℕ} (hr : (r : ℤ) < ω.period) :
    HeightFormula (ω.compose A) A ω.period.toNat ω.width r := by
  have hd : ((ω.period.toNat : ℕ) : ℤ) = ω.period :=
    Int.toNat_of_nonneg (by have := hω.period_pos; omega)
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have cast1 : ∀ j : ℕ, (((ω.period.toNat * j + r : ℕ)) : ℤ) = (j : ℤ) * ω.period + r := by
    intro j; push_cast; rw [hd]; ring
  by_cases hW : ω.W = ∅
  · have he : ω.IsLegalEmpty := ⟨hω, hW⟩
    refine ⟨ω.hi r - ω.lo r, 0, by omega, fun _ => rfl, fun j _ _ hj => ?_⟩
    rw [cast1, height_compose_empty he hA (by omega) hr (by omega) (by exact_mod_cast hj)]
    simp
  · have hl : ω.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.mpr hW⟩
    obtain ⟨hmix, s, hph⟩ := hz.resolve_left hW
    by_cases hrs : (r : ℤ) < ω.widthZ ∧ (r : ℤ) < s
    · refine ⟨ω.hi r - ω.lo r + 1, 1, le_rfl, fun h => by
        have : (r : ℤ) < ω.width := hrs.1; omega, fun j hj1 hjw hj => ?_⟩
      rw [cast1, height_compose_coin hl hmix hph hA (by omega) hr (by omega)
        (by exact_mod_cast hj) (fun _ => by exact_mod_cast hj1), if_pos hrs]
      push_cast [hj1]
      ring_nf
    · refine ⟨ω.hi r - ω.lo r, 0, by omega, fun _ => rfl, fun j _ hjw hj => ?_⟩
      have hj1 : (r : ℤ) < ω.widthZ → (1 : ℤ) ≤ j := fun h => by
        have := hjw (by rw [hwz] at h; exact_mod_cast h); exact_mod_cast this
      rw [cast1, height_compose_coin hl hmix hph hA (by omega) hr (by omega)
        (by exact_mod_cast hj) hj1, if_neg hrs]
      simp

/-- **Height propagation** (`lem:coincident-width`).  If `A` has `𝒫(D₁, v₁)` and `ω` is a legal
zero-offset ordinary mark of period `d ≥ 2` and width `w`, then `A ∘_ω E` has
`𝒫(d D₁, d v₁ + w)`. -/
theorem hasP_propagation (hω : ω.IsLegal) (hf : 2 ≤ ω.period) (hz : ZeroOffsetOrd ω)
    {A : Diagram} {D₁ v₁ : ℕ} (hA : HasPHeights A D₁ v₁) :
    HasPHeights (ω.compose A) (ω.period.toNat * D₁) (ω.period.toNat * v₁ + ω.width) := by
  have hAc := hA.1
  have hd : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  have hwq := hω.2.2.1.2
  have hwq' : ω.width < ω.period.toNat := by
    have : (ω.width : ℤ) < ω.period.toNat := by rw [hd]; exact hwq
    exact_mod_cast this
  have hspan : span (ω.compose A) = ω.period.toNat * span A + ω.width := by
    have := span_compose hAc hω
    have : ((span (ω.compose A) : ℕ) : ℤ) = ((ω.period.toNat * span A + ω.width : ℕ) : ℤ) := by
      push_cast; rw [hd, this]; ring
    exact_mod_cast this
  refine hasP_compose hA (hω.isConnectedSkew_compose hAc) (by omega) hwq' hspan ?_ ?_ ?_
  · intro r hr
    have hr' : (r : ℤ) < ω.period := by rw [← hd]; exact_mod_cast hr
    exact heightFormula_compose hω hz hAc hr'
  · intro j hj; exact (compose_singleton hω hAc hf hj).1
  · intro j hj; exact (compose_singleton hω hAc hf hj).2

end SkewRibbonPeriod
