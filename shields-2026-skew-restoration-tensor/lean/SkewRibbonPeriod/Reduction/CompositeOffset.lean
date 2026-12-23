-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CompositeOffset.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CompositeOffset.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CompositeOffset.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.CurrentTools
import SkewRibbonPeriod.Reduction.HeightCompose
import SkewRibbonPeriod.Coincident.Arithmetic
import SkewMarkedFactor.Covariance
import SkewMarkedFactor.MixedVanishing
import SkewMarkedFactor.GeneratorSpan
import SkewGluing.OlsonHarris.Plan.EdgeCase.Involution

/-!
# The offset of a composite inner

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-width`): "Its lower factor is ordinary: a mixed lower factor
would make the upper-period Hall response zero, contradicting that of the ordinary coincident
native.  The true covariance gives `0 = θ_lower + ε d θ_upper`, `|θ_lower| < d`.  Integrality makes
both offsets zero."

Let `ω` be a legal ordinary mark whose inner is `κ ∘ ω₁.E` up to translation, for legal marks
`κ` (the lower factor, period `d`) and `ω₁` (the upper mark), with `period ω = period ω₁ · d`.
`composite_covariance`: `κ` and `ω₁` are ordinary, and the read-outer offsets satisfy
`θ(ω) = θ(κ) + ε d θ(ω₁)` with `ε = ±1` (`ε = -1` exactly in the vertical case of `κ`).  The proof
applies composition covariance (`SkewMarkedFactor.ordinary_covariance`) of `κ` to the read-outer
function of `ω₁.E`, the normalizer being killed by both period derivations, and divides by
`ξ(ω) ≠ 0`.  `composite_offset_zero`: if `θ(ω) = 0`, both offsets vanish, and
`zeroOffsetOrd_of_readoutOffset` turns a zero offset into `ZeroOffsetOrd`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan MvPolynomial SkewMarkedFactor

/-- Both period derivations kill the full normalizer. -/
theorem fullNormalizer_killed {η : MarkedInner} (hη : η.IsLegal) {k : ℕ} (hk : 0 < k)
    (X : Diagram) :
    pDeriv (k * η.period.toNat) (fullNormalizer η X) = 0 ∧
      wDeriv (k * η.period.toNat) (fullNormalizer η X) = 0 := by
  obtain ⟨a1, a2, a3⟩ := normalizers_killed hη.readoutLegal hk
  obtain ⟨b1, b2, b3⟩ := wDeriv_normalizers_eq_zero hη hk
  unfold fullNormalizer normalizationFactor
  constructor <;>
  simp [Derivation.leibniz, Derivation.leibniz_pow, a1, a2, a3, b1, b2, b3]

theorem derivation_mul_of_killed (Dv : Derivation ℚ Lambda Lambda) {a : Lambda} (ha : Dv a = 0)
    (x : Lambda) : Dv (a * x) = a * Dv x := by
  simpa using derivation_mul_killed Dv ha 1 x

theorem toNat_period_mul {ω ω₁ κ : MarkedInner} (hω₁ : ω₁.IsLegal) (hκ : κ.IsLegal)
    (hp : ω.period = ω₁.period * κ.period) :
    ω.period.toNat = ω₁.period.toNat * κ.period.toNat := by
  have h1 := hω₁.period_pos
  have h2 := hκ.period_pos
  have : ((ω.period.toNat : ℕ) : ℤ) = ((ω₁.period.toNat * κ.period.toNat : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg (by rw [hp]; positivity), Int.toNat_of_nonneg h1.le,
      Int.toNat_of_nonneg h2.le, hp]
  exact_mod_cast this

/-- The Hall response of the inner of a mixed legal mark at its period vanishes. -/
theorem xi_eq_zero_of_mixed {η : MarkedInner} (hη : η.IsLegal) (hm : η.case.IsMixed) :
    xi η = 0 := by
  have h := mixed_period_derivative_zero hη.readoutLegal hm (isConnectedSkew_singleton (0, 0))
    (k := 1) one_pos
  rw [MarkedInner.compose_singleton_outer, cellSchur_translate, one_mul] at h
  exact h

/-- The read-outer function of the inner. -/
theorem readoutOuter_derivs {κ ω₁ : MarkedInner} (hω₁ : ω₁.IsLegal) (ho : ω₁.IsOrdinary) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (κ.case = .b → ε = -1) ∧ (κ.case ≠ .b → ε = 1) ∧
      wDeriv ω₁.period.toNat (readoutOuter κ ω₁.E) =
        C ((ε * readoutOffset ω₁ : ℤ) : ℚ) * pDeriv ω₁.period.toNat (readoutOuter κ ω₁.E) := by
  have hw := (ordinary_covariance hω₁ ho).2.2.1
  have hp : 0 < ω₁.period.toNat := by have := hω₁.period_pos; omega
  unfold readoutOuter
  by_cases hb : κ.case = .b
  · refine ⟨-1, Or.inr rfl, fun _ => rfl, fun h => absurd hb h, ?_⟩
    simp only [hb, ite_true]
    rw [wDeriv_schurInvolution, hw, pDeriv_schurInvolution hp, map_mul]
    have hC : ∀ a : ℚ, schurInvolution (C a) = C a := fun a => by
      simp [schurInvolution, MvPolynomial.algebraMap_eq]
    rw [hC]
    unfold xi
    obtain ⟨m, hm⟩ : ∃ m, ω₁.period.toNat = m + 1 := ⟨ω₁.period.toNat - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    push_cast
    rw [C_mul, C_neg, C_1]
    ring
  · refine ⟨1, Or.inl rfl, fun h => absurd h hb, fun _ => rfl, ?_⟩
    simp only [hb, ite_false]
    rw [hw]
    push_cast
    simp [xi]

/-- **The true covariance of a composite inner.** -/
theorem composite_covariance {κ ω₁ ω : MarkedInner} (hκ : κ.IsLegal) (hω₁ : ω₁.IsLegal)
    (hω : ω.IsLegal) (hωo : ω.IsOrdinary) (hp : ω.period = ω₁.period * κ.period) {t : ℤ × ℤ}
    (hE : ω.E = translate t (κ.compose ω₁.E)) :
    κ.IsOrdinary ∧ ω₁.IsOrdinary ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      readoutOffset ω = readoutOffset κ + ε * κ.period * readoutOffset ω₁ := by
  have hE1 : IsConnectedSkew ω₁.E := hω₁.1.1
  have hP := toNat_period_mul hω₁ hκ hp
  have hp1 : 0 < ω₁.period.toNat := by have := hω₁.period_pos; omega
  have sE : cellSchur ω.E = cellSchur (κ.compose ω₁.E) := by rw [hE, cellSchur_translate]
  have hxi : pDeriv ω.period.toNat (cellSchur ω.E) ≠ 0 := xi_ne_zero hω.readoutLegal hωo
  obtain ⟨hNp, hNw⟩ := fullNormalizer_killed hκ hp1 ω₁.E
  have hN0 := fullNormalizer_ne_zero hκ ω₁.E
  set N := fullNormalizer κ ω₁.E
  -- the lower factor is ordinary
  have hκo : κ.IsOrdinary := by
    intro hm
    have h := mixed_hall_zero hκ hm hp1 (cellSchur ω₁.E)
    rw [compositionMap_cellSchur hκ hE1, derivation_mul_of_killed _ hNp] at h
    apply hxi
    rw [hP, sE]
    exact (mul_eq_zero.mp h).resolve_left hN0
  have hRO := readoutMap_outer hκ hE1
  obtain ⟨hhall, hcov, -, -⟩ := ordinary_covariance hκ hκo
  -- the upper mark is ordinary
  have hω₁o : ω₁.IsOrdinary := by
    intro hm
    have hz := xi_eq_zero_of_mixed hω₁ hm
    unfold xi at hz
    have hg : pDeriv ω₁.period.toNat (readoutOuter κ ω₁.E) = 0 := by
      unfold readoutOuter
      split_ifs
      · rw [pDeriv_schurInvolution hp1, hz, map_zero, mul_zero]
      · exact hz
    have h := hhall _ hp1 (readoutOuter κ ω₁.E)
    rw [hg, map_zero, mul_zero, hRO, derivation_mul_of_killed _ hNp] at h
    apply hxi
    rw [hP, sE]
    exact (mul_eq_zero.mp h).resolve_left hN0
  refine ⟨hκo, hω₁o, ?_⟩
  obtain ⟨ε, hε, -, -, hg⟩ := readoutOuter_derivs (κ := κ) hω₁ hω₁o
  refine ⟨ε, hε, ?_⟩
  set g := readoutOuter κ ω₁.E
  set c : ℤ := readoutOffset κ + ε * κ.period * readoutOffset ω₁ with hcdef
  have hRC : ∀ a : ℚ, readoutMap κ (C a) = C a := fun a => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have h1 := hcov _ hp1 g
  rw [mixedOp_apply, hg, ← mul_assoc, ← add_mul, ← C_mul, ← C_add, map_mul, hRC,
    mul_left_comm, ← hhall _ hp1 g, hRO, derivation_mul_of_killed _ hNw,
    derivation_mul_of_killed _ hNp] at h1
  have h2 : wDeriv (ω₁.period.toNat * κ.period.toNat) (cellSchur (κ.compose ω₁.E)) =
      C (c : ℚ) * pDeriv (ω₁.period.toNat * κ.period.toNat) (cellSchur (κ.compose ω₁.E)) := by
    have : N * (wDeriv (ω₁.period.toNat * κ.period.toNat) (cellSchur (κ.compose ω₁.E)) -
        C (c : ℚ) * pDeriv (ω₁.period.toNat * κ.period.toNat)
          (cellSchur (κ.compose ω₁.E))) = 0 := by
      rw [mul_sub, h1, hcdef]
      push_cast
      ring_nf
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hN0)
  have h3 := (ordinary_covariance hω hωo).2.2.1
  unfold xi at h3
  rw [hP, sE] at h3 hxi
  rw [h3] at h2
  have h4 : (C ((readoutOffset ω : ℤ) : ℚ) - C (c : ℚ)) *
      pDeriv (ω₁.period.toNat * κ.period.toNat) (cellSchur (κ.compose ω₁.E)) = 0 := by
    rw [sub_mul, h2, sub_self]
  have h5 := sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hxi)
  have h6 : ((readoutOffset ω : ℤ) : ℚ) = (c : ℚ) := MvPolynomial.C_injective _ _ h5
  exact_mod_cast h6

/-- **Both offsets vanish** under a zero composite offset. -/
theorem composite_offset_zero {κ ω₁ ω : MarkedInner} (hκ : κ.IsLegal) (hω₁ : ω₁.IsLegal)
    (hω : ω.IsLegal) (hωo : ω.IsOrdinary) (hp : ω.period = ω₁.period * κ.period) {t : ℤ × ℤ}
    (hE : ω.E = translate t (κ.compose ω₁.E)) (h0 : readoutOffset ω = 0) :
    κ.IsOrdinary ∧ ω₁.IsOrdinary ∧ readoutOffset κ = 0 ∧ readoutOffset ω₁ = 0 := by
  obtain ⟨hκo, hω₁o, ε, hε, hc⟩ := composite_covariance hκ hω₁ hω hωo hp hE
  obtain ⟨-, -, -, hl, hu⟩ := ordinary_covariance hκ hκo
  have habs : |readoutOffset κ| < κ.period := abs_lt.mpr ⟨hl, hu⟩
  obtain ⟨a, b⟩ := offsets_zero hε hκ.period_pos (by rw [← h0, hc]) habs
  exact ⟨hκo, hω₁o, a, b⟩

/-- A legal ordinary mark of zero read-outer offset is `ZeroOffsetOrd`. -/
theorem zeroOffsetOrd_of_readoutOffset {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary)
    (h0 : readoutOffset η = 0) : ZeroOffsetOrd η := by
  by_cases hW : η.W = ∅
  · exact Or.inl hW
  · right
    refine ⟨ho, ?_⟩
    have hn : η.IsLegalNonempty := ⟨hη, Finset.nonempty_iff_ne_empty.2 hW⟩
    obtain ⟨s, t, hph⟩ := hn.exists_phases
    refine ⟨s, ?_⟩
    have hst : s = t := by
      unfold readoutOffset at h0
      split_ifs at h0 with hb
      · have hna : η.anti.IsLegalNonempty :=
          ⟨SkewGluing.MarkedInner.isLegal_anti hη hn.2, by
            rw [SkewGluing.MarkedInner.anti_W]; exact hn.2.image _⟩
        rw [ordTheta_eq_phases hna (hn.isPhases_anti hph)] at h0
        omega
      · rw [ordTheta_eq_phases hn hph] at h0
        omega
    rw [← hst] at hph
    exact hph

end SkewRibbonPeriod
