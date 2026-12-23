-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseUniqueQuotient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseUniqueQuotient.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseUniqueQuotient.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveResidueCompose
import SkewRibbonPeriod.Aligned.LiftSection.PositiveInnerPhase

/-!
# Phase uniqueness of the residue quotient of a positive composite

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`): for the literal composite
`ν ∘ A` of a legal nonempty ordinary-(a) coincident mark `ν` of period `q`, phases `(s, s)`, with a
connected outer `A` of span at least two, no residue `τ` with `0 < τ < w`, `τ ≠ s`, carries a
residue quotient `ResidueQuotient E q τ J` with `J` connected of the span of `A`.

The class `τ` of `E` at the blocks `0 ≤ j < span A` reads the single word of the mark at `τ`
(`IsLegal.compose_native`, at the native position `τ`); the cap `0 ∈ Y_J` forces that word to have
`Y = 1`, and the cap `0 ∉ X_J` forces `X = 0`, so `X_J ⊆ {span A}` while `Y_J ⊇ [0, span A)`,
against `|X_J| = |Y_J|`.

Checked by `scripts/check_phase_unique.py`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The two beta lists of a diagram have the same number of elements. -/
theorem card_betaX_eq_card_betaY (D : Diagram) : (betaX D).card = (betaY D).card := by
  set P := (cellProfile D).2 with hP
  unfold betaX betaY
  rw [Finset.card_image_of_injective _ P.xi_strictAnti.injective,
    Finset.card_image_of_injective _ P.zeta_strictAnti.injective]

variable {ω : MarkedInner} {A J : Diagram}

/-- At the blocks `0 ≤ j < span A`, the position `j q + τ` of the composite with `0 < τ < q`,
`τ ≠ s`, reads the words of the inner at `τ`. -/
theorem compose_words_at_residue (h : ω.IsLegalNonempty) (hA : IsConnectedSkew A)
    (hca : ω.case = .a) {s : ℤ} (hph : ω.IsPhases s s) {τ : ℤ} (hτ1 : 0 < τ)
    (hτq : τ < ω.period) (hne : τ ≠ s) {j : ℤ} (hj0 : 0 ≤ j) (hjm : j < (span A : ℤ)) :
    Xw (ω.compose A) (j * ω.period + τ) = Xw ω.E τ ∧
      Yw (ω.compose A) (j * ω.period + τ) = Yw ω.E τ := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hN := span_compose_Z h.1 hA
  have hn := h.1.compose_native (s := s) (t := s) (Or.inr ⟨h.2, hph⟩) (by omega) hA
    (j * ω.period + τ) (by nlinarith) (by rw [hN]; nlinarith)
  have hmod : (j * ω.period + τ) % ω.period = τ := by
    rw [add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt hτ1.le hτq
  have hnat : natPos ω.period (span A) (j * ω.period + τ) = τ := by
    unfold natPos
    rw [if_neg (by nlinarith)]
    have h1 : (j * ω.period + τ - 1) / ω.period = j := by
      have : j * ω.period + τ - 1 = (τ - 1) + ω.period * j := by ring
      rw [this, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      ring
    rw [h1, min_eq_left (by omega)]
    ring
  rw [hca] at hn
  simp only [holesA, holesB, Finset.mem_singleton, hmod] at hn
  rw [hnat] at hn
  exact ⟨hn.1 hne, hn.2 hne⟩

/-- **Phase uniqueness.**  No residue `τ ≠ s` in `(0, w)` carries a residue quotient of the
composite by a connected `J` of the span of `A`, when `span A ≥ 2`. -/
theorem phase_unique (h : ω.IsLegalNonempty) (hA : IsConnectedSkew A) (hJ : IsConnectedSkew J)
    (hca : ω.case = .a) {s : ℤ} (hph : ω.IsPhases s s) (hspan : span J = span A)
    (h2 : 2 ≤ span A) {τ : ℤ} (hτ1 : 0 < τ) (hτw : τ < ω.widthZ) (hne : τ ≠ s) :
    ¬ ResidueQuotient (ω.compose A) ω.period τ J := by
  rintro ⟨hX, hY⟩
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hC : IsConnectedSkew (ω.compose A) := h.1.isConnectedSkew_compose hA
  have hN := span_compose_Z h.1 hA
  have hqτ : τ < ω.period := lt_trans hτw hq
  have W : ∀ j : ℤ, 0 ≤ j → j < (span A : ℤ) →
      Xw (ω.compose A) (j * ω.period + τ) = Xw ω.E τ ∧
        Yw (ω.compose A) (j * ω.period + τ) = Yw ω.E τ :=
    fun j h0 h1 => compose_words_at_residue h hA hca hph hτ1 hqτ hne h0 h1
  have hm0 : (0 : ℤ) < span A := by omega
  -- the word of the inner at `τ` has `X = 0`
  have hXτ : Xw ω.E τ ≠ 1 := by
    intro h1
    have h0 := (W 0 le_rfl hm0).1
    rw [zero_mul, zero_add, h1] at h0
    have hmem : τ ∈ betaX (ω.compose A) ∧ ω.period ∣ τ - τ :=
      ⟨(mem_betaX_iff_Xw hC τ).2 ⟨hτ1, by rw [hN]; nlinarith, h0⟩, by simp⟩
    obtain ⟨x', hx', hx⟩ := (hX τ).1 hmem
    have hx0 : x' = 0 := by
      have : ω.period * x' = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · omega
      · exact h
    have := ((mem_betaX_iff_Xw hJ x').1 hx').1
    omega
  -- and `Y = 1`
  have hYτ : Yw ω.E τ = 1 := by
    have h0 := (W 0 le_rfl hm0).2
    have hJ0 : (0 : ℤ) < span J := by exact_mod_cast (by omega : 0 < span J)
    have hmem := (hY τ).2 ⟨0, (mem_betaY_iff_Yw hJ 0).2 ⟨le_rfl, hJ0, Yw_zero J⟩, by ring⟩
    have h5 := ((mem_betaY_iff_Yw hC τ).1 hmem.1).2.2
    rw [zero_mul, zero_add] at h0
    rw [← h0]; exact h5
  have hR : (span J : ℤ) = span A := by rw [hspan]
  -- `X_J ⊆ {R}`
  have hXsub : betaX J ⊆ {(span A : ℤ)} := by
    intro x' hx'
    obtain ⟨a1, a2, -⟩ := (mem_betaX_iff_Xw hJ x').1 hx'
    rw [Finset.mem_singleton]
    by_contra hne'
    have hlt : x' < (span A : ℤ) := by omega
    have hm := (hX (ω.period * x' + τ)).2 ⟨x', hx', rfl⟩
    have h3 := ((mem_betaX_iff_Xw hC _).1 hm.1).2.2
    have h4 := (W x' (by omega) hlt).1
    rw [mul_comm, h4] at h3
    exact hXτ h3
  -- `Y_J ⊇ [0, R)`
  have hYsup : Finset.Ico (0 : ℤ) (span A) ⊆ betaY J := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hmem : j * ω.period + τ ∈ betaY (ω.compose A) ∧ ω.period ∣ j * ω.period + τ - τ := by
      refine ⟨(mem_betaY_iff_Yw hC _).2 ⟨by nlinarith, by rw [hN]; nlinarith, ?_⟩, ⟨j, by ring⟩⟩
      rw [(W j hj.1 hj.2).2]; exact hYτ
    obtain ⟨y', hy', hy⟩ := (hY _).1 ⟨by rw [mul_comm] at hmem; exact hmem.1, by
      rw [mul_comm]; exact hmem.2⟩
    have : y' = j := by
      have : ω.period * y' = ω.period * j := by linarith
      exact (mul_left_cancel₀ (by omega) this).symm ▸ rfl
    rwa [this] at hy'
  have c1 := Finset.card_le_card hXsub
  have c2 := Finset.card_le_card hYsup
  have c3 := card_betaX_eq_card_betaY J
  rw [Finset.card_singleton] at c1
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at c2
  omega

/-- The same for a translate of the composite. -/
theorem phase_unique_translate (h : ω.IsLegalNonempty) (hA : IsConnectedSkew A)
    (hJ : IsConnectedSkew J) (hca : ω.case = .a) {s : ℤ} (hph : ω.IsPhases s s)
    (hspan : span J = span A) (h2 : 2 ≤ span A) {τ : ℤ} (hτ1 : 0 < τ) (hτw : τ < ω.widthZ)
    (hne : τ ≠ s) (v : ℤ × ℤ) :
    ¬ ResidueQuotient (translate v (ω.compose A)) ω.period τ J := by
  have hC : IsConnectedSkew (ω.compose A) := h.1.isConnectedSkew_compose hA
  rintro ⟨hX, hY⟩
  exact phase_unique h hA hJ hca hph hspan h2 hτ1 hτw hne
    ⟨fun x => by rw [← mem_betaX_translate hC v]; exact hX x,
      fun y => by rw [← mem_betaY_translate hC v]; exact hY y⟩

end SkewRibbonPeriod
