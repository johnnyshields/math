-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseClosure.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseClosure.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseClosure.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientCompose
import SkewRibbonPeriod.Aligned.LiftSection.PositiveLists
import SkewRibbonPeriod.ClassQuotient.Reassociation
import SkewRibbonPeriod.ClassQuotient.ClassQuotient
import SkewGluing.Decoder.Native
import SkewGluing.Decoder.Ports

/-!
# The phases of a reassociation through a coincident mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`), with the induction of
`prop:class-quotient`.

If a positive ordinary-(a) coincident mark `η` on `ζ ∘ V` is the reassociation
`η ∘ C = ζ ∘ (μ ∘ γ C)` of a legal `ζ` of period at least two and a legal `μ`, then `ζ` and `μ`
are each empty or ordinary coincident, with phases `σ` and `τ'` and `τ = d τ' + σ`
(`phaseClosure_ab`).  The comparison reads the two variable slots of `η ∘ C` at the residue `τ`
(`MarkedInner.IsLegal.compose_ports`) against the slots of `ζ` and of `μ`; every other position
repeats the native word and is independent of `C` (`MarkedInner.IsLegal.compose_native`), which
forces the residue of `τ` to be a hole of `ζ` in both words, and then the residue of `τ'` to be a
hole of `μ` in both words.  The test outers are the two-cell row and its antitransposition.

**Differs from the paper's route.**  The case of the two marks is not always (a) for both: a case-(b)
coincident `ζ` with `μ` of case (b), or with `μ` empty and `γ` the antitransposition, also
reassociates to an ordinary-(a) coincident `η`, because the antitranspositions cancel.  The statement
`PhaseClosure` of `PositiveQuotientLists` (both marks empty or ordinary-(a) coincident) is false
there (`scripts/check_phase_closure_cases.py`); the corrected closure is `PhaseClosureAB`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **A legal mark that is ordinary-(b) coincident of positive width, with its phase.** -/
def CoinB (ω : MarkedInner) (σ : ℤ) : Prop :=
  ω.IsLegal ∧ ω.W.Nonempty ∧ ω.case = .b ∧ ω.IsPhases σ σ

/-- **The phases of a reassociation, corrected.**  A positive ordinary-(a) coincident mark `η`
on `ζ ∘ V` that is the reassociation of `ζ` and `μ` has `ζ` empty or coincident and `μ` empty or
coincident, with `τ = d τ' + σ`: either both of case (a), or `ζ` of case (b) and `μ` of case (b)
(with `γ` the identity) or empty (with `γ` the antitransposition). -/
def PhaseClosureAB : Prop :=
  ∀ {ζ η μ : MarkedInner} {V : Diagram} {γ : Diagram → Diagram} {τ : ℤ},
    ζ.IsLegal → 2 ≤ ζ.period → IsConnectedSkew V → η.E = ζ.compose V →
    MarkedInner.IsReassociation ζ η V μ γ → CoinA η τ → 0 < η.width →
    ∃ σ τ' : ℤ, τ = ζ.period * τ' + σ ∧
      ((CoinA ζ σ ∧ CoinA μ τ') ∨
        (CoinB ζ σ ∧ (CoinB μ τ' ∨ (CoinA μ τ' ∧ μ.W = ∅))))

/-- **An empty or ordinary coincident mark of phase `ρ`.** -/
def CoinKind (ω : MarkedInner) (ρ : ℤ) : Prop :=
  (ω.W = ∅ ∧ ρ = 0 ∧ ω.case = .a) ∨
    (ω.W.Nonempty ∧ ω.IsPhases ρ ρ ∧ (ω.case = .a ∨ ω.case = .b))

theorem CoinKind.hasPhases {ω : MarkedInner} {ρ : ℤ} (h : CoinKind ω ρ) : ω.HasPhases ρ ρ := by
  rcases h with ⟨hW, h0, -⟩ | ⟨hW, hp, -⟩
  · exact Or.inl ⟨hW, h0, h0⟩
  · exact Or.inr ⟨hW, hp⟩

theorem CoinKind.case_ab {ω : MarkedInner} {ρ : ℤ} (h : CoinKind ω ρ) :
    ω.case = .a ∨ ω.case = .b := by
  rcases h with ⟨-, -, hc⟩ | ⟨-, -, hc⟩
  · exact Or.inl hc
  · exact hc

theorem CoinKind.coinA {ω : MarkedInner} {ρ : ℤ} (hω : ω.IsLegal) (h : CoinKind ω ρ)
    (hc : ω.case = .a) : CoinA ω ρ := by
  rcases h with ⟨hW, h0, -⟩ | ⟨hW, hp, -⟩
  · exact ⟨hω, Or.inl ⟨hW, h0⟩⟩
  · exact ⟨hω, Or.inr ⟨hW, hc, hp⟩⟩

theorem CoinKind.coinB {ω : MarkedInner} {ρ : ℤ} (hω : ω.IsLegal) (h : CoinKind ω ρ)
    (hc : ω.case = .b) : CoinB ω ρ := by
  rcases h with ⟨-, -, hc'⟩ | ⟨hW, hp, -⟩
  · rw [hc] at hc'; exact absurd hc' (by decide)
  · exact ⟨hω, hW, hc, hp⟩

/-- A nonempty coincident mark of case (a) is `CoinKind`. -/
theorem CoinKind.of_coinA {ω : MarkedInner} {ρ : ℤ} (h : CoinA ω ρ) : CoinKind ω ρ := by
  rcases h.2 with ⟨hW, h0⟩ | ⟨hW, hc, hp⟩
  · exact Or.inl ⟨hW, h0, (show ω.IsLegalEmpty from ⟨h.1, hW⟩).case_a⟩
  · exact Or.inr ⟨hW, hp, Or.inl hc⟩

/-- The two variable slots of a composite through an empty or ordinary coincident mark read the
outer words, or their complements and exchange for case (b). -/
theorem CoinKind.slot {ω : MarkedInner} {σ : ℤ} (hω : ω.IsLegal) (hk : CoinKind ω σ)
    {A : Diagram} (hA : IsConnectedSkew A) {j : ℤ} (hj0 : 0 ≤ j) (hj : j ≤ (span A : ℤ)) :
    (ω.case = .a ∧ Xw (ω.compose A) (j * ω.period + σ) = Xw A j ∧
        Yw (ω.compose A) (j * ω.period + σ) = Yw A j) ∨
      (ω.case = .b ∧ Xw (ω.compose A) (j * ω.period + σ) = 1 - Yw A j ∧
        Yw (ω.compose A) (j * ω.period + σ) = 1 - Xw A j) := by
  have hp := hω.compose_ports hk.hasPhases hA j hj0 hj
  rcases hk.case_ab with hc | hc
  · rw [hc] at hp
    simp only [portDecode, Prod.mk.injEq] at hp
    exact Or.inl ⟨hc, hp.1, hp.2⟩
  · rw [hc] at hp
    simp only [portDecode, Prod.mk.injEq] at hp
    exact Or.inr ⟨hc, by omega, by omega⟩

/-- Two composites through a legal mark with outers of the same span have the same word at every
position that is not a hole. -/
theorem words_eq_off_holes {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t)
    (hf : 2 ≤ ω.period) {A₁ A₂ : Diagram} (h₁ : IsConnectedSkew A₁) (h₂ : IsConnectedSkew A₂)
    (hs : span A₁ = span A₂) {k : ℤ} (hk0 : 0 ≤ k) (hk : k ≤ (span (ω.compose A₁) : ℤ)) :
    (k % ω.period ∉ holesB ω.case s t → Xw (ω.compose A₁) k = Xw (ω.compose A₂) k) ∧
    (k % ω.period ∉ holesA ω.case s t → Yw (ω.compose A₁) k = Yw (ω.compose A₂) k) := by
  have hk' : k ≤ (span (ω.compose A₂) : ℤ) := by
    have e1 := span_compose_Z hω h₁
    have e2 := span_compose_Z hω h₂
    rw [hs] at e1
    omega
  have n1 := hω.compose_native hph hf h₁ k hk0 hk
  have n2 := hω.compose_native hph hf h₂ k hk0 hk'
  rw [hs] at n1
  exact ⟨fun h => by rw [n1.1 h, n2.1 h], fun h => by rw [n1.2 h, n2.2 h]⟩

/-- **A residue at which both words depend on the outer is a hole in both.**  If the closed words
of the composites through two outers of the same span differ at `k` in both coordinates, then the
mark is empty or ordinary coincident of phase `k mod q`. -/
theorem coinKind_of_words_differ {ω : MarkedInner} (hω : ω.IsLegal) (hf : 2 ≤ ω.period)
    {A₁ A₂ : Diagram} (h₁ : IsConnectedSkew A₁) (h₂ : IsConnectedSkew A₂)
    (hs : span A₁ = span A₂) {k : ℤ} (hk0 : 0 ≤ k) (hk : k ≤ (span (ω.compose A₁) : ℤ))
    (hX : Xw (ω.compose A₁) k ≠ Xw (ω.compose A₂) k)
    (hY : Yw (ω.compose A₁) k ≠ Yw (ω.compose A₂) k) :
    CoinKind ω (k % ω.period) := by
  by_cases hW : ω.W = ∅
  · have hc := (show ω.IsLegalEmpty from ⟨hω, hW⟩).case_a
    have hph : ω.HasPhases 0 0 := Or.inl ⟨hW, rfl, rfl⟩
    have h := words_eq_off_holes hω hph hf h₁ h₂ hs hk0 hk
    have hB : k % ω.period ∈ holesB ω.case 0 0 := by
      by_contra hn
      exact hX (h.1 hn)
    simp only [holesB, hc, Finset.mem_singleton] at hB
    exact Or.inl ⟨hW, hB, hc⟩
  · have hWne : ω.W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW
    obtain ⟨s, t, hp⟩ := (show ω.IsLegalNonempty from ⟨hω, hWne⟩).exists_phases
    have hph : ω.HasPhases s t := Or.inr ⟨hWne, hp⟩
    have h := words_eq_off_holes hω hph hf h₁ h₂ hs hk0 hk
    have hB : k % ω.period ∈ holesB ω.case s t := by
      by_contra hn
      exact hX (h.1 hn)
    have hA : k % ω.period ∈ holesA ω.case s t := by
      by_contra hn
      exact hY (h.2 hn)
    refine Or.inr ⟨hWne, ?_⟩
    cases hc : ω.case
    · simp only [holesA, holesB, hc, Finset.mem_singleton] at hA hB
      rw [← hB] at hp
      rw [← hA] at hp
      exact ⟨hp, Or.inl rfl⟩
    · simp only [holesA, holesB, hc, Finset.mem_singleton] at hA hB
      rw [← hB] at hp
      rw [← hA] at hp
      exact ⟨hp, Or.inr rfl⟩
    · simp [holesA, hc] at hA
    · simp [holesB, hc] at hB

/-- **The phases of a reassociation through a coincident mark** (corrected closure). -/
theorem phaseClosure_ab : PhaseClosureAB := by
  intro ζ η μ V γ τ hζ hd2 _hV _hE hR hco hw
  have hηl : η.IsLegal := hco.1
  have hpos := hco.phase_range hw
  obtain ⟨hWη, hcaη, hphη⟩ : η.W.Nonempty ∧ η.case = .a ∧ η.IsPhases τ τ := by
    rcases hco.2 with ⟨hW, -⟩ | h
    · exfalso
      have := MarkedInner.width_eq_zero_of_eq_empty hW
      omega
    · exact h
  have hμl : μ.IsLegal := hR.legal
  obtain ⟨hper, hwid⟩ := IsReassociation.period_width hζ hηl hμl hR
  have hηk : CoinKind η τ := Or.inr ⟨hWη, hphη, Or.inl hcaη⟩
  have hnζ := hζ.2.2.1
  have hnμ := hμl.2.2.1
  simp only [MarkedInner.IsNarrow, MarkedInner.period, MarkedInner.width] at hnζ hnμ
  have hdpos : 0 < ζ.period := by omega
  have hqμ : 0 < μ.period := hμl.period_pos
  have hqη : 0 < η.period := hηl.period_pos
  -- the test outers: the two-cell row and its antitransposition
  have hC₁ : IsConnectedSkew (rowCells 0 ((2 : ℕ) : ℤ)) := isConnectedSkew_rowCells (by norm_num)
  have hC₂ : IsConnectedSkew (antitranspose (rowCells 0 ((2 : ℕ) : ℤ))) :=
    isConnectedSkew_antitranspose hC₁
  have hs₁ : (span (rowCells 0 ((2 : ℕ) : ℤ)) : ℤ) = 2 := by
    have := span_row (j := 2)
    exact_mod_cast this
  have hs₂ : (span (antitranspose (rowCells 0 ((2 : ℕ) : ℤ))) : ℤ) = 2 := by
    rw [span_antitranspose]; exact hs₁
  have hX₁ : Xw (rowCells 0 ((2 : ℕ) : ℤ)) 1 = 0 := by
    rw [Xw_row (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hY₁ : Yw (rowCells 0 ((2 : ℕ) : ℤ)) 1 = 0 := by
    rw [Yw_row (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hX₂ : Xw (antitranspose (rowCells 0 ((2 : ℕ) : ℤ))) 1 = 1 := by
    rw [Xw_antitranspose hC₁ (by norm_num) (by omega), hY₁]; norm_num
  have hY₂ : Yw (antitranspose (rowCells 0 ((2 : ℕ) : ℤ))) 1 = 1 := by
    rw [Yw_antitranspose hC₁ (by norm_num) (by omega), hX₁]; norm_num
  set C₁ := rowCells 0 ((2 : ℕ) : ℤ) with hC₁def
  set C₂ := antitranspose C₁ with hC₂def
  -- the reassociated composite, its span and its slot at `τ`
  set p : ℤ := 1 * η.period + τ with hp
  have hγc : ∀ {C : Diagram}, IsConnectedSkew C → IsConnectedSkew (γ C) :=
    fun hC => hR.connected_gamma hC
  have hWc : ∀ {C : Diagram}, IsConnectedSkew C → IsConnectedSkew (μ.compose (γ C)) :=
    fun hC => hμl.isConnectedSkew_compose (hγc hC)
  have hspW : ∀ {C : Diagram}, IsConnectedSkew C → (span C : ℤ) = 2 →
      (span (μ.compose (γ C)) : ℤ) = 2 * μ.period + μ.widthZ := by
    intro C hC h2
    rw [span_compose_Z hμl (hγc hC), gamma_span hR C, h2]
  have hspE : ∀ {C : Diagram}, IsConnectedSkew C → (span C : ℤ) = 2 →
      (span (ζ.compose (μ.compose (γ C))) : ℤ) = 2 * η.period + η.widthZ := by
    intro C hC h2
    rw [← hR.compose_eq C hC, span_compose_Z hηl hC, h2]
  have hple : p ≤ 2 * η.period + η.widthZ := by
    have : τ < η.widthZ := hpos.2
    simp only [hp]; omega
  have key : ∀ {C : Diagram}, IsConnectedSkew C → (span C : ℤ) = 2 →
      Xw (ζ.compose (μ.compose (γ C))) p = Xw C 1 ∧ Yw (ζ.compose (μ.compose (γ C))) p = Yw C 1 := by
    intro C hC h2
    rw [← hR.compose_eq C hC]
    rcases hηk.slot hηl hC (j := 1) (by norm_num) (by omega) with h | h
    · exact ⟨h.2.1, h.2.2⟩
    · rw [hcaη] at h; exact absurd h.1 (by decide)
  -- the residue of `τ` is a hole of `ζ` in both words
  have hzk : CoinKind ζ (p % ζ.period) := by
    refine coinKind_of_words_differ hζ hd2 (hWc hC₁) (hWc hC₂) ?_ (k := p) (by omega) ?_ ?_ ?_
    · have h1 := hspW hC₁ hs₁
      have h2 := hspW hC₂ hs₂
      have h1' : (span (μ.compose (γ C₁)) : ℤ) = span (μ.compose (γ C₂)) := by rw [h1, h2]
      exact_mod_cast h1'
    · rw [hspE hC₁ hs₁]; exact hple
    · rw [(key hC₁ hs₁).1, (key hC₂ hs₂).1, hX₁, hX₂]; norm_num
    · rw [(key hC₁ hs₁).2, (key hC₂ hs₂).2, hY₁, hY₂]; norm_num
  set σ : ℤ := p % ζ.period with hσ
  set τ' : ℤ := τ / ζ.period with hτ'
  have hσeq : σ = τ % ζ.period := by
    simp only [hσ, hp, hper]
    rw [show 1 * (ζ.period * μ.period) + τ = τ + ζ.period * μ.period by ring]
    exact Int.add_mul_emod_self_left τ ζ.period μ.period
  have hτeq : τ = ζ.period * τ' + σ := by
    rw [hσeq]; exact (Int.mul_ediv_add_emod τ ζ.period).symm
  have hσ0 : 0 ≤ σ := by rw [hσeq]; exact Int.emod_nonneg _ hdpos.ne'
  have hτ'0 : 0 ≤ τ' := Int.ediv_nonneg hpos.1.le hdpos.le
  have hτ'w : τ' ≤ μ.widthZ := by
    have h1 : ζ.period * τ' < ζ.period * (μ.widthZ + 1) := by
      have h5 : τ < η.width := hpos.2
      have h6 : (ζ.width : ℤ) < ζ.period := hnζ.2
      have h7 : (η.width : ℤ) = ζ.period * μ.width + ζ.width := hwid
      simp only [MarkedInner.widthZ]
      nlinarith
    have := lt_of_mul_lt_mul_left h1 hdpos.le
    omega
  have hμw : μ.widthZ < μ.period := hnμ.2
  set j' : ℤ := 1 * μ.period + τ' with hj'
  have hj'le : j' ≤ 2 * μ.period + μ.widthZ := by simp only [hj']; omega
  have hpeq : j' * ζ.period + σ = p := by
    simp only [hj', hp, hper]
    linear_combination (-1 : ℤ) * hτeq
  -- the slot of `ζ`
  have zl : ∀ {C : Diagram}, IsConnectedSkew C → (span C : ℤ) = 2 →
      (ζ.case = .a ∧ Xw (μ.compose (γ C)) j' = Xw C 1 ∧ Yw (μ.compose (γ C)) j' = Yw C 1) ∨
      (ζ.case = .b ∧ Xw (μ.compose (γ C)) j' = 1 - Yw C 1 ∧
        Yw (μ.compose (γ C)) j' = 1 - Xw C 1) := by
    intro C hC h2
    have hk := key hC h2
    rw [← hpeq] at hk
    rcases hzk.slot hζ (hWc hC) (j := j') (by omega) (by rw [hspW hC h2]; exact hj'le) with h | h
    · exact Or.inl ⟨h.1, by omega, by omega⟩
    · exact Or.inr ⟨h.1, by omega, by omega⟩
  have hμq : μ.widthZ < μ.period := hμw
  have hτ'q : τ' < μ.period := by omega
  have hjmod : j' % μ.period = τ' := by
    simp only [hj']
    rw [show 1 * μ.period + τ' = τ' + μ.period * 1 by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hτ'0 hτ'q
  have hsγ : span (γ C₁) = span (γ C₂) := by rw [gamma_span hR, gamma_span hR]; simp only [hC₂def, span_antitranspose]
  have hμk : CoinKind μ τ' := by
    by_cases hμ1 : 2 ≤ μ.period
    · have hspγ1 : (span (γ C₁) : ℤ) = 2 := by rw [gamma_span hR]; exact hs₁
      have hle : j' ≤ (span (μ.compose (γ C₁)) : ℤ) := by
        rw [hspW hC₁ hs₁]; exact hj'le
      have := coinKind_of_words_differ hμl hμ1 (hγc hC₁) (hγc hC₂) hsγ (k := j') (by omega) hle
        (by
          obtain h1 := zl hC₁ hs₁
          obtain h2 := zl hC₂ hs₂
          rcases h1 with ⟨c1, a1, -⟩ | ⟨c1, a1, -⟩ <;> rcases h2 with ⟨c2, a2, -⟩ | ⟨c2, a2, -⟩ <;>
            first | omega | exact absurd (c1.symm.trans c2) (by decide))
        (by
          obtain h1 := zl hC₁ hs₁
          obtain h2 := zl hC₂ hs₂
          rcases h1 with ⟨c1, -, a1⟩ | ⟨c1, -, a1⟩ <;> rcases h2 with ⟨c2, -, a2⟩ | ⟨c2, -, a2⟩ <;>
            first | omega | exact absurd (c1.symm.trans c2) (by decide))
      rwa [hjmod] at this
    · have hμ1' : μ.period = 1 := by omega
      have hw0 : μ.width = 0 := by
        have : (μ.width : ℤ) < μ.period := hnμ.2
        omega
      have hWμ : μ.W = ∅ := width_zero_iff.mp hw0
      have hτ'0' : τ' = 0 := by
        have : μ.widthZ = 0 := by simp [MarkedInner.widthZ, hw0]
        omega
      exact Or.inl ⟨hWμ, hτ'0', (show μ.IsLegalEmpty from ⟨hμl, hWμ⟩).case_a⟩
  -- the slots of `μ` against those of `ζ`
  have hmu := hμk.slot hμl (hγc hC₁) (j := 1) (by norm_num) (by rw [gamma_span hR]; omega)
  have hzz := zl hC₁ hs₁
  have hjj : (1 : ℤ) * μ.period + τ' = j' := hj'.symm
  rw [hjj] at hmu
  have hAv : (Xw (γ C₁) 1 = 0 ∧ Yw (γ C₁) 1 = 0 ∧ γ = id) ∨
      (Xw (γ C₁) 1 = 1 ∧ Yw (γ C₁) 1 = 1 ∧ μ.W = ∅) := by
    rcases hR.gamma with h | ⟨h, hW⟩
    · left; rw [h]; exact ⟨hX₁, hY₁, rfl⟩
    · right
      rw [h]
      refine ⟨?_, ?_, hW⟩
      · rw [Xw_antitranspose hC₁ (by norm_num) (by omega), hY₁]; norm_num
      · rw [Yw_antitranspose hC₁ (by norm_num) (by omega), hX₁]; norm_num
  have hζk := hzk
  have hμc : μ.case = .a ∨ μ.case = .b := hμk.case_ab
  refine ⟨σ, τ', hτeq, ?_⟩
  rcases hzz with ⟨hza, z1, z2⟩ | ⟨hzb, z1, z2⟩
  · left
    rcases hmu with ⟨hma, m1, m2⟩ | ⟨hmb, m1, m2⟩
    · exact ⟨hζk.coinA hζ hza, hμk.coinA hμl hma⟩
    · exfalso
      rcases hAv with ⟨a1, a2, -⟩ | ⟨a1, a2, hW⟩
      · omega
      · have := (show μ.IsLegalEmpty from ⟨hμl, hW⟩).case_a
        rw [hmb] at this
        exact absurd this (by decide)
  · right
    refine ⟨hζk.coinB hζ hzb, ?_⟩
    rcases hmu with ⟨hma, m1, m2⟩ | ⟨hmb, m1, m2⟩
    · rcases hAv with ⟨a1, a2, -⟩ | ⟨a1, a2, hW⟩
      · exfalso; omega
      · exact Or.inr ⟨hμk.coinA hμl hma, hW⟩
    · exact Or.inl (hμk.coinB hμl hmb)

end SkewRibbonPeriod
