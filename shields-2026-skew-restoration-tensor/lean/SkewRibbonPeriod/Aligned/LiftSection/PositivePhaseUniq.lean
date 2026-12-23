-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositivePhaseUniq.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositivePhaseUniq.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositivePhaseUniq.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveClassForce
import SkewRibbonPeriod.Aligned.LiftSection.PositiveWindowSymmetry
import SkewRibbonPeriod.Aligned.LiftSection.PhaseClosureAssemble
import SkewRibbonPeriod.Aligned.LiftSection.WindowOrientTransfer
import SkewRibbonPeriod.Aligned.LiftSection.LiteralCoreDescent

/-!
# The residue phase of a coincident quotient is the phase of the supplied mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`), with the induction of
`prop:class-quotient`.

`FirstWin E U q` is the first end window comparison of `E` against `U`.  `PosUniq χ₁ χ₂ k b` says:
if the coarse inner of `χ₁` has its first `q`-window inside that of `χ₂` (`q` the period of `χ₂`),
then every residue class `ρ`, `0 ≤ ρ ≤ w`, of its lists that is a connected diagram of span
`k + b` has `ρ` equal to the phase `σ` of the supplied coincident mark.

Proved here: the descent of the window and of the residue quotient through a coincident factor
(`firstWin_descend`, `residueQuotient_decompose`), the orientation step (`rotate_translate_of_firstWin`:
a first window against the half-turn of a factor forces the factor to be its own half-turn up to
translation), and the base case where the parent has a chart through the supplied mark or its
half-turn (`posUniq_direct`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor SkewGluing.MarkedInner

/-- **The first end window of `E` against `U`.** -/
def FirstWin (E U : Diagram) (q : ℤ) : Prop :=
  (∀ x ∈ betaX E, 0 < x → x < q → x ∈ betaX U) ∧ ∀ y ∈ betaY U, y < q → y ∈ betaY E

/-- **The first window descends through a residue quotient.** -/
theorem firstWin_descend {E U V₁ V₂ : Diagram} {d σ q' : ℤ} (hd : 0 < d) (hσ0 : 0 ≤ σ)
    (hσd : σ < d) (hE : ResidueQuotient E d σ V₁) (hU : ResidueQuotient U d σ V₂)
    (h : FirstWin E U (d * q')) : FirstWin V₁ V₂ q' := by
  refine ⟨fun x hx h0 h1 => ?_, fun y hy h1 => ?_⟩
  · have hxE : d * x + σ ∈ betaX E := ((hE.1 _).2 ⟨x, hx, rfl⟩).1
    have hp : 0 < d * x + σ := by nlinarith
    have hl : d * x + σ < d * q' := by nlinarith
    have hxU := h.1 _ hxE hp hl
    obtain ⟨x', hx', e⟩ := (hU.1 _).1 ⟨hxU, ⟨x, by ring⟩⟩
    have : x = x' := mul_left_cancel₀ hd.ne' (by linarith)
    rwa [this]
  · have hyU : d * y + σ ∈ betaY U := ((hU.2 _).2 ⟨y, hy, rfl⟩).1
    have hl : d * y + σ < d * q' := by nlinarith
    have hyE := h.2 _ hyU hl
    obtain ⟨y', hy', e⟩ := (hE.2 _).1 ⟨hyE, ⟨y, by ring⟩⟩
    have : y = y' := mul_left_cancel₀ hd.ne' (by linarith)
    rwa [this]

/-- **A residue quotient modulo `d q'` of a composite through a residue quotient modulo `d` is a
residue quotient of the intermediate diagram.** -/
theorem residueQuotient_decompose {E V J : Diagram} {d q' σ ρ'' : ℤ} (hd : 0 < d)
    (hA : ResidueQuotient E d σ V) (hC : ResidueQuotient E (d * q') (d * ρ'' + σ) J) :
    ResidueQuotient V q' ρ'' J := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · constructor
    · rintro ⟨hx, c, hc⟩
      have hyE : d * x + σ ∈ betaX E := ((hA.1 _).2 ⟨x, hx, rfl⟩).1
      obtain ⟨x', hx', e⟩ := (hC.1 (d * x + σ)).1 ⟨hyE, ⟨c, by linear_combination d * hc⟩⟩
      exact ⟨x', hx', mul_left_cancel₀ hd.ne' (by linarith)⟩
    · rintro ⟨x', hx', rfl⟩
      have hy := (hC.1 (d * q' * x' + (d * ρ'' + σ))).2 ⟨x', hx', rfl⟩
      obtain ⟨x₁, hx₁, e⟩ := (hA.1 (d * q' * x' + (d * ρ'' + σ))).1
        ⟨hy.1, ⟨q' * x' + ρ'', by ring⟩⟩
      have : x₁ = q' * x' + ρ'' := mul_left_cancel₀ hd.ne' (by linarith)
      exact ⟨this ▸ hx₁, x', by ring⟩
  · constructor
    · rintro ⟨hy, c, hc⟩
      have hyE : d * y + σ ∈ betaY E := ((hA.2 _).2 ⟨y, hy, rfl⟩).1
      obtain ⟨y', hy', e⟩ := (hC.2 (d * y + σ)).1 ⟨hyE, ⟨c, by linear_combination d * hc⟩⟩
      exact ⟨y', hy', mul_left_cancel₀ hd.ne' (by linarith)⟩
    · rintro ⟨y', hy', rfl⟩
      have hy := (hC.2 (d * q' * y' + (d * ρ'' + σ))).2 ⟨y', hy', rfl⟩
      obtain ⟨y₁, hy₁, e⟩ := (hA.2 (d * q' * y' + (d * ρ'' + σ))).1
        ⟨hy.1, ⟨q' * y' + ρ'', by ring⟩⟩
      have : y₁ = q' * y' + ρ'' := mul_left_cancel₀ hd.ne' (by linarith)
      exact ⟨this ▸ hy₁, y', by ring⟩

/-- **A first window against the half-turn of a factor forces the factor to be its own
half-turn.**  If `E` is a translate of the composite through the half-turn `ζ*` of `ζ` and `U` a
translate of a composite through `ζ`, and the first window of `E` lies in `U`, then `ζ*` is a
translate of `ζ`. -/
theorem rotate_translate_of_firstWin {ζ : MarkedInner} (hζ : ζ.IsLegal)
    (hk : ζ.W = ∅ ∨ (ζ.W.Nonempty ∧ (ζ.case = .a ∨ ζ.case = .b))) {E U V₁ V₂ : Diagram}
    {t₁ t₂ : ℤ × ℤ} (hV₁ : IsConnectedSkew V₁) (hV₂ : IsConnectedSkew V₂)
    (hE : E = translate t₁ (ζ.rotate.compose V₁)) (hU : U = translate t₂ (ζ.compose V₂)) {q : ℤ}
    (hq : ζ.period ≤ q) (h : FirstWin E U q) : ∃ u : ℤ × ℤ, ζ.rotate = ζ.translate u := by
  have hζ' : ζ.rotate.IsLegal := isLegal_rotate hζ
  have hC₁ : IsConnectedSkew (ζ.rotate.compose V₁) := hζ'.isConnectedSkew_compose hV₁
  have hC₂ : IsConnectedSkew (ζ.compose V₂) := hζ.isConnectedSkew_compose hV₂
  have f₁ := first_window_iff hζ' hV₁
  have f₂ := first_window_iff hζ hV₂
  rw [period_rotate] at f₁
  refine rotate_eq_translate_of_window hζ hk (fun x hx h0 hlt => ?_) (fun y hy hlt => ?_)
  · have hxE : x ∈ betaX E := by
      rw [hE, mem_betaX_translate hC₁]; exact (f₁.1 x h0 hlt).2 hx
    have := h.1 x hxE h0 (by omega)
    rw [hU, mem_betaX_translate hC₂] at this
    exact (f₂.1 x h0 hlt).1 this
  · have hyU : y ∈ betaY U := by
      rw [hU, mem_betaY_translate hC₂]; exact (f₂.2 y hlt).2 hy
    have := h.2 y hyU (by omega)
    rw [hE, mem_betaY_translate hC₁] at this
    exact (f₁.2 y hlt).1 this

/-- **The residue phase is the phase of the supplied mark.** -/
def PosUniq (χ₁ χ₂ : Chart) (k b : ℕ) : Prop :=
  ∀ σ : ℤ, CoinA χ₂.ω σ → FirstWin χ₁.ω.E χ₂.ω.E χ₂.period →
    ∀ (ρ : ℤ) (J : Diagram), IsConnectedSkew J → span J = k + b → 0 ≤ ρ →
      ρ ≤ χ₂.ω.width → ResidueQuotient χ₁.ω.E χ₂.period ρ J → ρ = σ

/-- **The base case.**  If the first parent has a proper chart through the supplied mark or its
half-turn, the residue phase is the phase of the supplied mark. -/
theorem posUniq_direct {n : ℕ} {χ₁ χ₂ : Chart} {k b : ℕ} (H : QuotientHyp n χ₁ χ₂ k b)
    {ψ : Chart} (hψ : ψ.IsProperLegal) (hc : ψ.IsChartOf χ₁.parent)
    (hω : ψ.ω = χ₂.ω ∨ ψ.ω = χ₂.ω.rotate) : PosUniq χ₁ χ₂ k b := by
  intro σ hσ hFW ρ J hJ hsJ hρ0 hρw hQ
  by_cases hw0 : χ₂.ω.width = 0
  · have h1 := hσ.phase_zero hw0
    rw [hw0] at hρw
    have : ρ ≤ 0 := by exact_mod_cast hρw
    omega
  have hwpos : 0 < χ₂.ω.width := Nat.pos_of_ne_zero hw0
  have hηl : χ₂.ω.IsLegal := H.proper₂.2.2.2
  have hq : 0 < χ₂.period := H.proper₂.2.2.2.period_pos
  have hψp : ψ.ω.period = χ₂.ω.period := by
    rcases hω with h | h <;> rw [h]; exact period_rotate _
  have hψw : ψ.ω.width = χ₂.ω.width := by
    rcases hω with h | h <;> rw [h]; exact width_rotate _
  have hψper : ψ.period = χ₂.period := by unfold Chart.period; exact hψp
  have hlt : ψ.period < χ₁.period := by
    rw [H.period, hψper]
    have := H.hk
    nlinarith
  have hdvd : ψ.period ∣ χ₁.period := by
    rw [H.period, hψper]; exact ⟨k, by ring⟩
  obtain ⟨V, t, hV, hV2, hE, -, -⟩ := gluing_divisible hψ H.proper₁ hc
    ⟨0, (SkewGluing.translate_zero).symm⟩ hlt hdvd
  have hψl : ψ.ω.IsLegal := hψ.2.2.2
  have hspE := H.span_E'
  have h2 := MarkedInner.span_compose hV hψl
  have h3 : (span V : ℤ) * χ₂.period = (k + b) * χ₂.period := by
    have h4 : (span χ₁.ω.E : ℤ) = span (ψ.ω.compose V) := by rw [hE, span_translate]
    rw [h4, h2] at hspE
    have e1 : (ψ.ω.width : ℤ) = χ₂.ω.width := by rw [hψw]
    have e2 : ψ.ω.period = χ₂.period := hψper
    rw [e1, e2] at hspE
    linarith
  have hsp : span V = k + b := by exact_mod_cast mul_right_cancel₀ hq.ne' h3
  have hper2 : 2 ≤ χ₂.ω.period := by
    have := H.proper₂.two_le_period
    have h2' : ((χ₂.period.toNat : ℕ) : ℤ) = χ₂.period := H.proper₂.period_toNat
    unfold Chart.period at *
    omega
  have hwlt := hσ.width_lt_period
  -- the phase of the placed mark
  obtain ⟨s, hs, hca, hsσ⟩ : ∃ s, ψ.ω.HasPhases s s ∧ (ψ.ω.case = .a ∨ ψ.ω.case = .b) ∧
      ((ψ.ω = χ₂.ω ∧ s = σ) ∨ (ψ.ω = χ₂.ω.rotate ∧ s = χ₂.ω.widthZ - σ)) := by
    have hk := CoinKind.of_coinA hσ
    rcases hω with h | h
    · exact ⟨σ, by rw [h]; exact hk.hasPhases, by rw [h]; exact hk.case_ab, Or.inl ⟨h, rfl⟩⟩
    · rcases hk with ⟨hW, -, -⟩ | ⟨hW, hp, hcab⟩
      · exact absurd (MarkedInner.width_eq_zero_of_eq_empty hW) hw0
      · refine ⟨χ₂.ω.widthZ - σ, ?_, ?_, Or.inr ⟨h, rfl⟩⟩
        · rw [h]; exact Or.inr ⟨rotate_W_nonempty hW, isPhases_rotate ⟨hηl, hW⟩ hp⟩
        · rw [h, rotate_case]
          rcases hcab with hcab | hcab <;> rw [hcab] <;> simp [AttachCase.rotate]
  have hρper : ρ < ψ.ω.period * (1 : ℕ) := by
    have : (χ₂.ω.width : ℤ) < χ₂.ω.period := hwlt
    rw [hψp]; push_cast; omega
  have hQ' : ResidueQuotient (translate t (ψ.ω.compose V)) (ψ.ω.period * ((1 : ℕ) : ℤ)) ρ J := by
    rw [← hE]
    have e : ψ.ω.period * ((1 : ℕ) : ℤ) = χ₂.period := by rw [hψper.symm]; unfold Chart.period; simp
    rw [e]; exact hQ
  have hsE : (span (translate t (ψ.ω.compose V)) : ℤ) =
      ((k + b : ℕ) : ℤ) * (ψ.ω.period * ((1 : ℕ) : ℤ)) + χ₂.ω.width := by
    rw [← hE, H.span_E']
    have e : ψ.ω.period * ((1 : ℕ) : ℤ) = χ₂.period := by rw [hψper.symm]; unfold Chart.period; simp
    rw [e]; push_cast; ring
  have hfc := class_force hψl hV hJ hs hca (by rw [hψp]; exact hper2) (q' := 1) (R := k + b)
    Nat.one_pos (by have := H.hk; omega) hsJ (by rw [hsp]; simp) hρ0 hρper t (u := χ₂.ω.width)
    (by exact_mod_cast hwpos) (by have : (χ₂.ω.width : ℤ) < χ₂.ω.period := hwlt
                                  rw [hψp]; push_cast; omega) hsE hQ'
  have hρs : ρ = s := by
    rw [Int.emod_eq_of_lt hρ0 (by have := hρper; simpa using this)] at hfc
    exact hfc
  rcases hsσ with ⟨-, h⟩ | ⟨hrot, h⟩
  · rw [hρs, h]
  · -- the half-turn placement: the window forces `2 σ = w`
    have hσn : χ₂.ω.IsLegalNonempty := by
      rcases CoinKind.of_coinA hσ with ⟨hW, -, -⟩ | ⟨hW, -, -⟩
      · exact absurd (MarkedInner.width_eq_zero_of_eq_empty hW) hw0
      · exact ⟨hηl, hW⟩
    obtain ⟨σ', hσ'⟩ : ∃ σ', χ₂.ω.IsPhases σ' σ' := by
      rcases CoinKind.of_coinA hσ with ⟨hW, -, -⟩ | ⟨hW, hp, -⟩
      · exact absurd (MarkedInner.width_eq_zero_of_eq_empty hW) hw0
      · exact ⟨σ, hp⟩
    have hσσ : σ' = σ := by
      rcases CoinKind.of_coinA hσ with ⟨hW, -, -⟩ | ⟨hW, hp, -⟩
      · exact absurd (MarkedInner.width_eq_zero_of_eq_empty hW) hw0
      · exact isPhases_lower_unique hσ' hp
    rw [hσσ] at hσ'
    have hC : IsConnectedSkew (ψ.ω.compose V) := hψl.isConnectedSkew_compose hV
    have hfw := first_window_iff hψl hV
    have hcaη : χ₂.ω.case = .a ∨ χ₂.ω.case = .b := by
      rcases CoinKind.of_coinA hσ with ⟨hW, -, -⟩ | ⟨hW, -, hcab⟩
      · exact absurd (MarkedInner.width_eq_zero_of_eq_empty hW) hw0
      · exact hcab
    have h2σ : 2 * σ = χ₂.ω.widthZ := by
      refine phase_eq_of_window hσn hcaη hσ' ?_ ?_
      · intro x hx h0 hlt
        have hxψ : x ∈ betaX ψ.ω.E := by rw [hrot]; exact hx
        have hxE : x ∈ betaX χ₁.ω.E := by
          rw [hE, mem_betaX_translate hC]
          exact (hfw.1 x h0 (by rw [hψp]; exact hlt)).2 hxψ
        exact hFW.1 x hxE h0 (by have : χ₂.period = χ₂.ω.period := rfl; omega)
      · intro y hy hlt
        have hyE := hFW.2 y hy (by have : χ₂.period = χ₂.ω.period := rfl; omega)
        rw [hE, mem_betaY_translate hC] at hyE
        have := (hfw.2 y (by rw [hψp]; exact hlt)).1 hyE
        rw [hrot] at this
        exact this
    rw [hρs, h]
    omega

end SkewRibbonPeriod
