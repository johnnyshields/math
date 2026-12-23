/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.Comparison
import SkewRibbonPeriod.Alternative.Mix10Comparison
import SkewRibbonPeriod.Alternative.Mix01Comparison
import SkewRibbonPeriod.Main.FilterWindows.HallRevMain
import SkewRibbonPeriod.Main.Filter.OrdinaryZero
import SkewRibbonPeriod.Main.PeriodRigidityUnconditional

/-!
# The alternative scalar on an actual comparison

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `prop:alternative-scalar`): "In the positive distinct-phase
line-outer setting, the original whole ordinary scalar gives `Ê = F̂` literally.  The whole mixed
scalar gives `Z_F̂ ⊆ Z_Ê` in Boolean state `10` and the reverse inclusion in state `01`."

`mixed_state_dichotomy` is the Hall dichotomy of a mixed competing chart: exactly one of the two
Boolean states `10` (`σ ∈ C_R`, `σ ∉ C_+`) and `01` (`τ ∈ I_L`, `τ ∉ I_-`) holds.
`alternative_scalar` assembles the three comparisons with no state hypothesis.  For an ordinary
competing chart the clocked zero of the source or of its antitranspose at `λ = a + σ - τ` is
produced from the line chart (`ordinary_zero_of_line`, `clockIdentity`), and the modified cofaces
of that diagram coincide; for a mixed one the state is decided by `mixed_state_dichotomy` and the
corresponding inclusion holds.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response CapTemplate Finset

/-- The ordinary alternative conclusion for `S`: the modified cofaces `Ê` and `F̂` have the same
full beta lists. -/
def AltOrdStmt (S : Diagram) (q r : ℕ) (σ τ : ℤ) : Prop :=
  rowsEg (univ.image (cellProfile S).2.xi)
      ((cellProfile S).2.xi 0 - (q : ℤ) - r + σ) ((cellProfile S).2.xi 0 - (q : ℤ)) =
    rowsF (univ.image (cellProfile S).2.xi) (q : ℤ) ∧
  colsE (univ.image (cellProfile S).2.zeta) ((cellProfile S).2.xi 0 - (q : ℤ)) =
    colsFg (univ.image (cellProfile S).2.zeta) (q : ℤ) τ

/-- The mixed state `10` conclusion: `Z_F̂ ⊆ Z_Ê`. -/
def AltMix10Stmt (F : Diagram) (q r : ℕ) (σ τ : ℤ) : Prop :=
  rowsF (univ.image (cellProfile F).2.xi) (q : ℤ) ∩
        colsFg (univ.image (cellProfile F).2.zeta) (q : ℤ) τ ⊆
      Alt.rowsE10 (univ.image (cellProfile F).2.xi) ((cellProfile F).2.xi 0 - (q : ℤ)) ∩
        Alt.colsE10 (univ.image (cellProfile F).2.zeta) ((cellProfile F).2.xi 0 - (q : ℤ))
          ((cellProfile F).2.xi 0 - (q : ℤ) - r + σ)

/-- The mixed state `01` conclusion: `Z_Ê ⊆ Z_F̂`. -/
def AltMix01Stmt (F : Diagram) (q r : ℕ) (σ τ : ℤ) : Prop :=
  rowsEg (univ.image (cellProfile F).2.xi)
        ((cellProfile F).2.xi 0 - (q : ℤ) - r + σ) ((cellProfile F).2.xi 0 - (q : ℤ)) ∩
      colsE (univ.image (cellProfile F).2.zeta) ((cellProfile F).2.xi 0 - (q : ℤ)) ⊆
    Alt.rowsF01 (univ.image (cellProfile F).2.xi) (q : ℤ) τ ∩
      Alt.colsFs (univ.image (cellProfile F).2.zeta) (q : ℤ)

section

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **The Boolean state dichotomy of a mixed comparison** (`HallPairData.dich`): exactly one of the
states `10` and `01` holds. -/
theorem mixed_state_dichotomy (x : CapCtx c A B g L r σ τ) (hm : χ'.ω.case.IsMixed) :
    ((σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus F r) ∧
        ¬ (τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus F r)) ∨
      (¬ (σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus F r) ∧
        (τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus F r)) := by
  have hT : TypeCompat := typeCompat
  have hFc := connected_source x
  have hPF := hasPHeights_source x
  have hAL := hAL_source x
  obtain ⟨hB1, hBL, hast⟩ := ctx_numbers x
  have hW := ctx_hall x hm
  have hmχ : χ.ω.case.IsMixed := (hT c x).mp hm
  have hcase : χ.ω.case = .c ∨ χ.ω.case = .d := by
    cases hc : χ.ω.case <;> simp [AttachCase.IsMixed, hc] at hmχ ⊢
  rcases hcase with hc | hd
  · obtain ⟨T', d, -, k2⟩ := actualBase_AT c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2
      x.hcop x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inr hc)
    have hk := k2 hc
    have hspA : span (antitranspose F) = L * g + r := by rw [span_antitranspose]; exact x.hspan
    obtain ⟨n1, n2, n3, n4, n5⟩ := band_numerics hspA x.hr0 x.hrg x.hBA hAL hB1
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ :=
      hybrid_lists (isConnectedSkew_antitranspose hFc) d hk x.hr0 n5 n1 n2 n3
    rw [antitranspose_antitranspose] at l1 l2 l3 l4 l5 l6 l10 l11
    obtain ⟨e1, e2, e3, e4⟩ := d.dual_ref (isConnectedSkew_antitranspose hFc) hspA x.hr0 x.hrg
      x.hBA hAL hB1
    rw [antitranspose_antitranspose] at e1 e2 e3 e4
    have dB : ColBase F g r A σ τ T'.dual :=
      ⟨x.hr0, d.hc, e1, e2, e3, e4, l1, l2, l3, l4, l5, l7, l8, l6, l9, l10, l11⟩
    have P := hallPair_col x dB
    exact P.dich hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
  · obtain ⟨T, d, -, k2⟩ := actualBase_F c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hBA x.hB2
      x.hcop x.hspan x.hr0 x.hrg x.hσ0 x.hσc x.hτ0 x.hτc x.hpr (Or.inr hd)
    have dB : RowBase F g r A σ τ T :=
      ⟨x.hr0, d.hA, d.hc, d.h1, d.h2, d.h3, d.h4, d.hU, d.hL, d.hcap, d.hcols, d.e1, d.e2, d.e3,
        d.e4, d.hσ, d.hτ, x.hσc, x.hτ0⟩
    have P := hallPair_row x dB
    have h := P.dich hFc hPF x.hspan x.hr0 x.hrg hB1 hBL hast hW
    rw [dB.hσ, dB.hτ] at h
    exact h

/-- **The clocked zero of an ordinary competing chart at `λ = a + σ - τ`**, on the source or, for
the negative clock, on its antitranspose. -/
theorem ordinary_clock_zero (x : CapCtx c A B g L r σ τ) (hm : ¬ χ'.ω.case.IsMixed) :
    ∃ S : Diagram, (S = F ∨ S = antitranspose F) ∧ ClockZero S B g L σ τ := by
  have hq : 0 < B * g :=
    Nat.mul_pos (by have := x.hB2; omega) (by have := x.hr0; have := x.hrg; omega)
  obtain ⟨lam, hz, -⟩ := ordinary_zero_of_line c hm x.hCl
  rw [x.hqB] at hz
  rcases clockIdentity c x hm lam hz with h | h
  · refine ⟨F, Or.inl rfl, ?_⟩
    unfold ClockZero
    rw [← h]
    exact hz
  · have hFc := connected_source x
    have hz' : clockDer (B * g) (-capClock B g L σ τ) (cellProfile F).2.schur = 0 := by
      rw [← h]
      exact hz
    exact ⟨antitranspose F, Or.inr rfl, clockZero_anti_of_neg hq hFc hz'⟩

/-- **`prop:alternative-scalar`.**  On an actual comparison in the positive distinct-phase
line-outer setting, with no hypothesis on the Boolean state: an ordinary competing chart has a
clocked zero of the source or its antitranspose, and the modified cofaces `Ê = F̂` have the same
full beta lists; a mixed one is in exactly one Boolean state, `10` with `Z_F̂ ⊆ Z_Ê` or `01` with
`Z_Ê ⊆ Z_F̂`. -/
theorem alternative_scalar (x : CapCtx c A B g L r σ τ) :
    (¬ χ'.ω.case.IsMixed → ∃ S : Diagram, (S = F ∨ S = antitranspose F) ∧
      ClockZero S B g L σ τ ∧ AltOrdStmt S (B * g) r σ τ) ∧
    (χ'.ω.case.IsMixed →
      ((σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus F r) ∧
          ¬ (τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus F r) ∧
          AltMix10Stmt F (B * g) r σ τ) ∨
        (¬ (σ ∈ refColsOf F ((B * g : ℕ) : ℤ) r ∧ σ ∉ Cplus F r) ∧
          (τ ∈ lowRowsOf F ((B * g : ℕ) : ℤ) r ∧ τ ∉ Iminus F r) ∧
          AltMix01Stmt F (B * g) r σ τ)) := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨S, hS, hz⟩ := ordinary_clock_zero x hm
    exact ⟨S, hS, hz, alt_ordinary_comparison x hm S hS hz⟩
  · rcases mixed_state_dichotomy x hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, alt_mixed10_comparison x hm h1⟩
    · exact Or.inr ⟨h1, h2, alt_mixed01_comparison x hm h2⟩

end

end SkewRibbonPeriod
