/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SmallerGrid.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SubgroupDefs
import SkewRestorationClock.Domino.SmallerSlots

/-!
# `lem:smaller` at an arbitrary grid

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`sec:individual`, `lem:smaller`): "Let \(1<g<p\), \(g\mid p\).  Suppose in each source reading the
individual upper row lists on rows off the \(g\)-grid have period \(g\), including their
missing-end zeros.  Then the source domino composition has a proper legal chart of pitch \(g\)."

* `RowPeriodic g M`: for every upper reach `a < p`, the list of signed degree `-a` repeats under
  input translation by `g` on the rows off the `g`-grid (output `i - a` not divisible by `g`).
  Inputs are read modulo `p`, so the zeros at the missing end (inputs `i < a`) are part of the
  list and are repeated with it.
* `DominoContext`: a charted pair of Schur-equal domino parents of span `2p + w` with canonical
  strips (no setting, no test).
* `LemSmallerG`: the statement, for the two source readings `C = P₁ M_{1/W}`, `C' = P₂ M_{1/W}`.
* `RowPeriodicVaries`: the source parent varies at no more than two labeled residues modulo `g`
  (the rank-test content of the proof); `lemSmallerG_of_varies` derives `LemSmallerG` from it by
  `prop_two_slots` at pitch `g`.

Sorry-free; `RowPeriodicVaries` is a named input.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- The upper row lists of `M` have period `g` on the rows off the `g`-grid, with their
missing-end zeros. -/
def RowPeriodic (g : ℕ) {p : ℕ} (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : Prop :=
  ∀ a : ℕ, a < p → ∀ i : ℕ, ¬ (g : ℤ) ∣ ((i : ℤ) - a) →
    sLevel M (-(a : ℤ)) (i + g) = sLevel M (-(a : ℤ)) i

/-- Regularity at `g` gives period `g` on the rows off the `g`-grid. -/
theorem rowPeriodic_of_regular {g w p : ℕ} {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (h : ∀ a : ℕ, a < p → RegularLevel g w M (-(a : ℤ))) : RowPeriodic g M := by
  intro a ha i hi
  apply h a ha
  rintro ⟨-, h2⟩
  apply hi
  have := (Int.modEq_zero_iff_dvd).mp (by simpa [sub_eq_add_neg] using h2)
  exact this

/-- **A domino comparison, no setting**: charted Schur-equal domino parents of span `2p + w`
with canonical strips; the oriented quadruple is the canonical one or the one with the two strips of
the mate exchanged. -/
structure DominoContext (p r w : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : Prop where
  base : DominoBase p r PF PH χ χ'
  hp : 2 ≤ p
  hw : w < p
  strips : ∃ T₃ T₄ : AnyStrip LambdaField p jtSeries,
    CanonicalStrips χ.parent χ'.parent PF PH S₁ S₂ T₃ T₄ ∧
      ((S₃ = T₃ ∧ S₄ = T₄) ∨ (S₃ = T₄ ∧ S₄ = T₃))
  spanF : Prof.span PF = 2 * p + w
  spanH : Prof.span PH = 2 * p + w

theorem ShiftContext.toDomino {p r w q h b : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄) :
    DominoContext p r w PF PH χ χ' S₁ S₂ S₃ S₄ :=
  ⟨ctx.base, ctx.setting.hp, ctx.setting.hw, ctx.strips, ctx.spanF, ctx.spanH⟩

/-- **`lem:smaller`.**  If the individual upper row lists of the two source readings have period
`g` on the rows off the `g`-grid, the source parent has a proper legal chart of pitch `g`. -/
def LemSmallerG : Prop :=
  ∀ (p r w : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    DominoContext p r w PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ g : ℕ, 1 < g → g < p → g ∣ p →
        RowPeriodic g (indOp S₁ S₁ S₂) → RowPeriodic g (indOp S₂ S₁ S₂) →
          ∃ χ'' : Chart, IsProperLegalOfPitch χ'' g ∧ χ''.IsChartOf χ.parent

/-- **The words of the source parent vary at no more than two labeled residues modulo `g`**, from
the periodicity of the individual upper row lists of the two source readings. -/
def RowPeriodicVaries : Prop :=
  ∀ (p r w : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    DominoContext p r w PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ g : ℕ, 1 < g → g < p → g ∣ p →
        RowPeriodic g (indOp S₁ S₁ S₂) → RowPeriodic g (indOp S₂ S₁ S₂) →
          (diagramVariesSet χ.parent g).card ≤ 2

/-- **`lem:smaller` from the two-slot count.** -/
theorem lemSmallerG_of_varies (hV : RowPeriodicVaries) : LemSmallerG := by
  intro p r w PF PH χ χ' S₁ S₂ S₃ S₄ ctx g hg1 hgp hgd hr1 hr2
  have hcard := hV p r w PF PH χ χ' S₁ S₂ S₃ S₄ ctx g hg1 hgp hgd hr1 hr2
  obtain ⟨hχ, -, -⟩ := ctx.base.pair
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hN : span χ.parent = 2 * p + w := by
    have h1 := span_cellProfile hFc
    rw [ctx.base.hcF] at h1
    exact h1.symm.trans ctx.spanF
  have hpg : 2 * g ≤ p := by
    obtain ⟨c, hc⟩ := hgd
    have : 2 ≤ c := by
      by_contra hc'
      have : c ≤ 1 := by omega
      interval_cases c <;> omega
    nlinarith
  obtain ⟨-, χ'', h1, h2, h3, -⟩ := prop_two_slots (p := g) (M := span χ.parent / g)
    (w := span χ.parent % g) hFc (by omega)
    (by rw [hN, Nat.le_div_iff_mul_le (by omega)]; omega) (Nat.mod_lt _ (by omega))
    (by rw [Nat.div_add_mod' (span χ.parent) g]) hcard
  exact ⟨χ'', ⟨h1, h3⟩, h2⟩

/-- The periodicity form implies the regularity form: `RegularVaries` follows from
`RowPeriodicVaries` (regularity of the four individual levels gives period `q` on the rows off the
`q`-grid of the two source readings). -/
theorem regularVaries_of_rowPeriodicVaries (hV : RowPeriodicVaries) : RegularVaries := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hreg
  have hs := ctx.setting
  have hmem1 : indOp S₁ S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := by simp [fourOps]
  have hmem2 : indOp S₂ S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := by simp [fourOps]
  exact hV p r w PF PH χ χ' S₁ S₂ S₃ S₄
    ⟨ctx.base, hs.hp, hs.hw, ctx.strips, ctx.spanF, ctx.spanH⟩ q (by have := hs.hq; omega)
    hs.hqp hs.hqd (rowPeriodic_of_regular (fun a ha => hreg _ hmem1 a ha))
    (rowPeriodic_of_regular (fun a ha => hreg _ hmem2 a ha))

end SkewRestorationClock.Domino
