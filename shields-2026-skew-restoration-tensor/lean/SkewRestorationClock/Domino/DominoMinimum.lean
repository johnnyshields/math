/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/DominoMinimum.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SubgroupDefs
import SkewRestorationClock.Domino.SmallerGrid
import SkewRestorationClock.Domino.CollectiveBase

/-!
# `prop:domino-minimum`, the case of a proper subgroup of shifts

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `prop:domino-minimum` at the end
of «Changing the grid» (`sec:proper-subgroup`): in the setting with \(2<q<d_*<p\) start at \(g=q\)
with red regularity through \(L_*\) (`lem:red-supply`, `lem:fixed-cost`); at a current
\(q\mid g\mid d_*\), \(g<d_*\), `lem:joint-transfer` gives period \(d_*\) on the rows off the
\(g\)-grid for the four individual lists, `prop:private-period` applied to the two pairs either
gives a template at \(g\) or a larger \(d\) with red regularity at \(d\) (`LemPrivateStep`); each
replacement increases a divisor of \(d_*\); at \(g=d_*\) the periods are `lem:joint-transfer` at
\(T\ge0\); `lem:smaller` then gives a proper legal chart of pitch \(g\) on the source, of strictly
smaller score, contradicting source minimality.

* `GridInv`: red regularity at `g` through `L_*`.
* `LemPrivateStep`: the step `prop:private-period` + the return to the common gauge, as a statement
  over `SubgroupContext`.
* `nonGenerating_false`: from `LemRedSupply`, `LemFixedCost`, `LemJointTransfer`, `LemSmallerG`
  and `LemPrivateStep`, a `SubgroupContext` is contradictory.

Sorry-free; the five statements are named inputs.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **The invariant of the descent in `g`**: `q ∣ g ∣ d_*` and the red levels `F_a = Z_{a-h}` are
regular at `g` for `0 ≤ a ≤ L`. -/
def GridInv {p : ℕ} (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (h q w g : ℕ) (L : ℤ) : Prop :=
  q ∣ g ∧ g ∣ dStar Z h q ∧ ∀ a : ℕ, (a : ℤ) ≤ L → RegularLevel g w Z ((a : ℤ) - h)

/-- **The replacement step of the proof of `prop:domino-minimum`.**  At a grid `g` with `q ∣ g ∣ d_*`,
`g < d_*`, red regularity at `g` through `L_*` and period `d_*` of the four individual lists on
the rows off the `g`-grid at every reach `T ≥ 1 - d_*`: either both source readings have period
`g` on the rows off the `g`-grid (a template at `g` for each), or there is a larger `d` with
`q ∣ d ∣ d_*` at which the red levels are regular through `L_*` (`prop:private-period` for the two
pairs, the return to the common right gauge, and the reflection `eq:level-skew`). -/
def LemPrivateStep : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ g : ℕ, GridInv (redMat S₁ S₂ S₃) h q w g
          (Lstar (indU S₁ S₂ S₃ S₄) (h + x) (dStar (redMat S₁ S₂ S₃) h q)) →
        g < dStar (redMat S₁ S₂ S₃) h q →
        (∀ T : ℤ, 1 - (dStar (redMat S₁ S₂ S₃) h q : ℤ) ≤ T →
          ∀ M ∈ fourOps S₁ S₂ S₃ S₄, PeriodOutsideSim g (dStar (redMat S₁ S₂ S₃) h q) w M (-T)) →
        (RowPeriodic g (indOp S₁ S₁ S₂) ∧ RowPeriodic g (indOp S₂ S₁ S₂)) ∨
          ∃ d : ℕ, g < d ∧ GridInv (redMat S₁ S₂ S₃) h q w d
            (Lstar (indU S₁ S₂ S₃ S₄) (h + x) (dStar (redMat S₁ S₂ S₃) h q))

/-- Period `g` outside the simultaneous `g`-ends at every upper reach gives `RowPeriodic g`. -/
theorem rowPeriodic_of_period {g w p : ℕ} {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (h : ∀ a : ℕ, a < p → PeriodOutsideSim g g w M (-(a : ℤ))) : RowPeriodic g M := by
  intro a ha i hi
  apply h a ha
  rintro ⟨-, h2⟩
  apply hi
  exact (Int.modEq_zero_iff_dvd).mp (by simpa [sub_eq_add_neg] using h2)

/-- **A `SubgroupContext` is contradictory**, from the statements of `sec:proper-subgroup`. -/
theorem nonGenerating_false (hRS : LemRedSupply) (hFC : LemFixedCost) (hJT : LemJointTransfer)
    (hSm : LemSmallerG) (hStep : LemPrivateStep) :
    ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
      (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
      SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ → False := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hs := ctx.setting
  have hsh := hs.shift
  obtain ⟨hxact, -⟩ := hs.least
  have hq3 := hsh.hq
  have hdq := hs.hdq
  have hqd : q ∣ dStar (redMat S₁ S₂ S₃) h q :=
    q_dvd_dStar hsh.hqd (fun y h0 hp hθ => (hsh.shiftMult y h0 hp hθ).1)
  have hxd : dStar (redMat S₁ S₂ S₃) h q ≤ x :=
    dStar_le_active hxact.1 hxact.2.1 hxact.2.2
  have hxp : x < p := hxact.2.1
  have hdp : dStar (redMat S₁ S₂ S₃) h q < p := lt_of_le_of_lt hxd hxp
  have hddp : dStar (redMat S₁ S₂ S₃) h q ∣ p := dStar_dvd_p
  obtain ⟨hqx, -⟩ := hsh.shiftMult x hxact.1 hxp hxact.2.2
  have hqle : q ≤ x := Nat.le_of_dvd hxact.1 hqx
  have hbq := hsh.hbq
  have hL0 := hFC p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  set D := dStar (redMat S₁ S₂ S₃) h q with hD
  set Ls := Lstar (indU S₁ S₂ S₃ S₄) (h + x) D with hLs
  have hLs0 : 0 ≤ Ls := by
    rw [hLs]; unfold Lstar; have : 0 < D := by omega
    omega
  have hxdZ : (D : ℤ) ≤ x := by exact_mod_cast hxd
  have hLsx : (D : ℤ) + ((h + x : ℕ) : ℤ) ≤ Ls + 1 := by
    rw [hLs]; unfold Lstar
    have : ((h + x : ℕ) : ℤ) ≤ ((max (indU S₁ S₂ S₃ S₄) (h + x) : ℕ) : ℤ) := by
      exact_mod_cast le_max_right _ _
    omega
  have hUle : (indU S₁ S₂ S₃ S₄ : ℤ) ≤ Ls + 1 - D := by
    rw [hLs]; unfold Lstar
    have : ((indU S₁ S₂ S₃ S₄ : ℕ) : ℤ) ≤ ((max (indU S₁ S₂ S₃ S₄) (h + x) : ℕ) : ℤ) := by
      exact_mod_cast le_max_left _ _
    omega
  have hLt : ((Ls.toNat : ℕ) : ℤ) = Ls := Int.toNat_of_nonneg hLs0
  have hLh : Ls ≤ (p : ℤ) + w + 1 + h := by
    have := hL0
    unfold L0 at this
    omega
  -- the transfer from the invariant at `g`
  have htransfer : ∀ g : ℕ, GridInv (redMat S₁ S₂ S₃) h q w g Ls → ∀ T : ℤ,
      1 - (D : ℤ) ≤ T → (g < D ∨ 0 ≤ T) →
      ∀ M ∈ fourOps S₁ S₂ S₃ S₄, PeriodOutsideSim g D w M (-T) := by
    intro g hg T hT hcase M hM
    have hgD : g ∣ D := hg.2.1
    have hg2 : 2 * (g : ℤ) - 1 ≤ Ls + T := by
      rcases hcase with hlt | hT0
      · obtain ⟨c, hc⟩ := hgD
        have : 2 ≤ c := by
          by_contra hc'
          have : c ≤ 1 := by omega
          interval_cases c <;> omega
        have : 2 * g ≤ D := by rw [hc]; nlinarith
        omega
      · have : g ≤ D := Nat.le_of_dvd (by omega) hgD
        omega
    refine hJT p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx g Ls.toNat hg.1 hg.2.1
      (by omega) (fun a ha => hg.2.2 a (by omega)) T hT ?_ M hM
    have hU : (indU S₁ S₂ S₃ S₄ : ℤ) ≤ (Ls.toNat : ℤ) + T := by omega
    have hl : ((h + x : ℕ) : ℤ) ≤ (Ls.toNat : ℤ) + T := by omega
    have hg2' : 2 * (g : ℤ) - 1 ≤ (Ls.toNat : ℤ) + T := by omega
    exact max_le hU (max_le hl hg2')
  -- the start of the descent
  have hstart : GridInv (redMat S₁ S₂ S₃) h q w q Ls :=
    ⟨dvd_rfl, hqd, fun a ha =>
      (hRS p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx a (le_trans ha hL0)).1⟩
  -- the descent
  have key : ∀ n : ℕ, ∀ g : ℕ, D - g = n → GridInv (redMat S₁ S₂ S₃) h q w g Ls →
      ∃ g', q ∣ g' ∧ g' ∣ D ∧ RowPeriodic g' (indOp S₁ S₁ S₂) ∧ RowPeriodic g' (indOp S₂ S₁ S₂) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g hn hg
      have hgD : g ≤ D := Nat.le_of_dvd (by omega) hg.2.1
      rcases Nat.eq_or_lt_of_le hgD with heq | hlt
      · -- `g = D`
        have hmem1 : indOp S₁ S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := by simp [fourOps]
        have hmem2 : indOp S₂ S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := by simp [fourOps]
        have hT : ∀ (a : ℕ) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧),
            M ∈ fourOps S₁ S₂ S₃ S₄ → PeriodOutsideSim g D w M (-(a : ℤ)) := by
          intro a M hM
          exact htransfer g hg (a : ℤ) (by omega) (Or.inr (by omega)) M hM
        refine ⟨g, hg.1, hg.2.1, rowPeriodic_of_period (w := w) (fun a ha => ?_),
          rowPeriodic_of_period (w := w) (fun a ha => ?_)⟩
        · have := hT a _ hmem1
          rw [← heq] at this
          exact this
        · have := hT a _ hmem2
          rw [← heq] at this
          exact this
      · have hper := fun T hT => htransfer g hg T hT (Or.inl hlt)
        rcases hStep p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx g hg hlt hper with hrp | ⟨d, hgd, hdinv⟩
        · exact ⟨g, hg.1, hg.2.1, hrp⟩
        · exact ih (D - d) (by omega) d rfl hdinv
  obtain ⟨g', hqg, hgD, hr1, hr2⟩ := key (D - q) q rfl hstart
  have hg1 : 1 < g' := by
    have hqg' : q ≤ g' := Nat.le_of_dvd (by
      rcases Nat.eq_zero_or_pos g' with h0 | h0
      · subst h0; exact absurd (Nat.eq_zero_of_zero_dvd hgD) (by omega)
      · exact h0) hqg
    omega
  have hg_lt : g' < p := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hgD) hdp
  have hgp : g' ∣ p := hgD.trans hddp
  obtain ⟨χ'', hχ'', hch''⟩ := hSm p r w PF PH χ χ' S₁ S₂ S₃ S₄
    ctx.toShift.toDomino g' hg1 hg_lt hgp hr1 hr2
  have hchF : χ.IsChartOf χ.parent := ⟨0, (SkewGluing.translate_zero).symm⟩
  have hs1 : χ.score = score (span χ.parent) p := ctx.base.pair.1.score_eq hchF
  have hs2 : χ''.score = score (span χ.parent) g' := hχ''.score_eq hch''
  have hle := ctx.hmin.2.2 χ'' hχ''.1 hch''
  have hlt := score_lt_of_dvd (N := span χ.parent) hgp hg_lt
  rw [hs1, hs2] at hle
  exact absurd hle (not_le.mpr hlt)

end SkewRestorationClock.Domino
