/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SmallerChain.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SignedLevels
import SkewRestorationClock.Domino.Smaller

/-!
# The chain of `lem:lift-horizon`, `lem:signed`, `lem:ordered-step`, `lem:ceiling`, `lem:smaller`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`) and «Individual entries and the smaller pitch» (`sec:individual`).

**Data.**  `normW S₁ S₂ = 𝓗 u u*` is the common strip product; `indOp S S₁ S₂ = P_S M_{1/W}`, so
`C, C̃, C̃', C'` are `indOp S₁, indOp S₃, indOp S₄, indOp S₂` and `Z = redMat S₁ S₂ S₃ = C - C̃`,
`B₀ = blueMat S₁ S₂ S₄ = C - C̃'` (`redMat_eq`, `blueMat_eq`).  `LiftSetting` collects the output of
`lem:leading`, the generation test and the choice of the positive active shift `x` of `sec:lifts`:

* `h`, `b` the greatest upper reaches of `Z`, `B₀`; `q = blueQ ζ B₀` the lift period over a field
  with a primitive `p`-th root of unity `ζ`, `2 < q < p`, `q ∣ p`, `b ≤ q - 2`, `h ≡ w (mod q)`;
* `theta Z h q x`, the simultaneous row list, `Z_{-h}(h + x)` at multiples `x` of `q` and `0`
  elsewhere; its nonzero positive entries lie below `p - h` and generate `q ℤ/p ℤ` (`eq:generate`);
* `x` the chosen active shift: `x + h ≤ w` if the row list meets the head, else the least positive
  active shift (`ChosenShift`);
* `depthL1` is `L₁` of `eq:depth`.

The oriented quadruple of a `LiftContext` is the canonical one or the one with the two strips of the
mate exchanged (the mate turned), as in `OrientedLeading`.

**Statements** (named `Prop`s over `LiftContext`): `HorizonProducts`, `HorizonPeriodSum`,
`HorizonMotion`, `HorizonTriple` (together `LiftHorizon`), `SignedRegular`, `OrderedStep`, `Ceiling`,
`SmallerFromRegular`.  `allRegular_of_chain` assembles `OrderedStep` and
`Ceiling` into the regularity of every individual upper level, descending from `U` to `0`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

open Classical in
section

variable {p : ℕ}

/-- The common strip product `W = 𝓗 u u*` of the first two strips. -/
noncomputable def normW (S₁ S₂ : AnyStrip LambdaField p jtSeries) : LambdaField⟦X⟧ :=
  jtSeries * (S₁.û * S₂.û)

/-- The projection of a strip multiplied on the right by `M_{1/W}`. -/
noncomputable def indOp (S S₁ S₂ : AnyStrip LambdaField p jtSeries) :
    Matrix (Fin p) (Fin p) LambdaField⟦X⟧ :=
  cycProj S.L jtSeries S.û * phaseMat p (normW S₁ S₂)⁻¹

theorem redMat_eq (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries) :
    redMat S₁ S₂ S₃ = indOp S₁ S₁ S₂ - indOp S₃ S₁ S₂ := by
  unfold redMat indOp normW; rw [Matrix.sub_mul]

theorem blueMat_eq (S₁ S₂ S₄ : AnyStrip LambdaField p jtSeries) :
    blueMat S₁ S₂ S₄ = indOp S₁ S₁ S₂ - indOp S₄ S₁ S₂ := by
  unfold blueMat indOp normW; rw [Matrix.sub_mul]

/-- The four matrices `C, C̃, C̃', C'`. -/
noncomputable def fourOps (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) :
    List (Matrix (Fin p) (Fin p) LambdaField⟦X⟧) :=
  [indOp S₁ S₁ S₂, indOp S₃ S₁ S₂, indOp S₄ S₁ S₂, indOp S₂ S₁ S₂]

/-- The simultaneous row list `θ_x` of `eq:split-leading`: the leading level `Z_{-h}(h + x)` at
multiples of `q`, and `0` elsewhere. -/
noncomputable def theta (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (h q x : ℕ) : LambdaField :=
  open Classical in if q ∣ x then sLevel Z (-(h : ℤ)) (h + x) else 0

/-- An active shift: a positive row shift with `θ_x ≠ 0`. -/
def ActiveShift (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (h q x : ℕ) : Prop :=
  0 < x ∧ x < p ∧ theta Z h q x ≠ 0

/-- The row list meets the head: some (possibly zero) shift `n` has `θ_n ≠ 0` and `h + n ≤ w`. -/
def HeadMeets (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (h q w : ℕ) : Prop :=
  ∃ n, h + n ≤ w ∧ theta Z h q n ≠ 0

/-- The chosen active shift `x`: `x + h ≤ w` if the row list meets the head, otherwise the least
positive active shift. -/
def ChosenShift (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (h q w x : ℕ) : Prop :=
  ActiveShift Z h q x ∧ (HeadMeets Z h q w → h + x ≤ w) ∧
    (¬ HeadMeets Z h q w → ∀ y, ActiveShift Z h q y → x ≤ y)

/-- `eq:generate`: the active positive shifts together with `p` generate `q ℤ/p ℤ`. -/
def GeneratesLiftCycle (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (h q : ℕ) : Prop :=
  (insert p ((Finset.Ioo 0 p).filter fun x => theta Z h q x ≠ 0)).gcd id = q

/-- `L₁` of `eq:depth`. -/
def depthL1 (p w q h b x : ℕ) : ℤ :=
  min (min ((p : ℤ) - 1) ((p : ℤ) - 1 - h + b))
    (min ((p : ℤ) + w + 2 - 2 * q + b) ((p : ℤ) + w + 1 - (h + x) + b))

/-- The greatest individual upper reach of a matrix: the largest `a < p` with a nonzero level
`-a`. -/
noncomputable def indReach (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) : ℕ :=
  Nat.findGreatest (fun a => ∃ j, sLevel M (-(a : ℤ)) j ≠ 0) (p - 1)

/-- The greatest individual upper reach `U` of `C, C̃, C̃', C'`. -/
noncomputable def indU (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : ℕ :=
  (fourOps S₁ S₂ S₃ S₄).foldr (fun M m => max (indReach M) m) 0

/-- **The setting of `sec:lifts`**: the output of `lem:leading` for the two leading levels `Z`,
`B₀` (the red and blue matrices of the oriented strips `S₁, S₂, S₃, S₄`), the test `eq:generate`
and the choice of the positive active shift `x`.  The lift period `q` is the order of the
subgroup generated by the leading blue support, over a field with a primitive `p`-th root of
unity. -/
structure LiftSetting (p w q h b x : ℕ) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : Prop where
  hp : 2 ≤ p
  hw : w < p
  hq : 2 < q
  hqp : q < p
  hqd : q ∣ p
  root : ∃ (K' : Type) (_ : Field K') (_ : Algebra LambdaField K') (ζ : K'),
    IsPrimitiveRoot ζ p ∧ (p : K') ≠ 0 ∧ (2 : K') ≠ 0 ∧ q = blueQ ζ (blueMat S₁ S₂ S₄) ∧
      MaxInRed ζ (redMat S₁ S₂ S₃) (blueMat S₁ S₂ S₄) ∧ SkewLawData ζ w S₁ S₂ S₃ S₄
  hh : h = greatestReach (constMat (redMat S₁ S₂ S₃)) p
  hb : b = greatestReach (constMat (blueMat S₁ S₂ S₄)) p
  both : BothLevels (redMat S₁ S₂ S₃) (blueMat S₁ S₂ S₄)
  hbq : b + 2 ≤ q
  hhw : (h : ℤ) ≡ w [ZMOD q]
  shiftMult : ∀ y, 0 < y → y < p → theta (redMat S₁ S₂ S₃) h q y ≠ 0 → q ∣ y ∧ y + h < p
  gen : GeneratesLiftCycle (redMat S₁ S₂ S₃) h q
  chosen : ChosenShift (redMat S₁ S₂ S₃) h q w x

/-- **The domino comparison in which the chain is stated**: charted Schur-equal domino parents of
span `2p + w`, source minimal, canonical strips `S₁', S₂', S₃', S₄'` of the charts and the
setting of `sec:lifts` for the oriented quadruple `S₁, S₂, S₃, S₄`, which is the canonical one or
the one with the two strips of the mate exchanged (the mate turned). -/
structure LiftContext (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : Prop where
  base : DominoBase p r PF PH χ χ'
  hmin : χ.IsSourceMinimal χ.parent
  strips : ∃ T₃ T₄ : AnyStrip LambdaField p jtSeries,
    CanonicalStrips χ.parent χ'.parent PF PH S₁ S₂ T₃ T₄ ∧
      ((S₃ = T₃ ∧ S₄ = T₄) ∨ (S₃ = T₄ ∧ S₄ = T₃))
  spanF : Prof.span PF = 2 * p + w
  spanH : Prof.span PH = 2 * p + w
  setting : LiftSetting p w q h b x S₁ S₂ S₃ S₄

/-- **`lem:lift-horizon`, the products.**  The two strip products `W` agree through physical
degree `2p + w`. -/
def HorizonProducts : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ n, n ≤ 2 * p + w →
        coeff n (jtSeries * (S₁.U * S₂.U)) = coeff n (jtSeries * (S₃.U * S₄.U))

/-- **`lem:lift-horizon`, the paired projection identity.**  `P + P' = Q + Q'` acts equally
through physical degree `2p + w`, on every input `z^k`. -/
def HorizonPeriodSum : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ k n, n ≤ 2 * p + w →
        coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
          cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0

/-- **`lem:lift-horizon`, the mixed derivative.**  The motion sum of the four projections, the
derivative `∂_f` of `P + P' = Q + Q'` by `eq:period-motion`, acts as zero on every input through
physical degree `2p + w`. -/
def HorizonMotion : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ (f y : LambdaField⟦X⟧) n, n ≤ 2 * p + w →
        coeff n (cycApply (motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
          (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û) f) y) = 0

/-- **`lem:lift-horizon`, `eq:triple`.**  For input representatives `i, j, l` with
`i + j + l ≡ w - τ (mod p)`, one of them at most `p + w + 1 - τ`, and all contributing signed
levels at most `p`, the coefficient identity `Σ_{v+u=τ} 𝒴(Z_v, (B₀)_u) = 0` holds. -/
def HorizonTriple : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ (τ : ℤ) (i j l : ℕ), (i : ℤ) + j + l ≡ (w : ℤ) - τ [ZMOD p] →
        τ + b ≤ p → τ + h ≤ p →
        ((i : ℤ) ≤ p + w + 1 - τ ∨ (j : ℤ) ≤ p + w + 1 - τ ∨ (l : ℤ) ≤ p + w + 1 - τ) →
        ∑ v ∈ Finset.Icc (-(h : ℤ)) (τ + b),
          ysym (sLevel (redMat S₁ S₂ S₃) v) (sLevel (blueMat S₁ S₂ S₄) (τ - v)) i j l = 0

/-- **`lem:lift-horizon`.** -/
def LiftHorizon : Prop := HorizonProducts ∧ HorizonPeriodSum ∧ HorizonMotion ∧ HorizonTriple

/-- **`lem:signed`.**  The red levels `Z_v` are regular for `-h ≤ v ≤ L₁`, and the blue levels
`(B₀)_u` are regular for `-b ≤ u ≤ L₁ - b + h`. -/
def SignedRegular : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      (∀ v : ℤ, -(h : ℤ) ≤ v → v ≤ depthL1 p w q h b x →
        RegularLevel q w (redMat S₁ S₂ S₃) v) ∧
      (∀ u : ℤ, -(b : ℤ) ≤ u → u ≤ depthL1 p w q h b x - b + h →
        RegularLevel q w (blueMat S₁ S₂ S₄) u)

/-- **`lem:ordered-step`.**  If all individual levels of reach greater than `T` are regular and
`U ≤ T + h + L₁`, all four individual levels of reach `T` are regular. -/
def OrderedStep : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ → ∀ T : ℕ,
      (∀ M ∈ fourOps S₁ S₂ S₃ S₄, ∀ a, T < a → a < p → RegularLevel q w M (-(a : ℤ))) →
      (indU S₁ S₂ S₃ S₄ : ℤ) ≤ T + h + depthL1 p w q h b x →
      ∀ M ∈ fourOps S₁ S₂ S₃ S₄, RegularLevel q w M (-(T : ℤ))

/-- **`lem:ceiling`.**  `U ≤ h + L₁`. -/
def Ceiling : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      (indU S₁ S₂ S₃ S₄ : ℤ) ≤ h + depthL1 p w q h b x

/-- **Sanity check of `eq:depth`**: `p = 8`, `w = 2`, `q = 4`, `h = 2`, `b = 1`, `x = 4` give
`L₁ = min {7, 6, 5, 6} = 5`. -/
example : depthL1 8 2 4 2 1 4 = 5 := by
  norm_num [depthL1]

/-- Every individual upper level of `C, C̃, C̃', C'` is regular. -/
def AllIndividualRegular (p w q : ℕ) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : Prop :=
  ∀ M ∈ fourOps S₁ S₂ S₃ S₄, ∀ a, a < p → RegularLevel q w M (-(a : ℤ))

/-- **`lem:smaller`.**  Under the individual repetitions the source domino composition has a
proper legal chart of pitch `q`. -/
def SmallerFromRegular : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      AllIndividualRegular p w q S₁ S₂ S₃ S₄ →
      ∃ χ'' : Chart, IsProperLegalOfPitch χ'' q ∧ χ''.IsChartOf χ.parent

/-- **Every individual upper level is regular** from `lem:ordered-step` and `lem:ceiling`:
descending induction on the reach from `p - 1` to `0`. -/
theorem allRegular_of_chain (hO : OrderedStep) (hC : Ceiling)
    {p r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) :
    AllIndividualRegular p w q S₁ S₂ S₃ S₄ := by
  have hU := hC p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have key : ∀ k : ℕ, ∀ M ∈ fourOps S₁ S₂ S₃ S₄, ∀ a, p - k ≤ a → a < p →
      RegularLevel q w M (-(a : ℤ)) := by
    intro k
    induction k with
    | zero => intro M _ a ha hap; omega
    | succ k ih =>
      intro M hM a ha hap
      by_cases hak : p - k ≤ a
      · exact ih M hM a hak hap
      · have haT : a = p - (k + 1) := by omega
        subst haT
        refine hO p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx (p - (k + 1))
          (fun M' hM' a' ha' hap' => ih M' hM' a' (by omega) hap') ?_ M hM
        have : (0 : ℤ) ≤ ((p - (k + 1) : ℕ) : ℤ) := by positivity
        linarith
  intro M hM a hap
  exact key p M hM a (by omega) hap

end

end SkewRestorationClock.Domino
