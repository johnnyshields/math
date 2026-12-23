/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SubgroupDefs.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SmallerChain

/-!
# Active shifts in a proper subgroup: the setting and the statements

Formalizes `shields-2026-skew-restoration-clock.tex`, «Active shifts in a proper subgroup»
(`sec:proper-subgroup`: `lem:red-supply`, `lem:joint-transfer`, `lem:fixed-cost`), with the setting
of «The leading levels on the pitch cycle» (`sec:shifts`) and «Signed levels on the two actual
copies» (`sec:lifts`) without the test `eq:generate`.

* `dStar Z h q`: \(d_*=\gcd(p,\{x:0<x<p,\ \theta_x\ne0\})\); `GeneratesLiftCycle Z h q` is
  `dStar Z h q = q`.
* `ShiftSetting`: the output of `lem:leading` for the oriented strips (as `LiftSetting`) without
  `eq:generate` and without the choice of `x`.
* `SubgroupSetting`: `ShiftSetting`, `x` the least positive active row, and \(q<d_*\).  This is
  the standing assumption \(2<q<d_*<p\) of `sec:proper-subgroup`.
* `ShiftContext`, `SubgroupContext`: the domino comparison of `LiftContext` with these settings.
* `L0`, `Lstar`: \(L_0=p+w+1+b-x\), \(L_*=\max(U,\ell)+d_*-1\) with \(\ell=h+x\).
* `LemRedSupply`, `LemJointTransfer`, `LemFixedCost`: the three statements, as `Prop`s over
  `SubgroupContext`.  The levels \(F_a=Z_{a-h}\), \(G_c=(B_0)_{c-b}\) are `sLevel` of `redMat`,
  `blueMat` at the signed degree `a - h`, `c - b`; "regular at \(g\)" is `RegularLevel g w`, and a
  simultaneous \(g\)-end is `Simultaneous g w`.

None of the three statements is proved here.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- \(d_*=\gcd(p,\{x:0<x<p,\ \theta_x\ne0\})\). -/
noncomputable def dStar {p : ℕ} (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (h q : ℕ) : ℕ :=
  open Classical in
    (insert p ((Finset.Ioo 0 p).filter fun x => theta Z h q x ≠ 0)).gcd id

theorem generatesLiftCycle_iff {p : ℕ} (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (h q : ℕ) :
    GeneratesLiftCycle Z h q ↔ dStar Z h q = q := Iff.rfl

/-- **The setting of `sec:lifts` without `eq:generate`**: the output of `lem:leading` for the two
leading levels `Z`, `B₀` of the oriented strips `S₁, …, S₄`. -/
structure ShiftSetting (p w q h b : ℕ) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : Prop where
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

theorem LiftSetting.toShift {p w q h b x : ℕ} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (s : LiftSetting p w q h b x S₁ S₂ S₃ S₄) : ShiftSetting p w q h b S₁ S₂ S₃ S₄ :=
  ⟨s.hp, s.hw, s.hq, s.hqp, s.hqd, s.root, s.hh, s.hb, s.both, s.hbq, s.hhw, s.shiftMult⟩

/-- **The standing assumption of `sec:proper-subgroup`**: `ShiftSetting`, `x` the least positive
active row, and `q < d_*` (the shifts do not generate the lift cycle). -/
structure SubgroupSetting (p w q h b x : ℕ) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) :
    Prop where
  shift : ShiftSetting p w q h b S₁ S₂ S₃ S₄
  least : ActiveShift (redMat S₁ S₂ S₃) h q x ∧
    ∀ y, ActiveShift (redMat S₁ S₂ S₃) h q y → x ≤ y
  hdq : q < dStar (redMat S₁ S₂ S₃) h q

/-- **A domino comparison with the setting of `sec:lifts` and no test**: charted Schur-equal domino
parents of span `2p + w`, source minimal, canonical strips and the oriented quadruple. -/
structure ShiftContext (p r w q h b : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : Prop where
  base : DominoBase p r PF PH χ χ'
  hmin : χ.IsSourceMinimal χ.parent
  strips : ∃ T₃ T₄ : AnyStrip LambdaField p jtSeries,
    CanonicalStrips χ.parent χ'.parent PF PH S₁ S₂ T₃ T₄ ∧
      ((S₃ = T₃ ∧ S₄ = T₄) ∨ (S₃ = T₄ ∧ S₄ = T₃))
  spanF : Prof.span PF = 2 * p + w
  spanH : Prof.span PH = 2 * p + w
  setting : ShiftSetting p w q h b S₁ S₂ S₃ S₄

/-- **A domino comparison in the setting of `sec:proper-subgroup`.** -/
structure SubgroupContext (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : Prop where
  base : DominoBase p r PF PH χ χ'
  hmin : χ.IsSourceMinimal χ.parent
  strips : ∃ T₃ T₄ : AnyStrip LambdaField p jtSeries,
    CanonicalStrips χ.parent χ'.parent PF PH S₁ S₂ T₃ T₄ ∧
      ((S₃ = T₃ ∧ S₄ = T₄) ∨ (S₃ = T₄ ∧ S₄ = T₃))
  spanF : Prof.span PF = 2 * p + w
  spanH : Prof.span PH = 2 * p + w
  setting : SubgroupSetting p w q h b x S₁ S₂ S₃ S₄

theorem SubgroupContext.toShift {p r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) :
    ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ :=
  ⟨ctx.base, ctx.hmin, ctx.strips, ctx.spanF, ctx.spanH, ctx.setting.shift⟩

theorem LiftContext.toShift {p r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) :
    ShiftContext p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ :=
  ⟨ctx.base, ctx.hmin, ctx.strips, ctx.spanF, ctx.spanH, ctx.setting.toShift⟩

/-! ### Arithmetic of `d_*` -/

section dstar

variable {p : ℕ} {Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {h q : ℕ}

theorem dStar_dvd_p : dStar Z h q ∣ p := by
  classical
  unfold dStar
  exact Finset.gcd_dvd (Finset.mem_insert_self _ _)

theorem dStar_dvd_active {x : ℕ} (hx0 : 0 < x) (hxp : x < p) (hθ : theta Z h q x ≠ 0) :
    dStar Z h q ∣ x := by
  classical
  unfold dStar
  refine Finset.gcd_dvd (Finset.mem_insert_of_mem ?_)
  rw [Finset.mem_filter, Finset.mem_Ioo]
  exact ⟨⟨hx0, hxp⟩, hθ⟩

/-- `q ∣ d_*`: `q` divides `p` and every active row. -/
theorem q_dvd_dStar (hqp : q ∣ p)
    (hq : ∀ y, 0 < y → y < p → theta Z h q y ≠ 0 → q ∣ y) : q ∣ dStar Z h q := by
  classical
  unfold dStar
  refine Finset.dvd_gcd fun s hs => ?_
  rw [Finset.mem_insert] at hs
  rcases hs with rfl | hs
  · exact hqp
  · rw [Finset.mem_filter, Finset.mem_Ioo] at hs
    exact hq s hs.1.1 hs.1.2 hs.2

/-- `d_* ≤ x` for an active row `x`. -/
theorem dStar_le_active {x : ℕ} (hx0 : 0 < x) (hxp : x < p) (hθ : theta Z h q x ≠ 0) :
    dStar Z h q ≤ x :=
  Nat.le_of_dvd hx0 (dStar_dvd_active hx0 hxp hθ)

end dstar

/-- \(L_0=p+w+1+b-x\). -/
def L0 (p w b x : ℕ) : ℤ := (p : ℤ) + w + 1 + b - x

/-- \(L_*=\max(U,\ell)+d_*-1\), with `ℓ = h + x`. -/
def Lstar (U ℓ d : ℕ) : ℤ := (max U ℓ : ℕ) + d - 1

/-- A list of signed degree `v` has period `d` outside the simultaneous `g`-ends. -/
def PeriodOutsideSim (g d w : ℕ) {p : ℕ} (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℤ) :
    Prop :=
  ∀ i : ℕ, ¬ Simultaneous g w v i → sLevel M v (i + d) = sLevel M v i

/-- **`lem:red-supply`.**  For `0 ≤ A ≤ L₀ = p + w + 1 + b - x` the list `F_A = Z_{A-h}` is regular
at `q`, and the list `G_A = (B₀)_{A-b}` has period `d_*` where both ends are private modulo `q`
(input not `≡ w`, output not `≡ 0`). -/
def LemRedSupply : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ A : ℕ, (A : ℤ) ≤ L0 p w b x →
        RegularLevel q w (redMat S₁ S₂ S₃) ((A : ℤ) - h) ∧
        ∀ i : ℕ, ¬ (i : ℤ) ≡ (w : ℤ) [ZMOD q] → ¬ ((i : ℤ) + ((A : ℤ) - b) ≡ 0 [ZMOD q]) →
          sLevel (blueMat S₁ S₂ S₄) ((A : ℤ) - b) (i + dStar (redMat S₁ S₂ S₃) h q) =
            sLevel (blueMat S₁ S₂ S₄) ((A : ℤ) - b) i

/-- **`lem:joint-transfer`.**  Let `q ∣ g ∣ d_*` and suppose `F_a` is regular at `g` for
`0 ≤ a ≤ L`, where `L ≤ p + w + 1 + h`.  At every reach `T` with `T ≥ 1 - d_*` and
`L + T ≥ max (U, ℓ, 2g - 1)` the four individual lists `C, C̃, C̃', C'` have period `d_*` outside
simultaneous `g`-ends. -/
def LemJointTransfer : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ g L : ℕ, q ∣ g → g ∣ dStar (redMat S₁ S₂ S₃) h q →
        (L : ℤ) ≤ (p : ℤ) + w + 1 + h →
        (∀ a : ℕ, a ≤ L → RegularLevel g w (redMat S₁ S₂ S₃) ((a : ℤ) - h)) →
        ∀ T : ℤ, 1 - (dStar (redMat S₁ S₂ S₃) h q : ℤ) ≤ T →
          max (indU S₁ S₂ S₃ S₄ : ℤ) (max ((h + x : ℕ) : ℤ) (2 * g - 1)) ≤ L + T →
          ∀ M ∈ fourOps S₁ S₂ S₃ S₄,
            PeriodOutsideSim g (dStar (redMat S₁ S₂ S₃) h q) w M (-T)

/-- **`lem:fixed-cost`.**  `L_* = max (U, ℓ) + d_* - 1 ≤ L₀`. -/
def LemFixedCost : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      Lstar (indU S₁ S₂ S₃ S₄) (h + x) (dStar (redMat S₁ S₂ S₃) h q) ≤ L0 p w b x

end SkewRestorationClock.Domino
