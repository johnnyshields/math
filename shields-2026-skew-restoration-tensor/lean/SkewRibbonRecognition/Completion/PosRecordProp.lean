-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosRecordProp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosRecordProp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosRecordProp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosLambda
import SkewRibbonRecognition.Completion.PosKernel
import SkewRibbonRecognition.Completion.SelfEmptyInj
import SkewRibbonRecognition.Completion.RecognitionEmpty

/-!
# The record identity of a positive finer, and its low values

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width" (`rt:self-global-records`, `rt:self-positive-scalar`, `rt:self-low-values`) as two
named statements, which the assembly of `SelfInnerReaderPositive` consumes.

* `PosRecordIdentity`: at the actual chart over `Frac Λ` of a positive self-reflecting landing with
  equal global contractions, with `φ_j = q_{s,j}/q_{s,0}`, there are `Nf, Df` (the coarse quotient
  `f_V = s_V/α_V`) and a cap `Z = ZN / C_{vt}` such that the relation `relP = 0` holds with
  weights `c_{ij} = ψ(Δ(a_i b_j))`, `e_i = c_V ψ(Δ(a_i + b_i))`, `c_V = Φ_0 ψ(Nf)/ψ(Df)`.
* `PosLowValues`: the level-zero coordinates are `Φ_0 = ρ_0 A / C_{st}` and
  `g_{c,0} = ρ_c C_{sc} / C_{st}`, `c ∈ C₊`, with nonzero rational `ρ`.

Sorry-free (definitions only).
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The `Λ`-polynomial `Δ(a_i b_j) = 𝒜_V(M-i, 0) 𝒜_V(M, j) - 𝒜_{V'}(M-i, 0) 𝒜_{V'}(M, j)`. -/
noncomputable def posDeltaAB (V V' : Diagram) (i j : ℕ) : Lambda :=
  diagramAdj V ((span V : ℤ) - i) 0 * diagramAdj V (span V) j -
    diagramAdj V' ((span V : ℤ) - i) 0 * diagramAdj V' (span V) j

/-- The `Λ`-polynomial `Δ(a_i + b_i) = 𝒜_V(M-i, 0) + 𝒜_V(M, i) - (same for V')`. -/
noncomputable def posDeltaSum (V V' : Diagram) (i : ℕ) : Lambda :=
  diagramAdj V ((span V : ℤ) - i) 0 + diagramAdj V (span V) i -
    (diagramAdj V' ((span V : ℤ) - i) 0 + diagramAdj V' (span V) i)

/-- The coarse alphabet `φ_j = q_{s,j} / q_{s,0}` of a chart. -/
noncomputable def posPhi (q : ℕ → ℕ → FractionRing Lambda) (s : ℕ) : ℕ → FractionRing Lambda :=
  fun j => q s j / q s 0

/-- **The record identity.** -/
def PosRecordIdentity : Prop :=
  ∀ (L : LandingData), Reflection L → L.μ.W.Nonempty → L.μ.case = .a → L.μ.width < L.w →
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q →
    ∀ {s t : ℤ}, L.μ.IsPhases s t → ∀ (Lv : ℕ), 2 * span L.V + 1 ≤ Lv →
    ∀ g q : ℕ → ℕ → FractionRing Lambda,
      ChartRecurrenceP L.μ.period.toNat Lv t.toNat (posC0 L.μ t) (posB0 L.μ)
        (fun n => hΛK n) g q →
      ∃ (Nf Df : Lambda) (ZN : ℕ → Lambda),
        Nf ∈ lowLetters (span L.V) ∧ Df ∈ lowLetters (span L.V) ∧
        psiOf (chartPhi (posPhi q s.toNat)) Df ≠ 0 ∧
        (∀ k, ZN k ∈ lowLetters (L.μ.width - 1)) ∧
        (∀ k, ZN k ≠ 0 → k ∈ posC0 L.μ t ∧ k < L.μ.width) ∧
        relP L.μ.period.toNat L.μ.width t.toNat
          ((2 * L.μ.width - L.w : ℤ)) (posB0 L.μ) (posC0 L.μ t)
          (fun k => algebraMap Lambda (FractionRing Lambda) (ZN k) /
            algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W L.μ.width t))
          (span L.V)
          (fun i j => psiOf (chartPhi (posPhi q s.toNat)) (posDeltaAB L.V L.V' i j))
          (fun i => q s.toNat 0 * psiOf (chartPhi (posPhi q s.toNat)) Nf /
            psiOf (chartPhi (posPhi q s.toNat)) Df *
              psiOf (chartPhi (posPhi q s.toNat)) (posDeltaSum L.V L.V' i))
          q g = 0

/-- **The low values.**  `Φ_0 = ρ_0 A / C_{st}` and `g_{c,0} = ρ_c C_{sc} / C_{st}` for `c ∈ C₊`. -/
def PosLowValues : Prop :=
  ∀ (L : LandingData), Reflection L → L.μ.W.Nonempty → L.μ.case = .a →
    ∀ {s t : ℤ}, L.μ.IsPhases s t → ∀ (Lv : ℕ) (g q : ℕ → ℕ → FractionRing Lambda),
      ChartRecurrenceP L.μ.period.toNat Lv t.toNat (posC0 L.μ t) (posB0 L.μ)
        (fun n => hΛK n) g q →
      (∃ ρ : ℚ, ρ ≠ 0 ∧ q s.toNat 0 = algebraMap ℚ (FractionRing Lambda) ρ *
        (algebraMap Lambda (FractionRing Lambda) (cellSchur L.μ.W) /
          algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W s t))) ∧
      ∀ c ∈ posC0 L.μ t, (c : ℤ) ≤ L.μ.width →
        ∃ ρ : ℚ, ρ ≠ 0 ∧ g c 0 = algebraMap ℚ (FractionRing Lambda) ρ *
          (algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W s c) /
            algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W s t))

end SkewRibbonRecognition
