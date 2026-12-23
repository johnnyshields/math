/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.PosRotSpecial
import SkewRibbonRecognition.Completion.PosCap

/-!
# The record identity from the scalar formula

`PosScalarFormula` is the statement of the bridge: at the actual chart over `Frac Λ`, with the
paper cap `Z = ZN / C_{vt}`, the global scalar of every coarse board `X` of the same span and Schur
function as `V` is `κ (relP(c^X, e^X) + seed)` with `κ ≠ 0` and `seed` independent of `X`.
`posRecordIdentityUnit_of_formula` derives `PosRecordIdentityUnit` from it (`pos_relP_delta`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **The scalar formula.** -/
def PosScalarFormula : Prop :=
  ∀ (L : LandingData), Reflection L → L.μ.W.Nonempty → L.μ.case = .a → L.μ.width < L.w →
    ∀ {s t : ℤ}, L.μ.IsPhases s t → ∀ (Lv : ℕ), 2 * span L.V + 1 ≤ Lv →
    ∀ g q : ℕ → ℕ → FractionRing Lambda,
      ChartRecurrenceP L.μ.period.toNat Lv t.toNat (posC0 L.μ t) (posB0 L.μ)
        (fun n => hΛK n) g q →
      ∀ ZN : ℕ → Lambda, (∀ k, ZN k ∈ lowLetters (L.μ.width - 1)) →
        (∀ k, ZN k ≠ 0 → k ∈ posC0 L.μ t ∧ k < L.μ.width) →
        (∀ b ∈ (betaX L.μ.W).erase (L.μ.width : ℤ),
          ∑ k ∈ Finset.range L.μ.width, hΛ (b - k) *
            (algebraMap Lambda (FractionRing Lambda) (ZN k) /
              algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W L.μ.width t)) =
            if b = s then 1 else 0) →
      ∃ (κ seed : FractionRing Lambda), κ ≠ 0 ∧
        ∀ X : Diagram, IsConnectedSkew X → span X = span L.V → cellSchur X = cellSchur L.V →
          algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (L.μ.compose X) L.Q) =
            κ * (relP L.μ.period.toNat L.μ.width t.toNat ((2 * L.μ.width - L.w : ℤ))
              (posB0 L.μ) (posC0 L.μ t)
              (fun k => algebraMap Lambda (FractionRing Lambda) (ZN k) /
                algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W L.μ.width t))
              (span L.V)
              (fun i j => psiOf (chartPhi (posPhi q s.toNat))
                (diagramAdj X ((span X : ℤ) - i) 0 * diagramAdj X (span X) j))
              (fun i => q s.toNat 0 * psiOf (chartPhi (posPhi q s.toNat)) (cellSchur X) *
                psiOf (chartPhi (posPhi q s.toNat))
                  (diagramAdj X ((span X : ℤ) - i) 0 + diagramAdj X (span X) i))
              q g + seed)

theorem posRecordIdentityUnit_of_formula (hF : PosScalarFormula) : PosRecordIdentityUnit := by
  intro L hRef hW hc hvw hG s t hph Lv hLv g q hrec
  obtain ⟨ZN, hZN, hZs, hspec⟩ := pos_cap_exists L.legal hc hph hW
  obtain ⟨κ, seed, hκ, hX⟩ := hF L hRef hW hc hvw hph Lv hLv g q hrec ZN hZN hZs hspec
  refine ⟨ZN, hZN, hZs, ?_⟩
  have h1 := hX L.V L.connV rfl rfl
  have h2 := hX L.V' L.connV' L.span_eq.symm L.schur_eq.symm
  have hG' := congrArg (algebraMap Lambda (FractionRing Lambda)) hG
  have hE : L.E = L.μ.compose L.V := rfl
  have hU : L.U = L.μ.compose L.V' := rfl
  rw [hE, hU] at hG'
  have hspanV : span L.V' = span L.V := L.span_eq.symm
  have := pos_relP_delta (K := FractionRing Lambda) L.μ.period.toNat L.μ.width t.toNat
    ((2 * L.μ.width - L.w : ℤ)) (posB0 L.μ) (posC0 L.μ t)
    (fun k => algebraMap Lambda (FractionRing Lambda) (ZN k) /
      algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W L.μ.width t)) (span L.V)
    (fun i j => psiOf (chartPhi (posPhi q s.toNat))
      (diagramAdj L.V ((span L.V : ℤ) - i) 0 * diagramAdj L.V (span L.V) j))
    (fun i j => psiOf (chartPhi (posPhi q s.toNat))
      (diagramAdj L.V' ((span L.V' : ℤ) - i) 0 * diagramAdj L.V' (span L.V') j))
    (fun i => q s.toNat 0 * psiOf (chartPhi (posPhi q s.toNat)) (cellSchur L.V) *
      psiOf (chartPhi (posPhi q s.toNat))
        (diagramAdj L.V ((span L.V : ℤ) - i) 0 + diagramAdj L.V (span L.V) i))
    (fun i => q s.toNat 0 * psiOf (chartPhi (posPhi q s.toNat)) (cellSchur L.V') *
      psiOf (chartPhi (posPhi q s.toNat))
        (diagramAdj L.V' ((span L.V' : ℤ) - i) 0 + diagramAdj L.V' (span L.V') i))
    q g _ _ 1 κ seed hκ hG' (by rw [mul_one]; exact h1) (by rw [mul_one]; exact h2)
  convert this using 2
  · funext i j
    simp only [posDeltaAB, map_sub, hspanV]
  · funext i
    simp only [posDeltaSum, map_sub, hspanV, ← L.schur_eq]
    ring

theorem selfInnerReaderPositive_of_formula (hF : PosScalarFormula) : SelfInnerReaderPositive :=
  selfInnerReaderPositive_of_unit (posRecordIdentityUnit_of_formula hF)

end SkewRibbonRecognition
