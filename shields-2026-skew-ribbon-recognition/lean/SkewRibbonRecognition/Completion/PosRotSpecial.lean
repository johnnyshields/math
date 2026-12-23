/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.PosReaderFinal
import SkewRibbonRecognition.Completion.PosSeed

/-!
# `PosRecordIdentity` with `Nf = cellSchur V`, `Df = 1`

The record identity needs `Nf`, `Df` only through `ψ(Nf)/ψ(Df)`; with `Df = 1` the quotient is
`ψ(cellSchur V)`.  `posRecordIdentity_of_unit` states the identity in that specialized form, in
which `cellSchur V ∈ lowLetters (span V)` is automatic, and `selfInnerReaderPositive_of_unit` derives
the reader from it.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The record identity with `Nf := cellSchur V`, `Df := 1`. -/
def PosRecordIdentityUnit : Prop :=
  ∀ (L : LandingData), Reflection L → L.μ.W.Nonempty → L.μ.case = .a → L.μ.width < L.w →
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q →
    ∀ {s t : ℤ}, L.μ.IsPhases s t → ∀ (Lv : ℕ), 2 * span L.V + 1 ≤ Lv →
    ∀ g q : ℕ → ℕ → FractionRing Lambda,
      ChartRecurrenceP L.μ.period.toNat Lv t.toNat (posC0 L.μ t) (posB0 L.μ)
        (fun n => hΛK n) g q →
      ∃ (ZN : ℕ → Lambda),
        (∀ k, ZN k ∈ lowLetters (L.μ.width - 1)) ∧
        (∀ k, ZN k ≠ 0 → k ∈ posC0 L.μ t ∧ k < L.μ.width) ∧
        relP L.μ.period.toNat L.μ.width t.toNat
          ((2 * L.μ.width - L.w : ℤ)) (posB0 L.μ) (posC0 L.μ t)
          (fun k => algebraMap Lambda (FractionRing Lambda) (ZN k) /
            algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W L.μ.width t))
          (span L.V)
          (fun i j => psiOf (chartPhi (posPhi q s.toNat)) (posDeltaAB L.V L.V' i j))
          (fun i => q s.toNat 0 * psiOf (chartPhi (posPhi q s.toNat)) (cellSchur L.V) *
              psiOf (chartPhi (posPhi q s.toNat)) (posDeltaSum L.V L.V' i))
          q g = 0

theorem posRecordIdentity_of_unit (h : PosRecordIdentityUnit) : PosRecordIdentity := by
  intro L hRef hW hc hvw hG s t hph Lv hLv g q hrec
  obtain ⟨ZN, hZN, hZs, hrel⟩ := h L hRef hW hc hvw hG hph Lv hLv g q hrec
  refine ⟨cellSchur L.V, 1, ZN, cellSchur_mem_lowLetters L.connV, (lowLetters _).one_mem,
    by simp, hZN, hZs, ?_⟩
  simpa using hrel

theorem selfInnerReaderPositive_of_unit (h : PosRecordIdentityUnit) : SelfInnerReaderPositive :=
  selfInnerReaderPositive_of_recordIdentity (posRecordIdentity_of_unit h)

end SkewRibbonRecognition
