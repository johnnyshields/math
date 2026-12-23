/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PeriodSumAny.lean (neutral strip)
import SkewRestorationClock.Domino.OutSeat
import SkewRestorationClock.Domino.PeriodSumDomino
import SkewRestorationClock.Domino.PeriodSumSchur

/-!
# `lem:period-sum` with strips of either seat kind

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`).

A strip restores one seat of one signal: on the input side (`DominoStrip`, seat in the allowed
phases) or on the output side (`DominoStripOut`, seat in the prohibited phases).  `AnyStrip` is the
sum.  Both kinds have a cyclic signal `û` with `IsCycSignal`, so `period_sum_any` and
`period_sum_schur_any` hold for four strips of either kind.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix Finset

variable {K : Type*} [Field K]

/-- A domino strip with the restored seat on the output side (row set). -/
structure DominoStripOut (K : Type*) [Field K] (p : ℕ) (H : K⟦X⟧) where
  m : ℕ
  hm : 2 * p ≤ m + 1
  Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) K
  Cf : Finset (Fin (m + 1))
  If : Finset (Fin (m + 1))
  hLf : IsPaddedInverse (mulMat m H) Lf Cf If
  h0 : (0 : Fin (m + 1)) ∉ Cf
  L : Matrix (Fin p) (Fin p) K⟦X⟧
  C : Finset (Fin p)
  I : Finset (Fin p)
  hL : IsPaddedInverse (phaseMat p H) L C I
  /-- The restored output seat. -/
  r : Fin p
  hCf : ∀ k : Fin (m + 1), (k : ℕ) < 2 * p → k ∈ Cf → ∃ c ∈ C, (c : ℕ) = k % p
  hzero : ∃ c ∈ C, (c : ℕ) = 0
  hIf : ∀ i ∈ I, ∀ j, j < 2 → ¬ (j = 0 ∧ i = r) → ∃ k ∈ If, (k : ℕ) = j * p + i

namespace DominoStripOut

variable {p : ℕ} {H : K⟦X⟧}

noncomputable def U (S : DominoStripOut K p H) : K⟦X⟧ := unitU S.m S.Lf H
/-- The coefficient of the restored output seat. -/
noncomputable def a (S : DominoStripOut K p H) : K := coeff (S.r : ℕ) (H * S.U)
noncomputable def û (S : DominoStripOut K p H) : K⟦X⟧ := cycSigOut S.L S.r

theorem U_eq (hp : 0 < p) (S : DominoStripOut K p H) :
    ∀ k, k < 2 * p → coeff k S.U = S.a * coeff k S.û := by
  have hS := isStripSignal_smul_unitU S.hLf S.h0 (a := 1) one_ne_zero
  simp only [map_one, one_mul] at hS
  refine finite_signal_eq_cycSigOut hp S.hL (fun k => coeff k (unitU S.m S.Lf H)) ?_ ?_ ?_
  · intro k hk hne
    by_cases hk0 : k = 0
    · subst hk0; simpa using S.hzero
    · have hkm : k < S.m + 1 := by have := S.hm; omega
      by_cases hkC : (⟨k, hkm⟩ : Fin (S.m + 1)) ∈ S.Cf
      · exact S.hCf ⟨k, hkm⟩ hk hkC
      · exact absurd (hS.supp ⟨k, hkm⟩ (fun h => hk0 (by simpa using congrArg Fin.val h)) hkC) hne
  · intro i hi j hj hne
    have hcongr : ∀ n, n < 2 * p → coeff n (prefixSeries p (fun k => coeff k (unitU S.m S.Lf H))) =
        coeff n (unitU S.m S.Lf H) := fun n hn => by rw [coeff_prefixSeries, if_pos hn]
    have hprod := coeff_mul_congr_lt (f := H) (f' := H)
      (g := prefixSeries p fun k => coeff k (unitU S.m S.Lf H)) (g' := unitU S.m S.Lf H)
      (N := 2 * p) (fun _ _ => rfl) hcongr
    obtain ⟨k, hk, hkv⟩ := S.hIf i hi j hj hne
    rw [hprod _ (by have := i.2; have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)
                    rw [Nat.succ_mul] at this; omega), ← hkv]
    exact hS.vanish k hk
  · have hcongr : ∀ n, n < 2 * p → coeff n (prefixSeries p (fun k => coeff k (unitU S.m S.Lf H))) =
        coeff n (unitU S.m S.Lf H) := fun n hn => by rw [coeff_prefixSeries, if_pos hn]
    have hprod := coeff_mul_congr_lt (f := H) (f' := H)
      (g := prefixSeries p fun k => coeff k (unitU S.m S.Lf H)) (g' := unitU S.m S.Lf H)
      (N := 2 * p) (fun _ _ => rfl) hcongr
    rw [hprod _ (by have := S.r.2; omega)]
    rfl

theorem const_ne (S : DominoStripOut K p H) : coeff 0 S.U ≠ 0 := by
  have := (isStripSignal_smul_unitU S.hLf S.h0 (a := 1) one_ne_zero).const_ne
  simpa [DominoStripOut.U] using this

theorem a_ne (hp : 0 < p) (S : DominoStripOut K p H) : S.a ≠ 0 := by
  intro h
  have := S.U_eq hp 0 (by omega)
  rw [h, zero_mul] at this
  exact S.const_ne this

theorem û_const_ne (hp : 0 < p) (S : DominoStripOut K p H) : constantCoeff S.û ≠ 0 := by
  intro h
  have := S.U_eq hp 0 (by omega)
  have h' : coeff 0 S.û = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact h
  rw [h', mul_zero] at this
  exact S.const_ne this

end DominoStripOut

/-- A strip of either seat kind. -/
inductive AnyStrip (K : Type*) [Field K] (p : ℕ) (H : K⟦X⟧)
  | inp (S : DominoStrip K p H)
  | out (S : DominoStripOut K p H)

namespace AnyStrip

variable {p : ℕ} {H : K⟦X⟧}

/-- The cyclic padded inverse. -/
def L : AnyStrip K p H → Matrix (Fin p) (Fin p) K⟦X⟧
  | .inp S => S.L
  | .out S => S.L

/-- The finite strip signal. -/
noncomputable def U : AnyStrip K p H → K⟦X⟧
  | .inp S => S.U
  | .out S => S.U

/-- The coefficient of the restored seat. -/
noncomputable def a : AnyStrip K p H → K
  | .inp S => S.a
  | .out S => S.a

/-- The cyclic normalized signal. -/
noncomputable def û : AnyStrip K p H → K⟦X⟧
  | .inp S => S.û
  | .out S => S.û

theorem isCycSignal (S : AnyStrip K p H) : IsCycSignal S.L H S.û := by
  cases S with
  | inp S => exact cycSig_isCycSignal S.hL S.s
  | out S => exact cycSigOut_isCycSignal S.hL S.r

theorem U_eq (hp : 0 < p) (S : AnyStrip K p H) :
    ∀ k, k < 2 * p → coeff k S.U = S.a * coeff k S.û := by
  cases S with
  | inp S => exact S.U_eq hp
  | out S => exact S.U_eq hp

theorem a_ne (hp : 0 < p) (S : AnyStrip K p H) : S.a ≠ 0 := by
  cases S with
  | inp S => exact S.a_ne hp
  | out S => exact S.a_ne hp

theorem û_const_ne (hp : 0 < p) (S : AnyStrip K p H) : constantCoeff S.û ≠ 0 := by
  cases S with
  | inp S => exact S.û_const_ne hp
  | out S => exact S.û_const_ne hp

end AnyStrip

/-- **`lem:period-sum` for four strips of either seat kind.** -/
theorem period_sum_any {p : ℕ} (hp : 0 < p) {H : K⟦X⟧} (hH : constantCoeff H ≠ 0)
    (hder : ∀ k, 1 ≤ k → ∃ D : Derivation ℤ K K, IsVariation D (2 * p) H (X ^ k))
    (S₁ S₂ S₃ S₄ : AnyStrip K p H)
    (hW : ∀ n, n < 2 * p → coeff n (H * (S₁.U * S₂.U)) = coeff n (H * (S₃.U * S₄.U)))
    {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n < 2 * p) :
    coeff n ((cycApply (cycProj S₁.L H S₁.û) (X ^ k) + cycApply (cycProj S₂.L H S₂.û) (X ^ k)) -
      (cycApply (cycProj S₃.L H S₃.û) (X ^ k) + cycApply (cycProj S₄.L H S₄.û) (X ^ k))) = 0 := by
  have hc : ∀ S : AnyStrip K p H, ∀ n, n < 2 * p → coeff n S.U = coeff n (C S.a * S.û) :=
    fun S n hn => by rw [S.U_eq hp n hn, coeff_C_mul]
  have hW' := hW_cyc_of_finite (hc S₁) (hc S₂) (hc S₃) (hc S₄) hW
  exact cyc_period_sum hp hH hder S₁.isCycSignal S₂.isCycSignal S₃.isCycSignal S₄.isCycSignal
    (S₁.a_ne hp) (S₂.a_ne hp) (S₃.a_ne hp) (S₄.a_ne hp) (S₁.û_const_ne hp) (S₂.û_const_ne hp)
    (S₃.û_const_ne hp) (S₄.û_const_ne hp) hW' hk hn

/-- **`lem:period-sum` for two Schur-equal profiles, strips of either seat kind.** -/
theorem period_sum_schur_any {r : ℕ} (PF PH : SkewGluing.Profile (r + 1))
    (hS : PF.schur = PH.schur) {p : ℕ} (hp : 0 < p) (hspan : 2 * p ≤ Prof.span PF + 1)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
    {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n < 2 * p) :
    coeff n ((cycApply (cycProj S₁.L jtSeries S₁.û) (X ^ k) +
        cycApply (cycProj S₂.L jtSeries S₂.û) (X ^ k)) -
      (cycApply (cycProj S₃.L jtSeries S₃.û) (X ^ k) +
        cycApply (cycProj S₄.L jtSeries S₄.û) (X ^ k))) = 0 := by
  obtain ⟨hm, h1, h2, h3, h4⟩ := hU
  obtain ⟨hm', hW⟩ := hW_of_schur_eq PF PH hS
  refine period_sum_any hp (by simp [constantCoeff_jtSeries]) (hder_jtSeries p) S₁ S₂ S₃ S₄
    ?_ hk hn
  intro n hn'
  rw [h1, h2, h3, h4]
  exact hW n (by omega)

end SkewRestorationClock.Domino
