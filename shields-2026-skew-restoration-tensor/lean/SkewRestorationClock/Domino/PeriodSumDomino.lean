/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PeriodSumDomino.lean (neutral strip)
import SkewRestorationClock.Domino.Identification
import SkewRestorationClock.Domino.CyclicPeriodSum

/-!
# `lem:period-sum` for four domino strips

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`, `eq:period-sum`).

A `DominoStrip` bundles, for one reading of one domino chart, the finite proper padded inverse of
the chart (positions `0, …, m`) with its selection, the cyclic padded inverse of the phase square
over `K⟦t⟧`, the neutral phases `C`, `I`, the restored seat `s`, and the word-level facts relating
the two selections on the first `2p` positions.  `period_sum_domino` states `eq:period-sum` modulo
`t²` for four such strips of one heat `𝓗` whose finite paired products agree through degree
`2p - 1`: `(P₁ + P₂) z^k = (P₃ + P₄) z^k` through degree `2p - 1`, `k ≥ 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix Finset

variable {K : Type*} [Field K]

/-- One reading of one domino chart: finite and cyclic data and the word-level facts. -/
structure DominoStrip (K : Type*) [Field K] (p : ℕ) (H : K⟦X⟧) where
  /-- Last position of the finite strip. -/
  m : ℕ
  hm : 2 * p ≤ m + 1
  /-- The finite proper padded inverse and its selection. -/
  Lf : Matrix (Fin (m + 1)) (Fin (m + 1)) K
  Cf : Finset (Fin (m + 1))
  If : Finset (Fin (m + 1))
  hLf : IsPaddedInverse (mulMat m H) Lf Cf If
  h0 : (0 : Fin (m + 1)) ∉ Cf
  /-- The cyclic padded inverse over `K⟦t⟧` of the neutral phase square. -/
  L : Matrix (Fin p) (Fin p) K⟦X⟧
  C : Finset (Fin p)
  I : Finset (Fin p)
  hL : IsPaddedInverse (phaseMat p H) L C I
  /-- The restored seat. -/
  s : Fin p
  hs : s ∉ C
  hCf : ∀ k : Fin (m + 1), (k : ℕ) < 2 * p → k ∈ Cf → (∃ c ∈ C, (c : ℕ) = k % p) ∨ (k : ℕ) = s
  hzero : (∃ c ∈ C, (c : ℕ) = 0) ∨ (0 : ℕ) = s
  hIf : ∀ i ∈ I, ∀ j, j < 2 → ∃ k ∈ If, (k : ℕ) = j * p + i

namespace DominoStrip

variable {p : ℕ} {H : K⟦X⟧}

/-- The finite strip signal `U = 1 - L_fin 𝓗`. -/
noncomputable def U (S : DominoStrip K p H) : K⟦X⟧ := unitU S.m S.Lf H

/-- The coefficient of the restored seat. -/
noncomputable def a (S : DominoStrip K p H) : K := coeff (S.s : ℕ) S.U

/-- The cyclic normalized signal. -/
noncomputable def û (S : DominoStrip K p H) : K⟦X⟧ := cycSig S.L H S.s

theorem U_eq (hp : 0 < p) (S : DominoStrip K p H) :
    ∀ k, k < 2 * p → coeff k S.U = S.a * coeff k S.û :=
  finite_unitU_eq_cycSig hp S.hm S.hLf S.h0 S.hL S.hs S.hCf S.hzero S.hIf

theorem const_ne (S : DominoStrip K p H) : coeff 0 S.U ≠ 0 := by
  have := (isStripSignal_smul_unitU S.hLf S.h0 (a := 1) one_ne_zero).const_ne
  simpa [DominoStrip.U] using this

theorem a_ne (hp : 0 < p) (S : DominoStrip K p H) : S.a ≠ 0 := by
  intro h
  have := S.U_eq hp 0 (by omega)
  rw [h, zero_mul] at this
  exact S.const_ne this

theorem û_const_ne (hp : 0 < p) (S : DominoStrip K p H) : constantCoeff S.û ≠ 0 := by
  intro h
  have := S.U_eq hp 0 (by omega)
  have h' : coeff 0 S.û = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact h
  rw [h', mul_zero] at this
  exact S.const_ne this

end DominoStrip

/-- **`lem:period-sum` for four domino strips.**  If `H U₁ U₂ ≡ H U₃ U₄` through degree `2p - 1`
for the finite strip signals, and the variations `∂𝓗 = 𝓗 z^k` exist through degree `2p - 1`, then
`(P₁ + P₂) z^k = (P₃ + P₄) z^k` through degree `2p - 1` for every `k ≥ 1`. -/
theorem period_sum_domino {p : ℕ} (hp : 0 < p) {H : K⟦X⟧} (hH : constantCoeff H ≠ 0)
    (hder : ∀ k, 1 ≤ k → ∃ D : Derivation ℤ K K, IsVariation D (2 * p) H (X ^ k))
    (S₁ S₂ S₃ S₄ : DominoStrip K p H)
    (hW : ∀ n, n < 2 * p → coeff n (H * (S₁.U * S₂.U)) = coeff n (H * (S₃.U * S₄.U)))
    {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n < 2 * p) :
    coeff n ((cycApply (cycProj S₁.L H S₁.û) (X ^ k) + cycApply (cycProj S₂.L H S₂.û) (X ^ k)) -
      (cycApply (cycProj S₃.L H S₃.û) (X ^ k) + cycApply (cycProj S₄.L H S₄.û) (X ^ k))) = 0 := by
  have hc : ∀ S : DominoStrip K p H, ∀ n, n < 2 * p → coeff n S.U = coeff n (C S.a * S.û) :=
    fun S n hn => by rw [S.U_eq hp n hn, coeff_C_mul]
  have hW' := hW_cyc_of_finite (hc S₁) (hc S₂) (hc S₃) (hc S₄) hW
  exact cyc_period_sum hp hH hder (cycSig_isCycSignal S₁.hL S₁.s) (cycSig_isCycSignal S₂.hL S₂.s)
    (cycSig_isCycSignal S₃.hL S₃.s) (cycSig_isCycSignal S₄.hL S₄.s) (S₁.a_ne hp) (S₂.a_ne hp)
    (S₃.a_ne hp) (S₄.a_ne hp) (S₁.û_const_ne hp) (S₂.û_const_ne hp) (S₃.û_const_ne hp)
    (S₄.û_const_ne hp) hW' hk hn

end SkewRestorationClock.Domino
