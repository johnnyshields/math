/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.SmallerWitness
import SkewRestorationClock.Domino.CopyAssemble
import SkewRestorationClock.Domino.SignedLevels

/-!
# The hypotheses of `lem:smaller` are satisfiable: the zigzag at pitch `4`, `g = 2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:smaller`).

`RowPeriodic g M` depends only on the `t = 0` matrix of `M` (`sLevel_neg`): the signed level at the
upper reach `a` and the input `i` is the entry `(i - a, i)` of that matrix.  For the individual
operator `indOp S S₁ S₂ = M_{1/u} L M_{𝓗 u} M_{1/W}` of a strip `S` this matrix is a product of
lower triangular Toeplitz matrices and `constM S.L`.  When the neutral selection of `S` is
`C = I = {1, 3}` at `p = 4`, `constM S.L` is lower triangular with diagonal the indicator of `C`
(`constM_L_lower`), so the product is lower triangular and its diagonal is the indicator of `C`
times a constant (`constM_indOp_lower`).  Hence the signed levels at upper reaches `a ≥ 1` vanish
and the level at `a = 0` is the indicator of the odd residues, which has period `2` on the rows
off the `2`-grid (`rowPeriodic_two_of_odd`).

`lemSmallerG_hypotheses`: the zigzag chart `zigzagChart` (pitch `4`, width `0`, parent the
eight-cell zigzag), paired with itself, gives a `DominoContext` whose strips `S₁`, `S₂` satisfy
`RowPeriodic 2 (indOp S₁ S₁ S₂)` and `RowPeriodic 2 (indOp S₂ S₁ S₂)`, with `1 < 2 < 4`,
`2 ∣ 4`: all hypotheses of `LemSmallerG` hold at one instance.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix

section Lower

variable {R : Type*} [CommRing R] {n : ℕ}

theorem lower_mul {X Y : Matrix (Fin n) (Fin n) R} (hX : ∀ i j, i < j → X i j = 0)
    (hY : ∀ i j, i < j → Y i j = 0) :
    (∀ i j, i < j → (X * Y) i j = 0) ∧ ∀ i, (X * Y) i i = X i i * Y i i := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : i < k
    · rw [hX i k hk, zero_mul]
    · have : k < j := by omega
      rw [hY k j this, mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with h | h
      · rw [hY k i h, mul_zero]
      · rw [hX i k h, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h

end Lower

/-- **The signed level at an upper reach**, for every input. -/
theorem sLevel_neg_gen {p : ℕ} (hp : 0 < p) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (a i : ℕ) :
    sLevel P (-(a : ℤ)) i =
      if h : a ≤ i % p then
        constantCoeff (P ⟨i % p - a, by have := Nat.mod_lt i hp; omega⟩ ⟨i % p, Nat.mod_lt i hp⟩)
      else 0 := by
  have hmod : sLevel P (-(a : ℤ)) i = sLevel P (-(a : ℤ)) (i % p) := by
    unfold sLevel; rw [Nat.mod_mod]
  rw [hmod]
  by_cases h : a ≤ i % p
  · rw [dif_pos h, sLevel_neg P h (Nat.mod_lt i hp)]
  · rw [dif_neg h]
    unfold sLevel
    rw [Nat.mod_mod, if_neg (by omega)]

/-- The `t = 0` matrix of `phaseMat` at `p = 4`: zero above the diagonal. -/
theorem constM_phaseMat_lower (g : LambdaField⟦X⟧) (i j : Fin 4) (hij : i < j) :
    constM (phaseMat 4 g) i j = 0 := by
  rw [constM_phaseMat]; rw [if_neg (by omega)]

/-- **`constM S.L` for the neutral selection `{1, 3}`**: lower triangular with diagonal the
indicator of the selection. -/
theorem constM_L_lower {L : Matrix (Fin 4) (Fin 4) LambdaField⟦X⟧}
    (hL : IsPaddedInverse (phaseMat 4 jtSeries) L ({1, 3} : Finset (Fin 4)) {1, 3}) :
    (∀ i j : Fin 4, i < j → constM L i j = 0) ∧
      ∀ k : Fin 4, constM L k k = if k ∈ ({1, 3} : Finset (Fin 4)) then 1 else 0 := by
  have hc := IsPaddedInverse.constM hL
  have T13 : constM (phaseMat 4 jtSeries) 1 3 = 0 := constM_phaseMat_lower _ _ _ (by decide)
  have T11 : constM (phaseMat 4 jtSeries) 1 1 = 1 := by
    rw [constM_phaseMat_diag]; simp [constantCoeff_jtSeries]
  have T33 : constM (phaseMat 4 jtSeries) 3 3 = 1 := by
    rw [constM_phaseMat_diag]; simp [constantCoeff_jtSeries]
  have e13 := hc.left 1 (by decide) 3 (by decide)
  have e11 := hc.left 1 (by decide) 1 (by decide)
  have e33 := hc.left 3 (by decide) 3 (by decide)
  simp only [Finset.sum_pair (show (1 : Fin 4) ≠ 3 by decide), T13, T11, T33,
    if_neg (show ¬ ((1 : Fin 4) = 3) by decide), if_true, mul_zero, mul_one, zero_add]
    at e13 e11 e33
  have L13 : constM L 1 3 = 0 := by simpa using e13
  refine ⟨fun i j hij => ?_, fun k => ?_⟩
  · by_cases hi : i ∈ ({1, 3} : Finset (Fin 4))
    · by_cases hj : j ∈ ({1, 3} : Finset (Fin 4))
      · have : i = 1 ∧ j = 3 := by
          fin_cases i <;> fin_cases j <;> simp_all <;> omega
        obtain ⟨rfl, rfl⟩ := this
        exact L13
      · exact hc.col_eq_zero i j hj
    · exact hc.row_eq_zero i hi j
  · by_cases hk : k ∈ ({1, 3} : Finset (Fin 4))
    · rw [if_pos hk]
      fin_cases k <;> simp_all
    · rw [if_neg hk]; exact hc.row_eq_zero k hk k

/-- **The individual operator at the neutral selection `{1, 3}`**: its `t = 0` matrix is lower
triangular with diagonal the indicator of `{1, 3}` times a constant. -/
theorem constM_indOp_lower (S S₁ S₂ : AnyStrip LambdaField 4 jtSeries)
    (hL : IsPaddedInverse (phaseMat 4 jtSeries) S.L ({1, 3} : Finset (Fin 4)) {1, 3}) :
    (∀ i j : Fin 4, i < j → constM (indOp S S₁ S₂) i j = 0) ∧
      ∃ κ : LambdaField, ∀ k : Fin 4,
        constM (indOp S S₁ S₂) k k = if k ∈ ({1, 3} : Finset (Fin 4)) then κ else 0 := by
  obtain ⟨hLl, hLd⟩ := constM_L_lower hL
  have e : constM (indOp S S₁ S₂) =
      constM (phaseMat 4 S.û⁻¹) * constM S.L * constM (phaseMat 4 (jtSeries * S.û)) *
        constM (phaseMat 4 (normW S₁ S₂)⁻¹) := by
    unfold indOp cycProj
    simp only [constM_mul]
  rw [e]
  have hA := fun i j (h : i < j) => constM_phaseMat_lower S.û⁻¹ i j h
  have hB := fun i j (h : i < j) => constM_phaseMat_lower (jtSeries * S.û) i j h
  have hD := fun i j (h : i < j) => constM_phaseMat_lower (normW S₁ S₂)⁻¹ i j h
  obtain ⟨m1, d1⟩ := lower_mul hA hLl
  obtain ⟨m2, d2⟩ := lower_mul m1 hB
  obtain ⟨m3, d3⟩ := lower_mul m2 hD
  refine ⟨m3, constantCoeff S.û⁻¹ * constantCoeff (jtSeries * S.û) *
    constantCoeff (normW S₁ S₂)⁻¹, fun k => ?_⟩
  rw [d3, d2, d1, constM_phaseMat_diag, constM_phaseMat_diag, constM_phaseMat_diag, hLd]
  split_ifs <;> ring

/-- **`RowPeriodic 2` from a lower triangular `t = 0` matrix whose diagonal is the indicator of the
odd residues times a constant** (`p = 4`). -/
theorem rowPeriodic_two_of_odd {M : Matrix (Fin 4) (Fin 4) LambdaField⟦X⟧}
    (hlow : ∀ i j : Fin 4, i < j → constM M i j = 0)
    (hdiag : ∃ κ : LambdaField, ∀ k : Fin 4,
      constM M k k = if k ∈ ({1, 3} : Finset (Fin 4)) then κ else 0) :
    RowPeriodic 2 M := by
  obtain ⟨κ, hκ⟩ := hdiag
  intro a ha i hi
  have hp : 0 < 4 := by norm_num
  rw [sLevel_neg_gen hp, sLevel_neg_gen hp]
  by_cases h0 : a = 0
  · subst h0
    have hodd : i % 4 = 1 ∨ i % 4 = 3 := by omega
    have hodd' : (i + 2) % 4 = 1 ∨ (i + 2) % 4 = 3 := by omega
    have key : ∀ k (hk : k < 4), (k = 1 ∨ k = 3) →
        constantCoeff (M ⟨k - 0, by omega⟩ ⟨k, hk⟩) = κ := by
      intro k hk hk'
      have h1 := hκ ⟨k, hk⟩
      have h2 : ((⟨k, hk⟩ : Fin 4) ∈ ({1, 3} : Finset (Fin 4))) := by
        rcases hk' with rfl | rfl <;> simp [Fin.ext_iff]
      rw [if_pos h2] at h1
      have h3 : (⟨k - 0, by omega⟩ : Fin 4) = ⟨k, hk⟩ := Fin.ext (by simp)
      rw [h3]; exact h1
    rw [dif_pos (Nat.zero_le _), dif_pos (Nat.zero_le _), key _ (Nat.mod_lt _ hp) hodd,
      key _ (Nat.mod_lt _ hp) hodd']
  · have zero : ∀ k (hk : k < 4) (hak : a ≤ k),
        constantCoeff (M ⟨k - a, by omega⟩ ⟨k, hk⟩) = 0 := by
      intro k hk hak
      exact hlow ⟨k - a, by omega⟩ ⟨k, hk⟩ (by simp; omega)
    have z1 : (if h : a ≤ (i + 2) % 4 then
        constantCoeff (M ⟨(i + 2) % 4 - a, by omega⟩ ⟨(i + 2) % 4, Nat.mod_lt _ hp⟩) else 0) =
        0 := by
      split_ifs with h
      · exact zero _ (Nat.mod_lt _ hp) h
      · rfl
    have z2 : (if h : a ≤ i % 4 then
        constantCoeff (M ⟨i % 4 - a, by omega⟩ ⟨i % 4, Nat.mod_lt _ hp⟩) else 0) = 0 := by
      split_ifs with h
      · exact zero _ (Nat.mod_lt _ hp) h
      · rfl
    rw [z1, z2]

/-- **The setting of `lem:smaller` with `RowPeriodic 2` on the individual operators**, at the zigzag
chart of pitch `4`.  Every hypothesis of `LemSmallerG` holds. -/
theorem lemSmallerG_hypotheses :
    ∃ (p r w : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
      (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
      DominoContext p r w PF PH χ χ' S₁ S₂ S₃ S₄ ∧
        ∃ g : ℕ, 1 < g ∧ g < p ∧ g ∣ p ∧
          RowPeriodic g (indOp S₁ S₁ S₂) ∧ RowPeriodic g (indOp S₂ S₁ S₂) := by
  obtain ⟨w, r, PF, PH, S₁, S₂, S₃, S₄, ctx⟩ := dominoContext_pitch_four
  refine ⟨4, r, w, PF, PH, zigzagChart, zigzagChart, S₁, S₂, S₃, S₄, ctx, 2, by norm_num,
    by norm_num, by norm_num, ?_⟩
  obtain ⟨T₃, T₄, ⟨⟨-, h1, h2, -, -⟩, -⟩, -⟩ := ctx.strips
  have hF : IsConnectedSkew zigzagChart.parent := by
    have hch : zigzagChart.IsChartOf zigzagChart.parent := ⟨0, (translate_zero).symm⟩
    exact zigzagChart_isProperLegalOfPitch.1.isConnectedSkew_parent_of hch
  have hR := isConnectedSkew_rotate hF
  have nF : neutralC (cellProfile zigzagChart.parent).2 4 = ({1, 3} : Finset (Fin 4)) ∧
      neutralI (cellProfile zigzagChart.parent).2 4 = ({1, 3} : Finset (Fin 4)) := by
    constructor <;> (ext i; fin_cases i <;>
      simp [neutralC, neutralI, ← wordY_cellProfile hF, ← wordX_cellProfile hF] <;> decide +kernel)
  have nR : neutralC (cellProfile (rotate zigzagChart.parent)).2 4 = ({1, 3} : Finset (Fin 4)) ∧
      neutralI (cellProfile (rotate zigzagChart.parent)).2 4 = ({1, 3} : Finset (Fin 4)) := by
    constructor <;> (ext i; fin_cases i <;>
      simp [neutralC, neutralI, ← wordY_cellProfile hR, ← wordX_cellProfile hR] <;> decide +kernel)
  rw [nF.1, nF.2] at h1
  rw [nR.1, nR.2] at h2
  obtain ⟨l1, d1⟩ := constM_indOp_lower S₁ S₁ S₂ h1
  obtain ⟨l2, d2⟩ := constM_indOp_lower S₂ S₁ S₂ h2
  exact ⟨rowPeriodic_two_of_odd l1 d1, rowPeriodic_two_of_odd l2 d2⟩

end SkewRestorationClock.Domino
