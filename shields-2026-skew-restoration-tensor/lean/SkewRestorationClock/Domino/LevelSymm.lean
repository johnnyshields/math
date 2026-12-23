/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LevelSymm.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.LevelSkewWide

/-!
# The symmetric reflection of the midpoint `C + C'`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`lem:lift-horizon`): `S = (C + C')/2` satisfies the reflection `eq:level-skew` with positive sign.
The adjoint of `C = A M_{1/W}` for the bare phase pairing is `C'` exactly, so no horizon sum is
involved and the reflection holds at every signed degree.

* `level_of_entry`: an entrywise relation `X^{δ(σa)} D_{ab} = X^{δ(σb)} Z_{σb σa}` reads, at a
  signed degree `v`, as `[z^{c+v}] D z^c = Z_v(c')` for `c + c' ≡ w - v`.
* `levelSymm_of_adjoint`: `LevelSymmTo N` for `A M_{1/W} + A' M_{1/W}` from the adjoint relations
  of `A` and `A'` (for every bound `N`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p w : ℕ}

/-- **An entrywise reflection read at a signed degree.** -/
theorem level_of_entry (hp : 0 < p) (hw : w < p) {Z D : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (entry : ∀ a b : Fin p, X ^ carry w ((reflect p w hw a : Fin p) : ℕ) * D a b =
      X ^ carry w ((reflect p w hw b : Fin p) : ℕ) * Z (reflect p w hw b) (reflect p w hw a))
    (c c' d : ℕ) (v : ℤ) (hc : c < p) (hc' : c' < p) (hd : (d : ℤ) = c + v)
    (hcong : (c : ℤ) + c' ≡ (w : ℤ) - v [ZMOD p]) :
    coeff d (cycApply D (X ^ c)) = sLevel Z v c' := by
  set m := d / p with hm
  set ra := d % p with hra
  have hrap : ra < p := Nat.mod_lt _ hp
  have hdm : d = m * p + ra := (Nat.div_add_mod' d p).symm
  set a : Fin p := ⟨ra, hrap⟩ with ha
  set cF : Fin p := ⟨c, hc⟩ with hcF
  have hDc : coeff d (cycApply D (X ^ c)) = coeff m (D a cF) := by
    have := coeff_cycApply_X_pow D cF a m
    rw [hdm]
    exact this
  have ent := entry a cF
  set σa := reflect p w hw a with hσa
  set σc := reflect p w hw cF with hσc
  have e1 := congrArg (coeff (m + carry w (σa : ℕ))) ent
  rw [coeff_X_pow_mul, coeff_X_pow_mul'] at e1
  have hca : carry w (σa : ℕ) = if ra ≤ w then 0 else 1 := by
    rw [hσa, carry_reflect hw a]; rfl
  have hcb : carry w (σc : ℕ) = if c ≤ w then 0 else 1 := by
    rw [hσc, carry_reflect hw cF]; rfl
  have hsa : (σa : ℕ) = if ra ≤ w then w - ra else w + p - ra := rfl
  have hsc : (σc : ℕ) = if c ≤ w then w - c else w + p - c := rfl
  have hmd : (m : ℤ) * p + ra = c + v := by
    have : (d : ℤ) = m * p + ra := by exact_mod_cast hdm
    omega
  obtain ⟨hc'eq, hcase⟩ := skew_arith hp hw (m := m) (ra := ra) (c := c) (c' := c')
    (sa := (σa : ℕ)) (sc := (σc : ℕ)) (δa := carry w (σa : ℕ)) (δc := carry w (σc : ℕ))
    hrap hc hc' hsa hsc hca hcb hmd hcong
  have hc'σ : (σa : ℕ) = c' := hc'eq.symm
  have hDsl : coeff m (D a cF) = sLevel Z v c' := by
    rcases hcase with ⟨hle, hdeg⟩ | ⟨hnle, hneg⟩
    · rw [if_pos hle] at e1
      rw [e1]
      have h2 := coeff_cycApply_X_pow Z σa σc
        (m + carry w (σa : ℕ) - carry w (σc : ℕ))
      have hX : (X : LambdaField⟦X⟧) ^ (σa : ℕ) = X ^ c' := by rw [hc'σ]
      rw [hX] at h2
      generalize m + carry w (σa : ℕ) - carry w (σc : ℕ) = n' at hdeg h2 ⊢
      rw [← h2]
      have hN : (((n' * p + (σc : ℕ) : ℕ)) : ℤ) = c' + v := by
        push_cast
        linarith
      rw [coeff_cycApply_monomial hp Z c' (n' * p + (σc : ℕ))]
      congr 1
      omega
    · rw [if_neg hnle] at e1
      rw [e1]
      unfold sLevel
      rw [Nat.mod_eq_of_lt hc', if_neg (by omega)]
  rw [hDc]; exact hDsl

/-- The adjoint of `C = A M_{1/W}` is `C' = A' M_{1/W}` and conversely, so `C + C'` is self-adjoint:
`LevelSymmTo N` at every bound `N`. -/
theorem levelSymm_of_adjoint (hp : 0 < p) (hw : w < p)
    {A A' : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {W : LambdaField⟦X⟧}
    (hW : constantCoeff W ≠ 0)
    (hA : (phaseMat p W⁻¹).map (HahnSeries.ofPowerSeries ℤ LambdaField) *
      dag (reflect p w hw) (gramU p w) (A.map (HahnSeries.ofPowerSeries ℤ LambdaField)) *
        (phaseMat p W).map (HahnSeries.ofPowerSeries ℤ LambdaField) =
          A'.map (HahnSeries.ofPowerSeries ℤ LambdaField))
    (hA' : (phaseMat p W⁻¹).map (HahnSeries.ofPowerSeries ℤ LambdaField) *
      dag (reflect p w hw) (gramU p w) (A'.map (HahnSeries.ofPowerSeries ℤ LambdaField)) *
        (phaseMat p W).map (HahnSeries.ofPowerSeries ℤ LambdaField) =
          A.map (HahnSeries.ofPowerSeries ℤ LambdaField)) (N : ℤ) :
    LevelSymmTo N p w (A * phaseMat p W⁻¹ + A' * phaseMat p W⁻¹) := by
  have hdag0 : dag (reflect p w hw) (gramU p w)
      ((0 : Matrix (Fin p) (Fin p) LambdaField⟦X⟧).map
        (HahnSeries.ofPowerSeries ℤ LambdaField)) = 0 := by
    ext a b
    simp [dag_apply]
  have hB0 : (phaseMat p W⁻¹).map (HahnSeries.ofPowerSeries ℤ LambdaField) *
      dag (reflect p w hw) (gramU p w)
        ((0 : Matrix (Fin p) (Fin p) LambdaField⟦X⟧).map
          (HahnSeries.ofPowerSeries ℤ LambdaField)) *
        (phaseMat p W).map (HahnSeries.ofPowerSeries ℤ LambdaField) =
      (0 : Matrix (Fin p) (Fin p) LambdaField⟦X⟧).map (HahnSeries.ofPowerSeries ℤ LambdaField) := by
    rw [hdag0]; simp
  have e1 := dag_red_entry hw hW hW hA hB0
  have e2 := dag_red_entry hw hW hW hA' hB0
  have entry : ∀ a b : Fin p, X ^ carry w ((reflect p w hw a : Fin p) : ℕ) *
      (A * phaseMat p W⁻¹ + A' * phaseMat p W⁻¹) a b =
      X ^ carry w ((reflect p w hw b : Fin p) : ℕ) *
        (A * phaseMat p W⁻¹ + A' * phaseMat p W⁻¹) (reflect p w hw b) (reflect p w hw a) := by
    intro a b
    have f1 := e1 a b
    have f2 := e2 a b
    simp only [Matrix.map_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at f1 f2
    simp only [Matrix.add_apply, mul_add]
    linear_combination f2 + f1
  have key : ∀ (c c' : ℕ) (v : ℤ), c < p → c' < p → 0 ≤ (c : ℤ) + v →
      (c : ℤ) + c' ≡ (w : ℤ) - v [ZMOD p] →
      sLevel (A * phaseMat p W⁻¹ + A' * phaseMat p W⁻¹) v c =
        sLevel (A * phaseMat p W⁻¹ + A' * phaseMat p W⁻¹) v c' := by
    intro c c' v hc hc' h1 hcong
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = c + v :=
      ⟨((c : ℤ) + v).toNat, Int.toNat_of_nonneg h1⟩
    have hsl1 : coeff d (cycApply (A * phaseMat p W⁻¹ + A' * phaseMat p W⁻¹) (X ^ c)) =
        sLevel (A * phaseMat p W⁻¹ + A' * phaseMat p W⁻¹) v c := by
      rw [coeff_cycApply_monomial hp, show (d : ℤ) - c = v by omega]
    rw [← hsl1]
    exact level_of_entry hp hw entry c c' d v hc hc' hd hcong
  intro v c c' _ hcong
  have hc0 : (c : ℤ) ≡ ((c % p : ℕ) : ℤ) [ZMOD p] := by
    rw [Int.natCast_mod]; exact (Int.mod_modEq _ _).symm
  have hc0' : (c' : ℤ) ≡ ((c' % p : ℕ) : ℤ) [ZMOD p] := by
    rw [Int.natCast_mod]; exact (Int.mod_modEq _ _).symm
  have hcong0 : ((c % p : ℕ) : ℤ) + ((c' % p : ℕ) : ℤ) ≡ (w : ℤ) - v [ZMOD p] :=
    ((hc0.symm.add hc0'.symm)).trans hcong
  have hlt := Nat.mod_lt c hp
  have hlt' := Nat.mod_lt c' hp
  rw [sLevel_congr _ v hc0, sLevel_congr _ v hc0']
  generalize c % p = x at hlt hcong0
  generalize c' % p = y at hlt' hcong0
  by_cases h1 : 0 ≤ (x : ℤ) + v
  · exact key x y v hlt hlt' h1 hcong0
  · by_cases h2 : 0 ≤ (y : ℤ) + v
    · exact (key y x v hlt' hlt h2 (by rwa [add_comm])).symm
    · have e1 : sLevel (A * phaseMat p W⁻¹ + A' * phaseMat p W⁻¹) v x = 0 := by
        unfold sLevel; rw [Nat.mod_eq_of_lt hlt, if_neg h1]
      have e2 : sLevel (A * phaseMat p W⁻¹ + A' * phaseMat p W⁻¹) v y = 0 := by
        unfold sLevel; rw [Nat.mod_eq_of_lt hlt', if_neg h2]
      rw [e1, e2]

end SkewRestorationClock.Domino
