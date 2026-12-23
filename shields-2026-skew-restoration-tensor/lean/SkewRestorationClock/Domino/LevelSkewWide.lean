/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LevelSkewWide.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.LevelSkewCore
import SkewRestorationClock.Domino.LiftHorizonS

/-!
# The level skew through signed degree `p + w + 1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`lem:lift-horizon`, `eq:level-skew`): the coefficient identity of `LevelSkewCore` holds through
degree `c + p + w + 1`, because the error of the common sum starts at physical degree
`2p + w + 1` and `c < p`; the reflection of `Z = (A - B) M_{1/W}` therefore holds at every signed
degree `v ≤ p + w + 1`.

* `star_identityW`, `levelSkew_of_adjointW`: the wide-range versions of `star_identity`,
  `levelSkew_of_adjoint` (conclusion `LevelSkewTo (p + w + 1)`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p w : ℕ}

/-- **The coefficient of `(Z + D) z^c` vanishes through degree `c + p + w + 1`.** -/
theorem star_identityW (hp : 0 < p) {A A' B B' : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {W W₃ : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (hW₃ : constantCoeff W₃ ≠ 0)
    {κ : LambdaField}
    (hE : ∀ n, n ≤ 2 * p + w → coeff n (W₃ * W⁻¹) = if n = 0 then κ else 0)
    (hΔ : ∀ k n, n ≤ 2 * p + w → coeff n (cycApply (A + A' - B - B') (X ^ k)) = 0)
    (c d : ℕ) (hc : c < p) (hd : d ≤ c + p + w + 1) :
    coeff d (cycApply ((A - B) * phaseMat p W⁻¹) (X ^ c)) +
      coeff d (cycApply (A' * phaseMat p W⁻¹ - phaseMat p (W₃ * W⁻¹) * B' * phaseMat p W₃⁻¹)
        (X ^ c)) = 0 := by
  set E : LambdaField⟦X⟧ := W₃ * W⁻¹ with hEdef
  set g : LambdaField⟦X⟧ := W₃⁻¹ * X ^ c with hg
  set f : LambdaField⟦X⟧ := W⁻¹ * X ^ c with hf
  have hfE : f = E * g := by
    have : E * g = (W₃ * W₃⁻¹) * (W⁻¹ * X ^ c) := by rw [hEdef, hg]; ring
    rw [this, PowerSeries.mul_inv_cancel _ hW₃, one_mul]
  have hZ : cycApply ((A - B) * phaseMat p W⁻¹) (X ^ c) = cycApply A f - cycApply B f := by
    rw [cycApply_mulMat, cycApply_phaseMat hp, cycApply_sub]
  have hD : cycApply (A' * phaseMat p W⁻¹ - phaseMat p E * B' * phaseMat p W₃⁻¹) (X ^ c) =
      cycApply A' f - E * cycApply B' g := by
    rw [cycApply_sub, cycApply_mulMat, cycApply_mulMat, cycApply_mulMat, cycApply_phaseMat hp,
      cycApply_phaseMat hp, cycApply_phaseMat hp]
  set ε : LambdaField⟦X⟧ := E - C κ with hε
  have hεE : E = C κ + ε := by rw [hε]; ring
  have hεz : ∀ n, n ≤ 2 * p + w → coeff n ε = 0 := by
    intro n hn
    rw [hε, map_sub, hE n hn, coeff_C]
    split_ifs <;> simp
  have hB'f : cycApply B' f = C κ * cycApply B' g + cycApply B' (ε * g) := by
    rw [hfE, hεE, add_mul, cycApply_arg_add, cycApply_C_mul]
  have hΔf : cycApply (A + A' - B - B') f =
      cycApply A f + cycApply A' f - cycApply B f - cycApply B' f := by
    rw [cycApply_sub, cycApply_sub, cycApply_add]
  rw [hZ, hD]
  have hsum : cycApply A f - cycApply B f + (cycApply A' f - E * cycApply B' g) =
      cycApply (A + A' - B - B') f + (cycApply B' (ε * g) - ε * cycApply B' g) := by
    rw [hΔf, hB'f]
    conv_lhs => rw [hεE]
    ring
  rw [← map_add, hsum, map_add, map_sub]
  have t1 : coeff d (cycApply (A + A' - B - B') f) = 0 := by
    rw [hf, mul_comm, coeff_cycApply_series hp]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← coeff_cycApply_monomial hp, hΔ (c + m) d (by omega), mul_zero]
  obtain ⟨e, he⟩ : X ^ (2 * p + w + 1) ∣ ε := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    exact hεz n (by omega)
  have t3 : coeff d (ε * cycApply B' g) = 0 := by
    rw [he, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  have t2 : coeff d (cycApply B' (ε * g)) = 0 := by
    have : ε * g = X ^ (2 * p + w + 1 + c) * (e * W₃⁻¹) := by
      rw [he, hg]; ring_nf
    rw [this, coeff_cycApply_series hp]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [sLevel_eq_zero_of_lt_mod, mul_zero]
    have hlt := Nat.mod_lt (2 * p + w + 1 + c + m) hp
    generalize (2 * p + w + 1 + c + m) % p = r at hlt ⊢
    push_cast
    omega
  rw [t1, t2, t3]
  simp

/-- **The level skew of the red or blue matrix** from the adjoint relations of the projections
for the pairings `[z^w] W x y`, `[z^w] W₃ x y` and the horizon sum. -/
theorem levelSkew_of_adjointW (hp : 0 < p) (hw : w < p)
    {A A' B B' : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {W W₃ : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (hW₃ : constantCoeff W₃ ≠ 0)
    {κ : LambdaField}
    (hE : ∀ n, n ≤ 2 * p + w → coeff n (W₃ * W⁻¹) = if n = 0 then κ else 0)
    (hΔ : ∀ k n, n ≤ 2 * p + w → coeff n (cycApply (A + A' - B - B') (X ^ k)) = 0)
    (hA : (phaseMat p W⁻¹).map (HahnSeries.ofPowerSeries ℤ LambdaField) *
      dag (reflect p w hw) (gramU p w) (A.map (HahnSeries.ofPowerSeries ℤ LambdaField)) *
        (phaseMat p W).map (HahnSeries.ofPowerSeries ℤ LambdaField) =
          A'.map (HahnSeries.ofPowerSeries ℤ LambdaField))
    (hB : (phaseMat p W₃⁻¹).map (HahnSeries.ofPowerSeries ℤ LambdaField) *
      dag (reflect p w hw) (gramU p w) (B.map (HahnSeries.ofPowerSeries ℤ LambdaField)) *
        (phaseMat p W₃).map (HahnSeries.ofPowerSeries ℤ LambdaField) =
          B'.map (HahnSeries.ofPowerSeries ℤ LambdaField)) :
    LevelSkewTo ((p : ℤ) + w + 1) p w ((A - B) * phaseMat p W⁻¹) := by
  set Z := (A - B) * phaseMat p W⁻¹ with hZ
  set D := A' * phaseMat p W⁻¹ - phaseMat p (W₃ * W⁻¹) * B' * phaseMat p W₃⁻¹ with hD
  have entry := dag_red_entry hw hW hW₃ hA hB
  have key : ∀ (c c' : ℕ) (v : ℤ), c < p → c' < p → v ≤ (p : ℤ) + w + 1 → 0 ≤ (c : ℤ) + v →
      (c : ℤ) + c' ≡ (w : ℤ) - v [ZMOD p] → sLevel Z v c + sLevel Z v c' = 0 := by
    intro c c' v hc hc' hv hcv hcong
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = c + v := ⟨((c : ℤ) + v).toNat, Int.toNat_of_nonneg hcv⟩
    have hdle : d ≤ c + p + w + 1 := by omega
    have star := star_identityW hp hW hW₃ hE hΔ c d hc hdle
    have hsl1 : coeff d (cycApply Z (X ^ c)) = sLevel Z v c := by
      rw [coeff_cycApply_monomial hp, show (d : ℤ) - c = v by omega]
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
    rw [hsl1, hDc, hDsl] at star
    exact star
  intro v c c' hv hcong
  have hc0 : (c : ℤ) ≡ ((c % p : ℕ) : ℤ) [ZMOD p] := by
    rw [Int.natCast_mod]; exact (Int.mod_modEq _ _).symm
  have hc0' : (c' : ℤ) ≡ ((c' % p : ℕ) : ℤ) [ZMOD p] := by
    rw [Int.natCast_mod]; exact (Int.mod_modEq _ _).symm
  have hcong0 : ((c % p : ℕ) : ℤ) + ((c' % p : ℕ) : ℤ) ≡ (w : ℤ) - v [ZMOD p] :=
    ((hc0.symm.add hc0'.symm)).trans hcong
  have hlt := Nat.mod_lt c hp
  have hlt' := Nat.mod_lt c' hp
  rw [sLevel_congr Z v hc0, sLevel_congr Z v hc0']
  generalize c % p = x at hlt hcong0
  generalize c' % p = y at hlt' hcong0
  by_cases h1 : 0 ≤ (x : ℤ) + v
  · have := key x y v hlt hlt' hv h1 hcong0
    linear_combination this
  · by_cases h2 : 0 ≤ (y : ℤ) + v
    · have := key y x v hlt' hlt hv h2 (by rwa [add_comm])
      linear_combination this
    · have e1 : sLevel Z v x = 0 := by
        unfold sLevel; rw [Nat.mod_eq_of_lt hlt, if_neg h1]
      have e2 : sLevel Z v y = 0 := by
        unfold sLevel; rw [Nat.mod_eq_of_lt hlt', if_neg h2]
      rw [e1, e2]; ring

end SkewRestorationClock.Domino
