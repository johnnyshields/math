/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LevelSkewCore.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.LevelSkewAdjoint

/-!
# The level skew from the adjoint identity and the horizon sum

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`lem:lift-horizon`, `eq:level-skew`).

* `star_identity`: for `Z = (A - B) M_{1/W}` and `D = A' M_{1/W} - M_{E} B' M_{1/W₃}`, `E = W₃/W`,
  the coefficient of degree `d ≤ c + p` of `(Z + D) z^c` vanishes when `A + A' - B - B'` acts as
  zero through degree `2p + w` and `E` is a constant through degree `2p + w`.
* `levelSkew_of_adjoint`: the adjoint relations of `A, A'` and `B, B'` for the pairings
  `[z^w] W x y`, `[z^w] W₃ x y` give `LevelSkew p w Z`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p w : ℕ}

/-- **The coefficient of `(Z + D) z^c` vanishes through degree `c + p`.** -/
theorem star_identity (hp : 0 < p) {A A' B B' : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {W W₃ : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (hW₃ : constantCoeff W₃ ≠ 0)
    {κ : LambdaField}
    (hE : ∀ n, n ≤ 2 * p + w → coeff n (W₃ * W⁻¹) = if n = 0 then κ else 0)
    (hΔ : ∀ k n, n ≤ 2 * p + w → coeff n (cycApply (A + A' - B - B') (X ^ k)) = 0)
    (c d : ℕ) (hc : c < p) (hd : d ≤ c + p) :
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

/-- **The index arithmetic of the reflection.**  For an output degree `m p + ra = c + v` and the
reflected input `sa` of the output phase `ra` and `sc` of the input phase `c`, the partner input
`c'` of `c + c' ≡ w - v` is `sa`, and the entry of the partner sits at the `t`-order
`m + δa - δc` and degree `c' + v`, or at negative degree. -/
theorem skew_arith (hp : 0 < p) (hw : w < p) {m ra c c' sa sc δa δc : ℕ} {v : ℤ}
    (hra : ra < p) (hc : c < p) (hc' : c' < p)
    (hsa : sa = if ra ≤ w then w - ra else w + p - ra)
    (hsc : sc = if c ≤ w then w - c else w + p - c)
    (hδa : δa = if ra ≤ w then 0 else 1) (hδc : δc = if c ≤ w then 0 else 1)
    (hd : (m : ℤ) * p + ra = c + v) (hcong : (c : ℤ) + c' ≡ (w : ℤ) - v [ZMOD p]) :
    c' = sa ∧ ((δc ≤ m + δa ∧ ((m + δa - δc : ℕ) : ℤ) * p + sc = c' + v) ∨
      (¬ δc ≤ m + δa ∧ (c' : ℤ) + v < 0)) := by
  have hsa' : (sa : ℤ) = w - ra + p * δa := by
    by_cases h : ra ≤ w
    · rw [if_pos h] at hsa hδa
      subst hsa hδa
      push_cast [Nat.cast_sub h]; ring
    · rw [if_neg h] at hsa hδa
      subst hsa hδa
      have : ra ≤ w + p := by omega
      push_cast [Nat.cast_sub this]; ring
  have hsc' : (sc : ℤ) = w - c + p * δc := by
    by_cases h : c ≤ w
    · rw [if_pos h] at hsc hδc
      subst hsc hδc
      push_cast [Nat.cast_sub h]; ring
    · rw [if_neg h] at hsc hδc
      subst hsc hδc
      have : c ≤ w + p := by omega
      push_cast [Nat.cast_sub this]; ring
  have hsalt : sa < p := by
    split_ifs at hsa <;> omega
  have hδa1 : δa ≤ 1 := by split_ifs at hδa <;> omega
  have hδc1 : δc ≤ 1 := by split_ifs at hδc <;> omega
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcong
  have hx : (p : ℤ) ∣ (c' : ℤ) - sa :=
    ⟨-k - m - δa, by linear_combination (-1) * hk + hd + (-1) * hsa'⟩
  have hc'sa : c' = sa := by
    have h0 : (c' : ℤ) - sa = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hx
      rw [abs_lt]
      constructor <;> omega
    omega
  refine ⟨hc'sa, ?_⟩
  by_cases h : δc ≤ m + δa
  · left
    refine ⟨h, ?_⟩
    push_cast [Nat.cast_sub h]
    subst hc'sa
    linear_combination hd + hsc' - hsa'
  · right
    refine ⟨h, ?_⟩
    have hm : m = 0 := by omega
    have hδc' : δc = 1 := by omega
    have hδa' : δa = 0 := by omega
    subst hm
    rw [hδc'] at hδc
    rw [hδa'] at hδa
    have hcw : ¬ c ≤ w := by
      intro hh; rw [if_pos hh] at hδc; omega
    have hraw : ra ≤ w := by
      by_contra hh; rw [if_neg hh] at hδa; omega
    rw [if_pos hraw] at hsa
    push_cast at hd
    omega

/-- **The level skew of the red or blue matrix** from the adjoint relations of the projections
for the pairings `[z^w] W x y`, `[z^w] W₃ x y` and the horizon sum. -/
theorem levelSkew_of_adjoint (hp : 0 < p) (hw : w < p)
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
    LevelSkew p w ((A - B) * phaseMat p W⁻¹) := by
  set Z := (A - B) * phaseMat p W⁻¹ with hZ
  set D := A' * phaseMat p W⁻¹ - phaseMat p (W₃ * W⁻¹) * B' * phaseMat p W₃⁻¹ with hD
  have entry := dag_red_entry hw hW hW₃ hA hB
  have key : ∀ (c c' : ℕ) (v : ℤ), c < p → c' < p → v ≤ p → 0 ≤ (c : ℤ) + v →
      (c : ℤ) + c' ≡ (w : ℤ) - v [ZMOD p] → sLevel Z v c + sLevel Z v c' = 0 := by
    intro c c' v hc hc' hv hcv hcong
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = c + v := ⟨((c : ℤ) + v).toNat, Int.toNat_of_nonneg hcv⟩
    have hdle : d ≤ c + p := by omega
    have star := star_identity hp hW hW₃ hE hΔ c d hc hdle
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
