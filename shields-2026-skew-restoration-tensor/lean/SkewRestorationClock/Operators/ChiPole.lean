/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ChiPole.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.GaugeRegular
import SkewRestorationClock.Operators.CornerBridge
import SkewRestorationClock.Ribbon.ExtremeExpansion
import SkewRestorationClock.Operators.ProfileSupport

/-!
# The Schur complement at the pole

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): `ι(χ_C) = T γ` with `γ(0) ≠ 0`.

For a profile `P` with at least two rows, the block determinant `s_P = a h_m + R` is linear in the top
letter `h_m` with `a ≠ 0` and `R` free of it (`det_jtInc_decomp`), and `χ = s_P / ∂_{h_m} s_P`
(`chi_eq_schur_div_pderiv`).  For the expansion `ι` at the pole of `h_m` with `c = R / a`,
`ι(s_P) = a T`, so `ι(χ) = T` (`exists_pole_expansion`): `γ = 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix HahnSeries MvPolynomial

set_option maxHeartbeats 800000 in
/-- **The pole expansion of a profile with at least two rows.** -/
theorem exists_pole_expansion {m : ℕ} (P : Profile (m + 1)) :
    ∃ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p) ∧
      ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
        (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
  classical
  set top : ℕ+ := Prof.topLetter P with htop
  let r : Fin (m + 2) → ℤ := fun k => P.xi k.rev
  let c : Fin (m + 2) → ℤ := fun k => P.zeta k.rev
  have hr : StrictMono r := fun a b hab => P.xi_strictAnti (Fin.rev_lt_rev.mpr hab)
  have hc : StrictMono c := fun a b hab => P.zeta_strictAnti (Fin.rev_lt_rev.mpr hab)
  have hint : ∀ t : Fin (m + 1), c t.succ ≤ r t.castSucc := by
    intro t
    simp only [r, c, Fin.rev_succ, Fin.rev_castSucc]
    exact P.zeta_le_xi_succ t.rev
  have hspan : ((Prof.span P : ℕ) : ℤ) = P.xi 0 := by
    have := P.xi_pos 0
    unfold Prof.span
    omega
  have hℓ : ((top : ℕ+) : ℤ) = r (Fin.last (m + 1)) - c 0 := by
    simp only [r, c, Fin.rev_last, Fin.rev_zero, P.zeta_last, sub_zero, htop, Prof.topLetter,
      PNat.mk_coe]
    exact hspan
  have hdet0 : P.schur = (jtInc r c).det := by
    rw [schur_eq_det_jtMatrix]
    have : jtInc r c = (jtMatrix P.xi P.zeta).submatrix Fin.rev Fin.rev := by
      ext i j; rfl
    rw [this]
    exact (Matrix.det_submatrix_equiv_self Fin.revPerm (jtMatrix P.xi P.zeta)).symm
  obtain ⟨R, hR, hdecomp⟩ := det_jtInc_decomp r c hr hc top hℓ
  set s' := ((jtInc r c).submatrix (Fin.last (m + 1)).succAbove
    (0 : Fin (m + 2)).succAbove).det with hs'
  have hs'0 : s' ≠ 0 := jtInc_minor_det_ne_zero r c hr hc hint
  have hs'S : s' ∈ supported ℚ {k : ℕ+ | k ≠ top} := by
    refine det_mem_subalgebra _ _ fun a b => jtInc_entry_mem r c hr hc top hℓ _ _ ?_
    rintro ⟨h1, -⟩
    exact absurd h1 (Fin.succAbove_ne _ a)
  set a : Lambda := (-1) ^ (m + 1) * s' with ha
  have ha0 : a ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hs'0
  have hafree : top ∉ a.vars :=
    notMem_vars_of_mem_supported (Subalgebra.mul_mem _ (negOnePow_mem top _) hs'S)
  have hschur : P.schur = a * MvPolynomial.X top + R := by rw [hdet0, hdecomp]
  have hpd : pderiv top P.schur = a := by
    rw [hschur, map_add, Derivation.leibniz, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hafree,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hR]
    simp
  have hχ := chi_eq_schur_div_pderiv P top (by
    rw [Prof.span_cells]; simp [htop, Prof.topLetter, Prof.span])
  rw [hpd] at hχ
  -- the expansion
  set la : KK := toLexHom (letterHom a) with hla
  set lR : KK := toLexHom (letterHom R) with hlR
  have hla0 : la ≠ 0 := by
    intro h
    have h2 : letterHom a = 0 := toLexHom_injective (by rw [map_zero]; exact h)
    exact ha0 (letterHom_injective (by rw [map_zero]; exact h2))
  set cc : KK := lR / la with hcc
  obtain ⟨ι, hι⟩ := exists_expansion_hom (F := LambdaField) top cc
  refine ⟨cc, ι, hι, ?_⟩
  have hs : ι (algebraMap Lambda LambdaField P.schur) =
      HahnSeries.C la * HahnSeries.single (1 : ℤ) (1 : KK) := by
    rw [hι, hschur, map_add, map_mul, expandHom_X_self, expandHom_free top cc a hafree,
      expandHom_free top cc R hR, mul_sub, ← map_mul]
    have : la * cc = lR := by rw [hcc]; field_simp
    rw [this]
    ring
  have ha1 : ι (algebraMap Lambda LambdaField a) = HahnSeries.C la := by
    rw [hι, expandHom_free top cc a hafree]
  have h1 : ofPowerSeries ℤ KK (1 : PowerSeries KK) = 1 := map_one _
  rw [borderChi_eq_coeff, hχ, map_div₀, hs, ha1, h1, mul_one]
  have hCne : (HahnSeries.C la : LaurentSeries KK) ≠ 0 := by
    intro h0
    have := congrArg (fun f => f.coeff 0) h0
    simp at this
    exact hla0 this
  rw [div_eq_iff hCne]
  ring

/-- **The pole expansion of a one-row profile**: the head is the single pair `(0, w)`, `χ = h_w`,
`ι(h_w) = T`. -/
theorem exists_pole_expansion_zero (P : Profile 0) :
    ∃ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p) ∧
      ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
        (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
  obtain ⟨ι, hι⟩ := exists_expansion_hom (F := LambdaField) (Prof.topLetter P) (0 : KK)
  refine ⟨0, ι, hι, ?_⟩
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hzero : ∀ c i, Prof.properPaddedInverse P c i = 0 := by
    intro c i
    refine hL.row_eq_zero c ?_ i
    simp
  have hM : mulMat (Prof.span P) jtSeries (Fin.last (Prof.span P)) 0 =
      algebraMap Lambda LambdaField (MvPolynomial.X (Prof.topLetter P)) := by
    rw [mulMat_jtSeries_apply]
    have : (((Fin.last (Prof.span P) : Fin (Prof.span P + 1)) : ℕ) - ((0 : Fin (Prof.span P + 1)) : ℕ) : ℤ) =
        (((Prof.topLetter P : ℕ+) : ℕ) : ℤ) := by
      simp [Prof.topLetter]
    rw [this, hh_natCast, hPos_pnat]
  have hchi : borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
      (Fin.last (Prof.span P)) = mulMat (Prof.span P) jtSeries (Fin.last (Prof.span P)) 0 := by
    unfold borderChi
    simp [hzero, Matrix.mulVec, dotProduct]
  have h1 : ofPowerSeries ℤ KK (1 : PowerSeries KK) = 1 := map_one _
  rw [hchi, hM, hι, expandHom_X_self, h1, mul_one]
  simp

end SkewRestorationClock.Operators
