/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/PoleForeign.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.ChiPole
import SkewRestorationClock.Ribbon.BoardPole

/-!
# The pole expansion of a profile and the other colors

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): at the pole of the monic `χ_C` an irreducible Schur function that is
not associate to `s_C` has a nonzero value ("by nonassociation").

`exists_pole_expansion_foreign` is `exists_pole_expansion` with the added conclusion that every
irreducible `p` not associate to `P.schur` has `(ι p).coeff 0 ≠ 0`
(`evalAt_ne_zero_of_irreducible`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix HahnSeries MvPolynomial

set_option maxHeartbeats 800000 in
/-- **The pole expansion of a profile with at least two rows, and the other colors.** -/
theorem exists_pole_expansion_foreign {m : ℕ} (P : Profile (m + 1)) :
    ∃ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p) ∧
      ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
        (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) ∧
      ∀ p : Lambda, Irreducible p → ¬ Associated P.schur p →
        (ι (algebraMap Lambda LambdaField p)).coeff 0 ≠ 0 := by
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
  refine ⟨cc, ι, hι, ?_, ?_⟩
  swap
  · intro p hp hna
    rw [hι]
    have hfree : ∀ q : Lambda, top ∉ q.vars → ∃ q' : MvPolynomial (Others top) ℚ,
        rename (Subtype.val : Others top → ℕ+) q' = q := fun q hq =>
      exists_rename_eq_of_vars_subset_range q (Subtype.val : Others top → ℕ+) Subtype.val_injective
        (by intro n hn; exact ⟨⟨n, fun h => hq (h ▸ hn)⟩, rfl⟩)
    obtain ⟨a', ha'⟩ := hfree a hafree
    obtain ⟨R', hR'⟩ := hfree R hR
    have ha'0 : a' ≠ 0 := by
      intro h; rw [h, map_zero] at ha'; exact ha0 ha'.symm
    have hform : rename (Subtype.val : Others top → ℕ+) a' * X top +
        rename (Subtype.val : Others top → ℕ+) R' = P.schur := by
      rw [ha', hR', hschur]
    have hc : othersHom top R' / othersHom top a' = cc := by
      rw [hcc, hla, hlR]
      simp only [othersHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [ha', hR']
    rw [coeff_expandHom_zero', ← hc]
    exact evalAt_ne_zero_of_irreducible top a' R' ha'0 (by rw [hform]; exact irreducible_schur _ P)
      p hp (by rw [hform]; exact hna)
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

/-- The one-row case: `s_P = h_w`, expansion point `0`. -/
theorem exists_pole_expansion_foreign_zero (P : Profile 0) :
    ∃ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p) ∧
      ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
        (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) ∧
      ∀ p : Lambda, Irreducible p → ¬ Associated P.schur p →
        (ι (algebraMap Lambda LambdaField p)).coeff 0 ≠ 0 := by
  obtain ⟨ι, hι⟩ := exists_expansion_hom (F := LambdaField) (Prof.topLetter P) (0 : KK)
  refine ⟨0, ι, hι, ?_, ?_⟩
  swap
  · intro p hp hna
    have h0 : P.zeta 0 = 0 := P.zeta_last
    have h1 : P.xi 0 = P.r 0 := by have := P.xi_sub_zeta 0; omega
    have hpos := P.r_pos 0
    have hsch : P.schur = MvPolynomial.X (Nat.toPNat (P.r 0) hpos) := by
      rw [schur_eq_det_jtMatrix, Matrix.det_fin_one]
      simp only [jtMatrix, Matrix.of_apply, h0, h1, sub_zero]
      exact hh_pnat (Nat.toPNat (P.r 0) hpos)
    have hr : Nat.toPNat (P.r 0) hpos = Prof.topLetter P := by
      apply PNat.eq
      show P.r 0 = Prof.span P
      simp only [Prof.span, h1, Int.toNat_natCast]
    rw [hr] at hsch
    rw [hι, coeff_expandHom_zero']
    have hform : MvPolynomial.rename (Subtype.val : Others (Prof.topLetter P) → ℕ+)
        (1 : MvPolynomial (Others (Prof.topLetter P)) ℚ) * MvPolynomial.X (Prof.topLetter P) +
        MvPolynomial.rename (Subtype.val : Others (Prof.topLetter P) → ℕ+)
          (0 : MvPolynomial (Others (Prof.topLetter P)) ℚ) = P.schur := by
      rw [hsch]; simp
    have hc0 : othersHom (Prof.topLetter P) (0 : MvPolynomial (Others (Prof.topLetter P)) ℚ) /
        othersHom (Prof.topLetter P) (1 : MvPolynomial (Others (Prof.topLetter P)) ℚ) = 0 := by
      simp
    have := evalAt_ne_zero_of_irreducible (Prof.topLetter P) 1 0 one_ne_zero
      (by rw [hform]; exact irreducible_schur _ P) p hp (by rw [hform]; exact hna)
    rwa [hc0] at this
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

/-- The pole expansion of a profile with any number of rows, and the other colors. -/
theorem exists_pole_expansion_foreign_any {n : ℕ} (P : Profile n) :
    ∃ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p) ∧
      ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
        (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) ∧
      ∀ p : Lambda, Irreducible p → ¬ Associated P.schur p →
        (ι (algebraMap Lambda LambdaField p)).coeff 0 ≠ 0 := by
  cases n with
  | zero => exact exists_pole_expansion_foreign_zero P
  | succ n => exact exists_pole_expansion_foreign P

end SkewRestorationClock.Operators
