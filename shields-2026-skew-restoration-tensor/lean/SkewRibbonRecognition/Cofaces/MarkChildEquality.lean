-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MarkChildEquality.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MarkChildEquality.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MarkChildEquality.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChildEquality

/-!
# Equal connected children through mark factors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, `ph:CF0`), the mixed clearing: "the same prime
argument gives the whole child equality and `N_W Π_G(k) = D_W Π_Q(a)`".

At an active mixed pair the constant is `ξ N_W / D_W`, a quotient of mark Schur functions rather
than a rational number.  After clearing, a mixed coface comparison is the identity
`s_S s_B s_N = c s_T s_A s_{N'}` in `Λ`, with `S`, `T` the connected children, `A`, `B` their
complete proper denominators and `N`, `N'` the two mark factors.  If the extra factors on each
side have components of smaller span than the connected child on the other side, then
`s_S = s_T`, `s_B s_N = s_A s_{N'}` (the complete product equality, with multiplicity) and `c = 1`
(`child_equality_marked`).  The constant is a sign because a product of skew Schur functions is
primitive over `ℤ` (`integral_mul_primitive`), and it is `+1` by positive specialization.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing MvPolynomial

/-- A product of two integral skew Schur functions is primitive. -/
theorem integral_mul_primitive (D E : Diagram) (hD : CornerGluing.IsSkew D)
    (hE : CornerGluing.IsSkew E) (a : ℤ)
    (ha : ∀ m, a ∣ (CornerGluing.integralCellSchur D hD *
      CornerGluing.integralCellSchur E hE).coeff m) : IsUnit a := by
  by_contra hu
  have habs : a.natAbs ≠ 1 := by simpa only [Int.isUnit_iff_natAbs_eq] using hu
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd habs
  have : Fact p.Prime := ⟨hp⟩
  have hzero : map (Int.castRingHom (ZMod p))
      (CornerGluing.integralCellSchur D hD * CornerGluing.integralCellSchur E hE) = 0 := by
    ext m
    rw [coeff_map]
    change (((CornerGluing.integralCellSchur D hD *
      CornerGluing.integralCellSchur E hE).coeff m : ℤ) : ZMod p) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ((Int.natCast_dvd.mpr hpa).trans (ha m))
  rw [map_mul] at hzero
  exact mul_ne_zero (CornerGluing.map_integralCellSchur_ne_zero D hD)
    (CornerGluing.map_integralCellSchur_ne_zero E hE) hzero

/-- **Products of skew Schur functions proportional over `ℚ` are equal.** -/
theorem cellSchur_mul_eq_of_scaling {A N B N' : Diagram} (hA : IsSkew A) (hN : IsSkew N)
    (hB : IsSkew B) (hN' : IsSkew N') {c : ℚ}
    (h : cellSchur B * cellSchur N = MvPolynomial.C c * (cellSchur A * cellSchur N')) :
    c = 1 := by
  rw [cellSchur_eq_corner_skew hA hA, cellSchur_eq_corner_skew hN hN,
    cellSchur_eq_corner_skew hB hB, cellSchur_eq_corner_skew hN' hN'] at h
  have hi : map (Int.castRingHom ℚ) (CornerGluing.integralCellSchur A hA *
      CornerGluing.integralCellSchur N' hN') * MvPolynomial.C c =
      map (Int.castRingHom ℚ) (CornerGluing.integralCellSchur B hB *
        CornerGluing.integralCellSchur N hN) := by
    rw [map_mul, map_mul, CornerGluing.map_integralCellSchur A hA,
      CornerGluing.map_integralCellSchur N' hN', CornerGluing.map_integralCellSchur B hB,
      CornerGluing.map_integralCellSchur N hN, h]
    ring
  rcases CornerGluing.sign_of_primitive_scaling (integral_mul_primitive A N' hA hN')
    (integral_mul_primitive B N hB hN) hi with hc | hc
  · exact hc
  · exfalso
    rw [hc, MvPolynomial.C_neg, MvPolynomial.C_1, neg_one_mul] at h
    exact CornerGluing.PositiveAtOnes.ne_neg
      ((CornerGluing.positiveAtOnes_cellSchur hB).mul (CornerGluing.positiveAtOnes_cellSchur hN))
      ((CornerGluing.positiveAtOnes_cellSchur hA).mul (CornerGluing.positiveAtOnes_cellSchur hN'))
      h

/-- A connected function dividing a product of two skew functions whose components all have smaller
span is impossible. -/
theorem not_dvd_mul_of_span_lt {S A N : Diagram} (hS : IsConnectedSkew S) (hA : IsSkew A)
    (hN : IsSkew N) (hAs : ∀ C ∈ edgeComponents A, span C < span S)
    (hNs : ∀ C ∈ edgeComponents N, span C < span S) :
    ¬ cellSchur S ∣ cellSchur A * cellSchur N := fun hd =>
  ((irreducible_cellSchur hS).prime.dvd_or_dvd hd).elim (not_dvd_of_span_lt hS hA hAs)
    (not_dvd_of_span_lt hS hN hNs)

/-- **`ph:CF0`, equal connected children through mark factors.**  If
`s_S s_B s_N = c s_T s_A s_{N'}` with `S`, `T` connected, `c ∈ ℚ`, every component of `A` and of
`N'` of smaller span than `S`, and every component of `B` and of `N` of smaller span than `T`, then
`s_S = s_T`, `s_B s_N = s_A s_{N'}`, and `c = 1`. -/
theorem child_equality_marked {S T A B N N' : Diagram} (hS : IsConnectedSkew S)
    (hT : IsConnectedSkew T) (hA : IsSkew A) (hB : IsSkew B) (hN : IsSkew N) (hN' : IsSkew N')
    (hAs : ∀ C ∈ edgeComponents A, span C < span S)
    (hN's : ∀ C ∈ edgeComponents N', span C < span S)
    (hBs : ∀ C ∈ edgeComponents B, span C < span T)
    (hNs : ∀ C ∈ edgeComponents N, span C < span T) {c : ℚ}
    (h : cellSchur S * (cellSchur B * cellSchur N) =
      MvPolynomial.C c * cellSchur T * (cellSchur A * cellSchur N')) :
    cellSchur S = cellSchur T ∧ cellSchur B * cellSchur N = cellSchur A * cellSchur N' ∧
      c = 1 := by
  have hS0 := Plan.MarkFacts.cellSchur_ne_zero hS.1
  have hB0 := Plan.MarkFacts.cellSchur_ne_zero hB
  have hN0 := Plan.MarkFacts.cellSchur_ne_zero hN
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.C_0, zero_mul, zero_mul] at h
    exact mul_ne_zero hS0 (mul_ne_zero hB0 hN0) h
  have hCunit : IsUnit (MvPolynomial.C c : Lambda) := (Ne.isUnit hc0).map MvPolynomial.C
  have hST : cellSchur S = cellSchur T := by
    rcases le_total (span T) (span S) with hle | hle
    · have hp : Prime (cellSchur S) := (irreducible_cellSchur hS).prime
      have hd : cellSchur S ∣ MvPolynomial.C c * cellSchur T * (cellSchur A * cellSchur N') :=
        ⟨_, h.symm⟩
      have hd' : cellSchur S ∣ cellSchur T := by
        rcases hp.dvd_or_dvd hd with h1 | h1
        · rcases hp.dvd_or_dvd h1 with h2 | h2
          · exact absurd (isUnit_of_dvd_unit h2 hCunit) hp.not_isUnit
          · exact h2
        · exact absurd h1 (not_dvd_mul_of_span_lt hS hA hN' hAs hN's)
      exact cellSchur_eq_of_associated' hS.1 hT.1
        ((irreducible_cellSchur hS).associated_of_dvd (irreducible_cellSchur hT) hd')
    · have hp : Prime (cellSchur T) := (irreducible_cellSchur hT).prime
      have hd : cellSchur T ∣ cellSchur S * (cellSchur B * cellSchur N) :=
        ⟨MvPolynomial.C c * (cellSchur A * cellSchur N'), by rw [h]; ring⟩
      have hd' : cellSchur T ∣ cellSchur S := by
        rcases hp.dvd_or_dvd hd with h1 | h1
        · exact h1
        · exact absurd h1 (not_dvd_mul_of_span_lt hT hB hN hBs hNs)
      exact (cellSchur_eq_of_associated' hT.1 hS.1
        ((irreducible_cellSchur hT).associated_of_dvd (irreducible_cellSchur hS) hd')).symm
  have hprod : cellSchur B * cellSchur N =
      MvPolynomial.C c * (cellSchur A * cellSchur N') := by
    rw [← hST] at h
    exact mul_left_cancel₀ hS0 (h.trans (by ring))
  have hc := cellSchur_mul_eq_of_scaling hA hN hB hN' hprod
  refine ⟨hST, ?_, hc⟩
  rw [hprod, hc, MvPolynomial.C_1, one_mul]

end SkewRibbonRecognition
