/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsGauge
import SkewRestorationBash.GlobalWholeQ

/-!
# Whole-product equivalence for connected diagrams of one span

For connected diagrams \(X, Y\) of the same span \(S\), equality of the skew Schur functions,
equality of the monic quotients \(\chi_X = s_X / \partial_{h_S} s_X\), and equality of the paired
cap products below degree \(S\) are equivalent, and the product equality extends through degree
\(S\) inclusive (`a25mixed:whole-product-equivalence`).
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod.Response Polynomial
open SkewRibbonRecognition.Comparison (dh cornerIdx cornerIdx_coe kappa_ne_zero schur_not_dvd_kappa)

/-- Equal monic quotients of two connected diagrams of one span give equal Schur functions, and
conversely. -/
theorem monic_whole_eq_iff_cellSchur_eq {X Y : Diagram} (hX : IsConnectedSkew X)
    (hY : IsConnectedSkew Y) (hS : span X = span Y) :
    profileMonicWhole (cellProfile X).2 = profileMonicWhole (cellProfile Y).2 ↔
      cellSchur X = cellSchur Y := by
  let P := (cellProfile X).2
  let Q := (cellProfile Y).2
  have hP : (((cornerIdx P : ℕ+) : ℕ) : ℤ) = P.xi 0 := cornerIdx_coe P
  have hPQ : P.xi 0 = Q.xi 0 := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hX, ← SkewRibbonPeriod.span_eq_xi_zero hY, hS]
  have hQ : (((cornerIdx P : ℕ+) : ℕ) : ℤ) = Q.xi 0 := hP.trans hPQ
  constructor
  · intro he
    rw [profile_monic_whole_eq_div P _ hP, profile_monic_whole_eq_div Q _ hQ] at he
    have hPd := profile_top_derivative_ne_zero P _ hP
    have hQd := profile_top_derivative_ne_zero Q _ hQ
    have hc : P.schur * MvPolynomial.pderiv (cornerIdx P) Q.schur = Q.schur * MvPolynomial.pderiv (cornerIdx P) P.schur := by
      apply IsFractionRing.injective Lambda LamK
      simp only [map_mul]
      exact (div_eq_div_iff hPd hQd).mp he
    have hdiv : P.schur ∣ Q.schur * dh (cornerIdx P) P.schur := ⟨_, hc.symm⟩
    have hPQ' : P.schur ∣ Q.schur :=
      ((barekatIrreducibility _ P).prime.dvd_or_dvd hdiv).resolve_right (schur_not_dvd_kappa P)
    have hcQ : Q.schur * MvPolynomial.pderiv (cornerIdx P) P.schur = P.schur * MvPolynomial.pderiv (cornerIdx P) Q.schur :=
      hc.symm
    have hNQ : cornerIdx P = cornerIdx Q := by
      apply PNat.eq
      have := cornerIdx_coe Q
      have h2 : (((cornerIdx P : ℕ+) : ℕ) : ℤ) = (((cornerIdx Q : ℕ+) : ℕ) : ℤ) := hQ.trans this.symm
      exact_mod_cast h2
    have hdivQ : Q.schur ∣ P.schur * dh (cornerIdx Q) Q.schur := by
      rw [← hNQ]
      exact ⟨_, hcQ.symm⟩
    have hQP' : Q.schur ∣ P.schur :=
      ((barekatIrreducibility _ Q).prime.dvd_or_dvd hdivQ).resolve_right (schur_not_dvd_kappa Q)
    apply SkewRibbonRecognition.cellSchur_eq_of_associated' hX.1 hY.1
    rw [cellSchur_of_isConnectedSkew hX, cellSchur_of_isConnectedSkew hY]
    exact (barekatIrreducibility _ P).associated_of_dvd (barekatIrreducibility _ Q) hPQ'
  · intro hs
    rw [cellSchur_of_isConnectedSkew hX, cellSchur_of_isConnectedSkew hY] at hs
    rw [profile_monic_whole_eq_div P _ hP, profile_monic_whole_eq_div Q _ hQ, hs]

/-- The paired cap product of the two complete coframes of a connected diagram. -/
noncomputable def wholeCapProduct (X : Diagram) : Polynomial LamK :=
  profileForwardCoframe (cellProfile X).2 * profileReflectedCoframe (cellProfile X).2

/-- Equal Schur functions of connected diagrams of one span give equal cap products below the
span. -/
theorem whole_cap_product_eq_of_cellSchur_eq {X Y : Diagram} (hX : IsConnectedSkew X)
    (hY : IsConnectedSkew Y) (hS : span X = span Y) (hs : cellSchur X = cellSchur Y) :
    ∀ k < span X, (wholeCapProduct X).coeff k = (wholeCapProduct Y).coeff k := by
  intro k hk
  have hpos : 0 < span X := by omega
  have hX0 := SkewRibbonPeriod.span_eq_xi_zero hX
  have hY0 := SkewRibbonPeriod.span_eq_xi_zero hY
  rw [cellSchur_of_isConnectedSkew hX, cellSchur_of_isConnectedSkew hY] at hs
  have hY0' : (span X : ℤ) = (cellProfile Y).2.xi 0 := by rw [hS]; exact hY0
  exact profile_paired_product_coeff_eq (cellProfile X).2 (cellProfile Y).2 ⟨span X, hpos⟩
    hX0 hY0' hs ⟨k, hk⟩

/-- The product equality of equal-Schur connected diagrams of one span extends through the span
inclusive. -/
theorem whole_cap_product_eq_inclusive {X Y : Diagram} (hX : IsConnectedSkew X)
    (hY : IsConnectedSkew Y) (hS : span X = span Y) (hs : cellSchur X = cellSchur Y) :
    ∀ k ≤ span X, (wholeCapProduct X).coeff k = (wholeCapProduct Y).coeff k := by
  have hpos : 0 < span X := by exact_mod_cast SkewGluing.span_pos hX
  rw [cellSchur_of_isConnectedSkew hX, cellSchur_of_isConnectedSkew hY] at hs
  exact profile_whole_product_inclusive (cellProfile X).2 (cellProfile Y).2 hpos
    (SkewRibbonPeriod.span_eq_xi_zero hX) (by rw [hS]; exact SkewRibbonPeriod.span_eq_xi_zero hY)
    hs

/-- The converse direction of the product equivalence: equal cap products below the span of two
connected diagrams of one span give equal Schur functions.  The paper proves it through the
gradient identity, vanishing of every derivative of \(\chi_X - \chi_Y\), and weighted homogeneity
of positive weight \(S\).  The two inputs not in the tree are the vanishing of
\(\partial_{h_m}\chi\) for \(m > S\) and the weight argument that a rational constant of positive
weight is zero. -/
def WholeProductConverse : Prop :=
  ∀ {X Y : Diagram}, IsConnectedSkew X → IsConnectedSkew Y → span X = span Y →
    (∀ k < span X, (wholeCapProduct X).coeff k = (wholeCapProduct Y).coeff k) →
      cellSchur X = cellSchur Y

/-- The three-way equivalence for connected diagrams of one span, with the inclusive extension,
conditional on the converse direction. -/
theorem whole_product_equivalence (hconv : WholeProductConverse) {X Y : Diagram}
    (hX : IsConnectedSkew X) (hY : IsConnectedSkew Y) (hS : span X = span Y) :
    (cellSchur X = cellSchur Y ↔
        profileMonicWhole (cellProfile X).2 = profileMonicWhole (cellProfile Y).2) ∧
      (cellSchur X = cellSchur Y ↔
        ∀ k < span X, (wholeCapProduct X).coeff k = (wholeCapProduct Y).coeff k) ∧
      (cellSchur X = cellSchur Y →
        ∀ k ≤ span X, (wholeCapProduct X).coeff k = (wholeCapProduct Y).coeff k) :=
  ⟨(monic_whole_eq_iff_cellSchur_eq hX hY hS).symm,
    ⟨whole_cap_product_eq_of_cellSchur_eq hX hY hS, hconv hX hY hS⟩,
    whole_cap_product_eq_inclusive hX hY hS⟩

end SkewRestorationBash
