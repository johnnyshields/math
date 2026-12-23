-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/PortLocalize.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/PortLocalize.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/PortLocalize.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RibbonSeam
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# Port localization of the weighted seam identity

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "Fix any connected span-`u` component prime
`f = c_f h_u + d_f`.  Localize `c_f ≠ 0` and set `f = ε` ... A port of class `f` is `c_f / ε`;
other ports are regular units in `ε`.  In the entire identity `eq:weighted-seam-ribbon`, put
`x_j = (ε / c_f) y_j` for all `j`, multiply by `c_f / ε`, and take the constant coefficient.
Exactly the cut sets contained in the class-`f` positions survive."

The weighted seam identity is taken in the polynomial ring of the ports `x_j` over a domain `K`
holding the port ratios.

* `seam_indicator_eq`: if the two port families agree as polynomials in the `x_j`, the class-`f`
  ports satisfy `ε q_i = 1` for one `ε` of a subring `O`, the other ports lie in `O`, and `O` maps to
  a ring of characteristic zero killing `ε`, then the two indicator seam polynomials with integer
  coefficients are equal: the class-`f` cut sets give one canonical polynomial on both sides.
* `localization_quotient`: for a prime `f` of a `ℚ`-algebra domain and an element `s` that `f`
  does not divide, the quotient of the localization at `s` by `f` is a nontrivial `ℚ`-algebra, hence
  of characteristic zero, and `f` maps to `0` in it.  This is the ring the paper's "constant
  coefficient" is read in.

Sorry-free.
-/

namespace SkewRibbonPeriod

open MvPolynomial

section Indicator

variable {O K R : Type*} [CommRing O] [CommRing K] [IsDomain K] [Algebra O K] [CommRing R]
  [CharZero R]

/-- The indicator port family of a set of positions. -/
def indic {A : Type*} [CommRing A] (S : Finset ℕ) (i : ℕ) : A := if i ∈ S then 1 else 0

omit [IsDomain K] [CharZero R] in
/-- One side: `seamSum x q` at `x ↦ ε x` is `ε` times the image of an `O`-polynomial reducing to
the indicator seam sum. -/
theorem seam_side_reduce (π : O →+* R) (ε : O)
    (hπ : π ε = 0) (q : ℕ → K) (S : Finset ℕ)
    (hS : ∀ i ∈ S, algebraMap O K ε * q i = 1) (qO : ℕ → O)
    (hO : ∀ i ∉ S, q i = algebraMap O K (qO i)) (L : ℕ) :
    ∃ w : MvPolynomial ℕ O,
      aeval (fun j => C (algebraMap O K ε) * X j)
          (seamSum (fun j => (X j : MvPolynomial ℕ K)) (fun i => C (q i)) 0 L) =
        C (algebraMap O K ε) * map (algebraMap O K) w ∧
      map π w = seamSum (fun j => (X j : MvPolynomial ℕ R)) (indic S) 0 L := by
  set w : MvPolynomial ℕ O := seamSum (fun j => (X j : MvPolynomial ℕ O))
    (fun i => if i ∈ S then 1 else C (ε * qO i)) 0 L
  refine ⟨w, ?_, ?_⟩
  · have h1 := map_seamSum (aeval (R := K) fun j => C (algebraMap O K ε) * (X j :
      MvPolynomial ℕ K)).toRingHom (fun j => X j) (fun i => C (q i)) 0 L
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    rw [h1]
    have hx : ((aeval fun j => C (algebraMap O K ε) * (X j : MvPolynomial ℕ K)) ∘
        fun j => (X j : MvPolynomial ℕ K)) = fun j => C (algebraMap O K ε) * X j := by
      funext j; simp
    have hq : ((aeval fun j => C (algebraMap O K ε) * (X j : MvPolynomial ℕ K)) ∘
        fun i => C (q i)) = fun i => C (q i) := by
      funext i; simp
    rw [hx, hq]
    have h2 := seamSum_scale_ports (fun j => (X j : MvPolynomial ℕ K)) (fun i => C (q i))
      (C (algebraMap O K ε)) S (fun i hi => by rw [← map_mul, hS i hi, map_one]) L 0
    rw [zero_add] at h2
    rw [h2]
    congr 1
    have h3 := map_seamSum (map (algebraMap O K) : MvPolynomial ℕ O →+* MvPolynomial ℕ K)
      (fun j => (X j : MvPolynomial ℕ O)) (fun i => if i ∈ S then 1 else C (ε * qO i)) 0 L
    rw [h3]
    congr 1
    · funext j; simp
    · funext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, hO i hi]
  · rw [map_seamSum (map π : MvPolynomial ℕ O →+* MvPolynomial ℕ R)]
    congr 1
    · funext j; simp
    · funext i
      by_cases hi : i ∈ S
      · simp [hi, indic]
      · simp [hi, hπ, indic]

/-- **The class specialization of the weighted seam identity.**  Equal seam polynomials in the
ports `x_j`, with class-`f` ports inverse to `ε` and the others integral over `O`, give equal
indicator seam polynomials over `ℤ`. -/
theorem seam_indicator_eq (hinj : Function.Injective (algebraMap O K)) (π : O →+* R) (ε : O)
    (hε : ε ≠ 0) (hπ : π ε = 0) (q q' : ℕ → K) (S S' : Finset ℕ)
    (hS : ∀ i ∈ S, algebraMap O K ε * q i = 1) (hS' : ∀ i ∈ S', algebraMap O K ε * q' i = 1)
    (qO qO' : ℕ → O) (hO : ∀ i ∉ S, q i = algebraMap O K (qO i))
    (hO' : ∀ i ∉ S', q' i = algebraMap O K (qO' i)) (L : ℕ)
    (heq : seamSum (fun j => (X j : MvPolynomial ℕ K)) (fun i => C (q i)) 0 L =
      seamSum (fun j => (X j : MvPolynomial ℕ K)) (fun i => C (q' i)) 0 L) :
    seamSum (fun j => (X j : MvPolynomial ℕ ℤ)) (indic S) 0 L =
      seamSum (fun j => (X j : MvPolynomial ℕ ℤ)) (indic S') 0 L := by
  obtain ⟨w, hw, hπw⟩ := seam_side_reduce π ε hπ q S hS qO hO L
  obtain ⟨w', hw', hπw'⟩ := seam_side_reduce π ε hπ q' S' hS' qO' hO' L
  have hε' : (C (algebraMap O K ε) : MvPolynomial ℕ K) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact fun h => hε (hinj (by rw [h, map_zero]))
  have e := congrArg (aeval fun j => C (algebraMap O K ε) * (X j : MvPolynomial ℕ K)) heq
  rw [hw, hw'] at e
  have hww : w = w' := map_injective _ hinj (mul_left_cancel₀ hε' e)
  have hR : Function.Injective (map (Int.castRingHom R) : MvPolynomial ℕ ℤ → MvPolynomial ℕ R) :=
    map_injective _ (Int.cast_injective)
  apply hR
  have key : ∀ T : Finset ℕ, map (Int.castRingHom R)
      (seamSum (fun j => (X j : MvPolynomial ℕ ℤ)) (indic T) 0 L) =
      seamSum (fun j => (X j : MvPolynomial ℕ R)) (indic T) 0 L := by
    intro T
    rw [map_seamSum (map (Int.castRingHom R) : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ R)]
    congr 1
    · funext j; simp
    · funext i; by_cases hi : i ∈ T <;> simp [hi, indic]
  rw [key, key, ← hπw, ← hπw', hww]

end Indicator

section Quotient

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **The ring of the constant coefficient.**  For a prime `f` and an element `s` it does not
divide, `f` is killed in the quotient of the localization at `s` by `f`, which is a nontrivial
`ℚ`-algebra and so has characteristic zero. -/
theorem localization_quotient {f s : A} (hf : Prime f) (hs : ¬ f ∣ s) :
    let O := Localization.Away s
    let I : Ideal O := Ideal.span {algebraMap A O f}
    Nontrivial (O ⧸ I) ∧ CharZero (O ⧸ I) ∧
      Ideal.Quotient.mk I (algebraMap A O f) = 0 := by
  intro O I
  have hP : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hdisj : Disjoint ((Submonoid.powers s : Submonoid A) : Set A) (Ideal.span {f} : Set A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hs (hf.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hk))
  have hmap : Ideal.map (algebraMap A O) (Ideal.span {f}) = I := by
    rw [Ideal.map_span, Set.image_singleton]
  have hIP : I.IsPrime := by
    rw [← hmap]
    exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) O _ hP hdisj
  have hnt : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIP.ne_top
  refine ⟨hnt, ?_, ?_⟩
  · exact charZero_of_injective_algebraMap (algebraMap ℚ (O ⧸ I)).injective
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

end Quotient

end SkewRibbonPeriod
