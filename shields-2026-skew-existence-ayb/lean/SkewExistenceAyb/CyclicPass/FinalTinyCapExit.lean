/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalTinyMixed
import SkewExistenceAyb.Coefficient.PortTemplate
import SkewExistenceAyb.Induction.Heights
import SkewExistenceAyb.LagMarker.WitnessFar

/-!
# The actual smaller coequal cap

A nonzero endpoint gives an ordinary first lag of the cap pair.  The smaller-span oriented
promise is only for nonrotation pairs; a pair of a diagram with its own turn remains a
separate, genuinely possible branch.
-/

namespace SkewExistenceAyb.CyclicPass

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Induction SkewExistenceAyb.Grids
  SkewExistenceAyb.Shifted
open PowerSeries (coeff X)

/-- A first input lag and the first quotient coefficient are the same genuine difference. -/
theorem final_cap_quotient_of_input_lag {P Z : Diagram} (hP : IsConnectedSkew P)
    (hZ : IsConnectedSkew Z) {n : ℕ} (hn : 0 < n)
    (low : ∀ i < n, uA hP i = uA hZ i) :
    (∀ i, 0 < i → i < n → coeff i (uS hZ * (uS hP)⁻¹) = 0) ∧
      coeff n (uS hZ * (uS hP)⁻¹) = uA hZ n - uA hP n := by
  let Δ : PowerSeries HField := uS hZ - uS hP
  have dv : X ^ n ∣ Δ := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    simp only [Δ, map_sub, uS, PowerSeries.coeff_mk, low i hi, sub_self]
  let R : PowerSeries HField := uS hZ * (uS hP)⁻¹
  have rel : R - 1 = Δ * (uS hP)⁻¹ := by
    dsimp [R, Δ]
    rw [sub_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS hP)]
  have dR : X ^ n ∣ R - 1 := by rw [rel]; exact dv.mul_right _
  have early : ∀ i, 0 < i → i < n → coeff i R = 0 := by
    intro i hi hin
    have e := PowerSeries.X_pow_dvd_iff.mp dR i hin
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero] at e
    exact e
  obtain ⟨q, hq⟩ := dv
  have cΔ : coeff n Δ = PowerSeries.constantCoeff q := by
    rw [hq]
    have e := PowerSeries.coeff_X_pow_mul q n 0
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using e
  have cR : coeff n (R - 1) = PowerSeries.constantCoeff q := by
    rw [rel, hq, mul_assoc]
    have e := PowerSeries.coeff_X_pow_mul (q * (uS hP)⁻¹) n 0
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_uS_one] using e
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero] at cR
  have eq : coeff n R = uA hZ n - uA hP n := by
    rw [← cΔ] at cR
    simpa [Δ, uS] using cR
  exact ⟨early, eq⟩

/-- Quotient-first data determine the ordinary input lag, including nonliteralness. -/
theorem final_cap_input_lag_of_quotient {P Z : Diagram} {d n : ℕ}
    (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z)
    (sP : span P = d) (sZ : span Z = d) (hn : 0 < n) (hnd : n < d)
    (early : ∀ j, 0 < j → j < n → coeff j (uS hZ * (uS hP)⁻¹) = 0)
    (top : coeff n (uS hZ * (uS hP)⁻¹) ≠ 0) :
    IsLag hP hZ n ∧ ¬ IsTranslate P Z ∧
      uA hZ n - uA hP n = coeff n (uS hZ * (uS hP)⁻¹) := by
  let R : PowerSeries HField := uS hZ * (uS hP)⁻¹
  have R0 : PowerSeries.constantCoeff R = 1 := by
    dsimp [R]
    rw [map_mul, PowerSeries.constantCoeff_inv, constantCoeff_uS_one,
      constantCoeff_uS_one, inv_one, mul_one]
  have dv : X ^ n ∣ R - 1 := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub, PowerSeries.coeff_one]
    by_cases i0 : i = 0
    · subst i
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, R0]
      simp
    · rw [early i (by omega) hi]
      simp [i0]
  have prod : uS hZ - uS hP = (R - 1) * uS hP := by
    dsimp [R]
    rw [sub_mul, one_mul, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hP), mul_one]
  have low : ∀ i < n, uA hP i = uA hZ i := by
    intro i hi
    have z := PowerSeries.X_pow_dvd_iff.mp (dv.mul_right (uS hP)) i hi
    rw [← prod, map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_eq_zero] at z
    exact z.symm
  have eq := (final_cap_quotient_of_input_lag hP hZ hn low).2
  have ne : uA hZ n ≠ uA hP n := fun e => top (by rw [eq, e, sub_self])
  have nt : ¬ IsTranslate P Z := fun ht => ne ((congrFun
    (uA_congr hP hZ (sP.trans sZ.symm) fun i hi => words_of_isTranslate hP ht hi) n).symm)
  exact ⟨⟨by rw [sP]; exact hnd, fun i hi => (low i hi).symm, ne⟩, nt, eq.symm⟩

/-- A first cap lag forces agreement of the actual rotated prefix and hence of the true
opposite end masks.  It does not say that one cap equals the other's turn. -/
theorem final_cap_rotated_end_agreement {P Z : Diagram} {d n : ℕ}
    (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z)
    (sP : span P = d) (sZ : span Z = d) (coeq : cellSchur P = cellSchur Z)
    (lag : IsLag hP hZ n) :
    (∀ i < n, wordX (rotate Z) i = wordX (rotate P) i ∧
      wordY (rotate Z) i = wordY (rotate P) i) ∧
    (∀ i < n, wordY Z (d - i) = wordY P (d - i) ∧
      wordX Z (d - i) = wordX P (d - i)) := by
  have rt := lag.rotate hP hZ coeq
  have hs : span (rotate P) = span (rotate Z) := by rw [span_rotate, span_rotate, sP, sZ]
  have masks : ∀ i < n, wordX (rotate Z) i = wordX (rotate P) i ∧
      wordY (rotate Z) i = wordY (rotate P) i := by
    intro i hi
    exact word_eq_of_lt_lag (isConnectedSkew_rotate hP) (isConnectedSkew_rotate hZ) hs rt hi
  refine ⟨masks, ?_⟩
  intro i hi
  have v := masks i hi
  rw [wordX_rotate hZ (by rw [sZ]; have := lag.lt_span; omega),
    wordX_rotate hP (by rw [sP]; have := lag.lt_span; omega),
    wordY_rotate hZ (by rw [sZ]; have := lag.lt_span; omega),
    wordY_rotate hP (by rw [sP]; have := lag.lt_span; omega), sP, sZ] at v
  exact v

/-- The coefficient at the cap lag is the primitive genuine input discrepancy, not merely
a formal coefficient with no connection to the words. -/
theorem final_cap_first_is_gauss_unit {P Z : Diagram} {d n : ℕ}
    (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z)
    (sP : span P = d) (sZ : span Z = d) (hn : 0 < n) (hnd : n < d)
    (early : ∀ j, 0 < j → j < n → coeff j (uS hZ * (uS hP)⁻¹) = 0)
    (top : coeff n (uS hZ * (uS hP)⁻¹) ≠ 0) :
    GaussUnit (coeff n (uS hZ * (uS hP)⁻¹)) := by
  obtain ⟨lag, _, eq⟩ := final_cap_input_lag_of_quotient hP hZ sP sZ hn hnd early top
  rw [← eq]
  exact gaussUnit_first_difference hP hZ (sP.trans sZ.symm)
    (fun i hi => (lag.agree i hi).symm) (fun e => lag.differ e.symm)

/-- The precise smaller-span promise: a nonrotation cap pair gets the oriented template;
a cap that is a translate of the first cap's turn is an explicit separate alternative. -/
theorem final_cap_smaller_promise {P Z : Diagram} {d n N : ℕ}
    (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z)
    (sP : span P = d) (sZ : span Z = d) (coeq : cellSchur P = cellSchur Z)
    (hn : 0 < n) (hnd : n < d) (dN : d < N)
    (early : ∀ j, 0 < j → j < n → coeff j (uS hZ * (uS hP)⁻¹) = 0)
    (top : coeff n (uS hZ * (uS hP)⁻¹) ≠ 0)
    (oriented : OrientedBelow N) :
    IsTranslate (rotate P) Z ∨
      ∃ (T : Diagram) (hT : IsConnectedSkew T) (f : ℕ),
        (T = Z ∨ T = rotate Z) ∧ 2 ≤ f ∧ f ≤ d / 2 ∧
          CommonTemplate f P T ∧ LagLt hP (isConnectedSkew_rotate hT) f := by
  obtain ⟨_, nsame, _⟩ := final_cap_input_lag_of_quotient hP hZ sP sZ hn hnd early top
  by_cases turn : IsTranslate (rotate P) Z
  · exact Or.inl turn
  · have pair : IsNonrotationPair P Z := ⟨hP, hZ, coeq, nsame, turn⟩
    obtain ⟨T, hT, f, choice, f2, fspan, template, lag⟩ :=
      oriented d dN P Z pair sP
    exact Or.inr ⟨T, hT, f, choice, f2, by simpa [sP] using fspan, template, lag⟩

/-- A direct common template forces its pitch to divide the genuine first cap lag, by the
port-quotient theorem and its explicitly named companion-paper inputs. -/
theorem final_cap_direct_pitch_divides {P Z : Diagram} {d n f : ℕ}
    (pitch : PitchStatement) (fixed : FixedInnerMarkStatement)
    (faithful : FaithfulCompositionStatement)
    (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z)
    (sP : span P = d) (coeq : cellSchur P = cellSchur Z)
    (hnd : n < d) (f2 : 2 ≤ f) (fbound : f ≤ d / 2) (template : CommonTemplate f P Z)
    (top : coeff n (uS hZ * (uS hP)⁻¹) ≠ 0) : f ∣ n := by
  obtain ⟨_, _, _, _, _, _, _, _, S, _, rel, _⟩ :=
    port_quotient_of_commonTemplate pitch fixed faithful hP hZ coeq f2 (by simpa [sP] using fbound)
      template
  by_contra nd
  apply top
  have eq := rel n (by rw [sP]; omega)
  change coeff n (uS hZ * (uS hP)⁻¹) = coeff n (PowerSeries.expand f (by omega) S) at eq
  rw [eq, PowerSeries.coeff_expand_of_not_dvd f (by omega) S nd]

/-- The cap induction gives three geometrically distinct alternatives.  In the direct
reading the pitch divides the actual first lag; in the turned reading the actual direct lag
is strictly smaller than the pitch.  The half-turn case remains outside the nonrotation
induction premise. -/
theorem final_cap_oriented_contact {P Z : Diagram} {d n N : ℕ}
    (pitch : PitchStatement) (fixed : FixedInnerMarkStatement)
    (faithful : FaithfulCompositionStatement)
    (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z)
    (sP : span P = d) (sZ : span Z = d) (coeq : cellSchur P = cellSchur Z)
    (hn : 0 < n) (hnd : n < d) (dN : d < N)
    (early : ∀ j, 0 < j → j < n → coeff j (uS hZ * (uS hP)⁻¹) = 0)
    (top : coeff n (uS hZ * (uS hP)⁻¹) ≠ 0)
    (oriented : OrientedBelow N) :
    IsTranslate (rotate P) Z ∨
      (∃ f, 2 ≤ f ∧ f ≤ d / 2 ∧ f ∣ n ∧ CommonTemplate f P Z ∧
        LagLt hP (isConnectedSkew_rotate hZ) f) ∨
      (∃ f, 2 ≤ f ∧ f ≤ d / 2 ∧ n < f ∧ CommonTemplate f P (rotate Z) ∧
        LagLt hP hZ f) := by
  obtain ⟨lag, _, _⟩ := final_cap_input_lag_of_quotient hP hZ sP sZ hn hnd early top
  rcases final_cap_smaller_promise hP hZ sP sZ coeq hn hnd dN early top oriented with turn | data
  · exact Or.inl turn
  obtain ⟨T, hT, f, choice, f2, fbound, template, other⟩ := data
  rcases choice with same | turned
  · subst T
    have div := final_cap_direct_pitch_divides pitch fixed faithful hP hZ sP coeq hnd f2 fbound
      template top
    exact Or.inr (Or.inl ⟨f, f2, fbound, div, template, other⟩)
  · subst T
    have double : uA (isConnectedSkew_rotate hT) = uA hZ :=
      SkewExistenceAyb.Induction.uA_congr _ _ SkewGluing.rotate_rotate
    unfold LagLt at other
    rw [double] at other
    have fn : n < f := by
      obtain ⟨i, ifit, ine⟩ := other
      by_contra h
      exact ine (lag.agree i (by omega))
    exact Or.inr (Or.inr ⟨f, f2, fbound, fn, template, other⟩)

/-- The exact cap-level exit required to force the coefficient to vanish: exclude the
half-turn case, every direct template of pitch dividing `n`, and every turned template at
pitch above `n`.  These exclusions are hypotheses, not consequences of coequality. -/
theorem final_cap_zero_of_contact_exclusions {P Z : Diagram} {d n N : ℕ}
    (pitch : PitchStatement) (fixed : FixedInnerMarkStatement)
    (faithful : FaithfulCompositionStatement) (oriented : OrientedBelow N)
    (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z)
    (sP : span P = d) (sZ : span Z = d) (coeq : cellSchur P = cellSchur Z)
    (hn : 0 < n) (hnd : n < d) (dN : d < N)
    (early : ∀ j, 0 < j → j < n → coeff j (uS hZ * (uS hP)⁻¹) = 0)
    (noTurn : ¬ IsTranslate (rotate P) Z)
    (noDirect : ∀ f, 2 ≤ f → f ≤ d / 2 → f ∣ n → ¬ CommonTemplate f P Z)
    (noTurned : ∀ f, 2 ≤ f → f ≤ d / 2 → n < f → ¬ CommonTemplate f P (rotate Z)) :
    coeff n (uS hZ * (uS hP)⁻¹) = 0 := by
  by_contra top
  rcases final_cap_oriented_contact pitch fixed faithful hP hZ sP sZ coeq hn hnd dN early top
      oriented with turn | ⟨f, hf, hfd, div, templ, _⟩ | ⟨f, hf, hfd, nlt, templ, _⟩
  · exact noTurn turn
  · exact noDirect f hf hfd div templ
  · exact noTurned f hf hfd nlt templ

/-- A nonzero physical tiny endpoint passes to the smaller-span alternatives with its exact
pivot-times-coefficient contact.  The cap data are produced by the actual lag marker, and
the induction hypothesis is applied only when they are a nonrotation pair. -/
theorem final_tiny_endpoint_oriented_contact {F G : Diagram} {N p n d : ℕ}
    (pitch : PitchStatement) (fixed : FixedInnerMarkStatement)
    (faithful : FaithfulCompositionStatement) (oriented : OrientedBelow N)
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (hdp : d ∣ p) (hd : 0 < d) (h2 : 2 * d ≤ p) (wide : 4 * p ≤ N)
    (hn : 0 < n) (hnd : n < d)
    (low : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ n + 1 → coeff t φ = 0)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (periodD : listPeriod (W 0) = d)
    (active : carrierList (substXY φ (ent h.xM)) N n (N - d) ≠ 0) :
    ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
      span P = d ∧ span Z = d ∧ cellSchur P = cellSchur Z ∧
      (∀ j, 0 < j → j < n → coeff j (uS hZ * (uS hP)⁻¹) = 0) ∧
      coeff n (uS hZ * (uS hP)⁻¹) ≠ 0 ∧ 2 * n < d ∧
      carrierList (substXY φ (ent h.xM)) N n (N - d) =
        ent h.xM d (N - d) * coeff n (uS hZ * (uS hP)⁻¹) ∧
      GaussUnit (coeff n (uS hZ * (uS hP)⁻¹)) ∧
      (∀ i < n, wordY Z (d - i) = wordY P (d - i) ∧
        wordX Z (d - i) = wordX P (d - i)) ∧
      (IsTranslate (rotate P) Z ∨
        (∃ f, 2 ≤ f ∧ f ≤ d / 2 ∧ f ∣ n ∧ CommonTemplate f P Z ∧
          LagLt hP (isConnectedSkew_rotate hZ) f) ∨
        (∃ f, 2 ≤ f ∧ f ≤ d / 2 ∧ n < f ∧ CommonTemplate f P (rotate Z) ∧
          LagLt hP hZ f)) := by
  obtain ⟨P, Z, hP, hZ, sP, sZ, coeq, early, _, value⟩ :=
    final_tiny_cap_endpoint h pN hdp hd h2 wide hn hnd low ne h0 h1 flat strict minimum periodD
  have top : coeff n (uS hZ * (uS hP)⁻¹) ≠ 0 := by
    intro z
    apply active
    rw [value, z, mul_zero]
  obtain ⟨lag, _, _⟩ := final_cap_input_lag_of_quotient hP hZ sP sZ hn hnd early top
  have masks := (final_cap_rotated_end_agreement hP hZ sP sZ coeq lag).2
  have half := final_tiny_coequal_first_half hP hZ sP sZ coeq hn early top
  have unit := final_cap_first_is_gauss_unit hP hZ sP sZ hn hnd early top
  have geometry := final_cap_oriented_contact pitch fixed faithful hP hZ sP sZ coeq hn hnd
    (by omega) early top oriented
  exact ⟨P, Z, hP, hZ, sP, sZ, coeq, early, top, half, value, unit, masks, geometry⟩

/-- A genuinely coequal half-turn pair can have a first nonzero quotient coefficient below
half-span.  The smaller-span nonrotation promise alone therefore cannot exclude the
half-turn alternative.  This witnesses cap data, not the ambient tiny-carrier hypotheses. -/
theorem final_cap_half_turn_real_witness :
    ∃ (P : Diagram) (h : Coequal P (rotate P) 6),
      (∀ j, 0 < j → j < 2 → coeff j (uS h.right * (uS h.left)⁻¹) = 0) ∧
      coeff 2 (uS h.right * (uS h.left)⁻¹) ≠ 0 ∧ 2 * 2 < 6 := by
  obtain ⟨P, h, low, ne, _, _, _⟩ := LagMarker.WitnessFar.marker_data
  have q := final_cap_quotient_of_input_lag h.left h.right (n := 2) (by omega) low
  have nz : coeff 2 (uS h.right * (uS h.left)⁻¹) ≠ 0 := by
    rw [q.2]
    exact sub_ne_zero.mpr ne.symm
  exact ⟨P, h, q.1, nz, by omega⟩

/-- The oriented nonrotation hypothesis never applies to a pair consisting of a diagram
and its own turn. -/
theorem final_cap_self_turn_not_nonrotation (P : Diagram) :
    ¬ IsNonrotationPair P (rotate P) := by
  intro h
  exact h.not_turn ⟨0, SkewGluing.translate_zero.symm⟩

end SkewExistenceAyb.CyclicPass
