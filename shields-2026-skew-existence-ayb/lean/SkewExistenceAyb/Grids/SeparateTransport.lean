/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Connectivity

/-!
# Separate transport and the rectangular turn

A part of a signal carried separately by the multiplier of a coequal pair is carried separately on
the whole space of signals with the same support solving the end equations (`separate_transport`).
For a turn this gives the two kernel decompositions of `lem:rectangular-turn`, and with
`lem:primitive-graph` that the separately carried set is empty.
-/

open private specialize_input num input_eq_num num_mem injective_of_ports exists_coord
  from SkewExistenceAyb.Induction.Quotient

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

variable {D E : Diagram}

/-- **Separate transport on the whole space, at a base point.**  The base point is a
specialization `φ0` of the letters below the span, with the signals `U0`, `U1` it gives to the
inputs of `D` and `E`, and `S0 = U1 / U0`.  Let the part on `P` of the signal of label `l` at the
base point contribute nothing to `S0` times that signal at `j`.  Then the same holds for every pair
of signals `w` with the supports of `D` and zero heads whose products by `S0` have the supports of
`E` below the span. -/
theorem separate_transport_at (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) (φ0 : Lambda →+* HField)
    (hφ0 : ∀ p ∈ MvPolynomial.supported ℚ (lettersBelow (span D)), p ≠ 0 → φ0 p ≠ 0)
    (U0 U1 S0 : PowerSeries HField)
    (hU0 : ∀ i, ∀ p ∈ MvPolynomial.supported ℚ (lettersBelow (span D)),
      ∀ q ∈ MvPolynomial.supported ℚ (lettersBelow (span D)), q ≠ 0 →
      uA hD i = algebraMap Lambda HField p / algebraMap Lambda HField q →
      coeff i U0 = φ0 p / φ0 q)
    (hU1 : ∀ i, ∀ p ∈ MvPolynomial.supported ℚ (lettersBelow (span D)),
      ∀ q ∈ MvPolynomial.supported ℚ (lettersBelow (span D)), q ≠ 0 →
      uA hE i = algebraMap Lambda HField p / algebraMap Lambda HField q →
      coeff i U1 = φ0 p / φ0 q)
    (hS0 : S0 * U0 = U1)
    (P : Finset ℕ) (hP : ∀ i ∈ P, i < span D) (l : Label)
    {j : ℕ} (hj : j ≤ span D) (hj0 : j < span D ∨ 0 ∉ P)
    (hsep : ∑ i ∈ P.filter (· ≤ j), coeff (j - i) S0 *
      (match l with
        | .X => coeff i (PowerSeries.mk (fun k => φ0 (hPos k)) * U0)
        | .Y => coeff i U0) = 0)
    (w : Label → ℕ → HField) (hw : ∀ l i, i < span D → bit D l i = 0 → w l i = 0)
    (h0 : ∀ l, w l 0 = 0)
    (hend : ∀ l n, n < span D → bit E l n = 0 →
      coeff n (S0 * mk (fun i => if i < span D then w l i else 0)) = 0) :
    ∑ i ∈ P.filter (· ≤ j), coeff (j - i) S0 * w l i = 0 := by
  classical
  set M := span D with hM
  have M0 : 0 < M := span_pos hD
  have sE : span E = M := (coequal_invariants hD hE co).1.symm
  obtain ⟨TD⟩ := nonempty_seats hD
  obtain ⟨TE⟩ := nonempty_seats hE
  set ι := algebraMap Lambda HField with hι
  have ιinj : Function.Injective ι := IsFractionRing.injective Lambda HField
  set δ : Lambda := TD.properDet * TE.properDet with hδ
  have δ0 : δ ≠ 0 := mul_ne_zero TD.properDet_ne_zero TE.properDet_ne_zero
  set V := MvPolynomial.supported ℚ (lettersBelow M) with hV
  have numD : ∀ n, num TD n ∈ V := fun n => num_mem TD n
  have numE : ∀ n, num TE n ∈ V := fun n => by
    have h1 := num_mem TE n
    rwa [sE] at h1
  have detD : TD.properDet ∈ V := TD.properDet_mem
  have detE : TE.properDet ∈ V := by
    have h1 := TE.properDet_mem
    rwa [sE] at h1
  have δV : δ ∈ V := mul_mem detD detE
  have hPosV : ∀ k < M, hPos k ∈ V := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [hPos_zero]; exact one_mem _
    · rw [hPos, dite_eq_left k0]
      exact MvPolynomial.X_mem_supported.2 (show (⟨k, k0⟩ : ℕ+) ∈ lettersBelow M from hk)
  have ι0 : ∀ q : Lambda, q ≠ 0 → ι q ≠ 0 := fun q h => (map_ne_zero_iff ι ιinj).2 h
  have φD0 : φ0 TD.properDet ≠ 0 := hφ0 _ detD TD.properDet_ne_zero
  have φE0 : φ0 TE.properDet ≠ 0 := hφ0 _ detE TE.properDet_ne_zero
  have uDrep : ∀ n, uA hD n = ι (num TD n) / ι TD.properDet := fun n => by
    rw [uA_eq_input hD TD, input_eq_num]
  have uErep : ∀ n, uA hE n = ι (num TE n) / ι TE.properDet := fun n => by
    rw [uA_eq_input hE TE, input_eq_num]
  have U0c : ∀ n, coeff n U0 = φ0 (num TD n) / φ0 TD.properDet := fun n =>
    hU0 n _ (numD n) _ detD TD.properDet_ne_zero (uDrep n)
  have U1c : ∀ n, coeff n U1 = φ0 (num TE n) / φ0 TE.properDet := fun n =>
    hU1 n _ (numE n) _ detE TE.properDet_ne_zero (uErep n)
  have U0z : ∀ n, uA hD n = 0 → coeff n U0 = 0 := fun n h => by
    have := hU0 n 0 (zero_mem _) 1 (one_mem _) one_ne_zero (by rw [h, map_zero, zero_div])
    rwa [map_zero, zero_div] at this
  have U1z : ∀ n, uA hE n = 0 → coeff n U1 = 0 := fun n h => by
    have := hU1 n 0 (zero_mem _) 1 (one_mem _) one_ne_zero (by rw [h, map_zero, zero_div])
    rwa [map_zero, zero_div] at this
  have U00 : coeff 0 U0 = 1 := by
    have := hU0 0 1 (one_mem _) 1 (one_mem _) one_ne_zero (by rw [uA_zero, map_one, div_one])
    rwa [map_one, div_one] at this
  have U10 : coeff 0 U1 = 1 := by
    have := hU1 0 1 (one_mem _) 1 (one_mem _) one_ne_zero (by rw [uA_zero, map_one, div_one])
    rwa [map_one, div_one] at this
  set H0 : PowerSeries HField := PowerSeries.mk (fun k => φ0 (hPos k)) with hH0
  obtain ⟨V0, hV0⟩ : ∃ W : PowerSeries HField, W = H0 * U0 := ⟨_, rfl⟩
  obtain ⟨V1, hV1⟩ : ∃ W : PowerSeries HField, W = H0 * U1 := ⟨_, rfl⟩
  have S00 : constantCoeff S0 = 1 := by
    have h1 := congrArg constantCoeff hS0
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply U0, ← coeff_zero_eq_constantCoeff_apply U1,
      U00, U10, mul_one] at h1
    exact h1
  have SV : S0 * V0 = V1 := by rw [hV0, hV1, ← hS0]; ring
  have H00 : constantCoeff H0 = 1 := by
    rw [hH0, constantCoeff_mk, hPos_zero, map_one]
  have V00 : coeff 0 V0 = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, hV0, map_mul, H00, one_mul,
      ← coeff_zero_eq_constantCoeff_apply, U00]
  -- outputs vanish where the outputs of the words do
  have Vz : ∀ (C : Diagram) (hC : IsConnectedSkew C) (T : Seats C) (W : PowerSeries HField),
      (∀ n, num T n ∈ V) → φ0 T.properDet ≠ 0 →
      (∀ n, uA hC n = ι (num T n) / ι T.properDet) →
      (∀ n, coeff n W = φ0 (num T n) / φ0 T.properDet) →
      ∀ n < M, vA hC n = 0 → coeff n (H0 * W) = 0 := by
    intro C hC T W mem det rep Wc n hn hv
    set Q : Lambda := ∑ k ∈ range (n + 1), hPos (n - k) * num T k with hQ
    have QV : Q ∈ V := sum_mem fun k _ => mul_mem (hPosV _ (by omega)) (mem k)
    have e1 : vA hC n = ι Q / ι T.properDet := by
      have e := congrArg (coeff n) (mk_vA hC)
      rw [coeff_mk, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
      simp only [coeff_mk] at e
      rw [e, ← sum_range_reflect (fun k => hK k * uA hC (n - k)) (n + 1), hQ, map_sum, sum_div]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, map_mul, rep,
        mul_div_assoc]
      rfl
    have Q0 : Q = 0 := by
      rw [e1, div_eq_zero_iff] at hv
      rcases hv with c | c
      · exact ιinj (by rw [c, map_zero])
      · exact absurd c (ι0 _ T.properDet_ne_zero)
    have e2 : coeff n (H0 * W) = φ0 Q / φ0 T.properDet := by
      rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, hQ, map_sum,
        sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [hH0, coeff_mk, Wc, map_mul, mul_comm, mul_div_assoc]
    rw [e2, Q0, map_zero, zero_div]
  -- the deformed signals, with polynomial coefficients
  set dw : Label → PowerSeries HField := fun l => mk (fun i => if i < M then w l i else 0)
    with hdw
  have dw0 : ∀ l, constantCoeff (dw l) = 0 := fun l => by
    simp only [hdw, constantCoeff_mk, ite_eq_left M0, h0]
  set cc : HField →+* Polynomial HField := Polynomial.C with hcc
  set UT : PowerSeries (Polynomial HField) :=
    PowerSeries.map cc U0 + PowerSeries.C Polynomial.X * PowerSeries.map cc (dw .Y)
    with hUT
  set VT : PowerSeries (Polynomial HField) :=
    PowerSeries.map cc V0 + PowerSeries.C Polynomial.X * PowerSeries.map cc (dw .X)
    with hVT
  have UT0 : constantCoeff UT = 1 := by
    have e : ∀ f : PowerSeries HField,
        constantCoeff (PowerSeries.map cc f) = cc (constantCoeff f) := fun f => by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    rw [hUT, map_add, map_mul, e, e, dw0, map_zero, mul_zero, add_zero,
      ← coeff_zero_eq_constantCoeff_apply, U00, map_one]
  set HT := VT * invOfUnit UT 1 with hHT
  set Φ : Lambda →+* Polynomial HField :=
    (MvPolynomial.aeval (R := ℚ) fun k : ℕ+ => coeff k HT).toRingHom with hΦ
  -- at the origin the specialization is the inclusion
  set ev : HField → Polynomial HField →+* HField := fun t => Polynomial.evalRingHom t with hev
  have evC : ∀ t (f : PowerSeries HField), PowerSeries.map (ev t) (PowerSeries.map cc f) = f := by
    intro t f
    ext n
    simp [hev, hcc]
  have evU : ∀ t, PowerSeries.map (ev t) UT = U0 + PowerSeries.C t * dw .Y := by
    intro t
    rw [hUT, map_add, map_mul, evC, evC, PowerSeries.map_C]
    simp [hev]
  have evV : ∀ t, PowerSeries.map (ev t) VT = V0 + PowerSeries.C t * dw .X := by
    intro t
    rw [hVT, map_add, map_mul, evC, evC, PowerSeries.map_C]
    simp [hev]
  have evH : ∀ t, PowerSeries.map (ev t) HT * PowerSeries.map (ev t) UT
      = PowerSeries.map (ev t) VT := by
    intro t
    rw [hHT, ← map_mul, mul_assoc, invOfUnit_mul UT 1 (by rw [UT0, Units.val_one]), mul_one]
  have Vt1 : ∀ t, constantCoeff (PowerSeries.map (ev t) VT) = 1 := fun t => by
    rw [evV, map_add, map_mul, dw0, mul_zero, add_zero, ← coeff_zero_eq_constantCoeff_apply, V00]
  have Ut1 : ∀ t, constantCoeff (PowerSeries.map (ev t) UT) = 1 := fun t => by
    rw [evU, map_add, map_mul, dw0, mul_zero, add_zero, ← coeff_zero_eq_constantCoeff_apply, U00]
  have φh : ∀ t k, ev t (Φ (hPos k)) = coeff k (PowerSeries.map (ev t) HT) := by
    intro t k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h1 := congrArg constantCoeff (evH t)
      rw [map_mul, Ut1, mul_one, Vt1] at h1
      rw [hPos_zero, map_one, map_one, coeff_zero_eq_constantCoeff_apply, h1]
    · rw [hPos, dite_eq_left hk, coeff_map]
      congr 1
      exact MvPolynomial.aeval_X _ _
  have at0 : (ev 0).comp Φ = φ0 := by
    have H0e : PowerSeries.map (ev 0) HT = H0 := by
      have h1 := evH 0
      rw [evU, evV, map_zero, zero_mul, zero_mul, add_zero, add_zero, hV0] at h1
      refine mul_right_cancel₀ (b := U0) (fun c => ?_) h1
      have := congrArg (coeff 0) c
      rw [U00, map_zero] at this
      exact one_ne_zero this
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
    · exact RingHom.congr_fun (Subsingleton.elim (((ev 0).comp Φ).comp MvPolynomial.C)
        (φ0.comp MvPolynomial.C)) r
    · have e : hPos (k : ℕ) = MvPolynomial.X k := by
        rw [hPos, dite_eq_left k.pos]
        rfl
      rw [← e, RingHom.comp_apply, φh, H0e, hH0, coeff_mk]
  -- a good value of the parameter
  have Φ0 : Φ δ ≠ 0 := by
    intro c
    have : φ0 δ = 0 := by rw [← at0, RingHom.comp_apply, c, map_zero]
    exact hφ0 δ δV δ0 this
  obtain ⟨t, t0, tδ⟩ : ∃ t : HField, t ≠ 0 ∧ ev t (Φ δ) ≠ 0 := by
    have : Infinite HField := Infinite.of_injective (algebraMap ℚ HField) (RingHom.injective _)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert 0 (Φ δ).roots.toFinset)
    rw [mem_insert, not_or, Multiset.mem_toFinset] at ht
    exact ⟨t, ht.1, fun c => ht.2 ((Polynomial.mem_roots Φ0).2 c)⟩
  set φ : Lambda →+* HField := (ev t).comp Φ with hφ
  have φδ : φ δ ≠ 0 := tδ
  have φD : φ TD.properDet ≠ 0 := fun c => φδ (by rw [hδ, map_mul, c, zero_mul])
  have φE : φ TE.properDet ≠ 0 := fun c => φδ (by rw [hδ, map_mul, c, mul_zero])
  set ut := PowerSeries.map (ev t) UT with hut
  set vt := PowerSeries.map (ev t) VT with hvt
  set Ht := PowerSeries.map (ev t) HT with hHt
  have Hu : Ht * ut = vt := evH t
  have φh' : ∀ k, φ (hPos k) = coeff k Ht := fun k => φh t k
  have utc : ∀ i, coeff i ut = coeff i U0 + t * coeff i (dw .Y) := fun i => by
    rw [hut, evU, map_add, coeff_C_mul]
  have vtc : ∀ i, coeff i vt = coeff i V0 + t * coeff i (dw .X) := fun i => by
    rw [hvt, evV, map_add, coeff_C_mul]
  have dwz : ∀ l n, n < M → bit D l n = 0 → coeff n (dw l) = 0 := fun l n hn h => by
    simp only [hdw, coeff_mk, ite_eq_left hn, hw l n hn h]
  have dwM : ∀ l n, M ≤ n → coeff n (dw l) = 0 := fun l n hn => by
    simp only [hdw, coeff_mk, ite_eq_right (not_lt.2 hn)]
  have bin : ∀ (C : Diagram) (hC : IsConnectedSkew C) (n : ℕ), n ≤ span C →
      (wordX C n = 0 ∨ wordX C n = 1) ∧ (wordY C n = 0 ∨ wordY C n = 1) :=
    fun C hC n hn => (closedWord_wordX_wordY hC).binary_le hn
  -- the input of `D` at the parameter
  have inD : ∀ n, coeff n ut = φ (num TD n) / φ TD.properDet := by
    refine specialize_input TD φ φD (fun k hk => ?_) ?_ (fun k hk hkM => ?_)
    · rw [utc]
      rcases lt_or_ge k M with h | h
      · have b : bit D .Y k = 0 := by
          rcases (bin D hD k h.le).2 with c | c
          · exact c
          exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), c⟩) hk
        rw [dwz .Y k h b, mul_zero, add_zero]
        exact U0z k ((isInput_uA hD).support k hk)
      · rw [dwM .Y k h, mul_zero, add_zero, U0z k (uA_of_le hD h)]
    · rw [coeff_zero_eq_constantCoeff_apply]
      exact Ut1 t
    · have kM : k < M := by
        have := mem_range.1 (mem_filter.1 hk).1
        omega
      have b : bit D .X k = 0 := by
        have := (mem_filter.1 hk).2
        simp only [bit, SkewRestorationClock.Words.support]
        omega
      have e : ∑ n ∈ range (k + 1), φ (hPos (k - n)) * coeff n ut = coeff k (Ht * ut) := by
        rw [mul_comm Ht, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        exact sum_congr rfl fun n _ => by rw [φh', mul_comm]
      rw [e, Hu, vtc, dwz .X k kM b, mul_zero, add_zero, hV0]
      exact Vz D hD TD U0 numD φD0 uDrep U0c k kM (vA_test hD hk hkM)
  -- the input of `E` at the parameter
  set a : ℕ → HField := fun n => if n < M then coeff n (S0 * ut) else 0 with ha
  have Sut : ∀ n, coeff n (S0 * ut) = coeff n U1 + t * coeff n (S0 * dw .Y) := by
    intro n
    rw [hut, evU, mul_add, hS0, map_add, mul_left_comm, coeff_C_mul]
  have Svt : ∀ n, coeff n (S0 * vt) = coeff n V1 + t * coeff n (S0 * dw .X) := by
    intro n
    rw [hvt, evV, mul_add, SV, map_add, mul_left_comm, coeff_C_mul]
  have aS : (PowerSeries.X : PowerSeries HField) ^ M ∣ mk a - S0 * ut := by
    refine X_pow_dvd_iff.2 fun n hn => ?_
    rw [map_sub, coeff_mk]
    simp only [ha, ite_eq_left hn, sub_self]
  have inE : ∀ n, a n = φ (num TE n) / φ TE.properDet := by
    refine specialize_input TE φ φE (fun k hk => ?_) ?_ (fun k hk hkM => ?_)
    · simp only [ha]
      split_ifs with h
      swap
      · rfl
      have b : bit E .Y k = 0 := by
        rcases (bin E hE k (by omega)).2 with c | c
        · exact c
        exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), c⟩) hk
      rw [Sut, U1z k ((isInput_uA hE).support k hk), hend .Y k h b, mul_zero, add_zero]
    · simp only [ha, ite_eq_left M0]
      rw [coeff_zero_eq_constantCoeff_apply, map_mul, S00, one_mul]
      exact Ut1 t
    · have kM : k < M := by
        have := mem_range.1 (mem_filter.1 hk).1
        omega
      have b : bit E .X k = 0 := by
        have := (mem_filter.1 hk).2
        simp only [bit, SkewRestorationClock.Words.support]
        omega
      have e : ∑ n ∈ range (k + 1), φ (hPos (k - n)) * a n = coeff k (Ht * mk a) := by
        rw [mul_comm Ht, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        exact sum_congr rfl fun n _ => by rw [φh', coeff_mk, mul_comm]
      have e2 : coeff k (Ht * mk a) = coeff k (S0 * vt) := by
        have h1 := X_pow_dvd_iff.1 (aS.mul_left Ht) k kM
        rw [mul_sub, map_sub, sub_eq_zero] at h1
        rw [h1, ← Hu, mul_left_comm]
      rw [e, e2, Svt, hend .X k kM b, mul_zero, add_zero, hV1]
      exact Vz E hE TE U1 numE φE0 uErep U1c k kM (vA_test hE hk hkM)
  -- both solves live over one localization
  set A := Localization.Away δ
  set al : Lambda →+* A := algebraMap Lambda A with hal
  set inv : A := IsLocalization.Away.invSelf δ with hinv
  have alinv : al δ * inv = 1 := IsLocalization.Away.mul_invSelf δ
  have lifts : ∀ g : Lambda →+* HField, g δ ≠ 0 → ∃ f : A →+* HField,
      (∀ p, f (al p) = g p) ∧ ∀ p, f (al p * inv) = g p / g δ := by
    intro g hg
    refine ⟨IsLocalization.Away.lift δ (g := g) (isUnit_iff_ne_zero.2 hg),
      fun p => IsLocalization.Away.lift_eq _ _ _, fun p => ?_⟩
    have h1 := congrArg (IsLocalization.Away.lift (S := A) δ (g := g) (isUnit_iff_ne_zero.2 hg))
      alinv
    rw [map_mul, map_one, IsLocalization.Away.lift_eq] at h1
    rw [map_mul, IsLocalization.Away.lift_eq, eq_inv_of_mul_eq_one_right h1, div_eq_mul_inv]
  obtain ⟨ι', ι'al, ι'div⟩ := lifts ι (ι0 _ δ0)
  obtain ⟨φ', φ'al, φ'div⟩ := lifts φ φδ
  obtain ⟨ψ, ψal, ψdiv⟩ := lifts φ0 (hφ0 δ δV δ0)
  have alδ : ∀ n : ℕ, IsUnit (al δ ^ n) := fun n =>
    (IsUnit.of_mul_eq_one inv alinv).pow n
  set aD : ℕ → A := fun n => al (num TD n * TE.properDet) * inv with haD
  set aE : ℕ → A := fun n => al (num TE n * TD.properDet) * inv with haE
  have gD : ∀ (g : Lambda →+* HField), g TE.properDet ≠ 0 → ∀ n,
      g (num TD n * TE.properDet) / g δ = g (num TD n) / g TD.properDet := by
    intro g h2 n
    rw [hδ, map_mul, map_mul, mul_div_mul_right _ _ h2]
  have gE : ∀ (g : Lambda →+* HField), g TD.properDet ≠ 0 → ∀ n,
      g (num TE n * TD.properDet) / g δ = g (num TE n) / g TE.properDet := by
    intro g h1 n
    rw [hδ, map_mul, map_mul, mul_comm (g TD.properDet), mul_div_mul_right _ _ h1]
  have ιD : ι TD.properDet ≠ 0 := TD.properDet_map_ne_zero
  have ιE : ι TE.properDet ≠ 0 := TE.properDet_map_ne_zero
  have ι'D : ∀ n, ι' (aD n) = uA hD n := fun n => by
    simp only [haD]
    rw [ι'div, gD ι ιE, uDrep]
  have ι'E : ∀ n, ι' (aE n) = uA hE n := fun n => by
    simp only [haE]
    rw [ι'div, gE ι ιD, uErep]
  have φ'D : ∀ n, φ' (aD n) = coeff n ut := fun n => by
    simp only [haD]
    rw [φ'div, gD φ φE, inD]
  have φ'E : ∀ n, φ' (aE n) = a n := fun n => by
    simp only [haE]
    rw [φ'div, gE φ φD, inE]
  have ψD : ∀ n, ψ (aD n) = coeff n U0 := fun n => by
    simp only [haD]
    rw [ψdiv, gD φ0 φE0, U0c]
  have ψE : ∀ n, ψ (aE n) = coeff n U1 := fun n => by
    simp only [haE]
    rw [ψdiv, gE φ0 φD0, U1c]
  -- the multiplier and the signals over the localization
  have aD0 : constantCoeff (mk aD) = ((1 : Aˣ) : A) := by
    rw [constantCoeff_mk, Units.val_one]
    have e : num TD 0 = TD.properDet := by
      have h1 := uDrep 0
      rw [uA_zero, eq_comm, div_eq_one_iff_eq ιD] at h1
      exact ιinj h1
    simp only [haD, e]
    rw [← hδ, alinv]
  set SA : PowerSeries A := mk aE * invOfUnit (mk aD) 1 with hSA
  have SAD : SA * mk aD = mk aE := by
    rw [hSA, mul_assoc, invOfUnit_mul _ _ aD0, mul_one]
  have φ'S : ∀ n < M, φ' (coeff n SA) = coeff n S0 := by
    intro n hn
    have h1 := congrArg (PowerSeries.map φ') SAD
    have eD : PowerSeries.map φ' (mk aD) = ut := by
      ext n; rw [coeff_map, coeff_mk, φ'D]
    have eE : PowerSeries.map φ' (mk aE) = mk a := by
      ext n; rw [coeff_map, coeff_mk, coeff_mk, φ'E]
    rw [map_mul, eD, eE] at h1
    have h2 : (PowerSeries.X : PowerSeries HField) ^ M ∣
        (PowerSeries.map φ' SA - S0) * ut := by rw [sub_mul, h1]; exact aS
    have h3 : ut * invOfUnit ut 1 = 1 := mul_invOfUnit _ _ (by rw [Ut1, Units.val_one])
    have h4 := h2.mul_right (invOfUnit ut 1)
    rw [mul_assoc, h3, mul_one] at h4
    have := X_pow_dvd_iff.1 h4 n hn
    rwa [map_sub, coeff_map, sub_eq_zero] at this
  have ψS : PowerSeries.map ψ SA = S0 := by
    have h1 := congrArg (PowerSeries.map ψ) SAD
    have eD : PowerSeries.map ψ (mk aD) = U0 := by
      ext n; rw [coeff_map, coeff_mk, ψD]
    have eE : PowerSeries.map ψ (mk aE) = U1 := by
      ext n; rw [coeff_map, coeff_mk, ψE]
    rw [map_mul, eD, eE, ← hS0] at h1
    refine mul_right_cancel₀ (b := U0) (fun c => ?_) h1
    have := congrArg (coeff 0) c
    rw [U00, map_zero] at this
    exact one_ne_zero this
  set aV : ℕ → A := fun n => ∑ k ∈ range (n + 1), al (hPos (n - k)) * aD k with haV
  set asig : ℕ → A := fun n => match l with | .X => aV n | .Y => aD n with hasig
  set tsig : ℕ → HField := match l with | .X => fun n => coeff n vt | .Y => fun n => coeff n ut
    with htsig
  set bsig : ℕ → HField := match l with | .X => fun n => coeff n V0 | .Y => fun n => coeff n U0
    with hbsig
  have sigs : ∀ (g : A →+* HField) (H W : PowerSeries HField),
      (∀ k, g (al (hPos k)) = coeff k H) → (∀ n, g (aD n) = coeff n W) →
      ∀ n, g (aV n) = coeff n (H * W) := by
    intro g H W hH hW n
    rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [haV, map_sum, map_mul, hH, hW]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have ψsig : ∀ n, ψ (asig n) = bsig n := by
    intro n
    cases l
    · change ψ (aV n) = coeff n V0
      rw [hV0]
      exact sigs ψ H0 U0 (fun k => by rw [ψal, hH0, coeff_mk]) ψD n
    · exact ψD n
  have φ'sig : ∀ n, φ' (asig n) = tsig n := by
    intro n
    cases l
    · change φ' (aV n) = coeff n vt
      rw [← Hu]
      exact sigs φ' Ht ut (fun k => by rw [φ'al, φh']) φ'D n
    · exact φ'D n
  have tsigc : ∀ n < M, tsig n = bsig n + t * w l n := by
    intro n hn
    have e : ∀ l', coeff n (dw l') = w l' n := fun l' => by
      simp only [hdw, coeff_mk, ite_eq_left hn]
    cases l
    · change coeff n vt = coeff n V0 + _
      rw [vtc, e]
    · change coeff n ut = coeff n U0 + _
      rw [utc, e]
  -- elements of the localization with numerators in the letters below the span
  set Good : A → Prop := fun x => ∃ p ∈ V, ∃ k : ℕ, x * al δ ^ k = al p with hGood
  have gal : ∀ p ∈ V, Good (al p) := fun p hp => ⟨p, hp, 0, by rw [pow_zero, mul_one]⟩
  have ginv : Good inv := ⟨1, one_mem _, 1, by rw [pow_one, mul_comm, alinv, map_one]⟩
  have gmul : ∀ x y, Good x → Good y → Good (x * y) := by
    rintro x y ⟨p, hp, k, e⟩ ⟨q, hq, n, f⟩
    exact ⟨p * q, mul_mem hp hq, k + n, by rw [map_mul al p q, ← e, ← f, pow_add]; ring⟩
  have gadd : ∀ x y, Good x → Good y → Good (x + y) := by
    rintro x y ⟨p, hp, k, e⟩ ⟨q, hq, n, f⟩
    refine ⟨p * δ ^ n + q * δ ^ k, add_mem (mul_mem hp (pow_mem δV _)) (mul_mem hq (pow_mem δV _)),
      k + n, ?_⟩
    rw [map_add al, map_mul al p, map_mul al q, map_pow al, map_pow al, ← e, ← f, pow_add]
    ring
  have gsum : ∀ (s : Finset ℕ) (f : ℕ → A), (∀ i ∈ s, Good (f i)) → Good (∑ i ∈ s, f i) := by
    intro s f h
    refine sum_induction f Good gadd ?_ h
    have := gal 0 (zero_mem _)
    rwa [map_zero] at this
  have gsub : ∀ x y, Good x → Good y → Good (x - y) := by
    intro x y hx hy
    have m1 : Good (-1) := by
      have := gal (-1) (neg_mem (one_mem _))
      rwa [map_neg, map_one] at this
    have := gadd _ _ hx (gmul _ _ m1 hy)
    rwa [neg_one_mul, ← sub_eq_add_neg] at this
  have gD' : ∀ n, Good (aD n) := fun n => gmul _ _ (gal _ (mul_mem (numD n) detE)) ginv
  have gE' : ∀ n, Good (aE n) := fun n => gmul _ _ (gal _ (mul_mem (numE n) detD)) ginv
  have gS : ∀ n, Good (coeff n SA) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have e : coeff n SA = aE n - ∑ z ∈ (antidiagonal n).erase (n, 0), coeff z.1 SA * aD z.2 := by
        have h1 := congrArg (coeff n) SAD
        rw [coeff_mk, PowerSeries.coeff_mul,
          ← add_sum_erase _ _ (show (n, 0) ∈ antidiagonal n by simp), coeff_mk] at h1
        have d0 : aD 0 = 1 := by
          rw [constantCoeff_mk, Units.val_one] at aD0
          exact aD0
        rw [d0, mul_one] at h1
        rw [← h1]
        simp only [coeff_mk, add_sub_cancel_right]
      rw [e]
      have gs : Good (∑ z ∈ (antidiagonal n).erase (n, 0), coeff z.1 SA * aD z.2) := by
        refine sum_induction _ Good gadd (by
          have := gal 0 (zero_mem _)
          rwa [map_zero] at this) fun z hz => ?_
        rw [mem_erase, HasAntidiagonal.mem_antidiagonal] at hz
        have hlt : z.1 < n := by
          refine lt_of_le_of_ne (by omega) fun c => hz.1 (Prod.ext c ?_)
          change z.2 = 0
          omega
        exact gmul _ _ (ih _ hlt) (gD' _)
      exact gsub _ _ (gE' n) gs
  have gsig : ∀ n < M, Good (asig n) := by
    intro n hn
    cases l
    · exact gsum _ _ fun k _ => gmul _ _ (gal _ (hPosV _ (by omega))) (gD' k)
    · exact gD' n
  have base : ∑ i ∈ P.filter (· ≤ j), coeff (j - i) S0 * bsig i = 0 := by
    cases l
    · change ∑ i ∈ P.filter (· ≤ j), coeff (j - i) S0 * coeff i V0 = 0
      rw [hV0, hH0]
      exact hsep
    · exact hsep
  -- the identity, pulled back from the base point and specialized
  have idA : ∑ i ∈ P.filter (· ≤ j), coeff (j - i) SA * asig i = 0 := by
    have good : Good (∑ i ∈ P.filter (· ≤ j), coeff (j - i) SA * asig i) :=
      gsum _ _ fun i hi => gmul _ _ (gS _) (gsig i (hP i (mem_filter.1 hi).1))
    have zero : ψ (∑ i ∈ P.filter (· ≤ j), coeff (j - i) SA * asig i) = 0 := by
      rw [map_sum, ← base]
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul, ψsig, ← coeff_map, ψS]
    obtain ⟨p, pV, k, e⟩ := good
    have h1 := congrArg ψ e
    rw [map_mul, zero, zero_mul, ψal] at h1
    have p0 : p = 0 := by
      by_contra c
      exact hφ0 p pV c h1.symm
    rw [p0, map_zero] at e
    exact (alδ k).mul_left_eq_zero.1 e
  have key := congrArg φ' idA
  rw [map_sum, map_zero] at key
  have term : ∀ i ∈ P.filter (· ≤ j), φ' (coeff (j - i) SA * asig i)
      = coeff (j - i) S0 * bsig i + t * (coeff (j - i) S0 * w l i) := by
    intro i hi
    rw [mem_filter] at hi
    have iM := hP i hi.1
    have nM : j - i < M := by
      rcases hj0 with h | h
      · omega
      have : i ≠ 0 := fun c => h (c ▸ hi.1)
      omega
    rw [map_mul, φ'S _ nM, φ'sig, tsigc i iM]
    ring
  rw [sum_congr rfl term, sum_add_distrib, base, zero_add, ← mul_sum] at key
  exact (mul_eq_zero.1 key).resolve_left t0

/-- **Separate transport on the whole space.**  Let `D → E` be coequal with multiplier `S`, and
let the part on `P` of the signal of label `l` contribute nothing to `S` times the signal at `j`.
Then the same holds for every pair of signals `w` with the supports of `D` and zero heads whose
products by `S` have the supports of `E` below the span. -/
theorem separate_transport (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) (P : Finset ℕ) (hP : ∀ i ∈ P, i < span D) (l : Label)
    {j : ℕ} (hj : j ≤ span D) (hj0 : j < span D ∨ 0 ∉ P)
    (hsep : ∑ i ∈ P.filter (· ≤ j), coeff (j - i) (ratio hD hE) * sig hD l i = 0)
    (w : Label → ℕ → HField) (hw : ∀ l i, i < span D → bit D l i = 0 → w l i = 0)
    (h0 : ∀ l, w l 0 = 0)
    (hend : ∀ l n, n < span D → bit E l n = 0 →
      coeff n (ratio hD hE * mk (fun i => if i < span D then w l i else 0)) = 0) :
    ∑ i ∈ P.filter (· ≤ j), coeff (j - i) (ratio hD hE) * w l i = 0 := by
  refine separate_transport_at hD hE co (algebraMap Lambda HField) (fun p _ p0 => ?_)
    (mk (uA hD)) (mk (uA hE)) (ratio hD hE) (fun i p _ q _ _ e => by rw [coeff_mk, e])
    (fun i p _ q _ _ e => by rw [coeff_mk, e]) (ratio_mul hD hE) P hP l hj hj0 ?_ w hw h0 hend
  · exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).2 p0
  · have e : PowerSeries.mk (fun k => algebraMap Lambda HField (hPos k)) * mk (uA hD)
        = mk (vA hD) := (mk_vA hD).symm
    cases l
    · change ∑ i ∈ P.filter (· ≤ j), coeff (j - i) (ratio hD hE) * coeff i
        (PowerSeries.mk (fun k => algebraMap Lambda HField (hPos k)) * mk (uA hD)) = 0
      simp only [e, coeff_mk]
      exact hsep
    · simp only [coeff_mk]
      exact hsep

/-! ### The rectangular turn -/

/-- The ratio carries the output of `D` to the output of `E`. -/
theorem ratio_mul_vA (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) :
    ratio hD hE * mk (vA hD) = mk (vA hE) := by
  rw [mk_vA, mk_vA, ← ratio_mul hD hE]
  ring

private theorem coeff_mul_trunc (S : PowerSeries HField) {n M : ℕ} (hn : n < M) (f : ℕ → HField) :
    coeff n (S * mk (fun i => if i < M then f i else 0))
      = ∑ i ∈ range (n + 1), coeff (n - i) S * f i := by
  rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [coeff_mk, ite_eq_left (by omega : i < M), mul_comm]

/-- A Hankel row against a vector supported below `M` is a coefficient of a product. -/
private theorem sum_turnHankel (S : PowerSeries HField) {M f : ℕ} (hf : f ≤ M)
    (C : Finset ℕ) (g : ℕ → HField) :
    ∑ i ∈ C, turnHankel (fun n => coeff n S) M f i * g i
      = ∑ i ∈ C.filter (· ≤ M - f), coeff (M - f - i) S * g i := by
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  unfold turnHankel
  by_cases h : i ≤ M - f
  · rw [ite_eq_left (show f + i ≤ M by omega), ite_eq_left h]
  · rw [ite_eq_right (show ¬f + i ≤ M by omega), ite_eq_right h, zero_mul]

private theorem sum_range_supported {n : ℕ} {C : Finset ℕ} (S : PowerSeries HField)
    (g : ℕ → HField) (hg : ∀ i ∉ C, g i = 0) :
    ∑ i ∈ range (n + 1), coeff (n - i) S * g i
      = ∑ i ∈ C.filter (· ≤ n), coeff (n - i) S * g i := by
  refine (sum_subset (fun i hi => ?_) (fun i hi h => ?_)).symm
  · exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hi).2)
  · rw [mem_range] at hi
    rw [hg i fun c => h (mem_filter.2 ⟨c, by omega⟩), mul_zero]

private theorem turn_bit (hD : IsConnectedSkew D) (turn : IsTranslate (rotate D) E) (l : Label)
    {n : ℕ} (hn : n ≤ span D) : bit E l n = 1 - bit D l.swap (span D - n) := by
  rw [bit_eq_of_isTranslate (isConnectedSkew_rotate hD) turn l (by rwa [span_rotate]),
    bit_rotate hD hn]

/-- A specialization injective on the letters below the span carries a cleared representation of a
coefficient to every other one. -/
private theorem rep_transfer {M : ℕ} {φ0 : Lambda →+* HField}
    (hφ0 : ∀ p ∈ MvPolynomial.supported ℚ (lettersBelow M), p ≠ 0 → φ0 p ≠ 0)
    {x y : HField} {n d p q : Lambda}
    (_hn : n ∈ MvPolynomial.supported ℚ (lettersBelow M))
    (hd : d ∈ MvPolynomial.supported ℚ (lettersBelow M)) (d0 : d ≠ 0)
    (_hp : p ∈ MvPolynomial.supported ℚ (lettersBelow M))
    (hq : q ∈ MvPolynomial.supported ℚ (lettersBelow M)) (q0 : q ≠ 0)
    (hx : x = algebraMap Lambda HField n / algebraMap Lambda HField d) (hy : y = φ0 n / φ0 d)
    (h : x = algebraMap Lambda HField p / algebraMap Lambda HField q) : y = φ0 p / φ0 q := by
  have ιinj : Function.Injective (algebraMap Lambda HField) :=
    IsFractionRing.injective Lambda HField
  have ι0 : ∀ r : Lambda, r ≠ 0 → algebraMap Lambda HField r ≠ 0 := fun r h =>
    (map_ne_zero_iff _ ιinj).2 h
  rw [hx, div_eq_div_iff (ι0 _ d0) (ι0 _ q0), ← map_mul, ← map_mul] at h
  rw [hy, div_eq_div_iff (hφ0 _ hd d0) (hφ0 _ hq q0), ← map_mul, ← map_mul, ιinj h]

/-- **The second placement** (`subsec:projection`).  Let `D → E` be a turn of span `m` with
multiplier `S`, and `B` a set of positions with first bit one and second bit zero whose part of the
first signal is carried into the reflection of `B`, and the rest of that signal into its complement.
Moving `B` to the second port gives a diagram `D'` with the same heights; at a specialization of its
letters which identifies no two coordinates, the turn `D' → D'*` has the multiplier `S` below the
span. -/
theorem second_placement (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) (turn : IsTranslate (rotate D) E) (B : Finset ℕ)
    (hB : ∀ b ∈ B, 0 < b ∧ b < span D ∧ bit D .Y b = 1 ∧ bit D .X b = 0)
    (hsep : ∀ j ≤ span D, span D - j ∉ B →
      ∑ i ∈ B.filter (· ≤ j), coeff (j - i) (ratio hD hE) * uA hD i = 0)
    (hrest : ∀ b ∈ B, coeff (span D - b)
      (ratio hD hE * mk (fun i => if i ∈ B then 0 else uA hD i)) = 0) :
    ∃ (D' : Diagram) (hD' : IsConnectedSkew D') (φ0 : Lambda →+* HField)
      (U0 U1 S0 : PowerSeries HField), span D' = span D ∧
      (∀ i < span D, bit D' .Y i = if i ∈ B then 0 else bit D .Y i) ∧
      (∀ i < span D, bit D' .X i = if i ∈ B then 1 else bit D .X i) ∧
      (∀ p ∈ MvPolynomial.supported ℚ (lettersBelow (span D')), p ≠ 0 → φ0 p ≠ 0) ∧
      (∀ i, ∀ p ∈ MvPolynomial.supported ℚ (lettersBelow (span D')),
        ∀ q ∈ MvPolynomial.supported ℚ (lettersBelow (span D')), q ≠ 0 →
        uA hD' i = algebraMap Lambda HField p / algebraMap Lambda HField q →
        coeff i U0 = φ0 p / φ0 q) ∧
      (∀ i, ∀ p ∈ MvPolynomial.supported ℚ (lettersBelow (span D')),
        ∀ q ∈ MvPolynomial.supported ℚ (lettersBelow (span D')), q ≠ 0 →
        uA (isConnectedSkew_rotate hD') i
          = algebraMap Lambda HField p / algebraMap Lambda HField q →
        coeff i U1 = φ0 p / φ0 q) ∧
      S0 * U0 = U1 ∧
      (∀ n < span D, coeff n S0 = coeff n (ratio hD hE)) ∧
      (∀ n < span D, coeff n (PowerSeries.mk (fun k => φ0 (hPos k)) * U0)
        = vA hD n + if n ∈ B then uA hD n else 0) ∧
      (∀ n < span D, bit (rotate D') .X n = 0 →
        coeff n (S0 * (PowerSeries.mk (fun k => φ0 (hPos k)) * U0)) = 0) := by
  classical
  set M := span D with hM
  have M0 : 0 < M := span_pos hD
  set S := ratio hD hE with hS
  have sE : span E = M := (coequal_invariants hD hE co).1.symm
  have B0 : 0 ∉ B := fun c => (hB 0 c).1.ne' rfl
  have BM : M ∉ B := fun c => (hB M c).2.1.ne rfl
  have cw := closedWord_wordX_wordY hD
  rw [← hM] at cw
  have bin : ∀ (C : Diagram) (hC : IsConnectedSkew C) (n : ℕ), n ≤ span C →
      (bit C .X n = 0 ∨ bit C .X n = 1) ∧ (bit C .Y n = 0 ∨ bit C .Y n = 1) := by
    intro C hC n hn
    have := (closedWord_wordX_wordY hC).binary_le hn
    simp only [bit, SkewRestorationClock.Words.support]
    omega
  have ones : ∀ b ∈ B, wordX D b = 1 ∧ wordY D b = 1 := by
    intro b hb
    have h1 := (hB b hb).2.2.1
    have h2 := (hB b hb).2.2.2
    simp only [bit, SkewRestorationClock.Words.support] at h1 h2
    exact ⟨by omega, h1⟩
  -- the moved words
  set X' : ℕ → ℤ := fun k => if k ∈ B then 0 else wordX D k with hX'
  set Y' : ℕ → ℤ := fun k => if k ∈ B then 0 else wordY D k with hY'
  have diff : ∀ k, Y' k - X' k = wordY D k - wordX D k := by
    intro k
    simp only [hX', hY']
    split_ifs with h
    · rw [(ones k h).1, (ones k h).2]
      ring
    · rfl
  have ht : ∀ k, wordHeight X' Y' k = wordHeight (wordX D) (wordY D) k := by
    intro k
    induction k with
    | zero => simp only [wordHeight_zero, hX', hY', ite_eq_right B0]
    | succ k ih => rw [wordHeight_succ, wordHeight_succ, ih, diff]
  have closed : ClosedWord M X' Y' := by
    refine ⟨M0, ?_, ?_, fun k hk hk2 => ?_, fun k hk => ?_, ?_⟩
    · simp only [hX', hY', ite_eq_right B0]; exact cw.cap_zero
    · simp only [hX', hY', ite_eq_right BM]; exact cw.cap_span
    · simp only [hX', hY']
      split_ifs
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact cw.binary k hk hk2
    · rw [ht]; exact cw.height_pos k hk
    · rw [ht]; exact cw.height_span
  obtain ⟨D', hD', sD', w, -⟩ := exists_connectedSkew_of_closedWord closed
  have movedY : ∀ i < M, bit D' .Y i = if i ∈ B then 0 else bit D .Y i := by
    intro i hi
    simp only [bit, SkewRestorationClock.Words.support, (w i hi.le).2, hY']
  have movedX : ∀ i < M, bit D' .X i = if i ∈ B then 1 else bit D .X i := by
    intro i hi
    simp only [bit, SkewRestorationClock.Words.support, (w i hi.le).1, hX']
    split_ifs <;> simp
  -- the reassigned signals
  set u' : ℕ → HField := fun i => if i ∈ B then 0 else uA hD i with hu'
  set v' : ℕ → HField := fun i => vA hD i + if i ∈ B then uA hD i else 0 with hv'
  have u'0 : u' 0 = 1 := by simp only [hu', ite_eq_right B0, uA_zero]
  have v'0 : v' 0 = 1 := by simp only [hv', ite_eq_right B0, vA_zero, add_zero]
  have uz : ∀ (C : Diagram) (hC : IsConnectedSkew C) (n : ℕ), n < span C → bit C .Y n = 0 →
      uA hC n = 0 := by
    intro C hC n hn h
    refine (isInput_uA hC).support n fun c => ?_
    have := (mem_filter.1 c).2
    simp only [bit, SkewRestorationClock.Words.support] at h
    omega
  have vz : ∀ (C : Diagram) (hC : IsConnectedSkew C) (n : ℕ), n < span C → bit C .X n = 0 →
      vA hC n = 0 := by
    intro C hC n hn h
    refine vA_test hC (mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩) hn.ne
    simp only [bit, SkewRestorationClock.Words.support] at h
    omega
  have inY : ∀ (C : Diagram) (hC : IsConnectedSkew C) (k : ℕ), k ≤ span C → k ∉ boundaryY C →
      bit C .Y k = 0 := by
    intro C hC k hk h
    rcases (bin C hC k hk).2 with c | c
    · exact c
    exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), c⟩) h
  have inX : ∀ (C : Diagram) (k : ℕ), k ∈ boundaryX C → k ≤ span C ∧ bit C .X k = 0 := by
    intro C k h
    have h1 := mem_range.1 (mem_filter.1 h).1
    have h2 := (mem_filter.1 h).2
    refine ⟨by omega, ?_⟩
    simp only [bit, SkewRestorationClock.Words.support]
    omega
  have u'z : ∀ k < M, bit D' .Y k = 0 → u' k = 0 := by
    intro k hk h
    simp only [hu']
    split_ifs with m
    · rfl
    rw [movedY k hk, ite_eq_right m] at h
    exact uz D hD k hk h
  have v'z : ∀ k < M, bit D' .X k = 0 → v' k = 0 := by
    intro k hk h
    rw [movedX k hk] at h
    split_ifs at h with m
    · omega
    simp only [hv', ite_eq_right m, add_zero]
    exact vz D hD k hk h
  -- the coordinates of `D'` are those of `D`
  have ind : AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos D' => u' j.1) (fun j : outPos D' => v' j.1)) := by
    have inD : ∀ j ∈ inPos D', 0 < j ∧ j < M ∧ j ∉ B ∧ bit D .Y j = 1 := by
      intro j hj
      obtain ⟨j0, hm⟩ := mem_erase.1 hj
      obtain ⟨hr, h1⟩ := mem_filter.1 hm
      obtain ⟨T⟩ := nonempty_seats hD'
      obtain ⟨i, hi⟩ := T.mem_boundaryY.1 hm
      have jM : j < M := by
        have := T.y_lt i
        omega
      have b1 : bit D' .Y j = 1 := h1
      rw [movedY j jM] at b1
      split_ifs at b1 with m
      · omega
      exact ⟨by omega, jM, m, b1⟩
    have outD : ∀ j ∈ outPos D', 0 < j ∧ j < M ∧ bit D' .X j = 1 := by
      intro j hj
      obtain ⟨hm, hn⟩ := mem_sdiff.1 hj
      rw [mem_Ioo, sD'] at hm
      refine ⟨hm.1, hm.2, ?_⟩
      rcases (bin D' hD' j (by omega)).1 with c | c
      · refine absurd (mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩) hn
        simp only [bit, SkewRestorationClock.Words.support] at c
        omega
      · exact c
    have outB : ∀ j ∈ outPos D', j ∉ B → bit D .X j = 1 := by
      intro j hj m
      obtain ⟨-, jM, h⟩ := outD j hj
      rwa [movedX j jM, ite_eq_right m] at h
    let q : inPos D' ⊕ outPos D' → Label × ℕ :=
      Sum.elim (fun j => (.Y, j.1)) (fun j => (if j.1 ∈ B then .Y else .X, j.1))
    have good : ∀ i, 0 < (q i).2 ∧ (q i).2 < M ∧ bit D (q i).1 (q i).2 = 1 := by
      rintro (j | j)
      · obtain ⟨j0, jM, -, h⟩ := inD j.1 j.2
        exact ⟨j0, jM, h⟩
      · obtain ⟨j0, jM, -⟩ := outD j.1 j.2
        refine ⟨j0, jM, ?_⟩
        by_cases m : j.1 ∈ B
        · simp only [q, Sum.elim_inr, ite_eq_left m]
          exact (hB _ m).2.2.1
        · simp only [q, Sum.elim_inr, ite_eq_right m]
          exact outB _ j.2 m
    have ex := fun i => exists_coord hD (l := (q i).1) (k := (q i).2) (good i).1 (good i).2.1
      (good i).2.2
    choose f hf hfp using ex
    have qinj : Function.Injective q := by
      rintro (j | j) (j' | j') e <;> simp only [q, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at e
      · rw [Subtype.ext e.2]
      · have m : j'.1 ∉ B := e.2 ▸ (inD j.1 j.2).2.2.1
        rw [ite_eq_right m] at e
        exact absurd e.1 (by decide)
      · have m : j.1 ∉ B := e.2 ▸ (inD j'.1 j'.2).2.2.1
        rw [ite_eq_right m] at e
        exact absurd e.1 (by decide)
      · rw [Subtype.ext e.2]
    have finj : Function.Injective f := by
      intro i k e
      have h := (hfp i).symm.trans ((congrArg _ e).trans (hfp k))
      exact qinj h
    have := (coords_algebraicIndependent hD).comp f finj
    convert this using 1
    funext i
    rw [Function.comp_apply, hf i]
    rcases i with j | j
    · change u' j.1 = uA hD j.1
      simp only [hu', ite_eq_right (inD j.1 j.2).2.2.1]
    · change v' j.1 = sig hD (if j.1 ∈ B then .Y else .X) j.1
      by_cases m : j.1 ∈ B
      · simp only [hv', ite_eq_left m]
        rw [vz D hD j.1 (hB _ m).2.1 (hB _ m).2.2.2, zero_add]
        rfl
      · simp only [hv', ite_eq_right m, add_zero]
        rfl
  -- the specialization
  set H : PowerSeries HField := mk v' * (mk u')⁻¹ with hH
  have HU : H * mk u' = mk v' := by
    rw [hH, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
    rw [constantCoeff_mk, u'0]
    exact one_ne_zero
  set φ0 : Lambda →+* HField := (MvPolynomial.aeval (R := ℚ) fun k : ℕ+ => coeff k H).toRingHom
    with hφ0d
  have hφ0 : ∀ p ∈ MvPolynomial.supported ℚ (lettersBelow M), p ≠ 0 → φ0 p ≠ 0 := by
    intro p hp p0
    have := injective_of_ports hD' (u := u') (v := v') u'0 v'0
      (fun k hk h => u'z k (sD' ▸ hk) (inY D' hD' k hk.le h))
      (fun k hk h => v'z k (sD' ▸ hk) (inX D' k h).2) ind (fun k => coeff k H)
      (by
        have e : PowerSeries.mk (fun k => coeff k H) = H := PowerSeries.ext fun k => coeff_mk _ _
        rw [e, HU])
      (p := p) (sD'.symm ▸ hp) p0
    exact this
  have φh : ∀ k, φ0 (hPos k) = coeff k H := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h1 := congrArg constantCoeff HU
      rw [map_mul, constantCoeff_mk, constantCoeff_mk, u'0, v'0, mul_one] at h1
      rw [hPos_zero, map_one, coeff_zero_eq_constantCoeff_apply, h1]
    · rw [hPos, dite_eq_left hk]
      exact MvPolynomial.aeval_X _ _
  have H0 : PowerSeries.mk (fun k => φ0 (hPos k)) = H :=
    PowerSeries.ext fun k => by rw [coeff_mk, φh]
  set U1 : PowerSeries HField := mk (fun i => if i < M then coeff i (S * mk u') else 0) with hU1d
  set S0 : PowerSeries HField := U1 * (mk u')⁻¹ with hS0d
  have hS0 : S0 * mk u' = U1 := by
    rw [hS0d, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
    rw [constantCoeff_mk, u'0]
    exact one_ne_zero
  have U1S : (PowerSeries.X : PowerSeries HField) ^ M ∣ U1 - S * mk u' := by
    refine X_pow_dvd_iff.2 fun n hn => ?_
    rw [map_sub, hU1d, coeff_mk, ite_eq_left hn, sub_self]
  have S0S : ∀ n < M, coeff n S0 = coeff n S := by
    intro n hn
    have h1 : (PowerSeries.X : PowerSeries HField) ^ M ∣ (S0 - S) * mk u' := by
      rw [sub_mul, hS0]; exact U1S
    have h2 : mk u' * (mk u')⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, u'0]; exact one_ne_zero)
    have h3 := h1.mul_right (mk u')⁻¹
    rw [mul_assoc, h2, mul_one] at h3
    have := X_pow_dvd_iff.1 h3 n hn
    rwa [map_sub, sub_eq_zero] at this
  -- the two parts of the signal
  set uB : PowerSeries HField := mk (fun i => if i ∈ B then uA hD i else 0) with huB
  have split : mk u' = mk (uA hD) - uB := by
    ext n
    simp only [map_sub, coeff_mk, hu', huB]
    split_ifs <;> simp
  have vsplit : mk v' = mk (vA hD) + uB := by
    ext n
    simp only [map_add, coeff_mk, hv', huB]
  have SB : ∀ j ≤ M, M - j ∉ B → coeff j (S * uB) = 0 := by
    intro j hj h
    rw [← hsep j hj h]
    have e1 : coeff j (S * uB) = ∑ i ∈ range (j + 1), coeff (j - i) S * coeff i uB := by
      rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [e1, sum_range_supported (C := B) S (fun i => coeff i uB) (fun i hi => by
      rw [huB, coeff_mk, ite_eq_right hi])]
    refine sum_congr rfl fun i hi => ?_
    rw [huB, coeff_mk, ite_eq_left (mem_filter.1 hi).1]
  have SD : S * mk (uA hD) = mk (uA hE) := ratio_mul hD hE
  have SV : S * mk (vA hD) = mk (vA hE) := by rw [mk_vA, mk_vA, ← SD]; ring
  have eturn : ∀ (l : Label) (n : ℕ), n ≤ M → bit E l n = 1 - bit D l.swap (M - n) := by
    intro l n hn
    rw [bit_eq_of_isTranslate (isConnectedSkew_rotate hD) turn l (by rwa [span_rotate]),
      bit_rotate hD hn]
  have sR : span (rotate D') = M := by rw [span_rotate, sD']
  have erot : ∀ (l : Label) (n : ℕ), n ≤ M → bit (rotate D') l n = 1 - bit D' l.swap (M - n) := by
    intro l n hn
    rw [bit_rotate hD' (sD'.symm ▸ hn), sD']
  have topY : bit D' .Y M = 0 := by rw [← sD']; exact bit_span hD' _
  have topX : bit D' .X M = 0 := by rw [← sD']; exact bit_span hD' _
  -- the second signal of the turn vanishes where it should
  have SVz : ∀ n < M, bit (rotate D') .X n = 0 → coeff n (S * mk v') = 0 := by
    intro n hn h
    rw [erot .X n hn.le] at h
    change 1 - bit D' .Y (M - n) = 0 at h
    have aM : M - n < M := by
      refine lt_of_le_of_ne (Nat.sub_le _ _) fun c => ?_
      rw [c, topY] at h
      omega
    rw [movedY _ aM] at h
    split_ifs at h with m
    · omega
    have vE0 : vA hE n = 0 := by
      refine vz E hE n (by omega) ?_
      rw [eturn .X n hn.le]
      exact h
    rw [vsplit, mul_add, SV, map_add, coeff_mk, vE0, zero_add, SB n hn.le m]
  -- representations
  have ιD : ∀ (C : Diagram) (hC : IsConnectedSkew C) (T : Seats C) (n : ℕ), uA hC n
      = algebraMap Lambda HField (num T n) / algebraMap Lambda HField T.properDet :=
    fun C hC T n => by rw [uA_eq_input hC T, input_eq_num]
  have repC : ∀ (C : Diagram) (hC : IsConnectedSkew C), span C = M → ∀ a : ℕ → HField,
      (∀ k, k ∉ boundaryY C → a k = 0) → a 0 = 1 →
      (∀ k ∈ boundaryX C, k ≠ span C → ∑ m ∈ range (k + 1), φ0 (hPos (k - m)) * a m = 0) →
      ∀ i, ∀ p ∈ MvPolynomial.supported ℚ (lettersBelow (span D')),
        ∀ q ∈ MvPolynomial.supported ℚ (lettersBelow (span D')), q ≠ 0 →
        uA hC i = algebraMap Lambda HField p / algebraMap Lambda HField q →
        a i = φ0 p / φ0 q := by
    intro C hC sC a sup a0 test i p hp q hq q0 h
    obtain ⟨T⟩ := nonempty_seats hC
    have detV : T.properDet ∈ MvPolynomial.supported ℚ (lettersBelow M) := sC ▸ T.properDet_mem
    have numV : num T i ∈ MvPolynomial.supported ℚ (lettersBelow M) := sC ▸ num_mem T i
    have δ0 := hφ0 _ detV T.properDet_ne_zero
    exact rep_transfer (M := M) hφ0 numV detV T.properDet_ne_zero (sD' ▸ hp) (sD' ▸ hq) q0
      (ιD C hC T i) (specialize_input T φ0 δ0 sup a0 test i) h
  have conv : ∀ (a : ℕ → HField) (k : ℕ), ∑ m ∈ range (k + 1), φ0 (hPos (k - m)) * a m
      = coeff k (H * mk a) := by
    intro a k
    rw [mul_comm H, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_congr rfl fun n _ => by rw [φh, coeff_mk, mul_comm]
  have hU0 := repC D' hD' sD' u' (fun k hk => by
      rcases lt_or_ge k M with h | h
      · exact u'z k h (inY D' hD' k (by omega) hk)
      · simp only [hu']
        split_ifs
        · rfl
        exact uA_of_le hD h) u'0 (fun k hk hkM => by
      have kM : k < M := by
        have := (inX D' k hk).1
        omega
      rw [conv, HU, coeff_mk]
      exact v'z k kM (inX D' k hk).2)
  have hU1 := repC (rotate D') (isConnectedSkew_rotate hD') sR (fun i => coeff i U1)
    (fun k hk => by
      simp only [hU1d, coeff_mk]
      split_ifs with h
      swap
      · rfl
      have b0 := inY (rotate D') (isConnectedSkew_rotate hD') k (by omega) hk
      rw [erot .Y k h.le] at b0
      change 1 - bit D' .X (M - k) = 0 at b0
      have aM : M - k < M := by
        refine lt_of_le_of_ne (Nat.sub_le _ _) fun c => ?_
        rw [c, topX] at b0
        omega
      by_cases m : M - k ∈ B
      · have := hrest _ m
        rwa [show M - (M - k) = k by omega] at this
      rw [movedX _ aM, ite_eq_right m] at b0
      have uE0 : uA hE k = 0 := by
        refine uz E hE k (by omega) ?_
        rw [eturn .Y k h.le]
        exact b0
      rw [split, mul_sub, SD, map_sub, coeff_mk, uE0, SB k h.le m, sub_zero])
    (by
      rw [hU1d, coeff_mk, ite_eq_left M0, coeff_zero_eq_constantCoeff_apply, map_mul, hS,
        ← coeff_zero_eq_constantCoeff_apply (ratio hD hE), constantCoeff_ratio, one_mul,
        constantCoeff_mk, u'0])
    (fun k hk hkM => by
      have kM : k < M := by
        have := (inX (rotate D') k hk).1
        omega
      have h1 := X_pow_dvd_iff.1 (U1S.mul_left H) k kM
      rw [mul_sub, map_sub, sub_eq_zero] at h1
      have e : PowerSeries.mk (fun i => coeff i U1) = U1 := PowerSeries.ext fun i => coeff_mk _ _
      rw [conv, e, h1, mul_left_comm, HU]
      exact SVz k kM (inX (rotate D') k hk).2)
  refine ⟨D', hD', φ0, mk u', U1, S0, sD', movedY, movedX, sD'.symm ▸ hφ0,
    fun i p hp q hq q0 h => ?_, hU1, hS0, S0S, fun n _ => ?_, fun n hn h => ?_⟩
  · rw [coeff_mk]
    exact hU0 i p hp q hq q0 h
  · rw [H0, HU, coeff_mk]
  · rw [H0, HU]
    have h1 : (PowerSeries.X : PowerSeries HField) ^ M ∣ (S0 - S) * mk v' :=
      Dvd.dvd.mul_right (X_pow_dvd_iff.2 fun i hi => by rw [map_sub, S0S i hi, sub_self]) _
    have := X_pow_dvd_iff.1 h1 n hn
    rw [sub_mul, map_sub, sub_eq_zero] at this
    rw [this]
    exact SVz n hn h

/-- **`lem:rectangular-turn`.**  `D → E` is a turn of span `m` with multiplier `S`, the source
having first port `A + B` and second port `F`; `B` is disjoint from `F` and contains neither end.
If `S` carries `B` separately into its reflection and the rest of the first port into the
complement of that reflection, then `B` is reflection invariant, closed under every fitting step of
`S`, and `S` carries the coordinate space on `B` into itself. -/
theorem rectangular_turn (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur D = cellSchur E) (turn : IsTranslate (rotate D) E) (B : Finset ℕ)
    (hB : ∀ b ∈ B, 0 < b ∧ b < span D ∧ bit D .Y b = 1 ∧ bit D .X b = 0)
    (hsep : ∀ j ≤ span D, span D - j ∉ B →
      ∑ i ∈ B.filter (· ≤ j), coeff (j - i) (ratio hD hE) * uA hD i = 0)
    (hrest : ∀ b ∈ B, coeff (span D - b)
      (ratio hD hE * mk (fun i => if i ∈ B then 0 else uA hD i)) = 0) :
    (∀ b ∈ B, span D - b ∈ B) ∧
      (∀ b ∈ B, ∀ s, coeff s (ratio hD hE) ≠ 0 → b + s ≤ span D → b + s ∈ B) ∧
      (∀ b ∈ B, ∀ s, coeff s (ratio hD hE) ≠ 0 → s ≤ b → b - s ∈ B) ∧
      (∀ b ∈ B, ∀ x ≤ span D, x ∉ B →
        turnHankel (fun n => coeff n (ratio hD hE)) (span D) x b = 0) ∧
      (∀ a c : ℕ → HField,
        (∀ f ∈ (range (span D)).filter (fun i => bit D .X i = 1),
          ∑ i ∈ ((range (span D)).filter fun i => bit D .Y i = 1) \ B,
              turnHankel (fun n => coeff n (ratio hD hE)) (span D) f i * a i
            + ∑ i ∈ B, turnHankel (fun n => coeff n (ratio hD hE)) (span D) f i * c i = 0) →
        ∀ x ≤ span D, x ∉ B →
          ∑ i ∈ B, turnHankel (fun n => coeff n (ratio hD hE)) (span D) x i * c i = 0) ∧
      (∀ g : ℕ → HField,
        (∀ a ∈ ((range (span D)).filter fun i => bit D .Y i = 1) \ B,
          ∑ f ∈ (range (span D)).filter (fun i => bit D .X i = 1),
            turnHankel (fun n => coeff n (ratio hD hE)) (span D) a f * g f = 0) →
        ∀ b ∈ B, ∑ f ∈ (range (span D)).filter (fun i => bit D .X i = 1),
          turnHankel (fun n => coeff n (ratio hD hE)) (span D) b f * g f = 0) := by
  classical
  set M := span D with hM
  have M0 : 0 < M := span_pos hD
  set S := ratio hD hE with hS
  set F := (range M).filter fun i => bit D .X i = 1 with hF
  set A := ((range M).filter fun i => bit D .Y i = 1) \ B with hA
  have sE : span E = M := (coequal_invariants hD hE co).1.symm
  have bit0 : ∀ l, bit D l 0 = 1 := fun l => bit_zero D l
  have B0 : 0 ∉ B := fun c => (hB 0 c).1.ne' rfl
  have A0 : 0 ∈ A := mem_sdiff.2 ⟨mem_filter.2 ⟨mem_range.2 M0, bit0 _⟩, B0⟩
  have F0 : 0 ∈ F := mem_filter.2 ⟨mem_range.2 M0, bit0 _⟩
  have AB : Disjoint A B := sdiff_disjoint
  have bin : ∀ (C : Diagram) (hC : IsConnectedSkew C) (n : ℕ), n ≤ span C →
      (bit C .X n = 0 ∨ bit C .X n = 1) ∧ (bit C .Y n = 0 ∨ bit C .Y n = 1) := by
    intro C hC n hn
    have := (closedWord_wordX_wordY hC).binary_le hn
    simp only [bit, SkewRestorationClock.Words.support]
    omega
  have uz : ∀ (C : Diagram) (hC : IsConnectedSkew C) (n : ℕ), n < span C → bit C .Y n = 0 →
      uA hC n = 0 := by
    intro C hC n hn h
    refine (isInput_uA hC).support n fun c => ?_
    have := (mem_filter.1 c).2
    simp only [bit, SkewRestorationClock.Words.support] at h
    omega
  have vz : ∀ (C : Diagram) (hC : IsConnectedSkew C) (n : ℕ), n < span C → bit C .X n = 0 →
      vA hC n = 0 := by
    intro C hC n hn h
    refine vA_test hC (mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩) hn.ne
    simp only [bit, SkewRestorationClock.Words.support] at h
    omega
  have h1 : ∀ a c : ℕ → HField,
      (∀ f ∈ F, ∑ i ∈ A, turnHankel (fun n => coeff n S) M f i * a i
        + ∑ i ∈ B, turnHankel (fun n => coeff n S) M f i * c i = 0) →
      ∀ x ≤ M, x ∉ B → ∑ i ∈ B, turnHankel (fun n => coeff n S) M x i * c i = 0 := by
    intro a c heq x hx hxB
    set w0 : ℕ → HField := fun i => if i ∈ A then a i else if i ∈ B then c i else 0 with hw0
    set wY : ℕ → HField := fun i => if i < M then w0 i - a 0 * uA hD i else 0 with hwY
    have key := separate_transport (w := fun l => match l with | .X => 0 | .Y => wY)
      hD hE co B (fun i hi => (hB i hi).2.1) .Y (j := M - x) (Nat.sub_le _ _) (Or.inr B0)
      (hsep _ (Nat.sub_le _ _) (by rwa [Nat.sub_sub_self hx]))
      (fun l i hi h => by
        cases l
        · rfl
        have iA : i ∉ A := fun m => by
          have := (mem_filter.1 (mem_sdiff.1 m).1).2
          omega
        have iB : i ∉ B := fun m => by
          have := (hB i m).2.2.1
          omega
        simp only [hwY, hw0, ite_eq_left (show i < M by omega), ite_eq_right iA, ite_eq_right iB,
          uz D hD i hi h, mul_zero, sub_zero])
      (fun l => by
        cases l
        · rfl
        simp only [hwY, hw0, ite_eq_left M0, ite_eq_left A0, uA_zero, mul_one, sub_self])
      (fun l n hn h => by
        cases l
        · have : mk (fun i => if i < M then (0 : ℕ → HField) i else 0) = 0 := by
            ext i; simp
          rw [← hM, this, mul_zero, map_zero]
        rw [turn_bit hD turn .Y (by omega)] at h
        change 1 - bit D .X (M - n) = 0 at h
        have fF : M - n ∈ F := by
          have b1 : bit D .X (M - n) = 1 := by omega
          refine mem_filter.2 ⟨mem_range.2 (lt_of_le_of_ne (Nat.sub_le _ _) fun c' => ?_), b1⟩
          rw [c', hM, bit_span hD] at b1
          omega
        have uE0 : uA hE n = 0 := by
          refine uz E hE n (by omega) ?_
          rw [turn_bit hD turn .Y (by omega)]
          exact h
        change coeff n (S * mk (fun i => if i < M then wY i else 0)) = 0
        rw [coeff_mul_trunc S hn]
        have e1 : ∑ i ∈ range (n + 1), coeff (n - i) S * wY i
            = ∑ i ∈ range (n + 1), coeff (n - i) S * w0 i
              - a 0 * coeff n (S * mk (uA hD)) := by
          rw [mul_comm S, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi
          simp only [hwY, ite_eq_left (show i < M by omega), coeff_mk]
          ring
        rw [e1, ratio_mul, coeff_mk, uE0, mul_zero, sub_zero,
          sum_range_supported (C := A ∪ B) S w0 (fun i hi => by
            rw [mem_union, not_or] at hi
            simp only [hw0, ite_eq_right hi.1, ite_eq_right hi.2])]
        have e2 : M - (M - n) = n := by omega
        have h2 := heq _ fF
        rw [sum_turnHankel S (Nat.sub_le _ _), sum_turnHankel S (Nat.sub_le _ _), e2] at h2
        rw [filter_union, sum_union (disjoint_filter_filter AB), ← h2]
        congr 1
        · exact sum_congr rfl fun i hi => by
            simp only [hw0, ite_eq_left (mem_filter.1 hi).1]
        · refine sum_congr rfl fun i hi => ?_
          have iB := (mem_filter.1 hi).1
          simp only [hw0, ite_eq_right (disjoint_right.1 AB iB), ite_eq_left iB])
    rw [sum_turnHankel S hx]
    have e : ∑ i ∈ B.filter (· ≤ M - x), coeff (M - x - i) S * wY i
        = ∑ i ∈ B.filter (· ≤ M - x), coeff (M - x - i) S * c i
          - a 0 * ∑ i ∈ B.filter (· ≤ M - x), coeff (M - x - i) S * uA hD i := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have iB := (mem_filter.1 hi).1
      simp only [hwY, hw0, ite_eq_left (hB i iB).2.1, ite_eq_right (disjoint_right.1 AB iB),
        ite_eq_left iB]
      ring
    change ∑ i ∈ B.filter (· ≤ M - x), coeff (M - x - i) S * wY i = 0 at key
    rwa [e, hsep _ (Nat.sub_le _ _) (by rwa [Nat.sub_sub_self hx]), mul_zero, sub_zero] at key
  have h2 : ∀ g : ℕ → HField,
      (∀ a ∈ A, ∑ f ∈ F, turnHankel (fun n => coeff n S) M a f * g f = 0) →
      ∀ b ∈ B, ∑ f ∈ F, turnHankel (fun n => coeff n S) M b f * g f = 0 := by
    intro g heq b hb
    obtain ⟨b0, bM, -, -⟩ := hB b hb
    obtain ⟨D', hD', φ0, U0, U1, S0, sD', movedY, movedX, hφ0, hU0, hU1, hS0, S0S, Vv, SVz⟩ :=
      second_placement hD hE co turn B hB hsep hrest
    rw [← hM] at sD' movedY movedX S0S Vv SVz
    rw [← hS] at S0S
    have co' : cellSchur D' = cellSchur (rotate D') := (cellSchur_rotate D').symm
    obtain ⟨V0, hV0⟩ : ∃ W : PowerSeries HField,
        W = PowerSeries.mk (fun k => φ0 (hPos k)) * U0 := ⟨_, rfl⟩
    rw [← hV0] at SVz
    simp only [← hV0] at Vv
    have v0 : coeff 0 V0 = 1 := by
      rw [Vv 0 M0, ite_eq_right B0, vA_zero, add_zero]
    set g1 : ℕ → HField := fun i => if i ∈ F then g i else 0 with hg1
    set wX : ℕ → HField := fun i => if i < M then g1 i - g 0 * coeff i V0 else 0 with hwX
    have Fsub : ∀ i ∈ F, i < span D' := fun i hi => sD'.symm ▸ mem_range.1 (mem_filter.1 hi).1
    have sm : ∀ i ≤ M - b, coeff (M - b - i) S0 = coeff (M - b - i) S := fun i _ =>
      S0S _ (by omega)
    have vF : ∀ i ∈ F, coeff i V0 = vA hD i := by
      intro i hi
      have iB : i ∉ B := fun c => by
        have := (hB i c).2.2.2
        rw [(mem_filter.1 hi).2] at this
        omega
      rw [Vv i (mem_range.1 (mem_filter.1 hi).1), ite_eq_right iB, add_zero]
    have zero' : ∑ i ∈ F.filter (· ≤ M - b), coeff (M - b - i) S0 * coeff i V0 = 0 := by
      have e1 : ∑ i ∈ F.filter (· ≤ M - b), coeff (M - b - i) S0 * coeff i V0
          = ∑ i ∈ F.filter (· ≤ M - b), coeff (M - b - i) S * vA hD i :=
        sum_congr rfl fun i hi => by
          rw [sm i (mem_filter.1 hi).2, vF i (mem_filter.1 hi).1]
      have vE0 : vA hE (M - b) = 0 := by
        refine vz E hE _ (by omega) ?_
        rw [turn_bit hD turn .X (by omega)]
        change 1 - bit D .Y (M - (M - b)) = 0
        rw [show M - (M - b) = b by omega, (hB b hb).2.2.1, sub_self]
      have e2 : coeff (M - b) (S * mk (vA hD))
          = ∑ i ∈ F.filter (· ≤ M - b), coeff (M - b - i) S * vA hD i := by
        rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          ← sum_range_supported (C := F) (n := M - b) S (fun i => if i < M then vA hD i else 0)
            (fun i hi => ?_) |>.trans (sum_congr rfl fun i hi => by
              rw [ite_eq_left (mem_range.1 (mem_filter.1 (mem_filter.1 hi).1).1)])]
        · refine sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi
          rw [coeff_mk, ite_eq_left (show i < M by omega), mul_comm]
        · split_ifs with iM
          swap
          · rfl
          refine vz D hD i iM ?_
          rcases (bin D hD i iM.le).1 with c | c
          · exact c
          exact absurd (mem_filter.2 ⟨mem_range.2 iM, c⟩) hi
      rw [e1, ← e2, ratio_mul_vA, coeff_mk, vE0]
    have key := separate_transport_at (w := fun l => match l with | .X => wX | .Y => 0)
      hD' (isConnectedSkew_rotate hD') co' φ0 hφ0 U0 U1 S0 hU0 hU1 hS0 F Fsub .X (j := M - b)
      (by omega) (Or.inl (by omega)) (by
        change ∑ i ∈ F.filter (· ≤ M - b),
          coeff (M - b - i) S0 * coeff i (PowerSeries.mk (fun k => φ0 (hPos k)) * U0) = 0
        rw [← hV0]
        exact zero')
      (fun l i hi h => by
        cases l
        swap
        · rfl
        have iM : i < M := sD' ▸ hi
        have iB : i ∉ B := fun m => by
          rw [movedX i iM, ite_eq_left m] at h
          omega
        rw [movedX i iM, ite_eq_right iB] at h
        have iF : i ∉ F := fun m => by
          rw [(mem_filter.1 m).2] at h
          omega
        simp only [hwX, hg1, ite_eq_left iM, ite_eq_right iF, Vv i iM, ite_eq_right iB,
          vz D hD i iM h, add_zero, mul_zero, sub_zero])
      (fun l => by
        cases l
        swap
        · rfl
        simp only [hwX, hg1, ite_eq_left M0, ite_eq_left F0, v0, mul_one, sub_self])
      (fun l n hn h => by
        rw [sD'] at hn
        cases l
        swap
        · have : mk (fun i => if i < span D' then (0 : ℕ → HField) i else 0) = 0 := by
            ext i; simp
          rw [this, mul_zero, map_zero]
        have h' := h
        rw [bit_rotate hD' (by omega), sD'] at h'
        change 1 - bit D' .Y (M - n) = 0 at h'
        have aM : M - n < M := by
          refine lt_of_le_of_ne (Nat.sub_le _ _) fun c' => ?_
          rw [c', ← sD', bit_span hD'] at h'
          omega
        have aA : M - n ∈ A := by
          rw [movedY _ aM] at h'
          split_ifs at h' with m
          · omega
          exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_range.2 aM, by omega⟩, m⟩
        have vE0 : coeff n (S0 * V0) = 0 := SVz n hn h
        change coeff n (S0 * mk (fun i => if i < span D' then wX i else 0)) = 0
        rw [sD', coeff_mul_trunc S0 hn]
        have e1 : ∑ i ∈ range (n + 1), coeff (n - i) S0 * wX i
            = ∑ i ∈ range (n + 1), coeff (n - i) S0 * g1 i - g 0 * coeff n (S0 * V0) := by
          rw [mul_comm S0 V0, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi
          simp only [hwX, ite_eq_left (show i < M by omega)]
          ring
        rw [e1, vE0, mul_zero, sub_zero, sum_range_supported (C := F) S0 g1 (fun i hi => by
          simp only [hg1, ite_eq_right hi])]
        have e2 : M - (M - n) = n := by omega
        have h3 := heq _ aA
        rw [sum_turnHankel S (Nat.sub_le _ _), e2] at h3
        rw [← h3]
        refine sum_congr rfl fun i hi => ?_
        rw [S0S _ (by omega)]
        simp only [hg1, ite_eq_left (mem_filter.1 hi).1])
    rw [sum_turnHankel S bM.le]
    have e : ∑ i ∈ F.filter (· ≤ M - b), coeff (M - b - i) S0 * wX i
        = ∑ i ∈ F.filter (· ≤ M - b), coeff (M - b - i) S * g i
          - g 0 * ∑ i ∈ F.filter (· ≤ M - b), coeff (M - b - i) S0 * coeff i V0 := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_filter] at hi
      have iM := mem_range.1 (mem_filter.1 hi.1).1
      simp only [hwX, hg1, ite_eq_left iM, ite_eq_left hi.1, sm i hi.2]
      ring
    change ∑ i ∈ F.filter (· ≤ M - b), coeff (M - b - i) S0 * wX i = 0 at key
    rwa [e, zero', mul_zero, sub_zero] at key
  have SB : coeff 0 S ≠ 0 := by
    rw [hS, constantCoeff_ratio]
    exact one_ne_zero
  obtain ⟨refl, fwd, bwd⟩ := rectangular_turn_closed (fun n => coeff n S) SB A B F
    (fun b hb => (hB b hb).2.1.le) h1 h2
  refine ⟨refl, fwd, bwd, fun b hb x hx hxB => ?_, h1, h2⟩
  unfold turnHankel
  split_ifs with hxb
  swap
  · rfl
  by_contra c
  have mem := fwd b hb _ c (show b + (M - x - b) ≤ M by omega)
  have := refl _ mem
  rw [show M - (b + (M - x - b)) = x by omega] at this
  exact hxB this

/-- **`lem:rectangular-turn` against `lem:primitive-graph`**: on a primitive turn of span `m` with
`2 m ≤ N` the separately carried set is empty.  Under `E_{<N}` and the three cited statements. -/
theorem rectangular_turn_primitive (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ} (hN : OrientedBelow N)
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) (co : cellSchur D = cellSchur E)
    (hne : ¬IsTranslate D E) (prim : gridDivisor hD hE = 1) (hsp : 2 * span D ≤ N)
    (turn : IsTranslate (rotate D) E) (B : Finset ℕ)
    (hB : ∀ b ∈ B, 0 < b ∧ b < span D ∧ bit D .Y b = 1 ∧ bit D .X b = 0)
    (hsep : ∀ j ≤ span D, span D - j ∉ B →
      ∑ i ∈ B.filter (· ≤ j), coeff (j - i) (ratio hD hE) * uA hD i = 0)
    (hrest : ∀ b ∈ B, coeff (span D - b)
      (ratio hD hE * mk (fun i => if i ∈ B then 0 else uA hD i)) = 0) : B = ∅ := by
  classical
  obtain ⟨-, -, -, -, h1, h2⟩ := rectangular_turn hD hE co turn B hB hsep hrest
  refine rectangular_turn_eq_empty (fun n => coeff n (ratio hD hE)) ?_ _ B _ (gridSteps hD hE)
    (fun s hs => ?_) (stepConnected hP hfix hfaith hN hD hE co hne prim hsp).2
    (fun b hb => (hB b hb).2.1.le) (fun c => (hB 0 c).1.ne' rfl) h1 h2
  · change coeff 0 (ratio hD hE) ≠ 0
    rw [constantCoeff_ratio]
    exact one_ne_zero
  · simp only [gridSteps, mem_filter] at hs
    exact hs.2

/-- **Onto** (`lem:rectangular-turn`).  On a reflection invariant set the Hankel block of a
multiplier with unit head is surjective, so the coordinate space on `B` is carried onto itself. -/
theorem turnHankel_surjective (S : ℕ → HField) (S0 : S 0 ≠ 0) {m : ℕ} (B : Finset ℕ)
    (hB : ∀ b ∈ B, b ≤ m) (refl : ∀ b ∈ B, m - b ∈ B) (v : ℕ → HField) :
    ∃ c : ℕ → HField, ∀ x ∈ B, ∑ b ∈ B, turnHankel S m x b * c b = v x := by
  classical
  set T : (B → HField) →ₗ[HField] (B → HField) :=
    Matrix.mulVecLin (Matrix.of fun (x b : B) => turnHankel S m x b) with hT
  have inj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun c hc => ?_
    by_contra ne
    obtain ⟨b1, hb1⟩ := Function.ne_iff.1 ne
    obtain ⟨b0, hb0, least⟩ := exists_min_image (univ.filter fun b => c b ≠ 0) (fun b : B => b.1)
      ⟨b1, mem_filter.2 ⟨mem_univ _, hb1⟩⟩
    have c0 := (mem_filter.1 hb0).2
    have le := hB _ b0.2
    have h := congrFun hc ⟨m - b0.1, refl _ b0.2⟩
    rw [hT, Matrix.mulVecLin_apply] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
    rw [sum_eq_single b0] at h
    · rw [turnHankel, ite_eq_left (show m - b0.1 + b0.1 ≤ m by omega),
        show m - (m - b0.1) - b0.1 = 0 by omega] at h
      exact c0 ((mul_eq_zero.1 h).resolve_left S0)
    · intro b _ ne'
      by_cases z : c b = 0
      · rw [z, mul_zero]
      have h1 := least b (mem_filter.2 ⟨mem_univ _, z⟩)
      have h2 : b0.1 < b.1 := lt_of_le_of_ne h1 fun e => ne' (Subtype.ext e.symm)
      rw [turnHankel, ite_eq_right (show ¬m - b0.1 + b.1 ≤ m by omega), zero_mul]
    · exact fun h' => absurd (mem_univ _) h'
  obtain ⟨c, hc⟩ := LinearMap.surjective_of_injective inj (fun x => v x.1)
  refine ⟨fun b => if h : b ∈ B then c ⟨b, h⟩ else 0, fun x hx => ?_⟩
  have h := congrFun hc ⟨x, hx⟩
  rw [hT, Matrix.mulVecLin_apply] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at h
  rw [← h, ← sum_coe_sort B]
  exact sum_congr rfl fun b _ => by simp only [dite_eq_left b.2]

end SkewExistenceAyb.Grids
