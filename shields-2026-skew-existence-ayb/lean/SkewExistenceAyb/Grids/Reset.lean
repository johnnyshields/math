/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Doubling
import SkewExistenceAyb.Boundary.CutWindowBridge

/-!
# The reset of the source

The last step of the increment assertion of `lem:primitive-graph`.  If a series `d` starting at
degree `s` carries the two signals of a connected diagram `C` into its supports strictly between
`s` and the span, then the words of `C` after `s`, with a unit rise at `s`, are those of a connected
diagram of the remaining span, whose signals are the shifted products and whose monic is read at
the span of `C`.

**Differs from the paper's route.**  The old height at `s` is seen to be one from the monic of the
first closing of the reset word, rather than from the singularity of a determinant.
-/

open private specialize_input num input_eq_num from SkewExistenceAyb.Induction.Quotient

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

variable {C R : Diagram}

/-- The monic of a connected diagram is its top letter plus a fraction in the letters below. -/
theorem vA_span_eq_letter_add (hR : IsConnectedSkew R) :
    ∃ n d : Lambda, n ∈ MvPolynomial.supported ℚ (lettersBelow (span R)) ∧
      d ∈ MvPolynomial.supported ℚ (lettersBelow (span R)) ∧ d ≠ 0 ∧
      vA hR (span R) = hK (span R)
        + algebraMap Lambda HField n / algebraMap Lambda HField d := by
  classical
  obtain ⟨T⟩ := nonempty_seats hR
  set M := span R with hM
  have M0 : 0 < M := span_pos hR
  set ι := algebraMap Lambda HField with hι
  have hPosV : ∀ k < M, hPos k ∈ MvPolynomial.supported ℚ (lettersBelow M) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · rw [hPos_zero]; exact one_mem _
    · rw [hPos, dite_eq_left k0]
      exact MvPolynomial.X_mem_supported.2 (show (⟨k, k0⟩ : ℕ+) ∈ lettersBelow M from hk)
  set N : Lambda := ∑ j ∈ Ico 1 M, hPos (M - j) * clearedNum T j with hN
  refine ⟨N, T.properDet, sum_mem fun j hj => ?_, T.properDet_mem, T.properDet_ne_zero, ?_⟩
  · have := mem_Ico.1 hj
    exact mul_mem (hPosV _ (by omega)) (clearedNum_mem T j)
  have e := congrArg (coeff M) (mk_vA hR)
  rw [coeff_mk, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e
  simp only [coeff_mk] at e
  rw [e, ← sum_range_reflect (fun k => hK k * uA hR (M - k)) (M + 1)]
  have e2 : ∀ j ∈ range (M + 1), hK (M + 1 - 1 - j) * uA hR (M - (M + 1 - 1 - j))
      = hK (M - j) * uA hR j := by
    intro j hj
    rw [mem_range] at hj
    rw [show M + 1 - 1 - j = M - j by omega, show M - (M - j) = j by omega]
  have h0 : hK 0 = 1 := by
    change ι (hPos 0) = 1
    rw [hPos_zero, map_one]
  rw [sum_congr rfl e2, sum_range_succ, uA_of_le hR le_rfl, mul_zero, add_zero,
    Finset.range_eq_Ico, sum_eq_sum_Ico_succ_bot M0, Nat.sub_zero, uA_zero, mul_one, hN, map_sum,
    sum_div]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, uA_eq_cleared hR T j, mul_div_assoc]
  rfl

/-- A top letter is not minus a fraction in the letters below it, twice over. -/
theorem two_letter_add_ne_zero {k : ℕ} (k0 : 0 < k) {n d n' d' : Lambda}
    (hn : n ∈ MvPolynomial.supported ℚ (lettersBelow k))
    (hd : d ∈ MvPolynomial.supported ℚ (lettersBelow k)) (d0 : d ≠ 0)
    (hn' : n' ∈ MvPolynomial.supported ℚ (lettersBelow k))
    (hd' : d' ∈ MvPolynomial.supported ℚ (lettersBelow k)) (d0' : d' ≠ 0) :
    hK k + algebraMap Lambda HField n / algebraMap Lambda HField d
      + (hK k + algebraMap Lambda HField n' / algebraMap Lambda HField d') ≠ 0 := by
  intro h
  set ι := algebraMap Lambda HField with hι
  have ιinj : Function.Injective ι := IsFractionRing.injective Lambda HField
  have ι0 : ∀ q : Lambda, q ≠ 0 → ι q ≠ 0 := fun q h => (map_ne_zero_iff ι ιinj).2 h
  set x : Lambda := MvPolynomial.X ⟨k, k0⟩ with hx
  have hk : hK k = ι x := by
    have : hPos k = x := by
      rw [hPos, dite_eq_left k0]
    rw [← this]
    rfl
  have e : x * (d * d') * 2 + (n * d' + n' * d) = 0 := by
    refine ιinj ?_
    rw [map_zero]
    have h1 := congrArg (· * (ι d * ι d')) h
    rw [hk, zero_mul] at h1
    have a := ι0 _ d0
    have b := ι0 _ d0'
    rw [← h1]
    simp only [map_add, map_mul, map_ofNat]
    field_simp
    ring
  -- evaluate the top letter at `0` and at `1`
  set ev : ℚ → Lambda →ₐ[ℚ] Lambda := fun c =>
    MvPolynomial.aeval (Function.update (fun i => MvPolynomial.X i) ⟨k, k0⟩ (MvPolynomial.C c))
    with hev
  have fixed : ∀ c, ∀ p ∈ MvPolynomial.supported ℚ (lettersBelow k), ev c p = p := by
    intro c p hp
    have : Set.EqOn (ev c) (AlgHom.id ℚ Lambda) (MvPolynomial.supported ℚ (lettersBelow k)) := by
      rw [MvPolynomial.supported_eq_adjoin_X]
      refine AlgHom.eqOn_adjoin_iff.2 ?_
      rintro y ⟨i, hi, rfl⟩
      have ne : i ≠ ⟨k, k0⟩ := fun c' => by
        rw [c'] at hi
        exact lt_irrefl k hi
      simp only [hev, MvPolynomial.aeval_X, Function.update_of_ne ne, AlgHom.id_apply]
    exact this hp
  have top : ∀ c, ev c x = MvPolynomial.C c := fun c => by
    simp only [hev]
    exact (MvPolynomial.aeval_X _ _).trans (Function.update_self _ _ _)
  have at_ : ∀ c, MvPolynomial.C c * (d * d') * 2 + (n * d' + n' * d) = 0 := fun c => by
    have h1 := congrArg (ev c) e
    rwa [map_add, map_mul, map_mul, map_add, map_mul, map_mul, map_mul, map_ofNat, map_zero, top,
      fixed c d hd, fixed c d' hd', fixed c n hn, fixed c n' hn'] at h1
  have h0 := at_ 0
  have h1 := at_ 1
  rw [map_zero, zero_mul, zero_mul, zero_add] at h0
  rw [map_one, one_mul, h0, add_zero] at h1
  exact mul_ne_zero (mul_ne_zero d0 d0') two_ne_zero h1

/-- A monic of a connected diagram is not zero. -/
theorem vA_span_ne_zero (hR : IsConnectedSkew R) : vA hR (span R) ≠ 0 := by
  intro h
  obtain ⟨n, d, hn, hd, d0, e⟩ := vA_span_eq_letter_add hR
  refine two_letter_add_ne_zero (span_pos hR) hn hd d0 hn hd d0 ?_
  rw [← e, h, add_zero]

/-- **The reset.** -/
theorem exists_reset (hC : IsConnectedSkew C) {s : ℕ} (sm : s < span C) (d : PowerSeries HField)
    (d0 : constantCoeff d = 1)
    (sup : ∀ l, ∀ j, 0 < j → s + j < span C → bit C l (s + j) = 0 →
      coeff j (d * mk (sig hC l)) = 0) :
    ∃ (R : Diagram) (hR : IsConnectedSkew R), span R = span C - s ∧
      vA hR (span R) = coeff (span C - s) (d * mk (vA hC))
        - coeff (span C - s) (d * mk (uA hC)) := by
  classical
  set m := span C with hm
  have cw := closedWord_wordX_wordY hC
  rw [← hm] at cw
  set X' : ℕ → ℤ := fun i => if i = 0 then 0 else wordX C (s + i) with hX'
  set Y' : ℕ → ℤ := fun i => if i = 0 then 1 else wordY C (s + i) with hY'
  set k := m - s with hk
  have k0 : 0 < k := by omega
  have ht : ∀ i, wordHeight X' Y' i
      = wordHeight (wordX C) (wordY C) (s + i) - wordHeight (wordX C) (wordY C) s + 1 := by
    intro i
    induction i with
    | zero => simp [wordHeight_zero, hX', hY']
    | succ i ih =>
      rw [wordHeight_succ, ih, show s + (i + 1) = s + i + 1 by ring,
        wordHeight_succ (wordX C) (wordY C) (s + i)]
      simp only [hX', hY', Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        show s + (i + 1) = s + i + 1 by ring]
      ring
  have binC : ∀ n ≤ m, (wordX C n = 0 ∨ wordX C n = 1) ∧ (wordY C n = 0 ∨ wordY C n = 1) :=
    fun n hn => cw.binary_le hn
  -- the first closing of the reset word
  have hsk : wordHeight X' Y' k ≤ 0 := by
    have h1 := cw.height_pos s sm
    rw [ht, show s + k = m by omega, cw.height_span]
    omega
  have ex : ∃ i, wordHeight X' Y' i ≤ 0 := ⟨k, hsk⟩
  set i0 := Nat.find ex with hi0
  have h0 : wordHeight X' Y' i0 ≤ 0 := Nat.find_spec ex
  have i0k : i0 ≤ k := Nat.find_min' ex hsk
  have start : wordHeight X' Y' 0 = 1 := by
    rw [ht, add_zero]
    ring
  have i00 : 0 < i0 := Nat.pos_of_ne_zero fun c => by
    rw [c, start] at h0
    omega
  have before : ∀ i < i0, 0 < wordHeight X' Y' i := fun i hi => not_le.1 (Nat.find_min ex hi)
  have close : wordHeight X' Y' i0 = 0 ∧ wordX C (s + i0) = 1 ∧ wordY C (s + i0) = 0 := by
    have h1 := before (i0 - 1) (by omega)
    have e : i0 = i0 - 1 + 1 := by omega
    have h2 : wordHeight X' Y' i0 = wordHeight X' Y' (i0 - 1) + (Y' i0 - X' i0) := by
      conv_lhs => rw [e, wordHeight_succ]
      rw [← e]
    have xe : X' i0 = wordX C (s + i0) := by simp only [hX', ite_eq_right i00.ne']
    have ye : Y' i0 = wordY C (s + i0) := by simp only [hY', ite_eq_right i00.ne']
    rw [xe, ye] at h2
    have b := binC (s + i0) (by omega)
    omega
  have closed : ClosedWord i0 X' Y' := by
    refine ⟨i00, ⟨by simp [hY'], by simp [hX']⟩, ?_, fun n hn hn2 => ?_, before, close.1⟩
    · simp only [hX', hY', ite_eq_right i00.ne']
      exact ⟨close.2.2, close.2.1⟩
    · simp only [hX', hY', ite_eq_right (by omega : n ≠ 0)]
      exact binC _ (by omega)
  obtain ⟨R, hR, sR, w, -⟩ := exists_connectedSkew_of_closedWord closed
  -- its signals
  set rY := d * mk (uA hC) with hrY
  set rX := d * mk (vA hC) with hrX
  have rXY : rX = mk hK * rY := by
    rw [hrX, hrY, mk_vA]
    ring
  have rY0 : coeff 0 rY = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, hrY, map_mul, d0, constantCoeff_mk, uA_zero, one_mul]
  have bits : ∀ l j, 0 < j → j ≤ i0 → bit R l j = bit C l (s + j) := by
    intro l j j0 hj
    have h := w j hj
    cases l <;> simp only [bit, SkewRestorationClock.Words.support, h.1, h.2, hX', hY',
      ite_eq_right j0.ne']
  have vanish : ∀ l j, 0 < j → j ≤ i0 → j < k → bit R l j = 0 →
      coeff j (d * mk (sig hC l)) = 0 := by
    intro l j j0 hj jk h
    exact sup l j j0 (by omega) (bits l j j0 hj ▸ h)
  set a : ℕ → HField := fun n => if n < i0 then coeff n rY else 0 with ha
  have aX : (PowerSeries.X : PowerSeries HField) ^ i0 ∣ mk a - rY := by
    refine X_pow_dvd_iff.2 fun n hn => ?_
    rw [map_sub, coeff_mk]
    simp only [ha, ite_eq_left hn, sub_self]
  obtain ⟨T⟩ := nonempty_seats hR
  set ι := algebraMap Lambda HField with hι
  have δ0 : ι T.properDet ≠ 0 := T.properDet_map_ne_zero
  have inR : ∀ n, a n = ι (num T n) / ι T.properDet := by
    refine specialize_input T ι δ0 (fun n hn => ?_) ?_ (fun n hn hne => ?_)
    · simp only [ha]
      split_ifs with h
      swap
      · rfl
      have n0 : n ≠ 0 := fun c => hn (mem_filter.2 ⟨mem_range.2 (by omega), by
        rw [c]
        exact (closedWord_wordX_wordY hR).cap_zero.1⟩)
      have b : bit R .Y n = 0 := by
        have := (closedWord_wordX_wordY hR).binary_le (k := n) (by omega)
        rcases this.2 with c | c
        · exact c
        exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), c⟩) hn
      exact vanish .Y n (Nat.pos_of_ne_zero n0) h.le (by omega) b
    · simp only [ha, ite_eq_left i00, rY0]
    · have le := mem_range.1 (mem_filter.1 hn).1
      have ni : n < i0 := by omega
      have b : bit R .X n = 0 := by
        have := (mem_filter.1 hn).2
        simp only [bit, SkewRestorationClock.Words.support]
        omega
      have n0 : n ≠ 0 := fun c => by
        rw [c] at b
        simp only [bit, SkewRestorationClock.Words.support,
          (closedWord_wordX_wordY hR).cap_zero.2] at b
        omega
      have e : ∑ j ∈ range (n + 1), ι (hPos (n - j)) * a j = coeff n (mk hK * mk a) := by
        rw [mul_comm (mk hK), PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine sum_congr rfl fun j _ => ?_
        rw [coeff_mk, coeff_mk, mul_comm]
        rfl
      have e2 : coeff n (mk hK * mk a) = coeff n rX := by
        have h1 := X_pow_dvd_iff.1 (aX.mul_left (mk hK)) n ni
        rw [mul_sub, map_sub, sub_eq_zero] at h1
        rw [h1, rXY]
      rw [e, e2]
      exact vanish .X n (Nat.pos_of_ne_zero n0) ni.le (by omega) b
  have uR : ∀ n, uA hR n = a n := fun n => by
    rw [inR, uA_eq_input hR T, input_eq_num]
  have vR : vA hR i0 = coeff i0 rX - coeff i0 rY := by
    have e1 : vA hR i0 = coeff i0 (mk hK * mk a) := by
      have e : mk (uA hR) = mk a := PowerSeries.ext fun n => by rw [coeff_mk, coeff_mk, uR]
      rw [← e, ← mk_vA, coeff_mk]
    have h1 : coeff i0 (mk hK * (mk a - rY)) = -coeff i0 rY := by
      have h2 : mk hK * (mk a - rY) = (mk a - rY) + (mk hK - 1) * (mk a - rY) := by ring
      have h3 : (PowerSeries.X : PowerSeries HField) ^ (i0 + 1) ∣ (mk hK - 1) * (mk a - rY) := by
        rw [pow_succ']
        refine mul_dvd_mul (X_dvd_iff.2 ?_) aX
        have : hK 0 = 1 := by
          change algebraMap Lambda HField (hPos 0) = 1
          rw [hPos_zero, map_one]
        rw [map_sub, map_one, constantCoeff_mk, this, sub_self]
      rw [h2, map_add, X_pow_dvd_iff.1 h3 i0 (Nat.lt_succ_self _), add_zero, map_sub, coeff_mk]
      simp only [ha, ite_eq_right (lt_irrefl i0), zero_sub]
    rw [e1, rXY]
    rw [mul_sub, map_sub] at h1
    linear_combination h1
  -- the first closing is at the end
  have ik : i0 = k := by
    refine le_antisymm i0k (not_lt.1 fun c => ?_)
    have bX : bit R .X i0 = 0 := by rw [← sR]; exact bit_span hR _
    have bY : bit R .Y i0 = 0 := by rw [← sR]; exact bit_span hR _
    refine vA_span_ne_zero hR ?_
    rw [sR, vR, hrX, hrY]
    change coeff i0 (d * mk (sig hC .X)) - coeff i0 (d * mk (sig hC .Y)) = 0
    rw [vanish .X i0 i00 le_rfl c bX, vanish .Y i0 i00 le_rfl c bY, sub_zero]
  refine ⟨R, hR, sR.trans ik, ?_⟩
  rw [sR, vR, ik]

end SkewExistenceAyb.Grids
