/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.PhaseCoords.NativeStatic
import SkewExistenceAyb.PhaseCoords.SortTransport

/-!
# The static derivatives kill the selected data

`subsec:phase-coordinates`: "the selected data determine `P`, `Q`, `b` by `lem:port-quotient`".

* `outer_killed`: the series of the outer read on the two port streams of a word is killed by every
  derivation which kills the ratio of the streams.
* `ratio_killed`: on a common template the multiplier `b` is killed by every derivation which kills
  the two port streams of the first word.
* `static_data_killed`: in the directions of a static slot, the static series are retimed and `b`
  and the normalized opposed port series `Q` are constants.
-/

open private num num_mem input_eq_num from SkewExistenceAyb.Induction.Quotient

namespace SkewExistenceAyb.PhaseCoords

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Domino
open SkewExistenceAyb.Grids SkewExistenceAyb.Induction
open MvPolynomial (supported supported_eq_adjoin_X)

section Field

variable {K : Type*} [Field K] (d : IntDeriv K)

theorem deriv_mul (a b : K) : d (a * b) = a * d b + b * d a := by
  have := d.leibniz a b
  rwa [smul_eq_mul, smul_eq_mul] at this

theorem deriv_mul_zero {a b : K} (ha : d a = 0) (hb : d b = 0) : d (a * b) = 0 := by
  rw [deriv_mul, ha, hb, mul_zero, mul_zero, add_zero]

theorem deriv_inv_zero {a : K} (h : d a = 0) : d a⁻¹ = 0 := by
  by_cases a0 : a = 0
  · rw [a0, inv_zero, map_zero]
  have h1 := congrArg d (mul_inv_cancel₀ a0)
  have d1 : d 1 = 0 := d.map_one_eq_zero
  rw [deriv_mul, h, mul_zero, add_zero, d1, mul_eq_zero] at h1
  exact h1.resolve_left a0

theorem deriv_div_zero {a b : K} (ha : d a = 0) (hb : d b = 0) : d (a / b) = 0 := by
  rw [div_eq_mul_inv]
  exact deriv_mul_zero d ha (deriv_inv_zero d hb)

theorem deriv_one : d (1 : K) = 0 := d.map_one_eq_zero

theorem deriv_intCast (n : ℤ) : d (n : K) = 0 := d.map_intCast n

theorem deriv_natCast (n : ℕ) : d (n : K) = 0 := d.map_natCast n

end Field

theorem deriv_ratCast (d : IntDeriv HField) (q : ℚ) : d (q : HField) = 0 := by
  rw [Rat.cast_def]
  exact deriv_div_zero d (deriv_intCast d _) (deriv_natCast d _)

/-- A derivation killing the images of the letters of `s` kills the image of every polynomial in
these letters. -/
theorem deriv_supported (d : IntDeriv HField) (φ : Lambda →+* HField) {s : Set ℕ+}
    (h : ∀ k ∈ s, d (φ (MvPolynomial.X k)) = 0) {q : Lambda} (hq : q ∈ supported ℚ s) :
    d (φ q) = 0 := by
  rw [supported_eq_adjoin_X] at hq
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    exact h k hk
  | algebraMap r =>
    have : φ (algebraMap ℚ Lambda r) = (r : HField) :=
      RingHom.congr_fun (RingHom.ext_rat (φ.comp (algebraMap ℚ Lambda)) (Rat.castHom HField)) r
    rw [this, deriv_ratCast]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact deriv_mul_zero d hx hy

/-- The coefficients of an outer under a specialization of the letters below its span which the
derivation kills. -/
theorem deriv_outer {D : Diagram} (hD : IsConnectedSkew D) {M : ℕ} (sD : span D = M)
    (d : IntDeriv HField) (φ : Lambda →+* HField)
    (inj : ∀ p ∈ supported ℚ (lettersBelow M), p ≠ 0 → φ p ≠ 0)
    (h : ∀ k < M, d (φ (hPos k)) = 0) (W : HField⟦X⟧)
    (rep : ∀ j, ∀ P Q : Lambda, P ∈ supported ℚ (lettersBelow M) →
      Q ∈ supported ℚ (lettersBelow M) → Q ≠ 0 →
      uA hD j = algebraMap Lambda HField P / algebraMap Lambda HField Q →
      coeff j W = φ P / φ Q) :
    (∀ j, d (coeff j W) = 0) ∧ constantCoeff W = 1 := by
  obtain ⟨S⟩ := nonempty_seats hD
  have det : S.properDet ∈ supported ℚ (lettersBelow M) := sD ▸ S.properDet_mem
  have det0 : S.properDet ≠ 0 := S.properDet_ne_zero
  have numm : ∀ j, num S j ∈ supported ℚ (lettersBelow M) := fun j => sD ▸ num_mem S j
  have letters : ∀ k ∈ lettersBelow M, d (φ (MvPolynomial.X k)) = 0 := by
    intro k hk
    have kM : (k : ℕ) < M := by simpa [lettersBelow] using hk
    have e : (MvPolynomial.X k : Lambda) = hPos k := by
      rw [hPos, dite_eq_left k.pos]
      congr 1
    rw [e]
    exact h k kM
  have val : ∀ j, coeff j W = φ (num S j) / φ S.properDet := fun j =>
    rep j _ _ (numm j) det det0 (by rw [uA_eq_input hD S, input_eq_num])
  refine ⟨fun j => ?_, ?_⟩
  · rw [val]
    exact deriv_div_zero d (deriv_supported d φ letters (numm j))
      (deriv_supported d φ letters det)
  · have h1 := val 0
    have n0 : num S 0 = S.properDet := by simp [num]
    rw [n0, div_self (inj _ det det0), coeff_zero_eq_constantCoeff_apply] at h1
    exact h1

private abbrev al (A : Diagram) (l : Label) (i : ℕ) : ℤ := bit A l i

/-- The normalized stream of a slot: the signal at `j b + r`, over its head. -/
noncomputable def stream {F : Diagram} (hF : IsConnectedSkew F) (b : ℕ) (p : Label × ℕ) :
    HField⟦X⟧ :=
  mk fun j => signal hF p.1 (j * b + p.2) / signal hF p.1 p.2

theorem signal_ne_zero_of_bit {A : Diagram} (hA : IsConnectedSkew A) {l : Label} {k : ℕ}
    (hk : k < span A) (h : bit A l k = 1) : signal hA l k ≠ 0 := by
  cases l
  · intro c
    have := (mem_filter.1 ((vA_eq_zero_iff hA hk).1 c)).2
    simp only [bit, SkewRestorationClock.Words.support] at h
    omega
  · refine (uA_ne_zero_iff hA).2 (mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩)
    simpa [bit, SkewRestorationClock.Words.support] using h

/-- **The outer read on the port streams is determined by their ratio.**  `F` has the outer `D` on
its two ports.  There is a series `W`, the input of `D` at the letters read off the streams, which
agrees with the first stream below `M` and is killed by every derivation which kills the ratio of
the streams below `M`. -/
theorem outer_killed {F D : Diagram} (hF : IsConnectedSkew F) (hD : IsConnectedSkew D)
    {b w M : ℕ} (hb : b ≠ 0) (hw : w < b) (sF : span F = M * b + w) (sD : span D = M)
    {pY pX : Label × ℕ} (hpY : pY.2 ≤ w) (hpX : pX.2 ≤ w) (hne : pY ≠ pX)
    (port : ∀ j ≤ M, bit F pY.1 (j * b + pY.2) = bit D .Y j ∧
      bit F pX.1 (j * b + pX.2) = bit D .X j)
    (off : ∀ l : Label, ∀ r < b, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * b + w, k % b = r → bit F l k = c) :
    ∃ W : HField⟦X⟧, (∀ j < M, coeff j W = coeff j (stream hF b pY)) ∧
      ∀ d : IntDeriv HField,
        (∀ k < M, d (coeff k (stream hF b pX * (stream hF b pY)⁻¹)) = 0) →
        ∀ j, d (coeff j W) = 0 := by
  have M0 : 0 < M := sD ▸ (closedWord_wordX_wordY hD).pos
  obtain ⟨S, -, -, -, φ, W, W', inj, -, rep, -, ports⟩ :=
    port_quotient_through hF hF hD hD hb hw sF sF sD sD rfl hpY hpX hne port port
      (fun l r hr h1 h2 => by
        obtain ⟨c, hc⟩ := off l r hr h1 h2
        exact ⟨c, fun k hk e => ⟨hc k hk e, hc k hk e⟩⟩)
  have first : ∀ j < M, coeff j W = coeff j (stream hF b pY) := by
    intro j hj
    rw [stream, coeff_mk, signal_eq_sig, signal_eq_sig]
    exact (ports j hj).1
  refine ⟨W, first, fun d hd => ?_⟩
  have pos : pY.2 < span F := by
    have : 1 * b ≤ M * b := Nat.mul_le_mul_right b M0
    omega
  have head : signal hF pY.1 pY.2 ≠ 0 := by
    refine signal_ne_zero_of_bit hF pos ?_
    have := (port 0 (Nat.zero_le _)).1
    rw [zero_mul, zero_add] at this
    rw [this]
    exact bit_zero D .Y
  have s0 : constantCoeff (stream hF b pY) ≠ 0 := by
    rw [stream, constantCoeff_mk, zero_mul, zero_add, div_self head]
    exact one_ne_zero
  have letters : ∀ k < M, d (φ (hPos k)) = 0 := by
    have key : (PowerSeries.X : HField⟦X⟧) ^ M ∣
        (mk (fun k => φ (hPos k)) - stream hF b pX * (stream hF b pY)⁻¹) * stream hF b pY := by
      rw [X_pow_dvd_iff]
      intro j hj
      have second : coeff j (stream hF b pX) = coeff j (mk (fun k => φ (hPos k)) * W) := by
        rw [stream, coeff_mk, signal_eq_sig, signal_eq_sig]
        exact (ports j hj).2.1.symm
      rw [sub_mul, map_sub, sub_eq_zero, mul_assoc,
        PowerSeries.inv_mul_cancel _ s0, mul_one, second]
      exact coeff_mul_congr _ fun i hi => (first i (by omega)).symm
    have h1 := key.mul_right (stream hF b pY)⁻¹
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ s0, mul_one, X_pow_dvd_iff] at h1
    intro k hk
    have h2 := h1 k hk
    rw [map_sub, sub_eq_zero, coeff_mk] at h2
    rw [h2]
    exact hd k hk
  exact (deriv_outer hD sD d φ inj letters W rep).1

/-- **The multiplier of a common template is determined by the port streams of the first word.** -/
theorem ratio_killed {F G D D' : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') {b w M : ℕ} (hb : b ≠ 0) (hw : w < b)
    (sF : span F = M * b + w) (sG : span G = M * b + w) (sD : span D = M) (sD' : span D' = M)
    (hco : cellSchur D = cellSchur D') {pY pX : Label × ℕ} (hpY : pY.2 ≤ w) (hpX : pX.2 ≤ w)
    (hne : pY ≠ pX)
    (portF : ∀ j ≤ M, bit F pY.1 (j * b + pY.2) = bit D .Y j ∧
      bit F pX.1 (j * b + pX.2) = bit D .X j)
    (portG : ∀ j ≤ M, bit G pY.1 (j * b + pY.2) = bit D' .Y j ∧
      bit G pX.1 (j * b + pX.2) = bit D' .X j)
    (off : ∀ l : Label, ∀ r < b, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * b + w, k % b = r → bit F l k = c ∧ bit G l k = c) :
    ∃ S : HField⟦X⟧, constantCoeff S = 1 ∧
      (∀ k ≤ M * b + w, uA hG k = coeff k (expand b hb S * mk (uA hF))) ∧
      ∀ d : IntDeriv HField, (∀ j < M, d (coeff j (stream hF b pY)) = 0) →
        (∀ j < M, d (coeff j (stream hF b pX)) = 0) → ∀ j, d (coeff j S) = 0 := by
  have M0 : 0 < M := sD ▸ (closedWord_wordX_wordY hD).pos
  obtain ⟨S, S0, rel, -, φ, W, W', inj, SW, rep, rep', ports⟩ :=
    port_quotient_through hF hG hD hD' hb hw sF sG sD sD' hco hpY hpX hne portF portG off
  refine ⟨S, S0, rel, fun d d1 d2 j => ?_⟩
  have first : ∀ j < M, coeff j W = coeff j (stream hF b pY) := by
    intro j hj
    rw [stream, coeff_mk, signal_eq_sig, signal_eq_sig]
    exact (ports j hj).1
  have s0 : constantCoeff (stream hF b pY) ≠ 0 := by
    have pos : pY.2 < span F := by
      have : 1 * b ≤ M * b := Nat.mul_le_mul_right b M0
      omega
    have head : signal hF pY.1 pY.2 ≠ 0 := by
      refine signal_ne_zero_of_bit hF pos ?_
      have := (portF 0 (Nat.zero_le _)).1
      rw [zero_mul, zero_add] at this
      rw [this]
      exact bit_zero D .Y
    rw [stream, constantCoeff_mk, zero_mul, zero_add, div_self head]
    exact one_ne_zero
  have letters : ∀ k < M, d (φ (hPos k)) = 0 := by
    have key : (PowerSeries.X : HField⟦X⟧) ^ M ∣
        mk (fun k => φ (hPos k)) * stream hF b pY - stream hF b pX := by
      rw [X_pow_dvd_iff]
      intro j hj
      have second : coeff j (stream hF b pX) = coeff j (mk (fun k => φ (hPos k)) * W) := by
        rw [stream, coeff_mk, signal_eq_sig, signal_eq_sig]
        exact (ports j hj).2.1.symm
      rw [map_sub, sub_eq_zero, second]
      exact coeff_mul_congr _ fun i hi => (first i (by omega)).symm
    have h1 := key.mul_right (stream hF b pY)⁻¹
    rw [sub_mul, mul_assoc, PowerSeries.mul_inv_cancel _ s0, mul_one, X_pow_dvd_iff] at h1
    -- the letters are the coefficients of the quotient of the streams
    have quot : ∀ k < M, d (coeff k (stream hF b pX * (stream hF b pY)⁻¹)) = 0 := by
      have Dinv : ∀ k < M, d (coeff k (stream hF b pY)⁻¹) = 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk
          have e := congrArg (fun g => d (coeff k g))
            (PowerSeries.mul_inv_cancel _ s0)
          beta_reduce at e
          have z : d (coeff k (1 : HField⟦X⟧)) = 0 := by
            rw [coeff_one]
            split_ifs <;> simp
          rw [z, coeff_mul, map_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            sum_range_succ'] at e
          have rest : ∑ i ∈ range k, d (coeff (i + 1) (stream hF b pY)
              * coeff (k - (i + 1)) (stream hF b pY)⁻¹) = 0 := by
            refine sum_eq_zero fun i hi => ?_
            rw [mem_range] at hi
            exact deriv_mul_zero d (d1 _ (by omega)) (ih _ (by omega) (by omega))
          rw [rest, zero_add, Nat.sub_zero, deriv_mul, d1 0 (by omega), mul_zero, add_zero,
            mul_eq_zero] at e
          exact e.resolve_left (by rwa [coeff_zero_eq_constantCoeff_apply])
      intro k hk
      rw [coeff_mul, map_sum]
      refine sum_eq_zero fun x hx => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      exact deriv_mul_zero d (d2 _ (by omega)) (Dinv _ (by omega))
    intro k hk
    have h2 := h1 k hk
    rw [map_sub, sub_eq_zero, coeff_mk] at h2
    rw [h2]
    exact quot k hk
  obtain ⟨dW, W0⟩ := deriv_outer hD sD d φ inj letters W rep
  obtain ⟨dW', -⟩ := deriv_outer hD' sD' d φ inj letters W' rep'
  have DW : PhaseCoords.D d W = 0 := PowerSeries.ext fun n => by rw [coeff_D, dW, map_zero]
  have DW' : PhaseCoords.D d W' = 0 := PowerSeries.ext fun n => by rw [coeff_D, dW', map_zero]
  have h1 := congrArg (PhaseCoords.D d) SW
  rw [D_mul, DW, DW', mul_zero, zero_add] at h1
  have DS : PhaseCoords.D d S = 0 := by
    refine (mul_eq_zero.1 h1).resolve_right fun c => ?_
    rw [c, map_zero] at W0
    exact zero_ne_one W0
  rw [← coeff_D, DS, map_zero]

/-- **The selected data are constants of the static directions.**  `A → B` is coequal on the
common template with outers `D`, `D'`, and `(l, r)`, `0 < r`, is a static slot occupied at every
age.  In the directions of its coefficients: the static series are retimed; the multiplier `b` is
constant; and the normalized opposed port series `Q` on `B^*` is constant. -/
theorem static_data_killed {A B D E : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (co : cellSchur A = cellSchur B) {b w M : ℕ} (hb : b ≠ 0) (hw : w < b)
    (sA : span A = M * b + w) (sB : span B = M * b + w) (sD : span D = M) (sE : span E = M)
    (hco : cellSchur D = cellSchur E) {pY pX : Label × ℕ} (hpY : pY.2 ≤ w) (hpX : pX.2 ≤ w)
    (hne : pY ≠ pX)
    (portA : ∀ j ≤ M, bit A pY.1 (j * b + pY.2) = bit D .Y j ∧
      bit A pX.1 (j * b + pX.2) = bit D .X j)
    (portB : ∀ j ≤ M, bit B pY.1 (j * b + pY.2) = bit E .Y j ∧
      bit B pX.1 (j * b + pX.2) = bit E .X j)
    (off : ∀ l : Label, ∀ r < b, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * b + w, k % b = r → bit A l k = c ∧ bit B l k = c)
    {l : Label} {r : ℕ} (r0 : 0 < r) (rb : r < b) (nY : (l, r) ≠ pY) (nX : (l, r) ≠ pX)
    (occ : ∀ c < M, bit A l (c * b + r) = 1) :
    ∃ (δ : ℕ → IntDeriv HField) (S Q : HField⟦X⟧),
      (∀ l' r', r' < b → Retimed M δ (staticSlot hA b M pY.1 pY.2 l' r')
        (if (l', r') = (l, r) then 1 else 0)) ∧
      (∀ k ≤ M * b + w, uA hB k = coeff k (expand b hb S * mk (uA hA))) ∧
      (∀ a < M, ∀ i, δ a (coeff i S) = 0) ∧
      (∀ j < M, coeff j Q = coeff j (stream (isConnectedSkew_rotate hB) b
        (pX.1.swap, w - pX.2))) ∧
      (∀ a < M, ∀ i, δ a (coeff i Q) = 0) := by
  have M0 : 0 < M := sD ▸ (closedWord_wordX_wordY hD).pos
  have pY2 : pY.2 < b := by omega
  have pX2 : pX.2 < b := by omega
  have bM : 1 * b ≤ M * b := Nat.mul_le_mul_right b M0
  have headA : ∀ (p : Label × ℕ), p = pY ∨ p = pX → signal hA p.1 p.2 ≠ 0 := by
    intro p hp
    refine signal_ne_zero_of_bit hA (by rcases hp with rfl | rfl <;> omega) ?_
    have h1 := (portA 0 (Nat.zero_le _)).1
    have h2 := (portA 0 (Nat.zero_le _)).2
    rw [zero_mul, zero_add, bit_zero] at h1 h2
    rcases hp with rfl | rfl
    exacts [h1, h2]
  obtain ⟨δ, kill, ret⟩ := exists_static_directions (f := b) hA (L := M) (by omega) r0 rb pY2 nY
    occ (headA pY (.inl rfl)) M0
  obtain ⟨S, S0, rel, dS⟩ := ratio_killed hA hB hD hE hb hw sA sB sD sE hco hpY hpX hne portA
    portB off
  -- the two port streams of `A` are constants
  have streams : ∀ (p : Label × ℕ), p = pY ∨ p = pX → ∀ a, ∀ j < M,
      δ a (coeff j (stream hA b p)) = 0 ∧ δ a (signal hA p.1 (j * b + p.2)) = 0 := by
    intro p hp a j hj
    have pb : p.2 < b := by rcases hp with rfl | rfl <;> assumption
    have np : (p.1, p.2) ≠ (l, r) := by
      rcases hp with rfl | rfl
      exacts [nY.symm, nX.symm]
    have z : ∀ n < M, δ a (signal hA p.1 (n * b + p.2)) = 0 := by
      intro n hn
      have := kill a p.1 p.2 pb np n
      rwa [slotSeries, coeff_mk, ite_eq_left hn] at this
    refine ⟨?_, z j hj⟩
    have z0 := z 0 M0
    rw [zero_mul, zero_add] at z0
    rw [stream, coeff_mk]
    exact deriv_div_zero _ (z j hj) z0
  have killS : ∀ a, ∀ i, δ a (coeff i S) = 0 := fun a i =>
    dS (δ a) (fun j hj => (streams pY (.inl rfl) a j hj).1)
      (fun j hj => (streams pX (.inr rfl) a j hj).1) i
  -- the opposed word
  have hB' := isConnectedSkew_rotate hB
  have hE' := isConnectedSkew_rotate hE
  have sB' : span (rotate B) = M * b + w := span_rotate.trans sB
  have sE' : span (rotate E) = M := span_rotate.trans sE
  have refl : ∀ j ≤ M, ∀ r ≤ w, M * b + w - (j * b + (w - r)) = (M - j) * b + r := by
    intro j hj r hr
    have : j * b ≤ M * b := Nat.mul_le_mul_right b hj
    rw [Nat.sub_mul]
    omega
  have port' : ∀ j ≤ M,
      bit (rotate B) pX.1.swap (j * b + (w - pX.2)) = bit (rotate E) .Y j ∧
      bit (rotate B) pY.1.swap (j * b + (w - pY.2)) = bit (rotate E) .X j := by
    intro j hj
    have jb : j * b ≤ M * b := Nat.mul_le_mul_right b hj
    have Y' : bit (rotate E) .Y j = 1 - bit E .X (M - j) := by
      rw [bit_rotate hE (by omega), sE]
      rfl
    have X' : bit (rotate E) .X j = 1 - bit E .Y (M - j) := by
      rw [bit_rotate hE (by omega), sE]
      rfl
    constructor
    · rw [bit_rotate hB (by omega), Label.swap_swap, sB, refl j hj _ hpX, Y',
        (portB _ (Nat.sub_le _ _)).2]
    · rw [bit_rotate hB (by omega), Label.swap_swap, sB, refl j hj _ hpY, X',
        (portB _ (Nat.sub_le _ _)).1]
  have off' : ∀ l' : Label, ∀ s < b, (l', s) ≠ (pX.1.swap, w - pX.2) →
      (l', s) ≠ (pY.1.swap, w - pY.2) → ∃ c : ℤ,
      ∀ k ≤ M * b + w, k % b = s → bit (rotate B) l' k = c := by
    intro l' s hs n1 n2
    set t := (w + b - s) % b with ht
    have tb : t < b := Nat.mod_lt _ (by omega)
    have inv : ∀ p : Label × ℕ, p.2 ≤ w → (l'.swap, t) = p → (l', s) = (p.1.swap, w - p.2) := by
      intro p hp e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp only at e1 e2
      refine Prod.ext (by rw [← e1, Label.swap_swap]) ?_
      change s = w - p.2
      rcases le_or_gt s w with h | h
      · rw [ht, show w + b - s = (w - s) + b by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at e2
        omega
      · rw [ht, Nat.mod_eq_of_lt (by omega)] at e2
        omega
    obtain ⟨c, hc⟩ := off l'.swap t tb (fun e => n2 (inv pY hpY e))
      (fun e => n1 (inv pX hpX e))
    refine ⟨1 - c, fun k hk hks => ?_⟩
    have mod : (M * b + w - k) % b = t := by
      have e : k / b * b + s = k := hks ▸ Nat.div_add_mod' k b
      have qM : k / b ≤ M := by
        refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
        rw [Nat.succ_mul]
        omega
      have : k / b * b ≤ M * b := Nat.mul_le_mul_right b qM
      have lhs : (M * b + w - k + b) % b = (w + b - s + (M - k / b) * b) % b := by
        congr 1
        rw [Nat.sub_mul]
        omega
      rw [Nat.add_mod_right, Nat.add_mul_mod_self_right] at lhs
      exact lhs
    rw [bit_rotate hB (by omega), sB, (hc _ (Nat.sub_le _ _) mod).2]
  have ne' : (pX.1.swap, w - pX.2) ≠ (pY.1.swap, w - pY.2) := by
    intro e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only at e1 e2
    refine hne (Prod.ext ?_ (by omega))
    have := congrArg Label.swap e1
    rw [Label.swap_swap, Label.swap_swap] at this
    exact this.symm
  obtain ⟨Q, Qs, dQ⟩ := outer_killed hB' hE' hb hw sB' sE' (pY := (pX.1.swap, w - pX.2))
    (pX := (pY.1.swap, w - pY.2)) (Nat.sub_le _ _) (Nat.sub_le _ _) ne' port' off'
  refine ⟨δ, S, Q, ret, rel, fun a _ i => killS a i, Qs, fun a ha i => dQ (δ a) ?_ i⟩
  -- the ratio of the opposed streams is the normalized common heat
  set G₁ := phase b (mk (signal hA pY.1)) pY.2 with hG₁
  set G₂ := phase b (mk (signal hA pX.1)) pX.2 with hG₂
  set K := G₂ * G₁⁻¹ with hKdef
  have cG : ∀ (p : Label × ℕ), constantCoeff (phase b (mk (signal hA p.1)) p.2)
      = signal hA p.1 p.2 := fun p => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_phase, zero_mul, zero_add, coeff_mk]
  have G10 : constantCoeff G₁ ≠ 0 := by
    rw [hG₁, cG]
    exact headA pY (.inl rfl)
  -- the port phases of `B` are `S` times those of `A`
  have fs : ∀ (p : Label × ℕ), p = pY ∨ p = pX → ∀ a < M,
      coeff a (phase b (mk (signal hB p.1)) p.2)
        = coeff a (S * phase b (mk (signal hA p.1)) p.2) := by
    intro p hp a ha
    have pb : p.2 < b := by rcases hp with rfl | rfl <;> assumption
    have le : a * b + p.2 ≤ span A := by
      have : (a + 1) * b ≤ M * b := Nat.mul_le_mul_right b ha
      rw [add_mul, one_mul] at this
      omega
    have h4 := four_static (f := b) hA hB co hb S (fun k hk => rel k (by omega)) p.2 pb a le
    obtain ⟨pl, pr⟩ := p
    cases pl
    exacts [h4.2.1, h4.1]
  have BK : (PowerSeries.X : HField⟦X⟧) ^ M ∣
      phase b (mk (signal hB pX.1)) pX.2 - K * phase b (mk (signal hB pY.1)) pY.2 := by
    have near : ∀ (p : Label × ℕ), p = pY ∨ p = pX → (PowerSeries.X : HField⟦X⟧) ^ M ∣
        phase b (mk (signal hB p.1)) p.2 - S * phase b (mk (signal hA p.1)) p.2 := by
      intro p hp
      rw [X_pow_dvd_iff]
      intro a ha
      rw [map_sub, sub_eq_zero]
      exact fs p hp a ha
    have e : K * G₁ = G₂ := by
      rw [hKdef, mul_assoc, PowerSeries.inv_mul_cancel _ G10, mul_one]
    have := dvd_sub (near pX (.inr rfl)) ((near pY (.inl rfl)).mul_left K)
    rwa [← hG₁, ← hG₂, show K * (phase b (mk (signal hB pY.1)) pY.2 - S * G₁)
        = K * phase b (mk (signal hB pY.1)) pY.2 - S * G₂ by rw [mul_sub, mul_left_comm, e],
      sub_sub_sub_cancel_right] at this
  set KB := phase b (mk (signal hB pX.1)) pX.2 * (phase b (mk (signal hB pY.1)) pY.2)⁻¹ with hKB
  have headB : signal hB pY.1 pY.2 ≠ 0 := by
    refine signal_ne_zero_of_bit hB (by omega) ?_
    have := (portB 0 (Nat.zero_le _)).1
    rw [zero_mul, zero_add, bit_zero] at this
    exact this
  have B10 : constantCoeff (phase b (mk (signal hB pY.1)) pY.2) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_phase, zero_mul, zero_add, coeff_mk]
    exact headB
  have KKB : (PowerSeries.X : HField⟦X⟧) ^ M ∣ KB - K := by
    have := BK.mul_right (phase b (mk (signal hB pY.1)) pY.2)⁻¹
    rwa [sub_mul, mul_assoc K, PowerSeries.mul_inv_cancel _ B10, mul_one, ← hKB] at this
  -- the opposed series
  have opp := opposed_selected (f := b) hB (L := M) (v := w) (l₁ := pY.1) (l₂ := pX.1)
    (r₁ := pY.2) (r₂ := pX.2) sB hw hpY hpX hne (fun l' s hs n1 n2 => by
      obtain ⟨c, hc⟩ := off l' s hs n1 n2
      exact ⟨c, fun k hk e => (hc k (by omega) e).2⟩) (K := KB)
    (by rw [hKB, mul_assoc, PowerSeries.inv_mul_cancel _ B10, mul_one]) headB
  set H₁ := opposedSeries hB b w pY.1 pY.2 with hH₁
  set H₂ := opposedSeries hB b w pX.1 pX.2 with hH₂
  set ε : HField⟦X⟧ := labelSign pY.1 * labelSign pX.1 with hε
  have H12 : (PowerSeries.X : HField⟦X⟧) ^ M ∣ H₁ + ε * K * H₂ := by
    have h1 : (PowerSeries.X : HField⟦X⟧) ^ M ∣ ε * (K - KB) * H₂ :=
      ((dvd_sub_comm.1 KKB).mul_left ε).mul_right H₂
    have := dvd_add opp h1
    rwa [show H₁ + ε * KB * H₂ + ε * (K - KB) * H₂ = H₁ + ε * K * H₂ by ring] at this
  -- heads of the opposed streams
  have opos : ∀ (p : Label × ℕ) (q : Label × ℕ), p.2 ≤ w →
      bit (rotate B) p.1.swap (w - p.2) = 1 → signal hB' p.1.swap (w - p.2) ≠ 0 :=
    fun p _ _ h => signal_ne_zero_of_bit hB' (by omega) h
  have h2 : signal hB' pX.1.swap (w - pX.2) ≠ 0 := by
    refine opos pX pX hpX ?_
    have := (port' 0 (Nat.zero_le _)).1
    rwa [zero_mul, zero_add, bit_zero] at this
  have h1 : signal hB' pY.1.swap (w - pY.2) ≠ 0 := by
    refine opos pY pY hpY ?_
    have := (port' 0 (Nat.zero_le _)).2
    rwa [zero_mul, zero_add, bit_zero] at this
  have cH : ∀ (p : Label × ℕ) j, coeff j (opposedSeries hB b w p.1 p.2)
      = signal hB' p.1.swap (j * b + (w - p.2)) := fun p j => by
    rw [opposedSeries, coeff_phase, coeff_mk]
  set c₁ := signal hB' pY.1.swap (w - pY.2) with hc₁
  set c₂ := signal hB' pX.1.swap (w - pX.2) with hc₂
  have s1 : stream hB' b (pX.1.swap, w - pX.2) = PowerSeries.C c₂⁻¹ * H₂ :=
    PowerSeries.ext fun j => by
      rw [PowerSeries.coeff_C_mul, hH₂, cH, stream, coeff_mk, div_eq_inv_mul]
  have s2 : stream hB' b (pY.1.swap, w - pY.2) = PowerSeries.C c₁⁻¹ * H₁ :=
    PowerSeries.ext fun j => by
      rw [PowerSeries.coeff_C_mul, hH₁, cH, stream, coeff_mk, div_eq_inv_mul]
  have H20 : constantCoeff H₂ = c₂ := by
    rw [← coeff_zero_eq_constantCoeff_apply, hH₂, cH, zero_mul, zero_add]
  have H10 : constantCoeff H₁ = c₁ := by
    rw [← coeff_zero_eq_constantCoeff_apply, hH₁, cH, zero_mul, zero_add]
  have εC : ∃ e : HField, ε = PowerSeries.C e := by
    refine ⟨(if pY.1 = .Y then 1 else -1) * (if pX.1 = .Y then 1 else -1), ?_⟩
    rw [hε, map_mul]
    cases pY.1 <;> cases pX.1 <;> simp [labelSign]
  obtain ⟨e, he⟩ := εC
  have heads : c₁ + e * constantCoeff K * c₂ = 0 := by
    have := X_pow_dvd_iff.1 H12 0 M0
    rwa [coeff_zero_eq_constantCoeff_apply, map_add, map_mul, map_mul, H10, H20, he,
      constantCoeff_C] at this
  have ratio : (PowerSeries.X : HField⟦X⟧) ^ M ∣
      stream hB' b (pY.1.swap, w - pY.2) * (stream hB' b (pX.1.swap, w - pX.2))⁻¹
        - PowerSeries.C (constantCoeff K)⁻¹ * K := by
    have K0 : constantCoeff K ≠ 0 := by
      intro c
      rw [c, mul_zero, zero_mul, add_zero] at heads
      exact h1 heads
    have s20 : constantCoeff (stream hB' b (pX.1.swap, w - pX.2)) ≠ 0 := by
      rw [s1, map_mul, constantCoeff_C, H20, inv_mul_cancel₀ h2]
      exact one_ne_zero
    have main : (PowerSeries.X : HField⟦X⟧) ^ M ∣ stream hB' b (pY.1.swap, w - pY.2)
        - PowerSeries.C (constantCoeff K)⁻¹ * K * stream hB' b (pX.1.swap, w - pX.2) := by
      have scal : c₁⁻¹ * -e = (constantCoeff K)⁻¹ * c₂⁻¹ := by
        have e1 : c₁ = -(e * constantCoeff K * c₂) := eq_neg_of_add_eq_zero_left heads
        have e0 : e ≠ 0 := by
          intro c
          rw [c, zero_mul, zero_mul, neg_zero] at e1
          exact h1 e1
        rw [e1]
        field_simp
      have eq : stream hB' b (pY.1.swap, w - pY.2)
          - PowerSeries.C (constantCoeff K)⁻¹ * K * stream hB' b (pX.1.swap, w - pX.2)
          = PowerSeries.C c₁⁻¹ * (H₁ + ε * K * H₂) := by
        have : PowerSeries.C c₁⁻¹ * PowerSeries.C (-e)
            = PowerSeries.C (constantCoeff K)⁻¹ * PowerSeries.C c₂⁻¹ := by
          rw [← map_mul, ← map_mul, scal]
        rw [map_neg] at this
        rw [s1, s2, he]
        linear_combination (K * H₂) * this
      rw [eq]
      exact H12.mul_left _
    have := main.mul_right (stream hB' b (pX.1.swap, w - pX.2))⁻¹
    rwa [sub_mul, mul_assoc (PowerSeries.C (constantCoeff K)⁻¹ * K),
      PowerSeries.mul_inv_cancel _ s20, mul_one] at this
  -- `K` is a constant of the static directions
  have Gk : ∀ (p : Label × ℕ), p = pY ∨ p = pX → ∀ j < M,
      δ a (coeff j (phase b (mk (signal hA p.1)) p.2)) = 0 := by
    intro p hp j hj
    rw [coeff_phase, coeff_mk]
    exact (streams p hp a j hj).2
  have Kk : ∀ j < M, δ a (coeff j K) = 0 := by
    have inv : ∀ j < M, δ a (coeff j G₁⁻¹) = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj
        have e1 := congrArg (fun g => δ a (coeff j g)) (PowerSeries.mul_inv_cancel _ G10)
        beta_reduce at e1
        have z : δ a (coeff j (1 : HField⟦X⟧)) = 0 := by
          rw [coeff_one]
          split_ifs <;> simp
        rw [z, coeff_mul, map_sum, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          sum_range_succ'] at e1
        have rest : ∑ i ∈ range j, δ a (coeff (i + 1) G₁ * coeff (j - (i + 1)) G₁⁻¹) = 0 := by
          refine sum_eq_zero fun i hi => ?_
          rw [mem_range] at hi
          refine deriv_mul_zero _ ?_ (ih _ (by omega) (by omega))
          exact Gk pY (.inl rfl) _ (by omega)
        have g0 : δ a (coeff 0 G₁) = 0 := Gk pY (.inl rfl) 0 M0
        rw [rest, zero_add, Nat.sub_zero, deriv_mul, g0, mul_zero, add_zero, mul_eq_zero] at e1
        exact e1.resolve_left (by rwa [coeff_zero_eq_constantCoeff_apply])
    intro j hj
    rw [hKdef, coeff_mul, map_sum]
    refine sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    refine deriv_mul_zero _ ?_ (inv _ (by omega))
    exact Gk pX (.inr rfl) _ (by omega)
  intro j hj
  have := X_pow_dvd_iff.1 ratio j hj
  rw [map_sub, sub_eq_zero] at this
  have K0 : δ a (constantCoeff K) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact Kk 0 M0
  rw [this, PowerSeries.coeff_C_mul]
  exact deriv_mul_zero _ (deriv_inv_zero _ K0) (Kk j hj)

end SkewExistenceAyb.PhaseCoords
