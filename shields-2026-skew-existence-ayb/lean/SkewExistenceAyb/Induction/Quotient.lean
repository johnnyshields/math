/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Coordinates

/-!
# `lem:port-quotient`: `R = S(z^b)`

Two words of span `M b + w` whose two varying residues read the outers `D`, `D'`, and which
agree and are constant on every other residue, have inputs related by `U_G = S(z^b) U_F`
through the true terminal, where `S` is the ratio of the inputs of the outers with the complete
letters of the outers replaced by the port values.  The replacement is injective on polynomials in
`h_1, …, h_{M-1}`, so the first difference of `S` from one is that of the outers.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words MvPolynomial Matrix Finset PowerSeries

private abbrev al (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

/-- The signal carried by a label: the input on `Y`, the output on `X`. -/
noncomputable def sig {A : Diagram} (hA : IsConnectedSkew A) (l : Label) (k : ℕ) : HField :=
  match l with
  | .Y => uA hA k
  | .X => vA hA k

/-- `(h * u)[k]` for a signal of a given label. -/
noncomputable def lab (l : Label) (u : ℕ → HField) (k : ℕ) : HField :=
  match l with
  | .Y => u k
  | .X => heat u k

private theorem sig_eq_lab {A : Diagram} (hA : IsConnectedSkew A) (l : Label) (k : ℕ) :
    sig hA l k = lab l (uA hA) k := by cases l <;> rfl

/-- A signal vanishes outside its support, below the span. -/
private theorem sig_eq_zero {A : Diagram} (hA : IsConnectedSkew A) {l : Label} {k : ℕ}
    (hk : k < span A) (h : al A l k = 0) : sig hA l k = 0 := by
  cases l <;> simp only [al, SkewRestorationClock.Words.support] at h
  · refine (isInput_uA hA).test k ?_ hk.ne
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  · refine (isInput_uA hA).support k fun m => ?_
    have := (mem_filter.mp m).2
    omega

/-- An occupied proper position carries a native coordinate. -/
private theorem exists_coord {A : Diagram} (hA : IsConnectedSkew A) {l : Label} {k : ℕ}
    (h0 : 0 < k) (hk : k < span A) (h : al A l k = 1) :
    ∃ c : inPos A ⊕ outPos A, coords hA c = sig hA l k ∧
      Sum.elim (fun j => (Label.Y, j.1)) (fun j => (Label.X, j.1)) c = (l, k) := by
  cases l <;> simp only [al, SkewRestorationClock.Words.support] at h
  · have nx : k ∉ boundaryX A := fun m => by
      have := (mem_filter.mp m).2
      omega
    exact ⟨Sum.inr ⟨k, mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨h0, hk⟩, nx⟩⟩, rfl, rfl⟩
  · have my : k ∈ boundaryY A := mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
    exact ⟨Sum.inl ⟨k, mem_erase.mpr ⟨h0.ne', my⟩⟩, rfl, rfl⟩

/-- The cleared numerator of the input at a position. -/
private noncomputable def num {A : Diagram} (S : Seats A) (k : ℕ) : Lambda :=
  if k = 0 then S.properDet else ∑ j, if S.y j.succ = k then S.numer j else 0

private theorem input_eq_num {A : Diagram} (S : Seats A) (k : ℕ) :
    S.input k = algebraMap Lambda HField (num S k) / algebraMap Lambda HField S.properDet := by
  unfold Seats.input num
  split_ifs
  · rw [div_self S.properDet_map_ne_zero]
  · rw [map_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

private theorem num_mem {A : Diagram} (S : Seats A) (k : ℕ) :
    num S k ∈ supported ℚ (lettersBelow (span A)) := by
  have entry : ∀ i j, S.properMatrix i j ∈ supported ℚ (lettersBelow (span A)) := by
    intro i j
    refine hh_mem_supported ?_
    have := S.properX_lt i
    omega
  have forc : ∀ i, S.forcing i ∈ supported ℚ (lettersBelow (span A)) := by
    intro i
    rw [Seats.forcing, ← hh_natCast]
    exact hh_mem_supported (by exact_mod_cast S.properX_lt i)
  have adj : ∀ i j, S.properMatrix.adjugate i j ∈ supported ℚ (lettersBelow (span A)) := by
    intro i j
    let M : Matrix (Fin S.rows) (Fin S.rows) (supported ℚ (lettersBelow (span A))) :=
      Matrix.of fun i j => ⟨S.properMatrix i j, entry i j⟩
    have e : S.properMatrix = M.map (supported ℚ (lettersBelow (span A))).val := rfl
    have := (supported ℚ (lettersBelow (span A))).val.map_adjugate M
    rw [AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, ← e] at this
    rw [← this]
    exact (M.adjugate i j).2
  unfold num
  split_ifs
  · exact S.properDet_mem
  · refine sum_mem fun j _ => ?_
    split_ifs
    · rw [Seats.numer, Pi.neg_apply]
      refine neg_mem ?_
      change ∑ i, S.properMatrix.adjugate j i * S.forcing i ∈ _
      exact sum_mem fun i _ => mul_mem (adj _ _) (forc _)
    · exact zero_mem _

/-- Heat under a specialization of the letters, on a signal supported on `Y`. -/
private theorem sum_eq_seats {A : Diagram} (S : Seats A) (φ : Lambda →+* HField)
    {u : ℕ → HField} (hu : ∀ k, k ∉ boundaryY A → u k = 0) (k : ℕ) :
    ∑ m ∈ range (k + 1), φ (hPos (k - m)) * u m
      = ∑ j, φ (hh ((k : ℤ) - S.y j)) * u (S.y j) := by
  have h1 : ∑ m ∈ range (k + 1), φ (hPos (k - m)) * u m
      = ∑ m ∈ (range (k + 1)).filter (· ∈ boundaryY A), φ (hPos (k - m)) * u m := by
    rw [sum_filter_of_ne]
    intro m _ hm
    by_contra h
    exact hm (by rw [hu m h, mul_zero])
  have h2 : (range (k + 1)).filter (· ∈ boundaryY A)
      = (univ.filter fun j => S.y j ≤ k).image S.y := by
    ext m
    simp only [mem_filter, mem_range, S.mem_boundaryY, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hm, j, rfl⟩; exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, j, rfl⟩
  rw [h1, h2, sum_image fun a _ b _ e => S.y_mono.injective e, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [← Nat.cast_sub h, hh_natCast]
  · rw [hh_of_neg (by omega), map_zero, zero_mul]

/-- A specialization with nonzero proper determinant carries the input of a word to any signal
solving the specialized proper system. -/
private theorem specialize_input {A : Diagram} (S : Seats A) (φ : Lambda →+* HField)
    (hδ : φ S.properDet ≠ 0) {u : ℕ → HField} (hu : ∀ k, k ∉ boundaryY A → u k = 0)
    (h0 : u 0 = 1)
    (test : ∀ k ∈ boundaryX A, k ≠ span A → ∑ m ∈ range (k + 1), φ (hPos (k - m)) * u m = 0)
    (k : ℕ) : u k = φ (num S k) / φ S.properDet := by
  set M := S.properMatrix.map φ with hM
  have det : M.det = φ S.properDet := by
    rw [hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, S.det_properMatrix]
  have key : (fun j : Fin S.rows => u (S.y j.succ))
      = fun j => φ (S.numer j) / φ S.properDet := by
    refine sub_eq_zero.mp (eq_zero_of_mulVec_eq_zero (det.symm ▸ hδ) ?_)
    rw [mulVec_sub, sub_eq_zero]
    funext i
    have t := test (S.properX i) (S.mem_boundaryX.mpr ⟨_, rfl⟩) (S.properX_lt i).ne
    rw [sum_eq_seats S φ hu, Fin.sum_univ_succ, S.y_zero, h0, mul_one, Nat.cast_zero, sub_zero,
      hh_natCast] at t
    have l : (M *ᵥ fun j => u (S.y j.succ)) i = -φ (S.forcing i) :=
      eq_neg_of_add_eq_zero_right t
    have e : (fun j : Fin S.rows => φ (S.numer j) / φ S.properDet)
        = (φ S.properDet)⁻¹ • (φ ∘ S.numer) := by
      funext j; simp [div_eq_inv_mul]
    have h := φ.map_mulVec S.properMatrix S.numer i
    rw [S.mulVec_numer, ← hM] at h
    rw [l, e, mulVec_smul, Pi.smul_apply, ← h, smul_eq_mul, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, map_neg, map_mul, mul_neg, inv_mul_cancel_left₀ hδ]
  by_cases hk : k ∈ boundaryY A
  · obtain ⟨j, rfl⟩ := S.mem_boundaryY.mp hk
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · rw [S.y_zero, h0, num, ite_eq_left rfl, div_self hδ]
    · have e := congrFun key j
      have ne : S.y j.succ ≠ 0 := (S.y_succ_pos j).ne'
      rw [e, num, ite_eq_right ne, sum_eq_single j]
      · simp
      · intro i _ hij
        rw [ite_eq_right]
        exact fun e => hij (Fin.succ_injective _ (S.y_mono.injective e))
      · simp
  · have k0 : k ≠ 0 := fun e => hk (S.mem_boundaryY.mpr ⟨0, by rw [S.y_zero, e]⟩)
    rw [hu k hk, num, ite_eq_right k0, sum_eq_zero, map_zero, zero_div]
    exact fun j _ => ite_eq_right fun e => hk (S.mem_boundaryY.mpr ⟨_, e⟩)

/-- Agreement of power series below an order. -/
private theorem dvd_sub_iff_coeff {R : Type*} [CommRing R] {f g : PowerSeries R} {M : ℕ} :
    PowerSeries.X ^ M ∣ f - g ↔ ∀ k < M, PowerSeries.coeff k f = PowerSeries.coeff k g := by
  rw [PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

/-- The quotient `v / u` of two series with `u(0) = 1`, carried along agreement. -/
private theorem quot_agree {M : ℕ} {U V H U' V' H' : PowerSeries HField}
    (hU : PowerSeries.constantCoeff U = 1) (h : H * U = V) (h' : H' * U' = V')
    (eu : PowerSeries.X ^ M ∣ U' - U)
    (ev : PowerSeries.X ^ M ∣ V' - V) : PowerSeries.X ^ M ∣ H' - H := by
  have unit : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (hU ▸ isUnit_one)
  refine (IsUnit.dvd_mul_right unit).mp ?_
  have e : (H' - H) * U = (V' - V) - H' * (U' - U) := by rw [← h, ← h']; ring
  rw [e]
  exact dvd_sub ev (eu.mul_left _)

/-- **Injectivity of the port specialization**: if the port values of the native coordinates of
`D` are independent, the letters `h_k = (v / u)[k]` are independent below the span of `D`. -/
private theorem injective_of_ports {D : Diagram} (hD : IsConnectedSkew D) {u v : ℕ → HField}
    (u0 : u 0 = 1) (v0 : v 0 = 1) (usup : ∀ k < span D, k ∉ boundaryY D → u k = 0)
    (vsup : ∀ k < span D, k ∈ boundaryX D → v k = 0)
    (ind : AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos D => u j.1) (fun j : outPos D => v j.1)))
    (ĥ : ℕ → HField) (hĥ : PowerSeries.mk ĥ * PowerSeries.mk u = PowerSeries.mk v) {p : Lambda}
    (hp : p ∈ supported ℚ (lettersBelow (span D))) (p0 : p ≠ 0) :
    aeval (fun k : ℕ+ => ĥ k) p ≠ 0 := by
  classical
  set M := span D with hM
  set y := Sum.elim (fun j : inPos D => u j.1) (fun j : outPos D => v j.1) with hy
  set x := coords hD with hx
  let Uq : PowerSeries (MvPolynomial (inPos D ⊕ outPos D) ℚ) := PowerSeries.mk fun k =>
    if k = 0 then 1 else if h : k ∈ inPos D then MvPolynomial.X (Sum.inl ⟨k, h⟩) else 0
  let Vq : PowerSeries (MvPolynomial (inPos D ⊕ outPos D) ℚ) := PowerSeries.mk fun k =>
    if k = 0 then 1 else if h : k ∈ outPos D then MvPolynomial.X (Sum.inr ⟨k, h⟩) else 0
  have hUq : PowerSeries.constantCoeff Uq = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [Uq]
  let Hq := Vq * PowerSeries.invOfUnit Uq 1
  have hq : Hq * Uq = Vq := by
    rw [mul_assoc, mul_comm (PowerSeries.invOfUnit Uq 1),
      PowerSeries.mul_invOfUnit Uq 1 (by simpa using hUq), mul_one]
  have mapped : ∀ (z : inPos D ⊕ outPos D → HField) (g f : ℕ → HField) (H : ℕ → HField),
      g 0 = 1 → f 0 = 1 → PowerSeries.mk H * PowerSeries.mk g = PowerSeries.mk f →
      (∀ k, 0 < k → k < M → ∀ h : k ∈ inPos D, z (Sum.inl ⟨k, h⟩) = g k) →
      (∀ k, 0 < k → k < M → k ∉ inPos D → g k = 0) →
      (∀ k, 0 < k → k < M → ∀ h : k ∈ outPos D, z (Sum.inr ⟨k, h⟩) = f k) →
      (∀ k, 0 < k → k < M → k ∉ outPos D → f k = 0) →
      ∀ k < M, aeval z (PowerSeries.coeff k Hq) = H k := by
    intro z g f H g0 f0 rel z1 z2 z3 z4 k hk
    set θ : MvPolynomial (inPos D ⊕ outPos D) ℚ →+* HField := (aeval z).toRingHom with hθ
    have eu : PowerSeries.X ^ M ∣ PowerSeries.map θ Uq - PowerSeries.mk g := by
      refine dvd_sub_iff_coeff.mpr fun m hm => ?_
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
      simp only [PowerSeries.coeff_mk]
      split_ifs with m0 h
      · rw [map_one, m0, g0]
      · rw [hθ]
        exact (aeval_X z _).trans (z1 m (by omega) hm h)
      · rw [map_zero, z2 m (by omega) hm h]
    have ev : PowerSeries.X ^ M ∣ PowerSeries.map θ Vq - PowerSeries.mk f := by
      refine dvd_sub_iff_coeff.mpr fun m hm => ?_
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
      simp only [PowerSeries.coeff_mk]
      split_ifs with m0 h
      · rw [map_one, m0, f0]
      · rw [hθ]
        exact (aeval_X z _).trans (z3 m (by omega) hm h)
      · rw [map_zero, z4 m (by omega) hm h]
    have h := quot_agree (M := M) (U := PowerSeries.mk g) (V := PowerSeries.mk f)
      (H := PowerSeries.mk H)
      (U' := PowerSeries.map θ Uq) (V' := PowerSeries.map θ Vq) (H' := PowerSeries.map θ Hq)
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, g0]) rel
      (by rw [← map_mul, hq]) eu ev
    have := dvd_sub_iff_coeff.mp h k hk
    rwa [PowerSeries.coeff_map, PowerSeries.coeff_mk] at this
  -- the two specializations of the polynomials `q_k`
  have atD : ∀ k < M, aeval x (PowerSeries.coeff k Hq) = hK k := by
    refine mapped x (uA hD) (vA hD) hK (uA_zero hD) ?_ ?_ ?_ ?_ ?_ ?_
    · simp [vA, heat, uA_zero, hK, hPos]
    · ext k
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, vA, heat]
      rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      simp only [PowerSeries.coeff_mk]
      rw [show k.succ - 1 - j = k - j by omega, show k - (k - j) = j by omega]
    · exact fun _ _ _ _ => rfl
    · intro k k0 _ h
      exact (isInput_uA hD).support k fun m => h (mem_erase.mpr ⟨k0.ne', m⟩)
    · exact fun _ _ _ _ => rfl
    · intro k k0 kM h
      refine (isInput_uA hD).test k ?_ kM.ne
      by_contra c
      exact h (mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨k0, kM⟩, c⟩)
  have atP : ∀ k < M, aeval y (PowerSeries.coeff k Hq) = ĥ k := by
    refine mapped y u v ĥ u0 v0 hĥ (fun _ _ _ _ => rfl) ?_ (fun _ _ _ _ => rfl) ?_
    · intro k k0 kM h
      exact usup k kM fun m => h (mem_erase.mpr ⟨k0.ne', m⟩)
    · intro k k0 kM h
      refine vsup k kM ?_
      by_contra c
      exact h (mem_sdiff.mpr ⟨mem_Ioo.mpr ⟨k0, kM⟩, c⟩)
  -- transport `p`
  rw [supported_eq_range_rename] at hp
  obtain ⟨r, hr⟩ := hp
  have hr' : rename Subtype.val r = p := hr
  set Q := aeval (fun k : lettersBelow M => PowerSeries.coeff (k.1 : ℕ) Hq) r with hQ
  have comp : ∀ (z : inPos D ⊕ outPos D → HField) (g : ℕ → HField),
      (∀ k < M, aeval z (PowerSeries.coeff k Hq) = g k) → 
      aeval z Q = aeval (fun k : ℕ+ => g k) p := by
    intro z g hg
    rw [hQ, ← hr', aeval_rename, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    exact funext fun k => hg _ k.2
  have Q0 : Q ≠ 0 := by
    intro e
    have := comp x hK atD
    rw [e, map_zero] at this
    have alg : aeval (fun k : ℕ+ => hK k) p = algebraMap Lambda HField p := by
      have : (aeval (fun k : ℕ+ => hK k) : Lambda →ₐ[ℚ] HField)
          = IsScalarTower.toAlgHom ℚ Lambda HField := by
        refine MvPolynomial.algHom_ext fun k => ?_
        rw [aeval_X]
        simp [hK, hPos, k.pos]
        rfl
      rw [this]
      rfl
    rw [alg] at this
    exact p0 (IsFractionRing.injective Lambda HField (by rw [map_zero]; exact this.symm))
  intro e
  rw [← comp y ĥ atP] at e
  exact Q0 ((algebraicIndependent_iff.mp ind) Q e)

private theorem mul_add_mod_small {j b r : ℕ} (h : r < b) : (j * b + r) % b = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

/-- The coefficients of a product with a series in `z^b`. -/
theorem coeff_expand_mul_sum {b : ℕ} (hb : b ≠ 0) (S f : PowerSeries HField) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.expand b hb S * f)
      = ∑ j ∈ range (k / b + 1), PowerSeries.coeff j S * PowerSeries.coeff (k - j * b) f := by
  have b0 : 0 < b := Nat.pos_of_ne_zero hb
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have sub : (range (k / b + 1)).image (· * b) ⊆ range k.succ := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj ⊢
    have := (Nat.le_div_iff_mul_le b0).mp (Nat.lt_succ_iff.mp hj)
    omega
  rw [← sum_subset sub fun i hi hn => ?_]
  · rw [sum_image fun x _ y _ e => Nat.eq_of_mul_eq_mul_right b0 e]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm j b, PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd b hb, zero_mul]
    rintro ⟨j, rfl⟩
    refine hn (mem_image.mpr ⟨j, mem_range.mpr ?_, Nat.mul_comm _ _⟩)
    rw [mem_range] at hi
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le b0).mpr (by rw [Nat.mul_comm]; omega))

/-- **`lem:port-quotient`, `R = S(z^b)`** through the true terminal.  The last clauses say what
`S` is: there is a replacement `φ` of the complete letters, injective on polynomials in
`h_1, …, h_{M-1}`, and `S W = W'` where `W`, `W'` are the inputs of `D`, `D'` with `φ` applied.
The values of `φ` are the normalized port values: on each word `W` and `W'` are the first port
stream divided by its initial value, and the letters under `φ` carry it to the second. -/
theorem port_quotient_through {F G D D' : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') {b w M : ℕ} (hb : b ≠ 0) (hw : w < b)
    (sF : span F = M * b + w) (sG : span G = M * b + w) (sD : span D = M) (sD' : span D' = M)
    (hco : cellSchur D = cellSchur D') {pY pX : Label × ℕ} (hpY : pY.2 ≤ w) (hpX : pX.2 ≤ w)
    (hne : pY ≠ pX)
    (portF : ∀ j ≤ M, al F pY.1 (j * b + pY.2) = al D .Y j ∧
      al F pX.1 (j * b + pX.2) = al D .X j)
    (portG : ∀ j ≤ M, al G pY.1 (j * b + pY.2) = al D' .Y j ∧
      al G pX.1 (j * b + pX.2) = al D' .X j)
    (off : ∀ l : Label, ∀ r < b, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * b + w, k % b = r → al F l k = c ∧ al G l k = c) :
    ∃ S : PowerSeries HField, PowerSeries.constantCoeff S = 1 ∧
      (∀ k ≤ M * b + w, uA hG k
        = PowerSeries.coeff k (PowerSeries.expand b hb S * PowerSeries.mk (uA hF))) ∧
      (∀ τ, (∀ j < τ, uA hD j = uA hD' j) → uA hD τ ≠ uA hD' τ →
        (∀ j, 0 < j → j < τ → PowerSeries.coeff j S = 0) ∧ PowerSeries.coeff τ S ≠ 0) ∧
      ∃ (φ : Lambda →+* HField) (W W' : PowerSeries HField),
        (∀ p ∈ supported ℚ (lettersBelow M), p ≠ 0 → φ p ≠ 0) ∧ S * W = W' ∧
        (∀ j, ∀ P Q : Lambda, P ∈ supported ℚ (lettersBelow M) →
          Q ∈ supported ℚ (lettersBelow M) → Q ≠ 0 →
          uA hD j = algebraMap Lambda HField P / algebraMap Lambda HField Q →
          PowerSeries.coeff j W = φ P / φ Q) ∧
        (∀ j, ∀ P Q : Lambda, P ∈ supported ℚ (lettersBelow M) →
          Q ∈ supported ℚ (lettersBelow M) → Q ≠ 0 →
          uA hD' j = algebraMap Lambda HField P / algebraMap Lambda HField Q →
          PowerSeries.coeff j W' = φ P / φ Q) ∧
        (∀ j < M,
          PowerSeries.coeff j W
              = sig hF pY.1 (j * b + pY.2) / sig hF pY.1 pY.2 ∧
            PowerSeries.coeff j (PowerSeries.mk (fun k => φ (hPos k)) * W)
              = sig hF pX.1 (j * b + pX.2) / sig hF pX.1 pX.2 ∧
            PowerSeries.coeff j W'
              = sig hG pY.1 (j * b + pY.2) / sig hG pY.1 pY.2 ∧
            PowerSeries.coeff j (PowerSeries.mk (fun k => φ (hPos k)) * W')
              = sig hG pX.1 (j * b + pX.2) / sig hG pX.1 pX.2) := by
  classical
  have b0 : 0 < b := Nat.pos_of_ne_zero hb
  have M0 : 0 < M := sD ▸ span_pos hD
  set N := M * b + w with hN
  have bN : b ≤ N := by
    have : 1 * b ≤ M * b := Nat.mul_le_mul_right b M0
    omega
  have word0 : al D .Y 0 = 1 ∧ al D .X 0 = 1 := by
    simp [al, SkewRestorationClock.Words.support, wordX_zero, wordY_zero]
  have wordM : al D .Y M = 0 ∧ al D .X M = 0 := by
    simp [al, SkewRestorationClock.Words.support, ← sD, wordX_span hD, wordY_span hD]
  -- the initial values
  set cY := sig hF pY.1 pY.2 with hcY
  set cX := sig hF pX.1 pX.2 with hcX
  have init : ∀ p : Label × ℕ, p = pY ∨ p = pX → al F p.1 p.2 = 1 ∧ p.2 < N := by
    rintro p (rfl | rfl)
    · have := (portF 0 (by omega)).1
      rw [zero_mul, zero_add, word0.1] at this
      exact ⟨this, by omega⟩
    · have := (portF 0 (by omega)).2
      rw [zero_mul, zero_add, word0.2] at this
      exact ⟨this, by omega⟩
  have vA0 : vA hF 0 = 1 := by simp [vA, heat, uA_zero, hK, hPos]
  have sig0 : ∀ l, sig hF l 0 = 1 := fun l => by
    cases l
    exacts [vA0, uA_zero hF]
  have ne0 : ∀ p : Label × ℕ, p = pY ∨ p = pX → sig hF p.1 p.2 ≠ 0 := by
    intro p hp
    obtain ⟨h1, h2⟩ := init p hp
    rcases Nat.eq_zero_or_pos p.2 with h | h
    · rw [h, sig0]; exact one_ne_zero
    obtain ⟨c, hc, -⟩ := exists_coord hF h (by omega) h1
    exact hc ▸ (coords_algebraicIndependent hF).ne_zero c
  have cY0 : cY ≠ 0 := ne0 pY (Or.inl rfl)
  have cX0 : cX ≠ 0 := ne0 pX (Or.inr rfl)
  -- the port values
  set u : ℕ → HField := fun j => if j < M then sig hF pY.1 (j * b + pY.2) / cY else 0 with hu
  set v : ℕ → HField := fun j => if j < M then sig hF pX.1 (j * b + pX.2) / cX else 0 with hv
  have u0 : u 0 = 1 := by
    simp only [hu, ite_eq_left M0, zero_mul, zero_add]
    exact div_self cY0
  have v0 : v 0 = 1 := by
    simp only [hv, ite_eq_left M0, zero_mul, zero_add]
    exact div_self cX0
  have inside : ∀ j < M, ∀ r ≤ w, j * b + r < N := by
    intro j hj r hr
    have : (j + 1) * b ≤ M * b := Nat.mul_le_mul_right b hj
    rw [add_mul, one_mul] at this
    omega
  have usup : ∀ k < span D, k ∉ boundaryY D → u k = 0 := by
    intro k hk hn
    rw [sD] at hk
    have z : al D .Y k = 0 := by
      have := (closedWord_wordX_wordY hD).binary_le (k := k) (by omega)
      rcases this.2 with h | h
      · exact h
      exact absurd (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩) hn
    simp only [hu, ite_eq_left hk]
    rw [sig_eq_zero hF (by rw [sF]; exact inside k hk _ hpY)
      ((portF k (by omega)).1.trans z), zero_div]
  have vsup : ∀ k < span D, k ∈ boundaryX D → v k = 0 := by
    intro k hk hm
    rw [sD] at hk
    have z : al D .X k = 0 := by
      have := (mem_filter.mp hm).2
      simp only [al, SkewRestorationClock.Words.support]
      omega
    simp only [hv, ite_eq_left hk]
    rw [sig_eq_zero hF (by rw [sF]; exact inside k hk _ hpX)
      ((portF k (by omega)).2.trans z), zero_div]
  -- their independence
  have ind : AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos D => u j.1) (fun j : outPos D => v j.1)) := by
    set K := ({pY, pX} : Finset (Label × ℕ)).filter (fun p => 0 < p.2) with hKdef
    let pos : (inPos D ⊕ outPos D) ⊕ K → Label × ℕ :=
      Sum.elim (Sum.elim (fun j => (pY.1, j.1 * b + pY.2)) (fun j => (pX.1, j.1 * b + pX.2)))
        (fun p => p.1)
    have inD : ∀ j ∈ inPos D, 0 < j ∧ j < M ∧ al D .Y j = 1 := by
      intro j hj
      obtain ⟨h0, hm⟩ := mem_erase.mp hj
      obtain ⟨hr, h1⟩ := mem_filter.mp hm
      obtain ⟨S⟩ := nonempty_seats hD
      obtain ⟨i, hi⟩ := S.mem_boundaryY.mp hm
      have := S.y_lt i
      exact ⟨by omega, by omega, h1⟩
    have outD : ∀ j ∈ outPos D, 0 < j ∧ j < M ∧ al D .X j = 1 := by
      intro j hj
      obtain ⟨hm, hn⟩ := mem_sdiff.mp hj
      rw [mem_Ioo, sD] at hm
      refine ⟨hm.1, hm.2, ?_⟩
      have := (closedWord_wordX_wordY hD).binary_le (k := j) (by omega)
      rcases this.1 with h | h
      · simp only [al, SkewRestorationClock.Words.support]; omega
      exact absurd (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩) hn
    have memK : ∀ p ∈ K, (p = pY ∨ p = pX) ∧ 0 < p.2 := by
      intro p hp
      obtain ⟨h, h0⟩ := mem_filter.mp hp
      rw [mem_insert, mem_singleton] at h
      exact ⟨h, h0⟩
    have good : ∀ i, 0 < (pos i).2 ∧ (pos i).2 < N ∧ al F (pos i).1 (pos i).2 = 1 := by
      rintro ((j | j) | p)
      · obtain ⟨h0, hM, h1⟩ := inD j.1 j.2
        have : 1 * b ≤ j.1 * b := Nat.mul_le_mul_right b h0
        exact ⟨show 0 < j.1 * b + pY.2 by omega, inside _ hM _ hpY,
          (portF _ hM.le).1.trans h1⟩
      · obtain ⟨h0, hM, h1⟩ := outD j.1 j.2
        have : 1 * b ≤ j.1 * b := Nat.mul_le_mul_right b h0
        exact ⟨show 0 < j.1 * b + pX.2 by omega, inside _ hM _ hpX,
          (portF _ hM.le).2.trans h1⟩
      · obtain ⟨h, h0⟩ := memK p.1 p.2
        exact ⟨h0, (init _ h).2, (init _ h).1⟩
    have ex := fun i => exists_coord hF (good i).1 (sF ▸ (good i).2.1) (good i).2.2
    choose g hg hgp using ex
    -- distinct positions
    have split : ∀ (p q : Label × ℕ), p.2 ≤ w → q.2 ≤ w → ∀ i j : ℕ,
        (p.1, i * b + p.2) = (q.1, j * b + q.2) → p = q ∧ i = j := by
      intro p q hp hq i j e
      obtain ⟨e1, e2⟩ := (Prod.mk.injEq _ _ _ _).mp e
      have m := congrArg (· % b) e2
      simp only [mul_add_mod_small (hp.trans_lt hw), mul_add_mod_small (hq.trans_lt hw)] at m
      refine ⟨Prod.ext e1 m, Nat.eq_of_mul_eq_mul_right b0 (by omega)⟩
    have le : ∀ p ∈ K, p.2 ≤ w := fun p hp => by
      rcases (memK p hp).1 with rfl | rfl
      exacts [hpY, hpX]
    have posinj : Function.Injective pos := by
      rintro ((j | j) | p) ((j' | j') | p') e <;> simp only [pos, Sum.elim_inl, Sum.elim_inr] at e
      · rw [Subtype.ext (split pY pY hpY hpY _ _ e).2]
      · exact absurd (split pY pX hpY hpX _ _ e).1 hne
      · have h := split pY p'.1 hpY (le _ p'.2) j.1 0 (by rw [zero_mul, zero_add]; exact e)
        have := (inD j.1 j.2).1
        omega
      · exact absurd (split pX pY hpX hpY _ _ e).1 hne.symm
      · rw [Subtype.ext (split pX pX hpX hpX _ _ e).2]
      · have h := split pX p'.1 hpX (le _ p'.2) j.1 0 (by rw [zero_mul, zero_add]; exact e)
        have := (outD j.1 j.2).1
        omega
      · have h := split p.1 pY (le _ p.2) hpY 0 j'.1 (by rw [zero_mul, zero_add]; exact e)
        have := (inD j'.1 j'.2).1
        omega
      · have h := split p.1 pX (le _ p.2) hpX 0 j'.1 (by rw [zero_mul, zero_add]; exact e)
        have := (outD j'.1 j'.2).1
        omega
      · rw [Subtype.ext e]
    have ginj : Function.Injective g := fun i j e =>
      posinj ((hgp i).symm.trans ((congrArg _ e).trans (hgp j)))
    have zind : AlgebraicIndependent ℚ fun i => sig hF (pos i).1 (pos i).2 := by
      have := (coords_algebraicIndependent hF).comp g ginj
      convert this using 1
      exact funext fun i => (hg i).symm
    set y : (inPos D ⊕ outPos D) ⊕ K → HField :=
      Sum.elim (Sum.elim (fun j : inPos D => u j.1) (fun j : outPos D => v j.1))
        (fun p => sig hF p.1.1 p.1.2) with hy
    have yind : AlgebraicIndependent ℚ y := by
      refine algebraicIndependent_of_mem_adjoin y _ zind (fun i => ?_) le_rfl
      have gen : ∀ i, y i ∈ Algebra.adjoin ℚ (Set.range y) := fun i =>
        Algebra.subset_adjoin ⟨i, rfl⟩
      have initMem : ∀ p : Label × ℕ, p = pY ∨ p = pX →
          sig hF p.1 p.2 ∈ Algebra.adjoin ℚ (Set.range y) := by
        intro p hp
        rcases Nat.eq_zero_or_pos p.2 with h | h
        · rw [h, sig0]; exact one_mem _
        have : p ∈ K := mem_filter.mpr ⟨by rw [mem_insert, mem_singleton]; exact hp, h⟩
        exact gen (Sum.inr ⟨p, this⟩)
      rcases i with (j | j) | p
      · have e : sig hF pY.1 (j.1 * b + pY.2) = y (Sum.inl (Sum.inl j)) * cY := by
          simp only [hy, Sum.elim_inl, hu, ite_eq_left (inD j.1 j.2).2.1]
          rw [div_mul_cancel₀ _ cY0]
        change sig hF pY.1 (j.1 * b + pY.2) ∈ _
        rw [e]
        exact mul_mem (gen _) (initMem pY (Or.inl rfl))
      · have e : sig hF pX.1 (j.1 * b + pX.2) = y (Sum.inl (Sum.inr j)) * cX := by
          simp only [hy, Sum.elim_inl, Sum.elim_inr, hv, ite_eq_left (outD j.1 j.2).2.1]
          rw [div_mul_cancel₀ _ cX0]
        change sig hF pX.1 (j.1 * b + pX.2) ∈ _
        rw [e]
        exact mul_mem (gen _) (initMem pX (Or.inr rfl))
      · exact gen (Sum.inr p)
    exact yind.comp Sum.inl Sum.inl_injective
  -- the specialization of the letters of the outers
  set U : PowerSeries HField := PowerSeries.mk u with hU
  have U0 : PowerSeries.constantCoeff U = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hU, PowerSeries.coeff_mk, u0]
  set W := PowerSeries.invOfUnit U 1 with hW
  have WU : W * U = 1 := by
    rw [mul_comm]; exact PowerSeries.mul_invOfUnit U 1 (by simpa using U0)
  set H := PowerSeries.mk v * W with hH
  set ĥ : ℕ → HField := fun k => PowerSeries.coeff k H with hĥdef
  have Hmk : PowerSeries.mk ĥ = H := PowerSeries.ext fun k => by rw [PowerSeries.coeff_mk]
  have HU : H * U = PowerSeries.mk v := by rw [hH, mul_assoc, WU, mul_one]
  have ĥ0 : ĥ 0 = 1 := by
    have := congrArg (PowerSeries.coeff 0) HU
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, U0, mul_one, PowerSeries.coeff_mk,
      v0] at this
    change PowerSeries.coeff 0 H = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact this
  set φ : Lambda →+* HField := (aeval fun k : ℕ+ => ĥ k).toRingHom with hφ
  have φh : ∀ k, φ (hPos k) = ĥ k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hPos_zero, map_one, ĥ0]
    · rw [hPos, dite_eq_left hk]
      exact aeval_X _ _
  have inj : ∀ p ∈ supported ℚ (lettersBelow M), p ≠ 0 → φ p ≠ 0 := fun p hp p0 =>
    injective_of_ports hD u0 v0 usup vsup ind ĥ (Hmk.symm ▸ HU) (sD.symm ▸ hp) p0
  obtain ⟨S⟩ := nonempty_seats hD
  obtain ⟨T⟩ := nonempty_seats hD'
  have memS : S.properDet ∈ supported ℚ (lettersBelow M) := sD ▸ S.properDet_mem
  have memT : T.properDet ∈ supported ℚ (lettersBelow M) := sD' ▸ T.properDet_mem
  have δS := inj _ memS S.properDet_ne_zero
  have δT := inj _ memT T.properDet_ne_zero
  have inD : ∀ j, uA hD j
      = algebraMap Lambda HField (num S j) / algebraMap Lambda HField S.properDet := fun j => by
    rw [uA_eq_input hD S, input_eq_num]
  have inT : ∀ j, uA hD' j
      = algebraMap Lambda HField (num T j) / algebraMap Lambda HField T.properDet := fun j => by
    rw [uA_eq_input hD' T, input_eq_num]
  have coeffHU : ∀ (f : ℕ → HField) k, PowerSeries.coeff k (H * PowerSeries.mk f)
      = ∑ m ∈ range (k + 1), φ (hPos (k - m)) * f m := by
    intro f k
    rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun m _ => ?_
    rw [φh, PowerSeries.coeff_mk, mul_comm]
  have uS : ∀ k, u k = φ (num S k) / φ S.properDet := by
    intro k
    refine specialize_input S φ δS (fun m hm => ?_) u0 (fun m hm hmN => ?_) k
    · by_cases h : m < M
      · exact usup m (sD ▸ h) hm
      · simp only [hu, ite_eq_right h]
    · have le := mem_range.mp (mem_filter.mp hm).1
      rw [← coeffHU, ← hU, HU, PowerSeries.coeff_mk]
      exact vsup m (by omega) hm
  set u' : ℕ → HField := fun k => φ (num T k) / φ T.properDet with hu'
  set U' : PowerSeries HField := PowerSeries.mk u' with hU'
  have u'0 : u' 0 = 1 := by
    simp only [hu', num, ite_eq_left]
    exact div_self δT
  have u'sup : ∀ k, k ∉ boundaryY D' → u' k = 0 := by
    intro k hk
    have k0 : k ≠ 0 := fun e => hk (T.mem_boundaryY.mpr ⟨0, by rw [T.y_zero, e]⟩)
    simp only [hu', num, ite_eq_right k0]
    rw [sum_eq_zero, map_zero, zero_div]
    exact fun j _ => ite_eq_right fun e => hk (T.mem_boundaryY.mpr ⟨_, e⟩)
  -- the outputs of the outers under the specialization
  have outPoly : ∀ (E : Diagram) (hE : IsConnectedSkew E) (R : Seats E) (k : ℕ),
      algebraMap Lambda HField (∑ m ∈ range (k + 1), hPos (k - m) * num R m)
        = vA hE k * algebraMap Lambda HField R.properDet := by
    intro E hE R k
    rw [vA, heat, map_sum, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [map_mul, uA_eq_input hE R, input_eq_num, mul_assoc,
      div_mul_cancel₀ _ R.properDet_map_ne_zero]
    rfl
  have outMap : ∀ (R : Seats D') (k : ℕ), R = T → PowerSeries.coeff k (H * U')
      = φ (∑ m ∈ range (k + 1), hPos (k - m) * num R m) / φ T.properDet := by
    rintro R k rfl
    rw [coeffHU, map_sum, sum_div]
    refine sum_congr rfl fun m _ => ?_
    rw [map_mul, mul_div_assoc]
  have v'sup : ∀ k ≤ M, al D' .X k = 0 → PowerSeries.coeff k (H * U') = 0 := by
    intro k kM hk
    have mX : k ∈ boundaryX D' := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      simp only [al, SkewRestorationClock.Words.support] at hk
      omega
    rw [outMap T k rfl, div_eq_zero_iff]
    left
    rcases kM.lt_or_eq with h | rfl
    · have z : (∑ m ∈ range (k + 1), hPos (k - m) * num T m) = 0 := by
        refine IsFractionRing.injective Lambda HField ?_
        rw [map_zero, outPoly D' hD' T k,
          show vA hD' k = 0 from (isInput_uA hD').test k mX (by omega), zero_mul]
      rw [z, map_zero]
    -- the terminal: both outers have the same monic
    have chiEq : vA hD k = vA hD' k := by
      have e1 := vA_span hD
      have e2 := vA_span hD'
      rw [sD] at e1
      rw [sD'] at e2
      have l : lastLetter hD = lastLetter hD' :=
        Subtype.ext (show span D = span D' by rw [sD, sD'])
      rw [e1, e2, chi, chi, l, hco]
    set P := ∑ m ∈ range (k + 1), hPos (k - m) * num S m with hP
    set Q := ∑ m ∈ range (k + 1), hPos (k - m) * num T m with hQ
    have cross : P * T.properDet = Q * S.properDet := by
      refine IsFractionRing.injective Lambda HField ?_
      rw [map_mul, map_mul, outPoly D hD S k, outPoly D' hD' T k, chiEq]
      ring
    have P0 : φ P = 0 := by
      have e : φ P / φ S.properDet = PowerSeries.coeff k (H * U) := by
        rw [coeffHU, hP, map_sum, sum_div]
        refine sum_congr rfl fun m _ => ?_
        rw [map_mul, mul_div_assoc, ← uS]
      rw [HU, PowerSeries.coeff_mk] at e
      simp only [hv, lt_irrefl, ite_false] at e
      exact (div_eq_zero_iff.mp e).resolve_right δS
    have := congrArg φ cross
    rw [map_mul, map_mul, P0, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_right δS
  -- the quotient
  set R := U' * W with hR
  have RU : R * U = U' := by rw [hR, mul_assoc, WU, mul_one]
  have RV : R * PowerSeries.mk v = H * U' := by
    rw [← HU, show R * (H * U) = H * (R * U) by ring, RU]
  have R0 : PowerSeries.constantCoeff R = 1 := by
    have := congrArg PowerSeries.constantCoeff RU
    rw [map_mul, U0, mul_one] at this
    rw [this, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hU', PowerSeries.coeff_mk, u'0]
  have spec : ∀ n δ P Q : Lambda, n ∈ supported ℚ (lettersBelow M) →
      δ ∈ supported ℚ (lettersBelow M) → δ ≠ 0 → P ∈ supported ℚ (lettersBelow M) →
      Q ∈ supported ℚ (lettersBelow M) → Q ≠ 0 →
      algebraMap Lambda HField n / algebraMap Lambda HField δ
        = algebraMap Lambda HField P / algebraMap Lambda HField Q → φ n / φ δ = φ P / φ Q := by
    intro n δ P Q _ mδ δ0 _ mQ Q0 e
    have ne : ∀ x : Lambda, x ≠ 0 → algebraMap Lambda HField x ≠ 0 := fun x hx =>
      (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr hx
    rw [div_eq_div_iff (ne _ δ0) (ne _ Q0), ← map_mul, ← map_mul,
      (IsFractionRing.injective Lambda HField).eq_iff] at e
    rw [div_eq_div_iff (inj _ mδ δ0) (inj _ mQ Q0), ← map_mul, ← map_mul, e]
  have atD : ∀ j, ∀ P Q : Lambda, P ∈ supported ℚ (lettersBelow M) →
      Q ∈ supported ℚ (lettersBelow M) → Q ≠ 0 →
      uA hD j = algebraMap Lambda HField P / algebraMap Lambda HField Q →
      PowerSeries.coeff j U = φ P / φ Q := by
    intro j P Q mP mQ Q0 e
    rw [hU, PowerSeries.coeff_mk, uS]
    exact spec _ _ P Q (sD ▸ num_mem S j) memS S.properDet_ne_zero mP mQ Q0 ((inD j).symm.trans e)
  have atD' : ∀ j, ∀ P Q : Lambda, P ∈ supported ℚ (lettersBelow M) →
      Q ∈ supported ℚ (lettersBelow M) → Q ≠ 0 →
      uA hD' j = algebraMap Lambda HField P / algebraMap Lambda HField Q →
      PowerSeries.coeff j U' = φ P / φ Q := by
    intro j P Q mP mQ Q0 e
    rw [hU', PowerSeries.coeff_mk]
    exact spec _ _ P Q (sD' ▸ num_mem T j) memT T.properDet_ne_zero mP mQ Q0 ((inT j).symm.trans e)
  suffices both : (∀ k ≤ M * b + w, uA hG k
        = PowerSeries.coeff k (PowerSeries.expand b hb R * PowerSeries.mk (uA hF))) ∧
      (∀ j < M,
          PowerSeries.coeff j U
              = sig hF pY.1 (j * b + pY.2) / sig hF pY.1 pY.2 ∧
            PowerSeries.coeff j (PowerSeries.mk (fun k => φ (hPos k)) * U)
              = sig hF pX.1 (j * b + pX.2) / sig hF pX.1 pX.2 ∧
            PowerSeries.coeff j U'
              = sig hG pY.1 (j * b + pY.2) / sig hG pY.1 pY.2 ∧
            PowerSeries.coeff j (PowerSeries.mk (fun k => φ (hPos k)) * U')
              = sig hG pX.1 (j * b + pX.2) / sig hG pX.1 pX.2) by
    refine ⟨R, R0, both.1, ?_, φ, U, U', inj, RU, atD, atD', both.2⟩
    intro τ agree differ
    have transfer : ∀ j, uA hD j = uA hD' j ↔ u j = u' j := by
      intro j
      have aS : algebraMap Lambda HField S.properDet ≠ 0 := S.properDet_map_ne_zero
      have aT : algebraMap Lambda HField T.properDet ≠ 0 := T.properDet_map_ne_zero
      rw [inD, inT, uS, hu']
      dsimp only
      rw [div_eq_div_iff aS aT, div_eq_div_iff δS δT, ← map_mul, ← map_mul, ← map_mul,
        ← map_mul, (IsFractionRing.injective Lambda HField).eq_iff]
      refine ⟨congrArg φ, fun h => ?_⟩
      by_contra c
      have mS : num S j ∈ supported ℚ (lettersBelow M) := sD ▸ num_mem S j
      have mT : num T j ∈ supported ℚ (lettersBelow M) := sD' ▸ num_mem T j
      exact inj _ (sub_mem (mul_mem mS memT) (mul_mem mT memS)) (sub_ne_zero.mpr c)
        (by rw [map_sub, h, sub_self])
    have low : PowerSeries.X ^ τ ∣ U' - U := by
      refine dvd_sub_iff_coeff.mpr fun j hj => ?_
      rw [hU', hU, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      exact ((transfer j).mp (agree j hj)).symm
    have e : R - 1 = (U' - U) * W := by
      rw [sub_mul, ← hR, mul_comm U, WU]
    have low' : PowerSeries.X ^ τ ∣ R - 1 := e ▸ low.mul_right _
    have τ0 : 0 < τ := by
      refine Nat.pos_of_ne_zero fun h => differ ?_
      rw [h, uA_zero, uA_zero]
    refine ⟨fun j j0 hj => ?_, fun c => ?_⟩
    · have := dvd_sub_iff_coeff.mp low' j hj
      rwa [PowerSeries.coeff_one, ite_eq_right j0.ne'] at this
    · have next : PowerSeries.X ^ (τ + 1) ∣ R - 1 := by
        refine dvd_sub_iff_coeff.mpr fun j hj => ?_
        rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h | rfl
        · exact dvd_sub_iff_coeff.mp low' j h
        · rw [c, PowerSeries.coeff_one, ite_eq_right τ0.ne']
      have back : U' - U = (R - 1) * U := by rw [sub_mul, one_mul, RU]
      have := dvd_sub_iff_coeff.mp (back ▸ next.mul_right U) τ (Nat.lt_succ_self τ)
      rw [hU', hU, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
      exact differ ((transfer τ).mpr this.symm)
  -- the two signals of `G`
  set f : Label → PowerSeries HField := fun l => PowerSeries.mk (sig hF l) with hf
  set V : ℕ → HField := fun k =>
    if k < N then PowerSeries.coeff k (PowerSeries.expand b hb R * PowerSeries.mk (uA hF)) else 0
    with hV
  have labV : ∀ l, ∀ k < N, lab l V k = PowerSeries.coeff k (PowerSeries.expand b hb R * f l) := by
    intro l k hk
    cases l
    swap
    · change V k = _
      simp only [hV, ite_eq_left hk]
      rfl
    have e1 : PowerSeries.mk (sig hF .X) = PowerSeries.mk hK * PowerSeries.mk (uA hF) := by
      ext m
      rw [PowerSeries.coeff_mk, mul_comm, PowerSeries.coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      change heat (uA hF) m = _
      refine sum_congr rfl fun j _ => ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_comm]
    have e2 : heat V k = PowerSeries.coeff k (PowerSeries.mk hK * PowerSeries.mk V) := by
      rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, heat]
      refine sum_congr rfl fun j _ => ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_comm]
    have agreeV : PowerSeries.X ^ N ∣
        PowerSeries.mk V - PowerSeries.expand b hb R * PowerSeries.mk (uA hF) := by
      refine dvd_sub_iff_coeff.mpr fun m hm => ?_
      rw [PowerSeries.coeff_mk]
      simp only [hV, ite_eq_left hm]
    have := (agreeV.mul_left (PowerSeries.mk hK))
    rw [mul_sub] at this
    change heat V k = _
    rw [e2, dvd_sub_iff_coeff.mp this k hk, hf]
    dsimp only
    rw [e1, mul_left_comm]
  have top0 : ∀ m, N ≤ m → sig hF .Y m = 0 := by
    intro m hm
    change uA hF m = 0
    refine (isInput_uA hF).support m fun h => ?_
    obtain ⟨h1, h2⟩ := mem_filter.mp h
    have le := mem_range.mp h1
    have e : m = span F := by omega
    rw [e, wordY_span hF] at h2
    exact zero_ne_one h2
  have vanish : ∀ l, ∀ k ≤ N, k < N ∨ l = .Y → al G l k = 0 →
      PowerSeries.coeff k (PowerSeries.expand b hb R * f l) = 0 := by
    intro l k hk hkl hz
    rw [coeff_expand_mul_sum hb]
    set r := k % b with hr
    set j₀ := k / b with hj₀
    have rb : r < b := Nat.mod_lt _ b0
    have ek : j₀ * b + r = k := by rw [mul_comm]; exact Nat.div_add_mod k b
    have j₀M : j₀ ≤ M := by
      have : j₀ * b < (M + 1) * b := by rw [add_mul, one_mul]; omega
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right this)
    have shift : ∀ j ≤ j₀, k - j * b = (j₀ - j) * b + r := by
      intro j hj
      have := Nat.mul_le_mul_right b hj
      rw [Nat.sub_mul]
      omega
    have slot : ∀ (p : Label × ℕ) (c : HField) (z : ℕ → HField), c ≠ 0 → (l, r) = p →
        c = sig hF p.1 p.2 → (∀ m, z m = if m < M then sig hF p.1 (m * b + p.2) / c else 0) →
        al F p.1 (M * b + p.2) = 0 → PowerSeries.coeff j₀ (R * PowerSeries.mk z) = 0 →
        ∑ j ∈ range (j₀ + 1), PowerSeries.coeff j R * PowerSeries.coeff (k - j * b) (f l) = 0 := by
      intro p c z c0 e _ hz' top hR0
      have el : l = p.1 := congrArg Prod.fst e
      have er : r = p.2 := congrArg Prod.snd e
      have val : ∀ j ≤ j₀, PowerSeries.coeff (k - j * b) (f l) = c * z (j₀ - j) := by
        intro j hj
        rw [hf]
        dsimp only
        rw [PowerSeries.coeff_mk, shift j hj, hz', el, er]
        split_ifs with h
        · rw [mul_div_cancel₀ _ c0]
        have eM : j₀ - j = M := by omega
        have le : M * b + p.2 ≤ N := by
          have := shift j hj
          rw [eM, er] at this
          omega
        rw [eM, mul_zero]
        rcases le.lt_or_eq with lt | eq
        · exact sig_eq_zero hF (sF ▸ lt) top
        have ek' : k = M * b + p.2 := by
          have := shift j hj
          rw [eM, er] at this
          omega
        have ly : p.1 = .Y := by
          rcases hkl with h | h
          · omega
          · rw [← el]; exact h
        rw [ly]
        exact top0 _ eq.ge
      have : ∑ j ∈ range (j₀ + 1), PowerSeries.coeff j R * PowerSeries.coeff (k - j * b) (f l)
          = c * PowerSeries.coeff j₀ (R * PowerSeries.mk z) := by
        rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [val j (Nat.lt_succ_iff.mp (mem_range.mp hj)), PowerSeries.coeff_mk]
        ring
      rw [this, hR0, mul_zero]
    by_cases hY : (l, r) = pY
    · have el : l = pY.1 := congrArg Prod.fst hY
      have er : r = pY.2 := congrArg Prod.snd hY
      refine slot pY cY u cY0 hY hcY (fun m => rfl) ((portF M le_rfl).1.trans wordM.1) ?_
      rw [← hU, RU, hU', PowerSeries.coeff_mk]
      refine u'sup j₀ fun m => ?_
      have h1 := (mem_filter.mp m).2
      have h2 := (portG j₀ j₀M).1
      rw [← el, ← er, ek, hz] at h2
      change (0 : ℤ) = wordY D' j₀ at h2
      omega
    by_cases hX : (l, r) = pX
    · have el : l = pX.1 := congrArg Prod.fst hX
      have er : r = pX.2 := congrArg Prod.snd hX
      refine slot pX cX v cX0 hX hcX (fun m => rfl) ((portF M le_rfl).2.trans wordM.2) ?_
      rw [RV]
      refine v'sup j₀ j₀M ?_
      have h2 := (portG j₀ j₀M).2
      rw [← el, ← er, ek, hz] at h2
      exact h2.symm
    obtain ⟨c, hc⟩ := off l r rb hY hX
    have c0 : c = 0 := by
      rw [← (hc k hk hr.symm).2]; exact hz
    refine sum_eq_zero fun j hj => ?_
    have jle := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have md : (k - j * b) % b = r := by
      rw [shift j jle, mul_add_mod_small rb]
    have le : k - j * b ≤ N := by omega
    rw [hf]
    dsimp only
    rw [PowerSeries.coeff_mk]
    rcases le.lt_or_eq with lt | eq
    · rw [sig_eq_zero hF (sF ▸ lt) ((hc _ le md).1.trans c0), mul_zero]
    have ly : l = .Y := by
      rcases hkl with h | h
      · omega
      · exact h
    rw [ly, top0 _ eq.ge, mul_zero]
  have input : IsInput G V := by
    refine ⟨fun k hk => ?_, ?_, fun k hk hkN => ?_⟩
    · by_cases h : k < N
      swap
      · simp only [hV, ite_eq_right h]
      refine (labV .Y k h).trans ?_
      refine vanish .Y k h.le (Or.inl h) ?_
      have := (closedWord_wordX_wordY hG).binary_le (k := k) (by omega)
      rcases this.2 with h' | h'
      · exact h'
      exact absurd (mem_filter.mpr ⟨mem_range.mpr (by omega), h'⟩) hk
    · simp only [hV, ite_eq_left (show 0 < N by omega)]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_expand,
        R0, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, uA_zero]
    · have le := mem_range.mp (mem_filter.mp hk).1
      refine (labV .X k (by omega)).trans ?_
      refine vanish .X k (by omega) (Or.inl (by omega)) ?_
      have := (mem_filter.mp hk).2
      simp only [al, SkewRestorationClock.Words.support]
      omega
  have rel : ∀ k ≤ N, uA hG k
      = PowerSeries.coeff k (PowerSeries.expand b hb R * PowerSeries.mk (uA hF)) := by
    intro k hk
    rcases hk.lt_or_eq with hk | rfl
    · rw [← eq_uA hG input]
      simp only [hV, ite_eq_left hk]
    have zG : uA hG N = 0 := by
      refine (isInput_uA hG).support N fun h => ?_
      have h2 := (mem_filter.mp h).2
      rw [← sG, wordY_span hG] at h2
      exact zero_ne_one h2
    have zal : al G .Y N = 0 := by
      change wordY G N = 0
      rw [← sG]; exact wordY_span hG
    rw [zG]
    exact (vanish .Y N le_rfl (Or.inr rfl) zal).symm
  refine ⟨rel, fun j hj => ?_⟩
  have phiH : PowerSeries.mk (fun k => φ (hPos k)) = H := by
    rw [← Hmk]
    exact congrArg PowerSeries.mk (funext φh)
  -- a port of `F` or of `G` reads the signal `z`, resp. `R z`
  have atF : ∀ (p : Label × ℕ) (c : HField) (z : ℕ → HField), c ≠ 0 →
      (∀ m, z m = if m < M then sig hF p.1 (m * b + p.2) / c else 0) →
      z j = sig hF p.1 (j * b + p.2) / c := fun p c z _ hz => by rw [hz, ite_eq_left hj]
  have atG : ∀ (p : Label × ℕ) (c : HField) (z : ℕ → HField), c ≠ 0 → p.2 ≤ w → z 0 = 1 →
      (∀ m, z m = if m < M then sig hF p.1 (m * b + p.2) / c else 0) →
      PowerSeries.coeff j (R * PowerSeries.mk z)
        = sig hG p.1 (j * b + p.2) / sig hG p.1 p.2 := by
    intro p c z c0 hp z0 hz
    have val : ∀ i < M, sig hG p.1 (i * b + p.2)
        = c * PowerSeries.coeff i (R * PowerSeries.mk z) := by
      intro i hi
      have lt := inside i hi _ hp
      have e : sig hG p.1 (i * b + p.2)
          = PowerSeries.coeff (i * b + p.2) (PowerSeries.expand b hb R * f p.1) := by
        rw [sig_eq_lab, ← eq_uA hG input]
        exact labV p.1 _ lt
      have dv : (i * b + p.2) / b = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ b0, Nat.div_eq_of_lt (hp.trans_lt hw),
          Nat.zero_add]
      rw [e, coeff_expand_mul_sum hb, dv, PowerSeries.coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have mi := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have le := Nat.mul_le_mul_right b mi
      have sh : i * b + p.2 - m * b = (i - m) * b + p.2 := by
        rw [Nat.sub_mul]
        omega
      rw [hf]
      dsimp only
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, sh, hz, ite_eq_left (by omega : i - m < M),
        mul_left_comm, mul_div_cancel₀ _ c0]
    have first : sig hG p.1 p.2 = c := by
      have := val 0 M0
      rw [zero_mul, zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, R0, one_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, z0, mul_one] at this
      exact this
    rw [val j hj, first, mul_div_cancel_left₀ _ c0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hU, PowerSeries.coeff_mk, ← hcY]
    exact atF pY cY u cY0 fun _ => rfl
  · rw [phiH, HU, PowerSeries.coeff_mk, ← hcX]
    exact atF pX cX v cX0 fun _ => rfl
  · rw [← RU]
    exact atG pY cY u cY0 hpY u0 fun _ => rfl
  · rw [phiH, ← RV]
    exact atG pX cX v cX0 hpX v0 fun _ => rfl

/-- `port_quotient_through` below the terminal.  The last clause says what
`S` is: there is a replacement `φ` of the complete letters, injective on polynomials in
`h_1, …, h_{M-1}`, and `S W = W'` where `W`, `W'` are the inputs of `D`, `D'` with `φ` applied. -/
theorem port_quotient {F G D D' : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') {b w M : ℕ} (hb : b ≠ 0) (hw : w < b)
    (sF : span F = M * b + w) (sG : span G = M * b + w) (sD : span D = M) (sD' : span D' = M)
    (hco : cellSchur D = cellSchur D') {pY pX : Label × ℕ} (hpY : pY.2 ≤ w) (hpX : pX.2 ≤ w)
    (hne : pY ≠ pX)
    (portF : ∀ j ≤ M, al F pY.1 (j * b + pY.2) = al D .Y j ∧
      al F pX.1 (j * b + pX.2) = al D .X j)
    (portG : ∀ j ≤ M, al G pY.1 (j * b + pY.2) = al D' .Y j ∧
      al G pX.1 (j * b + pX.2) = al D' .X j)
    (off : ∀ l : Label, ∀ r < b, (l, r) ≠ pY → (l, r) ≠ pX → ∃ c : ℤ,
      ∀ k ≤ M * b + w, k % b = r → al F l k = c ∧ al G l k = c) :
    ∃ S : PowerSeries HField, PowerSeries.constantCoeff S = 1 ∧
      (∀ k < M * b + w, uA hG k
        = PowerSeries.coeff k (PowerSeries.expand b hb S * PowerSeries.mk (uA hF))) ∧
      (∀ τ, (∀ j < τ, uA hD j = uA hD' j) → uA hD τ ≠ uA hD' τ →
        (∀ j, 0 < j → j < τ → PowerSeries.coeff j S = 0) ∧ PowerSeries.coeff τ S ≠ 0) ∧
      ∃ (φ : Lambda →+* HField) (W W' : PowerSeries HField),
        (∀ p ∈ supported ℚ (lettersBelow M), p ≠ 0 → φ p ≠ 0) ∧ S * W = W' ∧
        (∀ j, ∀ P Q : Lambda, P ∈ supported ℚ (lettersBelow M) →
          Q ∈ supported ℚ (lettersBelow M) → Q ≠ 0 →
          uA hD j = algebraMap Lambda HField P / algebraMap Lambda HField Q →
          PowerSeries.coeff j W = φ P / φ Q) ∧
        ∀ j, ∀ P Q : Lambda, P ∈ supported ℚ (lettersBelow M) →
          Q ∈ supported ℚ (lettersBelow M) → Q ≠ 0 →
          uA hD' j = algebraMap Lambda HField P / algebraMap Lambda HField Q →
          PowerSeries.coeff j W' = φ P / φ Q := by
  obtain ⟨S, S0, rel, lag, φ, W, W', inj, SW, hW, hW', -⟩ :=
    port_quotient_through hF hG hD hD' hb hw sF sG sD sD' hco hpY hpX hne portF portG off
  exact ⟨S, S0, fun k hk => rel k hk.le, lag, φ, W, W', inj, SW, hW, hW'⟩

end SkewExistenceAyb.Induction
