/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.StripIdentification
import SkewExistenceAyb.Grids.StripBridge

/-!
# `trueEntry = stripList` on the private rows

The signal of a composite `A = ω ∘ D` is, below `M f`, a constant times the strip signal times a
unit in `z ^ f`.  Comparing logarithmic derivatives, the true proper projection of `A` agrees with
the cyclic strip projection on every output off the grid of `f`.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip SkewExistenceAyb.Classification
  SkewExistenceAyb.Induction PowerSeries Matrix Finset

variable {f : ℕ} {A : Diagram}

theorem uA_of_isTranslate {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : IsTranslate A B) : uA hB = uA hA := by
  refine (eq_uA hB ?_).symm
  obtain ⟨v, rfl⟩ := h
  have hX : boundaryX (translate v A) = boundaryX A := by
    unfold boundaryX
    rw [SkewGluing.span_translate]
    refine filter_congr fun k hk => ?_
    rw [mem_range] at hk
    rw [wordX_translate hA v (by omega)]
  have hY : boundaryY (translate v A) = boundaryY A := by
    unfold boundaryY
    rw [SkewGluing.span_translate]
    refine filter_congr fun k hk => ?_
    rw [mem_range] at hk
    rw [wordY_translate hA v (by omega)]
  have base := isInput_uA hA
  exact
    { head := base.head
      support := by rw [hY]; exact base.support
      test := by rw [hX, SkewGluing.span_translate]; exact base.test }

/-- The entries of a cyclic projection in the coordinates of `stripList`. -/
theorem stripList_eq_coeff (S : AnyStrip LambdaField f jtSeries) (f0 : 0 < f) (o x : ℕ) :
    stripList S ((x : ℤ) - o) o
      = coeff o (cycApply (cycProj S.L jtSeries S.û) (PowerSeries.X ^ x)) := by
  set P := cycProj S.L jtSeries S.û with hP
  have shift : ∀ (q r : ℕ), cycApply P ((PowerSeries.X : LambdaField⟦X⟧) ^ (q * f + r))
      = PowerSeries.X ^ (q * f) * cycApply P (PowerSeries.X ^ r) := by
    intro q r
    have ph : phaseVec f ((PowerSeries.X : LambdaField⟦X⟧) ^ (q * f + r))
        = (PowerSeries.X : LambdaField⟦X⟧) ^ q • phaseVec f (PowerSeries.X ^ r) := by
      funext i
      ext j
      have key : j * f + (i : ℕ) = q * f + r ↔ q ≤ j ∧ (j - q) * f + (i : ℕ) = r := by
        constructor
        · intro c
          have qj : q ≤ j ∨ j < q := le_or_gt q j
          rcases qj with h | h
          · have e : (j - q) * f + q * f = j * f := by rw [← add_mul, Nat.sub_add_cancel h]
            exact ⟨h, by omega⟩
          · have h3 : (j + 1) * f ≤ q * f := Nat.mul_le_mul_right f h
            rw [add_mul, one_mul] at h3
            have := i.isLt
            omega
        · rintro ⟨h, c⟩
          have e : (j - q) * f + q * f = j * f := by rw [← add_mul, Nat.sub_add_cancel h]
          omega
      have c1 : coeff j (phaseVec f ((PowerSeries.X : LambdaField⟦X⟧) ^ (q * f + r)) i)
          = if j * f + (i : ℕ) = q * f + r then 1 else 0 := by
        rw [coeff_phaseVec_apply, coeff_X_pow]
      have c2 : ∀ d, coeff d (phaseVec f ((PowerSeries.X : LambdaField⟦X⟧) ^ r) i)
          = if d * f + (i : ℕ) = r then 1 else 0 := fun d => by
        rw [coeff_phaseVec_apply, coeff_X_pow]
      rw [Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul', c1]
      simp only [key, c2, ite_and]
    have up : ∀ v : Fin f → LambdaField⟦X⟧, ofPhases f ((PowerSeries.X : LambdaField⟦X⟧) ^ q • v)
        = PowerSeries.X ^ (q * f) * ofPhases f v := by
      intro v
      apply phaseVec_injective f0
      have key : ∀ (w : Fin f → LambdaField⟦X⟧), phaseVec f (ofPhases f w) = w := fun w =>
        funext fun i => phase_ofPhases w i
      rw [key]
      funext i
      ext j
      have h := coeff_phaseVec_apply (PowerSeries.X ^ (q * f) * ofPhases f v) i j
      rw [h, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul', coeff_X_pow_mul']
      have iff : q * f ≤ j * f + i ↔ q ≤ j := by
        refine ⟨fun c => ?_, fun c => (Nat.mul_le_mul_right f c).trans (Nat.le_add_right _ _)⟩
        by_contra d
        have h3 : (j + 1) * f ≤ q * f := Nat.mul_le_mul_right f (by omega)
        rw [add_mul, one_mul] at h3
        have := i.isLt
        omega
      by_cases c : q ≤ j
      · rw [ite_eq_left c, ite_eq_left (iff.2 c)]
        have e : j * f + i - q * f = (j - q) * f + i := by
          have : (j - q) * f + q * f = j * f := by rw [← add_mul, Nat.sub_add_cancel c]
          omega
        rw [e, ← coeff_phaseVec_apply, key]
      · rw [ite_eq_right c, ite_eq_right (mt iff.1 c)]
    unfold cycApply
    rw [ph, mulVec_smul, up]
  have xe : x / f * f + x % f = x := Nat.div_add_mod' x f
  have rhs : coeff o (cycApply P (PowerSeries.X ^ x))
      = if x / f * f ≤ o then
          coeff (o - x / f * f) (cycApply P (PowerSeries.X ^ (x % f))) else 0 := by
    conv_lhs => rw [← xe, shift]
    rw [coeff_X_pow_mul']
  rw [rhs]
  unfold stripList sLevel
  rw [← hP, show (o : ℤ) + ((x : ℤ) - o) = x by ring, ← Int.natCast_mod, Int.toNat_natCast,
    Nat.mod_mod]
  have iff : (0 : ℤ) ≤ ((x % f : ℕ) : ℤ) + -((x : ℤ) - o) ↔ x / f * f ≤ o := by omega
  by_cases c : x / f * f ≤ o
  · rw [ite_eq_left c, ite_eq_left (iff.2 c)]
    congr 2
    omega
  · rw [ite_eq_right c, ite_eq_right (mt iff.1 c)]

private def derivOfAdd {R : Type*} [CommRing R] (g : R →+ R)
    (leib : ∀ a b, g (a * b) = a * g b + b * g a) : Derivation ℤ R R :=
  Derivation.mk' g.toIntLinearMap fun a b => by
    simpa only [AddMonoidHom.coe_toIntLinearMap, smul_eq_mul] using leib a b

/-- The derivation `∑ c_ℓ ∂_{h_ℓ}` as a derivation over `ℤ`. -/
noncomputable def dirD (N : ℕ) (c : ℕ → HField) :=
  derivOfAdd (R := LambdaField) (dirHom N c) fun a b => by
    change dirK N c (a * b) = a * dirK N c b + b * dirK N c a
    exact (dirK_mul c a b).trans (by ring)

theorem serD_dirD (N : ℕ) (c : ℕ → HField) (g : LambdaField⟦X⟧) :
    serD (dirD N c) g = dirS N c g := rfl

/-- `S` is the strip of the mark `ω`: below its period starts every composite of `ω` on a row
carries a nonzero multiple of the strip signal. -/
def StripOfMark (S : AnyStrip LambdaField f jtSeries) (ω : MarkedInner) : Prop :=
  ∀ (R : Diagram) (n : ℕ), IsConnectedSkew R → span R = n → 2 ≤ n →
    (∀ k ≤ n, wordX R k = (if k = n then 1 else 0) ∧ wordY R k = (if k = 0 then 1 else 0)) →
    ∀ (hQ : IsConnectedSkew (ω.compose R)), ∃ c : HField, c ≠ 0 ∧
      ∀ k < n * f, uA hQ k = c * coeff k S.û

/-- **The true projection of a composite on the private rows.**  For a proper chart of `A` of
period `f` there is a strip `S` of period `f` with `trueEntry = stripList` at every output
`o < M f` off the grid of `f`, `M` the span of the outer. -/
theorem trueEntry_eq_stripList (hP : PitchStatement) (hA : IsConnectedSkew A) {χ : Chart}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf A) (hf : χ.period = f) {R2 : Diagram}
    (hR2 : IsConnectedSkew R2) (sR2 : span R2 = 2)
    (wR2 : ∀ k ≤ 2, wordX R2 k = (if k = 2 then 1 else 0) ∧
      wordY R2 k = (if k = 0 then 1 else 0)) :
    ∃ S : AnyStrip LambdaField f jtSeries, StripData S (χ.ω.compose R2) ∧
      StripOfMark S χ.ω ∧
      ∀ o x : ℕ, o < span χ.D * f → ¬f ∣ o →
        trueEntry hA rfl o x = stripList S ((x : ℤ) - o) o := by
  have hω := hχ.2.2.2
  obtain ⟨hspanA, hM, f2, hwf⟩ := chart_numbers hχ hch hf
  have f0 : 0 < f := by omega
  set M := span χ.D with hMdef
  have hD := hχ.1
  obtain ⟨S, data, cyc, rows, one⟩ := exists_strip_signal hP hχ hch hf hR2 sR2 wR2
  refine ⟨S, data, rows, fun o x ho hfo => ?_⟩
  set N := span A with hN
  have MfN : M * f ≤ N := by omega
  have oN : o < N := by omega
  have o0 : o ≠ 0 := fun h => hfo (h ▸ dvd_zero f)
  rw [stripList_eq_coeff S f0]
  set P := cycProj S.L jtSeries S.û with hPdef
  set W := properWord hA (N := N) rfl with hW
  rcases Nat.eq_zero_or_pos x with rfl | x0
  · -- the input one
    have e : mon N 0 = 1 := by simp only [mon, pow_zero, map_one]
    have P1 : W.P 1 = 0 := by
      have : W.proj (W.u : Trunc N) = 0 :=
        W.proj_eq_of _ _ W.X.zero_mem (by rw [sub_zero]; exact W.utest)
      rw [ProperWord.P, one_mul, this, zero_mul]
    rw [pow_zero, one o hfo, trueEntry, ← hW, e, P1, cf_zero oN]
  rcases lt_or_ge x N with xN | xN
  swap
  · have e : mon N x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (pow_dvd_pow _ xN))
    have P0 : W.P 0 = 0 := by simp only [ProperWord.P, zero_mul, map_zero]
    rw [trueEntry, ← hW, e, P0, cf_zero oN, ← stripList_eq_coeff S f0]
    unfold stripList sLevel
    rw [show (o : ℤ) + ((x : ℤ) - o) = x by ring, ← Int.natCast_mod, Int.toNat_natCast,
      Nat.mod_mod, ite_eq_right]
    have h1 : M ≤ x / f := (Nat.le_div_iff_mul_le f0).2 (by omega)
    have h2 : M * f ≤ x / f * f := Nat.mul_le_mul_right f h1
    have h3 := Nat.div_add_mod' x f
    omega
  -- the signal of `A` in terms of the strip signal
  obtain ⟨R, hR, sR, wR⟩ := exists_row (n := M + 1) (by omega)
  have hRr := hω.isConnectedSkew_compose hR
  obtain ⟨c, c0, hc⟩ := rows R (M + 1) hR sR (by omega) wR hRr
  have hDc := hω.isConnectedSkew_compose hD
  obtain ⟨l, l0, hl⟩ := uA_compose_eq_strip hω hf f2 hD hR hMdef.symm sR (Nat.lt_succ_self M)
    (fun i i1 iN => by rw [(wR i iN).2, ite_eq_right (by omega : i ≠ 0)])
  have eA : uA hA = uA hDc := by
    obtain ⟨t, ht⟩ := hch
    have tr1 : IsTranslate (χ.ω.compose χ.D) A := ⟨t, ht⟩
    exact uA_of_isTranslate hDc hA tr1
  set K := M * f with hKdef
  set U : LambdaField⟦X⟧ := PowerSeries.mk (uA hA) with hU
  set L : LambdaField⟦X⟧ := gridExpand f l with hL
  have KMf : K < (M + 1) * f := by rw [add_mul, one_mul]; omega
  have Ueq : (PowerSeries.X : LambdaField⟦X⟧) ^ K ∣ U - PowerSeries.C c * S.û * L := by
    rw [X_pow_dvd_iff]
    intro n hn
    rw [map_sub, sub_eq_zero, hU, coeff_mk, eA, hl n hn, coeff_mul, coeff_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hz
    rw [coeff_mk, PowerSeries.coeff_C_mul, hc z.1 (by omega)]
  -- the derivative of the signal of `A`
  set cx : ℕ → HField := fun ℓ => cf ℓ (heatT N * mon N x) with hcx
  set p : LambdaField⟦X⟧ := (W.P (mon N x)).out with hp
  have xdir : mon N x ∈ directions N := by
    refine Ideal.mem_span_singleton.2 ⟨tr N (PowerSeries.X ^ (x - 1)), ?_⟩
    rw [← map_mul, ← pow_succ']
    congr 2
    omega
  have N0 : 0 < N := by omega
  have pres : ∀ (k : ℕ), k < N → ∀ z : Trunc N, cf k z = 0 → cf k (logHeat N (mon N x) z) = 0 :=
    fun k hk z h => by rw [cf_logHeat _ _ hk, h, dirK_zero]
  have dU : (PowerSeries.X : LambdaField⟦X⟧) ^ K ∣ dirS N cx U + p * U := by
    have h := W.signal_derivation (logHeat N (mon N x)) (logHeat_heat N0 xdir)
      (fun z hz k hk h => pres k hk z (hz k hk h))
      (fun z hz i => pres _ (show (Classical.choice (nonempty_seats hA)).properX i < N from
        (Classical.choice (nonempty_seats hA)).properX_lt i) z (hz i))
    have Wu : (W.u : Trunc N) = tr N U := rfl
    rw [logHeat_apply, Wu, dirT_tr, show W.P (mon N x) = tr N p from (tr_out _).symm, ← map_mul,
      eq_neg_iff_add_eq_zero, ← map_add, ← map_zero (tr N), tr_eq_iff] at h
    rw [X_pow_dvd_iff]
    intro n hn
    rw [h n (by omega), map_zero]
  -- the derivative of the strip signal
  set Q := cycApply P (PowerSeries.X ^ x) with hQ
  have dH : (PowerSeries.X : LambdaField⟦X⟧) ^ K ∣
      dirS N cx jtSeries - jtSeries * PowerSeries.X ^ x := by
    have h := logHeat_heat N0 xdir
    rw [logHeat_apply, heatT, dirT_tr, show (tr N) (PowerSeries.mk hK) * mon N x
      = tr N (PowerSeries.mk hK * PowerSeries.X ^ x) by rw [map_mul], tr_eq_iff] at h
    have e : jtSeries = PowerSeries.mk hK := by
      ext n
      rw [jtSeries, coeff_mk, coeff_mk, SkewGluing.hh_natCast]
      rfl
    rw [X_pow_dvd_iff]
    intro n hn
    rw [map_sub, sub_eq_zero, e]
    exact h n (by omega)
  have û0 := S.û_const_ne f0
  have dû : (PowerSeries.X : LambdaField⟦X⟧) ^ K ∣ dirS N cx S.û + S.û * Q := by
    have h := cyc (dirD N cx)
    have keyM : ∀ (g : LambdaField⟦X⟧) (w : Fin f → LambdaField⟦X⟧),
        phaseMat f g *ᵥ w = phaseVec f (g * ofPhases f w) := fun g w => by
      rw [phaseVec_mul, show phaseVec f (ofPhases f w) = w from
        funext fun i => phase_ofPhases w i]
    have ûQ : S.û * Q = ofPhases f (S.L *ᵥ phaseVec f (jtSeries * PowerSeries.X ^ x * S.û)) := by
      have app : Q = S.û⁻¹ * ofPhases f (S.L *ᵥ phaseVec f
          (jtSeries * PowerSeries.X ^ x * S.û)) := by
        rw [hQ, hPdef]
        unfold cycApply cycProj
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← phaseVec_mul, keyM,
          ofPhases_phaseVec f0]
        congr 4
        ring
      rw [app, ← mul_assoc, PowerSeries.mul_inv_cancel _ û0, one_mul]
    have e1 : phaseVec f (dirS N cx S.û)
        = -(S.L *ᵥ phaseVec f (dirS N cx jtSeries * S.û)) := by
      have lhs : phaseVec f (dirS N cx S.û)
          = fun i => serDer (dirD N cx) (phaseVec f S.û i) := by
        funext i
        ext j
        change coeff j (phaseVec f (dirS N cx S.û) i)
          = coeff j (serD (dirD N cx) (phaseVec f S.û i))
        rw [coeff_serD, coeff_phaseVec_apply, coeff_phaseVec_apply, dirS, coeff_mk]
        rfl
      rw [lhs, h, keyM, show ofPhases f (phaseVec f S.û) = S.û from ofPhases_phaseVec f0 _]
      rfl
    apply ?_
    have split : dirS N cx S.û + S.û * Q = ofPhases f (phaseVec f (dirS N cx S.û)
        + S.L *ᵥ phaseVec f (jtSeries * PowerSeries.X ^ x * S.û)) := by
      have add : ∀ v w : Fin f → LambdaField⟦X⟧,
          ofPhases f (v + w) = ofPhases f v + ofPhases f w := by
        intro v w
        ext d
        simp [ofPhases, f0]
      rw [add, ofPhases_phaseVec f0, ûQ]
    rw [split, e1]
    have dv : ∀ i, (PowerSeries.X : LambdaField⟦X⟧) ^ M ∣
        (-(S.L *ᵥ phaseVec f (dirS N cx jtSeries * S.û))
          + S.L *ᵥ phaseVec f (jtSeries * PowerSeries.X ^ x * S.û)) i := by
      intro i
      have e2 : -(S.L *ᵥ phaseVec f (dirS N cx jtSeries * S.û))
          + S.L *ᵥ phaseVec f (jtSeries * PowerSeries.X ^ x * S.û)
          = -(S.L *ᵥ phaseVec f ((dirS N cx jtSeries - jtSeries * PowerSeries.X ^ x) * S.û)) := by
        have : phaseVec f ((dirS N cx jtSeries - jtSeries * PowerSeries.X ^ x) * S.û)
            = phaseVec f (dirS N cx jtSeries * S.û)
              - phaseVec f (jtSeries * PowerSeries.X ^ x * S.û) := by
          rw [sub_mul]
          funext j
          ext d
          rw [Pi.sub_apply, map_sub, coeff_phaseVec_apply, coeff_phaseVec_apply,
            coeff_phaseVec_apply, map_sub]
        rw [this, mulVec_sub]
        abel
      rw [e2, Pi.neg_apply, dvd_neg]
      simp only [Matrix.mulVec, dotProduct]
      refine dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _
      exact dvd_phaseVec _ M (hKdef ▸ dH.mul_right _) j
    rw [X_pow_dvd_iff]
    intro d hd
    have j : d / f < M := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    have := X_pow_dvd_iff.1 (dv ⟨d % f, Nat.mod_lt _ f0⟩) (d / f) j
    simp only [ofPhases, coeff_mk, dite_eq_left f0]
    exact this
  -- the unit on the grid
  have lunit : constantCoeff l ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, l0]
    exact one_ne_zero
  have L0 : constantCoeff L ≠ 0 := by
    rw [hL, ← coeff_zero_eq_constantCoeff_apply,
      show (0 : ℕ) = 0 * f by rw [zero_mul], coeff_gridExpand_mul_left f0, l0]
    exact one_ne_zero
  have dL : dirS N cx L = gridExpand f (dirS N cx l) := by
    ext n
    rw [dirS, coeff_mk, hL]
    by_cases h : f ∣ n
    · obtain ⟨q, rfl⟩ := h
      rw [mul_comm, coeff_gridExpand_mul_left f0, coeff_gridExpand_mul_left f0, dirS, coeff_mk]
    · rw [coeff_gridExpand_of_not_dvd _ h, coeff_gridExpand_of_not_dvd _ h, dirK_zero]
  have Linv : L * gridExpand f l⁻¹ = 1 := by
    rw [hL, gridExpand_eq_expand f0.ne', gridExpand_eq_expand f0.ne', ← map_mul,
      PowerSeries.mul_inv_cancel _ lunit, map_one]
  set β : LambdaField⟦X⟧ := gridExpand f (dirS N cx l * l⁻¹) with hβ
  have βL : dirS N cx L = β * L := by
    rw [dL, hβ, gridExpand_eq_expand f0.ne', gridExpand_eq_expand f0.ne', hL,
      gridExpand_eq_expand f0.ne', ← map_mul, mul_assoc,
      PowerSeries.inv_mul_cancel _ lunit, mul_one]
  set α : LambdaField⟦X⟧ := PowerSeries.C (dirK N cx c * c⁻¹) with hα
  have dC : dirS N cx (PowerSeries.C c) = α * PowerSeries.C c := by
    have z : dirK N cx (0 : HField) = 0 := dirK_zero _
    ext n
    rw [dirS, coeff_mk, hα, ← map_mul, mul_assoc, inv_mul_cancel₀ c0, mul_one, coeff_C, coeff_C]
    split_ifs
    · rfl
    · exact z
  -- assemble
  have dS : ∀ g h : LambdaField⟦X⟧, (PowerSeries.X : LambdaField⟦X⟧) ^ K ∣ g - h →
      (PowerSeries.X : LambdaField⟦X⟧) ^ K ∣ dirS N cx g - dirS N cx h := by
    intro g h d
    rw [X_pow_dvd_iff] at d ⊢
    intro n hn
    have := d n hn
    rw [map_sub, sub_eq_zero] at this ⊢
    rw [dirS, dirS, coeff_mk, coeff_mk, this]
  set V := PowerSeries.C c * S.û * L with hV
  have dV : dirS N cx V = V * (α + β) + PowerSeries.C c * L * dirS N cx S.û := by
    rw [hV, dirS_mul, dirS_mul, dC, βL]
    ring
  have main : (PowerSeries.X : LambdaField⟦X⟧) ^ K ∣ V * (p + α + β - Q) := by
    have h1 := dS _ _ Ueq
    have h2 : (PowerSeries.X : LambdaField⟦X⟧) ^ K ∣ dirS N cx V + p * V := by
      have h3 := dvd_sub dU (dvd_add h1 (Ueq.mul_left p))
      have e : dirS N cx U + p * U - (dirS N cx U - dirS N cx V + p * (U - V))
          = dirS N cx V + p * V := by ring
      rwa [e] at h3
    have h4 := dvd_sub h2 (dû.mul_left (PowerSeries.C c * L))
    have e : dirS N cx V + p * V - PowerSeries.C c * L * (dirS N cx S.û + S.û * Q)
        = V * (p + α + β - Q) := by
      rw [dV, hV]
      ring
    rwa [e] at h4
  have Vunit : IsUnit V := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hV, map_mul, map_mul, constantCoeff_C]
    exact ((isUnit_iff_ne_zero.2 c0).mul (isUnit_iff_ne_zero.2 û0)).mul (isUnit_iff_ne_zero.2 L0)
  have res := (Vunit.dvd_mul_left).1 main
  have := X_pow_dvd_iff.1 res o ho
  rw [map_sub, map_add, map_add, sub_eq_zero] at this
  have αo : coeff o α = 0 := by rw [hα, coeff_C, ite_eq_right o0]
  have βo : coeff o β = 0 := by rw [hβ, coeff_gridExpand_of_not_dvd _ hfo]
  rw [αo, βo, add_zero, add_zero] at this
  rw [← this]
  rfl

/-- The hypotheses of `trueEntry_eq_stripList` hold for the span-`9` composite: a proper chart of
period `3` with an outer of span `3`.  Conditional on the reconstruction statement. -/
theorem trueEntry_witness (hP : PitchStatement) :
    ∃ S : AnyStrip LambdaField 3 jtSeries, ∀ o x : ℕ, o < 9 → ¬3 ∣ o →
      trueEntry Witness.isConnectedSkew_A rfl o x = stripList S ((x : ℤ) - o) o := by
  set χ : Chart := ⟨SignInstance.D, cornerMark⟩ with hχdef
  have s3 : span SignInstance.D = 3 := by decide +kernel
  have hχ : χ.IsProperLegal :=
    ⟨SignInstance.hD, show 2 ≤ SignInstance.D.card by decide +kernel,
      show 2 ≤ cornerL.card by decide +kernel, isLegal_cornerMark⟩
  have hch : χ.IsChartOf Witness.A := ⟨0, by
    change cornerMark.compose SignInstance.D
      = SkewGluing.translate 0 (cornerMark.compose SignInstance.D)
    rw [SkewGluing.translate_zero]⟩
  have hf : χ.period = ((3 : ℕ) : ℤ) := show cornerMark.period = ((3 : ℕ) : ℤ) by decide +kernel
  obtain ⟨R2, hR2, sR2, wR2⟩ := exists_row (n := 2) two_pos
  obtain ⟨S, -, -, h⟩ := trueEntry_eq_stripList hP Witness.isConnectedSkew_A hχ hch hf hR2 sR2 wR2
  refine ⟨S, fun o x ho h3 => h o x ?_ h3⟩
  change o < span SignInstance.D * 3
  rw [s3]
  omega

end SkewExistenceAyb.Grids
