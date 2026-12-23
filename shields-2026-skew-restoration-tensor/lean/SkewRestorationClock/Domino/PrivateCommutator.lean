/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateCommutator.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateSolution
import SkewRestorationClock.Domino.OrderedMotion3
import SkewRestorationClock.Domino.OrderedMotion2
import SkewRestorationClock.Domino.CopyLog

/-!
# The commutator identity of `sec:private-period`

Formalizes `shields-2026-skew-restoration-clock.tex`, `sec:private-period`: "On those rows
`[M_b, P] f = 0` for every monomial `f = e_j`, `j ≥ 0`.  Indeed for `j > 0` the commutator on `f`
equals `∂_f b + (∂_f log a) b - (1 - P)((∂_f X)/u) - P((∂_f(𝓗 X))/v)` by `eq:period-motion`."

* `commutator_core`: for a derivation `∂` of the letter field with `∂ 𝓗 = 𝓗 f` through degree `3p`
  and any series `Xs`, `b = Xs / û`: at every row `i ≤ 2p`,
  `[z^i] (b · P f - P(b f)) = ∂ [z^i] b - [z^i] R(∂ Xs) - [z^i] Q(∂(𝓗 Xs))`,
  `R(Y) = Y/û - P(Y/û)`, `Q(Z) = P(Z/(𝓗 û))`.  The derivative `∂P` cancels between the two summands:
  only `∂ log û = -P f` (`cyc_partial_log_mod`) and `∂ 𝓗 = 𝓗 f` enter.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem commutator_core (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p jtSeries) L C I)
    {û : LambdaField⟦X⟧} (hû0 : constantCoeff û ≠ 0) (hsig : IsCycSignal L jtSeries û)
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField) (f : LambdaField⟦X⟧)
    (hD : IsVariation D (3 * p) jtSeries f) (Xs : LambdaField⟦X⟧) {i : ℕ} (hi : i + p ≤ 3 * p) :
    coeff i ((Xs * û⁻¹) * cycApply (cycProj L jtSeries û) f -
        cycApply (cycProj L jtSeries û) ((Xs * û⁻¹) * f)) =
      D (coeff i (Xs * û⁻¹)) -
        coeff i (serD D Xs * û⁻¹ - cycApply (cycProj L jtSeries û) (serD D Xs * û⁻¹)) -
        coeff i (cycApply (cycProj L jtSeries û)
          (serD D ((jtSeries : LambdaField⟦X⟧) * Xs) * ((jtSeries : LambdaField⟦X⟧) * û)⁻¹)) := by
  set M := cycProj L jtSeries û with hM
  set g := cycApply M f with hg
  obtain ⟨ρ, hρ, hq⟩ := cyc_partial_log_mod D 3 hD hsig
  have hlog : serD D û * û⁻¹ = -g + ofPhases p ρ := by
    have := congrArg (ofPhases p) hq
    rw [ofPhases_phaseVec hp, ofPhases_add, ofPhases_neg] at this
    exact this
  obtain ⟨ρ2, hρ2⟩ := coeff_ofPhases_zero hp 3 ρ hρ
  have hη : (X : LambdaField⟦X⟧) ^ (3 * p) ∣ serD D jtSeries - jtSeries * f := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hD m hm, sub_self]
  obtain ⟨η2, hη2⟩ := hη
  have hinv : û * û⁻¹ = 1 := PowerSeries.mul_inv_cancel û hû0
  have hinv' : û⁻¹ * û = 1 := PowerSeries.inv_mul_cancel û hû0
  have hW0 := constantCoeff_jt_mul hû0
  have hWinv : ((jtSeries : LambdaField⟦X⟧) * û) * ((jtSeries : LambdaField⟦X⟧) * û)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hW0
  have hWinv' : ((jtSeries : LambdaField⟦X⟧) * û)⁻¹ * ((jtSeries : LambdaField⟦X⟧) * û) = 1 :=
    PowerSeries.inv_mul_cancel _ hW0
  set vinv := ((jtSeries : LambdaField⟦X⟧) * û)⁻¹ with hvinv
  have hb : (jtSeries * Xs) * vinv = Xs * û⁻¹ := by
    linear_combination (-(jtSeries * Xs * vinv)) * hinv + (Xs * û⁻¹) * hWinv
  have hHv : jtSeries * vinv = û⁻¹ := by
    linear_combination (-(jtSeries * vinv)) * hinv + û⁻¹ * hWinv
  have hsu : serD D û = û * (-g + ofPhases p ρ) := by
    rw [← hlog]
    linear_combination (-(serD D û)) * hinv
  have hsuinv : serD D û⁻¹ = û⁻¹ * g - û⁻¹ * ofPhases p ρ := by
    rw [serD_inv D hû0, hsu]
    linear_combination (-(û⁻¹ * (-g + ofPhases p ρ))) * hinv'
  have e1 : serD D (Xs * û⁻¹) =
      serD D Xs * û⁻¹ + (Xs * û⁻¹) * g - Xs * û⁻¹ * ofPhases p ρ := by
    rw [serD_mul, hsuinv]; ring
  have hF : serD D ((jtSeries : LambdaField⟦X⟧) * Xs) =
      (jtSeries * f + X ^ (3 * p) * η2) * Xs + jtSeries * serD D Xs := by
    rw [serD_mul]
    have : serD D jtSeries = jtSeries * f + X ^ (3 * p) * η2 := by
      linear_combination hη2
    rw [this]
  have e2 : serD D ((jtSeries : LambdaField⟦X⟧) * Xs) * vinv =
      f * (Xs * û⁻¹) + X ^ (3 * p) * (η2 * Xs * vinv) + serD D Xs * û⁻¹ := by
    rw [hF]
    linear_combination f * hb + (serD D Xs) * hHv
  -- the two small terms
  have hz1 : coeff i (Xs * û⁻¹ * ofPhases p ρ) = 0 := by
    rw [hρ2, show Xs * û⁻¹ * (X ^ (3 * p) * ρ2) = X ^ (3 * p) * (Xs * û⁻¹ * ρ2) by ring,
      coeff_X_pow_mul', if_neg (by omega)]
  have hz2 : coeff i (cycApply M (X ^ (3 * p) * (η2 * Xs * vinv))) = 0 := by
    rw [coeff_cycApply_series hp]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [sLevel_zero_of_le hp M (by push_cast; omega), mul_zero]
  have hQ : cycApply M (serD D ((jtSeries : LambdaField⟦X⟧) * Xs) * vinv) =
      cycApply M (f * (Xs * û⁻¹)) + cycApply M (X ^ (3 * p) * (η2 * Xs * vinv)) +
        cycApply M (serD D Xs * û⁻¹) := by
    rw [e2, cycApply_arg_add, cycApply_arg_add]
  rw [hQ, ← coeff_serD D, e1, show Xs * û⁻¹ * f = f * (Xs * û⁻¹) by ring]
  simp only [map_sub, map_add]
  rw [hz1, hz2]
  ring

/-- The responses at the seats of the label masks of a strip (`eq:slot-response`), as the
hypotheses `H1`, `H2` of `private_b_vanish`. -/
theorem strip_slots (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d : ℕ} (hd : 0 < d)
    (hgd : g ∣ d) (hdp : d ∣ p) (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2)) :
    (∀ k, k % d ∈ (StripMasks S d).1 → ∀ i : ℕ, ¬ (g : ℤ) ∣ (i : ℤ) → (i : ℤ) - k ≤ (d : ℤ) - 2 →
      coeff i (X ^ k * S.û⁻¹ - cycApply (cycProj S.L jtSeries S.û) (X ^ k * S.û⁻¹)) = 0) ∧
    (∀ k, k % d ∈ (StripMasks S d).2 → ∀ i : ℕ, ¬ (g : ℤ) ∣ (i : ℤ) → (i : ℤ) - k ≤ (d : ℤ) - 2 →
      coeff i (cycApply (cycProj S.L jtSeries S.û)
        (X ^ k * ((jtSeries : LambdaField⟦X⟧) * S.û)⁻¹)) = 0) := by
  cases S with
  | inp S' =>
    have hû0 := S'.û_const_ne hp
    refine ⟨?_, ?_⟩
    · intro k hk i' hi' hik
      rcases Finset.mem_union.mp hk with h | h
      · obtain ⟨c, hc, hck⟩ := Finset.mem_image.mp h
        exact slot_in hp S'.hL hû0 hd hgd hdp hJ ⟨c, hc, hck⟩ hi' hik
      · exact slot_inseat hp hû0 S'.s rfl hd hgd hdp hJ (Finset.mem_singleton.mp h).symm hi' hik
    · intro k hk i' hi' hik
      obtain ⟨c, hc, hck⟩ := Finset.mem_image.mp hk
      exact slot_out hp S'.hL hû0 hd hgd hdp hJ ⟨c, (Finset.mem_filter.mp hc).2, hck⟩ hi' hik
  | out S' =>
    have hû0 := S'.û_const_ne hp
    refine ⟨?_, ?_⟩
    · intro k hk i' hi' hik
      obtain ⟨c, hc, hck⟩ := Finset.mem_image.mp hk
      exact slot_in hp S'.hL hû0 hd hgd hdp hJ ⟨c, hc, hck⟩ hi' hik
    · intro k hk i' hi' hik
      rcases Finset.mem_union.mp hk with h | h
      · obtain ⟨c, hc, hck⟩ := Finset.mem_image.mp h
        exact slot_out hp S'.hL hû0 hd hgd hdp hJ ⟨c, (Finset.mem_filter.mp hc).2, hck⟩ hi' hik
      · exact slot_outseat hp hû0 S'.r rfl hd hgd hdp hJ (Finset.mem_singleton.mp h).symm hi' hik

/-- `R(Y)`: the response series of `Y = z^r y` supported on the input label vanishes on the private
rows `i ≤ r + d - 2`. -/
theorem R_vanish (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (û : LambdaField⟦X⟧)
    {g d r : ℕ} (A : Finset ℕ) (Y y : LambdaField⟦X⟧) (hY : Y = X ^ r * y)
    (hYA : ∀ k, coeff k Y ≠ 0 → k % d ∈ A)
    (H1 : ∀ k, k % d ∈ A → ∀ i : ℕ, ¬ (g : ℤ) ∣ (i : ℤ) → (i : ℤ) - k ≤ (d : ℤ) - 2 →
      coeff i (X ^ k * û⁻¹ - cycApply M (X ^ k * û⁻¹)) = 0)
    {i : ℕ} (hi : ¬ (g : ℤ) ∣ (i : ℤ)) (hir : (i : ℤ) - r ≤ (d : ℤ) - 2) :
    coeff i (Y * û⁻¹ - cycApply M (Y * û⁻¹)) = 0 := by
  have hge : ∀ k, coeff k Y ≠ 0 → r ≤ k := by
    intro k hk
    by_contra h
    apply hk
    rw [hY, coeff_X_pow_mul', if_neg h]
  rw [map_sub, coeff_mul_sum hp, coeff_cycApply_sum hp, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : coeff k Y = 0
  · rw [hk]; simp
  · have hkr : (r : ℤ) ≤ k := by exact_mod_cast hge k hk
    have h := H1 k (hYA k hk) i hi (by omega)
    rw [map_sub] at h
    rw [← mul_sub, h, mul_zero]

/-- `Q(Z)`: the response series of `Z = z^r z'` supported on the output label vanishes on the private
rows `i ≤ r + d - 2`. -/
theorem Q_vanish (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (û : LambdaField⟦X⟧)
    {g d r : ℕ} (B : Finset ℕ) (Z z : LambdaField⟦X⟧) (hZ : Z = X ^ r * z)
    (hZB : ∀ k, coeff k Z ≠ 0 → k % d ∈ B)
    (H2 : ∀ k, k % d ∈ B → ∀ i : ℕ, ¬ (g : ℤ) ∣ (i : ℤ) → (i : ℤ) - k ≤ (d : ℤ) - 2 →
      coeff i (cycApply M (X ^ k * ((jtSeries : LambdaField⟦X⟧) * û)⁻¹)) = 0)
    {i : ℕ} (hi : ¬ (g : ℤ) ∣ (i : ℤ)) (hir : (i : ℤ) - r ≤ (d : ℤ) - 2) :
    coeff i (cycApply M (Z * ((jtSeries : LambdaField⟦X⟧) * û)⁻¹)) = 0 := by
  have hge : ∀ k, coeff k Z ≠ 0 → r ≤ k := by
    intro k hk
    by_contra h
    apply hk
    rw [hZ, coeff_X_pow_mul', if_neg h]
  rw [coeff_cycApply_sum hp]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : coeff k Z = 0
  · rw [hk, zero_mul]
  · have hkr : (r : ℤ) ≤ k := by exact_mod_cast hge k hk
    rw [H2 k (hZB k hk) i hi (by omega), mul_zero]

theorem cycApply_LML (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) (w : LambdaField⟦X⟧) :
    cycApply L (jtSeries * cycApply L w) = cycApply L w := by
  have h := hL.mul_mul_self
  calc cycApply L (jtSeries * cycApply L w)
      = cycApply (L * phaseMat p jtSeries * L) w := by
        rw [cycApply_mulMat, cycApply_mulMat, cycApply_phaseMat hp]
    _ = cycApply L w := by rw [h]

/-- **The scalar property**: `P 1 = 0` at an input seat, `P 1 = 1` at an output seat. -/
theorem strip_P_one (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    cycApply (cycProj S.L jtSeries S.û) 1 = 0 ∨ cycApply (cycProj S.L jtSeries S.û) 1 = 1 := by
  cases S with
  | inp S' =>
    left
    have hû0 := S'.û_const_ne hp
    show cycApply (cycProj S'.L jtSeries S'.û) 1 = 0
    rw [cycApply_cycProj hp, mul_one]
    have hu : S'.û = X ^ (S'.s : ℕ) - cycApply S'.L (jtSeries * X ^ (S'.s : ℕ)) := rfl
    have h1 : cycApply S'.L (jtSeries * S'.û) = 0 := by
      rw [hu, mul_sub]
      have := cycApply_LML hp S'.hL (jtSeries * X ^ (S'.s : ℕ))
      calc cycApply S'.L (jtSeries * X ^ (S'.s : ℕ) -
            jtSeries * cycApply S'.L (jtSeries * X ^ (S'.s : ℕ)))
          = cycApply S'.L (jtSeries * X ^ (S'.s : ℕ)) -
            cycApply S'.L (jtSeries * cycApply S'.L (jtSeries * X ^ (S'.s : ℕ))) :=
            map_sub (cycHom S'.L) _ _
        _ = 0 := by rw [this, sub_self]
    rw [h1, mul_zero]
  | out S' =>
    right
    have hû0 := S'.û_const_ne hp
    show cycApply (cycProj S'.L jtSeries S'.û) 1 = 1
    rw [cycApply_cycProj hp, mul_one]
    have hu : S'.û = cycApply S'.L (X ^ (S'.r : ℕ)) := cycSigOut_eq_cycApply hp S'.L S'.r
    have h1 : cycApply S'.L (jtSeries * S'.û) = S'.û := by
      rw [hu]; exact cycApply_LML hp S'.hL _
    rw [h1]
    exact PowerSeries.inv_mul_cancel _ hû0

/-- **S3**: for a solution `Xs = z^r f` of the repeated union of a strip and `b = Xs / û`, on every
private row `i ≤ r + d - 2` the commutator `[M_b, P] z^j = b · P(z^j) - P(b z^j)` has zero coefficient
(`j ≥ 0`). -/
theorem strip_commutator_vanish (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d r : ℕ}
    (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p) (hrp : r ≤ p)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (Xs f : LambdaField⟦X⟧) (hX : Xs = X ^ r * f)
    (hXA : ∀ k, coeff k Xs ≠ 0 → k % d ∈ (StripMasks S d).1)
    (hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * Xs) ≠ 0 → k % d ∈ (StripMasks S d).2)
    (j : ℕ) {i : ℕ} (hi : ¬ (g : ℤ) ∣ (i : ℤ)) (hir : (i : ℤ) - r ≤ (d : ℤ) - 2) :
    coeff i ((Xs * S.û⁻¹) * cycApply (cycProj S.L jtSeries S.û) (X ^ j) -
        cycApply (cycProj S.L jtSeries S.û) ((Xs * S.û⁻¹) * X ^ j)) = 0 := by
  obtain ⟨H1, H2⟩ := strip_slots hp S hd hgd hdp hJ
  have hû0 := S.û_const_ne hp
  have hdle : d ≤ p := Nat.le_of_dvd hp hdp
  have hRX : coeff i (Xs * S.û⁻¹ - cycApply (cycProj S.L jtSeries S.û) (Xs * S.û⁻¹)) = 0 :=
    R_vanish hp _ _ _ Xs f hX hXA H1 hi hir
  have hZ : (jtSeries : LambdaField⟦X⟧) * Xs = X ^ r * (jtSeries * f) := by rw [hX]; ring
  have hb : ((jtSeries : LambdaField⟦X⟧) * Xs) * ((jtSeries : LambdaField⟦X⟧) * S.û)⁻¹ =
      Xs * S.û⁻¹ := by
    have hW0 := constantCoeff_jt_mul hû0
    have hinv : S.û * S.û⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hû0
    have hWinv := PowerSeries.mul_inv_cancel _ hW0
    linear_combination (-(jtSeries * Xs * ((jtSeries : LambdaField⟦X⟧) * S.û)⁻¹)) * hinv +
      (Xs * S.û⁻¹) * hWinv
  have hQX : coeff i (cycApply (cycProj S.L jtSeries S.û) (Xs * S.û⁻¹)) = 0 := by
    rw [← hb]
    exact Q_vanish hp _ _ _ ((jtSeries : LambdaField⟦X⟧) * Xs) (jtSeries * f) hZ hHB H2 hi hir
  have hbi : coeff i (Xs * S.û⁻¹) = 0 := by
    have := sub_add_cancel (Xs * S.û⁻¹) (cycApply (cycProj S.L jtSeries S.û) (Xs * S.û⁻¹))
    rw [← this, map_add, hRX, hQX, add_zero]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rcases strip_P_one hp S with h | h
    · rw [pow_zero, mul_one, h, mul_zero, zero_sub, map_neg, hQX, neg_zero]
    · rw [pow_zero, mul_one, h, mul_one, hRX]
  · obtain ⟨D, hD⟩ := exists_variation_series (3 * p) (X ^ j) (by simp [Nat.pos_iff_ne_zero.mp hj])
    obtain ⟨C, I, hL⟩ := S.exists_paddedInverse
    have hsig := S.isCycSignal
    rw [commutator_core hp hL hû0 hsig D (X ^ j) hD Xs (by omega)]
    have hRD : coeff i (serD D Xs * S.û⁻¹ -
        cycApply (cycProj S.L jtSeries S.û) (serD D Xs * S.û⁻¹)) = 0 := by
      refine R_vanish hp _ _ (StripMasks S d).1 (serD D Xs) (serD D f) ?_ ?_ H1 hi hir
      · rw [hX]; exact serD_X_pow_mul D f r
      · intro k hk
        apply hXA
        intro h0
        apply hk
        rw [coeff_serD, h0, map_zero]
    have hQD : coeff i (cycApply (cycProj S.L jtSeries S.û)
        (serD D ((jtSeries : LambdaField⟦X⟧) * Xs) * ((jtSeries : LambdaField⟦X⟧) * S.û)⁻¹)) = 0 := by
      refine Q_vanish hp _ _ (StripMasks S d).2 (serD D ((jtSeries : LambdaField⟦X⟧) * Xs))
        (serD D (jtSeries * f)) ?_ ?_ H2 hi hir
      · rw [hZ]; exact serD_X_pow_mul D _ r
      · intro k hk
        apply hHB
        intro h0
        apply hk
        rw [coeff_serD, h0, map_zero]
    rw [hbi, map_zero, hRD, hQD]
    ring

end SkewRestorationClock.Domino
