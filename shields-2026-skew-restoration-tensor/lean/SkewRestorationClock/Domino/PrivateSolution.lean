/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateSolution.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateSlot
import SkewRestorationClock.Domino.PrivateWalk3

/-!
# A solution of the repeated union: the private coefficients of `b = X/u` vanish

Formalizes `shields-2026-skew-restoration-clock.tex`, `sec:private-period`: "Let `X, 𝓗X` be a solution
in the repeated union starting at `r ≥ 0`, and put `b = X/u`.  In `b = (1 - P)(X/u) + P((𝓗X)/v)` each
summand vanishes on private rows through `r + b_*`, since all its seats have `k ≥ r` in
`eq:slot-response`."

* `coeff_cycApply_sum`, `coeff_mul_sum`: a coefficient of `M (Y w)` (resp. `Y w`) at row `i` is the sum of
  `Y_k` times the coefficient of `M (z^k w)` over `k < i + p`: the infinite sum `Y = Σ Y_k z^k`
  needs only the finitely many `k` below `i + p`.
* `private_b_vanish`: for a series `Xs = z^r f` supported on the input label `A` with `𝓗 Xs`
  supported on the output label `B`, if the responses at the seats of `A` and `B` vanish on the
  private rows (`eq:slot-response`), then `[z^i] (Xs / û) = 0` for every private row
  `i ≤ r + d - 2`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem decomp_tail (Y : LambdaField⟦X⟧) (N : ℕ) :
    ∃ Y' : LambdaField⟦X⟧, Y = (∑ k ∈ Finset.range N, C (coeff k Y) * X ^ k) + X ^ N * Y' := by
  have : (X : LambdaField⟦X⟧) ^ N ∣ Y - ∑ k ∈ Finset.range N, C (coeff k Y) * X ^ k := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, map_sum]
    simp only [coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hn'; exact absurd (Finset.mem_range.mpr hn) hn'
  obtain ⟨g, hg⟩ := this
  exact ⟨g, by rw [← hg]; ring⟩

theorem coeff_mul_sum (hp : 0 < p) (Y w : LambdaField⟦X⟧) (i : ℕ) :
    coeff i (Y * w) = ∑ k ∈ Finset.range (i + p), coeff k Y * coeff i (X ^ k * w) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : i + 1 ≤ i + p))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [coeff_X_pow_mul', if_pos (by omega)]
  · intro k hk hn
    rw [Finset.mem_range] at hk hn
    rw [coeff_X_pow_mul', if_neg (by omega), mul_zero]

theorem coeff_cycApply_sum (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (Y w : LambdaField⟦X⟧) (i : ℕ) :
    coeff i (cycApply M (Y * w)) =
      ∑ k ∈ Finset.range (i + p), coeff k Y * coeff i (cycApply M (X ^ k * w)) := by
  obtain ⟨Y', hY⟩ := decomp_tail Y (i + p)
  have hexp : Y * w = (∑ k ∈ Finset.range (i + p), C (coeff k Y) * (X ^ k * w)) +
      X ^ (i + p) * (Y' * w) := by
    have := congrArg (fun z => z * w) hY
    simp only [add_mul, Finset.sum_mul] at this
    rw [this]
    simp only [mul_assoc]
  rw [hexp, cycApply_arg_add]
  have htail : coeff i (cycApply M (X ^ (i + p) * (Y' * w))) = 0 := by
    rw [show cycApply M (X ^ (i + p) * (Y' * w)) = cycApply M (X ^ (i + p) * (Y' * w)) from rfl,
      coeff_cycApply_series hp]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [sLevel_zero_of_le hp M (by push_cast; omega), mul_zero]
  have hsum : cycApply M (∑ k ∈ Finset.range (i + p), C (coeff k Y) * (X ^ k * w)) =
      ∑ k ∈ Finset.range (i + p), C (coeff k Y) * cycApply M (X ^ k * w) := by
    calc cycApply M (∑ k ∈ Finset.range (i + p), C (coeff k Y) * (X ^ k * w))
        = cycHom M (∑ k ∈ Finset.range (i + p), C (coeff k Y) * (X ^ k * w)) := rfl
      _ = ∑ k ∈ Finset.range (i + p), cycHom M (C (coeff k Y) * (X ^ k * w)) := map_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun k _ => cycApply_C_mul M _ _
  rw [map_add, htail, add_zero, hsum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul]

theorem constantCoeff_jt_mul {û : LambdaField⟦X⟧} (hû0 : constantCoeff û ≠ 0) :
    constantCoeff ((jtSeries : LambdaField⟦X⟧) * û) ≠ 0 := by
  rw [map_mul]; exact mul_ne_zero constantCoeff_jt_ne hû0

/-- **`b = X/u` has vanishing private coefficients through `r + d - 2`**: `Xs = z^r f` with `Xs`
supported on the input label `A` and `𝓗 Xs` on the output label `B`, given the responses at the
occupied seats (`eq:slot-response`). -/
theorem private_b_vanish (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    {û : LambdaField⟦X⟧} (hû0 : constantCoeff û ≠ 0) {g d r : ℕ} (A B : Finset ℕ)
    (Xs f : LambdaField⟦X⟧) (hX : Xs = X ^ r * f)
    (hXA : ∀ k, coeff k Xs ≠ 0 → k % d ∈ A)
    (hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * Xs) ≠ 0 → k % d ∈ B)
    (H1 : ∀ k, k % d ∈ A → ∀ i : ℕ, ¬ (g : ℤ) ∣ (i : ℤ) → (i : ℤ) - k ≤ (d : ℤ) - 2 →
      coeff i (X ^ k * û⁻¹ - cycApply M (X ^ k * û⁻¹)) = 0)
    (H2 : ∀ k, k % d ∈ B → ∀ i : ℕ, ¬ (g : ℤ) ∣ (i : ℤ) → (i : ℤ) - k ≤ (d : ℤ) - 2 →
      coeff i (cycApply M (X ^ k * ((jtSeries : LambdaField⟦X⟧) * û)⁻¹)) = 0)
    {i : ℕ} (hi : ¬ (g : ℤ) ∣ (i : ℤ)) (hir : (i : ℤ) - r ≤ (d : ℤ) - 2) :
    coeff i (Xs * û⁻¹) = 0 := by
  have hW0 := constantCoeff_jt_mul hû0
  have hWne : ((jtSeries : LambdaField⟦X⟧) * û) ≠ 0 := fun h => hW0 (by rw [h]; simp)
  have hb : ((jtSeries : LambdaField⟦X⟧) * Xs) * ((jtSeries : LambdaField⟦X⟧) * û)⁻¹ = Xs * û⁻¹ := by
    apply mul_right_cancel₀ hWne
    have h1 := PowerSeries.inv_mul_cancel ((jtSeries : LambdaField⟦X⟧) * û) hW0
    have h2 := PowerSeries.inv_mul_cancel û hû0
    calc (jtSeries * Xs) * (jtSeries * û)⁻¹ * (jtSeries * û)
        = jtSeries * Xs * ((jtSeries * û)⁻¹ * (jtSeries * û)) := by ring
      _ = jtSeries * Xs := by rw [h1, mul_one]
      _ = Xs * û⁻¹ * (jtSeries * û) := by
        calc jtSeries * Xs = jtSeries * Xs * (û⁻¹ * û) := by rw [h2, mul_one]
          _ = _ := by ring
  have hge : ∀ k, coeff k Xs ≠ 0 → r ≤ k := by
    intro k hk
    by_contra h
    apply hk
    rw [hX, coeff_X_pow_mul', if_neg h]
  have hge' : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * Xs) ≠ 0 → r ≤ k := by
    intro k hk
    by_contra h
    apply hk
    rw [hX, show (jtSeries : LambdaField⟦X⟧) * (X ^ r * f) = X ^ r * (jtSeries * f) by ring,
      coeff_X_pow_mul', if_neg h]
  have part1 : coeff i (Xs * û⁻¹ - cycApply M (Xs * û⁻¹)) = 0 := by
    rw [map_sub, coeff_mul_sum hp, coeff_cycApply_sum hp, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : coeff k Xs = 0
    · rw [hk]; simp
    · have hkr : (r : ℤ) ≤ k := by exact_mod_cast hge k hk
      have h := H1 k (hXA k hk) i hi (by omega)
      rw [map_sub] at h
      rw [← mul_sub, h, mul_zero]
  have part2 : coeff i (cycApply M (Xs * û⁻¹)) = 0 := by
    rw [← hb, coeff_cycApply_sum hp]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : coeff k ((jtSeries : LambdaField⟦X⟧) * Xs) = 0
    · rw [hk, zero_mul]
    · have hkr : (r : ℤ) ≤ k := by exact_mod_cast hge' k hk
      rw [H2 k (hHB k hk) i hi (by omega), mul_zero]
  have := sub_add_cancel (Xs * û⁻¹) (cycApply M (Xs * û⁻¹))
  rw [← this, map_add, part1, part2, add_zero]

/-- **S2 for a strip**: a solution `Xs = z^r f` of the repeated union (input label `A`, output label
`B` of `StripMasks`) has `[z^i] (Xs / û) = 0` on every private row `i ≤ r + d - 2`. -/
theorem strip_b_vanish (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d r : ℕ} (hd : 0 < d)
    (hgd : g ∣ d) (hdp : d ∣ p)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (Xs f : LambdaField⟦X⟧) (hX : Xs = X ^ r * f)
    (hXA : ∀ k, coeff k Xs ≠ 0 → k % d ∈ (StripMasks S d).1)
    (hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * Xs) ≠ 0 → k % d ∈ (StripMasks S d).2)
    {i : ℕ} (hi : ¬ (g : ℤ) ∣ (i : ℤ)) (hir : (i : ℤ) - r ≤ (d : ℤ) - 2) :
    coeff i (Xs * S.û⁻¹) = 0 := by
  cases S with
  | inp S' =>
    have hû0 := S'.û_const_ne hp
    refine private_b_vanish hp (cycProj S'.L jtSeries S'.û) hû0 _ _ Xs f hX hXA hHB ?_ ?_ hi hir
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
    refine private_b_vanish hp (cycProj S'.L jtSeries S'.û) hû0 _ _ Xs f hX hXA hHB ?_ ?_ hi hir
    · intro k hk i' hi' hik
      obtain ⟨c, hc, hck⟩ := Finset.mem_image.mp hk
      exact slot_in hp S'.hL hû0 hd hgd hdp hJ ⟨c, hc, hck⟩ hi' hik
    · intro k hk i' hi' hik
      rcases Finset.mem_union.mp hk with h | h
      · obtain ⟨c, hc, hck⟩ := Finset.mem_image.mp h
        exact slot_out hp S'.hL hû0 hd hgd hdp hJ ⟨c, (Finset.mem_filter.mp hc).2, hck⟩ hi' hik
      · exact slot_outseat hp hû0 S'.r rfl hd hgd hdp hJ (Finset.mem_singleton.mp h).symm hi' hik

/-- **S3, the statement of the paper** (proved for `r ≤ p`, `d ∣ p` and a joint period `d` of the private
levels in `strip_commutator_vanish`, `PrivateCommutator`; this Prop omits those hypotheses): for a solution `Xs = z^r f` of the repeated union
and `b = Xs / û`, "on those rows `[M_b, P] f = 0` for every monomial `f = e_j`, `j ≥ 0`", i.e. the
coefficient at every private row `i ≤ r + d - 2` of `b · P(z^j) - P(b z^j)` vanishes.  The paper
derives it from `eq:period-motion` for a derivation `∂_f` with `∂_f 𝓗 = 𝓗 f` (the commutator equals
`∂_f b + (∂_f log a) b - (1 - P)(∂_f X / u) - P(∂_f (𝓗 X) / v)`, and each term has the support
restrictions of `private_b_vanish`); the derivation identity is `commutator_core`. -/
def StripCommutatorVanish (S : AnyStrip LambdaField p jtSeries) (g d : ℕ) : Prop :=
  ∀ (r : ℕ) (Xs f : LambdaField⟦X⟧), Xs = X ^ r * f →
    (∀ k, coeff k Xs ≠ 0 → k % d ∈ (StripMasks S d).1) →
    (∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * Xs) ≠ 0 → k % d ∈ (StripMasks S d).2) →
    ∀ (j i : ℕ), ¬ (g : ℤ) ∣ (i : ℤ) → (i : ℤ) - r ≤ (d : ℤ) - 2 →
      coeff i ((Xs * S.û⁻¹) * cycApply (cycProj S.L jtSeries S.û) (X ^ j) -
        cycApply (cycProj S.L jtSeries S.û) ((Xs * S.û⁻¹) * X ^ j)) = 0

end SkewRestorationClock.Domino
