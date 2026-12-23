/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CoframeRational.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.RationalGapped
import SkewRestorationClock.Probes.CoframeGapped

/-!
# The coframe input for a signal that is a rational gapped inverse

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`).

When the two words of a composite follow the patterns `Xp`, `Yp` of `RationalGapped` below a position `K` and
vanish from `K` to the span, the signal `U` of the composite has the coefficients of `ratU` below `K`
(`diagU_coeff_ratU`).  `coframeOf_rational` is the coframe input for a mark of period `p` and width two with
port label `Y` in both reads, whose phases are `s` and `s'`: the coefficient `U_s` is a unit of
`Λ[1/(h_1 h_2)]` and the coarse square of every outer at the letters `U_{p i + s} / U_s` has a padded inverse
(`exists_rational_injective`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon PowerSeries

/-- **The signal of a composite whose words follow the patterns below `K` is `ratU` below `K`.** -/
theorem diagU_coeff_ratU {B : Diagram} (hB : IsConnectedSkew B) (Yp Xp : ℕ → Prop)
    [DecidablePred Yp] [DecidablePred Xp] {K : ℕ} (hK : K ≤ span B) (hK0 : 1 ≤ K)
    (hX0 : wordX B 0 = 0) (hXp : ∀ k, 1 ≤ k → k < K → (wordX B k = 1 ↔ Xp k))
    (hYp : ∀ k, 1 ≤ k → k < K → (wordY B k = 1 ↔ Yp k))
    (hYend : ∀ k, K ≤ k → k ≤ span B → wordY B k = 0)
    (hXend : ∀ i, K ≤ i → i < span B → wordX B i = 0)
    (hb : ∀ i, 1 ≤ i → Xp i → Yp i ∨ (¬ Yp i ∧ 2 ≤ i ∧ Yp (i - 1) ∧ ¬ Xp (i - 1))) :
    ∀ k, k < K → coeff k (diagU B) = lamLift (ratU Yp Xp k) := by
  set v : LambdaField⟦X⟧ := PowerSeries.mk fun k =>
    if k < K then lamLift (ratU Yp Xp k) else 0 with hv
  have hv0 : coeff 0 v = 1 := by
    rw [hv, coeff_mk, if_pos (by omega), ratU_zero, map_one]
  have hvY : ∀ k, 1 ≤ k → k ≤ span B → wordY B k = 0 → coeff k v = 0 := by
    intro k hk1 hk2 hk0
    rw [hv, coeff_mk]
    by_cases hlt : k < K
    · rw [if_pos hlt, ratU_of_gap Yp Xp (by omega) (fun h => by
        have := (hYp k hk1 hlt).2 h; omega), map_zero]
    · rw [if_neg hlt]
  have hvX : ∀ i, i < span B → wordX B i = 1 → coeff i (jtSeries * v) = 0 := by
    intro i hi hx
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; omega
      · exact h
    have hiK : i < K := by
      by_contra hge
      have := hXend i (by omega) hi
      omega
    have hXi : Xp i := (hXp i hi0 hiK).1 hx
    rw [PowerSeries.coeff_mul]
    have hrw : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) i,
        coeff q.1 jtSeries * coeff q.2 v = lamLift (aL q.1 * ratU Yp Xp q.2) := by
      intro q hq
      have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rw [hv, coeff_mk, if_pos (by omega), map_mul, lamLift_aL]
      unfold jtSeries
      rw [coeff_mk, Strip.hh_natCast]
    rw [Finset.sum_congr rfl hrw, ← map_sum]
    have hsum : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) i, aL q.1 * ratU Yp Xp q.2 = 0 := by
      rw [← Finset.Nat.sum_antidiagonal_swap (f := fun q => aL q.1 * ratU Yp Xp q.2)]
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have := ratU_eq Yp Xp hb hi0 hXi
      simpa using this
    rw [hsum, map_zero]
  have key := diagU_unique hB hv0 hvY hvX
  intro k hk
  rw [key k (by omega), hv, coeff_mk, if_pos hk]

/-- **One read of the coframe input at a rational gapped inverse.** -/
theorem rational_read {B A : Diagram} {p s e : ℕ} (hA : IsConnectedSkew A) (Yp Xp : ℕ → Prop)
    [DecidablePred Yp] [DecidablePred Xp] (hp : 2 < p) (hsp : s < p) (hse : s + e = 2)
    (hX1 : ¬ Xp 1) (hX2 : Xp 2)
    (hcase : (s = 1 ∧ e = 1 ∧ Yp 1 ∧ ¬ Yp 2) ∨ (s = 2 ∧ e = 0 ∧ ¬ Yp 1 ∧ Yp 2))
    (hnon : ∀ i, Yp (p * i + s))
    (ha : ∀ k, 1 ≤ k → Yp k → ¬ Xp k → Xp (k + 1) ∧ ¬ Yp (k + 1)) {K : ℕ}
    (hcoef : ∀ k, k < K → coeff k (diagU B) = lamLift (ratU Yp Xp k))
    (hAspan : ∀ i, i ≤ span A → i * p + s < K) (hsK : s < K) :
    coeff s (diagU B) ≠ 0 ∧
      ∃ Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
          LambdaField,
        IsPaddedInverse (mulMat (Prof.span (cellProfile A).2)
          (PowerSeries.mk fun i => coeff (i * p + s) (diagU B) / coeff s (diagU B))) Lc
          (Finset.univ.image (Prof.properCol (cellProfile A).2))
          (Finset.univ.image (Prof.properRow (cellProfile A).2)) := by
  have hu := ratU_s_isUnit s e Yp Xp hX1 hX2 hcase
  have hne : lamLift (ratU Yp Xp s) ≠ 0 := by
    have := hu.map lamLift
    exact this.ne_zero
  refine ⟨by rw [hcoef s hsK]; exact hne, ?_⟩
  obtain ⟨φ, hinj, hφ⟩ := exists_rational_injective p s e Yp Xp hp hsp hse hX1 hX2 hcase hnon ha
  obtain ⟨Lc, hLc⟩ := exists_coarse_paddedInverse (cellProfile A).2 hinj
  refine ⟨Lc, ?_⟩
  have hsp' : Prof.span (cellProfile A).2 = span A := span_cellProfile hA
  have hinv : lamLift (Ring.inverse (ratU Yp Xp s)) = (lamLift (ratU Yp Xp s))⁻¹ := by
    have h1 := congrArg lamLift (Ring.mul_inverse_cancel _ hu)
    rw [map_mul, map_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hcong : mulMat (Prof.span (cellProfile A).2)
      (PowerSeries.mk fun i => coeff (i * p + s) (diagU B) / coeff s (diagU B)) =
      mulMat (Prof.span (cellProfile A).2) (coarseSeries φ) := by
    refine mulMat_congr fun n hn => ?_
    rw [coeff_mk, coeff_coarseSeries, hφ n, hcoef _ (hAspan n (by omega)), hcoef s hsK, hinv,
      div_eq_mul_inv]
  rw [hcong]
  exact hLc

/-- **The coframe input for a signal that is a rational gapped inverse** (width two, port label `Y` in both
reads, phases `s` and `s'`). -/
theorem coframeOf_rational {ω : MarkedInner} {R A : Diagram} {p s e s' e' K K' : ℕ}
    (hω : ω.IsLegal) (hp : 2 < p) (hsp : s < p) (hsp' : s' < p) (hse : s + e = 2)
    (hse' : s' + e' = 2) (hR : IsConnectedSkew R) (hA : IsConnectedSkew A)
    (hYa : xPortLabel ω.case = Label.Y) (hYb : xPortLabel ω.rotate.case = Label.Y)
    (hs : ∀ s0 t0 : ℕ, ω.HasPhases s0 t0 → s0 = s)
    (hs' : ∀ s0 t0 : ℕ, ω.rotate.HasPhases s0 t0 → s0 = s')
    (Yp Xp Yq Xq : ℕ → Prop) [DecidablePred Yp] [DecidablePred Xp] [DecidablePred Yq]
    [DecidablePred Xq] (hX1 : ¬ Xp 1) (hX2 : Xp 2)
    (hcase : (s = 1 ∧ e = 1 ∧ Yp 1 ∧ ¬ Yp 2) ∨ (s = 2 ∧ e = 0 ∧ ¬ Yp 1 ∧ Yp 2))
    (hnon : ∀ i, Yp (p * i + s))
    (ha : ∀ k, 1 ≤ k → Yp k → ¬ Xp k → Xp (k + 1) ∧ ¬ Yp (k + 1))
    (hX1' : ¬ Xq 1) (hX2' : Xq 2)
    (hcase' : (s' = 1 ∧ e' = 1 ∧ Yq 1 ∧ ¬ Yq 2) ∨ (s' = 2 ∧ e' = 0 ∧ ¬ Yq 1 ∧ Yq 2))
    (hnon' : ∀ i, Yq (p * i + s'))
    (ha' : ∀ k, 1 ≤ k → Yq k → ¬ Xq k → Xq (k + 1) ∧ ¬ Yq (k + 1))
    (hcoef : ∀ k, k < K → coeff k (diagU (ω.compose R)) = lamLift (ratU Yp Xp k))
    (hcoef' : ∀ k, k < K' →
      coeff k (diagU (ω.rotate.compose (rotate R))) = lamLift (ratU Yq Xq k))
    (hAspan : ∀ i, i ≤ span A → i * p + s < K) (hsK : s < K)
    (hAspan' : ∀ i, i ≤ span (rotate A) → i * p + s' < K') (hsK' : s' < K') :
    CoframeOf ω R A p := by
  have hωr := MarkedInner.isLegal_rotate hω
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s'', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t'', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨s1, t1, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hωr
  obtain ⟨⟨hs1, -, ht1, -⟩, -⟩ := MarkedInner.HasPhases.facts hωr hph'
  obtain ⟨s2, rfl⟩ := Int.eq_ofNat_of_zero_le hs1
  obtain ⟨t2, rfl⟩ := Int.eq_ofNat_of_zero_le ht1
  have e1 : s'' = s := hs _ _ hph
  have e2 : s2 = s' := hs' _ _ hph'
  subst e1; subst e2
  have d1 : diagSignal (ω.compose R) (xPortLabel ω.case) = diagU (ω.compose R) := by
    rw [hYa]; rfl
  have d2 : diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case) =
      diagU (ω.rotate.compose (rotate R)) := by
    rw [hYb]; rfl
  have hAr := isConnectedSkew_rotate hA
  obtain ⟨n1, Lc⟩ := rational_read hA Yp Xp hp hsp hse hX1 hX2 hcase hnon ha hcoef hAspan hsK
  obtain ⟨n2, Lc'⟩ := rational_read hAr Yq Xq hp hsp' hse' hX1' hX2' hcase' hnon' ha' hcoef' hAspan'
    hsK'
  refine ⟨s'', t'', s2, t2, PowerSeries.mk fun i => coeff (i * p + s'') (diagU (ω.compose R)) /
      coeff s'' (diagU (ω.compose R)),
    PowerSeries.mk fun i => coeff (i * p + s2) (diagU (ω.rotate.compose (rotate R))) /
      coeff s2 (diagU (ω.rotate.compose (rotate R))), hph, hph', ?_, ?_, ?_, ?_, Lc, Lc'⟩
  · rw [d1]; exact n1
  · rw [d2]; exact n2
  · intro i; rw [coeff_mk, d1]
  · intro i; rw [coeff_mk, d2]

end SkewRestorationClock.Probes
