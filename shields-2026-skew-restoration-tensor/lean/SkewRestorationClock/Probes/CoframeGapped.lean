/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CoframeGapped.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.GappedInverse
import SkewRestorationClock.Probes.CoframeRow

/-!
# The coframe input for a signal that is a gapped inverse

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`).

When the two words of a composite agree away from the gaps of a pattern `Yp` (and `Yp 1` holds, and no gap
is `≡ 1 (mod p)`), the signal `U` of the composite has the coefficients of the gapped inverse below its span
(`diagU_coeff_gapU`).  For a marked inner of width `1` whose port label is `Y` in both reads, the coframe
input `CoframeOf` then holds for every outer `A` whose coarse indices stay below the span of the strip
(`coframeOf_gapped`): the coefficient `U_1 = -h_1` is nonzero, and the coarse square of `A` at the
letters `U_{p i + 1} / U_1` has a padded inverse by `exists_gapped_injective`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon PowerSeries

/-- **The signal of a composite whose words agree away from the gaps is the gapped inverse below its
span.** -/
theorem diagU_coeff_gapU {B : Diagram} (hB : IsConnectedSkew B) (Yp : ℕ → Prop) [DecidablePred Yp]
    (hX0 : wordX B 0 = 0) (hXY : ∀ k, 1 ≤ k → k < span B → (wordX B k = 1 ↔ Yp k))
    (hY : ∀ k, 1 ≤ k → k < span B → (wordY B k = 1 ↔ Yp k)) (hYend : wordY B (span B) = 0)
    (hsp : 1 ≤ span B) :
    ∀ k, k < span B → coeff k (diagU B) = algebraMap Lambda LambdaField (gapU Yp k) := by
  set v : LambdaField⟦X⟧ := PowerSeries.mk fun k =>
    if k < span B then algebraMap Lambda LambdaField (gapU Yp k) else 0 with hv
  have hv0 : coeff 0 v = 1 := by
    rw [hv, coeff_mk, if_pos (by omega), gapU_zero, map_one]
  have hvY : ∀ k, 1 ≤ k → k ≤ span B → wordY B k = 0 → coeff k v = 0 := by
    intro k hk1 hk2 hk0
    rw [hv, coeff_mk]
    by_cases hlt : k < span B
    · rw [if_pos hlt, gapU_of_gap Yp (by omega) (fun h => by
        have := (hY k hk1 hlt).2 h; omega), map_zero]
    · rw [if_neg hlt]
  have hvX : ∀ i, i < span B → wordX B i = 1 → coeff i (jtSeries * v) = 0 := by
    intro i hi hx
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; omega
      · exact h
    have hYi : Yp i := (hXY i hi0 hi).1 hx
    rw [PowerSeries.coeff_mul]
    have hrw : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) i,
        coeff q.1 jtSeries * coeff q.2 v =
          algebraMap Lambda LambdaField (hPos q.1 * gapU Yp q.2) := by
      intro q hq
      have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rw [hv, coeff_mk, if_pos (by omega), map_mul]
      unfold jtSeries
      rw [coeff_mk, Strip.hh_natCast]
    rw [Finset.sum_congr rfl hrw, ← map_sum]
    have hsum : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) i, hPos q.1 * gapU Yp q.2 = 0 := by
      rw [← Finset.Nat.sum_antidiagonal_swap (f := fun q => hPos q.1 * gapU Yp q.2)]
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
        hPos_zero, one_mul]
      have := gapU_of_mem Yp hi0 hYi
      rw [Fin.sum_univ_eq_sum_range (fun j => hPos (i - j) * gapU Yp j) i] at this
      rw [this]; ring
    rw [hsum, map_zero]
  have key := diagU_unique hB hv0 hvY hvX
  intro k hk
  rw [key k hk.le, hv, coeff_mk, if_pos hk]

/-- **One read of the coframe input at a gapped inverse**: `U_1 ≠ 0` and the coarse square of `A` at the
letters `U_{p i + 1} / U_1` has a padded inverse. -/
theorem gapped_read {B A : Diagram} {p : ℕ} (hp : 1 < p) (hA : IsConnectedSkew A)
    (Yp : ℕ → Prop) [DecidablePred Yp] (hYp1 : Yp 1)
    (hg : ∀ k, 0 < k → ¬ Yp k → k % p ≠ 1) (h1 : 1 < span B)
    (hcoef : ∀ k, k < span B → coeff k (diagU B) = algebraMap Lambda LambdaField (gapU Yp k))
    (hAspan : ∀ i, i ≤ span A → i * p + 1 < span B) :
    coeff 1 (diagU B) ≠ 0 ∧
      ∃ Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
          LambdaField,
        IsPaddedInverse (mulMat (Prof.span (cellProfile A).2)
          (PowerSeries.mk fun i => coeff (i * p + 1) (diagU B) / coeff 1 (diagU B))) Lc
          (Finset.univ.image (Prof.properCol (cellProfile A).2))
          (Finset.univ.image (Prof.properRow (cellProfile A).2)) := by
  refine ⟨?_, ?_⟩
  · rw [hcoef 1 h1, gapU_one Yp hYp1, map_neg]
    refine neg_ne_zero.2 fun h => ?_
    have := (IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm)
    exact MvPolynomial.X_ne_zero _ this
  · obtain ⟨φ, hinj, hφ⟩ := exists_gapped_injective p Yp hp hg hYp1
    obtain ⟨Lc, hLc⟩ := exists_coarse_paddedInverse (cellProfile A).2 hinj
    refine ⟨Lc, ?_⟩
    have hsp : Prof.span (cellProfile A).2 = span A := span_cellProfile hA
    have hcong : mulMat (Prof.span (cellProfile A).2)
        (PowerSeries.mk fun i => coeff (i * p + 1) (diagU B) / coeff 1 (diagU B)) =
        mulMat (Prof.span (cellProfile A).2) (coarseSeries φ) := by
      refine mulMat_congr fun n hn => ?_
      rw [coeff_mk, coeff_coarseSeries, hφ n, hcoef _ (hAspan n (by omega)), hcoef 1 h1]
    rw [hcong]
    exact hLc

/-- **The coframe input for a signal that is a gapped inverse** (mark of width one, port label `Y` in both
reads). -/
theorem coframeOf_gapped {ω : MarkedInner} {R A : Diagram} {p : ℕ} (hω : ω.IsLegal) (hp : 1 < p)
    (hR : IsConnectedSkew R) (hA : IsConnectedSkew A) (hwid : ω.width = 1) (hW : ω.W.Nonempty)
    (hYa : xPortLabel ω.case = Label.Y) (hYb : xPortLabel ω.rotate.case = Label.Y)
    (Yp Yq : ℕ → Prop) [DecidablePred Yp] [DecidablePred Yq] (hYp1 : Yp 1) (hYq1 : Yq 1)
    (hgp : ∀ k, 0 < k → ¬ Yp k → k % p ≠ 1) (hgq : ∀ k, 0 < k → ¬ Yq k → k % p ≠ 1)
    (h1 : 1 < span (ω.compose R)) (h1' : 1 < span (ω.rotate.compose (rotate R)))
    (hcoef : ∀ k, k < span (ω.compose R) →
      coeff k (diagU (ω.compose R)) = algebraMap Lambda LambdaField (gapU Yp k))
    (hcoef' : ∀ k, k < span (ω.rotate.compose (rotate R)) →
      coeff k (diagU (ω.rotate.compose (rotate R))) = algebraMap Lambda LambdaField (gapU Yq k))
    (hAspan : ∀ i, i ≤ span A → i * p + 1 < span (ω.compose R))
    (hAspan' : ∀ i, i ≤ span (rotate A) → i * p + 1 < span (ω.rotate.compose (rotate R))) :
    CoframeOf ω R A p := by
  have hωr := MarkedInner.isLegal_rotate hω
  have hWr : ω.rotate.W.Nonempty := by
    have hup : ω.upper.Nonempty := by
      unfold MarkedInner.upper SkewGluing.translate; exact hW.image _
    show (SkewGluing.rotate ω.upper).Nonempty
    unfold SkewGluing.rotate; exact hup.image _
  have hwidr : ω.rotate.width = 1 := by rw [MarkedInner.width_rotate]; exact hwid
  have hone : ∀ {μ : MarkedInner}, μ.width = 1 → μ.W.Nonempty → ∀ s t : ℕ, μ.HasPhases s t →
      s = 1 := by
    intro μ hμ hWμ s t hph
    rcases hph with ⟨hWe, -, -⟩ | ⟨-, hP⟩
    · exact absurd hWμ (by rw [hWe]; exact Finset.not_nonempty_empty)
    · have h1 := hP.1
      have h2 := hP.2.1
      have e : (μ.widthZ : ℤ) = ((μ.width : ℕ) : ℤ) := rfl
      rw [e, hμ] at h2
      omega
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨s1, t1, hph'⟩ := MarkedInner.IsLegal.exists_hasPhases hωr
  obtain ⟨⟨hs1, -, ht1, -⟩, -⟩ := MarkedInner.HasPhases.facts hωr hph'
  obtain ⟨s'', rfl⟩ := Int.eq_ofNat_of_zero_le hs1
  obtain ⟨t'', rfl⟩ := Int.eq_ofNat_of_zero_le ht1
  have e1 : s' = 1 := hone hwid hW _ _ hph
  have e2 : s'' = 1 := hone hwidr hWr _ _ hph'
  subst e1; subst e2
  have d1 : diagSignal (ω.compose R) (xPortLabel ω.case) = diagU (ω.compose R) := by
    rw [hYa]; rfl
  have d2 : diagSignal (ω.rotate.compose (rotate R)) (xPortLabel ω.rotate.case) =
      diagU (ω.rotate.compose (rotate R)) := by
    rw [hYb]; rfl
  have hAr := isConnectedSkew_rotate hA
  obtain ⟨n1, Lc⟩ := gapped_read hp hA Yp hYp1 hgp h1 hcoef hAspan
  obtain ⟨n2, Lc'⟩ := gapped_read hp hAr Yq hYq1 hgq h1' hcoef' hAspan'
  refine ⟨1, t', 1, t'', PowerSeries.mk fun i => coeff (i * p + 1) (diagU (ω.compose R)) /
      coeff 1 (diagU (ω.compose R)),
    PowerSeries.mk fun i => coeff (i * p + 1) (diagU (ω.rotate.compose (rotate R))) /
      coeff 1 (diagU (ω.rotate.compose (rotate R))), hph, hph', ?_, ?_, ?_, ?_, Lc, Lc'⟩
  · rw [d1]; exact n1
  · rw [d2]; exact n2
  · intro i; rw [coeff_mk, d1]
  · intro i; rw [coeff_mk, d2]

end SkewRestorationClock.Probes
