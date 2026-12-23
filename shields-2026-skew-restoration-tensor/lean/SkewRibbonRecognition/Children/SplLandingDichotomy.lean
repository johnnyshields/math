-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplLandingDichotomy.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplLandingDichotomy.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplLandingDichotomy.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.SplOutcomeZero

/-!
# The dichotomy in the landing field, and the clock series against the landing letters

* `twistClock_coeff_le`: `[u^k](C ϑ₀ - returnedTail) = -hMix k` for `k ≤ M`, so the twisted clock is
  `-R(u)` for `R = mk (hMix L s)` through degree `M` (the sign is `ε = -1`).
* `twistClockSeries_coeff_eq`: for every integer `m` and `k ≤ M`, the coefficients of
  `twistClockSeries L s m` are those of the integer power of `-R(u)` (`negRPow`).
* `landing_dichotomy`: the dichotomy of `matrixPowers_landing_neutral` read in the landing field at
  the letters `hMix`, with `H̄_k = [u^k]twistClockSeries / [u^0]twistClockSeries`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewCofactorIndependence Polynomial PowerSeries

section Series

variable {K : Type*} [Field K]

theorem coeff_mul_zero_low (x y : PowerSeries K) (N : ℕ) (hx : ∀ k ≤ N, coeff k x = 0) :
    ∀ n ≤ N, coeff n (x * y) = 0 := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_eq_zero fun p hp => by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hx p.1 (by omega), zero_mul]

theorem agree_mul {f g f' g' : PowerSeries K} (N : ℕ) (h1 : ∀ k ≤ N, coeff k f = coeff k f')
    (h2 : ∀ k ≤ N, coeff k g = coeff k g') : ∀ k ≤ N, coeff k (f * g) = coeff k (f' * g') := by
  intro n hn
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

theorem agree_pow {f f' : PowerSeries K} (N : ℕ) (h : ∀ k ≤ N, coeff k f = coeff k f') (m : ℕ) :
    ∀ k ≤ N, coeff k (f ^ m) = coeff k (f' ^ m) := by
  induction m with
  | zero => intro k _; simp
  | succ m ih => rw [pow_succ, pow_succ]; exact agree_mul N ih h

theorem agree_inv {a b : PowerSeries K} (N : ℕ) (h : ∀ k ≤ N, coeff k a = coeff k b)
    (ha : constantCoeff a ≠ 0) : ∀ k ≤ N, coeff k a⁻¹ = coeff k b⁻¹ := by
  have hb : constantCoeff b ≠ 0 := by
    have := h 0 (Nat.zero_le _)
    rwa [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, ← this] at *  <;> exact ha
  have key : a⁻¹ - b⁻¹ = a⁻¹ * (b - a) * b⁻¹ := by
    have h1 : a * a⁻¹ = 1 := PowerSeries.mul_inv_cancel _ ha
    have h2 : b * b⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hb
    linear_combination (-(a⁻¹)) * h2 + b⁻¹ * h1
  intro n hn
  have hx : ∀ k ≤ N, coeff k (b - a) = 0 := fun k hk => by
    rw [map_sub, h k hk, sub_self]
  have h3 := coeff_mul_zero_low (b - a) a⁻¹ N hx n hn
  have h4 : ∀ k ≤ N, coeff k ((b - a) * a⁻¹) = 0 := coeff_mul_zero_low _ _ N hx
  have h5 := coeff_mul_zero_low _ b⁻¹ N h4 n hn
  have : coeff n (a⁻¹ - b⁻¹) = 0 := by
    rw [key, show a⁻¹ * (b - a) * b⁻¹ = (b - a) * a⁻¹ * b⁻¹ by ring]; exact h5
  rw [map_sub, sub_eq_zero] at this
  exact this

end Series

namespace Comparison

variable {L : LandingData}

theorem twistClock_coeff_le (s k : ℕ) (hk : k ≤ L.M) :
    PowerSeries.coeff k (twistClock L s) = -hMix L s k := by
  unfold twistClock
  rw [map_sub]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_returnedTail, PowerSeries.constantCoeff_C]
    simp only [hMix, ite_true]
    rw [sub_zero, neg_neg]
    rfl
  · rw [PowerSeries.coeff_C, if_neg (by omega), zero_sub]
    simp only [returnedTail, map_sum, PowerSeries.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp [hMix, show k ≠ 0 by omega]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hn; exact absurd (Finset.mem_Icc.mpr ⟨hk1, hk⟩) hn

/-- The integer power of `-R(u)`, `R = mk (hMix L s)`. -/
noncomputable def negRPow (L : LandingData) (s : ℕ) (m : ℤ) : PowerSeries (CoordField (LandingCoords L)) :=
  if 0 ≤ m then (-PowerSeries.mk (hMix L s)) ^ m.toNat
  else ((-PowerSeries.mk (hMix L s)) ^ (-m).toNat)⁻¹

theorem twistClockSeries_coeff_eq (s : ℕ) (m : ℤ) :
    ∀ k ≤ L.M, PowerSeries.coeff k (twistClockSeries L s m) = PowerSeries.coeff k (negRPow L s m) := by
  have hbase : ∀ k ≤ L.M, PowerSeries.coeff k (twistClock L s) =
      PowerSeries.coeff k (-PowerSeries.mk (hMix L s)) := fun k hk => by
    rw [twistClock_coeff_le s k hk]; simp
  unfold twistClockSeries negRPow
  split_ifs
  · exact agree_pow L.M hbase _
  · refine agree_inv L.M (agree_pow L.M hbase _) ?_
    exact constantCoeff_twistClock_pow_ne s _

end Comparison

theorem tprod_map {K K' : Type*} [Field K] [Field K'] (f : K →+* K') (M : ℕ) (h : ℕ → K)
    (C : K[X]) : (tprod M h C).map f = tprod M (fun k => f (h k)) (C.map f) := by
  ext j
  rw [Polynomial.coeff_map, coeff_tprod, coeff_tprod]
  split_ifs
  · rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, Polynomial.coeff_map]
  · simp

/-- **The dichotomy in the landing field.**  The statement of `matrixPowers_landing_neutral` read at
the landing letters `hMix`, with `H̄_k = [u^k]twistClockSeries / [u^0]twistClockSeries`. -/
theorem landing_dichotomy {L : LandingData} (s : ℕ) (t0 : CoordField (BigCoords L)) (m : ℤ)
    (h :
      let hN := Function.update (hL L s) L.M t0
      let G := coframeOf hN (betaDiagramOf (cellProfile L.V).2)
      let C := leftCoframeOf hN (betaDiagramOf (cellProfile L.V).2)
      let G' := coframeOf hN (betaDiagramOf (cellProfile L.V').2)
      let C' := leftCoframeOf hN (betaDiagramOf (cellProfile L.V').2)
      let ρ : ℕ → CoordField (BigCoords L) :=
        fun k => landingToBig L (PowerSeries.coeff k (twistClockSeries L s m))
      (G = G' ∧ tprod L.M (fun k => ρ k / ρ 0) C = tprod L.M (fun k => ρ k / ρ 0) C') ∨
      (G = tprod L.M (fun k => ρ k / ρ 0) C' ∧ tprod L.M (fun k => ρ k / ρ 0) C = G')) :
    let Hb : ℕ → CoordField (LandingCoords L) := fun k =>
      PowerSeries.coeff k (twistClockSeries L s m) / PowerSeries.coeff 0 (twistClockSeries L s m)
    let G := coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)
    let C := leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)
    let G' := coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2)
    let C' := leftCoframeOf (hMix L s) (betaDiagramOf (cellProfile L.V').2)
    (G = G' ∧ tprod L.M Hb C = tprod L.M Hb C') ∨ (G = tprod L.M Hb C' ∧ tprod L.M Hb C = G') := by
  dsimp only at h ⊢
  have hx0 := span_profile_xi L
  have hx0' := span_profile_xi' L
  have hinj := Polynomial.map_injective (landingToBig L) (landingToBig L).injective
  rw [coframeOf_hN_map s t0 _ hx0, coframeOf_hN_map s t0 _ hx0',
    leftCoframeOf_hN_map s t0 _ hx0, leftCoframeOf_hN_map s t0 _ hx0'] at h
  have hmap : ∀ C : Polynomial (CoordField (LandingCoords L)),
      tprod L.M (fun k => landingToBig L (PowerSeries.coeff k (twistClockSeries L s m)) /
        landingToBig L (PowerSeries.coeff 0 (twistClockSeries L s m))) (C.map (landingToBig L)) =
      (tprod L.M (fun k => PowerSeries.coeff k (twistClockSeries L s m) /
        PowerSeries.coeff 0 (twistClockSeries L s m)) C).map (landingToBig L) := by
    intro C
    rw [tprod_map]
    congr 1
    funext k
    rw [map_div₀]
  rw [hmap, hmap] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hinj h1, hinj h2⟩
  · exact Or.inr ⟨hinj h1, hinj h2⟩

end SkewRibbonRecognition
