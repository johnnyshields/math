/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.ExactGrid

/-!
# Regularity of the multiplier at the limit of a deformation

The regularity step of `subsec:reverse-sort`.  Let the heat be given over a ring `R` with a local
homomorphism `π` to the generic field (for instance power series in the deformation parameter and
its value at zero), and let it specialize to the generic heat.  Then the proper square of every
connected word is invertible over `R`: its signal is defined over `R` and specializes to the actual
signal, and the multiplier between two words is regular and specializes to their actual ratio
through every order, the terminal included.

The construction of such a deformed heat from the two sort substitutions is not carried out here.
-/

namespace SkewExistenceAyb.PhaseCoords

open PowerSeries Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids

variable {R : Type*} [CommRing R]

/-- The defining properties of the signal of `T` for the heat `h` over `R`. -/
structure IsSignalOver (h : ℕ → R) (T : Diagram) (u : ℕ → R) : Prop where
  support : ∀ k, k ∉ boundaryY T → u k = 0
  head : u 0 = 1
  test : ∀ k ∈ boundaryX T, k ≠ span T → ∑ j ∈ range (k + 1), h (k - j) * u j = 0

variable (π : R →+* HField) {h : ℕ → R} (hh₀ : ∀ n, π (h n) = hK n)
include hh₀

/-- Every signal over `R` specializes to the actual signal. -/
theorem IsSignalOver.map_eq {T : Diagram} (hT : IsConnectedSkew T) {u : ℕ → R}
    (hu : IsSignalOver h T u) : (fun k => π (u k)) = uA hT := by
  refine eq_uA hT ⟨fun k hk => by rw [hu.support k hk, map_zero],
    by rw [hu.head, map_one], fun k hk hkT => ?_⟩
  have := congrArg π (hu.test k hk hkT)
  rw [map_sum, map_zero] at this
  simpa only [heat, map_mul, hh₀] using this

variable [IsLocalHom π]

/-- **The target square is invertible over `R`**, so the signal of a connected word exists over `R`
and is unique. -/
theorem existsUnique_signalOver {T : Diagram} (hT : IsConnectedSkew T) :
    ∃! u : ℕ → R, IsSignalOver h T u := by
  obtain ⟨S⟩ := nonempty_seats hT
  set hz : ℤ → R := fun d => if 0 ≤ d then h d.toNat else 0 with hhz
  set Q : Matrix (Fin S.rows) (Fin S.rows) R :=
    Matrix.of fun i j => hz ((S.x i.castSucc : ℤ) - S.y j.succ) with hQdef
  set c : Fin S.rows → R := fun i => h (S.x i.castSucc) with hc
  have hQmap : π.mapMatrix Q = S.properMatrix.map (algebraMap Lambda HField) := by
    ext i j
    change π (hz ((S.x i.castSucc : ℤ) - S.y j.succ))
      = algebraMap Lambda HField (hh ((S.x i.castSucc : ℤ) - S.y j.succ))
    simp only [hhz]
    split_ifs with c0
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le c0
      rw [hn, Int.toNat_natCast, hh₀, hh_natCast, hK]
    · rw [hh_of_neg (by omega), map_zero, map_zero]
  have hQ : IsUnit Q.det := by
    refine isUnit_of_map_unit π _ (isUnit_iff_ne_zero.2 ?_)
    rw [RingHom.map_det, hQmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, S.det_properMatrix]
    exact S.properDet_map_ne_zero
  have yinj : Function.Injective S.y := S.y_mono.injective
  -- the tests in matrix form
  have row : ∀ u : ℕ → R, (∀ k, k ∉ boundaryY T → u k = 0) → u 0 = 1 → ∀ i : Fin S.rows,
      ∑ j ∈ range (S.x i.castSucc + 1), h (S.x i.castSucc - j) * u j
        = c i + (Q *ᵥ fun l => u (S.y l.succ)) i := by
    intro u supp u0 i
    set k := S.x i.castSucc with hk
    have e1 : ∑ j ∈ range (k + 1), h (k - j) * u j
        = ∑ j ∈ univ.image S.y, hz ((k : ℤ) - j) * u j := by
      have l : ∑ j ∈ range (k + 1), h (k - j) * u j
          = ∑ j ∈ range (k + 1) ∪ univ.image S.y, hz ((k : ℤ) - j) * u j := by
        rw [← sum_subset subset_union_left fun j _ hj => ?_]
        · refine sum_congr rfl fun j hj => ?_
          rw [mem_range] at hj
          simp only [hhz, ite_eq_left (show (0 : ℤ) ≤ (k : ℤ) - j by omega)]
          rw [show ((k : ℤ) - j).toNat = k - j by omega]
        · rw [mem_range] at hj
          simp only [hhz, ite_eq_right (show ¬(0 : ℤ) ≤ (k : ℤ) - j by omega), zero_mul]
      rw [l, ← sum_subset subset_union_right fun j _ hj => ?_]
      rw [supp j fun m => hj (by rwa [S.image_y]), mul_zero]
    rw [e1, sum_image yinj.injOn, Fin.sum_univ_succ, S.y_zero, u0, mul_one, Nat.cast_zero,
      sub_zero]
    congr 1
  have testSeat : ∀ k ∈ boundaryX T, k ≠ span T → ∃ i : Fin S.rows, S.x i.castSucc = k := by
    intro k hk hkT
    obtain ⟨i, hi⟩ := S.mem_boundaryX.1 hk
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
    · exact ⟨i', hi⟩
    · exact (hkT (hi.symm.trans S.x_last)).elim
  set v : Fin S.rows → R := Q⁻¹ *ᵥ (-c) with hv
  set u : ℕ → R := fun k =>
    if k = 0 then 1 else ∑ l, if S.y l.succ = k then v l else 0 with hudef
  have u0 : u 0 = 1 := by simp [hudef]
  have uy : ∀ l : Fin S.rows, u (S.y l.succ) = v l := by
    intro l
    have := S.y_succ_pos l
    simp only [hudef, ite_eq_right (show S.y l.succ ≠ 0 by omega)]
    rw [sum_eq_single l (fun m _ hm => ite_eq_right fun e => hm ?_)
      (fun m => (m (mem_univ _)).elim), ite_eq_left rfl]
    exact Fin.succ_injective _ (yinj e)
  have supp : ∀ k, k ∉ boundaryY T → u k = 0 := by
    intro k hk
    have k0 : k ≠ 0 := by
      rintro rfl
      exact hk (S.mem_boundaryY.2 ⟨0, S.y_zero⟩)
    simp only [hudef, ite_eq_right k0]
    refine sum_eq_zero fun l _ => ite_eq_right fun e => hk (S.mem_boundaryY.2 ⟨l.succ, e⟩)
  have Qv : Q *ᵥ v = -c := by rw [hv, mulVec_mulVec, mul_nonsing_inv _ hQ, one_mulVec]
  have sol : IsSignalOver h T u := by
    refine ⟨supp, u0, fun k hk hkT => ?_⟩
    obtain ⟨i, rfl⟩ := testSeat k hk hkT
    rw [row u supp u0, show (fun l => u (S.y l.succ)) = v from funext uy, Qv, Pi.neg_apply,
      add_neg_cancel]
  refine ⟨u, sol, fun w hw => funext fun k => ?_⟩
  have Qw : Q *ᵥ (fun l => w (S.y l.succ)) = -c := by
    funext i
    have hi := S.x_mono (Fin.castSucc_lt_last i)
    rw [S.x_last] at hi
    have mem : S.x i.castSucc ∈ boundaryX T := S.mem_boundaryX.2 ⟨_, rfl⟩
    have := hw.test _ mem (by omega)
    rw [row w hw.support hw.head] at this
    exact eq_neg_of_add_eq_zero_right this
  have wv : (fun l => w (S.y l.succ)) = v := by
    rw [hv, ← Qw, mulVec_mulVec, nonsing_inv_mul _ hQ, one_mulVec]
  by_cases hk : k ∈ boundaryY T
  · obtain ⟨i, rfl⟩ := S.mem_boundaryY.1 hk
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨l, rfl⟩
    · rw [S.y_zero, hw.head, u0]
    · rw [uy]
      exact congrFun wv l
  · rw [hw.support k hk, supp k hk]

omit [IsLocalHom π] in
/-- **The multiplier is regular and specializes to the actual one.**  For two connected words there
is one series over `R` carrying the signal of the first to that of the second, and its value under
`π` is their ratio `U_T / U_D`. -/
theorem existsUnique_multiplier {D T : Diagram} (hD : IsConnectedSkew D) (hT : IsConnectedSkew T)
    {uD uT : ℕ → R} (huD : IsSignalOver h D uD) (huT : IsSignalOver h T uT) :
    ∃ b : R⟦X⟧, b * PowerSeries.mk uD = PowerSeries.mk uT ∧ PowerSeries.map π b = ratio hD hT ∧
      ∀ b' : R⟦X⟧, b' * PowerSeries.mk uD = PowerSeries.mk uT → b' = b := by
  have unit : IsUnit (PowerSeries.mk uD) := by
    rw [isUnit_iff_constantCoeff, constantCoeff_mk, huD.head]
    exact isUnit_one
  obtain ⟨b, e⟩ : ∃ b : R⟦X⟧, b * PowerSeries.mk uD = PowerSeries.mk uT := by
    obtain ⟨c, hc⟩ := unit.exists_left_inv
    exact ⟨PowerSeries.mk uT * c, by rw [mul_assoc, hc, mul_one]⟩
  refine Exists.intro b (And.intro e (And.intro ?_ fun b' hb' => ?_))
  · have mapS : ∀ (C : Diagram) (hC : IsConnectedSkew C) (u : ℕ → R), IsSignalOver h C u →
        PowerSeries.map π (PowerSeries.mk u) = PowerSeries.mk (uA hC) := by
      intro C hC u hu
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      exact congrFun (hu.map_eq π hh₀ hC) n
    have h1 := congrArg (PowerSeries.map π) e
    rw [map_mul, mapS D hD uD huD, mapS T hT uT huT] at h1
    have inv : PowerSeries.mk (uA hD) * (PowerSeries.mk (uA hD))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        rw [PowerSeries.constantCoeff_mk, uA_zero]
        exact one_ne_zero)
    unfold ratio
    rw [← h1, mul_assoc, inv, mul_one]
  · exact unit.mul_right_cancel (hb'.trans e.symm)

omit hh₀ in
/-- The case of a deformation parameter: a heat of power series whose values at zero are the
generic letters.  The signal of every connected word is a power series in the parameter. -/
theorem existsUnique_signalOver_parameter {k : ℕ → HField⟦X⟧} (k0 : ∀ n, constantCoeff (k n) = hK n)
    {T : Diagram} (hT : IsConnectedSkew T) : ∃! u : ℕ → HField⟦X⟧, IsSignalOver k T u := by
  have : IsLocalHom (constantCoeff (R := HField)) :=
    ⟨fun _ ha => isUnit_iff_constantCoeff.2 ha⟩
  exact existsUnique_signalOver constantCoeff k0 hT

end SkewExistenceAyb.PhaseCoords
