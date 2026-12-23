/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Omega.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.ChiValue

/-!
# The involution and the derivative at the top letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): the colors of the conjugate readings.

`pderiv_involution`: for `f` involving only the letters `h_k`, `k ≤ d`, the derivative of `ι f` at
`h_d` is `(-1)^(d-1) ι (∂_{h_d} f)`, where `ι` is the involution `h_k ↦ e_k`.
`schur_mem_leD`: the Schur function of a profile involves only the letters up to its span.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open MvPolynomial SkewGluing

/-- The polynomials in the letters `h_k`, `k ≤ d`. -/
def LeD (d : ℕ) : Set ℕ+ := {k | (k : ℕ) ≤ d}

theorem hPos_mem_leD {m d : ℕ} (h : m ≤ d) : hPos m ∈ supported ℚ (LeD d) := by
  unfold hPos
  split_ifs with hm
  · exact X_mem_supported.mpr (show ((⟨m, hm⟩ : ℕ+) : ℕ) ≤ d from h)
  · exact one_mem _

theorem hh_mem_leD {z : ℤ} {d : ℕ} (h : z ≤ d) : hh z ∈ supported ℚ (LeD d) := by
  unfold hh
  split_ifs with hz
  · exact zero_mem _
  · exact hPos_mem_leD (by omega)

theorem pderiv_zero_of_mem_leD {q : Lambda} {m : ℕ} (hq : q ∈ supported ℚ (LeD m)) {L : ℕ+}
    (hL : m < L) : pderiv L q = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hv
  have := (mem_supported.mp hq) (Finset.mem_coe.mpr hv)
  have h2 : (L : ℕ) ≤ m := this
  omega

theorem schur_mem_leD {n : ℕ} (P : Profile n) : P.schur ∈ supported ℚ (LeD (Prof.span P)) := by
  rw [schur_eq_det_jtMatrix, Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun i _ => ?_) _
  simp only [jtMatrix, Matrix.of_apply]
  refine hh_mem_leD ?_
  have h1 : P.xi (σ i) ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le _)
  have h2 := P.zeta_nonneg i
  have h3 := P.xi_pos 0
  have h4 : (((Prof.span P : ℕ)) : ℤ) = P.xi 0 := by
    show (((P.xi 0).toNat : ℕ) : ℤ) = _
    exact Int.toNat_of_nonneg h3.le
  omega

theorem elem_mem_leD (k : ℕ) : elem k ∈ supported ℚ (LeD k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | j
    · simp [elem]
    · have he : elem (j + 1) =
          ∑ k ∈ Finset.range (j + 1), (-1) ^ (j + k) * elem k * hPos (j + 1 - k) := by
        rw [elem]
        exact Fin.sum_univ_eq_sum_range
          (fun k => (-1) ^ (j + k) * elem k * hPos (j + 1 - k)) (j + 1)
      rw [he]
      refine Subalgebra.sum_mem _ fun k hk => ?_
      have hk : k < j + 1 := Finset.mem_range.mp hk
      refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _
        (Subalgebra.neg_mem _ (one_mem _)) _) ?_) (hPos_mem_leD (by omega))
      exact supported_mono (fun x hx => by simp only [LeD, Set.mem_setOf_eq] at hx ⊢; omega)
        (ih k hk)

theorem pderiv_elem_self (L : ℕ+) (j : ℕ) (hL : (L : ℕ) = j + 1) :
    pderiv L (elem (j + 1)) = (-1) ^ j := by
  have he : elem (j + 1) =
      ∑ k ∈ Finset.range (j + 1), (-1) ^ (j + k) * elem k * hPos (j + 1 - k) := by
    rw [elem]
    exact Fin.sum_univ_eq_sum_range
      (fun k => (-1) ^ (j + k) * elem k * hPos (j + 1 - k)) (j + 1)
  have hneg : ∀ n : ℕ, ((-1 : Lambda) ^ n) ∈ supported ℚ (LeD 0) := fun n =>
    Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (one_mem _)) _
  have hs : pderiv L
      (∑ k ∈ Finset.range (j + 1), (-1 : Lambda) ^ (j + k) * elem k * hPos (j + 1 - k)) =
      ∑ k ∈ Finset.range (j + 1),
        pderiv L ((-1 : Lambda) ^ (j + k) * elem k * hPos (j + 1 - k)) :=
    map_sum (pderiv L).toLinearMap _ _
  rw [he, hs, Finset.sum_eq_single 0]
  · have e0 : elem 0 = 1 := by simp [elem]
    have hX : hPos (j + 1) = X L := by
      unfold hPos; rw [dif_pos (Nat.succ_pos j)]; congr 1; exact PNat.eq hL.symm
    have h0 : pderiv L ((-1 : Lambda) ^ j) = 0 :=
      pderiv_zero_of_mem_leD (hneg j) (show 0 < (L : ℕ) by omega)
    simp only [add_zero, Nat.sub_zero, e0, mul_one, hX]
    rw [pderiv_mul, h0, pderiv_X_self]
    simp
  · intro k hk hk0
    have hk : k < j + 1 := Finset.mem_range.mp hk
    have hq : (-1 : Lambda) ^ (j + k) * elem k ∈ supported ℚ (LeD j) := by
      refine Subalgebra.mul_mem _ (supported_mono (fun x hx => by
        simp only [LeD, Set.mem_setOf_eq] at hx ⊢; omega) (hneg _)) ?_
      exact supported_mono (fun x hx => by simp only [LeD, Set.mem_setOf_eq] at hx ⊢; omega)
        (elem_mem_leD k)
    have hh : hPos (j + 1 - k) ∈ supported ℚ (LeD j) := hPos_mem_leD (by omega)
    rw [pderiv_mul, pderiv_zero_of_mem_leD hq (show j < (L : ℕ) by omega),
      pderiv_zero_of_mem_leD hh (show j < (L : ℕ) by omega)]
    simp
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h

/-- The letter `h_L`, `L > k`, does not occur in `e_k`. -/
theorem pderiv_elem_lt {k : ℕ} {L : ℕ+} (hk : k < L) : pderiv L (elem k) = 0 :=
  pderiv_zero_of_mem_leD (elem_mem_leD k) hk

/-- **The derivative of the involution at the top letter.** -/
theorem pderiv_involution (d : ℕ+) {f : Lambda} (hf : f ∈ supported ℚ (LeD d)) :
    pderiv d (schurInvolution f) = (-1) ^ ((d : ℕ) - 1) * schurInvolution (pderiv d f) := by
  obtain ⟨j, hj⟩ : ∃ j, (d : ℕ) = j + 1 := ⟨(d : ℕ) - 1, by have := d.pos; omega⟩
  have hmain : ∀ x : Lambda, x ∈ supported ℚ (LeD d) →
      pderiv d (schurInvolution x) = (-1) ^ ((d : ℕ) - 1) * schurInvolution (pderiv d x) := by
    intro x hx
    rw [supported_eq_adjoin_X] at hx
    refine Algebra.adjoin_induction (p := fun x _ =>
      pderiv d (schurInvolution x) = (-1) ^ ((d : ℕ) - 1) * schurInvolution (pderiv d x))
      ?_ ?_ ?_ ?_ hx
    · rintro x ⟨k, hk, rfl⟩
      rw [schurInvolution_X]
      have hk' : (k : ℕ) ≤ d := hk
      rcases lt_or_eq_of_le hk' with hlt | heq
      · rw [pderiv_elem_lt (by exact_mod_cast hlt), pderiv_X_of_ne (by
          intro h; subst h; omega)]
        simp
      · have hkd : k = d := PNat.eq heq
        subst hkd
        rw [pderiv_X_self, map_one, mul_one]
        have hk1 : (k : ℕ) = j + 1 := hj
        rw [show (k : ℕ) - 1 = j by omega, show (elem (k : ℕ)) = elem (j + 1) by rw [hk1]]
        exact pderiv_elem_self k j hj
    · intro r
      simp only [algebraMap_eq, map_C, AlgHom.commutes, pderiv_C]
      simp
    · intro x y _ _ hx hy
      simp only [map_add, hx, hy, mul_add]
    · intro x y _ _ hx hy
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hx, hy]
      ring
  exact hmain f hf

end SkewRestorationClock.Operators
