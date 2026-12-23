-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinConv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinConv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinConv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CofacePK
import SkewRibbonRecognition.Completion.OrdPinPsi
import SkewRibbonRecognition.Cofaces.FinePointCoframe

/-!
# The numerator coefficient as a coframe convolution, and orthogonality of `e` and `h`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: the numerator coefficient of
a profile is `P_a = h_a + ∑_j h_{a-ζ_j} G_j` with `G_j` the right coframe, and the images of the
elementary and complete letters under a ring map are orthogonal,
`∑_k (-1)^k e_k h_{n-k} = [n = 0]`.

* `cofacePK_eq_sum`, `orth_psi`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section Conv

variable {K : Type*} [Field K] (hk : ℤ → K) {n : ℕ}

theorem cofacePK_eq_sum (P : Profile n) (a : ℤ) :
    cofacePK hk P a = hk a + ∑ j, hk (a - properCols P j) * cofaceGK hk P j := by
  unfold cofacePK cofaceGK
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem orth_psi (ψ : Lambda →+* K) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ k * ψ (elem k) * ψ (hh ((m - k : ℕ) : ℤ)) =
      if m = 0 then 1 else 0 := by
  have h := congrArg ψ (show altConv elem hPos m = if m = 0 then 1 else 0 by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [altConv, elem, hPos_zero]
    · rw [if_neg hm.ne']; exact altConv_elem_hPos m hm)
  unfold altConv at h
  simp only [map_sum, map_mul, map_pow, map_neg, map_one] at h
  simp only [hh_natCast]
  rw [h]
  split_ifs <;> simp

theorem E_nat (ψ : Lambda →+* K) (m : ℕ) : ψ (schurInvolution (hh (m : ℤ))) = ψ (elem m) := by
  rw [hh_natCast, schurInvolution_hPos]

theorem E_neg (ψ : Lambda →+* K) {m : ℤ} (hm : m < 0) : ψ (schurInvolution (hh m)) = 0 := by
  have : hh m = 0 := by unfold hh; rw [if_pos hm]
  rw [this]; simp

theorem H_neg (ψ : Lambda →+* K) {m : ℤ} (hm : m < 0) : ψ (hh m) = 0 := by
  have : hh m = 0 := by unfold hh; rw [if_pos hm]
  rw [this]; simp

/-- **Shifted orthogonality.** -/
theorem shifted_orth (ψ : Lambda →+* K) (N d y : ℕ) :
    ∑ a ∈ Finset.range (N + 1), (-1 : K) ^ a * ψ (hh ((a : ℤ) - y)) *
        ψ (schurInvolution (hh ((N : ℤ) - d - a))) =
      if y + d = N then (-1) ^ y else 0 := by
  set F : ℕ → K := fun a => (-1 : K) ^ a * ψ (hh ((a : ℤ) - y)) *
      ψ (schurInvolution (hh ((N : ℤ) - d - a))) with hF
  have hsupp : ∀ a, F a ≠ 0 → y ≤ a ∧ a + d ≤ N := by
    intro a ha
    by_contra hcon
    apply ha
    rw [hF]; simp only
    rcases not_and_or.1 hcon with h | h
    · rw [H_neg ψ (by omega)]; simp
    · rw [E_neg ψ (by omega)]; simp
  by_cases hyd : y + d ≤ N
  · rw [← Finset.sum_subset (s₁ := Finset.Ico y (N - d + 1))
      (fun a ha => by rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega)
      (fun a _ ha => by
        by_contra hne
        have := hsupp a hne
        rw [Finset.mem_Ico] at ha; omega),
      Finset.sum_Ico_eq_sum_range]
    set m := N - d - y with hm
    have hlen : N - d + 1 - y = m + 1 := by omega
    rw [hlen]
    have hterm : ∀ b ∈ Finset.range (m + 1), F (y + b) =
        (-1) ^ y * ((-1) ^ b * ψ (hh (b : ℤ)) * ψ (schurInvolution (hh ((m - b : ℕ) : ℤ)))) := by
      intro b hb
      have hb' := Finset.mem_range.1 hb
      have e1 : ((y + b : ℕ) : ℤ) - y = (b : ℤ) := by push_cast; ring
      have e2 : (N : ℤ) - d - ((y + b : ℕ) : ℤ) = ((m - b : ℕ) : ℤ) := by omega
      rw [hF]; simp only
      rw [e1, e2, pow_add]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hrefl := Finset.sum_range_reflect
      (fun b => (-1 : K) ^ b * ψ (hh (b : ℤ)) * ψ (schurInvolution (hh ((m - b : ℕ) : ℤ)))) (m + 1)
    have hrefl2 : ∑ b ∈ Finset.range (m + 1), (-1 : K) ^ b * ψ (hh (b : ℤ)) *
        ψ (schurInvolution (hh ((m - b : ℕ) : ℤ))) =
        (-1) ^ m * ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ k * ψ (elem k) * ψ (hh ((m - k : ℕ) : ℤ)) := by
      rw [← hrefl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb' := Finset.mem_range.1 hb
      have e3 : m + 1 - 1 - b = m - b := by omega
      have e4 : m - (m - b) = b := by omega
      simp only [e3, e4, E_nat]
      have : (-1 : K) ^ (m - b) = (-1) ^ m * (-1) ^ b := by
        have h5 : (-1 : K) ^ m = (-1) ^ (m - b) * (-1) ^ b := by
          rw [← pow_add]; congr 1; omega
        have h6 : (-1 : K) ^ b * (-1) ^ b = 1 := by rw [← mul_pow]; simp
        calc (-1 : K) ^ (m - b) = (-1) ^ (m - b) * ((-1) ^ b * (-1) ^ b) := by rw [h6, mul_one]
          _ = (-1) ^ m * (-1) ^ b := by rw [← mul_assoc, ← h5]
      rw [this]; ring
    rw [hrefl2, orth_psi]
    by_cases hm0 : m = 0
    · have : y + d = N := by omega
      rw [if_pos hm0, if_pos this, hm0]; simp
    · have : ¬ y + d = N := by omega
      rw [if_neg hm0, if_neg this]; simp
  · rw [if_neg (by omega)]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_contra hne
    have := hsupp a hne
    omega

/-- **The numerator convolved with the elementary letters is the right coframe.** -/
theorem conv_gfull (ψ : Lambda →+* K) (R : Profile n) (N d : ℕ) (hd : d ≤ N) :
    ∑ a ∈ Finset.range (N + 1), (-1 : K) ^ a * cofacePK (fun m => ψ (hh m)) R (a : ℤ) *
        ψ (schurInvolution (hh ((N : ℤ) - d - a))) =
      (-1) ^ (N - d) * gfullK (fun m => ψ (hh m)) R ((N - d : ℕ) : ℤ) := by
  classical
  have hpos : ∀ j : Fin n, 0 < R.zeta j.castSucc := fun j => by
    have := R.zeta_strictAnti (Fin.castSucc_lt_last j)
    rw [R.zeta_last] at this; exact this
  have hz : ∀ j : Fin n, ((R.zeta j.castSucc).toNat : ℤ) = R.zeta j.castSucc := fun j =>
    Int.toNat_of_nonneg (hpos j).le
  have step : ∀ a : ℕ, (-1 : K) ^ a * cofacePK (fun m => ψ (hh m)) R (a : ℤ) *
        ψ (schurInvolution (hh ((N : ℤ) - d - a))) =
      (-1 : K) ^ a * ψ (hh ((a : ℤ) - (0 : ℕ))) * ψ (schurInvolution (hh ((N : ℤ) - d - a))) +
      ∑ j, cofaceGK (fun m => ψ (hh m)) R j *
        ((-1 : K) ^ a * ψ (hh ((a : ℤ) - (R.zeta j.castSucc).toNat)) *
          ψ (schurInvolution (hh ((N : ℤ) - d - a)))) := by
    intro a
    rw [cofacePK_eq_sum]
    simp only [Nat.cast_zero, sub_zero, properCols, hz]
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  simp only [step]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have e1 := shifted_orth ψ N d 0
  have e2 : ∀ j : Fin n, ∑ a ∈ Finset.range (N + 1), cofaceGK (fun m => ψ (hh m)) R j *
      ((-1 : K) ^ a * ψ (hh ((a : ℤ) - (R.zeta j.castSucc).toNat)) *
        ψ (schurInvolution (hh ((N : ℤ) - d - a)))) =
      cofaceGK (fun m => ψ (hh m)) R j *
        (if (R.zeta j.castSucc).toNat + d = N then (-1) ^ (R.zeta j.castSucc).toNat else 0) := by
    intro j
    rw [← Finset.mul_sum, shifted_orth]
  simp only [e2]
  rw [e1]
  unfold gfullK
  by_cases h0 : N - d = 0
  · have hNd : d = N := by omega
    subst hNd
    rw [h0]
    simp only [Nat.cast_zero, if_true, zero_add, pow_zero, mul_one]
    rw [Finset.sum_eq_zero]
    · simp
    · intro j _
      rw [if_neg]; · simp
      have := hpos j
      omega
  · have hne : ¬ ((N - d : ℕ) : ℤ) = 0 := by exact_mod_cast h0
    rw [if_neg hne, if_neg (by omega), zero_add]
    by_cases hex : ∃ j : Fin n, R.zeta j.castSucc = ((N - d : ℕ) : ℤ)
    · rw [dif_pos hex]
      obtain ⟨j0, hj0⟩ := id hex
      have hch := hex.choose_spec
      have hinj : hex.choose = j0 :=
        Fin.castSucc_injective _ (R.zeta_strictAnti.injective (hch.trans hj0.symm))
      rw [hinj, Finset.sum_eq_single j0]
      · have := hz j0
        rw [if_pos (by omega), hj0]
        have e : (↑(N - d) : ℤ).toNat = N - d := Int.toNat_natCast _
        rw [e]; ring
      · intro j _ hj
        rw [if_neg, mul_zero]
        intro h
        apply hj
        have := hz j
        exact Fin.castSucc_injective _ (R.zeta_strictAnti.injective (by omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hex, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg, mul_zero]
      intro h
      apply hex
      refine ⟨j, ?_⟩
      have := hz j
      omega

end Conv

end SkewRibbonRecognition
