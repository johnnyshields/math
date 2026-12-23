-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetGood.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetGood.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetGood.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBudgetEq

/-!
# The coefficient budget of the top parts of the pivots

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, equation
`rt:principal-pivot-budget`, first bound): the homogeneous equation of `budget_equation` has the
form of `good_of_homogeneous`, so the top parts `Z_k = Top_k z_k` of the pivot coordinates have
coefficients `[f^ν] Z_k ∈ A^{|ν|} C^{-k} O` (`pivot_top_good`), where `O` is any subring of the
fraction field containing `ℚ` and the spectator letters, in which the coefficient
`c_k = a_k / C^k` of `Z_k` is a unit.  No relation between `A` and `C` is assumed.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp SkewGluing

section good

variable {r v : ℤ} {M : ℕ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)

include hr hv0 hv in
/-- **The first bound of `rt:principal-pivot-budget`.** -/
theorem pivot_top_good [CharZero (FractionRing Lambda)] {O : Subring (FractionRing Lambda)}
    (hQ : ∀ x : ℚ, (x : FractionRing Lambda) ∈ O)
    (hsp : ∀ n : ℕ+, pivW r v n = 0 →
      algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n) ∈ O)
    (G a Ψ : Fin M → Lambda) (Cc Aa : Lambda) (hCc : Cc ≠ 0)
    (hG : ∀ k : Fin M, ZDeg (pivW r v) (2 * (((k : ℕ) + 1 : ℕ) : ℤ)) (G k))
    (htop : ∀ k : Fin M, ztop (pivW r v) (2 * (((k : ℕ) + 1 : ℕ) : ℤ)) (G k) =
      a k * hh ((pivIdx r v k : ℕ+) : ℤ) + Cc ^ ((k : ℕ) + 1) * Ψ k)
    (ha0 : ∀ k, ZDeg (pivW r v) 0 (a k)) (hC0 : ZDeg (pivW r v) 0 Cc)
    (hane : ∀ k, a k ≠ 0)
    (hΨhom : ∀ k : Fin M, ztop (pivW r v) (2 * (((k : ℕ) + 1 : ℕ) : ℤ)) (Ψ k) = Ψ k)
    (hΨder : ∀ k : Fin M, ∀ j : ℕ, (k : ℕ) + 1 ≤ j → ∀ m : ℕ+, (m : ℤ) = r * j + v →
      SkewRibbonRecognition.Comparison.dh m (Ψ k) = 0)
    (hunit : ∀ k : Fin M,
      algebraMap Lambda (FractionRing Lambda) (a k) /
          algebraMap Lambda (FractionRing Lambda) Cc ^ ((k : ℕ) + 1) ∈ O ∧
        (algebraMap Lambda (FractionRing Lambda) (a k) /
          algebraMap Lambda (FractionRing Lambda) Cc ^ ((k : ℕ) + 1))⁻¹ ∈ O)
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ k : Fin M, WDeg (wPiv (M := M)) (wPiv k) (q k))
    (hqe : ∀ k : Fin M, MvPolynomial.aeval q
      (coord (fun j : Fin M => pivIdx r v j) (G k)) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) Aa) * MvPolynomial.X k) :
    ∀ k : Fin M, GoodAt O (algebraMap Lambda (FractionRing Lambda) Aa)
      (algebraMap Lambda (FractionRing Lambda) Cc) ((k : ℕ) + 1)
      (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
        (ztop (wPiv (M := M)) (wPiv k) (q k))) := by
  classical
  set K := FractionRing Lambda
  set A : K := algebraMap Lambda K Aa
  set C : K := algebraMap Lambda K Cc
  have hC : C ≠ 0 := by
    intro h
    exact hCc ((IsFractionRing.injective Lambda K) (by rw [map_zero]; exact h))
  let ρ : MvPolynomial (Fin M) K →ₐ[K] MvPolynomial ℕ K :=
    MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
  let Zg : ℕ → MvPolynomial ℕ K := fun j =>
    if h : 1 ≤ j ∧ j ≤ M then ρ (ztop (wPiv (M := M)) (wPiv (⟨j - 1, by omega⟩ : Fin M))
      (q ⟨j - 1, by omega⟩)) else 0
  let cg : ℕ → K := fun j =>
    if h : 1 ≤ j ∧ j ≤ M then algebraMap Lambda K (a ⟨j - 1, by omega⟩) / C ^ j else 1
  let Ψg : ℕ → Lambda := fun j => if h : 1 ≤ j ∧ j ≤ M then Ψ ⟨j - 1, by omega⟩ else 0
  let Pg : ℕ → MvPolynomial ℕ K := fun j => MvPolynomial.aeval
    (fun n : ℕ+ => if pivW r v n = 0 then MvPolynomial.C (algebraMap Lambda K (MvPolynomial.X n))
      else Zg (((n : ℤ) / r).toNat)) (Ψg j)
  have hmain := good_of_homogeneous (O := O) (A := A) (C := C) hC M Zg Pg cg
    (fun j => by
      unfold cg
      split_ifs with h
      · exact div_ne_zero (fun h0 => hane ⟨j - 1, by omega⟩ ((IsFractionRing.injective Lambda K)
          (by rw [map_zero]; exact h0))) (pow_ne_zero _ hC)
      · exact one_ne_zero)
    (fun j => by
      unfold cg
      split_ifs with h
      · have := hunit ⟨j - 1, by omega⟩
        have e : (j - 1) + 1 = j := by omega
        simpa [C, e] using this
      · exact ⟨O.one_mem, by simpa using O.one_mem⟩)
    (fun k hk1 hkM hZ => by
      have hk : (1 ≤ k ∧ k ≤ M) := ⟨hk1, hkM⟩
      have e : (k - 1) + 1 = k := by omega
      have := good_psi (r := r) (v := v) hr (O := O) hQ (A := A) (C := C) k
        (Ψ ⟨k - 1, by omega⟩) (by
          have := hΨhom ⟨k - 1, by omega⟩
          simpa [e] using this) (fun j hj m hm => hΨder ⟨k - 1, by omega⟩ j (by simpa [e] using hj) m hm)
        (fun n => algebraMap Lambda K (MvPolynomial.X n)) hsp Zg hZ
      simpa [Pg, Ψg, hk] using this)
    (fun k hk1 hkM => by
      have e : (k - 1) + 1 = k := by omega
      set k0 : Fin M := ⟨k - 1, by omega⟩ with hk0
      have hk0v : (k0 : ℕ) + 1 = k := by simpa [hk0] using e
      have eq0 := congrArg ρ (budget_equation hr hv0 hv G a Ψ Cc Aa hG htop ha0 hC0 q hqw hqe k0)
      have hcomp : (ρ.restrictScalars ℚ).comp (MvPolynomial.aeval (qTop (r := r) (v := v) q)) =
          MvPolynomial.aeval (fun n => ρ (qTop (r := r) (v := v) q n)) := by
        apply MvPolynomial.algHom_ext
        intro n
        simp
      have hρ : ρ (MvPolynomial.aeval (qTop (r := r) (v := v) q) (Ψ k0)) = Pg k := by
        have h1 := congrArg (fun f => f (Ψ k0)) hcomp
        simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars'] at h1
        rw [h1]
        have hΨg : Ψg k = Ψ k0 := by
          simp only [Ψg]; rw [dif_pos ⟨hk1, hkM⟩]
        unfold Pg
        rw [hΨg]
        refine aeval_congr_support _ _ fun d hd n hn => ?_
        by_cases h0 : pivW r v n = 0
        · rw [if_pos h0, qTop_zero hr hv0 hv q h0]
          exact MvPolynomial.rename_C _ _
        · rw [if_neg h0]
          have hp : (n : ℤ) % r = v ∧ v < (n : ℤ) := by
            by_contra hh; apply h0; unfold pivW; rw [if_neg hh]
          have hdiv : pivW r v n = 2 * ((n : ℤ) / r).toNat := by unfold pivW; rw [if_pos hp]
          have hq := Int.emod_add_mul_ediv (n : ℤ) r
          have hq0 : 0 ≤ (n : ℤ) / r := Int.ediv_nonneg (by omega) hr.le
          have hj1 : 1 ≤ ((n : ℤ) / r).toNat := by
            by_contra hlt
            have : (n : ℤ) / r = 0 := by omega
            rw [this] at hq; omega
          have hjk : ((n : ℤ) / r).toNat < k := by
            by_contra hge
            push Not at hge
            have hder' := hΨder k0 ((n : ℤ) / r).toNat (by omega) n (by
              have : (((n : ℤ) / r).toNat : ℤ) = (n : ℤ) / r := Int.toNat_of_nonneg hq0
              rw [this]; omega)
            have := vars_of_dh_zero n hder' d hd
            exact (Finsupp.mem_support_iff.1 hn) this
          set j := ((n : ℤ) / r).toNat with hjdef
          have hjp : 1 ≤ j ∧ j ≤ M := ⟨hj1, by omega⟩
          have hjn : pivIdx r v (⟨j - 1, by omega⟩ : Fin M) = n := by
            apply PNat.coe_injective
            have h1 := pivIdx_coe hr hv0 (j - 1)
            have h2 : ((j : ℤ)) = (n : ℤ) / r := by rw [hjdef]; exact Int.toNat_of_nonneg hq0
            have h3 : (((j - 1 : ℕ) : ℤ)) + 1 = (j : ℤ) := by omega
            have h4 : ((pivIdx r v (j - 1) : ℕ+) : ℤ) = (n : ℤ) := by
              rw [h1, h3, h2]; omega
            exact_mod_cast h4
          have hZj : Zg j = ρ (ztop (wPiv (M := M)) (wPiv (⟨j - 1, by omega⟩ : Fin M))
              (q ⟨j - 1, by omega⟩)) := by
            simp only [Zg]; rw [dif_pos hjp]
          rw [hZj, ← qTop_piv hr hv0 hv q ⟨j - 1, by omega⟩, hjn]
      have hCk : (MvPolynomial.C (C ^ k) : MvPolynomial ℕ K) * MvPolynomial.C (cg k) =
          MvPolynomial.C (algebraMap Lambda K (a k0)) := by
        rw [← map_mul]
        congr 1
        simp only [cg]
        rw [dif_pos ⟨hk1, hkM⟩]
        have : ((⟨k - 1, by omega⟩ : Fin M)) = k0 := rfl
        rw [this]
        have hCn : C ^ k ≠ 0 := pow_ne_zero _ hC
        rw [← mul_div_assoc]
        exact mul_div_cancel_left₀ _ hCn
      have hZk : Zg k = ρ (ztop (wPiv (M := M)) (wPiv k0) (q k0)) := by
        simp only [Zg]; rw [dif_pos ⟨hk1, hkM⟩]
      have hρC : ∀ x : FractionRing Lambda, ρ (MvPolynomial.C x) = MvPolynomial.C x :=
        fun x => MvPolynomial.rename_C _ _
      have hρX : ρ (MvPolynomial.X k0) = MvPolynomial.X k := by
        show MvPolynomial.rename _ (MvPolynomial.X k0) = _
        rw [MvPolynomial.rename_X]; simp [hk0v]
      rw [map_add, map_mul, map_mul, map_mul, map_pow, hρC, hρC, hρC, hρX, hρ, ← hZk, hk0v] at eq0
      have hexp : (MvPolynomial.C (C ^ k) : MvPolynomial ℕ K) *
          (MvPolynomial.C (cg k) * Zg k + Pg k) =
          MvPolynomial.C (algebraMap Lambda K (a k0)) * Zg k + MvPolynomial.C C ^ k * Pg k := by
        rw [mul_add, ← mul_assoc, hCk, map_pow]
      rw [hexp]
      exact eq0)
  intro k
  have hk := hmain ((k : ℕ) + 1) (by omega) (by omega)
  have hZ : Zg ((k : ℕ) + 1) = ρ (ztop (wPiv (M := M)) (wPiv k) (q k)) := by
    simp only [Zg]
    rw [dif_pos ⟨by omega, by omega⟩]
    have : (⟨(k : ℕ) + 1 - 1, by omega⟩ : Fin M) = k := Fin.ext (by simp)
    rw [this]
  rw [hZ] at hk
  exact hk

end good

end SkewRibbonRecognition
