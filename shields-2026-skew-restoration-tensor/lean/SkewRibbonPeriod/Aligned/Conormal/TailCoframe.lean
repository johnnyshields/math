-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/TailCoframe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/TailCoframe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/TailCoframe.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.CapCut

/-!
# The lower coframe below a separation is the coframe of the lower block

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`): "Write
`g_{F,-}, g_{F,+}` for the bounded lower and reflected upper source caps", and the endpoint
identities, which read the coframe of a numerator below `z^q` as the coframe of the window it
retains.

For strictly decreasing lists `I`, `C` with `C_i ≤ I_i`, separated at `k` (the rows from `k` see no
column before `k`), the system `A u = b` restricted to the rows from `k` is the system of the tail
lists `I_{k+·}`, `C_{k+·}`, so the solution coordinates `u_j`, `j ≥ k`, are those of the tail
(`srcU_tail`).  When the columns `C_j ≤ c` are exactly those from `k`, the lower coframe `R` and
the tail's coframe agree in every coefficient up to `z^c` (`srcR_coeff_tail`), and the tail's
coframe has degree at most `c` (`srcR_tail_natDegree_le`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response Matrix

variable {n : ℕ} {I C : Fin n → ℤ}

/-- The tail indices `k, k + 1, …, n - 1`. -/
def tailIdx (n k : ℕ) (hk : k ≤ n) : Fin (n - k) → Fin n := fun i => ⟨i + k, by omega⟩

theorem tailIdx_injective {n k : ℕ} (hk : k ≤ n) : Function.Injective (tailIdx n k hk) := by
  intro a b h
  have := congrArg Fin.val h
  simp only [tailIdx] at this
  exact Fin.ext (by omega)

theorem tailIdx_strictMono {n k : ℕ} (hk : k ≤ n) : StrictMono (tailIdx n k hk) := by
  intro a b h
  change (a : ℕ) + k < b + k
  have : (a : ℕ) < b := h
  omega

theorem mem_range_tailIdx {n k : ℕ} (hk : k ≤ n) (j : Fin n) :
    j ∈ Set.range (tailIdx n k hk) ↔ k ≤ (j : ℕ) := by
  constructor
  · rintro ⟨a, rfl⟩; simp [tailIdx]
  · intro h
    exact ⟨⟨j - k, by omega⟩, Fin.ext (by simp [tailIdx]; omega)⟩

/-- **The tail solution.**  If the rows from `k` see no column before `k`, the lower coframe
solution `u = A⁻¹ b` restricted to the indices from `k` is the solution of the tail system. -/
theorem srcU_tail (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i) {k : ℕ}
    (hk : k ≤ n) (hsep : SeparatedAt I C k) (a : Fin (n - k)) :
    srcU I C (tailIdx n k hk a) = srcU (I ∘ tailIdx n k hk) (C ∘ tailIdx n k hk) a := by
  set τ := tailIdx n k hk with hτ
  have hIt : StrictAnti (I ∘ τ) := hI.comp_strictMono (tailIdx_strictMono hk)
  have hCt : StrictAnti (C ∘ τ) := hC.comp_strictMono (tailIdx_strictMono hk)
  have hA : (srcMat I C).det ≠ 0 := (srcMat_unit I C (jt_det_ne_zero hI hC hle)).ne_zero
  have hM : IsUnit (srcMat (I ∘ τ) (C ∘ τ)).det :=
    srcMat_unit _ _ (jt_det_ne_zero hIt hCt fun i => hle (τ i))
  have hAu : srcMat I C *ᵥ srcU I C = srcB I := by
    unfold srcU
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  have hrow : srcMat (I ∘ τ) (C ∘ τ) *ᵥ (srcU I C ∘ τ) = srcB (I ∘ τ) := by
    funext a
    have e := congrFun hAu (τ a)
    simp only [mulVec, dotProduct] at e ⊢
    rw [show srcB (I ∘ τ) a = srcB I (τ a) from rfl, ← e]
    refine Fintype.sum_of_injective (M := LamK) τ (tailIdx_injective hk)
      (fun b => srcMat (I ∘ τ) (C ∘ τ) a b * (srcU I C ∘ τ) b)
      (fun j => srcMat I C (τ a) j * srcU I C j) (fun j hj => ?_) fun b => ?_
    · have hj' : (j : ℕ) < k := by
        rw [mem_range_tailIdx] at hj; omega
      have hlt := hsep (τ a) j hj' (by simp [hτ, tailIdx])
      simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
      rw [hh_of_neg (by omega), map_zero, zero_mul]
    · simp [srcMat, jtMatrix]
  have hv := congrArg (fun v => (srcMat (I ∘ τ) (C ∘ τ))⁻¹ *ᵥ v) hrow
  simp only [mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec] at hv
  exact congrFun hv a

/-- **The lower coframe below a cut is the tail's coframe.**  If the rows from `k` see no column
before `k`, all `C_j > 0`, and the columns `C_j ≤ c` are exactly those from `k`, then `R` and the
lower coframe of the tail lists agree in every coefficient `z^t`, `t ≤ c`. -/
theorem srcR_coeff_tail (hI : StrictAnti I) (hC : StrictAnti C) (hle : ∀ i, C i ≤ I i)
    (hpos : ∀ j, 0 < C j) {k : ℕ} (hk : k ≤ n) (hsep : SeparatedAt I C k) {c : ℤ}
    (hcut : ∀ j : Fin n, C j ≤ c → k ≤ (j : ℕ)) {t : ℕ} (ht : (t : ℤ) ≤ c) :
    (srcR I C).coeff t =
      (srcR (I ∘ tailIdx n k hk) (C ∘ tailIdx n k hk)).coeff t := by
  set τ := tailIdx n k hk with hτ
  unfold srcR
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  congr 1
  symm
  refine Fintype.sum_of_injective (M := LamK) τ (tailIdx_injective hk) _ _ (fun j hj => ?_)
    fun b => ?_
  · rw [mem_range_tailIdx] at hj
    rw [if_neg, mul_zero]
    intro h
    have := hpos j
    have hj' := hcut j (by omega)
    omega
  · simp only [Function.comp_apply]
    rw [srcU_tail hI hC hle hk hsep b]

/-- The tail's lower coframe has degree at most `c` when every tail column is at most `c`. -/
theorem srcR_tail_natDegree_le {m : ℕ} {I' C' : Fin m → ℤ} {c : ℕ} (hc : ∀ j, C' j ≤ c) :
    (srcR I' C').natDegree ≤ c := by
  unfold srcR
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  have := hc j
  omega

end SkewRibbonPeriod
