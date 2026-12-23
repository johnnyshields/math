/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib
import SkewParityWord.Compound.Forward
import SkewParityWord.Compound.Converse

/-!
# Linear combinations of weak states

Formalizes `shields-2026-skew-parity-word.tex`, «Cutting at the last even letter»
(`sec:reduction`), the first paragraph of the proof of `prop:signed-last-even`: at fixed frame
and native row count, for any finite linear combination of weak states `D` with coefficients
`a_D`,
`∑ a_D C_D(w) = 0` for every word `w` if and only if `∑ a_D ε(D) s_D = 0`.

**Differs from the paper's route.**  The paper substitutes `h_i ↦ K_i / K_0` on a generic open
set and continues polynomially; here the parameters of the shears are nilpotent, as in
`parity_forward`, and the converse uses the universal coefficients of `exists_universal_coeffs`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N : ℕ}

/-- The functional `S ↦ ∑ a_i [S = B_i]` on coordinate vectors. -/
def lamComb {ι : Type*} [Fintype ι] {q : ℕ} (D : ι → FlagPair N q) (a : ι → ℤ) (S : St N) : ℤ :=
  ∑ i, a i * (if S = (D i).stT then 1 else 0)

/-- `eq:minor` for a family of weak states of one frame and native row count: the multiplier
`u(0)^{N+1} K_0^q` and the substitution `h_i ↦ K_i / K_0` are common to every state, so
`∑ a_D ε(D) s_D = 0` gives `∑ a_D [B_D] g v_G = 0`. -/
theorem generic_comb {ι : Type*} [Fintype ι] (q : ℕ) (D : ι → FlagPair N q) (a : ι → ℤ)
    (h : ∑ i, (a i * (D i).eps) • (D i).s = 0) {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : Matrix (Fin (nSlots N)) (Fin (nSlots N)) R)
    (hg : g * slotZ N R = slotZ N R * g) (hu : IsUnit (col0 g 1)) (hv : IsUnit (col0 g 0)) :
    ∑ i, (a i : R) * cmp g (D i).stT (groundSt N) = 0 := by
  obtain ⟨K, hK⟩ := exists_series_quotient (fun i ↦ col0 g (2 * i + 1))
    (fun i ↦ col0 g (2 * i)) (by simpa using hu)
  have hK' : ∀ d ≤ N, ∑ i ∈ range (d + 1), col0 g (2 * i + 1) * K (d - i) = col0 g (2 * d) :=
    fun d _ ↦ hK d
  have hK0 : IsUnit (K 0) := by
    have h0 := hK 0
    simp only [zero_add, Finset.sum_range_one, mul_zero, Nat.sub_zero] at h0
    have h1 : IsUnit (col0 g 1 * K 0) := by rw [h0]; exact hv
    exact isUnit_of_mul_isUnit_right h1
  set A : Lam →ₐ[ℚ] R := MvPolynomial.aeval (fun d ↦ K d * ((hK0.unit⁻¹ : Rˣ) : R)) with hA
  have hterm : ∀ i, (a i : R) * cmp g (D i).stT (groundSt N) =
      (col0 g 1 ^ (N + 1) * K 0 ^ q) * (((a i * (D i).eps : ℤ) : R) * A (D i).s) := by
    intro i
    rw [eq_minor_cmp (D i) g hg K hK', det_kz_eq (D i) K hK0]
    push_cast
    ring
  simp only [hterm, ← Finset.mul_sum]
  have : ∑ i, ((a i * (D i).eps : ℤ) : R) * A (D i).s = A (∑ i, (a i * (D i).eps) • (D i).s) := by
    simp [map_sum]
  rw [this, h, map_zero, mul_zero]

/-- If `∑ a_D ε(D) s_D = 0`, the functional `lamComb D a` annihilates `[B] g v_G` for every
product `g` of shears with nilpotent parameters followed by `1 + e`. -/
theorem hyp_of_comb {ι : Type*} [Fintype ι] (q : ℕ) (D : ι → FlagPair N q) (a : ι → ℤ)
    (h : ∑ i, (a i * (D i).eps) • (D i).s = 0) (w : List Letter) :
    Hyp (lamComb D a) w := by
  intro R _ _ l hl hn
  set g := shearProd (N := N) l * (1 + slotE N R) with hg
  have hZ : g * slotZ N R = slotZ N R * g := by
    have h1 : (1 + slotE N R) * slotZ N R = slotZ N R * (1 + slotE N R) := by
      rw [add_mul, mul_add, one_mul, mul_one, slotE_mul_slotZ]
    rw [hg, mul_assoc, h1, ← mul_assoc, shearProd_mul_slotZ, mul_assoc]
  obtain ⟨h1, h2⟩ := shearProd_mul_col_zero (N := N) l
  have hv : IsUnit (col0 g 0) := by rw [(col0_one_zero g).2, hg, h1]; exact isUnit_one
  have hu : IsUnit (col0 g 1) := by
    rw [(col0_one_zero g).1, hg, h2]; exact isUnit_col_zero_of_nil l hn
  have hid := generic_comb q D a h g hZ hu hv
  have hsum : ∑ S, (lamComb D a S : R) * cmp g S (groundSt N) =
      ∑ i, (a i : R) * cmp g (D i).stT (groundSt N) := by
    simp only [lamComb, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hsum, hid]

/-- `∑ a_D ε(D) s_D = 0` gives `∑ a_D C_D(w) = 0` for every word. -/
theorem linear_forward {ι : Type*} [Fintype ι] (q : ℕ) (D : ι → FlagPair N q) (a : ι → ℤ)
    (h : ∑ i, (a i * (D i).eps) • (D i).s = 0) (w : List Letter) :
    ∑ i, a i * (((D i).C w : ℕ) : ℤ) = 0 := by
  by_cases hb : (w.count Letter.O : ℤ) - w.count Letter.E = N + 1 - q
  · have h0 := hyp_to_vec w (lamComb D a) (hyp_of_comb q D a h w)
    have hsum : ∑ S, ((lamComb D a S : ℤ) : ℚ) * cw w S = ∑ i, (a i : ℚ) * cw w (D i).stT := by
      simp only [lamComb, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hsum] at h0
    simp only [cw_stT (D _) w hb] at h0
    have : ((∑ i, a i * (((D i).C w : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
      push_cast; exact h0
    exact_mod_cast this
  · apply Finset.sum_eq_zero
    intro i _
    have : (D i).C w = 0 := by
      by_contra hc; exact hb ((D i).bidegree w hc).2
    simp [this]
/-- `∑ a_D C_D(w) = 0` for every word gives `∑ a_D ε(D) s_D = 0`. -/
theorem linear_converse {ι : Type*} [Fintype ι] (q : ℕ) (D : ι → FlagPair N q) (a : ι → ℤ)
    (h : ∀ w, ∑ i, a i * (((D i).C w : ℕ) : ℤ) = 0) :
    ∑ i, (a i * (D i).eps) • (D i).s = 0 := by
  obtain ⟨L, c, hc⟩ := exists_universal_coeffs (N := N)
  have h1 : ∀ i, (a i * (D i).eps) • (D i).s =
      (a i : Lam) * cmp (ghLam (N := N)) (D i).stT (groundSt N) := by
    intro i
    rw [cmp_ghLam, zsmul_eq_mul]
    push_cast
    ring
  simp only [h1]
  have h2 : ∀ i, cmp (ghLam (N := N)) (D i).stT (groundSt N) =
      ∑ w ∈ L, c w * (((D i).C w : ℕ) : Lam) := by
    intro i
    rw [hc]
    rfl
  simp only [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro w _
  have := h w
  have h3 : ((∑ i, a i * (((D i).C w : ℕ) : ℤ) : ℤ) : Lam) = 0 := by rw [this]; simp
  push_cast at h3
  calc ∑ i, (a i : Lam) * (c w * (((D i).C w : ℕ) : Lam))
      = c w * ∑ i, (a i : Lam) * (((D i).C w : ℕ) : Lam) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by rw [h3, mul_zero]
end SkewParityWord
