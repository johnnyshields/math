/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalRawMap

/-!
# The effective local input is unit lower triangular in the selected raws (`a12terminal:spectrum`)

With `γ` the complete coframe of the preceding forest and `H(z) = ∑ h_n zⁿ`, the effective local
input is `V_i = [z^{q+i}] H(z) γ(z)`.  Every preceding coefficient avoids the selected raws
`ξ_j = h_{q+j}`, so under `terminalRawMap` the input is `X i` plus a polynomial in the coordinates
of smaller index: an affine transformation whose linear part is the lower triangular multiplication
matrix of `γ` with diagonal one.
-/

namespace SkewRestorationBash

open MvPolynomial

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The raw `h_n`, with `h_0 = 1`. -/
noncomputable def rawH (n : ℕ) : MvPolynomial ℕ+ ℚ := if h : 0 < n then X ⟨n, h⟩ else 1

/-- The coefficient `[z^{q+i}] H(z) γ(z)`. -/
noncomputable def localInput (γ : ℕ → MvPolynomial ℕ+ ℚ) (q i : ℕ) : MvPolynomial ℕ+ ℚ :=
  ∑ m ∈ Finset.range (q + i + 1), rawH (q + i - m) * γ m

/-- The `ℕ+` index of the selected raw `h_{q+j}`. -/
def selectedIndex (w q : ℕ) (hq : w < q) (j : Fin (w + 1)) : ℕ+ := ⟨q + j.val, by omega⟩

theorem selectedIndex_injective (w q : ℕ) (hq : w < q) :
    Function.Injective (selectedIndex w q hq) := by
  intro a b h
  have := congrArg PNat.val h
  change q + a.val = q + b.val at this
  exact Fin.ext (by omega)

/-- The selected raws indexed by the order dual, so that a higher coordinate is a lower position. -/
def selectedDual (w q : ℕ) (hq : w < q) : (Fin (w + 1))ᵒᵈ → ℕ+ :=
  fun j => selectedIndex w q hq (OrderDual.ofDual j)

theorem selectedDual_injective (w q : ℕ) (hq : w < q) :
    Function.Injective (selectedDual w q hq) := fun a b h =>
  OrderDual.ofDual.injective (selectedIndex_injective w q hq h)

section Triangular

variable {w q : ℕ} (hq : w < q) (κ : ℕ+ → K)

/-- Below `q` the raw `h_n` is not selected and maps to a scalar. -/
theorem terminalRawMap_rawH_below (n : ℕ) (hn : n < q) :
    ∃ k : K, terminalRawMap (selectedDual w q hq) κ (rawH n) = C k := by
  by_cases h0 : 0 < n
  · refine ⟨κ ⟨n, h0⟩, ?_⟩
    simp only [rawH, dif_pos h0]
    apply terminalRawMap_other
    intro j hj
    have := congrArg PNat.val hj
    change q + (OrderDual.ofDual j).val = n at this
    omega
  · refine ⟨1, ?_⟩
    simp [rawH, h0]

/-- At `q + j` the raw `h_{q+j}` is the coordinate `X j`. -/
theorem terminalRawMap_rawH_selected (j : Fin (w + 1)) :
    terminalRawMap (selectedDual w q hq) κ (rawH (q + j.val)) = X (OrderDual.toDual j) := by
  have h0 : 0 < q + j.val := by omega
  simp only [rawH, dif_pos h0]
  exact terminalRawMap_selected (selectedDual w q hq) (selectedDual_injective w q hq) κ
    (OrderDual.toDual j)

/-- **The effective local input is unit lower triangular in the selected raws.** -/
theorem localInput_triangular (γ : ℕ → MvPolynomial ℕ+ ℚ) (hγ0 : γ 0 = 1)
    (hγ : ∀ m ≤ q + w, ∃ k : K, terminalRawMap (selectedDual w q hq) κ (γ m) = C k)
    (i : Fin (w + 1)) :
    ∃ qi : MvPolynomial (Fin (w + 1))ᵒᵈ K, (∀ m ∈ qi.vars, OrderDual.toDual i < m) ∧
      terminalRawMap (selectedDual w q hq) κ (localInput γ q i.val) =
        X (OrderDual.toDual i) + qi := by
  set ψ := terminalRawMap (selectedDual w q hq) κ with hψ
  have hi := i.isLt
  have hsplit : localInput γ q i.val =
      ∑ m ∈ Finset.range (i.val + 1), rawH (q + i.val - m) * γ m +
        ∑ m ∈ Finset.Ico (i.val + 1) (q + i.val + 1), rawH (q + i.val - m) * γ m :=
    (Finset.sum_range_add_sum_Ico _ (by omega)).symm
  rw [hsplit, map_add, Finset.sum_range_succ']
  simp only [map_add, map_sum, map_mul]
  refine ⟨∑ m ∈ Finset.range i.val, ψ (rawH (q + i.val - (m + 1))) * ψ (γ (m + 1)) +
    ∑ m ∈ Finset.Ico (i.val + 1) (q + i.val + 1), ψ (rawH (q + i.val - m)) * ψ (γ m), ?_, ?_⟩
  · intro x hx
    have hx' := MvPolynomial.vars_add_subset _ _ hx
    rcases Finset.mem_union.mp hx' with hx1 | hx2
    · have := MvPolynomial.vars_sum_subset _ _ hx1
      obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp this
      have hm' := Finset.mem_range.mp hm
      have hj : q + i.val - (m + 1) = q + (i.val - (m + 1)) := by omega
      have hsel := terminalRawMap_rawH_selected hq κ ⟨i.val - (m + 1), by omega⟩
      obtain ⟨k, hk⟩ := hγ (m + 1) (by omega)
      rw [hj] at hxm
      change x ∈ (ψ (rawH (q + (i.val - (m + 1)))) * ψ (γ (m + 1))).vars at hxm
      rw [show ψ (rawH (q + (i.val - (m + 1)))) =
        X (OrderDual.toDual (⟨i.val - (m + 1), by omega⟩ : Fin (w + 1))) from hsel, hk] at hxm
      have := MvPolynomial.vars_mul _ _ |> fun h => h hxm
      rcases Finset.mem_union.mp this with h1 | h1
      · rw [MvPolynomial.vars_X] at h1
        have := Finset.mem_singleton.mp h1
        rw [this]
        exact OrderDual.toDual_lt_toDual.mpr (Fin.lt_def.mpr (by
          show i.val - (m + 1) < i.val
          omega))
      · simp at h1
    · have := MvPolynomial.vars_sum_subset _ _ hx2
      obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp this
      have hm' := Finset.mem_Ico.mp hm
      obtain ⟨k1, hk1⟩ := terminalRawMap_rawH_below hq κ (q + i.val - m) (by omega)
      obtain ⟨k2, hk2⟩ := hγ m (by omega)
      change x ∈ (ψ (rawH (q + i.val - m)) * ψ (γ m)).vars at hxm
      rw [hk1, hk2, ← C_mul, vars_C] at hxm
      simp at hxm
  · have hf0 : ψ (rawH (q + i.val - 0)) * ψ (γ 0) = X (OrderDual.toDual i) := by
      rw [Nat.sub_zero, terminalRawMap_rawH_selected hq κ i, hγ0, map_one, mul_one]
    rw [hf0]
    ring

end Triangular

end SkewRestorationBash
