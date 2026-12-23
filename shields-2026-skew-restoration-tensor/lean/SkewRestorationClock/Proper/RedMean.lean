/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedMean.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Proper.RedDisjoint

/-!
# `lem:red-supply`: the mean identity gives the frequency identity and the disjointness step

Formalizes `shields-2026-skew-restoration-clock.tex`, «Active shifts in a proper subgroup»
(`lem:red-supply`, proof): "At any cost where that identity has been proved, multiply it by a
character of `i + j` and sum over the residue plane.  The four products involving `k` vanish: at fixed
`i + j` the other factor sums to zero by skewness.  The remaining two give
`2 Σ_{a+c=A} F̂_a(ν) Ĝ_c(ν) = 0`.  At a frequency of `β = Ḡ_0` the earlier red factors vanish by
induction.  This proves the disjointness needed at the next cost."

In convolution form (no characters): `cv_identity_of_mean` turns the mean identity
`Σ_{a+c=A} 𝒴(F̄_a, Ḡ_c) = 0` on residue triples into `Σ_{a+c=A} F̄_a ⋆ Ḡ_c = 0`;
`orth_propagate` gives `F̄_A ⋆ β = 0` from `F̄_a ⋆ β = 0` for `a < A` and `Ḡ_0 = β`.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

variable {K : Type*} [Field K] {q : ℕ} [NeZero q]

/-- **The mean identity on residue triples gives the convolution identity.** -/
theorem cv_identity_of_mean [CharZero K] (A : ℕ) (F Gm : ℕ → ZMod q → K)
    (hF : ∀ a, ∑ i, F a i = 0) (hG : ∀ c, ∑ i, Gm c i = 0) (κ : ZMod q)
    (hmean : ∀ i j l : ZMod q, i + j + l = κ →
      ∑ a ∈ Finset.range (A + 1), ysymG (F a) (Gm (A - a)) i j l = 0) (u : ZMod q) :
    ∑ a ∈ Finset.range (A + 1), cv (F a) (Gm (A - a)) u = 0 := by
  have h1 : ∑ i, ∑ a ∈ Finset.range (A + 1), ysymG (F a) (Gm (A - a)) i (u - i) (κ - u) = 0 :=
    Finset.sum_eq_zero fun i _ => hmean i (u - i) (κ - u) (by ring)
  rw [Finset.sum_comm] at h1
  have h2 : ∑ a ∈ Finset.range (A + 1), ∑ i, ysymG (F a) (Gm (A - a)) i (u - i) (κ - u) =
      2 * ∑ a ∈ Finset.range (A + 1), cv (F a) (Gm (A - a)) u := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => sum_ysym_plane _ _ (hF a) (hG _) u (κ - u)
  rw [h2] at h1
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

/-- **Orthogonality to `β` propagates up the levels.**  If `Σ_{a+c=A} F_a ⋆ G_c = 0`, `G_0 = β`
and `F_a ⋆ β = 0` for `a < A`, then `F_A ⋆ β = 0`. -/
theorem orth_propagate [CharZero K] (A : ℕ) (F Gm : ℕ → ZMod q → K) (hid : ∀ u,
    ∑ a ∈ Finset.range (A + 1), cv (F a) (Gm (A - a)) u = 0)
    (hIH : ∀ a < A, cv (F a) (Gm 0) = 0) : cv (F A) (Gm 0) = 0 := by
  have hring : ∑ a ∈ Finset.range (A + 1), lst (F a) * lst (Gm (A - a)) = 0 := by
    have : ∀ a, lst (F a) * lst (Gm (A - a)) = lst (cv (F a) (Gm (A - a))) := fun a => lst_mul _ _
    simp only [this]
    have h1 : lst (fun u => ∑ a ∈ Finset.range (A + 1), cv (F a) (Gm (A - a)) u) = 0 := by
      have : (fun u => ∑ a ∈ Finset.range (A + 1), cv (F a) (Gm (A - a)) u) = 0 :=
        funext hid
      rw [this]; exact lst_zero
    have h2 := lst_sum (Finset.range (A + 1)) (fun _ => (1 : K))
      (fun a => cv (F a) (Gm (A - a)))
    simp only [one_mul, one_smul] at h2
    rw [← h2]; exact h1
  rw [Finset.sum_range_succ, Nat.sub_self] at hring
  -- lst (F A) * lst (Gm 0) = - Σ_{a<A} lst (F a) * lst (Gm (A - a))
  apply cv_cancel
  apply lst_inj
  rw [← lst_mul (cv (F A) (Gm 0)) (Gm 0), ← lst_mul (F A) (Gm 0), lst_zero]
  have hz : ∀ a ∈ Finset.range A, lst (F a) * lst (Gm (A - a)) * lst (Gm 0) = 0 := by
    intro a ha
    have := hIH a (Finset.mem_range.1 ha)
    calc lst (F a) * lst (Gm (A - a)) * lst (Gm 0) = lst (Gm (A - a)) * (lst (F a) * lst (Gm 0)) := by
          ring
      _ = 0 := by rw [lst_mul, this, lst_zero, mul_zero]
  have e : lst (F A) * lst (Gm 0) =
      -∑ a ∈ Finset.range A, lst (F a) * lst (Gm (A - a)) := by
    linear_combination hring
  calc lst (F A) * lst (Gm 0) * lst (Gm 0)
      = (-∑ a ∈ Finset.range A, lst (F a) * lst (Gm (A - a))) * lst (Gm 0) := by rw [e]
    _ = -∑ a ∈ Finset.range A, lst (F a) * lst (Gm (A - a)) * lst (Gm 0) := by
        rw [neg_mul, Finset.sum_mul]
    _ = 0 := by rw [Finset.sum_eq_zero hz, neg_zero]

end SkewRestorationClock.Proper
