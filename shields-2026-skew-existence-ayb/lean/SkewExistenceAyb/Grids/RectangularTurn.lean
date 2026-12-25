/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# The linear algebra of a rectangular turn

The final part of the proof of `lem:rectangular-turn`: the two kernel decompositions of the Hankel
blocks force the coordinate set `B` to be reflection invariant and closed, in both directions,
under every fitting step of the multiplier.
-/

namespace SkewExistenceAyb

open Finset

variable {K : Type*} [Field K]

/-- The Hankel entry `S[m - i - j]` of a multiplier with coefficients `S`, zero past `m`. -/
def turnHankel (S : ℕ → K) (m i j : ℕ) : K := if i + j ≤ m then S (m - i - j) else 0

/-- **Linear core of `lem:rectangular-turn`.**  `A`, `B`, `F` are sets of positions in `[0, m]`.
`h1` is the first kernel decomposition: in a solution of the end equations of the placement
`(A + B, F)`, the part on `B` is carried into the reflection of `B`.  `h2` is what the second
decomposition gives: a signal on `F` killed by the block `A` is killed by the block `B`.  Then
`B` is reflection invariant and closed under every fitting step of `S`, forward and backward.

The two decompositions are hypotheses here; deriving them from separate transport of a true turn
is not part of this statement. -/
theorem rectangular_turn_closed (S : ℕ → K) (hS0 : S 0 ≠ 0) {m : ℕ} (A B F : Finset ℕ)
    (hB : ∀ b ∈ B, b ≤ m)
    (h1 : ∀ a b : ℕ → K,
      (∀ f ∈ F, ∑ i ∈ A, turnHankel S m f i * a i + ∑ i ∈ B, turnHankel S m f i * b i = 0) →
      ∀ x ≤ m, x ∉ B → ∑ i ∈ B, turnHankel S m x i * b i = 0)
    (h2 : ∀ g : ℕ → K, (∀ a ∈ A, ∑ f ∈ F, turnHankel S m a f * g f = 0) →
      ∀ b ∈ B, ∑ f ∈ F, turnHankel S m b f * g f = 0) :
    (∀ b ∈ B, m - b ∈ B) ∧
      (∀ b ∈ B, ∀ s, S s ≠ 0 → b + s ≤ m → b + s ∈ B) ∧
      (∀ b ∈ B, ∀ s, S s ≠ 0 → s ≤ b → b - s ∈ B) := by
  classical
  have hsym : ∀ i j, turnHankel S m i j = turnHankel S m j i := fun i j => by
    simp only [turnHankel, add_comm i j, Nat.sub_right_comm]
  -- the block `A × F` as a linear map
  let α : (F → K) →ₗ[K] (A → K) :=
    Matrix.mulVecLin (Matrix.of fun (a : A) (f : F) => turnHankel S m a f)
  have hzero : ∀ b0 ∈ B, ∀ x ≤ m, x ∉ B → turnHankel S m x b0 = 0 := by
    intro b0 hb0 x hx hxB
    let φ : (F → K) →ₗ[K] K := ∑ f : F, turnHankel S m b0 f • LinearMap.proj f
    have hφ : ∀ v, φ v = ∑ f : F, turnHankel S m b0 f * v f := fun v => by
      simp [φ]
    have hker : LinearMap.ker α ≤ LinearMap.ker φ := by
      intro v hv
      set g : ℕ → K := fun f => if h : f ∈ F then v ⟨f, h⟩ else 0 with hg
      have conv : ∀ i, ∑ f ∈ F, turnHankel S m i f * g f =
          ∑ f : F, turnHankel S m i f * v f := fun i => by
        rw [← sum_coe_sort F]
        exact sum_congr rfl fun f _ => by simp [hg, f.2]
      have := h2 g (fun a ha => by
        rw [conv]
        exact congrFun (LinearMap.mem_ker.1 hv) ⟨a, ha⟩) b0 hb0
      rw [LinearMap.mem_ker, hφ, ← conv]
      exact this
    -- the functional factors through the block
    obtain ⟨ψ, hψ⟩ : ∃ ψ : (A → K) →ₗ[K] K, ψ ∘ₗ α = φ := by
      obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend
        ((LinearMap.ker α).liftQ φ hker ∘ₗ α.quotKerEquivRange.symm.toLinearMap)
      refine ⟨ψ, LinearMap.ext fun v => ?_⟩
      have h := LinearMap.congr_fun hψ ⟨α v, LinearMap.mem_range_self α v⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
      rw [LinearMap.comp_apply, h, LinearEquiv.coe_coe,
        α.quotKerEquivRange_symm_apply_image v (LinearMap.mem_range_self α v)]
      rfl
    set a : ℕ → K := fun i => if h : i ∈ A then -ψ (Pi.single ⟨i, h⟩ 1) else 0 with ha
    set b : ℕ → K := fun i => if i = b0 then 1 else 0 with hb
    have hbsum : ∀ y, ∑ i ∈ B, turnHankel S m y i * b i = turnHankel S m y b0 := fun y => by
      simp [hb, hb0]
    rw [← hbsum x]
    refine h1 a b (fun f hf => ?_) x hx hxB
    have e1 : ∑ i ∈ A, turnHankel S m f i * a i = -turnHankel S m b0 f := by
      have h3 : ψ (α (Pi.single ⟨f, hf⟩ 1)) = turnHankel S m b0 f := by
        rw [← LinearMap.comp_apply, hψ, hφ, sum_eq_single (⟨f, hf⟩ : F)]
        · simp
        · intro c _ hc
          simp [Pi.single_eq_of_ne hc]
        · simp
      have h4 : α (Pi.single ⟨f, hf⟩ 1) =
          ∑ i : A, turnHankel S m i f • Pi.single i (1 : K) := by
        ext j
        simp [α, Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
      rw [h4, map_sum] at h3
      rw [← h3, ← sum_coe_sort A, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, hsym]
      simp [ha, i.2]
    rw [e1, hbsum, hsym, neg_add_cancel]
  have hrefl : ∀ b ∈ B, m - b ∈ B := by
    intro b hb
    by_contra h
    have h0 := hzero b hb (m - b) (Nat.sub_le _ _) h
    have hbm := hB b hb
    rw [turnHankel, if_pos (by omega), show m - (m - b) - b = 0 by omega] at h0
    exact hS0 h0
  have hfwd : ∀ b ∈ B, ∀ s, S s ≠ 0 → b + s ≤ m → b + s ∈ B := by
    intro b hb s hs hbs
    by_contra h
    have hx : m - (b + s) ∉ B := fun c => h <| by
      have := hrefl _ c
      rwa [Nat.sub_sub_self hbs] at this
    have h0 := hzero b hb _ (Nat.sub_le _ _) hx
    rw [turnHankel, if_pos (by omega), show m - (m - (b + s)) - b = s by omega] at h0
    exact hs h0
  refine ⟨hrefl, hfwd, fun b hb s hs hsb => ?_⟩
  have hbm := hB b hb
  have := hrefl _ (hfwd _ (hrefl b hb) s hs (by omega))
  rwa [show m - (m - b + s) = b - s by omega] at this

end SkewExistenceAyb
