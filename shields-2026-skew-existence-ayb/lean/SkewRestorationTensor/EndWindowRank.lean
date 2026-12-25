/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/EndWindowRank.lean (cited tensor)
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Projected ranges at a prefix

Formalizes the linear algebra of `shields-2026-skew-restoration-tensor.tex`, «Reading the ends»
(`subsec:reading`, `lem:divisor-test`, `eq:prefix`). The diagram-specific identification of the
projected dimensions with occupied seats is separate.
-/

namespace SkewRestorationTensor

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Subtracting two lifts of a common prefix identifies the intersection of the projected ranges
with the part of an idempotent projection coming from vectors of zero prefix. -/
theorem map_range_inf_map_range_sub_id (π : V →ₗ[K] W) (Q : V →ₗ[K] V)
    (hQ : ∀ x, Q (Q x) = Q x) :
    (LinearMap.range Q).map π ⊓ (LinearMap.range (LinearMap.id - Q)).map π =
      (LinearMap.ker π).map (π.comp Q) := by
  ext w
  constructor
  · rintro ⟨⟨_, ⟨a, rfl⟩, ha⟩, ⟨_, ⟨b, rfl⟩, hb⟩⟩
    refine ⟨Q a - ((LinearMap.id - Q : V →ₗ[K] V) b), ?_, ?_⟩
    · change π (Q a - ((LinearMap.id - Q : V →ₗ[K] V) b)) = 0
      rw [map_sub, ha, hb, sub_self]
    · change π (Q (Q a - ((LinearMap.id - Q : V →ₗ[K] V) b))) = w
      simpa [LinearMap.sub_apply, hQ] using ha
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨Q a, ⟨a, rfl⟩, rfl⟩, ⟨(LinearMap.id - Q : V →ₗ[K] V) (-a), ⟨-a, rfl⟩, ?_⟩⟩
    have ha' : π a = 0 := ha
    simp [ha', LinearMap.sub_apply]

/-- The two prefix dimensions add to the prefix length plus the rank of the cross block.
For coordinate prefixes the cross block is the restriction of `π.comp Q` to `π.ker`. -/
theorem prefix_finrank_add [FiniteDimensional K W] (π : V →ₗ[K] W) (Q : V →ₗ[K] V)
    (hπ : Function.Surjective π) (hQ : ∀ x, Q (Q x) = Q x) :
    Module.finrank K ((LinearMap.range Q).map π) +
        Module.finrank K ((LinearMap.range (LinearMap.id - Q)).map π) =
      Module.finrank K W + Module.finrank K ((LinearMap.ker π).map (π.comp Q)) := by
  have hsup : (LinearMap.range Q).map π ⊔ (LinearMap.range (LinearMap.id - Q)).map π = ⊤ := by
    apply top_unique
    intro w _
    obtain ⟨x, rfl⟩ := hπ w
    let Q' : V →ₗ[K] V := LinearMap.id - Q
    exact Submodule.mem_sup.mpr ⟨π (Q x), ⟨Q x, ⟨x, rfl⟩, rfl⟩,
      π (Q' x), ⟨Q' x, ⟨x, rfl⟩, rfl⟩, by simp [Q', LinearMap.sub_apply]⟩
  have hd := Submodule.finrank_sup_add_finrank_inf_eq
    ((LinearMap.range Q).map π) ((LinearMap.range (LinearMap.id - Q)).map π)
  rw [hsup, finrank_top, map_range_inf_map_range_sub_id π Q hQ] at hd
  exact hd.symm

end SkewRestorationTensor
