/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.TwoCopyMatrix

/-!
# Injective integer labels against the decreasing enumeration of their value set

Formalizes the relabelling used in `shields-2026-skew-ribbon-recognition.tex`,
`ph:two-copy-equation`: an injective labelling `v : α → ℤ` of a finite index type whose value set
is `S` is related to the decreasing enumeration `decEnum S` by a unique equivalence.

* `exists_equiv_decEnum`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

theorem exists_equiv_decEnum {α : Type*} [Finite α] (v : α → ℤ) (hv : Function.Injective v)
    (S : Finset ℤ) {N : ℕ} (hS : S.card = N) (hmem : ∀ z, z ∈ S ↔ ∃ x, v x = z) :
    ∃ e : α ≃ Fin N, ∀ x, decEnum S hS (e x) = v x := by
  choose f hf using fun x => exists_decEnum S hS ((hmem (v x)).mpr ⟨x, rfl⟩)
  have hinj : Function.Injective f := fun a b hab => hv (by rw [← hf a, ← hf b, hab])
  have hsurj : Function.Surjective f := fun i => by
    obtain ⟨x, hx⟩ := (hmem (decEnum S hS i)).mp (decEnum_mem S hS i)
    exact ⟨x, (decEnum_strictAnti S hS).injective (by rw [hf x, hx])⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

end SkewRibbonRecognition
