/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.CyclicSeparation
import SkewExistenceAyb.Layers.WholeLayer

/-!
# The strip and layer lemmas over a field of characteristic zero

`lem:cyclic-separation` discharges the hypothesis `CyclicSeparation` of `lem:positive-excess` and
`lem:whole-layer`.
-/

namespace SkewExistenceAyb.Layers

variable {K : Type*} [Field K] [CharZero K]

/-- `lem:cyclic-separation` in the form used on the strip. -/
theorem cyclicSeparation : CyclicSeparation K := by
  intro d _ A B t q hA0 _ hA hB hcyc hper
  obtain ⟨h, h1, h2, h3, h4, h5, h6⟩ :=
    cyclic_separation A B t q hA hB hA0 hcyc (fun p hp => hper p hp)
  have : NeZero h := ⟨by omega⟩
  have dvd : ∀ x : ZMod d, (h : ZMod d) ∣ x ↔ h ∣ x.val := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      rw [ZMod.val_mul, ZMod.val_natCast_of_lt h2]
      exact (Nat.dvd_mod_iff h3).2 (dvd_mul_right _ _)
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← Nat.cast_mul, ← hn, ZMod.natCast_zmod_val]⟩
  refine ⟨h, h1, h2, h3, (dvd q).1 h4, (h5 h).2 dvd_rfl, fun s hs => ?_, fun i hi => ?_⟩
  · have := (dvd (s : ZMod d)).1 ((h5 s).1 hs)
    rw [ZMod.val_natCast] at this
    exact (Nat.dvd_mod_iff h3).1 this
  · rw [h6 i fun h => hi ((dvd i).1 h)]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul]

end SkewExistenceAyb.Layers
