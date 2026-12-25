/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Batteries.Tactic.OpenPrivate
import SkewExistenceAyb.Slab.Initial.Domains
import SkewExistenceAyb.Slab.Three.WitnessTwo

/-!
# A pair of words satisfying the hypotheses of the short slab

The words of three and of five slabs satisfy every hypothesis of
`Initial.short_slab_of_end_placements`.  The words of all numbers of slabs from three satisfy those
of `Initial.short_slab_of_domains` with every placement in another word.
-/

namespace SkewExistenceAyb.Slab.Initial

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset Matrix
open SkewExistenceAyb.Slab.Three (HasChart)
open private F F_span pair reach lists head_cuts low_units reads lists_eq slab_eq head_masks
  turned_masks bounds rot_bounds rot_height places from SkewExistenceAyb.Slab.Three.WitnessTwo

/-- **The hypotheses of `lem:short-slab` from the two end placements are satisfiable** by two
different words. -/
theorem end_placements_witness :
    ∃ (G H G' H' : Diagram) (h : Coequal G H 25) (h' : Coequal G' H' 41),
      ∀ (v : Window h.left h.span_left (0 * 8 + 1) (8 - 1 - 1))
        (v' : Window h'.left h'.span_left (4 * 8 + 1) (8 - 1 - 1)),
        (wK v = wK v' ∧ wS v = wS v' ∧ wP v = wP v') ∧ HasChart G 8 ∧ HasChart G' 8 := by
  have : Fact (3 ≤ 3) := ⟨le_rfl⟩
  have : Fact (3 ≤ 5) := ⟨by omega⟩
  have cutG : IsCut (rotate (F 3)) (8 - 1) := rot_height 3 7 (by omega) rfl
  refine ⟨F 3, _, F 5, _, pair 3, pair 5, fun v v' => ?_⟩
  have H := short_slab_of_end_placements (e := 3)
    (b := 8) (c := 1) (d := 8) (m := 3) (m' := 5) (lists 3) (h := pair 3) (h' := pair 5)
    (hreach := reach 3) (hreach' := reach 5) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (head_cuts 3) (head_cuts 5) cutG (low_units 3 5) (reads 3)
    (by rw [lists_eq 3 5]; exact reads 5) (fun j j' hj hj' v v' i k _ c => ?_) SlabStep.base
    (head_masks 3 5) (turned_masks 3 5) (bounds 3 3) (bounds 3 5) (rot_bounds 3 3)
    (rot_bounds 3 5) (places 3).first (places 3).last (places 5).first (places 5).last
  · exact ⟨H.1 0 4 (by omega) (by omega) v v', H.2⟩
  rw [Matrix.sub_apply, slab_eq 3 5 hj hj' v v', sub_self] at c
  exact absurd rfl c

/-- **The hypotheses of `lem:short-slab` with placements in other domains are satisfiable**: the
family of the words of at least three slabs, each slab being placed in the word with two more
slabs. -/
theorem domains_witness :
    ∃ (G : {k : ℕ // 3 ≤ k} → Diagram), (∀ k, span (G k) = 8 * k.1 + 1) ∧
      ∀ k, HasChart (G k) 8 := by
  have fact : ∀ k : {k : ℕ // 3 ≤ k}, Fact (3 ≤ k.1) := fun k => ⟨k.2⟩
  have three : Fact (3 ≤ 3) := ⟨le_rfl⟩
  have next : ∀ k : {k : ℕ // 3 ≤ k}, 3 ≤ k.1 + 2 := fun k => by omega
  have fact2 : ∀ k : {k : ℕ // 3 ≤ k}, Fact (3 ≤ k.1 + 2) := fun k => ⟨next k⟩
  refine ⟨fun k => F k.1, fun k => F_span k.1, (short_slab_of_domains (e := 3) (b := 8) (c := 1)
    (d := 8) (ι := {k : ℕ // 3 ≤ k}) (m := fun k => k.1) (h := fun k => pair k.1)
    (hreach := fun k => reach k.1) (lists 3) ⟨3, le_rfl⟩ (by omega) (by omega) (by omega)
    (fun k => by omega) (fun k => by have := k.2; omega) (fun k => head_cuts k.1)
    (fun k => rot_height k.1 7 (by have := k.2; omega) rfl) (fun k => low_units 3 k.1)
    (fun k => by rw [lists_eq 3 k.1]; exact reads k.1)
    (fun i i' j j' hj hj' v v' x y _ c => ?_) SlabStep.base (fun k => head_masks 3 k.1)
    (fun k => turned_masks 3 k.1) (fun k => bounds 3 k.1) (fun k => rot_bounds 3 k.1)
    (fun k j hj => ⟨⟨k.1 + 2, next k⟩, j, by change j + 2 ≤ k.1 + 2; omega, fun v v₁ => ?_⟩)
    (fun k j hj => ⟨⟨k.1 + 2, next k⟩, max j 1, by omega,
      by change max j 1 < k.1 + 2; have := k.2; omega, fun v v₁ => ?_⟩)).2⟩
  · rw [Matrix.sub_apply, slab_eq i.1 i'.1 hj hj' v v', sub_self] at c
    exact absurd rfl c
  · exact slab_eq k.1 (k.1 + 2) hj (by omega) v v₁
  · exact slab_eq k.1 (k.1 + 2) hj (by have := k.2; omega) v v₁

end SkewExistenceAyb.Slab.Initial
