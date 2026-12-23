/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.MinorProduct
import SkewRestorationClock.Grid.CompSchurDvd
import SkewRestorationClock.Grid.ProfileOccFlags
import SkewRestorationClock.Probes.CornerCompanion

/-!
# The multiset of the large functions of the mate and of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid» and
«Whole components and the two end windows»: "each such factor of the corner on the source is the
function of `D_i ∘_ω E` for a component `D_i` of `D⁻`, once per occurrence ... The same multiset of
large functions occurs on `H` by `lem:paired`, with no prescribed order."

* `emultiplicity_bd_eq_count`: for an irreducible `f`, the multiplicity of `f` in the proper minor
  of a profile is the number of its positive components whose function is associated to `f`
  (`bd_toep_eq_prod_comps` and the irreducibility of the function of a component);
* `large_multiset_eq`: if the proper minor of a profile `P` is the corner of the composite `ω ∘ D`
  (as for the mate of a source with the cells of `ω ∘ D` and equal proper minors), then for every
  irreducible `f` of span at least the period the number of positive components of `P` with
  function associated to `f` equals the number of components of the interior of `D` whose
  composite with `ω` has a function associated to `f`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows

open scoped Classical in
/-- **The multiplicity of a prime in the proper minor counts the components of its function.** -/
theorem emultiplicity_bd_eq_count {n : ℕ} (P : Profile n) {f : Lambda} (hf : Irreducible f) :
    emultiplicity f (bd toep (profRows P) (profCols P)) =
      ∑ C ∈ compsOf (profRows P) (profCols P),
        if Associated f (bd toep (window (profRows P) C.1 (C.2 + 1))
          (window (profCols P) C.1 (C.2 + 1))) then (1 : ℕ∞) else 0 := by
  classical
  rw [bd_toep_eq_prod_comps _ _ _ rfl (validFlags_profile P), Finset.emultiplicity_prod hf.prime]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hc := mem_compsOf.1 hC
  have hir : Irreducible (bd toep (window (profRows P) C.1 (C.2 + 1))
      (window (profCols P) C.1 (C.2 + 1))) := by
    rw [← compProfile_schur hc]; exact compSchur_irreducible hc
  split_ifs with he
  · rw [← emultiplicity_eq_of_associated_right he]
    simpa only [pow_one, Nat.cast_one] using emultiplicity_pow_self_of_prime hf.prime 1
  · exact emultiplicity_eq_zero.mpr ((hf.dvd_irreducible_iff_associated hir).not.mpr he)

open scoped Classical in
/-- **The large functions of the mate and of the source have the same multiplicities.** -/
theorem large_multiset_eq {n : ℕ} (P : Profile n) {ω : SkewGluing.MarkedInner} (hω : ω.IsLegal)
    {D : SkewGluing.Diagram} (hD : SkewGluing.IsConnectedSkew D) (hcard : 2 ≤ D.card)
    (hcorner : (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det =
      CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMarked ω).compose D))
        ((isLegal_toCorner ω).mpr hω |>.connected_compose (isConnectedSkew_iff.mpr hD)).1.interior)
    {f : Lambda} (hf : Irreducible f)
    (hs : (toCornerMarked ω).period ≤ (SkewCornerDescent.Matrix.polynomialSpan f : ℤ)) :
    ∑ C ∈ compsOf (profRows P) (profCols P),
        (if Associated f (bd toep (window (profRows P) C.1 (C.2 + 1))
          (window (profCols P) C.1 (C.2 + 1))) then (1 : ℕ∞) else 0) =
      ∑ C ∈ (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).attach,
        if Associated f (SkewGluing.cellSchur (ω.compose C.1)) then (1 : ℕ∞) else 0 := by
  classical
  have hω' := (isLegal_toCorner ω).mpr hω
  have hD' : CornerGluing.IsConnectedSkew D := hD
  rw [← emultiplicity_bd_eq_count P hf, bd_profile_proper, hcorner,
    hω'.highSpan_multiplicity_count hD' hcard hf hs]
  refine Finset.sum_congr rfl fun C _ => ?_
  have hCc : CornerGluing.IsConnectedSkew C.1 :=
    CornerGluing.isConnectedSkew_component hD'.1.interior C.2
  have e : CornerGluing.cellSchur ((toCornerMarked ω).compose C.1)
      (hω'.connected_compose hCc).1 = SkewGluing.cellSchur (ω.compose C.1) :=
    cornerSchur_compose hω hCc _
  rw [e]

end SkewRestorationClock.Grid
