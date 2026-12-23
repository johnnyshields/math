/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Finest
import SkewRibbonCuts.Transport

/-!
# Gap positions in coarsenings of Schur-equivalent ribbons: statements

Formalizes `shields-2026-skew-ribbon-cuts.tex`, section `subsec:results` (`thm:positions`).

The statements of parts (i) and (iii) of `thm:positions`, over the definitions of
`SkewRibbonCuts.Defs`; part (ii), `finest_residues` and `commonInner_dvd`, is stated and proved in
`Residues`.  Equality of the Schur functions of the ribbons is carried through the
unsigned inventory `G` (`SkewRibbonAYB.schur_eq_iff_G_eq` identifies the two).

Each theorem below is assembled from the modules `Finest` (part (i)) and `Transport` (part (iii)).  Sorry-free.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- `thm:positions`(i), partition and coherence: the components of the graphs `H_t` form a
coherent family of partitions of the starts. -/
theorem finest_partition_coherent {n : ℕ} {P Q : Finset ℕ} :
    IsPartitionThrough (finest P Q) (n - 1) ∧ CoherentThrough (finest P Q) (n - 1) :=
  ⟨finest_partition P Q _, finest_coherent P Q _⟩

/-- `thm:positions`(i), balance: the family `finest P Q` is balanced for `P, Q`. -/
theorem finest_balanced {n : ℕ} {P Q : Finset ℕ} (h : PositionHyp n P Q) :
    BalancedThrough n P Q (finest P Q) (n - 1) :=
  finest_balanced' h.hP h.hQ h.hG

/-- `thm:positions`(i), finest: for every `T < n`, every coherent family of partitions balanced
through `T` is coarser than `finest P Q` through `T`.  With `finest_partition_coherent` and
`finest_balanced` this makes the family the unique finest coherent balanced one, and its
restriction to `t ≤ T` the finest one there. -/
theorem finest_le {n : ℕ} {P Q : Finset ℕ} (h : PositionHyp n P Q) {T : ℕ} (hT : T < n)
    {R : Fam} (hR : IsPartitionThrough R T) (hc : CoherentThrough R T)
    (hb : BalancedThrough n P Q R T) : FinerThrough (finest P Q) R T :=
  finest_le_of_balanced h.hP h.hQ h.hG hT hR hc hb

/-- `thm:positions`(iii): a bijection of the coarsenings of `P` and `Q` with a correspondence of
their gap occurrences preserving the length `j` and the class of the start at `t = n - j`, for all
occurrences simultaneously.

  **Differs from the paper's route.** The paper builds the bijection from the three-prefix
  exchange with named occurrences and a Hall-type alternating-path argument; here equal counts of
  coarsenings by multiset of labeled gaps are proved by a weighted exchange and an induction on
  the label degree (`Hybrid.labels_count`), and the bijection comes from the equal fiber counts. -/
theorem positions_bijection {n : ℕ} {P Q : Finset ℕ} (h : PositionHyp n P Q) :
    ∃ f : {T // T ⊆ P} ≃ {T // T ⊆ Q}, ∀ T : {T // T ⊆ P},
      ∃ φ : {o : ℕ × ℕ // IsGap n T.1 o.1 o.2} ≃ {o : ℕ × ℕ // IsGap n (f T).1 o.1 o.2},
        ∀ o, (φ o).1.2 = o.1.2 ∧ finest P Q (n - o.1.2) o.1.1 (φ o).1.1 :=
  positions_bijection_of_inventories h.pos h.hP h.hQ h.hG

end SkewRibbonCuts
