/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.LayerCanon
import SkewRibbonCuts.Transport

/-!
# Commuting reversals: the statements

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `thm:action`.

A ribbon `c` has the canonical list `L = [K_1, …, K_r]` (`SkewRibbonAYB.Rib.IsCanonicalList`),
`c = K_1 ∘ (K_2 ∘ ⋯ ∘ K_r)` (`Rib.prod`).  For a set `ε` of positions, `flipAt L ε` reverses the
entries at the positions in `ε`; its product `memberRib L ε` is a member of the Schur class of `c`
(`ε` ranges over the subsets of the nonpalindromic positions `nonpalPos L`, which gives the
`2 ^ r` members).  A coarsening of the member `ε` is a subset `T ⊆ (memberRib L ε).c`.

A *transition* `CoarMor n P Q` from the coarsenings of `P` to those of `Q` is a bijection of the
coarsenings together with, for each coarsening `T`, a bijection of the gap occurrences `(a, j)`
(`IsGap`) of `T` and of its image preserving the length `j`.  `CoarMor.toMark` is the induced
bijection of the marked coarsenings `Mark n P`.

`IsActionSystem L M` says that the transitions `M ε ε'` between all pairs of members satisfy:
`M ε ε` is the identity; `M ε ε'' = M ε' ε'' ∘ M ε ε'`; and `M ε ε'` preserves the finest start
classes of the pair `(c^ε, c^ε')` (the classes of the graphs `H_t` of `Defs.finest`) at `t = n - j`
for every occurrence of length `j`.  `action_system` is the content of `thm:action`: such a system
exists.  The reversal of the factor `i` is `σ_i = M ε (ε Δ {i})`; it is an involution
(`sigma_involutive`), the reversals commute (`sigma_comm`), they preserve the multiset of gap
lengths (`sigma_gaps`), each preserves the finest classes of its pair (`sigma_classes`), and a
product of reversals preserves the finest classes of the resulting pair (`chain_classes`).

`ClassAction` realizes the system on both disjoint unions. `TreeAction` gives a separate
construction on coarsenings by local reversals of near powers.
The nontrivial case is `r ≥ 2` nonpalindromic entries; for the empty list, or when every entry is
palindromic, the cube is a single member and the system is the identity.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings SkewRibbonAYB Finset

/-- The coarsenings of `P` with a marked gap occurrence. -/
abbrev Mark (n : ℕ) (P : Finset ℕ) : Type :=
  Σ T : {T // T ⊆ P}, {o : ℕ × ℕ // IsGap n T.1 o.1 o.2}

/-- A transition from the coarsenings of `P` to those of `Q` of weight `n`: a bijection of the
coarsenings and, for each coarsening, a length-preserving bijection of the gap occurrences. -/
structure CoarMor (n : ℕ) (P Q : Finset ℕ) where
  /-- The bijection of the coarsenings. -/
  base : {T // T ⊆ P} ≃ {T // T ⊆ Q}
  /-- The bijection of the gap occurrences of a coarsening and of its image. -/
  occ : ∀ T : {T // T ⊆ P}, {o : ℕ × ℕ // IsGap n T.1 o.1 o.2} ≃
    {o : ℕ × ℕ // IsGap n (base T).1 o.1 o.2}
  /-- The length of the gap is preserved. -/
  len : ∀ T o, (occ T o).1.2 = o.1.2

/-- The bijection of the marked coarsenings induced by a transition. -/
def CoarMor.toMark {n : ℕ} {P Q : Finset ℕ} (M : CoarMor n P Q) : Mark n P ≃ Mark n Q :=
  Equiv.sigmaCongr M.base M.occ

/-- A transition preserves the classes of a family `R` of partitions of the starts: a gap of
length `j` keeps the class of its start at `t = n - j`. -/
def CoarMor.PreservesClasses {n : ℕ} {P Q : Finset ℕ} (M : CoarMor n P Q) (R : Fam) : Prop :=
  ∀ T o, R (n - o.1.2) o.1.1 ((M.occ T o).1.1)

/-- The positions of the canonical list `L` whose entry differs from its reversal. -/
def nonpalPos (L : List Rib) : Finset ℕ :=
  (Finset.range L.length).filter fun i => (L.getD i Rib.unit).rev ≠ L.getD i Rib.unit

/-- The list `L` with the entries at the positions in `ε` reversed. -/
def flipAt (L : List Rib) (ε : Finset ℕ) : List Rib :=
  L.mapIdx fun i K => if i ∈ ε then Rib.rev K else K

/-- The member of the Schur class of `Rib.prod L` with the factors at the positions `ε`
reversed. -/
def memberRib (L : List Rib) (ε : Finset ℕ) : Rib := Rib.prod (flipAt L ε)

/-- The members of the Schur class of `Rib.prod L`: the sets of reversed nonpalindromic positions.
-/
abbrev Cube (L : List Rib) : Type := {ε : Finset ℕ // ε ⊆ nonpalPos L}

/-- The transitions `M ε ε'` between the members of the Schur class of `Rib.prod L` form an action
system: the identity, the composition law, and the preservation of the finest start classes of the
pair. -/
def IsActionSystem (L : List Rib)
    (M : ∀ ε ε' : Cube L, CoarMor (Rib.prod L).w (memberRib L ε.1).c (memberRib L ε'.1).c) :
    Prop :=
  (∀ ε, (M ε ε).toMark = Equiv.refl _) ∧
  (∀ ε ε' ε'', (M ε ε'').toMark = (M ε ε').toMark.trans (M ε' ε'').toMark) ∧
  (∀ ε ε', (M ε ε').PreservesClasses (finest (memberRib L ε.1).c (memberRib L ε'.1).c))

end SkewRibbonCuts
