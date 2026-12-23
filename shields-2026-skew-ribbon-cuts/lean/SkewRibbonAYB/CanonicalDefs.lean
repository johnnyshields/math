/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/CanonicalDefs.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.Descent

/-!
# Canonical lists: ribbons and factorizations

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:canonical`
(definitions of ribbons, units, rows, columns, trivial factorizations and canonical lists; and the
statement `PairedListsStatement` of `prop:paired-lists`).

A ribbon up to translation is carried by its weight `w` and its cut set `c` (`Rib`); the
composition product `∘` is `Rib.comp`, built from `compCuts`.  The unit is `(1)` (weight one), a
row is a ribbon without cuts, a column a ribbon with every cut.  A binary factorization is trivial
(`TrivialPair`) when one factor is the unit, both are rows or both are columns.  A canonical list
(`IsCanonicalList`) has no unit factors, atomic factors (only trivial factorizations), and no two
adjacent factors composing trivially; its product is right-nested.  This file builds the basic
algebra of `Rib`, including rows and columns (flat ribbons).  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-- A ribbon up to translation: its weight and its cut set. -/
@[ext] structure Rib where
  /-- The weight (number of cells). -/
  w : ℕ
  /-- The cut set `C_F ⊆ {1, …, w-1}`. -/
  c : Finset ℕ
  deriving DecidableEq

namespace Rib

/-- A genuine ribbon: positive weight and cuts among `{1, …, w-1}`. -/
def Valid (f : Rib) : Prop := 0 < f.w ∧ IsCutSet f.w f.c

/-- The unit ribbon `(1)`. -/
def unit : Rib := ⟨1, ∅⟩

/-- The unit: weight one. -/
def IsUnit (f : Rib) : Prop := f.w = 1

/-- A row: a single part, no cuts. -/
def IsRow (f : Rib) : Prop := f.c = ∅

/-- A column: all parts equal to one, every cut present. -/
def IsColumn (f : Rib) : Prop := f.c = Finset.Ioo 0 f.w

/-- The composition product `f ∘ g` (outer `f`, inner `g`), via `eq:cut-product`. -/
def comp (f g : Rib) : Rib := ⟨f.w * g.w, compCuts f.w f.c g.w g.c⟩

/-- Reversal (rotation through `180°`). -/
def rev (f : Rib) : Rib := ⟨f.w, revCuts f.w f.c⟩

/-- A binary factorization `f ∘ g` is trivial if one factor is the unit, both are rows, or both
are columns. -/
def TrivialPair (f g : Rib) : Prop :=
  f.IsUnit ∨ g.IsUnit ∨ (f.IsRow ∧ g.IsRow) ∨ (f.IsColumn ∧ g.IsColumn)

/-- `s = f ∘ g` is a factorization of ribbons. -/
def IsFactorization (s f g : Rib) : Prop := f.Valid ∧ g.Valid ∧ comp f g = s

/-- A ribbon admits only trivial factorizations. -/
def IsAtomic (s : Rib) : Prop := ∀ f g, IsFactorization s f g → TrivialPair f g

/-- The right-nested product `F₁ ∘ (F₂ ∘ ⋯ ∘ F_r)` of a list of ribbons; the empty product is the
unit. -/
def prod : List Rib → Rib
  | [] => unit
  | f :: L => comp f (prod L)

/-- The factors of a list are ribbons, not units, and admit only trivial factorizations. -/
def IsNA (L : List Rib) : Prop := ∀ f ∈ L, f.Valid ∧ ¬ f.IsUnit ∧ f.IsAtomic

/-- A canonical list of factors: no unit factors, each factor admits only trivial factorizations,
and no two adjacent factors compose trivially. -/
def IsCanonicalList (L : List Rib) : Prop :=
  IsNA L ∧ L.IsChain (fun f g => ¬ TrivialPair f g)

/-! ### Basic algebra -/

lemma Valid.comp {f g : Rib} (hf : f.Valid) (hg : g.Valid) : (comp f g).Valid :=
  ⟨Nat.mul_pos hf.1 hg.1, compCuts_isCutSet hg.1 hf.2 hg.2⟩

lemma Valid.rev {f : Rib} (hf : f.Valid) : (rev f).Valid :=
  ⟨hf.1, revCuts_isCutSet hf.2⟩

lemma valid_unit : unit.Valid := ⟨Nat.one_pos, by simp [IsCutSet, unit]⟩

lemma rev_rev {f : Rib} (hf : f.Valid) : rev (rev f) = f :=
  Rib.ext rfl (revCuts_revCuts hf.2)

lemma rev_w (f : Rib) : (rev f).w = f.w := rfl

lemma comp_w (f g : Rib) : (comp f g).w = f.w * g.w := rfl

lemma comp_assoc (f g h : Rib) : comp (comp f g) h = comp f (comp g h) :=
  Rib.ext (mul_assoc _ _ _) (compCuts_assoc _ _ _ _ _ _)

lemma comp_unit_right (f : Rib) : comp f unit = f :=
  Rib.ext (mul_one _) (by ext x; simp [comp, unit, compCuts])

lemma comp_unit_left (g : Rib) : comp unit g = g :=
  Rib.ext (one_mul _) (by ext x; simp [comp, unit, compCuts])

lemma rev_comp {f g : Rib} (hf : f.Valid) (hg : g.Valid) :
    rev (comp f g) = comp (rev f) (rev g) :=
  Rib.ext rfl (revCuts_compCuts _ _ _ _ hf.2 hg.2)

lemma prod_append (L L' : List Rib) : prod (L ++ L') = comp (prod L) (prod L') := by
  induction L with
  | nil => simp [prod, comp_unit_left]
  | cons f L ih => simp [prod, ih, comp_assoc]

lemma prod_valid {L : List Rib} (h : ∀ f ∈ L, f.Valid) : (prod L).Valid := by
  induction L with
  | nil => exact valid_unit
  | cons f L ih =>
    exact (h f (by simp)).comp (ih fun g hg => h g (List.mem_cons_of_mem _ hg))

lemma valid_w_eq_one {f : Rib} (hf : f.Valid) (h : f.w = 1) : f = unit := by
  refine Rib.ext h ?_
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  have := Finset.mem_Ioo.mp (hf.2 hx)
  omega

lemma two_le_w {f : Rib} (hf : f.Valid) (h : ¬ f.IsUnit) : 2 ≤ f.w := by
  have := hf.1
  unfold IsUnit at h
  omega

lemma mem_comp_outer {f g : Rib} (hg : g.Valid) (y : ℕ) : g.w * y ∈ (comp f g).c ↔ y ∈ f.c :=
  mem_compCuts_of_dvd hg.1 hg.2 y

lemma mem_comp_offgrid {f g : Rib} (hg : g.Valid) {x : ℕ} (hx : ¬ g.w ∣ x)
    (hxm : x < f.w * g.w) : x ∈ (comp f g).c ↔ x % g.w ∈ g.c :=
  mem_compCuts_of_not_dvd hg.1 hg.2 hx hxm

lemma mem_comp_inner {f g : Rib} (hf : f.Valid) (hg : g.Valid) {e : ℕ} (he0 : 0 < e)
    (he : e < g.w) : e ∈ (comp f g).c ↔ e ∈ g.c := by
  have hnd : ¬ g.w ∣ e := fun h => by have := Nat.le_of_dvd he0 h; omega
  have hlt : e < f.w * g.w := lt_of_lt_of_le he (Nat.le_mul_of_pos_left _ hf.1)
  rw [mem_comp_offgrid hg hnd hlt, Nat.mod_eq_of_lt he]

/-- The cuts of the inner factor are the cuts of the product below the inner weight.

**No consumer here:** this is the set form of "read the cuts in `(0, d)` for the inner" in the
proof of `lem:cut-product`; the uniqueness statements are proved through `literal_factor_unique`
instead. -/
lemma inner_cuts_comp {f g : Rib} (hf : f.Valid) (hg : g.Valid) :
    g.c = innerCuts g.w (comp f g).c := by
  ext x
  simp only [innerCuts, Finset.mem_filter]
  constructor
  · intro hx
    have := Finset.mem_Ioo.mp (hg.2 hx)
    exact ⟨(mem_comp_inner hf hg this.1 this.2).mpr hx, this.2⟩
  · rintro ⟨hx, hlt⟩
    have h0 : 0 < x := Finset.mem_Ioo.mp ((Valid.comp hf hg).2 hx) |>.1
    exact (mem_comp_inner hf hg h0 hlt).mp hx

/-- Both factors of a product are determined by the product and the inner weight. -/
theorem comp_cancel {f g f' g' : Rib} (hf : f.Valid) (hg : g.Valid) (hf' : f'.Valid)
    (hg' : g'.Valid) (hw : g.w = g'.w) (h : comp f g = comp f' g') : f = f' ∧ g = g' := by
  have hwf : f.w = f'.w := by
    have := congrArg Rib.w h
    simp only [comp_w, hw] at this
    exact Nat.eq_of_mul_eq_mul_right (hw ▸ hg.1) this
  have hc := congrArg Rib.c h
  simp only [comp] at hc
  obtain ⟨h1, h2⟩ := literal_factor_unique hg.1 hf.1 hf.2 hg.2 (S := compCuts f.w f.c g.w g.c) rfl
  have hc' : compCuts f.w f.c g.w g.c = compCuts f'.w f'.c g'.w g'.c := hc
  rw [← hwf, ← hw] at hc'
  obtain ⟨h1', h2'⟩ := literal_factor_unique hg.1 hf.1 (hwf ▸ hf'.2) (hw ▸ hg'.2)
    (S := compCuts f.w f.c g.w g.c) hc'
  exact ⟨Rib.ext hwf (h2.trans h2'.symm), Rib.ext hw (h1.trans h1'.symm)⟩

/-! ### Rows, columns and flat ribbons -/

/-- The cuts of a row (`b = false`) or a column (`b = true`) of weight `w`. -/
def flatCuts (b : Bool) (w : ℕ) : Finset ℕ := if b then Finset.Ioo 0 w else ∅

/-- A row (`false`) or a column (`true`). -/
def IsFlat (f : Rib) (b : Bool) : Prop := f.c = flatCuts b f.w

lemma isRow_iff {f : Rib} : f.IsRow ↔ f.IsFlat false := by simp [IsRow, IsFlat, flatCuts]

lemma isColumn_iff {f : Rib} : f.IsColumn ↔ f.IsFlat true := by simp [IsColumn, IsFlat, flatCuts]

lemma isFlat_iff {f : Rib} (hf : f.Valid) {b : Bool} :
    f.IsFlat b ↔ ∀ x, 0 < x → x < f.w → (x ∈ f.c ↔ b = true) := by
  constructor
  · intro h x hx0 hx
    rw [h]
    cases b <;> simp [flatCuts, hx0, hx]
  · intro h
    ext x
    by_cases hb : 0 < x ∧ x < f.w
    · rw [h x hb.1 hb.2]
      cases b <;> simp [flatCuts, hb.1, hb.2]
    · have h1 : x ∉ f.c := fun hx => hb (Finset.mem_Ioo.mp (hf.2 hx))
      have h2 : x ∉ flatCuts b f.w := by
        cases b <;> simp [flatCuts]
        omega
      simp [h1, h2]

lemma isFlat_unique {f : Rib} (hw : 2 ≤ f.w) {b b' : Bool} (h : f.IsFlat b) (h' : f.IsFlat b') :
    b = b' := by
  unfold IsFlat at h h'
  cases b <;> cases b' <;> simp only [flatCuts, Bool.false_eq_true, Bool.true_eq_false] at h h' ⊢
  · have : 1 ∈ f.c := by rw [h']; simp; omega
    rw [h] at this; simp at this
  · have : 1 ∈ f.c := by rw [h]; simp; omega
    rw [h'] at this; simp at this

lemma isFlat_rev {f : Rib} {b : Bool} (h : f.IsFlat b) : rev f = f := by
  refine Rib.ext rfl ?_
  change revCuts f.w f.c = f.c
  rw [h]
  cases b
  · simp [flatCuts, revCuts]
  · ext x
    simp only [flatCuts, ite_true, revCuts_mem, Finset.mem_Ioo]
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; omega
    · intro hx; exact ⟨f.w - x, by omega, by omega⟩

lemma isFlat_rev_iff {f : Rib} (hf : f.Valid) {b : Bool} : (rev f).IsFlat b ↔ f.IsFlat b := by
  constructor
  · intro h
    have := isFlat_rev h
    rw [rev_rev hf] at this
    rw [← this] at h
    exact h
  · intro h
    have := isFlat_rev h
    rw [this]; exact h

lemma isFlat_comp {f g : Rib} (hf : f.Valid) (hg : g.Valid) {b : Bool} (h1 : f.IsFlat b)
    (h2 : g.IsFlat b) : (comp f g).IsFlat b := by
  rw [isFlat_iff (hf.comp hg)]
  rw [isFlat_iff hf] at h1
  rw [isFlat_iff hg] at h2
  intro x hx0 hx
  by_cases hd : g.w ∣ x
  · obtain ⟨y, rfl⟩ := hd
    rw [mem_comp_outer hg]
    have hy0 : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hx0)
    have hy : y < f.w := by
      by_contra hcon
      have := Nat.mul_le_mul_left g.w (not_lt.mp hcon)
      rw [comp_w, mul_comm f.w] at hx
      omega
    exact h1 y hy0 hy
  · rw [mem_comp_offgrid hg hd hx]
    refine h2 _ ?_ (Nat.mod_lt _ hg.1)
    exact Nat.pos_of_ne_zero fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)

lemma isFlat_of_comp {f g : Rib} (hf : f.Valid) (hg : g.Valid) {b : Bool}
    (h : (comp f g).IsFlat b) : f.IsFlat b ∧ g.IsFlat b := by
  rw [isFlat_iff (hf.comp hg)] at h
  constructor
  · rw [isFlat_iff hf]
    intro y hy0 hy
    rw [← mem_comp_outer hg y]
    refine h _ (Nat.mul_pos hg.1 hy0) ?_
    rw [comp_w, mul_comm f.w]
    exact Nat.mul_lt_mul_of_pos_left hy hg.1
  · rw [isFlat_iff hg]
    intro e he0 he
    rw [← mem_comp_inner hf hg he0 he]
    exact h e he0 (lt_of_lt_of_le he (Nat.le_mul_of_pos_left _ hf.1))

lemma trivialPair_iff {f g : Rib} (hf1 : ¬ f.IsUnit) (hg1 : ¬ g.IsUnit) :
    TrivialPair f g ↔ ∃ b, f.IsFlat b ∧ g.IsFlat b := by
  unfold TrivialPair
  simp only [hf1, hg1, false_or, isRow_iff, isColumn_iff]
  constructor
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨b, h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h

lemma isAtomic_flat {s : Rib} {b : Bool} (h : s.IsFlat b) : s.IsAtomic := by
  rintro f g ⟨hf, hg, rfl⟩
  obtain ⟨h1, h2⟩ := isFlat_of_comp hf hg h
  unfold TrivialPair
  cases b
  · exact Or.inr (Or.inr (Or.inl ⟨isRow_iff.mpr h1, isRow_iff.mpr h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨isColumn_iff.mpr h1, isColumn_iff.mpr h2⟩))

lemma trivialPair_rev {f g : Rib} (hf : f.Valid) (hg : g.Valid) :
    TrivialPair (rev f) (rev g) ↔ TrivialPair f g := by
  unfold TrivialPair
  simp only [IsUnit, rev_w, isRow_iff, isColumn_iff, isFlat_rev_iff hf, isFlat_rev_iff hg]

lemma isAtomic_rev {s : Rib} (hs : s.Valid) (h : s.IsAtomic) : s.rev.IsAtomic := by
  rintro f g ⟨hf, hg, hfg⟩
  have h1 : comp (rev f) (rev g) = s := by
    rw [← rev_comp hf hg, hfg]; exact rev_rev hs
  exact (trivialPair_rev hf hg).mp (h _ _ ⟨hf.rev, hg.rev, h1⟩)

end Rib

namespace Rib

/-- The row `(m)`. -/
def row (m : ℕ) : Rib := ⟨m, ∅⟩

/-- The statement of `prop:paired-lists` in cut-set form: ribbons of the same weight have equal
inventories iff they have ordered product presentations whose corresponding factors are equal or
reversed; equal inventories also give equal substitution maps. -/
def PairedListsStatement : Prop :=
  ∀ f g : Rib, f.Valid → g.Valid → f.w = g.w →
    ((G f.w f.c = G g.w g.c ↔
      ∃ L L' : List Rib, (∀ x ∈ L, x.Valid) ∧ prod L = f ∧ prod L' = g ∧
        List.Forall₂ (fun a b => b = a ∨ b = rev a) L L') ∧
    (G f.w f.c = G g.w g.c → Psi f.w f.c = Psi g.w g.c))

/-- The ribbon Schur class of `f` up to translation: all cut sets of the same weight with the
same inventory. -/
noncomputable def schurClass (f : Rib) : Finset Rib := by
  classical
  exact ((Finset.Ioo 0 f.w).powerset.filter (fun S => G f.w S = G f.w f.c)).image
    (fun S => ⟨f.w, S⟩)

/-! ### Sanity checks at small weight -/

example : (comp ⟨2, {1}⟩ ⟨3, {1}⟩).c = {1, 3, 4} := by decide

example : (comp ⟨2, ∅⟩ ⟨3, ∅⟩).c = ∅ := by decide

example : (rev ⟨3, {1}⟩).c = {2} := by decide

end Rib

end SkewRibbonAYB
