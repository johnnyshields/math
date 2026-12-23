/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Orientation

/-!
# Orbit choices and pinned selections

Defines the choice of a triple for each nonconstant orbit (`eq:choice`) and of at
most one entry for each displacement with a nonzero selector (`thm:pinned-test`).
-/

namespace SkewRibbonTensor

open SkewRibbonCoarsenings SkewRibbonAYB SkewRibbonClock Finset MvPolynomial

/-! ### Orbit choices and pinned selection -/

/-- An orbit choice for `(d, m, F, γ)`: a finite set of prescribed triples `(u, v, r)` at
neutral nonconstant residues `0 < r < d` covering every nonconstant orbit `{r₀, d - r₀}`
(`subsec:results`, `eq:choice`). -/
structure OrbitChoice (d m : ℕ) (F : Finset ℕ) (γ : ZMod d → ℤ) where
  /-- The finite set of chosen triples `(u, v, r)`. -/
  triples : Finset (ℕ × ℕ × ℕ)
  /-- Every chosen triple satisfies `eq:choice` at a neutral nonconstant residue `0 < r < d`. -/
  valid : ∀ t ∈ triples,
    0 < t.2.2 ∧ t.2.2 < d ∧ γ (t.2.2 : ZMod d) = 0 ∧ ¬ IsColConst d m F t.2.2 ∧
      IsTripleChoice d γ t.1 t.2.1 t.2.2
  /-- Every nonconstant column `0 < r₀ < d` has its orbit represented in `triples`. -/
  covers : ∀ r₀, 0 < r₀ → r₀ < d → ¬ IsColConst d m F r₀ →
    ∃ t ∈ triples, t.2.2 = r₀ ∨ t.2.2 = d - r₀

/-- Every profile admits an orbit choice (`prop:profile`, `eq:choice`). -/
theorem nonempty_orbitChoice {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) : Nonempty (OrbitChoice d m F γ) := by
  classical
  have hneutral : ∀ r₀, 0 < r₀ → r₀ < d → ¬ IsColConst d m F r₀ → γ (r₀ : ZMod d) = 0 := by
    intro r₀ hr₀0 hr₀d hnc
    rcases hprof.γ_vals (r₀ : ZMod d) with hneg | hzero | hpos
    · exfalso; apply hnc; intro j₁ hj₁ j₂ hj₂
      rw [(hprof.active_colBit hr₀0 hr₀d hj₁).2 hneg,
        (hprof.active_colBit hr₀0 hr₀d hj₂).2 hneg]
    · exact hzero
    · exfalso; apply hnc; intro j₁ hj₁ j₂ hj₂
      rw [(hprof.active_colBit hr₀0 hr₀d hj₁).1 hpos,
        (hprof.active_colBit hr₀0 hr₀d hj₂).1 hpos]
  have hnonconst_rev : ∀ r₀, 0 < r₀ → r₀ < d → γ (r₀ : ZMod d) = 0 →
      ¬ IsColConst d m F r₀ → ¬ IsColConst d m F (d - r₀) := by
    intro r₀ hr₀0 hr₀d hγr₀ hnc hconst_rev
    apply hnc
    intro j₁ hj₁ j₂ hj₂
    have hr1 := hprof.colBit_rev hr₀0 hr₀d hj₁
    have hr2 := hprof.colBit_rev hr₀0 hr₀d hj₂
    rw [hγr₀, sub_eq_zero] at hr1 hr2
    rw [hr1, hr2]
    exact hconst_rev (m - 1 - j₁) (by omega) (m - 1 - j₂) (by omega)
  have hex : ∀ r₀ ∈ (Finset.Ioo 0 d).filter (fun r => ¬ IsColConst d m F r),
      ∃ t : ℕ × ℕ × ℕ,
        0 < t.2.2 ∧ t.2.2 < d ∧ γ (t.2.2 : ZMod d) = 0 ∧ ¬ IsColConst d m F t.2.2 ∧
          IsTripleChoice d γ t.1 t.2.1 t.2.2 ∧ (t.2.2 = r₀ ∨ t.2.2 = d - r₀) := by
    intro r₀ hr₀
    obtain ⟨hr₀Ioo, hnc⟩ := Finset.mem_filter.mp hr₀
    obtain ⟨hr₀0, hr₀d⟩ := Finset.mem_Ioo.mp hr₀Ioo
    have hγr₀ := hneutral r₀ hr₀0 hr₀d hnc
    obtain ⟨r', u, v, hr'or, htriple⟩ := exists_triple_choice hprof hr₀0 hr₀d hγr₀
    have hr'0 : 0 < r' := by
      have := htriple.1; have := htriple.2.1; have := htriple.2.2.1; omega
    have hr'd : r' < d := htriple.2.2.2.1
    have hγr' : γ (r' : ZMod d) = 0 := by
      rcases hr'or with rfl | rfl
      · exact hγr₀
      · rw [← neg_natCast_eq hr₀d.le, hprof.γ_odd, hγr₀, neg_zero]
    have hnc' : ¬ IsColConst d m F r' := by
      rcases hr'or with rfl | rfl
      · exact hnc
      · exact hnonconst_rev r₀ hr₀0 hr₀d hγr₀ hnc
    exact ⟨(u, v, r'), hr'0, hr'd, hγr', hnc', htriple, hr'or⟩
  let S := (Finset.Ioo 0 d).filter (fun r => ¬ IsColConst d m F r)
  let triples : Finset (ℕ × ℕ × ℕ) :=
    S.attach.image fun x => Classical.choose (hex x.1 x.2)
  refine ⟨⟨triples, ?_, ?_⟩⟩
  · intro t ht
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ht
    have hspec := Classical.choose_spec (hex x.1 x.2)
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1⟩
  · intro r₀ hr₀0 hr₀d hnc
    have hx : r₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hr₀0, hr₀d⟩, hnc⟩
    have hspec := Classical.choose_spec (hex r₀ hx)
    refine ⟨Classical.choose (hex r₀ hx), ?_, hspec.2.2.2.2.2⟩
    exact Finset.mem_image.mpr ⟨⟨r₀, hx⟩, Finset.mem_attach _ _, rfl⟩

private def orbitKey (d r : ℕ) : ℕ := min r (d - r)

private lemma orbitKey_eq_iff {d a b : ℕ} (ha : a ≤ d) (hb : b ≤ d) :
    orbitKey d a = orbitKey d b ↔ a = b ∨ a = d - b := by
  simp only [orbitKey, min_def]
  split_ifs <;> omega

/-- The represented orbits, keyed by the smaller of a residue and its reflection. -/
def OrbitChoice.orbitKeys {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    (oc : OrbitChoice d m F γ) : Finset ℕ :=
  oc.triples.image (fun t => orbitKey d t.2.2)

/-- Each represented orbit has exactly one prescribed triple. -/
def OrbitChoice.IsExact {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    (oc : OrbitChoice d m F γ) : Prop :=
  Set.InjOn (fun t => orbitKey d t.2.2) (oc.triples : Set (ℕ × ℕ × ℕ))

theorem OrbitChoice.IsExact.card_eq {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    {oc : OrbitChoice d m F γ} (h : oc.IsExact) : oc.triples.card = oc.orbitKeys.card :=
  (Finset.card_image_iff.mpr h).symm

private noncomputable def orbitIndex {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    (oc : OrbitChoice d m F γ) : Fin oc.orbitKeys.card ≃ ↥oc.orbitKeys :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe oc.orbitKeys)).symm

private theorem exists_triple_of_orbitKey {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    (oc : OrbitChoice d m F γ) (key : ↥oc.orbitKeys) :
    ∃ t ∈ oc.triples, orbitKey d t.2.2 = key.val :=
  Finset.mem_image.mp key.property

/-- Pick a prescribed triple for each represented orbit, indexed without repetition. -/
noncomputable def orbitTriple {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    (oc : OrbitChoice d m F γ) (i : Fin oc.orbitKeys.card) : ℕ × ℕ × ℕ :=
  Classical.choose (exists_triple_of_orbitKey oc (orbitIndex oc i))

theorem orbitTriple_spec {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    (oc : OrbitChoice d m F γ) (i : Fin oc.orbitKeys.card) :
    orbitTriple oc i ∈ oc.triples ∧ (orbitTriple oc i).2.2 < d ∧
      γ ((orbitTriple oc i).2.2 : ZMod d) = 0 ∧
      IsTripleChoice d γ (orbitTriple oc i).1 (orbitTriple oc i).2.1 (orbitTriple oc i).2.2 := by
  have ht := (Classical.choose_spec (exists_triple_of_orbitKey oc (orbitIndex oc i))).1
  obtain ⟨_, hd, hγ, _, hc⟩ := oc.valid _ ht
  exact ⟨ht, hd, hγ, hc⟩

private theorem orbitTriple_key {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    (oc : OrbitChoice d m F γ) (i : Fin oc.orbitKeys.card) :
    orbitKey d (orbitTriple oc i).2.2 = (orbitIndex oc i).val :=
  (Classical.choose_spec (exists_triple_of_orbitKey oc (orbitIndex oc i))).2

theorem orbitTriple_covers {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    (oc : OrbitChoice d m F γ) (r : ℕ) (hr0 : 0 < r) (hrd : r < d)
    (hnc : ¬ IsColConst d m F r) :
    ∃ i, (orbitTriple oc i).2.2 = r ∨ (orbitTriple oc i).2.2 = d - r := by
  obtain ⟨t, ht, ht_orbit⟩ := oc.covers r hr0 hrd hnc
  have htlt := (oc.valid t ht).2.1
  have hkey := (orbitKey_eq_iff htlt.le hrd.le).mpr ht_orbit
  let key : ↥oc.orbitKeys := ⟨orbitKey d r, Finset.mem_image.mpr ⟨t, ht, hkey⟩⟩
  let i := (orbitIndex oc).symm key
  have hi := orbitTriple_key oc i
  rw [show orbitIndex oc i = key from (orbitIndex oc).apply_symm_apply key] at hi
  exact ⟨i, (orbitKey_eq_iff (orbitTriple_spec oc i).2.1.le hrd.le).mp hi⟩

/-- Every profile admits a choice with one triple per nonconstant orbit. -/
theorem exists_exact_orbitChoice {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) : ∃ oc : OrbitChoice d m F γ, oc.IsExact := by
  obtain ⟨oc⟩ := nonempty_orbitChoice hprof
  let exactChoice : OrbitChoice d m F γ :=
    { triples := Finset.univ.image (orbitTriple oc)
      valid := by
        intro t ht
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        exact oc.valid _ (orbitTriple_spec oc i).1
      covers := by
        intro r hr0 hrd hnc
        obtain ⟨i, hi⟩ := orbitTriple_covers oc r hr0 hrd hnc
        exact ⟨orbitTriple oc i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩ }
  refine ⟨exactChoice, ?_⟩
  intro a ha b hb hab
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
  dsimp only at hab
  rw [orbitTriple_key, orbitTriple_key] at hab
  exact congrArg (orbitTriple oc) ((orbitIndex oc).injective (Subtype.ext hab))

/-- A selected entry `(k, u, v, r, j)` for `thm:pinned-test`. -/
@[ext] structure SelectedEntry where
  /-- The displacement `k` (`1 ≤ k ≤ m - 2`). -/
  k : ℕ
  /-- The pin `u`. -/
  u : ℕ
  /-- The auxiliary off-grid length `v`. -/
  v : ℕ
  /-- The target residue `r`. -/
  r : ℕ
  /-- The column start `j` (`j < m - k`). -/
  j : ℕ
  deriving DecidableEq

/-- A selection of at most one entry `(u, v, r, j)` for each displacement `1 ≤ k ≤ m - 2`
having a nonzero selector (`thm:pinned-test`). -/
structure PinnedSelection (d m : ℕ) (F : Finset ℕ) (γ : ZMod d → ℤ)
    (oc : OrbitChoice d m F γ) where
  /-- The selected `(u, v, r, j)` at displacement `k`, if any. -/
  select : ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  /-- Any selected entry comes from a chosen triple and start with nonzero selector. -/
  mem_spec : ∀ k u v r j, select k = some (u, v, r, j) →
    1 ≤ k ∧ k ≤ m - 2 ∧ (u, v, r) ∈ oc.triples ∧ j < m - k ∧
      selector d γ F u r k j ≠ 0
  /-- Whenever some chosen triple and start at `1 ≤ k ≤ m - 2` has nonzero selector,
  one entry is selected at `k`. -/
  complete : ∀ k, 1 ≤ k → k ≤ m - 2 →
    (∃ u v r j, (u, v, r) ∈ oc.triples ∧ j < m - k ∧ selector d γ F u r k j ≠ 0) →
    (select k).isSome

/-- The finite set of all selected entries `(k, u, v, r, j)` in a `PinnedSelection`. -/
def PinnedSelection.entries {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    {oc : OrbitChoice d m F γ} (sel : PinnedSelection d m F γ oc) : Finset SelectedEntry :=
  (Finset.Icc 1 (m - 2)).biUnion fun k =>
    match sel.select k with
    | none => ∅
    | some (u, v, r, j) => {⟨k, u, v, r, j⟩}

/-- At most `m - 2` entries in total are selected (`thm:pinned-test`). -/
theorem PinnedSelection.card_le {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    {oc : OrbitChoice d m F γ} (sel : PinnedSelection d m F γ oc) :
    sel.entries.card ≤ m - 2 := by
  let f (k : ℕ) : Finset SelectedEntry := match sel.select k with
    | none => ∅
    | some (u, v, r, j) => {⟨k, u, v, r, j⟩}
  let I := Finset.Icc 1 (m - 2)
  have hcard (k : ℕ) : (f k).card ≤ 1 := by
    dsimp [f]
    cases sel.select k <;> simp
  change (I.biUnion f).card ≤ m - 2
  calc
    (I.biUnion f).card ≤ ∑ k ∈ I, (f k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ I, 1 := Finset.sum_le_sum fun k _ => hcard k
    _ = m - 2 := by simp [I]

/-- Membership characterization for `PinnedSelection.entries`. -/
theorem PinnedSelection.mem_entries_iff {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    {oc : OrbitChoice d m F γ} (sel : PinnedSelection d m F γ oc) (e : SelectedEntry) :
    e ∈ sel.entries ↔ sel.select e.k = some (e.u, e.v, e.r, e.j) := by
  unfold PinnedSelection.entries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨k, _, he⟩
    cases hsel : sel.select k with
    | none =>
      rw [hsel] at he
      exact absurd he (Finset.notMem_empty _)
    | some p =>
      rcases p with ⟨u, v, r, j⟩
      rw [hsel] at he
      rw [Finset.mem_singleton] at he
      subst he
      exact hsel
  · intro hsel
    obtain ⟨hk1, hkm, _⟩ := sel.mem_spec e.k e.u e.v e.r e.j hsel
    refine ⟨e.k, Finset.mem_Icc.mpr ⟨hk1, hkm⟩, ?_⟩
    rw [hsel]
    exact Finset.mem_singleton_self _

/-- Canonical existence of a `PinnedSelection` for any `OrbitChoice`. -/
noncomputable def defaultPinnedSelection {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    (oc : OrbitChoice d m F γ) : PinnedSelection d m F γ oc where
  select k :=
    letI := Classical.dec
    if hk : 1 ≤ k ∧ k ≤ m - 2 then
      if h : ∃ p ∈ oc.triples ×ˢ Finset.range (m - k),
          selector d γ F p.1.1 p.1.2.2 k p.2 ≠ 0 then
        let p := Classical.choose h
        some (p.1.1, p.1.2.1, p.1.2.2, p.2)
      else none
    else none
  mem_spec := by
    intro k u v r j hsel
    dsimp only at hsel
    by_cases hk : 1 ≤ k ∧ k ≤ m - 2
    · rw [dite_eq_left hk] at hsel
      by_cases hex : ∃ p ∈ oc.triples ×ˢ Finset.range (m - k),
          selector d γ F p.1.1 p.1.2.2 k p.2 ≠ 0
      · rw [dite_eq_left hex] at hsel
        have hspec := Classical.choose_spec hex
        set p := Classical.choose hex
        have hmem := Finset.mem_product.mp hspec.1
        have hp_eq := Option.some.inj hsel
        simp only [Prod.mk.injEq] at hp_eq
        obtain ⟨hu, hv, hr, hj⟩ := hp_eq
        rw [← hu, ← hv, ← hr, ← hj]
        exact ⟨hk.1, hk.2, hmem.1, Finset.mem_range.mp hmem.2, hspec.2⟩
      · rw [dite_eq_right hex] at hsel
        cases hsel
    · rw [dite_eq_right hk] at hsel
      cases hsel
  complete := by
    intro k hk1 hkm ⟨u, v, r, j, hmem, hj, hsel⟩
    dsimp only
    rw [dite_eq_left ⟨hk1, hkm⟩]
    have hex : ∃ p ∈ oc.triples ×ˢ Finset.range (m - k),
        selector d γ F p.1.1 p.1.2.2 k p.2 ≠ 0 :=
      ⟨((u, v, r), j), Finset.mem_product.mpr ⟨hmem, Finset.mem_range.mpr hj⟩, hsel⟩
    rw [dite_eq_left hex]
    rfl

end SkewRibbonTensor
