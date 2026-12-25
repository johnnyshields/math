/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.Counting
import SkewExistenceAyb.Components.Placement

/-!
# The class of a disconnected diagram

`thm:component-classes` with `eq:component-count`, and the counts of
`subsec:component-counts`.  Diagrams are counted up to translation and insertion or deletion of
empty rows and columns, one reduced representative for each class (`compress` produces it).
For a connected class `f` the number `c_f` is `classSize f`, the number of shapes with skew Schur
function `f`; no value of it is assumed.  The exponent form `T = k!/∏ m_C! * 2 ^ R` takes
`c_C = 2 ^ r_C` as a hypothesis.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing
open scoped Nat

variable {D E : Diagram}

/-! ### Reduced representatives -/

/-- The position of `i` in the finite set `s`. -/
def below (s : Finset ℤ) (i : ℤ) : ℤ := #{a ∈ s | a < i}

theorem below_lt_below {s : Finset ℤ} {i j : ℤ} (hi : i ∈ s) (h : i < j) :
    below s i < below s j := by
  refine Int.ofNat_lt.2 (card_lt_card ((ssubset_iff_of_subset fun a ha => ?_).2
    ⟨i, mem_filter.2 ⟨hi, h⟩, by simp⟩))
  simp only [mem_filter] at ha ⊢
  exact ⟨ha.1, ha.2.trans h⟩

theorem below_le_below_iff {s : Finset ℤ} {i j : ℤ} (hi : i ∈ s) (hj : j ∈ s) :
    below s i ≤ below s j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hc
    exact absurd (below_lt_below hj (not_le.1 hc)) (not_lt.2 h)
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact (below_lt_below hi h).le
    · exact le_rfl

theorem image_below (s : Finset ℤ) : s.image (below s) = Ico 0 (s.card : ℤ) := by
  refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
    refine mem_Ico.2 ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (card_lt_card ?_)⟩
    exact (ssubset_iff_of_subset (filter_subset _ _)).2 ⟨i, hi, by simp⟩
  · rw [card_image_of_injOn, Int.card_Ico, sub_zero, Int.toNat_natCast]
    intro i hi j hj h
    exact le_antisymm ((below_le_below_iff hi hj).1 h.le) ((below_le_below_iff hj hi).1 h.ge)

/-- Delete the empty rows and columns and move the diagram to the origin. -/
def compressMap (D : Diagram) (x : ℤ × ℤ) : ℤ × ℤ := (below (rowSet D) x.1, below (colSet D) x.2)

/-- The reduced representative of a diagram. -/
def compress (D : Diagram) : Diagram := D.image (compressMap D)

theorem isReduced_compress (D : Diagram) : IsReduced (compress D) := by
  have e1 : rowSet (compress D) = (rowSet D).image (below (rowSet D)) := by
    simp only [rowSet, compress, image_image]
    rfl
  have e2 : colSet (compress D) = (colSet D).image (below (colSet D)) := by
    simp only [colSet, compress, image_image]
    rfl
  rw [image_below] at e1 e2
  exact isReduced_of_eq e1 e2

theorem isSkew_compress (hD : IsSkew D) : IsSkew (compress D) := by
  intro x hx y hy h1 h2 i hi j hj
  obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
  obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
  rw [mem_Icc] at hi hj
  have rx : x'.1 ∈ rowSet D := mem_image_of_mem _ hx'
  have ry : y'.1 ∈ rowSet D := mem_image_of_mem _ hy'
  have cx : x'.2 ∈ colSet D := mem_image_of_mem _ hx'
  have cy : y'.2 ∈ colSet D := mem_image_of_mem _ hy'
  have lift : ∀ (s : Finset ℤ) (a b k : ℤ), b ∈ s → below s a ≤ k → k ≤ below s b →
      ∃ c ∈ s, below s c = k := by
    intro s a b k hb h3 h4
    have hb' : below s b ∈ Ico 0 (s.card : ℤ) := by
      rw [← image_below]
      exact mem_image_of_mem _ hb
    have : k ∈ s.image (below s) := by
      rw [image_below, mem_Ico]
      have : 0 ≤ below s a := Int.natCast_nonneg _
      rw [mem_Ico] at hb'
      omega
    exact mem_image.1 this
  obtain ⟨r, hr, er⟩ := lift _ _ _ i ry hi.1 hi.2
  obtain ⟨c, hc, ec⟩ := lift _ _ _ j cy hj.1 hj.2
  have hr1 : x'.1 ≤ r := (below_le_below_iff rx hr).1 (er ▸ hi.1)
  have hr2 : r ≤ y'.1 := (below_le_below_iff hr ry).1 (er ▸ hi.2)
  have hc1 : x'.2 ≤ c := (below_le_below_iff cx hc).1 (ec ▸ hj.1)
  have hc2 : c ≤ y'.2 := (below_le_below_iff hc cy).1 (ec ▸ hj.2)
  exact mem_image.2 ⟨(r, c), hD x' hx' y' hy' (hr1.trans hr2) (hc1.trans hc2) r
    (mem_Icc.2 ⟨hr1, hr2⟩) c (mem_Icc.2 ⟨hc1, hc2⟩), Prod.ext er ec⟩

/-- Compression does not change the skew Schur function. -/
theorem cellSchur_compress (hD : IsSkew D) : cellSchur (compress D) = cellSchur D := by
  have rr : ∀ x ∈ D, x.1 ∈ rowSet D := fun x hx => mem_image_of_mem _ hx
  have cc : ∀ x ∈ D, x.2 ∈ colSet D := fun x hx => mem_image_of_mem _ hx
  have inj : Set.InjOn (compressMap D) D := by
    intro x hx y hy h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext
      (le_antisymm ((below_le_below_iff (rr _ hx) (rr _ hy)).1 h1.le)
        ((below_le_below_iff (rr _ hy) (rr _ hx)).1 h1.ge))
      (le_antisymm ((below_le_below_iff (cc _ hx) (cc _ hy)).1 h2.le)
        ((below_le_below_iff (cc _ hy) (cc _ hx)).1 h2.ge))
  let e : D ≃ compress D := Equiv.ofBijective
    (fun x => ⟨compressMap D x.1, mem_image_of_mem _ x.2⟩)
    ⟨fun x y h => Subtype.ext (inj x.2 y.2 (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, h⟩ := mem_image.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext h⟩⟩
  have ss : ∀ T : compress D → ℕ, IsSemistandard D (T ∘ e) ↔ IsSemistandard (compress D) T := by
    intro T
    have key : ∀ x y : D, ((e x).1.1 ≤ (e y).1.1 ↔ x.1.1 ≤ y.1.1) ∧
        ((e x).1.2 ≤ (e y).1.2 ↔ x.1.2 ≤ y.1.2) := fun x y =>
      ⟨below_le_below_iff (rr _ x.2) (rr _ y.2), below_le_below_iff (cc _ x.2) (cc _ y.2)⟩
    have col : ∀ x y : D, ((e x).1.2 = (e y).1.2 ↔ x.1.2 = y.1.2) ∧
        ((e x).1.1 < (e y).1.1 ↔ x.1.1 < y.1.1) := by
      intro x y
      constructor
      · rw [le_antisymm_iff, le_antisymm_iff, (key x y).2, (key y x).2]
      · rw [lt_iff_not_ge, lt_iff_not_ge, (key y x).1]
    constructor
    · intro h a b h1 h2
      obtain ⟨x, rfl⟩ := e.surjective a
      obtain ⟨y, rfl⟩ := e.surjective b
      have := h x y ((key x y).1.1 h1) ((key x y).2.1 h2)
      exact ⟨this.1, fun p q => this.2 ((col x y).1.1 p) ((col x y).2.1 q)⟩
    · intro h x y h1 h2
      have := h (e x) (e y) ((key x y).1.2 h1) ((key x y).2.2 h2)
      exact ⟨this.1, fun p q => this.2 ((col x y).1.2 p) ((col x y).2.2 q)⟩
  refine (cellSchur_eq_iff_kostka (isSkew_compress hD) hD).2 fun m γ => ?_
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.subtypeEquiv (e.arrowCongr (Equiv.refl _)).symm
    fun T => (ss fun x => (T x : ℕ)).symm) fun T => ?_)
  refine forall_congr' fun i => ?_
  have : content T.1 i = content (fun x => T.1 (e x)) i := by
    refine (card_bij (fun x _ => e x) (fun x hx => ?_) (fun a _ b _ h => e.injective h)
      fun b hb => ?_).symm
    · simpa using hx
    · exact ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩
  rw [this]
  rfl

/-! ### Shapes of given function -/

/-- The number `c_C` of connected shapes with skew Schur function `f`. -/
noncomputable def classSize (f : Lambda) : ℕ := (fiberSet IsShape cellSchur f).ncard

/-- The multiset of the skew Schur functions of the components. -/
noncomputable def componentFunctions (D : Diagram) : Multiset Lambda :=
  (edgeComponents D).val.map cellSchur

theorem finite_reduced (n : ℕ) : {C : Diagram | IsReduced C ∧ C.card ≤ n}.Finite := by
  refine ((Ico (0 : ℤ) n ×ˢ Ico (0 : ℤ) n).powerset.finite_toSet).subset fun C hC => ?_
  obtain ⟨hr, hn⟩ := hC
  rw [mem_coe, mem_powerset]
  intro x hx
  have h1 : x.1 ∈ rowSet C := mem_image_of_mem _ hx
  have h2 : x.2 ∈ colSet C := mem_image_of_mem _ hx
  have r : nRows C ≤ n := card_image_le.trans hn
  have c : nCols C ≤ n := card_image_le.trans hn
  rw [hr.1, mem_Ico] at h1
  rw [hr.2, mem_Ico] at h2
  rw [mem_product, mem_Ico, mem_Ico]
  omega

theorem finite_shapes (hE : IsSkew E) :
    (fiberSet IsShape cellSchur (cellSchur E)).Finite :=
  (finite_reduced E.card).subset fun _ h =>
    ⟨h.1.2, (card_eq_of_cellSchur_eq h.1.1.1 hE h.2).le⟩

theorem finite_shapes_of_mem (hD : IsSkew D) :
    ∀ f ∈ componentFunctions D, (fiberSet IsShape cellSchur f).Finite := by
  intro f hf
  obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.1 hf
  exact finite_shapes (isConnectedSkew_component hD hC).1

/-- Every connected skew diagram has a shape with the same function. -/
theorem isShape_compress (hD : IsConnectedSkew D) : IsShape (compress D) := by
  refine ⟨⟨isSkew_compress hD.1, ?_⟩, isReduced_compress D⟩
  have h := cellSchur_eq_iff_components hD.1 (isSkew_compress hD.1)
  have hc := congrArg Multiset.card (h.1 (cellSchur_compress hD.1).symm)
  rw [Multiset.card_map, Multiset.card_map, edgeComponents_eq_singleton hD.2] at hc
  obtain ⟨C, hC⟩ := card_eq_one.1 (show (edgeComponents (compress D)).card = 1 from hc.symm)
  have e : C = compress D := by
    have := biUnion_edgeComponents (D := compress D)
    rwa [hC, singleton_biUnion] at this
  have := isConnectedSkew_component (isSkew_compress hD.1)
    (show C ∈ edgeComponents (compress D) by rw [hC]; exact mem_singleton_self _)
  exact (e ▸ this).2

theorem classSize_pos (hD : IsSkew D) : ∀ f ∈ componentFunctions D, 0 < classSize f := by
  intro f hf
  have hfin := finite_shapes_of_mem hD f hf
  obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.1 hf
  have hc := isConnectedSkew_component hD hC
  exact (Set.ncard_pos hfin).2 ⟨compress C, isShape_compress hc, cellSchur_compress hc.1⟩

/-! ### The count -/

theorem componentFunctions_glueList : ∀ {L : List Diagram}, (∀ C ∈ L, IsShape C) →
    componentFunctions (glueList L) = (L.map cellSchur : Multiset Lambda)
  | [], _ => by simp [componentFunctions, edgeComponents_empty]
  | C :: L, h => by
    have hL : ∀ C' ∈ L, IsShape C' := fun C' hC' => h C' (List.mem_cons_of_mem _ hC')
    have ih := componentFunctions_glueList hL
    have hC := h C List.mem_cons_self
    have hR := (glueList_spec hL).1
    have hadj := glue_not_adj hC.2 hR
    set A := SkewGluing.translate ((nRows (glueList L) : ℤ), 0) C with hA
    set B := SkewGluing.translate (0, (nCols C : ℤ)) (glueList L) with hB
    have hAc : edgeComponents A = {A} :=
      edgeComponents_eq_singleton (isConnectedSkew_translate _ hC.1).2
    have hdis : Disjoint (edgeComponents A) (edgeComponents B) := by
      refine disjoint_left.2 fun K hK hK' => ?_
      obtain ⟨z, hz⟩ := component_nonempty hK
      exact disjoint_left.1 (glue_disjoint hC.2 hR) (component_subset hK hz)
        (component_subset hK' hz)
    have e : componentFunctions (A ∪ B) = componentFunctions A + componentFunctions B := by
      unfold componentFunctions
      rw [edgeComponents_union hadj, ← disjUnion_eq_union _ _ hdis, disjUnion_val,
        Multiset.map_add]
    have eA : componentFunctions A = {cellSchur C} := by
      unfold componentFunctions
      rw [hAc, singleton_val, Multiset.map_singleton, hA, cellSchur_translate]
    have eB : componentFunctions B = componentFunctions (glueList L) := by
      unfold componentFunctions
      rw [hB, edgeComponents_translate,
        image_val_of_injOn (translate_injective' _).injOn, Multiset.map_map]
      exact Multiset.map_congr rfl fun K _ => cellSchur_translate _ _
    rw [glueList_cons, glue, ← hA, ← hB, e, eA, eB, ih, List.map_cons, ← Multiset.cons_coe,
      Multiset.singleton_add]

/-- The diagrams having the skew Schur function of `D`. -/
def mates (D : Diagram) : Set Diagram :=
  {E | IsSkew E ∧ IsReduced E ∧ cellSchur E = cellSchur D}

/-- The mates of `D` are the concatenations of the lists of shapes whose functions are the
component functions of `D`, each from one list. -/
theorem mates_eq_image (hD : IsSkew D) :
    mates D = glueList '' listSet IsShape cellSchur (componentFunctions D) := by
  ext E
  constructor
  · rintro ⟨hE, hr, h⟩
    obtain ⟨L, hL, rfl⟩ := exists_glueList hE hr
    refine ⟨L, ⟨hL, ?_⟩, rfl⟩
    rw [← componentFunctions_glueList hL]
    exact (cellSchur_eq_iff_components hE hD).1 h
  · rintro ⟨L, ⟨hL, h⟩, rfl⟩
    have hs := glueList_spec hL
    refine ⟨hs.2.1, hs.1, (cellSchur_eq_iff_components hs.2.1 hD).2 ?_⟩
    change componentFunctions (glueList L) = componentFunctions D
    rw [componentFunctions_glueList hL, h]

/-- **`eq:component-count`**: the number of diagrams with the skew Schur function of `D` is
`k!/∏ m_f! * ∏ c_f ^ m_f`. -/
theorem ncard_mates (hD : IsSkew D) :
    (mates D).Finite ∧ (mates D).ncard =
      Nat.multinomial (componentFunctions D).toFinset (fun f => (componentFunctions D).count f) *
        ∏ f ∈ (componentFunctions D).toFinset,
          classSize f ^ (componentFunctions D).count f := by
  have hfin := finite_shapes_of_mem hD
  rw [mates_eq_image hD]
  refine ⟨(ncard_listSet_mul _ _ _ hfin).1.image _, ?_⟩
  rw [Set.InjOn.ncard_image fun L hL K hK h => glueList_injective hL.1 hK.1 h,
    ncard_listSet _ _ _ hfin]
  rfl

/-- `eq:component-count` in the exponent form `T = k!/∏ m_f! * 2 ^ R`, `R = ∑ m_f r_f`,
when every connected class has `2 ^ r_f` members. -/
theorem ncard_mates_two_pow (hD : IsSkew D) (r : Lambda → ℕ)
    (hr : ∀ f ∈ componentFunctions D, classSize f = 2 ^ r f) :
    (mates D).ncard =
      Nat.multinomial (componentFunctions D).toFinset (fun f => (componentFunctions D).count f) *
        2 ^ ∑ f ∈ (componentFunctions D).toFinset, (componentFunctions D).count f * r f := by
  rw [(ncard_mates hD).2, ← prod_pow_eq_pow_sum]
  congr 1
  refine prod_congr rfl fun f hf => ?_
  rw [hr f (Multiset.mem_toFinset.1 hf), ← pow_mul, mul_comm]

/-- The multiset count of `subsec:component-counts`: forgetting the order of the components,
`U = ∏ (c_f + m_f - 1 choose m_f)`. -/
theorem ncard_shape_multisets (hD : IsSkew D) :
    (msetSet IsShape cellSchur (componentFunctions D)).ncard =
      ∏ f ∈ (componentFunctions D).toFinset,
        (classSize f).multichoose ((componentFunctions D).count f) :=
  ncard_msetSet _ _ _ (finite_shapes_of_mem hD)

/-- `subsec:component-counts`: for a nonempty diagram with classes of sizes `2 ^ r_f`, the number
of mates is a power of two exactly for one type, or two types one of which occurs once, the number
of components being a power of two. -/
theorem ncard_mates_eq_two_pow_iff (hD : IsSkew D) (hne : D.Nonempty) (r : Lambda → ℕ)
    (hr : ∀ f ∈ componentFunctions D, classSize f = 2 ^ r f) :
    (∃ a, (mates D).ncard = 2 ^ a) ↔
      (componentFunctions D).toFinset.card = 1 ∨
        ((componentFunctions D).toFinset.card = 2 ∧
          (∃ f ∈ (componentFunctions D).toFinset, (componentFunctions D).count f = 1) ∧
          ∃ b, (componentFunctions D).card = 2 ^ b) := by
  have hpos : ∀ f ∈ (componentFunctions D).toFinset, 0 < (componentFunctions D).count f :=
    fun f hf => Multiset.count_pos.2 (Multiset.mem_toFinset.1 hf)
  have ht : (componentFunctions D).toFinset.Nonempty := by
    classical
    obtain ⟨x, hx⟩ := hne
    refine ⟨cellSchur (D.filter fun y => DiagReach D x y), Multiset.mem_toFinset.2 ?_⟩
    exact Multiset.mem_map_of_mem _ (mem_edgeComponents.2 ⟨x, hx, rfl⟩)
  have key := multinomial_two_pow_iff hpos ht
  rw [Multiset.toFinset_sum_count_eq] at key
  rw [← key, ncard_mates_two_pow hD r hr]
  constructor
  · rintro ⟨a, ha⟩
    exact two_pow_of_dvd (ha ▸ dvd_mul_right _ _)
  · rintro ⟨a, ha⟩
    exact ⟨_, by rw [ha, ← pow_add]⟩

/-- `subsec:component-counts`: the multiset count is a power of two exactly when each type has a
singleton class, occurs once, or has a two-member class and multiplicity `2 ^ b - 1`. -/
theorem ncard_shape_multisets_eq_two_pow_iff (hD : IsSkew D) (r : Lambda → ℕ)
    (hr : ∀ f ∈ componentFunctions D, classSize f = 2 ^ r f) :
    (∃ a, (msetSet IsShape cellSchur (componentFunctions D)).ncard = 2 ^ a) ↔
      ∀ f ∈ componentFunctions D, classSize f = 1 ∨ (componentFunctions D).count f = 1 ∨
        (classSize f = 2 ∧ ∃ b, (componentFunctions D).count f + 1 = 2 ^ b) := by
  rw [ncard_shape_multisets hD]
  have each : ∀ f ∈ componentFunctions D,
      (∃ a, (classSize f).multichoose ((componentFunctions D).count f) = 2 ^ a) ↔
        (classSize f = 1 ∨ (componentFunctions D).count f = 1 ∨
          (classSize f = 2 ∧ ∃ b, (componentFunctions D).count f + 1 = 2 ^ b)) := by
    intro f hf
    rw [hr f hf]
    exact multichoose_two_pow_iff (Multiset.count_pos.2 hf)
  constructor
  · rintro ⟨a, ha⟩ f hf
    refine (each f hf).1 (two_pow_of_dvd (a := a) (dvd_trans ?_ (dvd_of_eq ha)))
    exact dvd_prod_of_mem (fun f => (classSize f).multichoose ((componentFunctions D).count f))
      (Multiset.mem_toFinset.2 hf)
  · intro h
    have : ∀ f ∈ (componentFunctions D).toFinset,
        ∃ a, (classSize f).multichoose ((componentFunctions D).count f) = 2 ^ a :=
      fun f hf => (each f (Multiset.mem_toFinset.1 hf)).2 (h f (Multiset.mem_toFinset.1 hf))
    choose a ha using this
    refine ⟨∑ f ∈ (componentFunctions D).toFinset.attach, a f.1 f.2, ?_⟩
    rw [← prod_pow_eq_pow_sum, ← prod_attach]
    exact prod_congr rfl fun f _ => ha f.1 f.2

end SkewExistenceAyb.Components
