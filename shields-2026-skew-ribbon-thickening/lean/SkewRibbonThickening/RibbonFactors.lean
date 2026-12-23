/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.FactorArithmetic
import SkewRibbonCoarsenings.Assembly
import SkewRibbonCoarsenings.RibbonExpansion
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Chain

/-! # Reduced ribbon factorizations

The BTV reduced factorization, independent orientations, and the rightmost nonselfreflecting
suffix split of `eq:aligned-list`.
-/

namespace SkewRibbonThickening

open SkewRibbonCoarsenings

/-- A factor list consists of atoms, with no adjacent trivial product. -/
def Reduced (l : List (List ℕ)) : Prop :=
  (∀ a ∈ l, Atom a) ∧ l.IsChain (fun a b => ¬Trivial a b)

private abbrev Valid (l : List (List ℕ)) : Prop := ∀ a ∈ l, IsParts a ∧ a ≠ []

lemma Atom.ne_nil {a : List ℕ} (ha : Atom a) : a ≠ [] := by
  have h := ha.weight
  rintro rfl
  simp at h

private lemma Reduced.valid {l : List (List ℕ)} (h : Reduced l) : Valid l :=
  fun a ha => ⟨(h.1 a ha).parts,(h.1 a ha).ne_nil⟩

lemma Reduced.product_parts {l : List (List ℕ)} (h : Reduced l) : IsParts (compProd l) :=
  (isParts_compProd _ h.valid).1

lemma Reduced.product_ne_nil {l : List (List ℕ)} (h : Reduced l) : compProd l ≠ [] :=
  (isParts_compProd _ h.valid).2

private lemma Reduced.product_pos {l : List (List ℕ)} (h : Reduced l) : 0 < (compProd l).sum :=
  sum_pos_of_ne_nil h.product_parts h.product_ne_nil

lemma Reduced.left {l r : List (List ℕ)} (h : Reduced (l ++ r)) : Reduced l :=
  ⟨fun a ha => h.1 a (List.mem_append_left _ ha), h.2.left_of_append⟩

lemma Reduced.right {l r : List (List ℕ)} (h : Reduced (l ++ r)) : Reduced r :=
  ⟨fun a ha => h.1 a (List.mem_append_right _ ha), h.2.right_of_append⟩

lemma reduced_nil : Reduced [] := ⟨by simp, List.isChain_nil⟩

lemma reduced_single {a : List ℕ} (h : Atom a) : Reduced [a] :=
  ⟨by simpa using h, List.isChain_singleton a⟩

private lemma atom_not_one {a : List ℕ} (h : Atom a) : a ≠ [1] := by
  have hw := h.weight
  rintro rfl
  simp at hw

private lemma trivial_atoms {a b : List ℕ} (ha : Atom a) (hb : Atom b) :
    Trivial a b ↔ ∃ c, Pure c a ∧ Pure c b := by
  simp only [Trivial, atom_not_one ha, atom_not_one hb, false_or]

private lemma product_append (l r : List (List ℕ)) (hl : Valid l) (hr : Valid r) :
    compProd (l ++ r) = compose (compProd l) (compProd r) := by
  induction l with
  | nil => exact (compose_one_left_local _).symm
  | cons a l ih =>
    have ha := (hl a (by simp)).1
    have htail : Valid l := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    change compose a (compProd (l ++ r)) = compose (compose a (compProd l)) (compProd r)
    rw [ih htail, compose_assoc ha (isParts_compProd _ htail).1 (isParts_compProd _ hr).1]

/-- Consecutive reduced subproducts associate without changing the displayed factors. -/
lemma Reduced.product_append {l r : List (List ℕ)} (hl : Reduced l) (hr : Reduced r) :
    compProd (l ++ r) = compose (compProd l) (compProd r) :=
  SkewRibbonThickening.product_append l r hl.valid hr.valid

lemma Reduced.product_weight {l : List (List ℕ)} (h : Reduced l) (hne : l ≠ []) :
    1 < (compProd l).sum := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons a l =>
    have ha := (h.1 a (by simp)).weight
    have hl : 0 < (compProd l).sum := sum_pos_of_ne_nil
      (isParts_compProd l (fun b hb => h.valid b (List.mem_cons_of_mem _ hb))).1
      (isParts_compProd l (fun b hb => h.valid b (List.mem_cons_of_mem _ hb))).2
    change 1 < (compose a (compProd l)).sum
    rw [sum_compose]
    exact ha.trans_le (Nat.le_mul_of_pos_right _ hl)

private theorem reduced_pureGrid_terminal (l : List (List ℕ)) (b : List ℕ) {c : Bool} {p : ℕ}
    (h : Reduced (l ++ [b])) (hp : 1 < p) (hg : PureGrid c p (compProd (l ++ [b]))) :
    Pure c b ∧ p ∣ b.sum := by
  induction l using List.reverseRecOn generalizing b p with
  | nil =>
    have hb := h.1 b (by simp)
    have hgb : PureGrid c p b := by simpa [compProd_singleton hb.parts] using hg
    exact ⟨hb.pure_of_grid hp hgb,hgb.1⟩
  | append_singleton l a ih =>
    have hpre : Reduced (l ++ [a]) := h.left
    have hb := h.1 b (by simp)
    have ha := hpre.1 a (by simp)
    have hn : (l ++ [a,b]).IsChain (fun u v => ¬Trivial u v) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h.2
    have hn' : ¬Trivial a b := List.isChain_pair.mp hn.right_of_append
    rw [compProd_append_singleton hb.parts _ hpre.valid] at hg
    have hcases := grid_compose_cases hpre.product_parts hb.parts hpre.product_ne_nil hb.ne_nil hg
    by_cases hdiv : p ∣ b.sum
    · exact ⟨hcases.elim (hb.pure_of_grid hp) id,hdiv⟩
    · obtain hgb | hpb := hcases
      · exact (hdiv hgb.1).elim
      · have hk := one_lt_div_gcd_of_not_dvd (by omega : 0 < p) (by have := hb.weight; omega) hdiv
        have houter := grid_compose_outer hpre.product_parts hb.parts hb.ne_nil hg
        have hpa := (ih a hpre hk houter).1
        exact (hn' ((trivial_atoms ha hb).2 ⟨c,hpa,hpb⟩)).elim

private lemma pure_of_proper_nested_atom {a b d e : List ℕ} (ha : IsParts a) (hb : Atom b)
    (hd : IsParts d) (he : Atom e) (ha0 : a ≠ []) (hd0 : d ≠ [])
    (hprod : compose a b = compose d e) (hbe : b.sum ∣ e.sum) (hlt : b.sum < e.sum) :
    ∃ c, Pure c b ∧ Pure c e := by
  obtain ⟨f,hf,heq⟩ := nested_inner ha hb.parts hd he.parts ha0 hd0 hprod hbe
    (lt_trans (by decide) hb.weight)
  have ht := he.trivial f b hf hb.parts heq
  rcases ht with rfl | hon | ⟨c,hf',hb'⟩
  · rw [compose_one_left_local] at heq
    rw [heq] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact (atom_not_one hb hon).elim
  · have hpos : 0 < f.sum * b.sum := by rw [← sum_compose, ← heq]; exact lt_trans (by decide) he.weight
    have hf0 : f ≠ [] := by rintro rfl; simp at hpos
    exact ⟨c,hb',by rw [heq]; exact (pure_compose_iff hf hb.parts hf0 hb.ne_nil c).2 ⟨hf',hb'⟩⟩

/-- In reduced products with the same word, the terminal weights coincide. -/
lemma reduced_terminal_weight {l r : List (List ℕ)} {a b : List ℕ}
    (hl : Reduced (l ++ [a])) (hr : Reduced (r ++ [b]))
    (h : compProd (l ++ [a]) = compProd (r ++ [b])) : a.sum = b.sum := by
  have ha := hl.1 a (by simp)
  have hb := hr.1 b (by simp)
  have hl' : Reduced l := hl.left
  have hr' : Reduced r := hr.left
  have he := h
  rw [compProd_append_singleton ha.parts _ hl'.valid,
    compProd_append_singleton hb.parts _ hr'.valid] at he
  have hpure : (∃ c, Pure c a ∧ Pure c b) → a.sum = b.sum := by
    rintro ⟨c,hpa,hpb⟩
    have hga := grid_of_pure_inner hl'.product_parts ha.parts ha.ne_nil hpa
    have hgb := grid_of_pure_inner hr'.product_parts hb.parts hb.ne_nil hpb
    rw [← compProd_append_singleton ha.parts _ hl'.valid, h] at hga
    rw [← compProd_append_singleton hb.parts _ hr'.valid, ← h] at hgb
    exact Nat.dvd_antisymm (reduced_pureGrid_terminal r b hr ha.weight hga).2
      (reduced_pureGrid_terminal l a hl hb.weight hgb).2
  by_cases hab : a.sum = b.sum
  · exact hab
  by_cases hdiv : a.sum ∣ b.sum
  · have hlt : a.sum < b.sum := lt_of_le_of_ne (Nat.le_of_dvd (by have := hb.weight; omega) hdiv) hab
    exact hpure (pure_of_proper_nested_atom hl'.product_parts ha hr'.product_parts hb
      hl'.product_ne_nil hr'.product_ne_nil he hdiv hlt)
  by_cases hdiv' : b.sum ∣ a.sum
  · have hlt : b.sum < a.sum :=
      lt_of_le_of_ne (Nat.le_of_dvd (by have := ha.weight; omega) hdiv') (Ne.symm hab)
    obtain ⟨c,hpb,hpa⟩ := pure_of_proper_nested_atom hr'.product_parts hb hl'.product_parts ha
      hr'.product_ne_nil hl'.product_ne_nil he.symm hdiv' hlt
    exact hpure ⟨c,hpa,hpb⟩
  exact hpure (crossing_atoms_pure hl'.product_parts ha hr'.product_parts hb
    hl'.product_ne_nil he hdiv hdiv')

/-- BTV uniqueness, with the identity represented by the empty factor list. -/
theorem reduced_unique {l r : List (List ℕ)} (hl : Reduced l) (hr : Reduced r)
    (h : compProd l = compProd r) : l = r := by
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    by_contra! hne
    have hh := hr.product_weight (Ne.symm hne)
    rw [← h] at hh
    norm_num [compProd] at hh
  | append_singleton l a ih =>
    rcases List.eq_nil_or_concat' r with rfl | ⟨r,b,rfl⟩
    · have hh := hl.product_weight (by simp)
      rw [h] at hh
      norm_num [compProd] at hh
    · have ha := hl.1 a (by simp)
      have hb := hr.1 b (by simp)
      have hw := reduced_terminal_weight hl hr h
      have hl' : Reduced l := hl.left
      have hr' : Reduced r := hr.left
      rw [compProd_append_singleton ha.parts _ hl'.valid,
        compProd_append_singleton hb.parts _ hr'.valid] at h
      obtain ⟨hp,hab⟩ := literal_factor_parts_unique hl'.product_parts ha.parts hr'.product_parts
        hb.parts hl'.product_ne_nil ha.ne_nil hw h
      rw [ih hl' hr' hp,hab]

open Classical in
private noncomputable def prependAtom (a : List ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [a]
  | b :: r => if Trivial a b then compose a b :: r else a :: b :: r

private lemma prepend_reduced {a : List ℕ} {l : List (List ℕ)} (ha : Atom a) (hl : Reduced l) :
    Reduced (prependAtom a l) := by
  classical
  cases l with
  | nil => exact reduced_single ha
  | cons b l =>
    have hb := hl.1 b (by simp)
    have htail : ∀ d ∈ l, Atom d := fun d hd => hl.1 d (List.mem_cons_of_mem _ hd)
    by_cases ht : Trivial a b
    · obtain ⟨c,hca,hcb⟩ := (trivial_atoms ha hb).mp ht
      have hw : 1 < (compose a b).sum := by
        rw [sum_compose]
        exact ha.weight.trans_le (Nat.le_mul_of_pos_right _ (lt_trans (by decide) hb.weight))
      have hcp := atom_of_pure (isParts_compose hb.parts) hw
        ((pure_compose_iff ha.parts hb.parts ha.ne_nil hb.ne_nil c).mpr ⟨hca,hcb⟩)
      rw [prependAtom,ite_eq_left ht]
      refine ⟨?_, hl.2.imp_head ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hm
        · exact hcp
        · exact htail _ hm
      · intro d hbd hcd
        rcases hcd with he | he | ⟨e,hce,hde⟩
        · exact atom_not_one hcp he
        · exact hbd (Or.inr (Or.inl he))
        · have hbe := ((pure_compose_iff ha.parts hb.parts ha.ne_nil hb.ne_nil e).mp hce).2
          exact hbd (Or.inr (Or.inr ⟨e,hbe,hde⟩))
    · rw [prependAtom,ite_eq_right ht]
      refine ⟨?_, List.isChain_cons_cons.mpr ⟨ht,hl.2⟩⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hm
      · exact ha
      · exact hl.1 _ hm

private lemma prepend_product {a : List ℕ} {l : List (List ℕ)} (ha : Atom a) (hl : Reduced l) :
    compProd (prependAtom a l) = compose a (compProd l) := by
  classical
  cases l with
  | nil => rfl
  | cons b l =>
    by_cases ht : Trivial a b
    · rw [prependAtom,ite_eq_left ht]
      change compose (compose a b) (compProd l) = compose a (compose b (compProd l))
      exact compose_assoc ha.parts (hl.1 b (by simp)).parts
        (isParts_compProd l (fun d hd => hl.valid d (List.mem_cons_of_mem _ hd))).1
    · rw [prependAtom,ite_eq_right ht]
      rfl

private noncomputable def joinReduced : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | [], r => r
  | a :: l, r => prependAtom a (joinReduced l r)

private lemma join_reduced {l r : List (List ℕ)} (hl : Reduced l) (hr : Reduced r) :
    Reduced (joinReduced l r) := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    have htail : Reduced l := ⟨fun d hd => hl.1 d (List.mem_cons_of_mem _ hd),hl.2.tail⟩
    exact prepend_reduced (hl.1 a (by simp)) (ih htail)

private lemma join_product {l r : List (List ℕ)} (hl : Reduced l) (hr : Reduced r) :
    compProd (joinReduced l r) = compose (compProd l) (compProd r) := by
  induction l with
  | nil => exact (compose_one_left_local _).symm
  | cons a l ih =>
    have ha := hl.1 a (by simp)
    have htail : Reduced l := ⟨fun d hd => hl.1 d (List.mem_cons_of_mem _ hd),hl.2.tail⟩
    rw [joinReduced,prepend_product ha (join_reduced htail hr),ih htail]
    exact (compose_assoc ha.parts htail.product_parts hr.product_parts).symm

/-- BTV existence: split a nonatomic composition by weight, merging an adjacent row or column
when both sides have that type. -/
theorem exists_reduced {a : List ℕ} (ha : IsParts a) (ha0 : a ≠ []) :
    ∃ l, Reduced l ∧ compProd l = a := by
  classical
  induction' hn : a.sum using Nat.strong_induction_on with n ih generalizing a
  have hp := sum_pos_of_ne_nil ha ha0
  by_cases h1 : a.sum = 1
  · exact ⟨[],reduced_nil,(one_of_sum_one ha h1).symm⟩
  by_cases hatom : Atom a
  · exact ⟨[a],reduced_single hatom,compProd_singleton ha⟩
  have hw : 1 < a.sum := by omega
  have hfail : ¬∀ b d, IsParts b → IsParts d → a = compose b d → Trivial b d :=
    fun h => hatom ⟨ha,hw,h⟩
  push Not at hfail
  obtain ⟨b,d,hb,hd,he,ht⟩ := hfail
  have hw' : a.sum = b.sum * d.sum := by rw [he,sum_compose]
  have hb0 : b ≠ [] := by rintro rfl; simp at hw'; omega
  have hd0 : d ≠ [] := by rintro rfl; simp at hw'; omega
  have hb1 : 1 < b.sum := by
    have := sum_pos_of_ne_nil hb hb0
    by_contra! hh
    exact ht (Or.inl (one_of_sum_one hb (by omega)))
  have hd1 : 1 < d.sum := by
    have := sum_pos_of_ne_nil hd hd0
    by_contra! hh
    exact ht (Or.inr (Or.inl (one_of_sum_one hd (by omega))))
  have hblt : b.sum < n := by
    rw [← hn,hw']
    simpa using Nat.mul_lt_mul_of_pos_left hd1 (by omega : 0 < b.sum)
  have hdlt : d.sum < n := by
    rw [← hn,hw']
    simpa using Nat.mul_lt_mul_of_pos_right hb1 (by omega : 0 < d.sum)
  obtain ⟨l,hl,hel⟩ := ih b.sum hblt hb hb0 rfl
  obtain ⟨r,hr,her⟩ := ih d.sum hdlt hd hd0 rfl
  refine ⟨joinReduced l r,join_reduced hl hr,?_⟩
  rw [join_product hl hr,hel,her,← he]

/-- Canonical existence and uniqueness for all positive compositions. -/
theorem existsUnique_reduced {a : List ℕ} (ha : IsParts a) (ha0 : a ≠ []) :
    ∃! l, Reduced l ∧ compProd l = a := by
  obtain ⟨l,hl,he⟩ := exists_reduced ha ha0
  exact ⟨l,⟨hl,he⟩,fun k hk => reduced_unique hk.1 hl (hk.2.trans he.symm)⟩

/-- Independently replace each factor by itself or by its reversal. -/
abbrev Oriented : List (List ℕ) → List (List ℕ) → Prop :=
  List.Forall₂ (fun a b => b = a ∨ b = a.reverse)

private lemma orient_atom {a b : List ℕ} (ha : Atom a) (h : b = a ∨ b = a.reverse) :
    Atom b := by
  obtain rfl | rfl := h
  · exact ha
  · exact atom_reverse ha

private lemma orient_refl (l : List (List ℕ)) : Oriented l l :=
  List.forall₂_same.mpr fun _ _ => Or.inl rfl

private lemma orient_reverse (l : List (List ℕ)) : Oriented l (l.map List.reverse) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (Or.inr rfl) ih

private lemma orient_pure_iff {a b : List ℕ} (ha : IsParts a) (h : b = a ∨ b = a.reverse)
    (c : Bool) : Pure c b ↔ Pure c a := by
  obtain rfl | rfl := h
  · exact Iff.rfl
  · exact pure_reverse_iff ha c

private lemma orient_trivial_iff {a b d e : List ℕ} (ha : Atom a) (hb : Atom b)
    (hd : d = a ∨ d = a.reverse) (he : e = b ∨ e = b.reverse) :
    Trivial d e ↔ Trivial a b := by
  rw [trivial_atoms (orient_atom ha hd) (orient_atom hb he),trivial_atoms ha hb]
  simp only [orient_pure_iff ha.parts hd,orient_pure_iff hb.parts he]

lemma Reduced.oriented {l r : List (List ℕ)} (hl : Reduced l) (h : Oriented l r) :
    Reduced r := by
  induction h with
  | nil => exact reduced_nil
  | @cons a b l r hab hrel ih =>
    have ha := hl.1 a (by simp)
    have hb := orient_atom ha hab
    have ht := ih ⟨fun d hd => hl.1 d (List.mem_cons_of_mem _ hd),hl.2.tail⟩
    refine ⟨?_,?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact hb
      · exact ht.1 d hmem
    · cases hrel with
      | nil => exact List.isChain_singleton b
      | @cons d e l r hde _ =>
        have hd := hl.1 d (by simp)
        exact List.isChain_cons_cons.mpr
          ⟨fun h => (List.isChain_cons_cons.mp hl.2).1
            ((orient_trivial_iff ha hd hab hde).mp h),ht.2⟩

private lemma prepend_oriented {a b : List ℕ} {l r : List (List ℕ)}
    (ha : Atom a) (hl : Reduced l) (hab : b = a ∨ b = a.reverse) (h : Oriented l r) :
    Oriented (prependAtom a l) (prependAtom b r) := by
  classical
  cases h with
  | nil => exact .cons hab .nil
  | @cons d e l r hde htail =>
    have hd := hl.1 d (by simp)
    have he := orient_trivial_iff ha hd hab hde
    by_cases ht : Trivial a d
    · obtain ⟨c,hpa,hpd⟩ := (trivial_atoms ha hd).mp ht
      have hba : b = a := hab.elim id (fun h => h.trans (pure_palindrome ha.parts hpa))
      have hed : e = d := hde.elim id (fun h => h.trans (pure_palindrome hd.parts hpd))
      simp only [prependAtom,ite_eq_left ht,ite_eq_left (he.mpr ht)]
      rw [hba,hed]
      exact .cons (Or.inl rfl) htail
    · simp only [prependAtom,ite_eq_right ht,ite_eq_right (fun h' => ht (he.mp h'))]
      exact .cons hab (.cons hde htail)

private lemma join_oriented {l l' r r' : List (List ℕ)} (hl : Reduced l) (hr : Reduced r)
    (hleft : Oriented l l') (hright : Oriented r r') :
    Oriented (joinReduced l r) (joinReduced l' r') := by
  induction hleft with
  | nil => exact hright
  | @cons a b l l' hab hrel ih =>
    have ht : Reduced l := ⟨fun d hd => hl.1 d (List.mem_cons_of_mem _ hd),hl.2.tail⟩
    exact prepend_oriented (hl.1 a (by simp)) (join_reduced ht hr) hab (ih ht)

private lemma orient_flags {l r : List (List ℕ)} (h : Oriented l r) :
    ∃ flags : List Bool, flags.length = l.length ∧ List.zipWith revIf flags l = r := by
  induction h with
  | nil => exact ⟨[],rfl,rfl⟩
  | @cons a b l r hab _ ih =>
    obtain ⟨fl,hlen,hzip⟩ := ih
    obtain rfl | rfl := hab
    · exact ⟨false :: fl,by simp [hlen],by simp [revIf,hzip]⟩
    · exact ⟨true :: fl,by simp [hlen],by simp [revIf,hzip]⟩

private lemma flags_orient (fl : List Bool) (l : List (List ℕ)) (h : fl.length = l.length) :
    Oriented l (List.zipWith revIf fl l) := by
  induction l generalizing fl with
  | nil => simp
  | cons a l ih =>
    cases fl with
    | nil => simp at h
    | cons b fl =>
      refine .cons ?_ (ih fl (by simpa using h))
      cases b <;> simp [revIf]

private lemma normalize_oriented {l r : List (List ℕ)} (hl : Valid l) (h : Oriented l r) :
    ∃ L R, Reduced L ∧ Oriented L R ∧ compProd L = compProd l ∧ compProd R = compProd r := by
  induction h with
  | nil => exact ⟨[],[],reduced_nil,.nil,rfl,rfl⟩
  | @cons a b l r hab hrel ih =>
    obtain ⟨L,R,hL,hLR,hpl,hpr⟩ := ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))
    obtain ⟨ha,ha0⟩ := hl a (by simp)
    obtain ⟨A,hA,hpa⟩ := exists_reduced ha ha0
    have hs : ∃ B, Oriented A B ∧ compProd B = b := by
      obtain rfl | rfl := hab
      · exact ⟨A,orient_refl A,hpa⟩
      · exact ⟨A.map List.reverse,orient_reverse A,by rw [← compProd_reverse A hA.valid,hpa]⟩
    obtain ⟨B,hAB,hpb⟩ := hs
    refine ⟨joinReduced A L,joinReduced B R,join_reduced hA hL,join_oriented hA hL hAB hLR,?_,?_⟩
    · rw [join_product hA hL,hpa,hpl]; rfl
    · rw [join_product (hA.oriented hAB) (hL.oriented hLR),hpb,hpr]; rfl

private lemma weight_of_ribbon_eq {a b : List ℕ} (ha : IsParts a) (hb : IsParts b)
    (ha0 : a ≠ []) (hb0 : b ≠ []) (h : ribbonParts a = ribbonParts b) : a.sum = b.sum := by
  have hapos := sum_pos_of_ne_nil ha ha0
  have hbpos := sum_pos_of_ne_nil hb hb0
  have hh := congrArg (fun f : Lam => f.coeff (Finsupp.single (Nat.toPNat a.sum hapos) 1)) h
  change (ribbonParts a).coeff _ = (ribbonParts b).coeff _ at hh
  rw [← ribbon_partsCuts ha,← ribbon_partsCuts hb,
    coeff_ribbon_single hapos (partsCuts_isCutSet ha) hapos,
    coeff_ribbon_single hbpos (partsCuts_isCutSet hb) hapos,ite_eq_left rfl] at hh
  by_contra hne
  rw [ite_eq_right hne] at hh
  exact (pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)) hh

private lemma ribbon_eq_of_oriented {l r : List (List ℕ)} (hl : Reduced l) (h : Oriented l r) :
    ribbonParts (compProd l) = ribbonParts (compProd r) := by
  obtain ⟨flags,hlen,hzip⟩ := orient_flags h
  have hw := sum_compProd_revIf flags l hlen
  rw [hzip] at hw
  apply (ribbonParts_eq_iff hl.product_parts (hl.oriented h).product_parts hl.product_ne_nil hw.symm).2
  simpa [hzip] using (reversal_suffices l hl.valid flags hlen).symm

/-- The full class of a reduced composition is exactly the products of its oriented lists. -/
theorem ribbon_eq_iff_oriented {l : List (List ℕ)} (hl : Reduced l) {b : List ℕ}
    (hb : IsParts b) (hb0 : b ≠ []) :
    ribbonParts (compProd l) = ribbonParts b ↔ ∃ r, Oriented l r ∧ compProd r = b := by
  constructor
  · intro h
    have hw := weight_of_ribbon_eq hl.product_parts hb hl.product_ne_nil hb0 h
    have hG := (ribbonParts_eq_iff hl.product_parts hb hl.product_ne_nil hw).mp h
    have hcut : IsCutSet (compProd l).sum (partsCuts b) := by
      rw [hw]; exact partsCuts_isCutSet hb
    have hG' : G (compProd l).sum (partsCuts (compProd l)) =
        G (compProd l).sum (partsCuts b) := by
      simpa only [Gparts, hw] using hG
    obtain ⟨_,w⟩ := ((thm_main_structure hl.product_pos hl.product_pos
      (partsCuts_isCutSet hl.product_parts) hcut).out 1 3).mp hG'
    obtain ⟨l',fl,hv,hfl,hs,hc,hc'⟩ := w
    have hrel := flags_orient fl l' hfl
    obtain ⟨L,R,hL,hLR,hpl,hpr⟩ := normalize_oriented hv hrel
    have he : compProd l' = compProd l :=
      partsCuts_injective (isParts_compProd l' hv).1 hl.product_parts hs hc
    have hh : compProd (List.zipWith revIf fl l') = b := by
      have hparts : IsParts (compProd (List.zipWith revIf fl l')) := by
        rw [← hpr]
        exact (hL.oriented hLR).product_parts
      exact partsCuts_injective hparts hb
        ((sum_compProd_revIf fl l' hfl).trans (hs.trans hw)) hc'
    have hlL := reduced_unique hl hL (he.symm.trans hpl.symm)
    subst L
    exact ⟨R,hLR,hpr.trans hh⟩
  · rintro ⟨r,hr,rfl⟩
    exact ribbon_eq_of_oriented hl hr

private def consEmbedding (α : Type*) : α × List α ↪ List α :=
  ⟨fun p => p.1 :: p.2, fun ⟨_,_⟩ ⟨_,_⟩ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

private def independent {α β : Type*} (f : α → Finset β) : List α → Finset (List β)
  | [] => {[]}
  | a :: l => ((f a) ×ˢ independent f l).map (consEmbedding β)

private lemma mem_independent {α β : Type*} (f : α → Finset β) (l : List α) (r : List β) :
    r ∈ independent f l ↔ List.Forall₂ (fun a b => b ∈ f a) l r := by
  classical
  induction l generalizing r with
  | nil => simp [independent]
  | cons a l ih =>
    rw [independent,Finset.mem_map,List.forall₂_cons_left_iff]
    constructor
    · rintro ⟨⟨b,r'⟩,hm,rfl⟩
      obtain ⟨hb,hr'⟩ := Finset.mem_product.mp hm
      exact ⟨b,r',hb,(ih r').mp hr',rfl⟩
    · rintro ⟨b,r',hb,hr',rfl⟩
      exact ⟨(b,r'),Finset.mem_product.mpr ⟨hb,(ih r').mpr hr'⟩,rfl⟩

private lemma card_independent {α β : Type*} (f : α → Finset β) (l : List α) :
    (independent f l).card = (l.map fun a => (f a).card).prod := by
  induction l with
  | nil => simp [independent]
  | cons a l ih => simp [independent,Finset.card_product,ih]

/-- The number of factors which differ from their reversal. -/
def nonselfCount : List (List ℕ) → ℕ
  | [] => 0
  | a :: l => (if a.reverse = a then 0 else 1) + nonselfCount l

lemma nonselfCount_append (l r : List (List ℕ)) :
    nonselfCount (l ++ r) = nonselfCount l + nonselfCount r := by
  induction l with
  | nil => simp [nonselfCount]
  | cons a l ih => simp [nonselfCount,ih,Nat.add_assoc]

private lemma nonselfCount_le_length (l : List (List ℕ)) : nonselfCount l ≤ l.length := by
  induction l with
  | nil => simp [nonselfCount]
  | cons a l ih =>
    by_cases h : a.reverse = a <;> simp [nonselfCount,h] <;> omega

/-- Literal factor lists obtained by independent orientations, without duplicate choices. -/
def orientationLists (l : List (List ℕ)) : Finset (List (List ℕ)) :=
  independent (fun a => {a,a.reverse}) l

lemma mem_orientationLists {l r : List (List ℕ)} : r ∈ orientationLists l ↔ Oriented l r := by
  rw [orientationLists,mem_independent]
  constructor <;> intro h <;> exact h.imp (fun a b hb => by simpa using hb)

lemma card_orientationLists (l : List (List ℕ)) :
    (orientationLists l).card = 2 ^ nonselfCount l := by
  rw [orientationLists,card_independent]
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ({a,a.reverse} : Finset (List ℕ)).card *
      (l.map fun a => ({a,a.reverse} : Finset (List ℕ)).card).prod =
        2 ^ ((if a.reverse = a then 0 else 1) + nonselfCount l)
    by_cases h : a.reverse = a
    · simp [h,ih]
    · have h' : a ∉ ({a.reverse} : Finset (List ℕ)) := by simpa [eq_comm] using h
      simp [h,Finset.card_insert_of_notMem h',ih,pow_add]

/-- Literal words in the ribbon class of the product of `l`. -/
def ribbonClass (l : List (List ℕ)) : Finset (List ℕ) :=
  (orientationLists l).image compProd

lemma mem_ribbonClass {l : List (List ℕ)} (hl : Reduced l) {b : List ℕ}
    (hb : IsParts b) (hb0 : b ≠ []) :
    b ∈ ribbonClass l ↔ ribbonParts (compProd l) = ribbonParts b := by
  rw [ribbonClass,Finset.mem_image,ribbon_eq_iff_oriented hl hb hb0]
  simp only [mem_orientationLists]

/-- A reduced ribbon with `t` nonselfreflecting factors has exactly `2^t` literal words. -/
theorem card_ribbonClass {l : List (List ℕ)} (hl : Reduced l) :
    (ribbonClass l).card = 2 ^ nonselfCount l := by
  rw [ribbonClass,Finset.card_image_of_injOn,card_orientationLists]
  intro a ha b hb hab
  exact reduced_unique (hl.oriented (mem_orientationLists.mp ha))
    (hl.oriented (mem_orientationLists.mp hb)) hab

private def fixedChoices (a : List ℕ) : Finset Bool :=
  if a.reverse = a then {false,true} else {false}

private lemma mem_fixedChoices {a : List ℕ} {b : Bool} :
    b ∈ fixedChoices a ↔ revIf b a = a := by
  by_cases hh : a.reverse = a <;> cases b <;> simp [fixedChoices,revIf,hh]

/-- All flags in the independent-reversal action fixing the displayed word. -/
def orientationStabilizer (l : List (List ℕ)) : Finset (List Bool) :=
  independent fixedChoices l

private lemma forall₂_fixed_iff (l : List (List ℕ)) (fl : List Bool) :
    List.Forall₂ (fun a b => revIf b a = a) l fl ↔
      fl.length = l.length ∧ List.zipWith revIf fl l = l := by
  induction l generalizing fl with
  | nil => simp
  | cons a l ih =>
    cases fl with
    | nil => simp
    | cons b fl =>
      constructor
      · intro h
        cases h with
        | cons hba htail =>
          obtain ⟨hlen,hzip⟩ := (ih fl).mp htail
          exact ⟨by simp [hlen],by simp [hba,hzip]⟩
      · rintro ⟨hlen,hzip⟩
        have hh : revIf b a = a ∧ List.zipWith revIf fl l = l := List.cons.inj hzip
        exact .cons hh.1 ((ih fl).mpr ⟨by simpa using hlen, hh.2⟩)

/-- A flag fixes a reduced product exactly when it is in its orientation stabilizer. -/
theorem mem_orientationStabilizer {l : List (List ℕ)} (hl : Reduced l) {fl : List Bool} :
    fl ∈ orientationStabilizer l ↔
      fl.length = l.length ∧ compProd (List.zipWith revIf fl l) = compProd l := by
  rw [orientationStabilizer,mem_independent]
  have hiff : List.Forall₂ (fun a b => b ∈ fixedChoices a) l fl ↔
      List.Forall₂ (fun a b => revIf b a = a) l fl :=
    ⟨fun h => h.imp (fun _ _ => mem_fixedChoices.mp),
      fun h => h.imp (fun _ _ => mem_fixedChoices.mpr)⟩
  rw [hiff,forall₂_fixed_iff]
  exact ⟨fun ⟨hlen,h⟩ => ⟨hlen,congrArg compProd h⟩,
    fun ⟨hlen,h⟩ => ⟨hlen,reduced_unique (hl.oriented (flags_orient fl l hlen)) hl h⟩⟩

/-- There is a free stabilizer flag at each selfreflecting coordinate, and no other. -/
theorem card_orientationStabilizer (l : List (List ℕ)) :
    (orientationStabilizer l).card = 2 ^ (l.length - nonselfCount l) := by
  rw [orientationStabilizer,card_independent]
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hle := nonselfCount_le_length l
    change (fixedChoices a).card * (l.map fun a => (fixedChoices a).card).prod =
      2 ^ (l.length + 1 - ((if a.reverse = a then 0 else 1) + nonselfCount l))
    by_cases h : a.reverse = a
    · have hsub : l.length + 1 - (0 + nonselfCount l) = 1 + (l.length - nonselfCount l) := by omega
      have hcard : (fixedChoices a).card = 2 := by
        simpa only [fixedChoices,ite_eq_left h] using (show ({false,true} : Finset Bool).card = 2 by decide)
      rw [hcard,ite_eq_left h,hsub,ih,pow_add,pow_one]
    · have hsub : l.length + 1 - (1 + nonselfCount l) = l.length - nonselfCount l := by omega
      have hcard : (fixedChoices a).card = 1 := by simp [fixedChoices,h]
      rw [hcard,ite_eq_right h,hsub,ih,one_mul]

private lemma map_reverse_eq_iff (l : List (List ℕ)) :
    l.map List.reverse = l ↔ nonselfCount l = 0 := by
  induction l with
  | nil => simp [nonselfCount]
  | cons a l ih =>
    by_cases h : a.reverse = a <;> simp [nonselfCount,h,ih]

/-- Whole reflection fixes the word exactly when all canonical factors are selfreflecting. -/
theorem product_reverse_eq_iff {l : List (List ℕ)} (hl : Reduced l) :
    (compProd l).reverse = compProd l ↔ nonselfCount l = 0 := by
  rw [compProd_reverse l hl.valid,← map_reverse_eq_iff]
  exact ⟨reduced_unique (hl.oriented (orient_reverse l)) hl,congrArg compProd⟩

private lemma refl_mem_ribbonClass (l : List (List ℕ)) : compProd l ∈ ribbonClass l :=
  Finset.mem_image.mpr ⟨l,mem_orientationLists.mpr (orient_refl l),rfl⟩

private lemma rev_mem_ribbonClass {l : List (List ℕ)} (hl : Reduced l) :
    (compProd l).reverse ∈ ribbonClass l :=
  Finset.mem_image.mpr ⟨l.map List.reverse,mem_orientationLists.mpr (orient_reverse l),
    (compProd_reverse l hl.valid).symm⟩

/-- At most one nonselfreflecting factor gives exactly the whole-word reflection orbit. -/
theorem ribbonClass_eq_reflection_orbit {l : List (List ℕ)} (hl : Reduced l)
    (ht : nonselfCount l ≤ 1) :
    ribbonClass l = {compProd l,(compProd l).reverse} := by
  have hsub : ({compProd l,(compProd l).reverse} : Finset (List ℕ)) ⊆ ribbonClass l := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    obtain rfl | rfl := ha
    · exact refl_mem_ribbonClass l
    · exact rev_mem_ribbonClass hl
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [card_ribbonClass hl]
  by_cases h : nonselfCount l = 0
  · rw [(product_reverse_eq_iff hl).mpr h]
    simp [h]
  · have ht' : nonselfCount l = 1 := by omega
    have hn : compProd l ∉ ({(compProd l).reverse} : Finset (List ℕ)) := by
      simpa [eq_comm] using (fun he => h ((product_reverse_eq_iff hl).mp he))
    simp [ht',Finset.card_insert_of_notMem hn]

private lemma orient_append_split {l r s : List (List ℕ)} (h : Oriented (l ++ r) s) :
    ∃ l' r', s = l' ++ r' ∧ Oriented l l' ∧ Oriented r r' := by
  induction l generalizing s with
  | nil => exact ⟨[],s,rfl,.nil,h⟩
  | cons a l ih =>
    obtain ⟨b,s',hab,ht,rfl⟩ := List.forall₂_cons_left_iff.mp h
    obtain ⟨l',r',rfl,hl,hr⟩ := ih ht
    exact ⟨b :: l',r',rfl,.cons hab hl,hr⟩

/-- If the suffix has one nonselfreflecting factor, the entire ribbon class is obtained by either
orientation of the suffix and exactly the ribbon class of the outer product (`eq:aligned-list`). -/
theorem eq_aligned_list {l r : List (List ℕ)} (h : Reduced (l ++ r))
    (hr : nonselfCount r = 1) {δ : List ℕ} (hδ : IsParts δ) (hδ0 : δ ≠ []) :
    ribbonParts δ = ribbonParts (compProd (l ++ r)) ↔
      ∃ outer, IsParts outer ∧ outer ≠ [] ∧ ribbonParts outer = ribbonParts (compProd l) ∧
        (δ = compose outer (compProd r) ∨ δ = compose outer (compProd r).reverse) := by
  have hL : Reduced l := h.left
  have hR : Reduced r := h.right
  constructor
  · intro hδr
    obtain ⟨s,hs,hsδ⟩ := (ribbon_eq_iff_oriented h hδ hδ0).mp hδr.symm
    obtain ⟨l',r',rfl,hl',hr'⟩ := orient_append_split hs
    have hl'' := hL.oriented hl'
    have hr'' := hR.oriented hr'
    refine ⟨compProd l',hl''.product_parts,hl''.product_ne_nil,
      (ribbon_eq_of_oriented hL hl').symm,?_⟩
    have hrmem : compProd r' ∈ ribbonClass r :=
      Finset.mem_image.mpr ⟨r',mem_orientationLists.mpr hr',rfl⟩
    rw [ribbonClass_eq_reflection_orbit hR (by omega)] at hrmem
    rw [hl''.product_append hr''] at hsδ
    rcases Finset.mem_insert.mp hrmem with hh | hh
    · exact Or.inl (hsδ.symm.trans (congrArg (compose (compProd l')) hh))
    · exact Or.inr (hsδ.symm.trans (congrArg (compose (compProd l')) (Finset.mem_singleton.mp hh)))
  · rintro ⟨a,ha,ha0,har,hδa⟩
    obtain ⟨l',hl',hpa⟩ := (ribbon_eq_iff_oriented hL ha ha0).mp har.symm
    have hl'' := hL.oriented hl'
    apply ((ribbon_eq_iff_oriented h hδ hδ0).2 ?_).symm
    obtain hδa | hδa := hδa
    · exact ⟨l' ++ r,List.rel_append hl' (orient_refl r),by
        rw [hl''.product_append hR,hpa,← hδa]⟩
    · have ho := orient_reverse r
      refine ⟨l' ++ r.map List.reverse,List.rel_append hl' ho,?_⟩
      rw [hl''.product_append (hR.oriented ho),hpa,← compProd_reverse r hR.valid,← hδa]

/-- The last nonselfreflecting factor exists when the count is positive, with all following
factors selfreflecting. -/
theorem split_rightmost_nonself (factors : List (List ℕ)) (h : 0 < nonselfCount factors) :
    ∃ l a r, factors = l ++ a :: r ∧ a.reverse ≠ a ∧ ∀ b ∈ r, b.reverse = b := by
  induction factors using List.reverseRecOn with
  | nil => simp [nonselfCount] at h
  | append_singleton fs b ih =>
    by_cases hb : b.reverse = b
    · have hf : 0 < nonselfCount fs := by
        simpa [nonselfCount_append,nonselfCount,hb] using h
      obtain ⟨l,a,r,he,ha,hr⟩ := ih hf
      refine ⟨l,a,r ++ [b],?_,ha,?_⟩
      · rw [he,List.append_assoc,List.cons_append]
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hr c hc
        · simpa using (List.mem_singleton.mp hc ▸ hb : c.reverse = c)
    · exact ⟨fs,b,[],rfl,hb,by simp⟩

private lemma nonselfCount_zero_of_all_self {l : List (List ℕ)}
    (h : ∀ a ∈ l, a.reverse = a) : nonselfCount l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [nonselfCount,h a (by simp),ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private lemma two_le_length_of_nonself {a : List ℕ} (h : a.reverse ≠ a) : 2 ≤ a.length := by
  cases a with
  | nil => exact (h rfl).elim
  | cons b a =>
    cases a with
    | nil => exact (h rfl).elim
    | cons c a => simp

private lemma head_le_cut {x k : ℕ} {l : List ℕ} (hk : k ∈ partsCuts (x :: l)) : x ≤ k := by
  cases l with
  | nil => simp at hk
  | cons y l =>
    rw [partsCuts_cons x (by simp : y :: l ≠ [])] at hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact le_rfl
    · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hk
      omega

/-- A nonrow inner factor retains its first part in a composition product. -/
lemma head_compose_of_nonrow {a b : List ℕ} (ha : IsParts a) (hb : IsParts b) (ha0 : a ≠ [])
    (hb2 : 2 ≤ b.length) : (compose a b).head? = b.head? := by
  cases b with
  | nil => simp at hb2
  | cons x l =>
    cases l with
    | nil => simp at hb2
    | cons y l =>
      have hx : 0 < x := hb x (by simp)
      have hxb : x < (x :: y :: l).sum := by
        have hy : 0 < y := hb y (by simp)
        simp only [List.sum_cons]
        omega
      have hcut : x ∈ partsCuts (compose a (x :: y :: l)) := by
        apply (mem_inner_first ha hb ha0 hx hxb).mpr
        rw [partsCuts_cons x (by simp : y :: l ≠ [])]
        exact Finset.mem_insert_self _ _
      generalize hprod : compose a (x :: y :: l) = p at hcut ⊢
      cases p with
      | nil => simp at hcut
      | cons u p =>
        have hux := head_le_cut hcut
        cases p with
        | nil => simp at hcut
        | cons v p =>
          have hu : 0 < u := (isParts_compose hb) u (by rw [hprod]; simp)
          have hcut' : u ∈ partsCuts (compose a (x :: y :: l)) := by
            rw [hprod,partsCuts_cons u (by simp : v :: p ≠ [])]
            exact Finset.mem_insert_self _ _
          have hxu := head_le_cut ((mem_inner_first ha hb ha0 hu (hux.trans_lt hxb)).mp hcut')
          simp [Nat.le_antisymm hux hxu]

/-- The two end parts of a product are those of its nonrow inner factor. -/
theorem ends_compose_of_nonrow {a b : List ℕ} (ha : IsParts a) (hb : IsParts b)
    (ha0 : a ≠ []) (hb2 : 2 ≤ b.length) :
    (compose a b).head? = b.head? ∧ (compose a b).getLast? = b.getLast? := by
  refine ⟨head_compose_of_nonrow ha hb ha0 hb2,?_⟩
  have h := head_compose_of_nonrow (parts_reverse ha) (parts_reverse hb)
    (by simpa using ha0) (by simpa using hb2)
  simpa only [← compose_reverse ha hb,List.head?_reverse] using h

/-- The two aligned orientations give disjoint lists of words. -/
theorem aligned_orientations_disjoint {a b ρ : List ℕ}
    (ha : IsParts a) (hb : IsParts b) (hρ : IsParts ρ) (ha0 : a ≠ [])
    (hne : ρ.reverse ≠ ρ) : compose a ρ ≠ compose b ρ.reverse := by
  intro h
  have hρ0 : ρ ≠ [] := by rintro rfl; exact hne rfl
  exact hne (literal_factor_parts_unique ha hρ hb (parts_reverse hρ) ha0 hρ0
    (List.sum_reverse _).symm h).2.symm

/-- The canonical split just before the last nonselfreflecting factor. Both sides have at least
two parts; the suffix includes every trailing selfreflecting factor. -/
theorem rightmost_aligned_split {factors : List (List ℕ)} (hf : Reduced factors)
    (ht : 2 ≤ nonselfCount factors) :
    ∃ l a r, factors = l ++ a :: r ∧ a.reverse ≠ a ∧ (∀ b ∈ r, b.reverse = b) ∧
      Reduced l ∧ Reduced (a :: r) ∧
      compProd factors = compose (compProd l) (compProd (a :: r)) ∧
      2 ≤ (compProd l).length ∧ 2 ≤ (compProd (a :: r)).length ∧
      (compProd (a :: r)).reverse ≠ compProd (a :: r) ∧
      (compProd factors).head? = (compProd (a :: r)).head? ∧
      (compProd factors).getLast? = (compProd (a :: r)).getLast? ∧
      ∀ δ, IsParts δ → δ ≠ [] →
        (ribbonParts δ = ribbonParts (compProd factors) ↔
          ∃ outer, IsParts outer ∧ outer ≠ [] ∧ ribbonParts outer = ribbonParts (compProd l) ∧
            (δ = compose outer (compProd (a :: r)) ∨
              δ = compose outer (compProd (a :: r)).reverse)) := by
  obtain ⟨l,a,r,rfl,ha,hr⟩ := split_rightmost_nonself factors (by omega)
  have hl : Reduced l := hf.left
  have hs : Reduced (a :: r) := hf.right
  have hsr : nonselfCount (a :: r) = 1 := by
    simp [nonselfCount,ha,nonselfCount_zero_of_all_self hr]
  have hlc : nonselfCount l ≠ 0 := by
    rw [nonselfCount_append,hsr] at ht
    omega
  have hlr := fun h => hlc ((product_reverse_eq_iff hl).mp h)
  have hrr : (compProd (a :: r)).reverse ≠ compProd (a :: r) := by
    intro hre
    have hz := (product_reverse_eq_iff hs).mp hre
    omega
  have hs2 := two_le_length_of_nonself hrr
  have hprod := hl.product_append hs
  obtain ⟨hfirst,hlast⟩ := ends_compose_of_nonrow hl.product_parts hs.product_parts
    hl.product_ne_nil hs2
  refine ⟨l,a,r,rfl,ha,hr,hl,hs,hprod,two_le_length_of_nonself hlr,
    hs2,hrr,by rw [hprod]; exact hfirst,by rw [hprod]; exact hlast,?_⟩
  intro δ hδ hδ0
  exact eq_aligned_list hf hsr hδ hδ0

end SkewRibbonThickening
