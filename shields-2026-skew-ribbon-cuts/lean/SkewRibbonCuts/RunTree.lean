/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Ordinary
import SkewRibbonCuts.InsertionGaps
import SkewRibbonCuts.JointLabels

/-!
# Encoding coarsenings by trees of runs

`thm:action`, `sec:transport` of `shields-2026-skew-ribbon-cuts.tex`.
A run is indexed by its actual occurrence, not its length. Retained joins determine
the outer order; the remaining choices are independent subsets inside the runs.
-/
namespace SkewRibbonCuts.Runs
open SkewRibbonCoarsenings SkewRibbonAYB Finset
noncomputable section
variable {m e : ℕ} {U E : Finset ℕ}

abbrev Gap (m : ℕ) (U : Finset ℕ) := {o : ℕ × ℕ // IsGap m U o.1 o.2}

lemma contains_cell (_hU : IsCutSet m U) {i : ℕ} (hi : i < m) :
    ∃ o : Gap m U, o.val.1 ≤ i ∧ i < o.val.1 + o.val.2 := by
  let A := (insert 0 U).filter (· ≤ i)
  let B := (insert m U).filter (i < ·)
  have ha : A.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,Nat.zero_le _⟩⟩
  have hb : B.Nonempty := ⟨m,mem_filter.mpr ⟨mem_insert_self _ _,hi⟩⟩
  obtain ⟨hx,hxi⟩ := mem_filter.mp (A.max'_mem ha)
  obtain ⟨hy,hiy⟩ := mem_filter.mp (B.min'_mem hb)
  let x := A.max' ha
  let y := B.min' hb
  have hxy : x < y := lt_of_le_of_lt hxi hiy
  have he := Nat.add_sub_of_le hxy.le
  have hg : IsGap m U x (y-x) := by
    refine ⟨by omega,mem_insert.mp hx,by rw [he]; exact mem_insert.mp hy,?_⟩
    intro z hz hz'
    by_cases hzi : z ≤ i
    · exact (not_lt.mpr (A.le_max' z (mem_filter.mpr ⟨mem_insert_of_mem hz,hzi⟩))) hz'.1
    · have h := B.min'_le z (mem_filter.mpr ⟨mem_insert_of_mem hz,by omega⟩)
      rw [he] at hz'; exact (not_lt.mpr h) hz'.2
  exact ⟨⟨(x,y-x),hg⟩,hxi,by change i < x + (y-x); rwa [he]⟩

lemma gap_unique (hU : IsCutSet m U) (o p : Gap m U) {x : ℕ} (_he : 0 < e)
    (ho : e * o.val.1 ≤ x ∧ x < e * (o.val.1 + o.val.2))
    (hp : e * p.val.1 ≤ x ∧ x < e * (p.val.1 + p.val.2)) : o = p := by
  have h1 := Nat.lt_of_mul_lt_mul_left (ho.1.trans_lt hp.2)
  have h2 := Nat.lt_of_mul_lt_mul_left (hp.1.trans_lt ho.2)
  rcases o with ⟨⟨a,v⟩,go⟩; rcases p with ⟨⟨b,w⟩,gp⟩
  have eq : a = b := le_antisymm
    (le_of_not_gt fun h => isGap_start_false gp go h h1)
    (le_of_not_gt fun h => isGap_start_false go gp h h2)
  subst b; exact Subtype.ext (Prod.ext rfl (isGap_len_unique hU go gp))

abbrev Children (m e : ℕ) (U E : Finset ℕ) :=
  ∀ o : Gap m U, Sub (nearPowerCuts e E o.val.2)

lemma local_cut (_he : 0 < e) (hE : IsCutSet e E) {k y : ℕ}
    (h : y ∈ nearPowerCuts e E k) : ¬ e ∣ y ∧ y % e ∈ E := by
  obtain ⟨i,_,z,hz,rfl⟩ := mem_nearPowerCuts.mp h
  have b := mem_Ioo.mp (hE hz)
  have r : (i*e+z) % e = z := by simp [Nat.mod_eq_of_lt b.2]
  exact ⟨fun h => b.1.ne' (r.symm.trans (Nat.mod_eq_zero_of_dvd h)),r.symm ▸ hz⟩

lemma near_iff (he : 0 < e) (hE : IsCutSet e E) {k y : ℕ} :
    y ∈ nearPowerCuts e E k ↔ y < e*k ∧ y % e ∈ E := by
  constructor
  · intro h
    rw [Nat.mul_comm]
    exact ⟨(mem_Ioo.mp (nearPowerCuts_isCutSet hE k h)).2,(local_cut he hE h).2⟩
  · rintro ⟨hy,h⟩
    exact mem_nearPowerCuts.mpr ⟨y/e,(Nat.div_lt_iff_lt_mul he).mpr (by rwa [Nat.mul_comm]),
      _,h,by rw [Nat.mul_comm,Nat.div_add_mod]⟩

open Classical in
def combine (m e : ℕ) (U E : Finset ℕ) (f : Children m e U E) :=
  U.image (e * ·) ∪ (nearPowerCuts e E m).filter fun x =>
    ∃ o : Gap m U, ∃ y ∈ (f o).val, x = e*o.val.1 + y

lemma interval (he : 0 < e) (hE : IsCutSet e E) (o : Gap m U) {y : ℕ}
    (hy : y ∈ nearPowerCuts e E o.val.2) :
    e*o.val.1 ≤ e*o.val.1+y ∧ e*o.val.1+y < e*(o.val.1+o.val.2) := by
  rw [Nat.mul_add]; exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (near_iff he hE |>.mp hy).1 _⟩

lemma from_child (he : 0 < e) (hE : IsCutSet e E) (hU : IsCutSet m U) (o : Gap m U) {y : ℕ}
    (hy : y ∈ nearPowerCuts e E o.val.2) : e*o.val.1 + y ∈ nearPowerCuts e E m := by
  apply (near_iff he hE).mpr
  exact ⟨(interval he hE o hy).2.trans_le (Nat.mul_le_mul_left e (gap_bound hU o.property)),
    by simpa using (near_iff he hE |>.mp hy).2⟩

lemma combine_mem (he : 0 < e) (hE : IsCutSet e E) (hU : IsCutSet m U)
    (f : Children m e U E) : combine m e U E f ∈ fiber m e E U := by
  classical
  refine mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset_union (Subset.refl _) (filter_subset _ _)),?_⟩
  ext i
  rw [mem_sampleCuts]
  constructor
  · rintro ⟨_,hi⟩
    exact (mem_compCuts_of_dvd he hE i).mp
      ((show combine m e U E f ⊆ compCuts m U e E from
        union_subset_union (Subset.refl _) (filter_subset _ _)) hi)
  · exact fun hi => ⟨mem_Ioo.mp (hU hi),mem_union_left _ (mem_image_of_mem _ hi)⟩

lemma split_child (he : 0 < e) (hE : IsCutSet e E) (hU : IsCutSet m U)
    (f : Children m e U E) (o : Gap m U) {y : ℕ} (hy : y ∈ nearPowerCuts e E o.val.2) :
    e*o.val.1 + y ∈ combine m e U E f ↔ y ∈ (f o).val := by
  classical
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨z,_,hz⟩ := mem_image.mp h
      have hdiv : e ∣ e*o.val.1 + y := ⟨z,hz.symm⟩
      exact ((local_cut he hE hy).1 ((Nat.dvd_add_right (dvd_mul_right e o.val.1)).mp hdiv)).elim
    obtain ⟨p,z,hz,eq⟩ := (mem_filter.mp h).2
    have hi := interval he hE p ((f p).property hz)
    rw [← eq] at hi
    have eop := gap_unique hU o p he (interval he hE o hy) hi
    subst p; rwa [Nat.add_left_cancel eq]
  · exact fun h => mem_union_right _ (mem_filter.mpr ⟨from_child he hE hU o hy,o,y,h,rfl⟩)

/-- Independent run choices, with an inverse obtained by restriction at each physical start. -/
def childrenEquiv (he : 0 < e) (hE : IsCutSet e E) (hU : IsCutSet m U) :
    Children m e U E ≃ ↥(fiber m e E U) := by
  classical
  let restrict := fun (T : ↥(fiber m e E U)) (o : Gap m U) =>
    (⟨(nearPowerCuts e E o.val.2).filter fun y => e*o.val.1+y ∈ T.val,filter_subset _ _⟩ :
      Sub (nearPowerCuts e E o.val.2))
  refine ⟨fun f => ⟨_,combine_mem he hE hU f⟩, restrict,?_,?_⟩
  · intro f
    funext o; apply Subtype.ext; ext y
    simp only [restrict,mem_filter]
    exact ⟨fun h => (split_child he hE hU f o h.1).mp h.2,fun h =>
      ⟨(f o).property h,(split_child he hE hU f o ((f o).property h)).mpr h⟩⟩
  · intro T
    obtain ⟨hT,hs⟩ := mem_filter.mp T.property
    apply Subtype.ext; ext x
    change x ∈ combine m e U E (restrict T) ↔ x ∈ T.val
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        rw [← hs] at hz; exact (mem_sampleCuts.mp hz).2
      obtain ⟨o,y,hy,rfl⟩ := (mem_filter.mp h).2
      exact (mem_filter.mp hy).2
    · intro hx
      rcases mem_union.mp (mem_powerset.mp hT hx) with h | h
      · exact mem_union_left _ h
      refine mem_union_right _ (mem_filter.mpr ⟨h,?_⟩)
      obtain ⟨i,hi,z,hz,rfl⟩ := mem_nearPowerCuts.mp h
      obtain ⟨o,ho,ho'⟩ := contains_cell hU hi
      have hlocal : (i-o.val.1)*e+z ∈ nearPowerCuts e E o.val.2 :=
        mem_nearPowerCuts.mpr ⟨_,by omega,z,hz,rfl⟩
      have eq : i*e+z = e*o.val.1+((i-o.val.1)*e+z) := by
        rw [← Nat.add_assoc,Nat.mul_comm e,← Nat.add_mul,Nat.add_sub_of_le ho]
      exact ⟨o,_,mem_filter.mpr ⟨hlocal,by rwa [← eq]⟩,eq⟩

/-- At a leaf there is a single unsplit run. -/
def Tree : List Rib → ℕ → Type
  | [], _ => Unit
  | K :: L, u => Σ T : Sub (nearPowerCuts K.w K.c u),
      ∀ o : Gap (u*K.w) T.val, Tree L o.val.2

/-- The tree of runs parametrizes precisely all coarsenings of the near power. -/
def treeEquiv (L : List Rib) (h : ∀ K ∈ L, K.Valid) (u : ℕ) :
    Tree L u ≃ Sub (nearPowerCuts (Rib.prod L).w (Rib.prod L).c u) := by
  induction L generalizing u with
  | nil =>
    have e : nearPowerCuts (Rib.prod []).w (Rib.prod []).c u = ∅ := by
      ext; simp [Rib.prod,Rib.unit,nearPowerCuts]
    rw [Tree,e]
    exact ⟨fun _ => ⟨∅,Subset.refl _⟩,fun _ => (),fun _ => rfl,
      fun x => Subtype.ext (Subset.antisymm (empty_subset _) x.property)⟩
  | cons K L ih =>
    have hk := h K (by simp)
    have hl := fun k hk => h k (List.mem_cons_of_mem _ hk)
    have hE := Rib.prod_valid hl
    have hA := nearPowerCuts_isCutSet hk.2 u
    rw [Tree,Rib.prod]
    change _ ≃ Sub (nearPowerCuts (K.w * (Rib.prod L).w)
      (compCuts K.w K.c (Rib.prod L).w (Rib.prod L).c) u)
    rw [nearPowerCuts_compCuts]
    refine (Equiv.sigmaCongrRight ?_).trans (splitRuns hA hE.1 hE.2).symm
    intro T
    have hT : IsCutSet (u * K.w) T.val := T.property.trans hA
    refine Equiv.trans (β := Children (u * K.w) (Rib.prod L).w T.val (Rib.prod L).c)
      ?_ (childrenEquiv hE.1 hE.2 hT)
    exact Equiv.piCongrRight (fun o : Gap (u * K.w) T.val => ih hl o.val.2)

end
end SkewRibbonCuts.Runs
