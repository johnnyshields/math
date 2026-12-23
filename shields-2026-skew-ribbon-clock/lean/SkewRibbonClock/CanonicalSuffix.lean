/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonClock.Assembly

/-!
# Common inner factors and identical canonical suffixes

Formalizes the last paragraph of `sec:generic-orders` in `shields-2026-skew-ribbon-clock.tex`.
At the join with a common inner list, paired outer factors either both merge or both stay
separate.  A merge can enlarge the weight of the common suffix, but only by a multiple.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings SkewRibbonAYB

private def commonFront : List Rib → List Rib → List Rib
  | a :: A, b :: B => if a = b then a :: commonFront A B else []
  | _, _ => []

private lemma commonFront_spec (L M : List Rib) :
    commonFront L M <+: L ∧ commonFront L M <+: M ∧
      ∀ S, S <+: L → S <+: M → S <+: commonFront L M := by
  induction L generalizing M with
  | nil => simp [commonFront]
  | cons a A ih =>
    cases M with
    | nil => simp [commonFront]
    | cons b B =>
      obtain ⟨hA, hB, h⟩ := ih B
      by_cases hab : a = b
      · subst b
        simp only [commonFront]
        refine ⟨List.cons_prefix_cons.mpr ⟨rfl, hA⟩, List.cons_prefix_cons.mpr ⟨rfl, hB⟩, ?_⟩
        rintro (_ | ⟨c, C⟩) h₁ h₂
        · exact List.nil_prefix
        · obtain ⟨rfl, hCA⟩ := List.cons_prefix_cons.mp h₁
          exact List.cons_prefix_cons.mpr ⟨rfl, h C hCA (List.cons_prefix_cons.mp h₂).2⟩
      · simp only [commonFront, hab, ↓reduceIte]
        refine ⟨List.nil_prefix, List.nil_prefix, ?_⟩
        rintro (_ | ⟨c, C⟩) h₁ h₂
        · exact List.nil_prefix
        · exact (hab ((List.cons_prefix_cons.mp h₁).1.symm.trans
            (List.cons_prefix_cons.mp h₂).1)).elim

/-- Read the two lists from the right until the first unequal pair, without reversing factors. -/
def longestCommonSuffix (L M : List Rib) : List Rib :=
  (commonFront L.reverse M.reverse).reverse

/-- Every identical suffix, including the empty one, ends the longest identical suffix. -/
theorem longestCommonSuffix_spec (L M : List Rib) :
    longestCommonSuffix L M <:+ L ∧ longestCommonSuffix L M <:+ M ∧
      ∀ S, S <:+ L → S <:+ M → S <:+ longestCommonSuffix L M := by
  obtain ⟨hL, hM, h⟩ := commonFront_spec L.reverse M.reverse
  refine ⟨?_, ?_, ?_⟩
  · simpa [longestCommonSuffix] using hL.reverse
  · simpa [longestCommonSuffix] using hM.reverse
  · intro S h₁ h₂
    simpa [longestCommonSuffix] using (h S.reverse h₁.reverse h₂.reverse).reverse

/-- The product of the weights of a list of factors is the weight of its composition product. -/
lemma prod_map_weight (L : List Rib) : (L.map Rib.w).prod = (Rib.prod L).w := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.prod_cons, ih, Rib.prod, Rib.comp_w]

private lemma suffix_consNorm_of_lt {S K : List Rib} (a : Rib) (hs : S <:+ K)
    (hlt : S.length < K.length) : S <:+ Rib.consNorm a K := by
  obtain ⟨P, rfl⟩ := hs
  cases P with
  | nil => simp at hlt
  | cons k P =>
    simp only [List.cons_append, Rib.consNorm]
    split
    · exact (List.suffix_append P S).trans (List.suffix_cons _ _)
    · exact (List.suffix_append (k :: P) S).trans (List.suffix_cons _ _)

/-- If the common suffix fills both lists, a merge with its head uses the same flat factor
on both sides.  Otherwise prepending a factor cannot reach the common suffix. -/
private lemma common_suffix_consNorm {a b : Rib} {K K' S : List Rib}
    (ha : a.Valid) (ha₁ : ¬ a.IsUnit) (hab : Rib.Rel a b) (hK : Rib.IsNA K)
    (hlen : K.length = K'.length) (hs : S <:+ K) (hs' : S <:+ K') :
    ∃ T, T <:+ Rib.consNorm a K ∧ T <:+ Rib.consNorm b K' ∧ (Rib.prod S).w ∣ (Rib.prod T).w := by
  rcases hs.length_le.eq_or_lt with h | h
  · have h₁ := hs.eq_of_length h
    have h₂ := hs'.eq_of_length (h.trans hlen)
    subst K K'
    cases S with
    | nil => exact ⟨[], List.nil_suffix, List.nil_suffix, dvd_refl _⟩
    | cons k S =>
      have hk := hK.head
      by_cases ht : Rib.TrivialPair a k
      · obtain ⟨_, hflat, _⟩ := (Rib.trivialPair_iff ha₁ hk.2.1).mp ht
        have hba : b = a := hab.elim id fun e => e.trans (Rib.isFlat_rev hflat)
        subst b
        refine ⟨_, List.suffix_rfl, List.suffix_rfl, ?_⟩
        rw [Rib.prod_consNorm, Rib.comp_w]
        exact Nat.dvd_mul_left _ _
      · have ht' : ¬ Rib.TrivialPair b k :=
          mt (Rib.trivialPair_rel ha hk.1 ha₁ hk.2.1 hab (.refl k)).mp ht
        simp only [Rib.consNorm, ht, ht', ↓reduceIte]
        exact ⟨k :: S, List.suffix_cons _ _, List.suffix_cons _ _, dvd_refl _⟩
  · exact ⟨S, suffix_consNorm_of_lt a hs h, suffix_consNorm_of_lt b hs' (h.trans_eq hlen),
      dvd_refl _⟩

/-- Normalizing paired outer lists after appending the same inner list preserves an identical
suffix of weight divisible by the original inner weight.  The outer lists need not be canonical. -/
theorem common_suffix_normalize_append {A B E : List Rib} (hA : Rib.IsNA A)
    (hAB : List.Forall₂ Rib.Rel A B) (hE : Rib.IsNA E) :
    ∃ S, S <:+ Rib.normalize (A ++ E) ∧ S <:+ Rib.normalize (B ++ E) ∧
      (Rib.prod E).w ∣ (Rib.prod S).w := by
  induction hAB with
  | nil =>
    refine ⟨Rib.normalize E, List.suffix_rfl, List.suffix_rfl, ?_⟩
    rw [(Rib.normalize_spec hE).2]
  | cons hab hrest ih =>
    obtain ⟨S, hs, hs', hd⟩ := ih hA.tail
    have hK := hA.tail.append hE
    have hrel := Rib.normalize_rel hK
      (List.rel_append hrest (List.forall₂_same.mpr fun x _ => Rib.Rel.refl x))
    obtain ⟨T, ht, ht', hst⟩ :=
      common_suffix_consNorm hA.head.1 hA.head.2.1 hab (Rib.normalize_spec hK).1.1
        hrel.length_eq hs hs'
    exact ⟨T, ht, ht', hd.trans hst⟩

/-- A shared suffix, even the empty one, gives a common inner factor. -/
theorem common_inner_of_suffix {L L' S : List Rib} (hL : ∀ x ∈ L, Rib.Valid x)
    (hL' : ∀ x ∈ L', Rib.Valid x) (hs : S <:+ L) (hs' : S <:+ L') :
    ∃ a b : Rib, a.Valid ∧ b.Valid ∧ (Rib.prod S).Valid ∧
      Rib.prod L = Rib.comp a (Rib.prod S) ∧ Rib.prod L' = Rib.comp b (Rib.prod S) := by
  obtain ⟨A, rfl⟩ := hs
  obtain ⟨B, rfl⟩ := hs'
  refine ⟨Rib.prod A, Rib.prod B, ?_, ?_, ?_, Rib.prod_append _ _, Rib.prod_append _ _⟩
  · exact Rib.prod_valid fun x hx => hL x (List.mem_append_left _ hx)
  · exact Rib.prod_valid fun x hx => hL' x (List.mem_append_left _ hx)
  · exact Rib.prod_valid fun x hx => hL x (List.mem_append_right _ hx)

/-- Any common inner with Schur-equal outers has weight dividing that of the longest identical
canonical suffix, without a maximality assumption. -/
theorem inner_weight_dvd_longestCommonSuffix {a b e : Rib} {L L' : List Rib}
    (ha : a.Valid) (hb : b.Valid) (he : e.Valid) (hab : ribbon a.w a.c = ribbon b.w b.c)
    (hL : Rib.IsCanonicalList L) (hf : Rib.prod L = Rib.comp a e)
    (hL' : Rib.IsCanonicalList L') (hg : Rib.prod L' = Rib.comp b e) :
    e.w ∣ (Rib.prod (longestCommonSuffix L L')).w := by
  obtain ⟨A, hA, hpA⟩ := (canonical_list ha).exists
  obtain ⟨B, hB, hpB⟩ := (canonical_list hb).exists
  obtain ⟨E, hE, hpE⟩ := (canonical_list he).exists
  have hAB := (Assembly.classification_iff ha hb hA hpA hB hpB).mp hab
  obtain ⟨S, hs, hs', hd⟩ := common_suffix_normalize_append hA.1 hAB hE.1
  obtain ⟨hc, hp⟩ := Rib.normalize_spec (hA.1.append hE.1)
  obtain ⟨hc', hp'⟩ := Rib.normalize_spec (hB.1.append hE.1)
  rw [Rib.canonical_unique hc hL (by rw [hp, Rib.prod_append, hpA, hpE, hf])] at hs
  rw [Rib.canonical_unique hc' hL' (by rw [hp', Rib.prod_append, hpB, hpE, hg])] at hs'
  rw [hpE] at hd
  obtain ⟨P, hP⟩ := (longestCommonSuffix_spec L L').2.2 S hs hs'
  rw [← hP, Rib.prod_append, Rib.comp_w]
  exact hd.trans (Nat.dvd_mul_left _ _)

/-- The greatest common inner weight is the product of the factor weights in the longest
identical suffix of the two canonical lists, with empty product one. -/
theorem longestCommonSuffix_weight {f g : Rib} {L L' : List Rib} {D : ℕ}
    (hL : Rib.IsCanonicalList L) (hfL : Rib.prod L = f)
    (hL' : Rib.IsCanonicalList L') (hgL : Rib.prod L' = g)
    (hD : ∃ a b e : Rib, a.Valid ∧ b.Valid ∧ e.Valid ∧ e.w = D ∧
      f = Rib.comp a e ∧ g = Rib.comp b e ∧ ribbon a.w a.c = ribbon b.w b.c)
    (hmax : ∀ a b e : Rib, a.Valid → b.Valid → e.Valid →
      f = Rib.comp a e → g = Rib.comp b e → e.w ∣ D) :
    ((longestCommonSuffix L L').map Rib.w).prod = D := by
  rw [prod_map_weight]
  apply Nat.dvd_antisymm
  · obtain ⟨hs, hs', _⟩ := longestCommonSuffix_spec L L'
    obtain ⟨a, b, ha, hb, he, hf, hg⟩ :=
      common_inner_of_suffix (fun x hx => (hL.1 x hx).1) (fun x hx => (hL'.1 x hx).1) hs hs'
    exact hmax a b _ ha hb he (hfL.symm.trans hf) (hgL.symm.trans hg)
  · obtain ⟨a, b, e, ha, hb, he, rfl, hf, hg, hab⟩ := hD
    exact inner_weight_dvd_longestCommonSuffix ha hb he hab hL (hfL.trans hf) hL' (hgL.trans hg)

end SkewRibbonClock
