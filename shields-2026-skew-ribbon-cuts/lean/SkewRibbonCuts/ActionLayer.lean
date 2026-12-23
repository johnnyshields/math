/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.ActionDefs
import SkewRibbonCuts.ActionGlue
import SkewRibbonCuts.LayerCanon

/-!
# The layers of the Schur class of a canonical list

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `prop:layer` and the last paragraph of the proof of
`thm:action`.

For a canonical list `L` and members `ε ≠ ε'` of its Schur class (sets of reversed nonpalindromic
positions), the innermost differing position is `m = max (ε Δ ε')`.  `layer_pair` identifies the
births of the pair with `Bset L m`, `e` times the births of `K_m, K_m^*` (`e = eW L m` the weight
of the suffix below `m`), and the components at the totals `t ≥ e k_m - 1` with the residues
modulo `e`, by `layer_canonical`; `births_comm` removes the dependence on the orientation of `K_m`.
`Gam L m t` is the component relation of the level `m` at the total `t`; `finest_eq_gam` says it
is the finest relation of every pair at level `m`, and `gam_mono` that the relation of an outer
level is contained in that of an inner level (the graphs of the other moves refine the graph of the
innermost one).  `labF L n k` labels a gap occurrence by its length and the class of its start at
the level `k`; the labels are nested along the levels (`labF_nest`) and agree with the labels of
`SkewRibbonCuts.labels` for a pair at that level (`labelsBy_labF`).
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings SkewRibbonAYB Finset

/-- The births are symmetric in the two words. -/
theorem births_comm (P Q : Finset ℕ) (t : ℕ) : births P Q t = births Q P t := by
  induction t with
  | zero => rw [births_zero, births_zero]
  | succ t ih =>
    have hcp := hcp_births P Q t
    have key : t + 1 ∈ births P Q (t + 1) ↔ t + 1 ∈ births Q P (t + 1) := by
      rw [mem_births_succ_iff, mem_births_succ_iff, ← ih]
      constructor
      · rintro ⟨hr, hc⟩
        refine ⟨hr, ?_⟩
        by_cases ha : (t + 1 ∈ P ↔ t + 1 ∉ Q)
        · left; tauto
        · rcases hc with hc | ⟨s, hs, hs'⟩
          · exact absurd hc ha
          · right
            refine ⟨s, hs, ?_⟩
            have hs1 := births_subset hs
            have hr' : ¬ Reach (births P Q t) t 0 (t + 1 - s) := by
              intro hreach
              refine hr (reach_trans (reach_mono (Finset.Subset.refl _) (by omega) hreach)
                (Relation.ReflTransGen.single ⟨by omega, by omega, s, hs, Or.inl (by omega)⟩))
            have hPQ := (hcp t le_rfl (t + 1 - s) (t + 1 - s) (by omega) (by omega) (by omega) hr'
              Relation.ReflTransGen.refl).2
            have hpq : (t + 1 ∈ P ↔ t + 1 ∈ Q) := by tauto
            tauto
      · rintro ⟨hr, hc⟩
        refine ⟨hr, ?_⟩
        by_cases ha : (t + 1 ∈ Q ↔ t + 1 ∉ P)
        · left; tauto
        · rcases hc with hc | ⟨s, hs, hs'⟩
          · exact absurd hc ha
          · right
            refine ⟨s, hs, ?_⟩
            have hs1 := births_subset hs
            have hr' : ¬ Reach (births P Q t) t 0 (t + 1 - s) := by
              intro hreach
              refine hr (reach_trans (reach_mono (Finset.Subset.refl _) (by omega) hreach)
                (Relation.ReflTransGen.single ⟨by omega, by omega, s, hs, Or.inl (by omega)⟩))
            have hPQ := (hcp t le_rfl (t + 1 - s) (t + 1 - s) (by omega) (by omega) (by omega) hr'
              Relation.ReflTransGen.refl).2
            have hpq : (t + 1 ∈ P ↔ t + 1 ∈ Q) := by tauto
            tauto
    by_cases hb : t + 1 ∈ births P Q (t + 1)
    · rw [births_succ_of_mem hb, births_succ_of_mem (key.mp hb), ih]
    · rw [births_succ_of_not_mem hb, births_succ_of_not_mem (fun h' => hb (key.mpr h')), ih]


namespace ActionLayer

lemma getD_append_cons_self {α : Type*} (pre post : List α) (K d : α) :
    (pre ++ K :: post).getD pre.length d = K := by
  simp [List.getD_eq_getElem?_getD]

lemma getD_append_cons_gt {α : Type*} (pre post : List α) (K d : α) {i : ℕ} (hi : pre.length < i) :
    (pre ++ K :: post).getD i d = post.getD (i - pre.length - 1) d := by
  obtain ⟨j, rfl⟩ : ∃ j, i = pre.length + 1 + j := ⟨i - pre.length - 1, by omega⟩
  have e1 : pre.length + 1 + j - pre.length - 1 = j := by omega
  rw [e1]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  have e2 : pre.length + 1 + j - pre.length = j + 1 := by omega
  rw [e2]
  rfl

variable {L : List Rib}

lemma rev_unit : Rib.rev Rib.unit = Rib.unit := by
  simp [Rib.rev, Rib.unit, revCuts]

lemma length_flipAt (L : List Rib) (ε : Finset ℕ) : (flipAt L ε).length = L.length := by
  simp [flipAt]

lemma getD_flipAt (L : List Rib) (ε : Finset ℕ) (i : ℕ) :
    (flipAt L ε).getD i Rib.unit = if i ∈ ε then Rib.rev (L.getD i Rib.unit) else L.getD i Rib.unit := by
  by_cases hi : i < L.length
  · simp [flipAt, List.getD_eq_getElem?_getD, hi]
  · have h1 : L.getD i Rib.unit = Rib.unit := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : L.length ≤ i)]
    have h2 : (flipAt L ε).getD i Rib.unit = Rib.unit := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_flipAt]; omega : (flipAt L ε).length ≤ i)]
    rw [h1, h2]
    split_ifs <;> simp [rev_unit]

lemma forall₂_flipAt (L : List Rib) (ε : Finset ℕ) : List.Forall₂ Rib.Rel L (flipAt L ε) := by
  rw [List.forall₂_iff_get]
  refine ⟨(length_flipAt L ε).symm, fun i h1 h2 => ?_⟩
  have := getD_flipAt L ε i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at this
  simp only [List.get_eq_getElem]
  rw [this]
  split_ifs
  · exact Rib.Rel.rev _
  · exact Rib.Rel.refl _


lemma relation_of_rel {a x y : Rib} (ha : a.Valid) (hx : Rib.Rel a x) (hy : Rib.Rel a y) :
    y = x ∨ y = Rib.rev x := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr (Rib.rev_rev ha).symm
  · exact Or.inl rfl

/-! ### The layer of a pair of members -/

/-- The entry at position `m` of the list. -/
def kEntry (L : List Rib) (m : ℕ) : Rib := L.getD m Rib.unit

/-- The weight of the product of the entries below position `m`. -/
def eW (L : List Rib) (m : ℕ) : ℕ := (Rib.prod (L.drop (m + 1))).w

/-- The births of a pair of members whose innermost differing entry is at position `m`. -/
noncomputable def Bset (L : List Rib) (m : ℕ) : Finset ℕ :=
  (births (kEntry L m).c (revCuts (kEntry L m).w (kEntry L m).c) ((kEntry L m).w - 1)).image
    (eW L m * ·)

lemma mem_nonpalPos {m : ℕ} : m ∈ nonpalPos L ↔ m < L.length ∧ Rib.rev (kEntry L m) ≠ kEntry L m := by
  simp [nonpalPos, kEntry]

lemma getD_flip_ne {ε ε' : Finset ℕ} (hε : ε ⊆ nonpalPos L) (hε' : ε' ⊆ nonpalPos L) {i : ℕ}
    (hi : i ∈ symmDiff ε ε') : (flipAt L ε).getD i Rib.unit ≠ (flipAt L ε').getD i Rib.unit := by
  rw [getD_flipAt, getD_flipAt]
  rcases Finset.mem_symmDiff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h : Rib.rev (L.getD i Rib.unit) ≠ L.getD i Rib.unit := (mem_nonpalPos.1 (hε h1)).2
    rw [if_pos h1, if_neg h2]
    exact h
  · have h : Rib.rev (L.getD i Rib.unit) ≠ L.getD i Rib.unit := (mem_nonpalPos.1 (hε' h1)).2
    rw [if_neg h2, if_pos h1]
    exact fun h' => h h'.symm

variable (hL : Rib.IsCanonicalList L)
include hL

lemma flip_canonical (ε : Finset ℕ) : Rib.IsCanonicalList (flipAt L ε) :=
  Rib.isCanonical_of_rel hL (forall₂_flipAt L ε)

lemma member_valid (ε : Finset ℕ) : (memberRib L ε).Valid :=
  Rib.prod_valid fun x hx => ((flip_canonical hL ε).1 x hx).1

omit hL in
lemma member_w (ε : Finset ℕ) : (memberRib L ε).w = (Rib.prod L).w :=
  (Rib.forall₂_rel_w (forall₂_flipAt L ε)).symm

lemma prod_valid : (Rib.prod L).Valid :=
  Rib.prod_valid fun x hx => (hL.1 x hx).1

lemma forall₂_flipAt_flipAt (ε ε' : Finset ℕ) :
    List.Forall₂ (fun a b => b = a ∨ b = Rib.rev a) (flipAt L ε) (flipAt L ε') := by
  rw [List.forall₂_iff_get]
  have h1 := (List.forall₂_iff_get.1 (forall₂_flipAt L ε))
  have h2 := (List.forall₂_iff_get.1 (forall₂_flipAt L ε'))
  refine ⟨by rw [length_flipAt, length_flipAt], fun i hi hi' => ?_⟩
  have hiL : i < L.length := by rwa [length_flipAt] at hi
  have hv : (L.get ⟨i, hiL⟩).Valid := (hL.1 _ (List.get_mem L ⟨i, hiL⟩)).1
  exact relation_of_rel hv (h1.2 i hiL hi) (h2.2 i hiL hi')

lemma member_G (ε ε' : Finset ℕ) :
    G (Rib.prod L).w (memberRib L ε).c = G (Rib.prod L).w (memberRib L ε').c := by
  have h := (SkewRibbonCuts.Assembly.main_iff_inventory (member_valid hL ε) (member_valid hL ε')
    (by rw [member_w, member_w]) (flip_canonical hL ε) rfl (flip_canonical hL ε') rfl).2
    (forall₂_flipAt_flipAt hL ε ε')
  rw [member_w ε, member_w ε'] at h
  exact h



lemma kEntry_valid {m : ℕ} (hm : m ∈ nonpalPos L) : (kEntry L m).Valid := by
  have hlt := (mem_nonpalPos.1 hm).1
  have : kEntry L m = L[m] := by simp [kEntry, List.getD_eq_getElem?_getD, hlt]
  rw [this]
  exact (hL.1 _ (List.getElem_mem hlt)).1

lemma layer_pair {ε ε' : Finset ℕ} (hε : ε ⊆ nonpalPos L) (hε' : ε' ⊆ nonpalPos L) (hne : ε ≠ ε') :
    (symmDiff ε ε').sup id ∈ nonpalPos L ∧
    births (memberRib L ε).c (memberRib L ε').c ((Rib.prod L).w - 1) =
      Bset L ((symmDiff ε ε').sup id) ∧
    ∀ t, eW L ((symmDiff ε ε').sup id) * (kEntry L ((symmDiff ε ε').sup id)).w - 1 ≤ t →
      t < (Rib.prod L).w → ∀ a ≤ t, ∀ b ≤ t,
        (Reach (births (memberRib L ε).c (memberRib L ε').c t) t a b ↔
          a ≡ b [MOD eW L ((symmDiff ε ε').sup id)]) := by
  -- the pair is distinct
  have hdiff : (symmDiff ε ε').Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hne (symmDiff_eq_bot.1 (by simpa using h))
  have hmne : memberRib L ε ≠ memberRib L ε' := by
    intro h
    have hlist := Rib.canonical_unique (flip_canonical hL ε) (flip_canonical hL ε') h
    obtain ⟨i, hi⟩ := hdiff
    exact getD_flip_ne hε hε' hi (by rw [hlist])
  obtain ⟨pre, pre', post, K, hLe, hLe', hKne, hbirths, -, hcls⟩ :=
    layer_canonical (member_valid hL ε) (member_valid hL ε') (by rw [member_w, member_w])
      (by rw [member_w ε, member_w ε']; exact member_G hL ε ε') hmne
      (flip_canonical hL ε) rfl (flip_canonical hL ε') rfl
  set q := pre.length with hq
  have hlen1 := congrArg List.length hLe
  have hlen2 := congrArg List.length hLe'
  simp only [length_flipAt, List.length_append, List.length_cons] at hlen1 hlen2
  have hpre' : pre'.length = q := by omega
  have hqε : (flipAt L ε).getD q Rib.unit = K := by
    rw [hLe]; exact getD_append_cons_self pre post K _
  have hqε' : (flipAt L ε').getD q Rib.unit = Rib.rev K := by
    rw [hLe']
    have := getD_append_cons_self pre' post (Rib.rev K) Rib.unit
    rwa [hpre'] at this
  have hgt : ∀ i, q < i → (flipAt L ε).getD i Rib.unit = (flipAt L ε').getD i Rib.unit := by
    intro i hi
    rw [hLe, hLe', getD_append_cons_gt pre post K _ hi, getD_append_cons_gt pre' post (Rib.rev K) _
      (by omega), hpre']
  have hqmem : q ∈ symmDiff ε ε' := by
    by_contra hcon
    have hiff : (q ∈ ε ↔ q ∈ ε') := by
      by_contra hn
      exact hcon (by rw [Finset.mem_symmDiff]; tauto)
    rw [getD_flipAt] at hqε hqε'
    apply hKne
    by_cases h : q ∈ ε
    · rw [if_pos h] at hqε; rw [if_pos (hiff.1 h)] at hqε'
      exact (hqε.symm.trans hqε').symm
    · rw [if_neg h] at hqε; rw [if_neg (fun h' => h (hiff.2 h'))] at hqε'
      exact hqε'.symm.trans hqε
  have hsup : (symmDiff ε ε').sup id = q := by
    refine le_antisymm (Finset.sup_le fun i hi => ?_) (Finset.le_sup (f := id) hqmem)
    by_contra hlt
    exact getD_flip_ne hε hε' hi (hgt i (by simpa using hlt))
  rw [hsup]
  have hqNP : q ∈ nonpalPos L := by
    rcases Finset.mem_symmDiff.1 hqmem with ⟨h, _⟩ | ⟨h, _⟩
    exacts [hε h, hε' h]
  have hK0 := kEntry_valid hL hqNP
  -- the entry `K` is `K₀` or its reversal
  have hKcase : K = kEntry L q ∨ K = Rib.rev (kEntry L q) := by
    rw [getD_flipAt] at hqε
    by_cases h : q ∈ ε
    · rw [if_pos h] at hqε; exact Or.inr hqε.symm
    · rw [if_neg h] at hqε; exact Or.inl hqε.symm
  have hKw : K.w = (kEntry L q).w := by
    rcases hKcase with rfl | rfl <;> rfl
  have hbc : births K.c (revCuts K.w K.c) (K.w - 1) =
      births (kEntry L q).c (revCuts (kEntry L q).w (kEntry L q).c) ((kEntry L q).w - 1) := by
    rcases hKcase with rfl | rfl
    · rfl
    · have hr : revCuts (Rib.rev (kEntry L q)).w (Rib.rev (kEntry L q)).c = (kEntry L q).c := by
        have := Rib.rev_rev hK0
        exact congrArg Rib.c this
      rw [hr]
      change births (revCuts _ _) (kEntry L q).c (_ - 1) = _
      exact births_comm _ _ _
  -- the weight of the common suffix
  have hpost : post = (flipAt L ε).drop (q + 1) := by
    rw [hLe, hq]
    simp [List.drop_append]
  have he : (Rib.prod post).w = eW L q := by
    rw [hpost]
    exact (Rib.forall₂_rel_w (List.forall₂_drop (q + 1) (forall₂_flipAt L ε))).symm
  refine ⟨hqNP, ?_, ?_⟩
  · rw [member_w] at hbirths
    rw [hbirths, hbc, he, Bset]
  · intro t ht1 ht2 a ha b hb
    rw [member_w] at hcls
    have := hcls t (by rw [he, hKw]; exact ht1) ht2 a ha b hb
    rwa [he] at this


/-! ### The relations of the levels and their nesting -/

open Classical in
/-- The component relation at the total `t` of the graph whose edge distances are the births of a
pair of members first differing at position `m`. -/
noncomputable def Gam (L : List Rib) (m t : ℕ) : ℕ → ℕ → Prop :=
  fun a b => Reach ((Bset L m).filter (· ≤ t)) t a b

omit hL in
lemma births_eq_filter {P Q B : Finset ℕ} {n t : ℕ} (ht : t ≤ n - 1)
    (hB : births P Q (n - 1) = B) : births P Q t = B.filter (· ≤ t) := by
  classical
  ext s
  rw [Finset.mem_filter, ← hB, mem_births_iff_le ht]

lemma finest_eq_gam {ε ε' : Finset ℕ} (hε : ε ⊆ nonpalPos L) (hε' : ε' ⊆ nonpalPos L)
    (hne : ε ≠ ε') {t : ℕ} (ht : t ≤ (Rib.prod L).w - 1) (a b : ℕ) :
    finest (memberRib L ε).c (memberRib L ε').c t a b ↔ Gam L ((symmDiff ε ε').sup id) t a b := by
  obtain ⟨-, hB, -⟩ := layer_pair hL hε hε' hne
  unfold finest Gam
  rw [births_eq_filter ht hB]

omit hL in
lemma eW_dvd {m m' : ℕ} (hm : m < L.length) (hlt : m' < m) :
    eW L m * (kEntry L m).w ∣ eW L m' := by
  have e1 : L.drop (m' + 1) = (L.drop (m' + 1)).take (m - (m' + 1)) ++ (kEntry L m :: L.drop (m + 1)) := by
    have h1 := List.take_append_drop (m - (m' + 1)) (L.drop (m' + 1))
    rw [List.drop_drop, show m' + 1 + (m - (m' + 1)) = m by omega,
      List.drop_eq_getElem_cons hm] at h1
    have h2 : kEntry L m = L[m] := by simp [kEntry, List.getD_eq_getElem?_getD, hm]
    rw [h2]
    exact h1.symm
  unfold eW
  rw [e1, Rib.prod_append]
  simp only [Rib.prod, Rib.comp_w]
  exact ⟨(Rib.prod ((L.drop (m' + 1)).take (m - (m' + 1)))).w, by ring⟩

lemma gam_iff_modEq {m : ℕ} (hm : m ∈ nonpalPos L) {t : ℕ}
    (ht1 : eW L m * (kEntry L m).w - 1 ≤ t) (ht2 : t < (Rib.prod L).w) {a b : ℕ} (ha : a ≤ t)
    (hb : b ≤ t) : Gam L m t a b ↔ a ≡ b [MOD eW L m] := by
  have hne : ({∅, {m}} : Finset (Finset ℕ)).card = 2 := by
    rw [Finset.card_pair]
    exact fun h => by simpa using congrArg (m ∈ ·) h.symm
  have hsub : ({m} : Finset ℕ) ⊆ nonpalPos L := by simpa using hm
  have hne' : (∅ : Finset ℕ) ≠ {m} := by simp
  have hsd : (symmDiff (∅ : Finset ℕ) {m}).sup id = m := by
    rw [show symmDiff (∅ : Finset ℕ) {m} = {m} from by ext x; simp [Finset.mem_symmDiff]]
    simp
  have hF := finest_eq_gam hL (Finset.empty_subset _) hsub hne' (t := t) (by omega) a b
  rw [hsd] at hF
  obtain ⟨-, -, hcls⟩ := layer_pair hL (Finset.empty_subset _) hsub hne'
  rw [hsd] at hcls
  rw [← hF]
  have := hcls t ht1 ht2 a ha b hb
  unfold finest
  exact this

omit hL in
lemma modEq_of_add_dvd {e c d x : ℕ} (hx : e ∣ x) (h : c + x = d) : c ≡ d [MOD e] := by
  obtain ⟨u, rfl⟩ := hx
  subst h
  exact (Nat.add_mul_mod_self_left c e u).symm

lemma eW_pos (m : ℕ) : 0 < eW L m :=
  (Rib.prod_valid fun x hx => (hL.1 x (List.mem_of_mem_drop hx)).1).1

lemma gam_mono {m' m : ℕ} (hm : m ∈ nonpalPos L) (hlt : m' < m) {t : ℕ}
    (ht : t < (Rib.prod L).w) {a b : ℕ} (h : Gam L m' t a b) : Gam L m t a b := by
  classical
  have hmL := (mem_nonpalPos.1 hm).1
  have hdvd := eW_dvd (L := L) hmL hlt
  unfold Gam at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hstep ih =>
    refine ih.trans ?_
    obtain ⟨hc, hd, δ, hδ, hcd⟩ := hstep
    obtain ⟨hδB, hδt⟩ := Finset.mem_filter.1 hδ
    obtain ⟨δ', hδ', rfl⟩ := Finset.mem_image.1 hδB
    have hδ1 := (births_subset hδ').1
    have hpos := eW_pos hL m'
    have hge : eW L m * (kEntry L m).w ≤ eW L m' * δ' :=
      (Nat.le_of_dvd hpos hdvd).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hdv : eW L m ∣ eW L m' * δ' :=
      Dvd.dvd.mul_right (Dvd.dvd.trans (Dvd.intro _ rfl) hdvd) _
    have hcd' : Gam L m t c d := by
      rw [gam_iff_modEq hL hm (by omega) ht hc hd]
      rcases hcd with h | h
      · exact modEq_of_add_dvd hdv (by simpa [Nat.mul_comm] using h)
      · exact (modEq_of_add_dvd hdv (by simpa [Nat.mul_comm] using h)).symm
    exact hcd'


/-! ### Labels at a level -/

omit hL in
lemma reach_of_sInf_eq {A : Finset ℕ} {t a a' : ℕ}
    (h : sInf {b | Reach A t a b} = sInf {b | Reach A t a' b}) : Reach A t a a' := by
  have hne : ∀ x, ({b | Reach A t x b} : Set ℕ).Nonempty := fun x => ⟨x, Relation.ReflTransGen.refl⟩
  have h1 : Reach A t a (sInf {b | Reach A t a b}) := Nat.sInf_mem (hne a)
  have h2 : Reach A t a' (sInf {b | Reach A t a' b}) := Nat.sInf_mem (hne a')
  rw [← h] at h2
  exact reach_trans h1 (reach_symm h2)

omit hL in
lemma sInf_eq_of_reach {A : Finset ℕ} {t a a' : ℕ} (h : Reach A t a a') :
    sInf {b | Reach A t a b} = sInf {b | Reach A t a' b} := by
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun hb => reach_trans (reach_symm h) hb, fun hb => reach_trans h hb⟩

/-- The label of a gap occurrence `(a, j)` at the level `k`: its length and the least element of the
class of its start in the graph of the level at the total `n - j`. -/
noncomputable def labF (L : List Rib) (n k : ℕ) (o : ℕ × ℕ) : ℕ × ℕ :=
  (o.2, if o.2 = 0 then 0 else sInf {b | Gam L k (n - o.2) o.1 b})

lemma labF_nest {n k k' : ℕ} (hn : 0 < n) (hn' : n = (Rib.prod L).w) (hk' : k' ∈ nonpalPos L)
    (hkk : k ≤ k') (o o' : ℕ × ℕ) (h : labF L n k o = labF L n k o') :
    labF L n k' o = labF L n k' o' := by
  have h2 : o.2 = o'.2 := congrArg Prod.fst h
  by_cases hj : o.2 = 0
  · simp [labF, hj, ← h2]
  · have hj' : o'.2 ≠ 0 := by rwa [← h2]
    simp only [labF, hj, hj', if_false, Prod.mk.injEq] at h ⊢
    refine ⟨h2, ?_⟩
    have h3 := h.2
    rw [← h2] at h3 ⊢
    rcases Nat.eq_or_lt_of_le hkk with rfl | hlt
    · exact h3
    · have hg := reach_of_sInf_eq h3
      have hg' := gam_mono hL hk' hlt (by omega : n - o.2 < (Rib.prod L).w) hg
      exact sInf_eq_of_reach hg'

omit hL in
lemma labelsBy_labF {P Q : Finset ℕ} {n m : ℕ} (hn : 0 < n)
    (hfin : ∀ t ≤ n - 1, ∀ a b, finest P Q t a b ↔ Gam L m t a b) {T : Finset ℕ}
    (hT : IsCutSet n T) : labelsBy (labF L n m) n T = labels P Q n T := by
  unfold labelsBy labels
  refine Multiset.map_congr rfl fun o ho => ?_
  have hg : IsGap n T o.1 o.2 := (mem_occs hT).1 ho
  have hj : o.2 ≠ 0 := by have := hg.1; omega
  have hjn : o.2 ≤ n := by
    obtain ⟨_, _, h2, _⟩ := hg
    rcases h2 with h | h
    · omega
    · have := (mem_Ioo.1 (hT h)).2; omega
  simp only [labF, hj, if_false, labelRep, Prod.mk.injEq, true_and]
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq]
  exact (hfin (n - o.2) (by omega) o.1 b).symm

end ActionLayer

end SkewRibbonCuts
