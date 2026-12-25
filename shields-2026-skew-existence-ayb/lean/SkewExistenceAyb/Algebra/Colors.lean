/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# A signed addition rule: two colors

`lem:colors`: two symmetric, disjoint, separately generating sets `X`, `Y` of nonzero elements of
a finite abelian group with `X + Y ⊆ X ∪ Y` leave a complement generating a proper subgroup, and
each coset outside it has a single color.

The first assertion rests on the fact that an edge coloring of a complete graph with three colors
and no three-colored triangle has a disconnected color graph.

The group is any nontrivial finite abelian group; cyclicity is not used.
-/

namespace SkewExistenceAyb

open Finset

variable {V : Type*}

/-- `S` is separated from the rest of `W` in color `i`: it is a nonempty proper part of `W` with
no edge of color `i` leaving it. -/
def IsColorCut (c : V → V → Fin 3) (W S : Finset V) (i : Fin 3) : Prop :=
  S ⊆ W ∧ S.Nonempty ∧ (∃ w ∈ W, w ∉ S) ∧ ∀ a ∈ S, ∀ b ∈ W, b ∉ S → c a b ≠ i

/-- A complete graph on at least two vertices, edge colored with three colors without a
three-colored triangle, has a color whose graph is disconnected. -/
theorem exists_isColorCut (c : V → V → Fin 3) (hsymm : ∀ a b, c a b = c b a)
    (htri : ∀ u v w, u ≠ v → v ≠ w → u ≠ w → c u v = c v w ∨ c v w = c u w ∨ c u v = c u w)
    (W : Finset V) (hW : 1 < W.card) : ∃ S i, IsColorCut c W S i := by
  classical
  induction hn : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    rcases eq_or_lt_of_le (show 2 ≤ W.card by omega) with h2 | h3
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2.symm
      obtain ⟨i, hi⟩ : ∃ i, i ≠ c a b := exists_ne _
      refine ⟨{a}, i, by simp, singleton_nonempty a, ⟨b, by simp, by simpa using hab.symm⟩,
        fun x hx y hy hyx => ?_⟩
      rw [mem_singleton] at hx hyx
      rw [mem_insert, mem_singleton] at hy
      rw [hx, hy.resolve_left hyx]
      exact hi.symm
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < W.card by omega)
    set W' := W.erase v with hW'
    have hcard : W'.card = W.card - 1 := card_erase_of_mem hv
    obtain ⟨S, i, hSW, ⟨s, hs⟩, ⟨s', hs', hs'S⟩, hcut⟩ :=
      ih W'.card (by omega) W' (by omega) rfl
    by_contra hcon
    push Not at hcon
    -- components of color `i` after deleting `v`
    set step : V → V → Prop := fun a b => a ∈ W' ∧ b ∈ W' ∧ c a b = i with hstep
    set R := Relation.ReflTransGen step with hR
    have hRsymm : ∀ a b, R a b → R b a := fun a b h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ h ih' => exact ih'.head ⟨h.2.1, h.1, by rw [hsymm]; exact h.2.2⟩
    have hRmem : ∀ a b, a ∈ W' → R a b → b ∈ W' := fun a b ha h => by
      induction h with
      | refl => exact ha
      | tail _ h _ => exact h.2.1
    have hsep : ∃ x ∈ W', ∃ y ∈ W', ¬R x y := by
      refine ⟨s, hSW hs, s', hs', fun h => hs'S ?_⟩
      have : ∀ y, R s y → y ∈ S := fun y h => by
        induction h with
        | refl => exact hs
        | tail _ h ih' => exact by_contra fun hc => hcut _ ih' _ h.2.1 hc h.2.2
      exact this _ h
    -- between two components the color is constant
    have hne : ∀ a b, a ∈ W' → b ∈ W' → ¬R a b → a ≠ b ∧ c a b ≠ i := fun a b ha hb h =>
      ⟨fun e => h (e ▸ Relation.ReflTransGen.refl), fun hc => h (.single ⟨ha, hb, hc⟩)⟩
    have hconstl : ∀ a a' b, a ∈ W' → b ∈ W' → R a a' → ¬R a b → c a' b = c a b := by
      intro a a' b ha hb h hab
      induction h with
      | refl => rfl
      | @tail x y hx h ih' =>
        have hay : R a y := hx.tail h
        have hxb : ¬R x b := fun k => hab (hx.trans k)
        have hyb : ¬R y b := fun k => hab (hay.trans k)
        obtain ⟨hxbne, hxbi⟩ := hne x b h.1 hb hxb
        obtain ⟨hybne, hybi⟩ := hne y b h.2.1 hb hyb
        rw [← ih']
        rcases eq_or_ne x y with e | e
        · rw [e]
        rcases htri x y b e hybne hxbne with k | k | k
        · exact absurd (h.2.2 ▸ k).symm hybi
        · exact k
        · exact absurd (h.2.2 ▸ k).symm hxbi
    have hconst : ∀ a a' b b', a ∈ W' → b ∈ W' → R a a' → R b b' → ¬R a b → c a' b' = c a b := by
      intro a a' b b' ha hb haa hbb hab
      have ha'b : ¬R a' b := fun k => hab (haa.trans k)
      rw [hsymm a' b', hconstl b b' a' hb (hRmem a a' ha haa) hbb
        (fun k => ha'b (hRsymm _ _ k)), hsymm b a', hconstl a a' b ha hb haa hab]
    -- every color leaves every nonempty proper part
    have hout : ∀ x ∈ W', (∃ y ∈ W', ¬R x y) → ∃ a ∈ W', R x a ∧ c a v = i := by
      intro x hx ⟨y, hy, hxy⟩
      classical
      set T := W'.filter (R x) with hT
      have hxT : x ∈ T := mem_filter.2 ⟨hx, Relation.ReflTransGen.refl⟩
      have hTW : T ⊆ W := (filter_subset _ _).trans (erase_subset _ _)
      have := hcon T i
      simp only [IsColorCut, not_and, not_forall] at this
      obtain ⟨a, ha, b, hb, hbT, hab⟩ := this hTW ⟨x, hxT⟩
        ⟨y, mem_of_mem_erase hy, fun k => hxy (mem_filter.1 k).2⟩
      rw [not_ne_iff] at hab
      rw [mem_filter] at ha
      rcases eq_or_ne b v with rfl | hbv
      · exact ⟨a, ha.1, ha.2, hab⟩
      have hbW' : b ∈ W' := mem_erase.2 ⟨hbv, hb⟩
      exact absurd (mem_filter.2 ⟨hbW', ha.2.tail ⟨ha.1, hbW', hab⟩⟩) hbT
    have hedge : ∀ j, ∃ w ∈ W', c v w = j := by
      intro j
      have := hcon {v} j
      simp only [IsColorCut, not_and, not_forall] at this
      obtain ⟨a, ha, b, hb, hbv, hab⟩ := this (by simpa using hv) (singleton_nonempty v)
        ⟨s, mem_of_mem_erase (hSW hs), by simpa using (mem_erase.1 (hSW hs)).1⟩
      rw [mem_singleton] at ha hbv
      exact ⟨b, mem_erase.2 ⟨hbv, hb⟩, ha ▸ not_ne_iff.1 hab⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := exists_ne _
    have third : ∀ p q : Fin 3, ∃ r, r ≠ p ∧ r ≠ q := by decide
    obtain ⟨k, hki, hkj⟩ := third i j
    obtain ⟨w, hw, hwj⟩ := hedge j
    obtain ⟨b, hb, hbk⟩ := hedge k
    have hvne : ∀ x ∈ W', v ≠ x := fun x hx e => (mem_erase.1 hx).1 e.symm
    have hsepw : ∀ x ∈ W', ∃ y ∈ W', ¬R x y := by
      intro x _
      obtain ⟨p, hp, q, hq, hpq⟩ := hsep
      by_cases h : R x p
      · exact ⟨q, hq, fun k => hpq ((hRsymm _ _ h).trans k)⟩
      · exact ⟨p, hp, h⟩
    -- from the component of `w` every other component is reached in color `j`
    have hstar : ∀ u ∈ W', ¬R w u → ∀ a a', R w a → R u a' → c a a' = j := by
      intro u hu hwu a a' ha ha'
      obtain ⟨g, hg, hug, hgv⟩ := hout u hu (hsepw u hu)
      have hwg : ¬R w g := fun h => hwu (h.trans (hRsymm _ _ hug))
      obtain ⟨hwgne, hwgi⟩ := hne w g hw hg hwg
      have hvg : c v g = i := by rw [hsymm]; exact hgv
      have hcwg : c w g = j := by
        rcases htri v w g (hvne w hw) hwgne (hvne g hg) with h | h | h
        · rw [← h, hwj]
        · exact absurd (h.trans hvg) hwgi
        · exact absurd (hwj.symm.trans (h.trans hvg)) hj
      rw [hconst w a u a' hw hu ha ha' hwu, ← hconst w w u g hw hu .refl hug hwu, hcwg]
    have hrainbow : ∀ x y, x ∈ W' → y ∈ W' → x ≠ y → c v x = k → c v y = i → c x y = j →
        False := by
      intro x y hx hy hxy h1 h2 h3
      rcases htri v x y (hvne x hx) hxy (hvne y hy) with h | h | h
      · rw [h1, h3] at h
        exact hkj h
      · rw [h3, h2] at h
        exact hj h
      · rw [h1, h2] at h
        exact hki h
    by_cases hwb : R w b
    · obtain ⟨u, hu, hwu⟩ := hsepw w hw
      obtain ⟨g, hg, hug, hgv⟩ := hout u hu (hsepw u hu)
      have hbg := hstar u hu hwu b g hwb hug
      have hwg : ¬R w g := fun h => hwu (h.trans (hRsymm _ _ hug))
      exact hrainbow b g hb hg (fun e => hwg (e ▸ hwb)) hbk (by rw [hsymm]; exact hgv) hbg
    · obtain ⟨g, hg, hwg, hgv⟩ := hout w hw (hsepw w hw)
      have hgb := hstar b hb hwb g b hwg .refl
      exact hrainbow b g hb hg (fun e => hwb (e ▸ hwg)) hbk (by rw [hsymm]; exact hgv)
        (by rw [hsymm]; exact hgb)

variable {G : Type*} [AddCommGroup G]

/-- A set of translations preserving a predicate outside a subgroup `K`, itself inside `K`,
extends to the subgroup it generates. -/
theorem iff_add_of_mem_closure [Finite G] {K : AddSubgroup G} {S : Set G} (hS : S ⊆ K)
    {P : G → Prop} (h : ∀ g ∉ K, ∀ z ∈ S, P (g + z) ↔ P g) (g : G) (hg : g ∉ K) (k : G)
    (hk : k ∈ AddSubgroup.closure S) : P (g + k) ↔ P g := by
  rw [← AddSubgroup.mem_toAddSubmonoid,
    AddSubgroup.closure_toAddSubmonoid_of_isOfFinAddOrder fun _ _ => isOfFinAddOrder_of_finite _]
    at hk
  have key : k ∈ K ∧ ∀ g ∉ K, P (g + k) ↔ P g := by
    induction hk using AddSubmonoid.closure_induction with
    | mem z hz => exact ⟨hS hz, fun g hg => h g hg z hz⟩
    | zero => exact ⟨K.zero_mem, fun g _ => by rw [add_zero]⟩
    | add x y _ _ hx hy =>
      refine ⟨K.add_mem hx.1 hy.1, fun g hg => ?_⟩
      have : g + x ∉ K := fun c => hg (by simpa using K.sub_mem c hx.1)
      rw [← add_assoc, hy.2 _ this, hx.2 g hg]
  exact key.2 g hg

/-- **`lem:colors`**.  The paper's assumption that neither set contains `0` is not needed. -/
theorem colors [Finite G] [Nontrivial G] {X Y : Set G} (hX : ∀ x ∈ X, -x ∈ X) (hY : ∀ y ∈ Y, -y ∈ Y) (hdisj : Disjoint X Y)
    (hgX : AddSubgroup.closure X = ⊤) (hgY : AddSubgroup.closure Y = ⊤)
    (hadd : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ X ∪ Y) :
    AddSubgroup.closure (X ∪ Y)ᶜ ≠ ⊤ ∧
      ∀ g ∉ AddSubgroup.closure (X ∪ Y)ᶜ, ∀ k ∈ AddSubgroup.closure (X ∪ Y)ᶜ,
        (g + k ∈ X ↔ g ∈ X) ∧ (g + k ∈ Y ↔ g ∈ Y) := by
  classical
  have := Fintype.ofFinite G
  set K := AddSubgroup.closure (X ∪ Y)ᶜ with hK
  have hcol : ∀ g ∉ K, g ∈ X ∪ Y := fun g hg => by_contra fun c => hg (AddSubgroup.subset_closure c)
  have hnegX : ∀ x, -x ∈ X ↔ x ∈ X := fun x => ⟨fun h => neg_neg x ▸ hX _ h, hX x⟩
  have hnegY : ∀ y, -y ∈ Y ↔ y ∈ Y := fun y => ⟨fun h => neg_neg y ▸ hY _ h, hY y⟩
  -- a gray translation preserves the color outside `K`
  have hgray : ∀ g ∉ K, ∀ z ∈ (X ∪ Y)ᶜ, (g + z ∈ X ↔ g ∈ X) ∧ (g + z ∈ Y ↔ g ∈ Y) := by
    intro g hg z hz
    have hzK : z ∈ K := AddSubgroup.subset_closure hz
    have hgz : g + z ∉ K := fun c => hg (by simpa using K.sub_mem c hzK)
    have nxy : ∀ u v, u + v = z → u ∈ X → v ∈ Y → False := fun u v e hu hv =>
      hz (e ▸ hadd u hu v hv)
    have h1 : g ∈ X → g + z ∉ Y := fun h c =>
      nxy (-g) (g + z) (by abel) (hX _ h) c
    have h2 : g ∈ Y → g + z ∉ X := fun h c =>
      nxy (g + z) (-g) (by abel) c (hY _ h)
    have hx : ∀ u, u ∈ X → u ∉ Y := fun u hu => Set.disjoint_left.1 hdisj hu
    rcases hcol g hg with a | a <;> rcases hcol _ hgz with b | b
    · exact ⟨iff_of_true b a, iff_of_false (hx _ b) (hx _ a)⟩
    · exact absurd b (h1 a)
    · exact absurd b (h2 a)
    · exact ⟨iff_of_false (fun c => hx _ c b) (fun c => hx _ c a), iff_of_true b a⟩
  have hcoset : ∀ g ∉ K, ∀ k ∈ K, (g + k ∈ X ↔ g ∈ X) ∧ (g + k ∈ Y ↔ g ∈ Y) := by
    intro g hg k hk
    exact ⟨iff_add_of_mem_closure (P := (· ∈ X)) AddSubgroup.subset_closure
        (fun g hg z hz => (hgray g hg z hz).1) g hg k hk,
      iff_add_of_mem_closure (P := (· ∈ Y)) AddSubgroup.subset_closure
        (fun g hg z hz => (hgray g hg z hz).2) g hg k hk⟩
  refine ⟨fun htop => ?_, hcoset⟩
  -- the three color graphs of differences are connected
  set c : G → G → Fin 3 := fun a b => if a - b ∈ X then 0 else if a - b ∈ Y then 1 else 2 with hc
  have hsymm : ∀ a b, c a b = c b a := fun a b => by
    simp only [hc, show b - a = -(a - b) by abel, hnegX, hnegY]
  have htri : ∀ u v w : G, u ≠ v → v ≠ w → u ≠ w →
      c u v = c v w ∨ c v w = c u w ∨ c u v = c u w := by
    intro u v w _ _ _
    have e : u - w = (u - v) + (v - w) := by abel
    set col : G → Fin 3 := fun z => if z ∈ X then 0 else if z ∈ Y then 1 else 2 with hcol'
    have c0 : ∀ z, col z = 0 → z ∈ X := fun z h => by
      simp only [hcol'] at h
      split_ifs at h with h1 h2
      exacts [h1, absurd h (by decide), absurd h (by decide)]
    have c1 : ∀ z, col z = 1 → z ∈ Y := fun z h => by
      simp only [hcol'] at h
      split_ifs at h with h1 h2
      exacts [absurd h (by decide), h2, absurd h (by decide)]
    have c2 : ∀ z, col z = 2 → z ∉ X ∪ Y := fun z h => by
      simp only [hcol'] at h
      split_ifs at h with h1 h2
      exacts [absurd h (by decide), absurd h (by decide), fun k => k.elim h1 h2]
    have perm : ∀ p q r : Fin 3, ¬(p = q ∨ q = r ∨ p = r) →
        (p = 0 ∧ q = 1 ∧ r = 2) ∨ (p = 1 ∧ q = 0 ∧ r = 2) ∨ (p = 0 ∧ q = 2 ∧ r = 1) ∨
        (p = 2 ∧ q = 0 ∧ r = 1) ∨ (p = 1 ∧ q = 2 ∧ r = 0) ∨ (p = 2 ∧ q = 1 ∧ r = 0) := by
      decide
    change col (u - v) = col (v - w) ∨ col (v - w) = col (u - w) ∨ col (u - v) = col (u - w)
    by_contra hn
    set p := u - v with hp
    set q := v - w with hq
    set r := u - w with hr
    rcases perm _ _ _ hn with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact c2 _ h3 (e ▸ hadd _ (c0 _ h1) _ (c1 _ h2))
    · exact c2 _ h3 (by rw [e, add_comm]; exact hadd _ (c0 _ h2) _ (c1 _ h1))
    · refine c2 _ h2 ?_
      have := hadd _ (hX _ (c0 _ h1)) _ (c1 _ h3)
      rwa [e, neg_add_cancel_left] at this
    · refine c2 _ h1 ?_
      have := hadd _ (hX _ (c0 _ h2)) _ (c1 _ h3)
      rwa [e, add_comm p, neg_add_cancel_left] at this
    · refine c2 _ h2 ?_
      have := hadd _ (c0 _ h3) _ (hY _ (c1 _ h1))
      rwa [e, add_comm, neg_add_cancel_left] at this
    · refine c2 _ h1 ?_
      have := hadd _ (c0 _ h3) _ (hY _ (c1 _ h2))
      rwa [e, add_neg_cancel_right] at this
  obtain ⟨S, i, -, ⟨s, hs⟩, ⟨w, -, hw⟩, hcut⟩ :=
    exists_isColorCut c hsymm htri univ (by rw [card_univ]; exact Fintype.one_lt_card)
  have hgen : ∀ T : Set G, AddSubgroup.closure T = ⊤ → (∀ z ∈ T, ∀ a, c (a + z) a = i) →
      False := by
    intro T hT hcol'
    have hinv : ∀ z ∈ T, ∀ a ∈ S, a + z ∈ S := fun z hz a ha => by_contra fun hn =>
      hcut a ha (a + z) (mem_univ _) hn (by rw [hsymm]; exact hcol' z hz a)
    have hall : ∀ z, z ∈ AddSubgroup.closure T → ∀ a ∈ S, a + z ∈ S := by
      intro z hz
      rw [← AddSubgroup.mem_toAddSubmonoid,
        AddSubgroup.closure_toAddSubmonoid_of_isOfFinAddOrder
          fun _ _ => isOfFinAddOrder_of_finite _] at hz
      induction hz using AddSubmonoid.closure_induction with
      | mem z hz => exact hinv z hz
      | zero => simp
      | add x y _ _ hx hy => exact fun a ha => add_assoc a x y ▸ hy _ (hx a ha)
    have := hall (w - s) (hT ▸ AddSubgroup.mem_top _) s hs
    rw [add_sub_cancel] at this
    exact hw this
  have h3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases h3 i with rfl | rfl | rfl
  · exact hgen X hgX fun z hz a => by simp only [hc, add_sub_cancel_left, ite_eq_left hz]
  · refine hgen Y hgY fun z hz a => ?_
    have hzX : z ∉ X := fun h => Set.disjoint_left.1 hdisj h hz
    simp only [hc, add_sub_cancel_left, ite_eq_right hzX, ite_eq_left hz]
  · refine hgen (X ∪ Y)ᶜ htop fun z hz a => ?_
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hz
    simp only [hc, add_sub_cancel_left, ite_eq_right hz.1, ite_eq_right hz.2]

end SkewExistenceAyb
