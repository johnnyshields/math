/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-!
# Deleting a clique from a vertex-transitive graph

In a finite connected vertex-transitive graph, the vertices left after deleting a clique are
connected.  This is the graph fact used in the proof of `lem:cyclic-separation`.
-/

namespace SkewExistenceAyb

open Relation

variable {V : Type*}

/-- Adjacency in the graph left after deleting the vertex set `C`. -/
def AvoidStep (G : SimpleGraph V) (C : Set V) (a b : V) : Prop := a ∉ C ∧ b ∉ C ∧ G.Adj a b

/-- A finite connected vertex-transitive graph stays connected after a clique is deleted. -/
theorem reflTransGen_avoidStep_of_isClique [Finite V] (G : SimpleGraph V) (hconn : G.Preconnected)
    (htrans : ∀ v w, ∃ φ : G ≃g G, φ v = w) {C : Set V} (hC : G.IsClique C) {x y : V}
    (hx : x ∉ C) (hy : y ∉ C) : ReflTransGen (AvoidStep G C) x y := by
  classical
  by_contra hxy
  have hsymm : ∀ (D : Set V) a b, ReflTransGen (AvoidStep G D) a b →
      ReflTransGen (AvoidStep G D) b a := fun D a b h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.head ⟨h.2.1, h.1, h.2.2.symm⟩
  -- separating cliques of least size
  set Sep : Set V → Prop := fun D => G.IsClique D ∧ ∃ a b, a ∉ D ∧ b ∉ D ∧
    ¬ReflTransGen (AvoidStep G D) a b with hSep
  have hex : ∃ n, ∃ D, Sep D ∧ D.ncard = n := ⟨_, C, ⟨hC, x, y, hx, hy, hxy⟩, rfl⟩
  set n := Nat.find hex with hn
  have hmin : ∀ D, Sep D → n ≤ D.ncard := fun D hD => Nat.find_min' hex ⟨D, hD, rfl⟩
  -- a smallest component among them
  have hex2 : ∃ k, ∃ D a, Sep D ∧ D.ncard = n ∧ a ∉ D ∧
      {w | ReflTransGen (AvoidStep G D) a w}.ncard = k := by
    obtain ⟨D, hD, hcard⟩ := Nat.find_spec hex
    obtain ⟨-, a, -, ha, -⟩ := hD.imp id id
    exact ⟨_, D, a, hD, hcard, ha, rfl⟩
  obtain ⟨D, a, hD, hcard, ha, hk⟩ := Nat.find_spec hex2
  set A0 := {w | ReflTransGen (AvoidStep G D) a w} with hA0
  have hsm : ∀ D' a', Sep D' → D'.ncard = n → a' ∉ D' →
      A0.ncard ≤ {w | ReflTransGen (AvoidStep G D') a' w}.ncard := fun D' a' h1 h2 h3 => by
    rw [hk]
    exact Nat.find_min' hex2 ⟨D', a', h1, h2, h3, rfl⟩
  obtain ⟨hDc, p, p', hp, hp', hpp⟩ := hD
  have hD : Sep D := ⟨hDc, p, p', hp, hp', hpp⟩
  obtain ⟨b, hbD, hab⟩ : ∃ b, b ∉ D ∧ ¬ReflTransGen (AvoidStep G D) a b := by
    by_cases h : ReflTransGen (AvoidStep G D) a p
    · exact ⟨p', hp', fun k => hpp ((hsymm _ _ _ h).trans k)⟩
    · exact ⟨p, hp, h⟩
  -- every vertex of `D` has a neighbor in every component
  have hnbr : ∀ c ∈ D, ∀ z, z ∉ D → ∃ w, ReflTransGen (AvoidStep G D) z w ∧ G.Adj c w := by
    intro c hc z hz
    by_contra hno
    push Not at hno
    have hstay : ∀ w, ReflTransGen (AvoidStep G (D \ {c})) z w →
        ReflTransGen (AvoidStep G D) z w := by
      intro w h
      induction h with
      | refl => exact .refl
      | @tail u w _ h ih =>
        have hwD : w ∉ D := by
          intro hw
          have hwc : w = c := by_contra fun e => h.2.1 ⟨hw, e⟩
          exact hno u ih (hwc ▸ h.2.2.symm)
        have huD : u ∉ D := by
          cases ih.cases_tail with
          | inl e => exact e ▸ hz
          | inr e => exact e.choose_spec.2.2.1
        exact ih.tail ⟨huD, hwD, h.2.2⟩
    obtain ⟨z', hz'D, hzz'⟩ : ∃ z', z' ∉ D ∧ ¬ReflTransGen (AvoidStep G D) z z' := by
      by_cases h : ReflTransGen (AvoidStep G D) z p
      · exact ⟨p', hp', fun k => hpp ((hsymm _ _ _ h).trans k)⟩
      · exact ⟨p, hp, h⟩
    have hsep' : Sep (D \ {c}) := ⟨hDc.subset Set.sdiff_subset, z, z', fun h => hz h.1,
      fun h => hz'D h.1, fun h => hzz' (hstay _ h)⟩
    have h1 := hmin _ hsep'
    have h2 := Set.ncard_sdiff_singleton_lt_of_mem hc (Set.toFinite D)
    omega
  obtain ⟨c0, hc0⟩ : D.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    refine hpp ?_
    have h := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hconn p p')
    exact ReflTransGen.mono (fun u v h => show AvoidStep G D u v from
      ⟨by simp [he], by simp [he], h⟩) _ _ h
  -- translate `D` into the smallest component
  obtain ⟨φ, hφ⟩ := htrans c0 a
  set D' := φ '' D with hD'
  have haD' : a ∈ D' := ⟨c0, hc0, hφ⟩
  have hD'c : G.IsClique D' := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact φ.map_adj_iff.2 (hDc hu hv fun e => huv (congrArg φ e))
  have hD'card : D'.ncard = n := by
    rw [hD', Set.ncard_image_of_injective _ φ.injective, hcard]
  have hD'sep : Sep D' := by
    have himg : ∀ w, w ∉ D' ↔ φ.symm w ∉ D := fun w => by
      refine not_congr ⟨?_, fun h => ⟨_, h, φ.apply_symm_apply w⟩⟩
      rintro ⟨u, hu, rfl⟩
      rwa [φ.symm_apply_apply]
    have hback : ∀ u v, ReflTransGen (AvoidStep G D') u v →
        ReflTransGen (AvoidStep G D) (φ.symm u) (φ.symm v) := fun u v h =>
      h.lift φ.symm fun c d hcd =>
        ⟨(himg c).1 hcd.1, (himg d).1 hcd.2.1, φ.symm.map_adj_iff.2 hcd.2.2⟩
    refine ⟨hD'c, φ p, φ p', (himg _).2 (by rwa [φ.symm_apply_apply]),
      (himg _).2 (by rwa [φ.symm_apply_apply]), fun h => hpp ?_⟩
    simpa only [φ.symm_apply_apply] using hback _ _ h
  -- `D'` lies in `D` together with the component of `a`
  have hD'sub : ∀ w ∈ D', w ∉ D → w ∈ A0 := fun w hw hwD => by
    rcases eq_or_ne a w with rfl | hne
    · exact .refl
    exact .single ⟨ha, hwD, hD'c haD' hw hne⟩
  obtain ⟨c, hcD, hcD'⟩ : ∃ c, c ∈ D ∧ c ∉ D' := by
    by_contra h
    push Not at h
    have : D = D' := Set.eq_of_subset_of_ncard_le h (by rw [hD'card, hcard]) (Set.toFinite _)
    exact ha (this ▸ haD')
  have hreach : ∀ w, w ∉ D' → w ∉ A0 → ReflTransGen (AvoidStep G D') c w := by
    intro w hwD' hwA
    by_cases hwD : w ∈ D
    · rcases eq_or_ne c w with rfl | hne
      · exact .refl
      exact .single ⟨hcD', hwD', hDc hcD hwD hne⟩
    obtain ⟨v, hwv, hcv⟩ := hnbr c hcD w hwD
    have hout : ∀ u, ReflTransGen (AvoidStep G D) w u → u ∉ D ∧ u ∉ D' := by
      intro u h
      have huD : u ∉ D := by
        cases h.cases_tail with
        | inl e => exact e ▸ hwD
        | inr e => exact e.choose_spec.2.2.1
      exact ⟨huD, fun hu => hwA ((hD'sub u hu huD).trans (hsymm _ _ _ h))⟩
    have hpath : ∀ u, ReflTransGen (AvoidStep G D) w u → ReflTransGen (AvoidStep G D') w u := by
      intro u h
      induction h with
      | refl => exact .refl
      | @tail u1 u2 h1 h2 ih => exact ih.tail ⟨(hout _ h1).2, (hout _ (h1.tail h2)).2, h2.2.2⟩
    exact (ReflTransGen.single ⟨hcD', (hout v hwv).2, hcv⟩).trans (hsymm _ _ _ (hpath v hwv))
  -- another component of `G` minus `D'` is strictly smaller
  obtain ⟨z, hzD', hcz⟩ : ∃ z, z ∉ D' ∧ ¬ReflTransGen (AvoidStep G D') c z := by
    obtain ⟨-, u, v, hu, hv, huv⟩ := hD'sep
    by_cases h : ReflTransGen (AvoidStep G D') c u
    · exact ⟨v, hv, fun k => huv ((hsymm _ _ _ h).trans k)⟩
    · exact ⟨u, hu, h⟩
  have hsub : {w | ReflTransGen (AvoidStep G D') z w} ⊂ A0 := by
    refine (Set.ssubset_iff_of_subset fun w (hw : ReflTransGen _ z w) => ?_).2
      ⟨a, .refl, fun h => ?_⟩
    · have hwD' : w ∉ D' := by
        cases hw.cases_tail with
        | inl e => exact e ▸ hzD'
        | inr e => exact e.choose_spec.2.2.1
      by_contra hwA
      exact hcz ((hreach w hwD' hwA).trans (hsymm _ _ _ hw))
    · have : a ∉ D' := by
        cases ReflTransGen.cases_tail h with
        | inl e => exact e ▸ hzD'
        | inr e => exact e.choose_spec.2.2.1
      exact this haD'
  have h1 := hsm D' z hD'sep hD'card hzD'
  have h2 := Set.ncard_lt_ncard hsub (Set.toFinite _)
  omega

end SkewExistenceAyb
