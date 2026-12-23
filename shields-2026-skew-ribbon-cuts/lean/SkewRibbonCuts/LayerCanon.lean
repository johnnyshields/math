/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Layer
import SkewRibbonCuts.Assembly

/-!
# `prop:layer` for canonical lists

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `prop:layer`, in terms of the canonical lists of
`SkewRibbonAYB` (`Rib.IsCanonicalList`, `Rib.prod`).

Two Schur-equivalent ribbons have canonical lists with corresponding entries equal or reversed
(`SkewRibbonCuts.Assembly.main_iff_inventory`).  The innermost differing entries are `K` and
`K*`, with the same suffix `S` below them.  An atomic nonpalindromic ribbon `K` has no common
inner weight with `K*` above one (`commonInnerWeight_one_of_atomic`), so `layer_abstract` applies to
`F = (A ∘ K) ∘ S`, `G = (A' ∘ K*) ∘ S`.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset SkewRibbonAYB

/-- A word with every interior bit set, or with none, is palindromic. -/
lemma revCuts_eq_of_flat {k : ℕ} {S : Finset ℕ} (hS : IsCutSet k S)
    (h : (∀ x, 0 < x → x < k → x ∈ S) ∨ (∀ x, x ∉ S)) : revCuts k S = S := by
  refine (revCuts_eq_iff hS).2 fun i hi0 hik => ?_
  rcases h with h | h
  · exact ⟨fun _ => h _ (by omega) (by omega), fun _ => h _ hi0 hik⟩
  · exact ⟨fun hh => absurd hh (h _), fun hh => absurd hh (h _)⟩

/-- An atomic nonpalindromic ribbon has no common inner weight with its reversal above one. -/
lemma commonInnerWeight_one_of_atomic {K : Rib} (hK : K.Valid) (hnu : ¬ K.IsUnit)
    (hat : K.IsAtomic) (hne : Rib.rev K ≠ K) :
    commonInnerWeight K.w K.c (revCuts K.w K.c) = 1 := by
  have hk2 := Rib.two_le_w hK hnu
  have hk0 : 0 < K.w := hK.1
  have hK'c := revCuts_isCutSet hK.2
  have hKG : G K.w K.c = G K.w (revCuts K.w K.c) := (G_revCuts K.w K.c hK.2).symm
  obtain ⟨hci, -, -⟩ := residues_main hk0 hK.2 hK'c hKG
  set d := commonInnerWeight K.w K.c (revCuts K.w K.c) with hd
  obtain ⟨hd0, hdk, A, A', E, hA, hA', hE, hKA, hKA'⟩ := hci
  by_contra hd1
  have hpal : revCuts K.w K.c = K.c → False := fun h => hne (Rib.ext rfl h)
  by_cases hdeq : d = K.w
  · -- `d = k`: the words agree off the grid, so `K = K*`
    have hbits := (commonInner_iff hK.2 hK'c hd0 hdk).1 ⟨hd0, hdk, A, A', E, hA, hA', hE, hKA, hKA'⟩
    apply hpal
    ext x
    by_cases hx : 0 < x ∧ x < K.w
    · have hnd : ¬ d ∣ x := by
        rw [hdeq]; exact Nat.not_dvd_of_pos_of_lt hx.1 hx.2
      exact (hbits.agree x hx.1 hx.2 hnd).symm
    · constructor
      · intro h; exact absurd (Finset.mem_Ioo.mp (hK'c h)) hx
      · intro h; exact absurd (Finset.mem_Ioo.mp (hK.2 h)) hx
  · have hdlt : d < K.w := lt_of_le_of_ne (Nat.le_of_dvd hk0 hdk) hdeq
    obtain ⟨m, hm⟩ := hdk
    have hmn : K.w / d = m := by rw [hm]; exact Nat.mul_div_cancel_left _ hd0
    rw [hmn] at hA hKA
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; simp at hm; omega)
    have hfac : Rib.IsFactorization K ⟨m, A⟩ ⟨d, E⟩ := by
      refine ⟨⟨hm0, hA⟩, ⟨hd0, hE⟩, ?_⟩
      refine Rib.ext ?_ ?_
      · change m * d = K.w
        rw [hm, Nat.mul_comm]
      · change compCuts m A d E = K.c
        exact hKA.symm
    have htriv := hat _ _ hfac
    rcases htriv with h | h | ⟨hr1, hr2⟩ | ⟨hc1, hc2⟩
    · -- outer is the unit: `d = k`
      have : m = 1 := h
      subst this
      omega
    · have : d = 1 := h
      exact hd1 this
    · apply hpal
      have hAe : A = ∅ := hr1
      have hEe : E = ∅ := hr2
      refine revCuts_eq_of_flat hK.2 (Or.inr fun x hx => ?_)
      rw [hKA, hAe, hEe] at hx
      simp [compCuts] at hx
    · apply hpal
      have hAe : A = Finset.Ioo 0 m := hc1
      have hEe : E = Finset.Ioo 0 d := hc2
      refine revCuts_eq_of_flat hK.2 (Or.inl fun x hx0 hxk => ?_)
      rw [hKA]
      by_cases hdx : d ∣ x
      · obtain ⟨y, rfl⟩ := hdx
        have hy : y ∈ A := by
          rw [hAe]
          refine Finset.mem_Ioo.mpr ⟨?_, ?_⟩
          · rcases Nat.eq_zero_or_pos y with rfl | h
            · simp at hx0
            · exact h
          · rw [hm] at hxk
            exact Nat.lt_of_mul_lt_mul_left hxk
        exact (mem_compCuts_of_dvd hd0 hE y).2 hy
      · have hxm : x < m * d := by rw [hm] at hxk; rw [Nat.mul_comm]; exact hxk
        rw [mem_compCuts_of_not_dvd hd0 hE hdx hxm, hEe]
        exact Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (fun h0 => hdx (Nat.dvd_of_mod_eq_zero h0)),
          Nat.mod_lt _ hd0⟩

/-- The innermost differing entries of two lists with corresponding entries equal or reversed. -/
lemma exists_innermost {L L' : List Rib}
    (h : List.Forall₂ (fun a b => b = a ∨ b = Rib.rev a) L L') (hne : L ≠ L') :
    ∃ (pre pre' : List Rib) (K : Rib) (post : List Rib),
      L = pre ++ K :: post ∧ L' = pre' ++ Rib.rev K :: post ∧ Rib.rev K ≠ K := by
  revert hne
  induction h with
  | nil => intro hne; exact absurd rfl hne
  | @cons a b l l' hab hl ih =>
    intro hne
    by_cases hll : l = l'
    · subst hll
      have hba : b ≠ a := fun h => hne (by rw [h])
      have hb : b = Rib.rev a := hab.resolve_left hba
      exact ⟨[], [], a, l, rfl, by simp [hb], by rw [← hb]; exact hba⟩
    · obtain ⟨pre, pre', K, post, h1, h2, h3⟩ := ih hll
      exact ⟨a :: pre, b :: pre', K, post, by simp [h1], by simp [h2], h3⟩

/-- `prop:layer` for canonical lists.  `f, g` are distinct Schur-equivalent ribbons of equal weight
with canonical lists `L, L'`; `K` and `K*` are the innermost differing entries, of weight `k`, with
common suffix of weight `e` (`e = 1` for the empty suffix).  Then the births of `(f, g)` below the
weight are `e` times the births of `(K, K*)`, `D(f, g) = e`, and from the total `e k - 1` on the
components of `H_t` are the residues modulo `e` in `[0, t]`. -/
theorem layer_canonical {f g : Rib} (hf : f.Valid) (hg : g.Valid) (hw : f.w = g.w)
    (hG : G f.w f.c = G g.w g.c) (hne : f ≠ g) {L L' : List Rib} (hL : Rib.IsCanonicalList L)
    (hfL : Rib.prod L = f) (hL' : Rib.IsCanonicalList L') (hgL : Rib.prod L' = g) :
    ∃ (pre pre' post : List Rib) (K : Rib), L = pre ++ K :: post ∧
      L' = pre' ++ Rib.rev K :: post ∧ Rib.rev K ≠ K ∧
      births f.c g.c (f.w - 1) =
        (births K.c (revCuts K.w K.c) (K.w - 1)).image ((Rib.prod post).w * ·) ∧
      commonInnerWeight f.w f.c g.c = (Rib.prod post).w ∧
      ∀ t, (Rib.prod post).w * K.w - 1 ≤ t → t < f.w → ∀ a ≤ t, ∀ b ≤ t,
        (Reach (births f.c g.c t) t a b ↔ a ≡ b [MOD (Rib.prod post).w]) := by
  have hpair := (SkewRibbonCuts.Assembly.main_iff_inventory hf hg hw hL hfL hL' hgL).1 hG
  have hLne : L ≠ L' := fun h => hne (by rw [← hfL, ← hgL, h])
  obtain ⟨pre, pre', K, post, hLe, hLe', hKne⟩ := exists_innermost hpair hLne
  refine ⟨pre, pre', post, K, hLe, hLe', hKne, ?_⟩
  -- validity of the pieces
  have hLv : ∀ x ∈ L, x.Valid ∧ ¬ x.IsUnit ∧ x.IsAtomic := hL.1
  have hLv' : ∀ x ∈ L', x.Valid ∧ ¬ x.IsUnit ∧ x.IsAtomic := hL'.1
  have hK : K.Valid ∧ ¬ K.IsUnit ∧ K.IsAtomic := hLv K (by rw [hLe]; simp)
  have hpreV : (Rib.prod pre).Valid :=
    Rib.prod_valid fun x hx => (hLv x (by rw [hLe]; simp [hx])).1
  have hpre'V : (Rib.prod pre').Valid :=
    Rib.prod_valid fun x hx => (hLv' x (by rw [hLe']; simp [hx])).1
  have hpostV : (Rib.prod post).Valid :=
    Rib.prod_valid fun x hx => (hLv x (by rw [hLe]; simp [hx])).1
  have hKrev : (Rib.rev K).Valid := hK.1.rev
  -- the products
  have hfE : f = Rib.comp (Rib.comp (Rib.prod pre) K) (Rib.prod post) := by
    rw [← hfL, hLe, Rib.prod_append, Rib.prod, Rib.comp_assoc]
  have hgE : g = Rib.comp (Rib.comp (Rib.prod pre') (Rib.rev K)) (Rib.prod post) := by
    rw [← hgL, hLe', Rib.prod_append, Rib.prod, Rib.comp_assoc]
  set A := Rib.prod pre with hA
  set A' := Rib.prod pre' with hA'
  set S := Rib.prod post with hS
  have hk2 := Rib.two_le_w hK.1 hK.2.1
  have hfw : f.w = A.w * K.w * S.w := by rw [hfE]; rfl
  have hgw : g.w = A'.w * K.w * S.w := by rw [hgE]; rfl
  have hAA : A'.w = A.w := by
    have h1 : A'.w * K.w * S.w = A.w * K.w * S.w := by rw [← hgw, ← hfw, hw]
    have hks : 0 < K.w * S.w := Nat.mul_pos hK.1.1 hpostV.1
    have h2 : A'.w * (K.w * S.w) = A.w * (K.w * S.w) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact h1
    exact Nat.eq_of_mul_eq_mul_right hks h2
  have hD := commonInnerWeight_one_of_atomic hK.1 hK.2.1 hK.2.2 hKne
  have hcF : f.c = compCuts (A.w * K.w) (compCuts A.w A.c K.w K.c) S.w S.c := by
    rw [hfE]; rfl
  have hcG : g.c = compCuts (A.w * K.w) (compCuts A.w A'.c K.w (revCuts K.w K.c)) S.w S.c := by
    rw [hgE]
    change compCuts (A'.w * K.w) (compCuts A'.w A'.c K.w (revCuts K.w K.c)) S.w S.c = _
    rw [hAA]
  have hGe : G (A.w * K.w * S.w) f.c = G (A.w * K.w * S.w) g.c := by
    rw [← hfw]
    calc G f.w f.c = G g.w g.c := hG
      _ = G f.w g.c := by rw [hw]
  have hA'c : IsCutSet A.w A'.c := hAA ▸ hpre'V.2
  obtain ⟨h1, h2, h3⟩ :=
    layer_abstract hk2 hpostV.1 hpreV.1 hK.1.2 hpreV.2 hA'c hpostV.2 hD hcF hcG hGe
  refine ⟨by rw [hfw]; exact h1, by rw [hfw]; exact h2, fun t ht1 ht2 => ?_⟩
  exact h3 t ht1 (by rwa [hfw] at ht2)

end SkewRibbonCuts
