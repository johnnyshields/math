/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/CanonicalChains.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.CanonicalLattice

/-!
# Canonical lists: normalization is independent of the chain

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:canonical`
(`thm:canonical-list`, uniqueness).

Two lists of nonunit atomic factors with the same product have the same normalization
(`normalize_eq_of_prod_eq`); this is the statement that all saturated chains of inner weights give
one list.  A canonical list is fixed by `normalize` (`normalize_eq_self`), so uniqueness follows.

**Differs from the paper's route.**  The paper joins saturated chains of the distributive lattice of
admissible divisors by diamond changes.  Here the induction runs on the weight of the product and
compares only the first factors of two lists, through the inner weights `d`, `e` of the two tails:
equal weights are canceled (`comp_cancel`); `d ∣ e` splits the longer tail by `hasInner_inner` and
merges two same-type flat factors (`consNorm_merge`); incomparable `d`, `e` pass to the common inner
weight `gcd d e` (`hasInner_gcd`), where the two outer factors are flat of one type
(`flat_outer_of_coprime`).  Distributivity and the diamond lemma are not needed.  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

namespace Rib

/-- Merging two flat factors of the same type commutes with prepending to a list of atoms. -/
lemma consNorm_merge {a h : Rib} {β : Bool} (ha : a.Valid) (hh : h.Valid) (ha1 : ¬ a.IsUnit)
    (hh1 : ¬ h.IsUnit) (hfa : a.IsFlat β) (hfh : h.IsFlat β) {K : List Rib} (hK : IsNA K) :
    consNorm a (consNorm h K) = consNorm (comp a h) K := by
  have hc : (comp a h).Valid := ha.comp hh
  have hc1 : ¬ (comp a h).IsUnit := by
    have := two_le_w ha ha1
    have := two_le_w hh hh1
    unfold IsUnit; rw [comp_w]; nlinarith
  have hfc : (comp a h).IsFlat β := isFlat_comp ha hh hfa hfh
  have hah : TrivialPair a h := (trivialPair_iff ha1 hh1).mpr ⟨β, hfa, hfh⟩
  cases K with
  | nil => simp [consNorm, hah]
  | cons k K' =>
    have hk := hK.head
    by_cases hT : TrivialPair h k
    · obtain ⟨b', h1, h2⟩ := (trivialPair_iff hh1 hk.2.1).mp hT
      have hbb : b' = β := isFlat_unique (two_le_w hh hh1) h1 hfh
      subst hbb
      have hhk : (comp h k).IsFlat b' := isFlat_comp hh hk.1 h1 h2
      have hhk1 : ¬ (comp h k).IsUnit := by
        have := two_le_w hh hh1
        have := two_le_w hk.1 hk.2.1
        unfold IsUnit; rw [comp_w]; nlinarith
      have T1 : TrivialPair a (comp h k) := (trivialPair_iff ha1 hhk1).mpr ⟨b', hfa, hhk⟩
      have T2 : TrivialPair (comp a h) k := (trivialPair_iff hc1 hk.2.1).mpr ⟨b', hfc, h2⟩
      simp [consNorm, hT, T1, T2, comp_assoc]
    · have T2 : ¬ TrivialPair (comp a h) k := fun hT2 => by
        obtain ⟨b'', g1, g2⟩ := (trivialPair_iff hc1 hk.2.1).mp hT2
        have : b'' = β := isFlat_unique (two_le_w hc hc1) g1 hfc
        subst this
        exact hT ((trivialPair_iff hh1 hk.2.1).mpr ⟨b'', hfh, g2⟩)
      simp [consNorm, hT, T2, hah]

lemma prod_valid_of_isNA {M : List Rib} (hM : IsNA M) : (prod M).Valid :=
  prod_valid fun g hg => (hM g hg).1

/-- The tail of a product is strictly lighter than the product. -/
lemma lt_comp_right {f P : Rib} (hf : f.Valid ∧ ¬ f.IsUnit ∧ f.IsAtomic) (hP : P.Valid) :
    P.w < (comp f P).w := by
  have := two_le_w hf.1 hf.2.1
  have := hP.1
  rw [comp_w]; nlinarith

/-- Normalization is invariant under replacing the product by an equal product of atoms,
at weight `n`. -/
def NormEq (n : ℕ) : Prop :=
  ∀ L L' : List Rib, IsNA L → IsNA L' → prod L = prod L' → (prod L).w = n →
    normalize L = normalize L'

/-- Equal inner weights of the two tails. -/
lemma step_eq {N : ℕ} (hIH : ∀ m < N, NormEq m) {f f' : Rib} {M M' : List Rib}
    (hf : f.Valid ∧ ¬ f.IsUnit ∧ f.IsAtomic) (hf' : f'.Valid ∧ ¬ f'.IsUnit ∧ f'.IsAtomic)
    (hM : IsNA M) (hM' : IsNA M') (hs : comp f (prod M) = comp f' (prod M'))
    (hN : (comp f (prod M)).w = N) (hw : (prod M).w = (prod M').w) :
    normalize (f :: M) = normalize (f' :: M') := by
  have hPv := prod_valid_of_isNA hM
  have hPv' := prod_valid_of_isNA hM'
  obtain ⟨hff, hPP⟩ := comp_cancel hf.1 hPv hf'.1 hPv' hw hs
  have hlt : (prod M).w < N := hN ▸ lt_comp_right hf hPv
  have := hIH _ hlt M M' hM hM' hPP rfl
  rw [normalize_cons, normalize_cons, this, hff]

/-- The inner weight of the first tail properly divides that of the second. -/
lemma step_dvd {N : ℕ} (hIH : ∀ m < N, NormEq m) {f f' : Rib} {M M' : List Rib}
    (hf : f.Valid ∧ ¬ f.IsUnit ∧ f.IsAtomic) (hf' : f'.Valid ∧ ¬ f'.IsUnit ∧ f'.IsAtomic)
    (hM : IsNA M) (hM' : IsNA M') (hs : comp f (prod M) = comp f' (prod M'))
    (hN : (comp f (prod M)).w = N) (hd : (prod M).w ∣ (prod M').w)
    (hlt : (prod M).w < (prod M').w) :
    normalize (f :: M) = normalize (f' :: M') := by
  have hPv := prod_valid_of_isNA hM
  have hPv' := prod_valid_of_isNA hM'
  have hHd : HasInner (comp f (prod M)) (prod M).w := ⟨f, prod M, hf.1, hPv, rfl, rfl⟩
  obtain ⟨h, Q, hh, hQ, hQw, hhQ⟩ :=
    hasInner_inner hf'.1 hPv' hs.symm hHd hd
  have hsplit : comp f (prod M) = comp (comp f' h) Q := by
    rw [hs, ← hhQ, comp_assoc]
  obtain ⟨hfeq, hPQ⟩ := comp_cancel hf.1 hPv (hf'.1.comp hh) hQ hQw.symm hsplit
  have hhw : h.w * (prod M).w = (prod M').w := by
    rw [← hhQ, comp_w, hQw]
  have hh1 : ¬ h.IsUnit := by
    unfold IsUnit; intro h1; rw [h1] at hhw; omega
  have htriv := hf.2.2 f' h ⟨hf'.1, hh, hfeq.symm⟩
  obtain ⟨β, hf'flat, hhflat⟩ := (trivialPair_iff hf'.2.1 hh1).mp htriv
  have hhNA : h.Valid ∧ ¬ h.IsUnit ∧ h.IsAtomic := ⟨hh, hh1, isAtomic_flat hhflat⟩
  have hprod : prod M' = prod (h :: M) := by
    change prod M' = comp h (prod M)
    rw [← hhQ, hPQ]
  have hlt' : (prod M').w < N := by
    have := lt_comp_right hf' hPv'
    rw [← hs, hN] at this
    exact this
  have hnorm := hIH _ hlt' M' (h :: M) hM' (IsNA.cons hhNA hM) hprod rfl
  rw [normalize_cons, normalize_cons, hnorm, normalize_cons, hfeq]
  exact (consNorm_merge hf'.1 hh hf'.2.1 hh1 hf'flat hhflat (normalize_spec hM).1.1).symm

/-- Incomparable inner weights of the two tails. -/
lemma step_inc {N : ℕ} (hIH : ∀ m < N, NormEq m) {f f' : Rib} {M M' : List Rib}
    (hf : f.Valid ∧ ¬ f.IsUnit ∧ f.IsAtomic) (hf' : f'.Valid ∧ ¬ f'.IsUnit ∧ f'.IsAtomic)
    (hM : IsNA M) (hM' : IsNA M') (hs : comp f (prod M) = comp f' (prod M'))
    (hN : (comp f (prod M)).w = N) (h1 : ¬ (prod M).w ∣ (prod M').w)
    (h2 : ¬ (prod M').w ∣ (prod M).w) :
    normalize (f :: M) = normalize (f' :: M') := by
  have hPv := prod_valid_of_isNA hM
  have hPv' := prod_valid_of_isNA hM'
  have hsv : (comp f (prod M)).Valid := hf.1.comp hPv
  have hdpos : 0 < (prod M).w := hPv.1
  have hepos : 0 < (prod M').w := hPv'.1
  have hHd : HasInner (comp f (prod M)) (prod M).w := ⟨f, prod M, hf.1, hPv, rfl, rfl⟩
  have hHe : HasInner (comp f (prod M)) (prod M').w :=
    ⟨f', prod M', hf'.1, hPv', rfl, hs.symm⟩
  have hgd : Nat.gcd (prod M).w (prod M').w ∣ (prod M).w := Nat.gcd_dvd_left _ _
  have hge : Nat.gcd (prod M).w (prod M').w ∣ (prod M').w := Nat.gcd_dvd_right _ _
  have hgpos : 0 < Nat.gcd (prod M).w (prod M').w := Nat.gcd_pos_of_pos_left _ hdpos
  have hgle : Nat.gcd (prod M).w (prod M').w < (prod M').w :=
    lt_of_le_of_ne (Nat.le_of_dvd hepos hge) (fun h => h2 (h ▸ hgd))
  have hgld : Nat.gcd (prod M).w (prod M').w < (prod M).w :=
    lt_of_le_of_ne (Nat.le_of_dvd hdpos hgd) (fun h => h1 (h ▸ hge))
  have hHg := hasInner_gcd hsv hHd hHe hgle
  obtain ⟨A, v, hA, hv, hvw, hAv⟩ := hasInner_inner hf.1 hPv rfl hHg hgd
  obtain ⟨A', v', hA', hv', hvw', hAv'⟩ :=
    hasInner_inner hf'.1 hPv' hs.symm hHg hge
  have hsplit : comp (comp f A) v = comp (comp f' A') v' := by
    rw [comp_assoc, comp_assoc, hAv, hAv', hs]
  obtain ⟨hFF, hvv⟩ := comp_cancel (hf.1.comp hA) hv (hf'.1.comp hA') hv' (hvw.trans hvw'.symm)
    hsplit
  -- the weights `a = |A|`, `b = |A'|` of the two outer pieces are coprime and at least two
  have hdw : A.w * v.w = (prod M).w := by rw [← hAv, comp_w]
  have hew : A'.w * v'.w = (prod M').w := by rw [← hAv', comp_w]
  have hgpos' : 0 < Nat.gcd (prod M).w (prod M').w := hgpos
  have hAd : (prod M).w / Nat.gcd (prod M).w (prod M').w = A.w :=
    Nat.div_eq_of_eq_mul_left hgpos' (calc (prod M).w = A.w * v.w := hdw.symm
      _ = _ := by rw [hvw])
  have hAe : (prod M').w / Nat.gcd (prod M).w (prod M').w = A'.w :=
    Nat.div_eq_of_eq_mul_left hgpos' (calc (prod M').w = A'.w * v'.w := hew.symm
      _ = _ := by rw [hvw'])
  have hcop : Nat.Coprime A.w A'.w := by
    have := Nat.coprime_div_gcd_div_gcd hgpos'
    rwa [hAd, hAe] at this
  have ha2 : 2 ≤ A.w := by
    have := hA.1
    by_contra hcon
    have h1 : A.w = 1 := by omega
    rw [h1, hvw] at hdw
    omega
  have hb2 : 2 ≤ A'.w := by
    have := hA'.1
    by_contra hcon
    have h1 : A'.w = 1 := by omega
    rw [h1, hvw'] at hew
    omega
  have hHF : HasInner (comp f A) A.w := ⟨f, A, hf.1, hA, rfl, rfl⟩
  have hHF' : HasInner (comp f A) A'.w := ⟨f', A', hf'.1, hA', rfl, hFF.symm⟩
  obtain ⟨hfflat, hAflat⟩ := flat_outer_of_coprime hf.1 hA rfl rfl hHF' hcop ha2 hb2 hf.2.2
  obtain ⟨hf'flat, hA'flat⟩ :=
    flat_outer_of_coprime hf'.1 hA' hFF.symm rfl hHF hcop.symm hb2 ha2 hf'.2.2
  -- a list of atoms for the common inner `v`
  obtain ⟨V, hV, hVp⟩ := exists_NA v.w v hv rfl
  have hANA : A.Valid ∧ ¬ A.IsUnit ∧ A.IsAtomic :=
    ⟨hA, by unfold IsUnit; omega, isAtomic_flat hAflat⟩
  have hA'NA : A'.Valid ∧ ¬ A'.IsUnit ∧ A'.IsAtomic :=
    ⟨hA', by unfold IsUnit; omega, isAtomic_flat hA'flat⟩
  have hlt : (prod M).w < N := hN ▸ lt_comp_right hf hPv
  have hlt' : (prod M').w < N := by
    have := lt_comp_right hf' hPv'
    rw [← hs, hN] at this
    exact this
  have hprod : prod M = prod (A :: V) := by
    change prod M = comp A (prod V)
    rw [hVp, hAv]
  have hprod' : prod M' = prod (A' :: V) := by
    change prod M' = comp A' (prod V)
    rw [hVp, hvv, hAv']
  have hn1 := hIH _ hlt M (A :: V) hM (IsNA.cons hANA hV) hprod rfl
  have hn2 := hIH _ hlt' M' (A' :: V) hM' (IsNA.cons hA'NA hV) hprod' rfl
  have hKV := (normalize_spec hV).1.1
  rw [normalize_cons, normalize_cons, hn1, hn2, normalize_cons, normalize_cons,
    consNorm_merge hf.1 hA hf.2.1 hANA.2.1 hfflat hAflat hKV,
    consNorm_merge hf'.1 hA' hf'.2.1 hA'NA.2.1 hf'flat hA'flat hKV, hFF]

/-- A nonempty list of nonunit factors has weight at least two. -/
lemma two_le_prod_cons {f : Rib} {M : List Rib} (h : IsNA (f :: M)) : 2 ≤ (prod (f :: M)).w := by
  have hf := h.head
  have := lt_comp_right hf (prod_valid_of_isNA h.tail)
  have := two_le_w hf.1 hf.2.1
  change 2 ≤ (comp f (prod M)).w
  have h2 := (prod_valid_of_isNA h.tail).1
  rw [comp_w]; nlinarith

lemma normEq_all (n : ℕ) : NormEq n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L L' hL hL' hp hn
    cases L with
    | nil =>
      cases L' with
      | nil => rfl
      | cons f' M' =>
        exfalso
        have h1 := two_le_prod_cons hL'
        have h2 : (prod ([] : List Rib)).w = 1 := rfl
        rw [← hp, h2] at h1
        omega
    | cons f M =>
      cases L' with
      | nil =>
        exfalso
        have h1 := two_le_prod_cons hL
        have h2 : (prod ([] : List Rib)).w = 1 := rfl
        rw [hp, h2] at h1
        omega
      | cons f' M' =>
        have hs : comp f (prod M) = comp f' (prod M') := hp
        have hN : (comp f (prod M)).w = n := hn
        have hN' : (comp f' (prod M')).w = n := by rw [← hs]; exact hN
        by_cases hdd : (prod M).w = (prod M').w
        · exact step_eq ih hL.head hL'.head hL.tail hL'.tail hs hN hdd
        by_cases hd1 : (prod M).w ∣ (prod M').w
        · exact step_dvd ih hL.head hL'.head hL.tail hL'.tail hs hN hd1
            (lt_of_le_of_ne (Nat.le_of_dvd (prod_valid_of_isNA hL'.tail).1 hd1) hdd)
        by_cases hd2 : (prod M').w ∣ (prod M).w
        · exact (step_dvd ih hL'.head hL.head hL'.tail hL.tail hs.symm hN' hd2
            (lt_of_le_of_ne (Nat.le_of_dvd (prod_valid_of_isNA hL.tail).1 hd2)
              (Ne.symm hdd))).symm
        · exact step_inc ih hL.head hL'.head hL.tail hL'.tail hs hN hd1 hd2

/-- Two lists of nonunit atomic factors with the same product have the same normalization: all
saturated chains of inner weights give one canonical list. -/
theorem normalize_eq_of_prod_eq {L L' : List Rib} (hL : IsNA L) (hL' : IsNA L')
    (h : prod L = prod L') : normalize L = normalize L' :=
  normEq_all _ L L' hL hL' h rfl

/-- A canonical list is fixed by normalization. -/
lemma normalize_eq_self {L : List Rib} (hL : IsCanonicalList L) : normalize L = L := by
  induction L with
  | nil => rfl
  | cons a K ih =>
    rw [normalize_cons, ih hL.tail]
    cases K with
    | nil => simp [consNorm]
    | cons k K' =>
      have hT : ¬ TrivialPair a k := (List.isChain_cons_cons.mp hL.2).1
      simp [consNorm, hT]

end Rib

end SkewRibbonAYB
