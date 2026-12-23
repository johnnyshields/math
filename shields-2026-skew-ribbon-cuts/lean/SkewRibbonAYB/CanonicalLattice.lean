/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/CanonicalLattice.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.CanonicalExist

/-!
# Canonical lists: the divisor lattice of inner weights

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:canonical`
(`thm:canonical-list`, the admissible divisors of a cut word).

A divisor `d` of the weight of `s` is an inner weight (`HasInner s d`) when `s = f ∘ g` with
`|g| = d`; by `lem:cut-product` this is the condition that the cut bits are constant on each nonzero
residue class modulo `d` (`hasInner_iff_offGrid`).  The admissible divisors are closed under `gcd`
(`hasInner_gcd`) by translation by `d` and by `e`.  If two inner weights `a`, `b` are coprime and
at least two, all bits across `[0, ab]` are equal (`bits_eq_of_coprime_inner`), and an atomic outer
factor with such a pair of inner weights is a row or a column (`flat_outer_of_coprime`).
Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

namespace Rib

/-- `d` is an inner weight of `s`: `s = f ∘ g` with `g` of weight `d`. -/
def HasInner (s : Rib) (d : ℕ) : Prop :=
  ∃ f g : Rib, f.Valid ∧ g.Valid ∧ g.w = d ∧ comp f g = s

lemma HasInner.dvd {s : Rib} {d : ℕ} (h : HasInner s d) : d ∣ s.w := by
  obtain ⟨f, g, _, _, rfl, rfl⟩ := h
  rw [comp_w]
  exact dvd_mul_left _ _

lemma HasInner.pos {s : Rib} {d : ℕ} (h : HasInner s d) : 0 < d := by
  obtain ⟨_, g, _, hg, rfl, _⟩ := h
  exact hg.1

/-- `lem:cut-product`, the divisor criterion: `d` is an inner weight of `s` exactly when the cuts
off the `d`-grid repeat with period `d`. -/
lemma hasInner_iff_offGrid {s : Rib} (hs : s.Valid) {d : ℕ} (hd : 0 < d) (hdn : d ∣ s.w) :
    HasInner s d ↔ OffGridPeriodic s.w s.c d := by
  constructor
  · rintro ⟨f, g, hf, hg, rfl, rfl⟩
    refine (literal_factor_iff hd hdn hs.2).mp ⟨f.c, g.c, ?_, hg.2, ?_⟩
    · change IsCutSet (f.w * g.w / g.w) f.c
      rw [Nat.mul_div_cancel _ hg.1]
      exact hf.2
    · change compCuts f.w f.c g.w g.c = compCuts (f.w * g.w / g.w) f.c g.w g.c
      rw [Nat.mul_div_cancel _ hg.1]
  · intro hOG
    obtain ⟨A, E, hA, hE, hS⟩ := (literal_factor_iff hd hdn hs.2).mpr hOG
    refine ⟨⟨s.w / d, A⟩, ⟨d, E⟩, ⟨Nat.div_pos (Nat.le_of_dvd hs.1 hdn) hd, hA⟩, ⟨hd, hE⟩, rfl, ?_⟩
    exact Rib.ext (Nat.div_mul_cancel hdn) hS.symm

/-- The cut word read on all of `ℕ`, periodic with the weight (position `0` carries no cut). -/
def bit (n : ℕ) (S : Finset ℕ) (x : ℕ) : Prop := x % n ∈ S

/-- Translation by `d` preserves the bit at every position off the `d`-grid. -/
def TransInv (n : ℕ) (S : Finset ℕ) (d : ℕ) : Prop :=
  ∀ x, ¬ d ∣ x → (bit n S x ↔ bit n S (x + d))

lemma offGrid_iff_transInv {n : ℕ} {S : Finset ℕ} {d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n) :
    OffGridPeriodic n S d ↔ TransInv n S d := by
  constructor
  · intro hOG x hx
    have hx' : ¬ d ∣ x % n := fun h => hx (by
      have : d ∣ n := hdn
      have h2 : x % n % d = x % d := Nat.mod_mod_of_dvd x hdn
      exact Nat.dvd_of_mod_eq_zero (by rw [← h2]; exact Nat.mod_eq_zero_of_dvd h))
    have hxn : x % n < n := Nat.mod_lt _ hn
    have hsum : (x + d) % n = (x % n + d) % n := (Nat.mod_add_mod x n d).symm
    unfold bit
    rw [hsum]
    set x' := x % n with hx'def
    by_cases hlt : x' + d < n
    · rw [Nat.mod_eq_of_lt hlt]
      exact hOG x' hlt hx'
    · have hge : n ≤ x' + d := not_lt.mp hlt
      have hdn' := hdn
      obtain ⟨q, hq⟩ := hdn
      have hdle : d ≤ n := Nat.le_of_dvd hn hdn'
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
      have hy : (x' + d) % n = x' + d - n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      have hne : x' + d ≠ n := fun h => hx' (by
        have : d ∣ x' + d := by rw [h]; exact hdn'
        exact (Nat.dvd_add_left (dvd_refl d)).mp this)
      have hlt2 : x' + d - n < d := by omega
      have hmd : x' % d = x' + d - n := by
        have h1 : d * (q - 1) = d * q - d := Nat.mul_sub_one d q
        have h2 : x' = (x' + d - n) + d * (q - 1) := by omega
        conv_lhs => rw [h2]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
      rw [hy, mem_iff_mod_of_periodic hd hOG x' hxn hx', hmd]
  · intro hTI x hxn hnd
    have h := hTI x hnd
    unfold bit at h
    rwa [Nat.mod_eq_of_lt hxn, Nat.mod_eq_of_lt (by omega)] at h

lemma TransInv.add_mul {n : ℕ} {S : Finset ℕ} {d : ℕ} (h : TransInv n S d) {x : ℕ}
    (hx : ¬ d ∣ x) (k : ℕ) : bit n S x ↔ bit n S (x + k * d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnd : ¬ d ∣ x + k * d := fun h => hx ((Nat.dvd_add_left (dvd_mul_left d k)).mp h)
    have e : x + (k + 1) * d = x + k * d + d := by ring
    rw [e]
    exact ih.trans (h _ hnd)

/-- Two translations generate their `gcd`: the admissible divisors are closed under `gcd`. -/
lemma transInv_gcd {n : ℕ} {S : Finset ℕ} {d e : ℕ} (hd : TransInv n S d) (he : TransInv n S e)
    (hg : Nat.gcd d e < e) : TransInv n S (Nat.gcd d e) := by
  intro x hx
  obtain ⟨m, -, hmod⟩ := Nat.exists_mul_mod_eq_gcd (k := e) (n := d) hg
  have hgd : Nat.gcd d e ∣ d := Nat.gcd_dvd_left d e
  have hge : Nat.gcd d e ∣ e := Nat.gcd_dvd_right d e
  have hxd : ¬ d ∣ x := fun h => hx (hgd.trans h)
  have hxe : ¬ e ∣ x + Nat.gcd d e := fun h =>
    hx ((Nat.dvd_add_left (dvd_refl _)).mp (hge.trans h))
  have hdm := Nat.div_add_mod (d * m) e
  rw [hmod] at hdm
  have h1 := hd.add_mul hxd m
  have h2 := he.add_mul hxe (d * m / e)
  have e1 : x + m * d = x + Nat.gcd d e + d * m / e * e := by
    have : e * (d * m / e) = d * m / e * e := Nat.mul_comm _ _
    have : d * m = m * d := Nat.mul_comm _ _
    omega
  rw [e1] at h1
  exact h1.trans h2.symm

lemma hasInner_gcd {s : Rib} (hs : s.Valid) {d e : ℕ} (hd : HasInner s d) (he : HasInner s e)
    (hg : Nat.gcd d e < e) : HasInner s (Nat.gcd d e) := by
  have hdp := hd.pos
  have hgp : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left _ hdp
  have hgn : Nat.gcd d e ∣ s.w := (Nat.gcd_dvd_left d e).trans hd.dvd
  rw [hasInner_iff_offGrid hs hgp hgn, offGrid_iff_transInv hs.1 hgp hgn]
  have hd' := (offGrid_iff_transInv hs.1 hdp hd.dvd).mp
    ((hasInner_iff_offGrid hs hdp hd.dvd).mp hd)
  have he' := (offGrid_iff_transInv hs.1 he.pos he.dvd).mp
    ((hasInner_iff_offGrid hs he.pos he.dvd).mp he)
  exact transInv_gcd hd' he' hg

/-- An inner weight of a product that divides the weight of the inner factor is an inner weight of
that factor. -/
lemma hasInner_inner {s f P : Rib} (hf : f.Valid) (hP : P.Valid) (hs : comp f P = s) {d : ℕ}
    (hd : HasInner s d) (hdP : d ∣ P.w) : HasInner P d := by
  have hsv : s.Valid := hs ▸ hf.comp hP
  rw [hasInner_iff_offGrid hP hd.pos hdP]
  have hOG := (hasInner_iff_offGrid hsv hd.pos hd.dvd).mp hd
  intro x hx hnd
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; exact hnd (dvd_zero d))
  have hdpos := hd.pos
  have hPs : P.w ≤ s.w := by
    rw [← hs, comp_w]; exact Nat.le_mul_of_pos_left _ hf.1
  have e1 := mem_comp_inner hf hP hx0 (by omega)
  have e2 := mem_comp_inner hf hP (show 0 < x + d by omega) hx
  rw [hs] at e1 e2
  rw [← e1, ← e2]
  exact hOG x (by omega) hnd

private lemma connect_aux {n : ℕ} {S : Finset ℕ} {a b : ℕ} (hab : Nat.Coprime a b) (ha0 : 0 < a)
    (hb2 : 2 ≤ b) (hle : a * b ≤ n)
    (Ma : ∀ x, x < n → ¬ a ∣ x → (x ∈ S ↔ x % a ∈ S))
    (Mb : ∀ x, x < n → ¬ b ∣ x → (x ∈ S ↔ x % b ∈ S)) {x : ℕ} (hx : x < a * b)
    (hxa : ¬ a ∣ x) : x ∈ S ↔ 1 ∈ S := by
  have hn1 : 1 < n := by nlinarith
  have hb0 : 0 < b := by omega
  have hc := (Nat.chineseRemainder hab x 1).2
  have hlt := Nat.chineseRemainder_lt_mul hab x 1 (by omega) (by omega)
  set y := ((Nat.chineseRemainder hab x 1 : {k // k ≡ x [MOD a] ∧ k ≡ 1 [MOD b]}) : ℕ) with hy
  have hya : y % a = x % a := hc.1
  have hyb : y % b = 1 % b := hc.2
  have hyna : ¬ a ∣ y := fun h =>
    hxa (Nat.dvd_of_mod_eq_zero (by rw [← hya]; exact Nat.mod_eq_zero_of_dvd h))
  have h1b : 1 % b = 1 := Nat.mod_eq_of_lt (by omega)
  have hynb : ¬ b ∣ y := fun h => by
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have hn1b : ¬ b ∣ 1 := fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  have e1 : x ∈ S ↔ y ∈ S := by
    rw [Ma x (by nlinarith) hxa, Ma y (by nlinarith) hyna, hya]
  have e2 : y ∈ S ↔ 1 ∈ S := by
    rw [Mb y (by nlinarith) hynb, Mb 1 hn1 hn1b, hyb]
  exact e1.trans e2

/-- Two coprime inner weights `a, b ≥ 2` of `F`: every cut bit in `(0, ab)` equals the bit at
`1`. -/
lemma bits_eq_of_coprime_inner {F : Rib} (hF : F.Valid) {a b : ℕ} (ha : HasInner F a)
    (hb : HasInner F b) (hab : Nat.Coprime a b) (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (x : ℕ) (hx0 : 0 < x)
    (hx : x < a * b) : x ∈ F.c ↔ 1 ∈ F.c := by
  have ha0 := ha.pos
  have hb0 := hb.pos
  have hdvd : a * b ∣ F.w := Nat.Coprime.mul_dvd_of_dvd_of_dvd hab ha.dvd hb.dvd
  have hle : a * b ≤ F.w := Nat.le_of_dvd hF.1 hdvd
  have Ma := mem_iff_mod_of_periodic ha0 ((hasInner_iff_offGrid hF ha0 ha.dvd).mp ha)
  have Mb := mem_iff_mod_of_periodic hb0 ((hasInner_iff_offGrid hF hb0 hb.dvd).mp hb)
  by_cases hxa : a ∣ x
  · have hxb : ¬ b ∣ x := fun hb' => by
      have := Nat.le_of_dvd hx0 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hab hxa hb')
      omega
    exact connect_aux hab.symm hb0 ha2 (by rwa [mul_comm]) Mb Ma (by rwa [mul_comm]) hxb
  · exact connect_aux hab ha0 hb2 hle Ma Mb hx hxa

/-- An atomic outer factor `f` of `F = f ∘ A` with `|A| = a`, where `F` also has a coprime inner
weight `b ≥ 2`, is a row or column, as is `A` (the residue-pair argument of
`thm:canonical-list`). -/
lemma flat_outer_of_coprime {F f A : Rib} {a b : ℕ} (hf : f.Valid) (hA : A.Valid)
    (hFeq : comp f A = F) (hAw : A.w = a) (hb : HasInner F b) (hab : Nat.Coprime a b)
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hat : f.IsAtomic) :
    f.IsFlat (decide (1 ∈ F.c)) ∧ A.IsFlat (decide (1 ∈ F.c)) := by
  subst hAw
  have ha : HasInner F A.w := ⟨f, A, hf, hA, rfl, hFeq⟩
  have hFv : F.Valid := hFeq ▸ hf.comp hA
  have hcr := bits_eq_of_coprime_inner hFv ha hb hab ha2 hb2
  have hFw : F.w = f.w * A.w := by rw [← hFeq, comp_w]
  have hmemA : ∀ x, 0 < x → x < A.w → (x ∈ A.c ↔ x ∈ F.c) := fun x h0 h1 => by
    rw [← hFeq]; exact (mem_comp_inner hf hA h0 h1).symm
  have hmemf : ∀ y, y ∈ f.c ↔ A.w * y ∈ F.c := fun y => by
    rw [← hFeq]; exact (mem_comp_outer hA y).symm
  have hAflat : A.IsFlat (decide (1 ∈ F.c)) := by
    rw [isFlat_iff hA]
    intro x hx0 hx
    rw [hmemA x hx0 hx, hcr x hx0 (lt_of_lt_of_le hx (Nat.le_mul_of_pos_right _ (by omega))),
      decide_eq_true_iff]
  refine ⟨?_, hAflat⟩
  have hOGF : OffGridPeriodic F.w F.c b := (hasInner_iff_offGrid hFv hb.pos hb.dvd).mp hb
  have hbf : b ∣ f.w := by
    have : b ∣ f.w * A.w := hFw ▸ hb.dvd
    exact Nat.Coprime.dvd_of_dvd_mul_right hab.symm this
  have hOGf : OffGridPeriodic f.w f.c b := by
    intro x hx hnd
    rw [hmemf x, hmemf (x + b)]
    have key : ∀ k, k ≤ A.w → (A.w * x ∈ F.c ↔ A.w * x + k * b ∈ F.c) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hnd' : ¬ b ∣ A.w * x + k * b := fun h => hnd
          (Nat.Coprime.dvd_of_dvd_mul_left hab.symm
            ((Nat.dvd_add_left (dvd_mul_left b k)).mp h))
        have hlt : A.w * x + k * b + b < F.w := by
          have h3 : (k + 1) * b ≤ A.w * b := Nat.mul_le_mul_right b hk
          have h4 : A.w * (x + b) < A.w * f.w := Nat.mul_lt_mul_of_pos_left hx hA.1
          nlinarith
        rw [h1, hOGF _ hlt hnd']
        have e : A.w * x + k * b + b = A.w * x + (k + 1) * b := by ring
        rw [e]
    have := key A.w le_rfl
    rw [show A.w * (x + b) = A.w * x + A.w * b by ring, this]
  obtain ⟨f₀, B, hf₀, hB, hBw, hfB⟩ := (hasInner_iff_offGrid hf hb.pos hbf).mpr hOGf
  have hB1 : ¬ B.IsUnit := by unfold IsUnit; omega
  have hBflat : B.IsFlat (decide (1 ∈ F.c)) := by
    rw [isFlat_iff hB]
    intro x hx0 hx
    have e1 : x ∈ B.c ↔ x ∈ f.c := by
      rw [← hfB]; exact (mem_comp_inner hf₀ hB hx0 hx).symm
    rw [e1, hmemf x, hcr _ (Nat.mul_pos (by omega) hx0)
      (by rw [hBw] at hx; exact Nat.mul_lt_mul_of_pos_left hx (by omega)), decide_eq_true_iff]
  have htriv := hat f₀ B ⟨hf₀, hB, hfB⟩
  by_cases hu : f₀.IsUnit
  · rw [← hfB, valid_w_eq_one hf₀ hu, comp_unit_left]
    exact hBflat
  · obtain ⟨b', h1, h2⟩ := (trivialPair_iff hu hB1).mp htriv
    have : b' = decide (1 ∈ F.c) := isFlat_unique (by unfold IsUnit at hB1; omega) h2 hBflat
    subst this
    rw [← hfB]
    exact isFlat_comp hf₀ hB h1 h2

end Rib

end SkewRibbonAYB
