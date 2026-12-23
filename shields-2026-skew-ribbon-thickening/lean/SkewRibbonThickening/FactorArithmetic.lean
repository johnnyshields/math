/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCoarsenings.LiteralFactor
import Mathlib.Data.Nat.ModEq

/-! # Comparing right divisors of compositions

The reduced factorization uses a cut-grid comparison. At crossing grids, the Chinese remainder
 theorem identifies the cuts on each common residue class; at nested grids one simply restricts
 the smaller grid to the larger factor.
-/

namespace SkewRibbonThickening

open SkewRibbonCoarsenings

/-- A row (`false`) or column (`true`), encoded by its constant indicator on proper cuts. -/
def Pure (c : Bool) (a : List ℕ) : Prop :=
  ∀ x, 0 < x → x < a.sum → (x ∈ partsCuts a ↔ c = true)

/-- The BTV trivial products, including multiplication by the identity. -/
def Trivial (a b : List ℕ) : Prop :=
  a = [1] ∨ b = [1] ∨ ∃ c, Pure c a ∧ Pure c b

/-- A positive nonidentity composition having only trivial two-factor decompositions. -/
structure Atom (a : List ℕ) : Prop where
  parts : IsParts a
  weight : 1 < a.sum
  trivial : ∀ b d, IsParts b → IsParts d → a = compose b d → Trivial b d

/-- A positive composition with constant cut indicator off the proper `p`-grid. -/
def PureGrid (c : Bool) (p : ℕ) (a : List ℕ) : Prop :=
  p ∣ a.sum ∧ ∀ x, 0 < x → x < a.sum → ¬p ∣ x → (x ∈ partsCuts a ↔ c = true)

lemma one_of_sum_one {a : List ℕ} (ha : IsParts a) (h : a.sum = 1) : a = [1] := by
  cases a with
  | nil => simp at h
  | cons x a =>
    have hx : 0 < x := ha x (by simp)
    simp only [List.sum_cons] at h
    have hx' : x = 1 := by omega
    have hs : a.sum = 0 := by omega
    rw [hx', eq_nil_of_sum_eq_zero (isParts_tail ha) hs]

lemma parts_reverse {a : List ℕ} (ha : IsParts a) : IsParts a.reverse :=
  fun x hx => ha x (List.mem_reverse.mp hx)

lemma compose_one_left_local (a : List ℕ) : compose [1] a = a := by
  simp [compose, nearPow]

lemma pure_reverse_iff {a : List ℕ} (ha : IsParts a) (c : Bool) :
    Pure c a.reverse ↔ Pure c a := by
  have helper : ∀ {b : List ℕ}, IsParts b → Pure c b → Pure c b.reverse := by
    intro b hb h x hx hxb
    rw [List.sum_reverse] at hxb
    rw [partsCuts_reverse hb, revCuts_mem]
    have hiff : b.sum - x ∈ partsCuts b ↔ c = true := h _ (by omega) (by omega)
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hby := (Finset.mem_Ioo.mp (partsCuts_isCutSet hb hy)).2
      have : y = b.sum - x := by omega
      exact hiff.mp (this ▸ hy)
    · intro hc
      exact ⟨b.sum - x, hiff.mpr hc, by omega⟩
  exact ⟨fun h => by simpa using helper (parts_reverse ha) h, helper ha⟩

lemma pure_eq {a b : List ℕ} (ha : IsParts a) (hb : IsParts b) {c : Bool}
    (hpa : Pure c a) (hpb : Pure c b) (hs : a.sum = b.sum) : a = b := by
  apply partsCuts_injective ha hb hs
  ext x
  by_cases hx : 0 < x ∧ x < a.sum
  · rw [hpa x hx.1 hx.2, hpb x hx.1 (hs ▸ hx.2)]
  · have h1 : x ∉ partsCuts a := fun h => hx (Finset.mem_Ioo.mp (partsCuts_isCutSet ha h))
    have h2 : x ∉ partsCuts b := fun h => by
      apply hx
      simpa [hs] using Finset.mem_Ioo.mp (partsCuts_isCutSet hb h)
    simp [h1, h2]

lemma pure_palindrome {a : List ℕ} (ha : IsParts a) {c : Bool} (h : Pure c a) : a.reverse = a :=
  pure_eq (parts_reverse ha) ha ((pure_reverse_iff ha c).mpr h) h (List.sum_reverse _)

lemma pure_type_unique {a : List ℕ} (hw : 1 < a.sum) {c d : Bool}
    (hc : Pure c a) (hd : Pure d a) : c = d := by
  have h := (hc 1 (by decide) hw).symm.trans (hd 1 (by decide) hw)
  cases c <;> cases d <;> simp_all

lemma pure_compose_iff {a b : List ℕ} (ha : IsParts a) (hb : IsParts b) (ha0 : a ≠ [])
    (hb0 : b ≠ []) (c : Bool) : Pure c (compose a b) ↔ Pure c a ∧ Pure c b := by
  have ha' := sum_pos_of_ne_nil ha ha0
  have hb' := sum_pos_of_ne_nil hb hb0
  have hc := partsCuts_compose_eq ha hb0
  have hg := mem_compCuts_of_dvd (m := a.sum) (A := partsCuts a) hb' (partsCuts_isCutSet hb)
  have hmul : ∀ x < a.sum, b.sum * x < a.sum * b.sum := fun x hx => by
    simpa [mul_comm] using Nat.mul_lt_mul_of_pos_left hx hb'
  constructor
  · intro h
    constructor
    · intro x hx hxa
      have := h (b.sum * x) (Nat.mul_pos hb' hx) (by rw [sum_compose]; exact hmul x hxa)
      rwa [hc, hg] at this
    · intro x hx hxb
      have hbound : x < a.sum * b.sum := hxb.trans_le (Nat.le_mul_of_pos_left _ ha')
      have hnd : ¬b.sum ∣ x := fun hd => (not_le_of_gt hxb) (Nat.le_of_dvd hx hd)
      have := h x hx (by rwa [sum_compose])
      rwa [hc, mem_compCuts_of_not_dvd hb' (partsCuts_isCutSet hb) hnd hbound,
        Nat.mod_eq_of_lt hxb] at this
  · rintro ⟨hpa, hpb⟩ x hx hxp
    rw [sum_compose] at hxp
    rw [hc]
    by_cases hd : b.sum ∣ x
    · obtain ⟨j, rfl⟩ := hd
      rw [hg]
      apply hpa
      · by_contra! h
        have : j = 0 := by omega
        simp [this] at hx
      · rw [mul_comm a.sum b.sum] at hxp
        exact Nat.lt_of_mul_lt_mul_left hxp
    · rw [mem_compCuts_of_not_dvd hb' (partsCuts_isCutSet hb) hd hxp]
      exact hpb _ (Nat.pos_of_ne_zero (fun hz => hd (Nat.dvd_of_mod_eq_zero hz))) (Nat.mod_lt _ hb')

lemma atom_of_pure {a : List ℕ} (ha : IsParts a) (hw : 1 < a.sum) {c : Bool}
    (h : Pure c a) : Atom a := by
  refine ⟨ha, hw, ?_⟩
  intro b d hb hd he
  have hpos : 0 < b.sum * d.sum := by rw [← sum_compose, ← he]; omega
  have hb0 : b ≠ [] := by rintro rfl; simp at hpos
  have hd0 : d ≠ [] := by rintro rfl; simp at hpos
  rw [he] at h
  exact Or.inr (Or.inr ⟨c, (pure_compose_iff hb hd hb0 hd0 c).mp h⟩)

lemma trivial_reverse_iff {a b : List ℕ} (ha : IsParts a) (hb : IsParts b) :
    Trivial a.reverse b.reverse ↔ Trivial a b := by
  have hOne : ∀ l : List ℕ, l.reverse = [1] ↔ l = [1] := by
    intro l
    constructor
    · intro h; simpa using congrArg List.reverse h
    · rintro rfl; rfl
  simp only [Trivial, hOne, pure_reverse_iff ha, pure_reverse_iff hb]

lemma atom_reverse {a : List ℕ} (ha : Atom a) : Atom a.reverse := by
  refine ⟨parts_reverse ha.parts, by simpa using ha.weight, ?_⟩
  intro b d hb hd h
  have hr : a = compose b.reverse d.reverse := by
    simpa [compose_reverse hb hd] using congrArg List.reverse h
  exact (trivial_reverse_iff hb hd).mp (ha.trivial _ _ (parts_reverse hb) (parts_reverse hd) hr)

lemma grid_one {a : List ℕ} (c : Bool) : PureGrid c 1 a := ⟨one_dvd _, by simp⟩

lemma grid_of_pure_inner {a b : List ℕ} (ha : IsParts a) (hb : IsParts b) (hb0 : b ≠ [])
    {c : Bool} (h : Pure c b) : PureGrid c b.sum (compose a b) := by
  have hp := sum_pos_of_ne_nil hb hb0
  rw [PureGrid, sum_compose, partsCuts_compose_eq ha hb0]
  refine ⟨dvd_mul_left _ _, ?_⟩
  intro x _ hx hd
  rw [mem_compCuts_of_not_dvd hp (partsCuts_isCutSet hb) hd hx]
  exact h _ (Nat.pos_of_ne_zero (fun hz => hd (Nat.dvd_of_mod_eq_zero hz))) (Nat.mod_lt _ hp)

lemma grid_factor {a : List ℕ} (ha : IsParts a) (ha' : 0 < a.sum) {p : ℕ}
    (hp : 0 < p) {c : Bool} (h : PureGrid c p a) :
    ∃ b d, IsParts b ∧ IsParts d ∧ d.sum = p ∧ Pure c d ∧ a = compose b d := by
  have hper : OffGridPeriodic a.sum (partsCuts a) p := by
    intro x hx hd
    have hx0 : 0 < x := Nat.pos_of_ne_zero (fun hz => hd (hz ▸ dvd_zero p))
    rw [h.2 x hx0 (by omega) hd, h.2 (x + p) (by omega) hx]
    exact fun h' => hd ((Nat.dvd_add_left (dvd_refl p)).mp h')
  obtain ⟨b,d,hb,hd,hs,he⟩ := (literal_factor_parts_iff ha hp h.1).2 hper
  have hd0 : d ≠ [] := by rintro rfl; simp at hs; omega
  have hab : 0 < b.sum := by
    rw [he, sum_compose] at ha'
    exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at ha')
  refine ⟨b,d,hb,hd,hs,?_,he⟩
  intro x hx hxd
  have hxp : x < p := hs ▸ hxd
  have hnd : ¬ p ∣ x := fun hn => (not_le_of_gt hxp) (Nat.le_of_dvd hx hn)
  have htotal : x < a.sum := by
    rw [he, sum_compose, hs]
    exact hxp.trans_le (Nat.le_mul_of_pos_left _ hab)
  have hh := h.2 x hx htotal hnd
  have hEd : IsCutSet p (partsCuts d) := by rw [← hs]; exact partsCuts_isCutSet hd
  have hlt : x < b.sum * p := by simpa [he, sum_compose, hs] using htotal
  rwa [he, partsCuts_compose_eq hb hd0, hs, mem_compCuts_of_not_dvd hp hEd hnd hlt,
    Nat.mod_eq_of_lt hxp] at hh

lemma Atom.pure_of_grid {a : List ℕ} (ha : Atom a) {p : ℕ} (hp : 1 < p) {c : Bool}
    (h : PureGrid c p a) : Pure c a := by
  obtain ⟨b,d,hb,hd,hs,hpd,he⟩ := grid_factor ha.parts (lt_trans (by decide) ha.weight)
    (by omega) h
  have ht := ha.trivial b d hb hd he
  rcases ht with rfl | rfl | ⟨e,hpb,hpe⟩
  · rw [he,compose_one_left_local]
    exact hpd
  · simp at hs
    omega
  · have hdc : 1 < d.sum := by omega
    have hec := pure_type_unique hdc hpe hpd
    subst e
    have hpos : 0 < b.sum * d.sum := by rw [← sum_compose, ← he]; exact lt_trans (by decide) ha.weight
    have hb0 : b ≠ [] := by rintro rfl; simp at hpos
    have hd0 : d ≠ [] := by rintro rfl; simp at hpos
    rw [he]
    exact (pure_compose_iff hb hd hb0 hd0 c).mpr ⟨hpb,hpd⟩

/-- The proper cuts in the first copy recover the inner factor. -/
lemma mem_inner_first {a b : List ℕ} (ha : IsParts a) (hb : IsParts b)
    (ha0 : a ≠ []) {x : ℕ} (hx : 0 < x) (hxb : x < b.sum) :
    x ∈ partsCuts (compose a b) ↔ x ∈ partsCuts b := by
  have hb0 : b ≠ [] := by rintro rfl; simp at hxb
  rw [partsCuts_compose_eq ha hb0,
    mem_compCuts_of_not_dvd (by omega) (partsCuts_isCutSet hb)
      (fun hd => (not_le_of_gt hxb) (Nat.le_of_dvd hx hd))
      (hxb.trans_le (Nat.le_mul_of_pos_left _ (sum_pos_of_ne_nil ha ha0))),
    Nat.mod_eq_of_lt hxb]

/-- Restricting a smaller right grid to a larger, nested right grid gives a right divisor
of the larger inner factor. -/
lemma nested_inner {a b d e : List ℕ} (ha : IsParts a) (hb : IsParts b)
    (hd : IsParts d) (he : IsParts e) (ha0 : a ≠ []) (hd0 : d ≠ [])
    (heq : compose a b = compose d e) (hbe : b.sum ∣ e.sum) (hb' : 0 < b.sum) :
    ∃ f, IsParts f ∧ e = compose f b := by
  have hb0 : b ≠ [] := by rintro rfl; simp at hb'
  have hper : OffGridPeriodic e.sum (partsCuts e) b.sum := by
    intro x hx hnd
    have hx0 : 0 < x := Nat.pos_of_ne_zero (fun hz => hnd (hz ▸ dvd_zero _))
    rw [← mem_inner_first hd he hd0 hx0 (by omega : x < e.sum),
      ← mem_inner_first hd he hd0 (by omega : 0 < x + b.sum) hx, ← heq,
      partsCuts_compose_eq ha hb0]
    have hsum : a.sum * b.sum = d.sum * e.sum := by
      simpa only [sum_compose] using congrArg List.sum heq
    have hlt : x + b.sum < a.sum * b.sum := by
      rw [hsum]
      exact hx.trans_le (Nat.le_mul_of_pos_left _ (sum_pos_of_ne_nil hd hd0))
    have hnd' : ¬b.sum ∣ x + b.sum := fun h =>
      hnd ((Nat.dvd_add_left (dvd_refl b.sum)).mp h)
    rw [mem_compCuts_of_not_dvd hb' (partsCuts_isCutSet hb) hnd (by omega),
      mem_compCuts_of_not_dvd hb' (partsCuts_isCutSet hb) hnd' hlt, Nat.add_mod_right]
  obtain ⟨f,g,hf,hg,hgs,he'⟩ := (literal_factor_parts_iff he hb' hbe).mpr hper
  have he'' : compose a b = compose (compose d f) g := by
    rw [heq,he',compose_assoc hd hf hg]
  obtain ⟨_,hbg⟩ := literal_factor_parts_unique ha hb (isParts_compose hf) hg ha0 hb0 hgs.symm he''
  exact ⟨f,hf,by simpa [← hbg] using he'⟩

/-- Proper residues on crossing right grids agree whenever their gcd residues agree. -/
lemma crossing_cuts {a b d e : List ℕ} (ha : IsParts a) (hb : IsParts b)
    (hd : IsParts d) (he : IsParts e) (heq : compose a b = compose d e)
    (ha0 : a ≠ []) {x y : ℕ}
    (hx : 0 < x) (hxb : x < b.sum) (hy : 0 < y) (hye : y < e.sum)
    (hm : Nat.ModEq (Nat.gcd b.sum e.sum) x y) :
    x ∈ partsCuts b ↔ y ∈ partsCuts e := by
  let z := Nat.chineseRemainder' hm
  have hz1 : (z : ℕ) % b.sum = x := by
    have h := z.property.1
    change (z : ℕ) % b.sum = x % b.sum at h
    exact h.trans (Nat.mod_eq_of_lt hxb)
  have hz2 : (z : ℕ) % e.sum = y := by
    have h := z.property.2
    change (z : ℕ) % e.sum = y % e.sum at h
    exact h.trans (Nat.mod_eq_of_lt hye)
  have hb' : 0 < b.sum := by omega
  have he' : 0 < e.sum := by omega
  have hb0 : b ≠ [] := by rintro rfl; simp at hb'
  have he0 : e ≠ [] := by rintro rfl; simp at he'
  have htotal : a.sum * b.sum = d.sum * e.sum := by
    simpa only [sum_compose] using congrArg List.sum heq
  have hzlt : (z : ℕ) < a.sum * b.sum :=
    (Nat.chineseRemainder'_lt_lcm hm (by omega) (by omega)).trans_le
      (Nat.le_of_dvd (Nat.mul_pos (sum_pos_of_ne_nil ha ha0) hb')
        (Nat.lcm_dvd (dvd_mul_left _ _) (by rw [htotal]; exact dvd_mul_left _ _)))
  have hnd : ¬ b.sum ∣ (z : ℕ) := fun h => by
    rw [Nat.mod_eq_zero_of_dvd h] at hz1
    omega
  have hnd' : ¬ e.sum ∣ (z : ℕ) := fun h => by
    rw [Nat.mod_eq_zero_of_dvd h] at hz2
    omega
  have h1 := mem_compCuts_of_not_dvd (A := partsCuts a) hb' (partsCuts_isCutSet hb) hnd hzlt
  have h2 := mem_compCuts_of_not_dvd (A := partsCuts d) he' (partsCuts_isCutSet he) hnd'
    (htotal ▸ hzlt)
  rw [hz1] at h1
  rw [hz2] at h2
  rw [← partsCuts_compose_eq ha hb0] at h1
  rw [← partsCuts_compose_eq hd he0] at h2
  rw [heq] at h1
  exact h1.symm.trans h2

private lemma proper_mod_rep {g n : ℕ} (hg : 0 < g) (hgn : g < n) (x : ℕ) :
    ∃ y, 0 < y ∧ y < n ∧ Nat.ModEq g x y := by
  by_cases h : x % g = 0
  · exact ⟨g,hg,hgn,by simpa [Nat.ModEq] using h⟩
  · have hx := Nat.mod_lt x hg
    exact ⟨x % g,Nat.pos_of_ne_zero h,hx.trans hgn,(Nat.mod_modEq x g).symm⟩

/-- Two unequal, incomparable atomic right divisors have the same homogeneous type. -/
lemma crossing_atoms_pure {a b d e : List ℕ} (ha : IsParts a) (hb : Atom b)
    (hd : IsParts d) (he : Atom e) (ha0 : a ≠ [])
    (heq : compose a b = compose d e) (hbe : ¬b.sum ∣ e.sum) (heb : ¬e.sum ∣ b.sum) :
    ∃ c, Pure c b ∧ Pure c e := by
  let g := Nat.gcd b.sum e.sum
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (lt_trans (by decide) hb.weight)
  have hgb : g < b.sum := by
    have hh := Nat.gcd_le_left e.sum (lt_trans (by decide) hb.weight)
    by_contra! h
    have : g = b.sum := by omega
    exact hbe (this ▸ Nat.gcd_dvd_right b.sum e.sum)
  have hge : g < e.sum := by
    have hh := Nat.gcd_le_right b.sum (lt_trans (by decide) he.weight)
    by_contra! h
    have : g = e.sum := by omega
    exact heb (this ▸ Nat.gcd_dvd_left b.sum e.sum)
  have hcross := @crossing_cuts a b d e ha hb.parts hd he.parts heq ha0
  have hpure : ∃ c, Pure c b := by
    by_cases h1 : g = 1
    · refine ⟨decide (1 ∈ partsCuts e), ?_⟩
      intro x hx hxb
      have hm : Nat.ModEq g x 1 := by rw [h1]; exact Nat.modEq_one
      simpa only [decide_eq_true_eq] using hcross hx hxb (by decide) he.weight hm
    · have hper : OffGridPeriodic b.sum (partsCuts b) g := by
        intro x hx hnd
        have hx0 : 0 < x := Nat.pos_of_ne_zero (fun hz => hnd (hz ▸ dvd_zero _))
        obtain ⟨y,hy,hye,hm⟩ := proper_mod_rep hg hge x
        have hm' : Nat.ModEq g (x + g) y := by
          change (x + g) % g = y % g
          rw [Nat.add_mod_right]
          exact hm
        exact (hcross hx0 (by omega) hy hye hm).trans
          (hcross (by omega) hx hy hye hm').symm
      obtain ⟨f,k,hf,hk,hs,heq'⟩ :=
        (literal_factor_parts_iff hb.parts hg (Nat.gcd_dvd_left b.sum e.sum)).mpr hper
      have ht := hb.trivial f k hf hk heq'
      rcases ht with rfl | rfl | ⟨c,hf',hk'⟩
      · have : b = k := heq'.trans (compose_one_left_local _)
        rw [this,hs] at hgb
        exact (lt_irrefl _ hgb).elim
      · simp at hs
        omega
      · have hh : 0 < f.sum * k.sum := by rw [← sum_compose, ← heq']; exact lt_trans (by decide) hb.weight
        have hf0 : f ≠ [] := by rintro rfl; simp at hh
        have hk0 : k ≠ [] := by rintro rfl; simp at hh
        exact ⟨c,by
          rw [heq']
          exact (pure_compose_iff hf hk hf0 hk0 c).mpr ⟨hf',hk'⟩⟩
  obtain ⟨c,hb'⟩ := hpure
  refine ⟨c,hb',?_⟩
  intro y hy hye
  obtain ⟨x,hx,hxb,hm⟩ := proper_mod_rep hg hgb y
  exact (hcross hx hxb hy hye hm.symm).symm.trans (hb' x hx hxb)

/-- Equal cut indicators at all off-grid positions force a pure tail unless the prescribed
grid divides the weight of that tail. -/
lemma grid_compose_cases {a b : List ℕ} (ha : IsParts a) (hb : IsParts b)
    (ha0 : a ≠ []) (hb0 : b ≠ []) {c : Bool} {p : ℕ}
    (h : PureGrid c p (compose a b)) : PureGrid c p b ∨ Pure c b := by
  have ha' := sum_pos_of_ne_nil ha ha0
  have hb' := sum_pos_of_ne_nil hb hb0
  by_cases hp : p ∣ b.sum
  · refine Or.inl ⟨hp,?_⟩
    intro x hx hxb hnd
    rw [← mem_inner_first ha hb ha0 hx hxb]
    apply h.2 x hx _ hnd
    rw [sum_compose]
    exact hxb.trans_le (Nat.le_mul_of_pos_left _ ha')
  refine Or.inr ?_
  have ha2 : 1 < a.sum := by
    by_contra! hle
    have hs : a.sum = 1 := by omega
    exact hp (by simpa [sum_compose,hs] using h.1)
  intro x hx hxb
  by_cases hnd : ¬ p ∣ x
  · rw [← mem_inner_first ha hb ha0 hx hxb]
    apply h.2 x hx _ hnd
    rw [sum_compose]
    exact hxb.trans_le (Nat.le_mul_of_pos_left _ ha')
  have hnd' : ¬ p ∣ x + b.sum := fun h' => hp ((Nat.dvd_add_right (not_not.mp hnd)).mp h')
  have hlt : x + b.sum < a.sum * b.sum := by
    calc x + b.sum < 2 * b.sum := by omega
      _ ≤ a.sum * b.sum := Nat.mul_le_mul_right _ ha2
  have hn : ¬b.sum ∣ x + b.sum := fun h' =>
    (not_le_of_gt hxb) (Nat.le_of_dvd hx ((Nat.dvd_add_left (dvd_refl b.sum)).mp h'))
  have hh := h.2 (x + b.sum) (by omega) (by simpa only [sum_compose] using hlt) hnd'
  rwa [partsCuts_compose_eq ha hb0,
    mem_compCuts_of_not_dvd hb' (partsCuts_isCutSet hb) hn hlt,
    Nat.add_mod_right, Nat.mod_eq_of_lt hxb] at hh

private lemma div_gcd_dvd_iff {p b x : ℕ} (hb : 0 < b) :
    p / Nat.gcd p b ∣ x ↔ p ∣ b * x := by
  let g := Nat.gcd p b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  have hp : g * (p / g) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p b)
  have hb' : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right p b)
  have hc : Nat.Coprime (p / g) (b / g) := Nat.coprime_div_gcd_div_gcd hg
  calc
    p / g ∣ x ↔ p / g ∣ (b / g) * x := hc.dvd_mul_left.symm
    _ ↔ g * (p / g) ∣ g * ((b / g) * x) := (Nat.mul_dvd_mul_iff_left hg).symm
    _ ↔ p ∣ b * x := by rw [← mul_assoc,hp,hb']

lemma grid_compose_outer {a b : List ℕ} (ha : IsParts a) (hb : IsParts b)
    (hb0 : b ≠ []) {c : Bool} {p : ℕ} (h : PureGrid c p (compose a b)) :
    PureGrid c (p / Nat.gcd p b.sum) a := by
  have hb' := sum_pos_of_ne_nil hb hb0
  refine ⟨(div_gcd_dvd_iff hb').mpr (by simpa [sum_compose,mul_comm] using h.1),?_⟩
  intro x hx hxa hnd
  have hlt : b.sum * x < a.sum * b.sum := by
    simpa [mul_comm] using Nat.mul_lt_mul_of_pos_left hxa hb'
  have hh := h.2 (b.sum * x) (Nat.mul_pos hb' hx) (by simpa only [sum_compose] using hlt)
    (fun hd => hnd ((div_gcd_dvd_iff hb').mpr hd))
  rwa [partsCuts_compose_eq ha hb0, mem_compCuts_of_dvd hb' (partsCuts_isCutSet hb)] at hh

lemma one_lt_div_gcd_of_not_dvd {p b : ℕ} (hp : 0 < p) (hb : 0 < b) (h : ¬p ∣ b) :
    1 < p / Nat.gcd p b := by
  have hh : ¬p / Nat.gcd p b ∣ 1 := fun hd =>
    h (by simpa using (div_gcd_dvd_iff (x := 1) hb).mp hd)
  have hpos : 0 < p / Nat.gcd p b :=
    Nat.div_pos (Nat.gcd_le_left _ hp) (Nat.gcd_pos_of_pos_right _ hb)
  by_contra! hle
  have : p / Nat.gcd p b = 1 := by omega
  exact hh (by simpa only [this] using (dvd_rfl : (1 : ℕ) ∣ 1))
end SkewRibbonThickening
