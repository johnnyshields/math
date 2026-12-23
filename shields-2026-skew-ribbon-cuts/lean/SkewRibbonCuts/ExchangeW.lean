/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Graph

/-!
# The weighted exchange of prefixes

Formalizes `shields-2026-skew-ribbon-cuts.tex`, section `sec:exchange` (`lem:exchange`), with the
parts of the prefixes weighted by their lengths and their offsets on their arm.

A part of length `g` starting at the offset `s` of an arm has the weight `wt g s` in a commutative
semiring `R`.  A prefix on a mask `μ` (a predicate on the positions `≥ 1`) starting at the offset
`o` of its arm has the generating function `gfw wt μ o a` of weight `a`, by its last stop.  The
state of the exchange is a pair of masks `(μ, ν)` with the weights `p, q` already consumed on the
two arms.  The invariant `Tied` says that each mask is a nonempty conjunction of bits of `L, H` at
offsets joined to `0` in `H_{p+q}`, and `p, q` are joined to `0` there.  `gfw_decomp` splits a
prefix on `μ` at its first stop forbidden by `ν`.  The equality `lhsw = rhsw` of the weighted
counts of `[μ, ν]` and `[ν, μ]`, with first weight moved by the consumed weight in `K`, follows by
induction on the remaining weight: the pairs with no forbidden stop agree because the weights of
the unconsumed tails at the offsets `p + x, q + x` agree (the weights are constant on the
components, `hW`), and each forbidden stop (`tied_forbid_reach`, from the component property)
leads to a state of the same form with smaller remaining weight.
-/

namespace SkewRibbonCuts
namespace Exchange

open SkewRibbonCoarsenings Finset

variable {R : Type*} [CommSemiring R]

/-- The mask `μ` read from the position `v`. -/
def shift (μ : ℕ → Prop) (v : ℕ) : ℕ → Prop := fun w => μ (v + w)

open Classical in
/-- The generating function of the prefixes of weight `a` whose stops lie in the mask `μ`
(positions `≥ 1`), starting at the offset `o` of their arm: a part from `x` to `a` has the weight
`wt (a - x) (o + x)`. -/
noncomputable def gfw (wt : ℕ → ℕ → R) (μ : ℕ → Prop) (o : ℕ) : ℕ → R
  | 0 => 1
  | a + 1 => if μ (a + 1) then
      ∑ x ∈ (range (a + 1)).attach, gfw wt μ o x.1 * wt (a + 1 - x.1) (o + x.1) else 0
decreasing_by exact Finset.mem_range.1 x.2

open Classical in
lemma gfw_succ (wt : ℕ → ℕ → R) (μ : ℕ → Prop) (o a : ℕ) :
    gfw wt μ o (a + 1) =
      if μ (a + 1) then ∑ x ∈ range (a + 1), gfw wt μ o x * wt (a + 1 - x) (o + x) else 0 := by
  rw [gfw]
  simp only [Finset.sum_attach (range (a+1)) (fun x => gfw wt μ o x * wt (a + 1 - x) (o + x))]

lemma gfw_zero (wt : ℕ → ℕ → R) (μ : ℕ → Prop) (o : ℕ) : gfw wt μ o 0 = 1 := by
  rw [gfw]

/-- Interchange of the triangular double sum, with the inner variable measured from `v`. -/
lemma sum_Icc_swap (n : ℕ) (f : ℕ → ℕ → R) :
    ∑ x ∈ range (n + 1), ∑ v ∈ Icc 1 x, f v x =
      ∑ v ∈ Icc 1 n, ∑ y ∈ range (n + 1 - v), f v (v + y) := by
  have h : ∑ x ∈ range (n + 1), ∑ v ∈ Icc 1 x, f v x =
      ∑ v ∈ Icc 1 n, ∑ x ∈ Ico v (n + 1), f v x := by
    refine Finset.sum_comm' ?_
    intro x v
    simp only [mem_range, mem_Icc, mem_Ico]
    omega
  rw [h]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_Ico_eq_sum_range _ _ _

/-- The prefixes of weight `v` whose stops before `v` lie in the mask `c`, with the last stop `v`
free. -/
noncomputable def leadw (wt : ℕ → ℕ → R) (c : ℕ → Prop) (o v : ℕ) : R :=
  ∑ w ∈ range v, gfw wt c o w * wt (v - w) (o + w)

open Classical in
lemma gfw_shift_expand (wt : ℕ → ℕ → R) (μ : ℕ → Prop) (o : ℕ) {v n : ℕ} (hv : v ≤ n)
    (hμ : μ (n + 1)) :
    gfw wt (shift μ v) (o + v) (n + 1 - v) =
      ∑ y ∈ range (n + 1 - v), gfw wt (shift μ v) (o + v) y * wt (n + 1 - v - y) (o + v + y) := by
  obtain ⟨k, hk⟩ : ∃ k, n + 1 - v = k + 1 := ⟨n - v, by omega⟩
  rw [hk, gfw_succ]
  have : shift μ v (k + 1) := by
    simp only [shift]; rwa [show v + (k + 1) = n + 1 by omega]
  simp only [this, ↓reduceIte]

open Classical in
lemma gfw_shift_eq_zero (wt : ℕ → ℕ → R) (μ : ℕ → Prop) (o : ℕ) {v n : ℕ} (hv : v ≤ n)
    (hμ : ¬ μ (n + 1)) : gfw wt (shift μ v) (o + v) (n + 1 - v) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n + 1 - v = k + 1 := ⟨n - v, by omega⟩
  rw [hk, gfw_succ]
  have : ¬ shift μ v (k + 1) := by
    simp only [shift]; rwa [show v + (k + 1) = n + 1 by omega]
  simp only [this, ↓reduceIte]

open Classical in
/-- The first-passage decomposition: a prefix on `μ` either stays in `c = μ ∩ ν`, or has a first
stop `v` in `μ` and not in `ν`, which splits it into a prefix on `c` followed by a final step to
`v`, and a prefix on `μ` read from `v`. -/
lemma gfw_decomp (wt : ℕ → ℕ → R) {μ ν c : ℕ → Prop} (hc : ∀ w, c w ↔ (μ w ∧ ν w)) (o a : ℕ) :
    gfw wt μ o a = gfw wt c o a + ∑ v ∈ Icc 1 a,
      if μ v ∧ ¬ ν v then leadw wt c o v * gfw wt (shift μ v) (o + v) (a - v) else 0 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    cases a with
    | zero => simp [gfw_zero]
    | succ n =>
      set T : ℕ → ℕ → R := fun v x =>
        if μ v ∧ ¬ ν v then leadw wt c o v * gfw wt (shift μ v) (o + v) (x - v) else 0 with hT
      change gfw wt μ o (n + 1) = gfw wt c o (n + 1) + ∑ v ∈ Icc 1 (n + 1), T v (n + 1)
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hlast : T (n + 1) (n + 1) =
          if μ (n + 1) ∧ ¬ ν (n + 1) then leadw wt c o (n + 1) else 0 := by
        simp [hT, gfw_zero]
      have hmid : ∑ v ∈ Icc 1 n, T v (n + 1) =
          if μ (n + 1) then ∑ x ∈ range (n + 1),
            (∑ v ∈ Icc 1 x, T v x) * wt (n + 1 - x) (o + x) else 0 := by
        by_cases hμ : μ (n + 1)
        · simp only [hμ, ↓reduceIte]
          simp only [Finset.sum_mul]
          rw [sum_Icc_swap n (fun v x => T v x * wt (n + 1 - x) (o + x))]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv' := mem_Icc.1 hv
          have e1 : ∀ y ∈ range (n + 1 - v), T v (v + y) * wt (n + 1 - (v + y)) (o + (v + y)) =
              if μ v ∧ ¬ ν v then
                leadw wt c o v * (gfw wt (shift μ v) (o + v) y *
                  wt (n + 1 - v - y) (o + v + y)) else 0 := by
            intro y _
            by_cases hf : μ v ∧ ¬ ν v
            · simp only [hT, hf, not_false_eq_true, and_self, ↓reduceIte,
                Nat.add_sub_cancel_left, mul_assoc]
              rw [show n + 1 - (v + y) = n + 1 - v - y by omega, add_assoc]
            · simp [hT, hf]
          rw [Finset.sum_congr rfl e1]
          by_cases hf : μ v ∧ ¬ ν v
          · simp only [hT, hf, not_false_eq_true, and_self, ↓reduceIte]
            rw [← Finset.mul_sum, ← gfw_shift_expand wt μ o (by omega) hμ]
          · simp [hT, hf]
        · simp only [hμ, ↓reduceIte]
          refine Finset.sum_eq_zero fun v hv => ?_
          have hv' := mem_Icc.1 hv
          simp only [hT]
          rw [gfw_shift_eq_zero wt μ o (by omega) hμ]
          simp
      have hl : ∑ x ∈ range (n + 1), gfw wt c o x * wt (n + 1 - x) (o + x) =
          leadw wt c o (n + 1) := rfl
      rw [hmid, hlast, gfw_succ, gfw_succ, hl]
      have hsum : ∑ x ∈ range (n + 1), gfw wt μ o x * wt (n + 1 - x) (o + x) =
          leadw wt c o (n + 1) +
            ∑ x ∈ range (n + 1), (∑ v ∈ Icc 1 x, T v x) * wt (n + 1 - x) (o + x) := by
        rw [leadw, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [ih x (by simpa using hx), add_mul]
      by_cases hμ : μ (n + 1)
      · by_cases hν : ν (n + 1)
        · have : c (n + 1) := (hc _).2 ⟨hμ, hν⟩
          simp [hμ, hν, this, hsum]
        · have : ¬ c (n + 1) := fun h => hν ((hc _).1 h).2
          simp [hμ, hν, this, hsum, add_comm]
      · have : ¬ c (n + 1) := fun h => hμ ((hc _).1 h).1
        simp [hμ, this]

open Classical in
/-- The weights of the prefixes starting at the offsets `p` and `q` agree if the part weights
agree at corresponding offsets. -/
lemma gfw_congr_offset (wt : ℕ → ℕ → R) (μ : ℕ → Prop) (p q : ℕ) :
    ∀ a, (∀ x g, x + g ≤ a → wt g (p + x) = wt g (q + x)) →
      gfw wt μ p a = gfw wt μ q a := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro h
    cases a with
    | zero => simp [gfw_zero]
    | succ n =>
      rw [gfw_succ, gfw_succ]
      refine if_congr Iff.rfl (Finset.sum_congr rfl fun x hx => ?_) rfl
      have hx' := mem_range.1 hx
      rw [ih x (by omega) (fun x' g hg => h x' g (by omega)), h x (n + 1 - x) (by omega)]

/-! ### Masks tied to the words -/

/-- A mask is tied to the words `L, H` at the level `u` if it is a nonempty conjunction of bits of
`L` and `H` at offsets joined to `0` in the graph on `{0, …, u}`. -/
def Tied (A L H : Finset ℕ) (u : ℕ) (μ : ℕ → Prop) : Prop :=
  ∃ SL SH : Finset ℕ, (SL.Nonempty ∨ SH.Nonempty) ∧ (∀ o ∈ SL, Reach A u 0 o) ∧
    (∀ o ∈ SH, Reach A u 0 o) ∧ ∀ w, μ w ↔ (∀ o ∈ SL, o + w ∈ L) ∧ ∀ o ∈ SH, o + w ∈ H

lemma reach_zero_le {A : Finset ℕ} {u o : ℕ} (h : Reach A u 0 o) : o ≤ u := by
  by_cases ho : 0 = o
  · omega
  · exact (reach_le h ho).2

/-- A point joined to `0` in `H_u` and a shift `v` joined to `0` in `H_{u+v}`: the translate
`o + v` is joined to `0`. -/
lemma reach_translate {A : Finset ℕ} {u v o : ℕ} (ho : Reach A u 0 o) (hv : Reach A (u + v) 0 v) :
    Reach A (u + v) 0 (o + v) := by
  have h1 := reach_shift (subset_refl A) (Nat.le_add_right u v) (Nat.zero_le u)
    (reach_zero_le ho) ho (s := v) (by omega)
  rw [zero_add] at h1
  exact reach_trans hv h1

lemma tied_mono {A L H : Finset ℕ} {u u' : ℕ} {μ : ℕ → Prop} (h : Tied A L H u μ) (hu : u ≤ u') :
    Tied A L H u' μ := by
  obtain ⟨SL, SH, hne, hL, hH, hμ⟩ := h
  exact ⟨SL, SH, hne, fun o ho => reach_mono (subset_refl A) hu (hL o ho),
    fun o ho => reach_mono (subset_refl A) hu (hH o ho), hμ⟩

lemma tied_inter {A L H : Finset ℕ} {u : ℕ} {μ ν : ℕ → Prop} (h : Tied A L H u μ)
    (h' : Tied A L H u ν) : Tied A L H u (fun w => μ w ∧ ν w) := by
  classical
  obtain ⟨SL, SH, hne, hL, hH, hμ⟩ := h
  obtain ⟨SL', SH', hne', hL', hH', hν⟩ := h'
  refine ⟨SL ∪ SL', SH ∪ SH', ?_, ?_, ?_, ?_⟩
  · rcases hne with h | h
    · exact Or.inl (h.mono subset_union_left)
    · exact Or.inr (h.mono subset_union_left)
  · intro o ho
    rcases mem_union.1 ho with h | h
    exacts [hL o h, hL' o h]
  · intro o ho
    rcases mem_union.1 ho with h | h
    exacts [hH o h, hH' o h]
  · intro w
    change μ w ∧ ν w ↔ _
    rw [hμ w, hν w]
    simp only [mem_union, or_imp, forall_and]
    tauto

lemma tied_shift {A L H : Finset ℕ} {u v : ℕ} {μ : ℕ → Prop} (h : Tied A L H u μ)
    (hv : Reach A (u + v) 0 v) : Tied A L H (u + v) (shift μ v) := by
  classical
  obtain ⟨SL, SH, hne, hL, hH, hμ⟩ := h
  refine ⟨SL.image (· + v), SH.image (· + v), ?_, ?_, ?_, ?_⟩
  · rcases hne with h | h
    · exact Or.inl (h.image _)
    · exact Or.inr (h.image _)
  · intro o ho
    obtain ⟨o', ho', rfl⟩ := mem_image.1 ho
    exact reach_translate (hL o' ho') hv
  · intro o ho
    obtain ⟨o', ho', rfl⟩ := mem_image.1 ho
    exact reach_translate (hH o' ho') hv
  · intro w
    simp only [shift, hμ (v + w), mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    simp only [add_assoc, add_comm v]

/-- On a component of `H_{u+v}` missing `0`, the bits of both words agree and are constant, so a
tied mask takes the common value at `v`. -/
lemma tied_val {A L H : Finset ℕ} {t u v : ℕ} (hcp : HCP A L H t) {μ : ℕ → Prop}
    (hμ : Tied A L H u μ) (hv : 1 ≤ v) (huv : u + v ≤ t) (h0 : ¬ Reach A (u + v) 0 v) :
    μ v ↔ v ∈ L := by
  obtain ⟨SL, SH, hne, hL, hH, hiff⟩ := hμ
  have hb : ∀ o, Reach A u 0 o → (o + v ∈ L ↔ v ∈ L) ∧ (o + v ∈ H ↔ v ∈ L) := by
    intro o ho
    have ho' := reach_zero_le ho
    have hr : Reach A (u + v) v (o + v) := by
      have h1 := reach_shift (subset_refl A) (Nat.le_add_right u v) (Nat.zero_le u) ho' ho
        (s := v) (by omega)
      rwa [zero_add] at h1
    have hov : ¬ Reach A (u + v) 0 (o + v) := fun h => h0 (reach_trans h (reach_symm hr))
    have h1 := hcp (u + v) huv v (o + v) hv (by omega) (by omega) h0 hr
    have h2 := hcp (u + v) huv (o + v) (o + v) (by omega) (by omega) (by omega) hov
      Relation.ReflTransGen.refl
    exact ⟨h1.1.symm, h2.2.symm.trans h1.1.symm⟩
  rw [hiff v]
  constructor
  · rintro ⟨hl, hh⟩
    rcases hne with ⟨o, ho⟩ | ⟨o, ho⟩
    · exact (hb o (hL o ho)).1.1 (hl o ho)
    · exact (hb o (hH o ho)).2.1 (hh o ho)
  · intro hvL
    exact ⟨fun o ho => (hb o (hL o ho)).1.2 hvL, fun o ho => (hb o (hH o ho)).2.2 hvL⟩

/-- A stop allowed by one tied mask and forbidden by the other is joined to `0` in `H_{u+v}`. -/
lemma tied_forbid_reach {A L H : Finset ℕ} {t u v : ℕ} (hcp : HCP A L H t) {μ ν : ℕ → Prop}
    (hμ : Tied A L H u μ) (hν : Tied A L H u ν) (hv : 1 ≤ v) (huv : u + v ≤ t)
    (hne : ¬ (μ v ↔ ν v)) : Reach A (u + v) 0 v := by
  by_contra h0
  exact hne ((tied_val hcp hμ hv huv h0).trans (tied_val hcp hν hv huv h0).symm)

/-! ### Reindexing the first-passage sums -/

/-- The first-passage sum read at the first weight, reindexed by the passage point `v`. -/
lemma sum_passage_left (r : ℕ) (E : ℕ → Prop) [DecidablePred E] (coef : ℕ → R) (s : ℕ → ℕ → R)
    (Y : ℕ → R) :
    ∑ a ∈ range (r + 1), (if E a then (∑ v ∈ Icc 1 a, coef v * s v (a - v)) * Y (r - a) else 0) =
      ∑ v ∈ Icc 1 r, coef v * ∑ y ∈ range (r - v + 1),
        (if E (v + y) then s v y * Y (r - v - y) else 0) := by
  have h1 : ∀ a ∈ range (r + 1),
      (if E a then (∑ v ∈ Icc 1 a, coef v * s v (a - v)) * Y (r - a) else 0) =
        ∑ v ∈ Icc 1 a, (if E a then coef v * s v (a - v) * Y (r - a) else 0) := by
    intro a _
    by_cases h : E a
    · simp only [h, ↓reduceIte, Finset.sum_mul]
    · simp [h]
  rw [Finset.sum_congr rfl h1,
    sum_Icc_swap r (fun v a => if E a then coef v * s v (a - v) * Y (r - a) else 0)]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' := mem_Icc.1 hv
  rw [show r + 1 - v = r - v + 1 by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : E (v + y)
  · simp only [h, ↓reduceIte, Nat.add_sub_cancel_left, mul_assoc]
    rw [show r - (v + y) = r - v - y by omega]
  · simp [h]

/-- The first-passage sum read at the second weight `r - a`, reindexed by the passage point `v`. -/
lemma sum_passage_right (r : ℕ) (E : ℕ → Prop) [DecidablePred E] (coef : ℕ → R)
    (s : ℕ → ℕ → R) (X : ℕ → R) :
    ∑ a ∈ range (r + 1), (if E a then X a * ∑ v ∈ Icc 1 (r - a), coef v * s v (r - a - v) else 0) =
      ∑ v ∈ Icc 1 r, coef v * ∑ a ∈ range (r - v + 1),
        (if E a then X a * s v (r - v - a) else 0) := by
  have h1 : ∀ a ∈ range (r + 1),
      (if E a then X a * ∑ v ∈ Icc 1 (r - a), coef v * s v (r - a - v) else 0) =
        ∑ v ∈ Icc 1 (r - a), (if E a then X a * (coef v * s v (r - a - v)) else 0) := by
    intro a _
    by_cases h : E a
    · simp only [h, ↓reduceIte, Finset.mul_sum]
    · simp [h]
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ a ∈ range (r + 1), ∑ v ∈ Icc 1 (r - a),
        (if E a then X a * (coef v * s v (r - a - v)) else 0) =
      ∑ v ∈ Icc 1 r, ∑ a ∈ range (r - v + 1),
        (if E a then X a * (coef v * s v (r - a - v)) else 0) := by
    refine Finset.sum_comm' ?_
    intro a v
    simp only [mem_range, mem_Icc]
    omega
  rw [h2]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := mem_range.1 ha
  by_cases h : E a
  · simp only [h, ↓reduceIte]
    rw [show r - a - v = r - v - a by omega]
    ring
  · simp [h]

/-! ### The exchange on states -/

/-- The weighted pairs of prefixes `(A, B)` on `(μ, ν)` of total weight `r` whose first weight,
moved by the consumed weight `p`, lies in `K`; the arms start at the offsets `p, q`. -/
noncomputable def lhsw (K : Finset ℕ) (wt : ℕ → ℕ → R) (μ ν : ℕ → Prop) (p q r : ℕ) : R :=
  ∑ a ∈ range (r + 1), if p + a ∈ K then gfw wt μ p a * gfw wt ν q (r - a) else 0

/-- The weighted pairs of prefixes `(C, D)` on `(ν, μ)` of total weight `r` whose first weight,
moved by the consumed weight `q`, lies in `K`; the arms start at the offsets `q, p`. -/
noncomputable def rhsw (K : Finset ℕ) (wt : ℕ → ℕ → R) (μ ν : ℕ → Prop) (p q r : ℕ) : R :=
  ∑ a ∈ range (r + 1), if q + a ∈ K then gfw wt ν q a * gfw wt μ p (r - a) else 0

open Classical in
/-- The weighted prefixes of total weight `a` on `μ` from the offset `o` that leave the common mask
`c = μ ∧ ν` at a first stop `v` allowed to `μ` and forbidden to `ν`: the common part up to `v`,
then a prefix on `μ` read from `v`. -/
noncomputable def forbW (wt : ℕ → ℕ → R) (c μ ν : ℕ → Prop) (o a : ℕ) : R :=
  ∑ v ∈ Icc 1 a, (if μ v ∧ ¬ ν v then leadw wt c o v else 0) * gfw wt (shift μ v) (o + v) (a - v)

open Classical in
/-- A prefix generating function is the one on the common mask plus the prefixes that leave it. -/
lemma gfw_eq_add_forbW (wt : ℕ → ℕ → R) {μ ν c : ℕ → Prop} (hc : ∀ w, c w ↔ (μ w ∧ ν w))
    (o a : ℕ) : gfw wt μ o a = gfw wt c o a + forbW wt c μ ν o a := by
  rw [gfw_decomp wt hc o a]
  simp only [forbW, ite_mul, zero_mul]

open Classical in
/-- Splitting each prefix generating function of the pairs `(A, B)` into its common part and its
forbidden part. -/
lemma lhsw_expand (K : Finset ℕ) (wt : ℕ → ℕ → R) (μ ν c : ℕ → Prop) (p q r : ℕ)
    (Dμ Dν : ℕ → R) (hdμ : ∀ a, gfw wt μ p a = gfw wt c p a + Dμ a)
    (hdν : ∀ a, gfw wt ν q a = gfw wt c q a + Dν a) :
    lhsw K wt μ ν p q r =
      (∑ a ∈ range (r + 1), if p + a ∈ K then Dμ a * gfw wt ν q (r - a) else 0) +
      (∑ a ∈ range (r + 1), if p + a ∈ K then gfw wt c p a * Dν (r - a) else 0) +
      (∑ a ∈ range (r + 1), if p + a ∈ K then gfw wt c p a * gfw wt c q (r - a) else 0) := by
  simp only [lhsw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [hdμ a, hdν (r - a)]; ring
  · simp

open Classical in
/-- The same splitting for the pairs `(C, D)`. -/
lemma rhsw_expand (K : Finset ℕ) (wt : ℕ → ℕ → R) (μ ν c : ℕ → Prop) (p q r : ℕ)
    (Dμ Dν : ℕ → R) (hdμ : ∀ a, gfw wt μ p a = gfw wt c p a + Dμ a)
    (hdν : ∀ a, gfw wt ν q a = gfw wt c q a + Dν a) :
    rhsw K wt μ ν p q r =
      (∑ a ∈ range (r + 1), if q + a ∈ K then gfw wt ν q a * Dμ (r - a) else 0) +
      (∑ a ∈ range (r + 1), if q + a ∈ K then Dν a * gfw wt c p (r - a) else 0) +
      (∑ a ∈ range (r + 1), if q + a ∈ K then gfw wt c q a * gfw wt c p (r - a) else 0) := by
  simp only [rhsw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [hdν a, hdμ (r - a)]; ring
  · simp

open Classical in
/-- The unconsumed tails at the offsets `p` and `q` have equal weights when the consumed weights
`p, q` are joined to `0`. -/
lemma gfw_offset_eq {A : Finset ℕ} {t : ℕ} (wt : ℕ → ℕ → R)
    (hW : ∀ g u s s', u + g ≤ t → Reach A u s s' → wt g s = wt g s') {p q r : ℕ}
    (hpqr : p + q + r = t) (hp : Reach A (p + q) 0 p) (hq : Reach A (p + q) 0 q) (c : ℕ → Prop)
    {a : ℕ} (ha : a ≤ r) : gfw wt c p a = gfw wt c q a := by
  refine gfw_congr_offset wt c p q a fun x g hxg => ?_
  have hpq : Reach A (p + q) p q := reach_trans (reach_symm hp) hq
  have hpa := reach_shift (subset_refl A) (show p + q ≤ p + q + x by omega) (Nat.le_add_right p q)
    (Nat.le_add_left q p) hpq (s := x) (by omega)
  exact hW g (p + q + x) (p + x) (q + x) (by omega)
    (by simpa [add_comm, add_assoc, add_left_comm] using hpa)

/-- Membership in a union of components transfers along the translated path between the consumed
weights. -/
lemma mem_offset_iff {A K : Finset ℕ} {t : ℕ} (hK : IsClosed A t K) {p q r : ℕ}
    (hpqr : p + q + r = t) (hp : Reach A (p + q) 0 p) (hq : Reach A (p + q) 0 q) {a : ℕ}
    (ha : a ≤ r) : p + a ∈ K ↔ q + a ∈ K := by
  have hpq : Reach A (p + q) p q := reach_trans (reach_symm hp) hq
  have hpa := reach_shift (subset_refl A) (show p + q ≤ t by omega) (Nat.le_add_right p q)
    (Nat.le_add_left q p) hpq (s := a) (by omega)
  have hKc := hK.2
  constructor
  · intro h; exact hKc _ h _ (by omega) hpa
  · intro h; exact hKc _ h _ (by omega) (reach_symm hpa)

open Classical in
/-- The pairs whose first prefix leaves the common mask agree, given the exchange for the shorter
pairs after the forbidden first stop. -/
lemma forbW_swap_left (K : Finset ℕ) (wt : ℕ → ℕ → R) (c μ ν : ℕ → Prop) (p q r : ℕ)
    (step : ∀ v, μ v ∧ ¬ ν v → 1 ≤ v → v ≤ r →
      lhsw K wt (shift μ v) ν (p + v) q (r - v) = rhsw K wt (shift μ v) ν (p + v) q (r - v)) :
    (∑ a ∈ range (r + 1), if p + a ∈ K then forbW wt c μ ν p a * gfw wt ν q (r - a) else 0) =
      ∑ a ∈ range (r + 1), if q + a ∈ K then gfw wt ν q a * forbW wt c μ ν p (r - a) else 0 := by
  refine (sum_passage_left r (fun a => p + a ∈ K)
    (fun v => if μ v ∧ ¬ ν v then leadw wt c p v else 0)
    (fun v b => gfw wt (shift μ v) (p + v) b) (gfw wt ν q)).trans
    (Eq.trans ?_ (sum_passage_right r (fun a => q + a ∈ K)
      (fun v => if μ v ∧ ¬ ν v then leadw wt c p v else 0)
      (fun v b => gfw wt (shift μ v) (p + v) b) (gfw wt ν q)).symm)
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' := mem_Icc.1 hv
  by_cases hf : μ v ∧ ¬ ν v
  · congr 1
    have := step v hf hv'.1 hv'.2
    simp only [lhsw, rhsw, add_assoc] at this ⊢
    exact this
  · simp [hf]

open Classical in
/-- The pairs whose second prefix leaves the common mask agree, given the exchange for the shorter
pairs after the forbidden first stop. -/
lemma forbW_swap_right (K : Finset ℕ) (wt : ℕ → ℕ → R) (c μ ν : ℕ → Prop) (p q r : ℕ)
    (step : ∀ v, μ v ∧ ¬ ν v → 1 ≤ v → v ≤ r →
      lhsw K wt c (shift μ v) p (q + v) (r - v) = rhsw K wt c (shift μ v) p (q + v) (r - v)) :
    (∑ a ∈ range (r + 1), if p + a ∈ K then gfw wt c p a * forbW wt c μ ν q (r - a) else 0) =
      ∑ a ∈ range (r + 1), if q + a ∈ K then forbW wt c μ ν q a * gfw wt c p (r - a) else 0 := by
  refine (sum_passage_right r (fun a => p + a ∈ K)
    (fun v => if μ v ∧ ¬ ν v then leadw wt c q v else 0)
    (fun v b => gfw wt (shift μ v) (q + v) b) (gfw wt c p)).trans
    (Eq.trans ?_ (sum_passage_left r (fun a => q + a ∈ K)
      (fun v => if μ v ∧ ¬ ν v then leadw wt c q v else 0)
      (fun v b => gfw wt (shift μ v) (q + v) b) (gfw wt c p)).symm)
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' := mem_Icc.1 hv
  by_cases hf : μ v ∧ ¬ ν v
  · congr 1
    have := step v hf hv'.1 hv'.2
    simp only [lhsw, rhsw, add_assoc] at this ⊢
    exact this
  · simp [hf]

open Classical in
/-- The weighted counts of the pairs of prefixes on the tied masks `(μ, ν)` and `(ν, μ)` agree, for
first weights in a union `K` of components, when the consumed weights `p, q` are joined to `0`. -/
theorem lhsw_eq_rhsw {A L H : Finset ℕ} {t : ℕ} {K : Finset ℕ} (hcp : HCP A L H t)
    (hK : IsClosed A t K) (wt : ℕ → ℕ → R)
    (hW : ∀ g u s s', u + g ≤ t → Reach A u s s' → wt g s = wt g s') :
    ∀ r : ℕ, ∀ (μ ν : ℕ → Prop) (p q : ℕ), p + q + r = t → Tied A L H (p + q) μ →
      Tied A L H (p + q) ν → Reach A (p + q) 0 p → Reach A (p + q) 0 q →
      lhsw K wt μ ν p q r = rhsw K wt μ ν p q r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro μ ν p q hpqr hμ hν hp hq
  set c : ℕ → Prop := fun w => μ w ∧ ν w with hcdef
  have hc1 : ∀ w, c w ↔ μ w ∧ ν w := fun w => Iff.rfl
  have hc2 : ∀ w, c w ↔ ν w ∧ μ w := fun w => and_comm
  have e1 := lhsw_expand K wt μ ν c p q r _ _ (gfw_eq_add_forbW wt hc1 p)
    (gfw_eq_add_forbW wt hc2 q)
  have e2 := rhsw_expand K wt μ ν c p q r _ _ (gfw_eq_add_forbW wt hc1 p)
    (gfw_eq_add_forbW wt hc2 q)
  have hS3 : (∑ a ∈ range (r + 1), if p + a ∈ K then gfw wt c p a * gfw wt c q (r - a) else 0) =
      ∑ a ∈ range (r + 1), if q + a ∈ K then gfw wt c q a * gfw wt c p (r - a) else 0 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have har := Nat.lt_succ_iff.1 (mem_range.1 ha)
    simp only [mem_offset_iff hK hpqr hp hq har]
    rw [gfw_offset_eq wt hW hpqr hp hq c har,
      gfw_offset_eq wt hW hpqr hp hq c (a := r - a) (by omega)]
  -- the two kinds of forbidden first stop keep the invariants
  have step1 : ∀ v, μ v ∧ ¬ ν v → 1 ≤ v → v ≤ r →
      lhsw K wt (shift μ v) ν (p + v) q (r - v) = rhsw K wt (shift μ v) ν (p + v) q (r - v) := by
    intro v hv h1 hr
    have hreach : Reach A (p + q + v) 0 v :=
      tied_forbid_reach hcp hμ hν h1 (by omega) (fun h => hv.2 (h.1 hv.1))
    have e : p + v + q = p + q + v := by omega
    refine ih (r - v) (by omega) (shift μ v) ν (p + v) q (by omega) ?_ ?_ ?_ ?_
    · rw [e]; exact tied_shift hμ hreach
    · rw [e]; exact tied_mono hν (by omega)
    · rw [e]
      have := reach_translate hp hreach
      simpa [Nat.add_comm] using this
    · rw [e]; exact reach_mono (subset_refl A) (by omega) hq
  have step2 : ∀ v, ν v ∧ ¬ μ v → 1 ≤ v → v ≤ r →
      lhsw K wt c (shift ν v) p (q + v) (r - v) = rhsw K wt c (shift ν v) p (q + v) (r - v) := by
    intro v hv h1 hr
    have hreach : Reach A (p + q + v) 0 v :=
      tied_forbid_reach hcp hμ hν h1 (by omega) (fun h => hv.2 (h.2 hv.1))
    have e : p + (q + v) = p + q + v := by omega
    refine ih (r - v) (by omega) c (shift ν v) p (q + v) (by omega) ?_ ?_ ?_ ?_
    · rw [e]; exact tied_mono (tied_inter hμ hν) (by omega)
    · rw [e]; exact tied_shift hν hreach
    · rw [e]; exact reach_mono (subset_refl A) (by omega) hp
    · rw [e]
      have := reach_translate hq hreach
      simpa using this
  rw [e1, e2, forbW_swap_left K wt c μ ν p q r step1, forbW_swap_right K wt c ν μ p q r step2, hS3]

/-! ### The weighted pairs `[L, H]` -/

/-- The weighted generating function of the prefixes of weight `a` on the word `P`, starting at the
offset `0` of their arm. -/
noncomputable def pfxW (wt : ℕ → ℕ → R) (P : Finset ℕ) (a : ℕ) : R :=
  open Classical in gfw wt (· ∈ P) 0 a

/-- The weighted pairs `[P, Q]` of total weight `t` with first weight in `K`. -/
noncomputable def joinW (wt : ℕ → ℕ → R) (P Q : Finset ℕ) (t : ℕ) (K : Finset ℕ) : R :=
  ∑ a ∈ K, pfxW wt P a * pfxW wt Q (t - a)

/-- `lem:exchange`, weighted form: if the words `L, H` have the hereditary component property for
`A` up to `t` and the part weights are constant on the components of the graphs `H_u` at the
offsets `u`, `u + g ≤ t`, then the weighted pairs `[L, H]` and `[H, L]` with first weight in a union
`K` of components of `{0, …, t}` agree. -/
theorem joinW_exchange {A L H : Finset ℕ} {t : ℕ} (hcp : HCP A L H t) {K : Finset ℕ}
    (hK : IsClosed A t K) (wt : ℕ → ℕ → R)
    (hW : ∀ g u s s', u + g ≤ t → Reach A u s s' → wt g s = wt g s') :
    joinW wt L H t K = joinW wt H L t K := by
  classical
  have hmain := lhsw_eq_rhsw hcp hK wt hW t (· ∈ L) (· ∈ H) 0 0 (by omega)
    ⟨{0}, ∅, Or.inl (by simp), fun o ho => by
      rw [Finset.mem_singleton.1 ho]; exact Relation.ReflTransGen.refl, by simp, by simp⟩
    ⟨∅, {0}, Or.inr (by simp), by simp, fun o ho => by
      rw [Finset.mem_singleton.1 ho]; exact Relation.ReflTransGen.refl, by simp⟩
    Relation.ReflTransGen.refl Relation.ReflTransGen.refl
  have hj : ∀ (P Q : Finset ℕ), joinW wt P Q t K =
      ∑ a ∈ range (t + 1), if a ∈ K then gfw wt (· ∈ P) 0 a * gfw wt (· ∈ Q) 0 (t - a) else 0 := by
    intro P Q
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hK.1]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [pfxW]
  rw [hj L H, hj H L]
  simpa only [lhsw, rhsw, zero_add] using hmain

end Exchange

end SkewRibbonCuts
