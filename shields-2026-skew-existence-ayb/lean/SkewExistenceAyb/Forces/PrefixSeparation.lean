/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.FirstCut
import SkewExistenceAyb.Forces.Bottom

/-!
# First-item separation after a common prefix

Prefixing a mask `W` by a common mask of excess one gives two connected words with a common cut,
so `lem:first-coefficient` applies at the first position of `W`.  Hence `ψ_0 = 0` makes the two
first wholes identical, with no bound on their widths.

* `next_item_eq`: two masks of excess one agreeing below a common cut, with equal inputs at the
  first position after it, have the same next whole.
* `row_zero_of_psi`: the `zeroth` fact of `lem:whole-force`.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **The next whole** after a common cut is determined by the input at its first position. -/
theorem next_item_eq {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))} {v₁ v₂ : Fin (n + 1) → HField}
    (t₁ : S₁.card = P₁.card + 1) (t₂ : S₂.card = P₂.card + 1) (h₁ : v₁ ∈ homog S₁ P₁)
    (h₂ : v₂ ∈ homog S₂ P₂) (e₁ : v₁ 0 = 1) (e₂ : v₂ 0 = 1) (l : Fin (n + 1)) (l1 : 0 < l.val)
    (cut : (S₁.filter fun x => x.val < l.val).card = (P₁.filter fun x => x.val < l.val).card + 1)
    (below : ∀ x : Fin (n + 1), x.val < l.val → (x ∈ S₁ ↔ x ∈ S₂) ∧ (x ∈ P₁ ↔ x ∈ P₂))
    (value : v₁ l = v₂ l) :
    ∃ e : Fin (n + 1), l ≤ e ∧ (∀ x ≤ e, (x ∈ S₁ ↔ x ∈ S₂) ∧ (x ∈ P₁ ↔ x ∈ P₂)) ∧
      (S₁.filter (· ≤ e)).card = (P₁.filter (· ≤ e)).card + 1 := by
  have ln := l.isLt
  obtain ⟨A, hA, sA, lA, gA⟩ := word_of_mask t₁ h₁ e₁
  obtain ⟨B, hB, sB, lB, gB⟩ := word_of_mask t₂ h₂ e₂
  have wordsBelow : ∀ k < l.val, wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    intro k hk
    have kn : k < n + 1 := by omega
    obtain ⟨y1, x1, _⟩ := lA ⟨k, kn⟩
    obtain ⟨y2, x2, _⟩ := lB ⟨k, kn⟩
    obtain ⟨bs, bp⟩ := below ⟨k, kn⟩ hk
    exact ⟨x2.trans ((if_congr bp.symm rfl rfl).trans x1.symm),
      y2.trans ((if_congr bs.symm rfl rfl).trans y1.symm)⟩
  set t : Fin (n + 1) := ⟨l.val - 1, by omega⟩ with ht
  have tl : t.val = l.val - 1 := rfl
  have fil : ∀ T : Finset (Fin (n + 1)), (T.filter fun x => x.val < l.val) = T.filter (· ≤ t) :=
    fun T => filter_congr fun x _ => by
      rw [Fin.le_def]
      omega
  have hA1 : heightB A (l.val - 1) = 1 := by
    have g := gA t
    rw [fil, fil] at cut
    change heightB A (l.val - 1) = _ at g
    rw [g]
    omega
  have hB1 : heightB B (l.val - 1) = 1 := by
    rw [← hA1]
    unfold heightB wordHeight
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [(wordsBelow i (by omega)).1, (wordsBelow i (by omega)).2]
  have cutA : IsCut A (l.val - 1) := ⟨by omega, hA1⟩
  have cutB : IsCut B (l.val - 1) := ⟨by omega, hB1⟩
  have itemEnd : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = n + 1 →
      IsCut D (l.val - 1) → ∃ e, e < n + 1 ∧ ItemEnd D l.val e := by
    intro D hD sD cutD
    have h := exists_item_of_cut (closedWord_wordX_wordY hD) (a := l.val) l1 (by omega) cutD.2
    rcases h with neutral | ⟨b, bN, item⟩
    · exact ⟨l.val, ln, ⟨by omega, neutral.2.2⟩, Or.inl rfl⟩
    · exact ⟨b, by omega, ⟨bN, item.ret⟩, Or.inr item⟩
  obtain ⟨eA, eAn, endA⟩ := itemEnd hA sA cutA
  obtain ⟨eB, _, endB⟩ := itemEnd hB sB cutB
  have at_l : uA hA l.val = uA hB l.val := by
    rw [(lA l).2.2, (lB l).2.2, value]
  have same : eA = eB ∧ ∀ k, l.val ≤ k → k ≤ eA →
      wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    by_contra c
    have differs : eA ≠ eB ∨ ∃ k, l.val ≤ k ∧ k ≤ eA ∧
        ¬(wordX B k = wordX A k ∧ wordY B k = wordY A k) := by
      by_cases e : eA = eB
      · refine Or.inr ?_
        by_contra c'
        exact c ⟨e, fun k k1 k2 => by_contra fun d => c' ⟨k, k1, k2, d⟩⟩
      · exact Or.inl e
    obtain ⟨_, ⟨a, _, _, simple⟩, _⟩ := first_coefficient_spans hA hB (l := l.val) l1 cutA
      wordsBelow endA endB differs
    rw [at_l, sub_self] at simple
    rcases simple with z | z
    · exact dh_ne_zero_of_simple (Or.inl z) (dh_zero _)
    · exact dh_ne_zero_of_simple (Or.inr z) (dh_zero _)
  have le := endA.le
  have words : ∀ k ≤ eA, wordX B k = wordX A k ∧ wordY B k = wordY A k := by
    intro k hk
    rcases Nat.lt_or_ge k l.val with h | h
    · exact wordsBelow k h
    · exact same.2 k h hk
  refine ⟨⟨eA, eAn⟩, by rw [Fin.le_def]; exact le, fun x hx => ?_, ?_⟩
  · have xe : x.val ≤ eA := hx
    obtain ⟨y1, x1, _⟩ := lA x
    obtain ⟨y2, x2, _⟩ := lB x
    have w := words x.val xe
    rw [x2, x1, y2, y1] at w
    have bit : ∀ p q : Prop, [Decidable p] → [Decidable q] →
        (if p then (1 : ℤ) else 0) = (if q then 1 else 0) → (q ↔ p) := by
      intro p q _ _ h
      by_cases a : p <;> by_cases b : q <;> simp [a, b] at h ⊢
    exact ⟨bit _ _ w.2, bit _ _ w.1⟩
  · have g := gA ⟨eA, eAn⟩
    change heightB A eA = _ at g
    rw [endA.1.2] at g
    omega

/-! ### Prefixing a mask -/

variable {M z : ℕ}

private noncomputable def prefixed (z : ℕ) (T : Finset (Fin z)) (W : Finset (Fin (M + 1))) :
    Finset (Fin (z + M + 1)) :=
  T.image (fun x => (⟨x.val, by have := x.isLt; omega⟩ : Fin (z + M + 1)))
    ∪ W.image (fun x => (⟨z + x.val, by have := x.isLt; omega⟩ : Fin (z + M + 1)))

private theorem mem_prefixed_low (T : Finset (Fin z)) (W : Finset (Fin (M + 1)))
    (x : Fin (z + M + 1)) (h : x.val < z) : x ∈ prefixed z T W ↔ ⟨x.val, h⟩ ∈ T := by
  unfold prefixed
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨y, hy, e⟩ | ⟨y, _, e⟩)
    · have : (⟨x.val, h⟩ : Fin z) = y := Fin.ext (by
        have q := congrArg Fin.val e
        exact q.symm)
      exact this ▸ hy
    · have q := congrArg Fin.val e
      change z + y.val = x.val at q
      omega
  · exact fun hx => Or.inl ⟨_, hx, Fin.ext rfl⟩

private theorem mem_prefixed_high (T : Finset (Fin z)) (W : Finset (Fin (M + 1)))
    (y : Fin (M + 1)) (x : Fin (z + M + 1)) (h : x.val = z + y.val) :
    x ∈ prefixed z T W ↔ y ∈ W := by
  unfold prefixed
  rw [mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨u, _, e⟩ | ⟨u, hu, e⟩)
    · have q := congrArg Fin.val e
      change u.val = x.val at q
      have := u.isLt
      omega
    · have q := congrArg Fin.val e
      change z + u.val = x.val at q
      have : y = u := Fin.ext (by omega)
      exact this ▸ hu
  · exact fun hy => Or.inr ⟨y, hy, Fin.ext (by change z + y.val = x.val; omega)⟩

private theorem count_prefixed (T : Finset (Fin z)) (W : Finset (Fin (M + 1))) (k : ℕ) :
    ((prefixed z T W).filter fun x => x.val ≤ k).card
      = (T.filter fun x => x.val ≤ k).card + (W.filter fun x => z + x.val ≤ k).card := by
  have i1 : Function.Injective
      (fun x : Fin z => (⟨x.val, by have := x.isLt; omega⟩ : Fin (z + M + 1))) :=
    fun a b e => Fin.ext (by simpa using congrArg Fin.val e)
  have i2 : Function.Injective
      (fun x : Fin (M + 1) => (⟨z + x.val, by have := x.isLt; omega⟩ : Fin (z + M + 1))) :=
    fun a b e => Fin.ext (by simpa using congrArg Fin.val e)
  unfold prefixed
  rw [filter_union, filter_image, filter_image, card_union_of_disjoint,
    card_image_of_injective _ i1, card_image_of_injective _ i2]
  refine disjoint_left.2 fun x h1 h2 => ?_
  obtain ⟨u, _, e1⟩ := mem_image.1 h1
  obtain ⟨y, _, e2⟩ := mem_image.1 h2
  have a := congrArg Fin.val e1
  have b := congrArg Fin.val e2
  change u.val = x.val at a
  change z + y.val = x.val at b
  have := u.isLt
  omega

/-- The head-one input of a prefixed mask, and its values on `W`. -/
private theorem prefixed_input (z0 : 0 < z) {SU PU : Finset (Fin z)}
    (total : SU.card = PU.card + 1) (u : PowerSeries HField) (u0 : coeff 0 u = 1)
    (usupp : ∀ x : Fin z, x ∉ SU → coeff x.val u = 0)
    (utest : ∀ p ∈ PU, coeff p.val (hS * u) = 0)
    (upos : ∀ k < z, (PU.filter fun x => x.val ≤ k).card < (SU.filter fun x => x.val ≤ k).card)
    (W : WeakMask M) :
    (prefixed z SU W.S).card = (prefixed z PU W.P).card + 1 ∧
      ∃ v ∈ homog (prefixed z SU W.S) (prefixed z PU W.P), v 0 = 1 ∧
        v ⟨z, by omega⟩ = -(W.inverse *ᵥ fun l : Fin (M + 1) => postForce u z l.val) 0 := by
  set S := prefixed z SU W.S with hSd
  set P := prefixed z PU W.P with hPd
  have all : ∀ (T : Finset (Fin z)) (V : Finset (Fin (M + 1))),
      (prefixed z T V).card = T.card + V.card := by
    intro T V
    have c := count_prefixed T V (z + M)
    rw [filter_true_of_mem (s := prefixed z T V) fun x _ => by have := x.isLt; omega,
      filter_true_of_mem (s := T) fun x _ => by have := x.isLt; omega,
      filter_true_of_mem (s := V) fun x _ => by have := x.isLt; omega] at c
    exact c
  have excess : S.card = P.card + 1 := by
    rw [hSd, hPd, all, all, W.card_eq, total]
    omega
  have pos : ∀ k : Fin (z + M + 1), (P.filter (· ≤ k)).card < (S.filter (· ≤ k)).card := by
    intro k
    have e : ∀ T : Finset (Fin (z + M + 1)),
        T.filter (· ≤ k) = T.filter fun x => x.val ≤ k.val := fun _ => rfl
    rw [e, e, hSd, hPd, count_prefixed, count_prefixed]
    rcases Nat.lt_or_ge k.val z with h | h
    · have no : ∀ V : Finset (Fin (M + 1)), (V.filter fun x => z + x.val ≤ k.val) = ∅ :=
        fun V => filter_false_of_mem fun x _ => by omega
      rw [no, no, card_empty]
      exact Nat.add_lt_add_right (upos _ h) _
    · have full : ∀ T : Finset (Fin z), (T.filter fun x => x.val ≤ k.val) = T := fun T =>
        filter_true_of_mem fun x _ => by have := x.isLt; omega
      have q : k.val - z < M + 1 := by have := k.isLt; omega
      have cnt : ∀ V : Finset (Fin (M + 1)), (V.filter fun x => z + x.val ≤ k.val)
          = V.filter (· ≤ ⟨k.val - z, q⟩) := fun V => filter_congr fun x _ => by
        rw [Fin.le_def]
        change z + x.val ≤ k.val ↔ x.val ≤ k.val - z
        omega
      rw [full, full, cnt, cnt, total]
      have := W.weak ⟨k.val - z, q⟩
      omega
  obtain ⟨v, vm, vne, _⟩ := homog_line excess fun k => (pos k).le
  have v0 := homog_head_ne_zero excess pos vm vne
  set v' : Fin (z + M + 1) → HField := (v 0)⁻¹ • v with hv'
  have vm' : v' ∈ homog S P := (homog S P).smul_mem _ vm
  have head : v' 0 = 1 := by
    rw [hv', Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ v0]
  refine ⟨excess, v', vm', head, ?_⟩
  set V : PowerSeries HField :=
    PowerSeries.mk fun x => if h : x < z + M + 1 then v' ⟨x, h⟩ else 0 with hV
  have Vc : ∀ x : Fin (z + M + 1), coeff x.val V = v' x := by
    intro x
    rw [hV, PowerSeries.coeff_mk, dite_eq_left x.isLt]
  have Vv : vec (z + M) V = v' := funext Vc
  have heat : heatSquare (z + M) *ᵥ v' = vec (z + M) (hS * V) := by
    rw [← Vv, heatSquare_eq_toep, toep_mulVec_vec]
  -- below `z` the input is the unit of the prefix
  have low : ∀ t < z, coeff t V = coeff t u := by
    obtain ⟨m, rfl⟩ : ∃ m, z = m + 1 := ⟨z - 1, by omega⟩
    have weakU : ∀ k : Fin (m + 1), (PU.filter (· ≤ k)).card ≤ (SU.filter (· ≤ k)).card :=
      fun k => (upos k.val k.isLt).le
    obtain ⟨g, gm, gne, line⟩ := homog_line total weakU
    have um : vec m u ∈ homog SU PU := by
      refine (vec_mem_homog_iff _ _ _).2 ⟨fun x hx => usupp x hx, fun p hp => utest p hp⟩
    have Vm : vec m V ∈ homog SU PU := by
      refine (vec_mem_homog_iff _ _ _).2 ⟨fun x hx => ?_, fun p hp => ?_⟩
      · have xl := x.isLt
        have q : x.val < m + 1 + M + 1 := by omega
        rw [show x.val = (⟨x.val, q⟩ : Fin (m + 1 + M + 1)).val from rfl, Vc]
        refine (mem_homog.1 vm').1 _ fun c => hx ?_
        rw [hSd, mem_prefixed_low _ _ _ (show (⟨x.val, q⟩ : Fin (m + 1 + M + 1)).val < m + 1
          from xl)] at c
        exact c
      · have pl := p.isLt
        have q : p.val < m + 1 + M + 1 := by omega
        have c : (⟨p.val, q⟩ : Fin (m + 1 + M + 1)) ∈ P := by
          rw [hPd, mem_prefixed_low _ _ _ (show (⟨p.val, q⟩ : Fin (m + 1 + M + 1)).val < m + 1
            from pl)]
          exact hp
        have t := (mem_homog.1 vm').2 _ c
        rwa [heat] at t
    obtain ⟨a, ha⟩ := line _ um
    obtain ⟨b, hb⟩ := line _ Vm
    have one : ∀ (F : PowerSeries HField) (c : HField), coeff 0 F = 1 → vec m F = c • g →
        c * g 0 = 1 := by
      intro F c F0 e
      have := congrFun e 0
      rw [Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
      exact F0
    have ab : a = b := by
      have x := one u a u0 ha
      have y := one V b (by
        have q := Vc 0
        rwa [Fin.val_zero, head] at q) hb
      have g0 : g 0 ≠ 0 := fun c => by
        rw [c, mul_zero] at x
        exact zero_ne_one x
      exact mul_right_cancel₀ g0 (x.trans y.symm)
    intro t ht
    have e : vec m V = vec m u := by rw [hb, ha, ab]
    exact congrFun e ⟨t, ht⟩
  have force : ∀ l, postForce V z l = postForce u z l := fun l =>
    sum_congr rfl fun k hk => by rw [low k (mem_range.1 hk)]
  have sol := continuation_eq W.isPaddedInverse V
    (PowerSeries.mk fun k => coeff (z + k) V) z (fun x hx => by
      have xl := x.isLt
      have q : z + x.val < z + M + 1 := by omega
      rw [PowerSeries.coeff_mk, show z + x.val = (⟨z + x.val, q⟩ : Fin (z + M + 1)).val from rfl,
        Vc]
      refine (mem_homog.1 vm').1 _ fun c => hx ?_
      rw [hSd] at c
      exact (mem_prefixed_high _ _ x _ rfl).1 c) (fun p hp => by
      have pl := p.isLt
      have q : z + p.val < z + M + 1 := by omega
      have whole : (PowerSeries.trunc z V : PowerSeries HField)
          + PowerSeries.X ^ z * (PowerSeries.mk fun k => coeff (z + k) V) = V := by
        ext k
        rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
          PowerSeries.coeff_X_pow_mul']
        simp only [PowerSeries.coeff_mk]
        by_cases hk : k < z
        · rw [ite_eq_left hk, ite_eq_right (by omega), add_zero]
        · rw [ite_eq_right hk, ite_eq_left (by omega), zero_add, Nat.add_sub_cancel' (by omega)]
      rw [whole]
      have c : (⟨z + p.val, q⟩ : Fin (z + M + 1)) ∈ P := by
        rw [hPd]
        exact (mem_prefixed_high _ _ p _ rfl).2 hp
      have t := (mem_homog.1 vm').2 _ c
      rwa [heat] at t)
  have r := congrFun sol 0
  have zl : z < z + M + 1 := by omega
  rw [show (fun l : Fin (M + 1) => postForce V z l.val)
    = fun l : Fin (M + 1) => postForce u z l.val from funext fun l => force l.val] at r
  rw [vec, PowerSeries.coeff_mk, Fin.val_zero, add_zero,
    show z = (⟨z, zl⟩ : Fin (z + M + 1)).val from rfl, Vc] at r
  exact r

/-- **First-item separation.**  `u` is the head-one input of a positive prefix `(SU, PU)` of
excess one on `[0, z)`.  If `ψ_0 = 0` for the force of date `z`, rows zero of the two weak
inverses agree. -/
theorem row_zero_of_psi (z0 : 0 < z) {SU PU : Finset (Fin z)} (total : SU.card = PU.card + 1)
    (u : PowerSeries HField) (u0 : coeff 0 u = 1)
    (usupp : ∀ x : Fin z, x ∉ SU → coeff x.val u = 0)
    (utest : ∀ p ∈ PU, coeff p.val (hS * u) = 0)
    (upos : ∀ k < z, (PU.filter fun x => x.val ≤ k).card < (SU.filter fun x => x.val ≤ k).card)
    (W₁ W₂ : WeakMask M)
    (psi : ((W₂.inverse - W₁.inverse) *ᵥ fun l : Fin (M + 1) => postForce u z l.val) 0 = 0) :
    W₁.inverse 0 = W₂.inverse 0 := by
  obtain ⟨t₁, v₁, h₁, e₁, x₁⟩ := prefixed_input z0 total u u0 usupp utest upos W₁
  obtain ⟨t₂, v₂, h₂, e₂, x₂⟩ := prefixed_input z0 total u u0 usupp utest upos W₂
  have zl : z < z + M + 1 := by omega
  have value : v₁ ⟨z, zl⟩ = v₂ ⟨z, zl⟩ := by
    rw [x₁, x₂]
    rw [sub_mulVec, Pi.sub_apply, sub_eq_zero] at psi
    exact congrArg Neg.neg psi.symm
  have below : ∀ x : Fin (z + M + 1), x.val < z →
      (x ∈ prefixed z SU W₁.S ↔ x ∈ prefixed z SU W₂.S) ∧
        (x ∈ prefixed z PU W₁.P ↔ x ∈ prefixed z PU W₂.P) := by
    intro x hx
    rw [mem_prefixed_low _ _ _ hx, mem_prefixed_low _ _ _ hx, mem_prefixed_low _ _ _ hx,
      mem_prefixed_low _ _ _ hx]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have cut : ((prefixed z SU W₁.S).filter fun x => x.val < z).card
      = ((prefixed z PU W₁.P).filter fun x => x.val < z).card + 1 := by
    have c : ∀ (T : Finset (Fin z)) (V : Finset (Fin (M + 1))),
        ((prefixed z T V).filter fun x => x.val < z).card = T.card := by
      intro T V
      have e : ((prefixed z T V).filter fun x => x.val < z)
          = (prefixed z T V).filter fun x => x.val ≤ z - 1 :=
        filter_congr fun x _ => by omega
      rw [e, count_prefixed, filter_true_of_mem (s := T) fun x _ => by have := x.isLt; omega,
        filter_false_of_mem (s := V) fun x _ => by omega, card_empty, add_zero]
    rw [c, c]
    exact total
  obtain ⟨e, le, agree, one⟩ := next_item_eq t₁ t₂ h₁ h₂ e₁ e₂ ⟨z, zl⟩ z0 cut below value
  have ze : z ≤ e.val := le
  have el := e.isLt
  set k : Fin (M + 1) := ⟨e.val - z, by omega⟩ with hk
  have kv : k.val = e.val - z := rfl
  have hi : ∀ (y : Fin (M + 1)), y ≤ k → (y ∈ W₁.S ↔ y ∈ W₂.S) ∧ (y ∈ W₁.P ↔ y ∈ W₂.P) := by
    intro y hy
    have yk : y.val ≤ e.val - z := hy
    have q : z + y.val < z + M + 1 := by have := y.isLt; omega
    have a := agree ⟨z + y.val, q⟩ (by
      rw [Fin.le_def]
      change z + y.val ≤ e.val
      omega)
    rwa [mem_prefixed_high _ _ y _ rfl, mem_prefixed_high _ _ y _ rfl,
      mem_prefixed_high _ _ y _ rfl, mem_prefixed_high _ _ y _ rfl] at a
  have hS' : W₁.S.filter (· ≤ k) = W₂.S.filter (· ≤ k) := by
    ext y
    rw [mem_filter, mem_filter]
    exact and_congr_left fun h => (hi y h).1
  have hP' : W₁.P.filter (· ≤ k) = W₂.P.filter (· ≤ k) := by
    ext y
    rw [mem_filter, mem_filter]
    exact and_congr_left fun h => (hi y h).2
  have stop₁ : W₁.IsStop k := by
    have c : ∀ (T : Finset (Fin z)) (V : Finset (Fin (M + 1))),
        ((prefixed z T V).filter (· ≤ e)).card = T.card + (V.filter (· ≤ k)).card := by
      intro T V
      have f : (prefixed z T V).filter (· ≤ e)
          = (prefixed z T V).filter fun x => x.val ≤ e.val := rfl
      rw [f, count_prefixed, filter_true_of_mem (s := T) fun x _ => by have := x.isLt; omega]
      congr 2
      refine filter_congr fun x _ => ?_
      rw [Fin.le_def, kv]
      omega
    rw [c, c, total] at one
    unfold IsStop
    omega
  have stop₂ : W₂.IsStop k := by
    unfold IsStop at stop₁ ⊢
    rw [← hS', ← hP']
    exact stop₁
  exact row_zero_eq_of_common_stop W₁ W₂ k stop₁ stop₂ hS' hP'

end SkewExistenceAyb.Forces
