/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Turn
import SkewExistenceAyb.Forces.StepDown

/-!
# First-item separation at the first difference of two inputs

Two masks of excess one with head-one inputs which agree below `s`.

* `input_support`: the input is nonzero exactly on the inputs of the mask.
* `output_support`: its heat is nonzero exactly off the tests.
* `masks_agree_below`: so the two masks agree below `s`.
* `input_separation`: at the last position `t < s` of excess one, either `t = s - 1` (the cut
  before `s`), or the next wholes of the two masks end at one position `≥ s` with equal entries
  of row zero there (the equal-monic tie).
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ} {S P : Finset (Fin (n + 1))} {v : Fin (n + 1) → HField}

/-- **The input is nonzero exactly on the inputs.** -/
theorem input_support (total : S.card = P.card + 1) (hv : v ∈ homog S P) (head : v 0 = 1)
    (x : Fin (n + 1)) : v x ≠ 0 ↔ x ∈ S := by
  have v0 : v 0 ≠ 0 := by rw [head]; exact one_ne_zero
  refine ⟨fun h => by_contra fun c => h ((mem_homog.1 hv).1 x c), fun hx zero => ?_⟩
  have pos := head_forces_excess hv v0
  let W : WeakMask n :=
    { S := S.erase x
      P := P
      card_eq := by rw [card_erase_of_mem hx, total, Nat.add_sub_cancel]
      weak := fun k => by
        have e : (S.erase x).filter (· ≤ k) = (S.filter (· ≤ k)).erase x := filter_erase _ _ _
        rw [e]
        have := pos k
        have := card_erase_add_one (s := S.filter (· ≤ k)) (a := x)
        by_cases m : x ∈ S.filter (· ≤ k)
        · have := this m
          omega
        · rw [erase_eq_of_notMem m]
          omega }
  have z : v = 0 := by
    refine eq_zero_of_paddedInverse W.isPaddedInverse v (fun y hy => ?_) (mem_homog.1 hv).2
    by_cases e : y = x
    · rw [e, zero]
    · exact (mem_homog.1 hv).1 y fun c => hy (mem_erase.2 ⟨e, c⟩)
  exact v0 (congrFun z 0)

/-- **The heat of the input is nonzero exactly off the tests.** -/
theorem output_support (total : S.card = P.card + 1) (hv : v ∈ homog S P) (head : v 0 = 1)
    (p : Fin (n + 1)) : (heatSquare n *ᵥ v) p ≠ 0 ↔ p ∉ P := by
  have v0 : v 0 ≠ 0 := by rw [head]; exact one_ne_zero
  refine ⟨fun h c => h ((mem_homog.1 hv).2 p c), fun hp zero => ?_⟩
  have pos := head_forces_excess hv v0
  let W : WeakMask n :=
    { S := S
      P := insert p P
      card_eq := by rw [card_insert_of_notMem hp, total]
      weak := fun k => by
        rw [filter_insert]
        have := pos k
        split_ifs
        · have := card_insert_le p (P.filter (· ≤ k))
          omega
        · omega }
  have z : v = 0 := by
    refine eq_zero_of_paddedInverse W.isPaddedInverse v (mem_homog.1 hv).1 fun q hq => ?_
    rcases mem_insert.1 hq with e | e
    · rw [e, zero]
    · exact (mem_homog.1 hv).2 q e
  exact v0 (congrFun z 0)

/-- **The masks agree below the first difference of the inputs.** -/
theorem masks_agree_below {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))} {v₁ v₂ : Fin (n + 1) → HField}
    (t₁ : S₁.card = P₁.card + 1) (t₂ : S₂.card = P₂.card + 1) (h₁ : v₁ ∈ homog S₁ P₁)
    (h₂ : v₂ ∈ homog S₂ P₂) (e₁ : v₁ 0 = 1) (e₂ : v₂ 0 = 1) (s : ℕ)
    (agree : ∀ x : Fin (n + 1), x.val < s → v₁ x = v₂ x) (x : Fin (n + 1)) (hx : x.val < s) :
    (x ∈ S₁ ↔ x ∈ S₂) ∧ (x ∈ P₁ ↔ x ∈ P₂) := by
  refine ⟨?_, ?_⟩
  · rw [← input_support t₁ h₁ e₁, ← input_support t₂ h₂ e₂, agree x hx]
  · have heat : (heatSquare n *ᵥ v₁) x = (heatSquare n *ᵥ v₂) x := by
      change ∑ y, heatSquare n x y * v₁ y = ∑ y, heatSquare n x y * v₂ y
      refine sum_congr rfl fun y _ => ?_
      rcases le_or_gt y x with h | h
      · have : y.val ≤ x.val := h
        rw [agree y (by omega)]
      · rw [heatSquare_lower x y h, zero_mul, zero_mul]
    have a := output_support t₁ h₁ e₁ x
    have b := output_support t₂ h₂ e₂ x
    rw [heat] at a
    exact not_iff_not.1 (a.symm.trans b)

/-- **First-item separation at the first difference.**  `t` is the last position below `s` at
which the common prefix has excess one. -/
theorem input_separation {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))} {v₁ v₂ : Fin (n + 1) → HField}
    (t₁ : S₁.card = P₁.card + 1) (t₂ : S₂.card = P₂.card + 1) (h₁ : v₁ ∈ homog S₁ P₁)
    (h₂ : v₂ ∈ homog S₂ P₂) (e₁ : v₁ 0 = 1) (e₂ : v₂ 0 = 1) (s : ℕ) (s0 : 0 < s)
    (sn : s ≤ n) (agree : ∀ x : Fin (n + 1), x.val < s → v₁ x = v₂ x) :
    ∃ t : Fin (n + 1), t.val < s ∧
      (S₁.filter (· ≤ t)).card = (P₁.filter (· ≤ t)).card + 1 ∧
      (S₂.filter (· ≤ t)).card = (P₂.filter (· ≤ t)).card + 1 ∧
      (t.val + 1 = s ∨
        ∃ (W₁ W₂ : WeakMask (n - (t.val + 1))) (k : Fin (n - (t.val + 1) + 1)),
          W₁.S = window S₁ (t.val + 1) _ ∧ W₁.P = window P₁ (t.val + 1) _ ∧
          W₂.S = window S₂ (t.val + 1) _ ∧ W₂.P = window P₂ (t.val + 1) _ ∧
          W₁.stopFrom 0 = k ∧ W₂.stopFrom 0 = k ∧ s ≤ t.val + 1 + k.val ∧
          W₁.inverse 0 k = W₂.inverse 0 k) := by
  have v01 : v₁ 0 ≠ 0 := by rw [e₁]; exact one_ne_zero
  have v02 : v₂ 0 ≠ 0 := by rw [e₂]; exact one_ne_zero
  have pos₁ := head_forces_excess h₁ v01
  have pos₂ := head_forces_excess h₂ v02
  have below := masks_agree_below t₁ t₂ h₁ h₂ e₁ e₂ s agree
  have same : ∀ t : Fin (n + 1), t.val < s →
      S₁.filter (· ≤ t) = S₂.filter (· ≤ t) ∧ P₁.filter (· ≤ t) = P₂.filter (· ≤ t) := by
    intro t ts
    constructor
    all_goals
      ext x
      simp only [mem_filter]
      refine and_congr_left fun le => ?_
      have : x.val ≤ t.val := le
    · exact (below x (by omega)).1
    · exact (below x (by omega)).2
  -- the last position of excess one below `s`
  set T := univ.filter (fun t : Fin (n + 1) =>
    t.val < s ∧ (S₁.filter (· ≤ t)).card = (P₁.filter (· ≤ t)).card + 1) with hT
  have zero : (S₁.filter (· ≤ 0)).card = (P₁.filter (· ≤ 0)).card + 1 := by
    have filt : ∀ s : Finset (Fin (n + 1)), s.filter (· ≤ 0) = s.filter (· = 0) := fun s =>
      filter_congr fun x _ => Fin.le_zero_iff
    have h0S : (0 : Fin (n + 1)) ∈ S₁ := (input_support t₁ h₁ e₁ 0).1 v01
    have p := pos₁ 0
    rw [filt, filt, filter_eq', filter_eq', ite_eq_left h0S] at p ⊢
    split_ifs at p ⊢
    · exact absurd p (lt_irrefl _)
    · rfl
  have ne : T.Nonempty := ⟨0, mem_filter.2 ⟨mem_univ _, s0, zero⟩⟩
  obtain ⟨t, ht, top⟩ := T.exists_max_image id ne
  obtain ⟨_, ts, ex⟩ := mem_filter.1 ht
  have ex₂ : (S₂.filter (· ≤ t)).card = (P₂.filter (· ≤ t)).card + 1 := by
    rw [← (same t ts).1, ← (same t ts).2]
    exact ex
  refine ⟨t, ts, ex, ex₂, ?_⟩
  by_cases last : t.val + 1 = s
  · exact Or.inl last
  refine Or.inr ?_
  set a := t.val + 1 with ha
  set m := n - a with hm
  have a0 : 0 < a := by omega
  have as : a < s := by omega
  have fit : a + m = n := by omega
  have tq : (⟨a - 1, by omega⟩ : Fin (n + 1)) = t := Fin.ext (by
    change a - 1 = t.val
    omega)
  -- the suffix masks
  have suffix : ∀ (S P : Finset (Fin (n + 1))), S.card = P.card + 1 →
      (S.filter (· ≤ t)).card = (P.filter (· ≤ t)).card + 1 →
      (∀ k, (P.filter (· ≤ k)).card < (S.filter (· ≤ k)).card) →
      ∃ W : WeakMask m, W.S = window S a m ∧ W.P = window P a m := by
    intro S P total exS pos
    have split : ∀ (B : Finset (Fin (n + 1))) (k : Fin (m + 1)),
        (B.filter (· ≤ ⟨a + k.val, by have := k.isLt; omega⟩)).card
          = (B.filter (· ≤ t)).card + ((window B a m).filter (· ≤ k)).card := by
      intro B k
      have e := card_window_split B a m a0 fit k
      simp only [tq] at e
      exact e
    have bal : (window S a m).card = (window P a m).card := by
      have x := split S (Fin.last m)
      have y := split P (Fin.last m)
      rw [filter_true_of_mem (s := S) fun z _ => by
          rw [Fin.le_def]
          change z.val ≤ a + m
          omega,
        filter_true_of_mem (s := window S a m) fun z _ => Fin.le_last z] at x
      rw [filter_true_of_mem (s := P) fun z _ => by
          rw [Fin.le_def]
          change z.val ≤ a + m
          omega,
        filter_true_of_mem (s := window P a m) fun z _ => Fin.le_last z] at y
      omega
    refine ⟨⟨window S a m, window P a m, bal, fun k => ?_⟩, rfl, rfl⟩
    have x := split S k
    have y := split P k
    have := pos ⟨a + k.val, by have := k.isLt; omega⟩
    omega
  obtain ⟨W₁, S1, P1⟩ := suffix S₁ P₁ t₁ ex pos₁
  obtain ⟨W₂, S2, P2⟩ := suffix S₂ P₂ t₂ ex₂ pos₂
  -- the inputs on the suffix are the weak solves of the load of the common prefix
  set V : (Fin (n + 1) → HField) → PowerSeries HField := fun v =>
    PowerSeries.mk fun x => if h : x < n + 1 then v ⟨x, h⟩ else 0 with hV
  have Vc : ∀ (v : Fin (n + 1) → HField) (x : Fin (n + 1)), coeff x.val (V v) = v x := by
    intro v x
    rw [hV, PowerSeries.coeff_mk, dite_eq_left x.isLt]
  have Vv : ∀ v : Fin (n + 1) → HField, vec n (V v) = v := fun v => funext fun x => Vc v x
  have solve : ∀ (v : Fin (n + 1) → HField) (S P : Finset (Fin (n + 1))) (W : WeakMask m),
      v ∈ homog S P → W.S = window S a m → W.P = window P a m →
      vec m (PowerSeries.mk fun k => coeff (a + k) (V v))
        = -(W.inverse *ᵥ fun l => postForce (V v) a l) := by
    intro v S P W hv WS WP
    refine continuation_eq W.isPaddedInverse (V v) _ a (fun x hx => ?_) (fun p hp => ?_)
    · have xm := x.isLt
      have q : a + x.val < n + 1 := by omega
      rw [PowerSeries.coeff_mk, show a + x.val = (⟨a + x.val, q⟩ : Fin (n + 1)).val from rfl, Vc]
      refine (mem_homog.1 hv).1 _ fun c => hx ?_
      rw [WS, mem_window]
      exact ⟨_, c, rfl⟩
    · have whole : (PowerSeries.trunc a (V v) : PowerSeries HField)
          + PowerSeries.X ^ a * (PowerSeries.mk fun k => coeff (a + k) (V v)) = V v := by
        ext k
        rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
          PowerSeries.coeff_X_pow_mul']
        simp only [PowerSeries.coeff_mk]
        by_cases hk : k < a
        · rw [ite_eq_left hk, ite_eq_right (by omega), add_zero]
        · rw [ite_eq_right hk, ite_eq_left (by omega), zero_add,
            Nat.add_sub_cancel' (by omega)]
      rw [WP, mem_window] at hp
      obtain ⟨q, qP, qv⟩ := hp
      rw [whole, ← qv]
      have z := (mem_homog.1 hv).2 q qP
      rw [heatSquare_eq_toep, ← Vv v, toep_mulVec_vec] at z
      exact z
  have force : ∀ l, postForce (V v₁) a l = postForce (V v₂) a l := by
    intro l
    refine sum_congr rfl fun k hk => ?_
    have ka := mem_range.1 hk
    have q : k < n + 1 := by omega
    rw [show k = (⟨k, q⟩ : Fin (n + 1)).val from rfl, Vc, Vc, agree _ (by
      change k < s
      omega)]
  have u0 : coeff 0 (V v₁) = 1 := by
    have := Vc v₁ 0
    rwa [Fin.val_zero, e₁] at this
  -- the prefix of the input has excess one, so it uses low letters
  have low : ∀ k < a, coeff k (V v₁) ∈ lettersBefore a := by
    intro k hk
    have mem : vec t.val (V v₁) ∈ homog (window S₁ 0 t.val) (window P₁ 0 t.val) := by
      have full := (vec_mem_homog_iff S₁ P₁ (V v₁)).1 (by rw [Vv]; exact h₁)
      have tn := t.isLt
      refine (vec_mem_homog_iff _ _ _).2 ⟨fun x hx => ?_, fun p hp => ?_⟩
      · have xt := x.isLt
        refine full.1 ⟨x.val, by omega⟩ fun c => hx (mem_window.2 ⟨_, c, ?_⟩)
        change x.val = 0 + x.val
        omega
      · obtain ⟨q, qP, qv⟩ := mem_window.1 hp
        have := full.2 q qP
        rwa [qv, zero_add] at this
    have cnt : ∀ B : Finset (Fin (n + 1)), (window B 0 t.val).card
        = (B.filter (· ≤ t)).card := by
      intro B
      have tn := t.isLt
      refine card_bij (fun k _ => ⟨k.val, by have := k.isLt; omega⟩) (fun k hk => ?_)
        (fun a₁ _ a₂ _ e => Fin.ext (by simpa using congrArg Fin.val e)) fun x hx => ?_
      · obtain ⟨y, yB, yv⟩ := mem_window.1 hk
        have kt := k.isLt
        refine mem_filter.2 ⟨?_, ?_⟩
        · have e : (⟨k.val, by omega⟩ : Fin (n + 1)) = y := Fin.ext (by
            change k.val = y.val
            omega)
          exact e ▸ yB
        · rw [Fin.le_def]
          change k.val ≤ t.val
          omega
      · obtain ⟨xB, xt⟩ := mem_filter.1 hx
        have xt' : x.val ≤ t.val := xt
        refine ⟨⟨x.val, by omega⟩, mem_window.2 ⟨x, xB, ?_⟩, rfl⟩
        change x.val = 0 + x.val
        omega
    have l := homog_low (by rw [cnt, cnt]; exact ex) mem (by
      change coeff (0 : Fin (t.val + 1)).val (V v₁) = 1
      rwa [Fin.val_zero]) ⟨k, by omega⟩
    exact l
  have psi : ((W₂.inverse - W₁.inverse) *ᵥ
      fun l : Fin (m + 1) => postForce (V v₁) a l.val) 0 = 0 := by
    have r₁ := congrFun (solve v₁ S₁ P₁ W₁ h₁ S1 P1) 0
    have r₂ := congrFun (solve v₂ S₂ P₂ W₂ h₂ S2 P2) 0
    have eq0 : vec m (PowerSeries.mk fun k => coeff (a + k) (V v₁)) 0
        = vec m (PowerSeries.mk fun k => coeff (a + k) (V v₂)) 0 := by
      have q : a < n + 1 := by omega
      simp only [vec, PowerSeries.coeff_mk, Fin.val_zero, add_zero]
      rw [show a = (⟨a, q⟩ : Fin (n + 1)).val from rfl, Vc, Vc]
      exact agree _ as
    rw [eq0, r₂, Pi.neg_apply, Pi.neg_apply, neg_inj] at r₁
    rw [sub_mulVec, Pi.sub_apply]
    simp only [← force] at r₁
    exact sub_eq_zero.2 r₁
  obtain ⟨_, stops, rows⟩ := masks_separation W₁ W₂ a0 (V v₁) u0 low psi
  set k := W₂.stopFrom 0 with hk
  have long : s ≤ a + k.val := by
    by_contra c
    have km := k.isLt
    have stop : W₂.IsStop k := (W₂.stopFrom_spec 0).2
    have q : a + k.val < n + 1 := by omega
    have x := card_window_split S₂ a m a0 fit k
    have y := card_window_split P₂ a m a0 fit k
    simp only [tq] at x y
    rw [← S2] at x
    rw [← P2] at y
    have z : (W₂.S.filter (· ≤ k)).card = (W₂.P.filter (· ≤ k)).card := stop
    set t' : Fin (n + 1) := ⟨a + k.val, q⟩ with ht'
    have t's : t'.val < s := by
      change a + k.val < s
      omega
    have mem : t' ∈ T := by
      refine mem_filter.2 ⟨mem_univ _, t's, ?_⟩
      rw [(same t' t's).1, (same t' t's).2, x, y]
      omega
    have : t'.val ≤ t.val := top t' mem
    change a + k.val ≤ t.val at this
    omega
  exact ⟨W₁, W₂, k, S1, P1, S2, P2, stops, rfl, long, rows k (by omega)⟩

end SkewExistenceAyb.Forces
