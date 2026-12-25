/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Wiring
import SkewExistenceAyb.Forces.SlabTop

/-!
# The conditions at the top level, and the top functional in `ForceSetting`

On `[0, col]` let `U, U'` be the initial masks of the two headings, `I, I'` the free heads, each
with at most one gain over its `U`, and `L = (U')^*` contained in `U`.  At the top row
`A = col - R`:

* `top_excess`: the union `(U ∪ I)[A, col]` has excess at most one.
* `cut_before_top`: once the union has excess one, `U` has a cut before `A`.
* `top_conditions`: the union excess, `Z_k` contained and `P_k, P'_k` of excess one, on both
  headings.
* `top_endings`: the two top endings with these conditions.
* `top_field_of_word`: the `top` fact of `lem:whole-force` for a free head of a word.

The gain bound (the column has full retained rank one) and `L` contained in `U` are hypotheses.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {col R : ℕ}

/-- The counts of a mask split before the top row. -/
private theorem split_top (T : Finset (Fin (col + 1))) (RA : R < col - R) :
    T.card = (T.filter fun x => x.val < col - R).card + (window T (col - R) R).card := by
  have e := card_window_split T (col - R) R (by omega) (by omega) (Fin.last R)
  rw [filter_true_of_mem (s := T) fun x _ => by
      rw [Fin.le_def]
      simp only [Fin.val_last]
      have := x.isLt
      omega,
    filter_true_of_mem (s := window T (col - R) R) fun x _ => Fin.le_last x] at e
  rw [e]
  congr 1
  refine congrArg card (filter_congr fun x _ => ?_)
  rw [Fin.le_def]
  change x.val ≤ col - R - 1 ↔ x.val < col - R
  omega

/-- A mask of excess one with a head-one input is positive before the top row. -/
private theorem positive_top {S P : Finset (Fin (col + 1))} {u : PowerSeries HField}
    (u0 : coeff 0 u = 1) (mem : vec col u ∈ homog S P) (RA : R < col - R) :
    (P.filter fun x => x.val < col - R).card < (S.filter fun x => x.val < col - R).card := by
  have ne : vec col u 0 ≠ 0 := by
    change coeff (0 : Fin (col + 1)).val u ≠ 0
    rw [Fin.val_zero, u0]
    exact one_ne_zero
  have p := head_forces_excess mem ne ⟨col - R - 1, by omega⟩
  have e : ∀ T : Finset (Fin (col + 1)), (T.filter fun x => x.val < col - R)
      = T.filter (· ≤ ⟨col - R - 1, by omega⟩) := fun T => filter_congr fun x _ => by
    rw [Fin.le_def]
    change x.val < col - R ↔ x.val ≤ col - R - 1
    omega
  rw [e, e]
  exact p

/-- **The union excess at the top** is at most one. -/
theorem top_excess {SU PU SI PI : Finset (Fin (col + 1))} (total : SU.card = PU.card + 1)
    {u : PowerSeries HField} (u0 : coeff 0 u = 1) (mem : vec col u ∈ homog SU PU)
    (gain : (SI \ SU).card + (PU \ PI).card ≤ 1) (RA : R < col - R) :
    (window (SU ∪ SI) (col - R) R).card ≤ (window (PU ∩ PI) (col - R) R).card + 1 := by
  have pos := positive_top u0 mem RA
  have a := split_top SU RA
  have b := split_top PU RA
  have up : (window (SU ∪ SI) (col - R) R).card
      ≤ (window SU (col - R) R).card + (SI \ SU).card := by
    have sub : window (SU ∪ SI) (col - R) R
        ⊆ window SU (col - R) R ∪ window (SI \ SU) (col - R) R := by
      intro k hk
      obtain ⟨x, hx, e⟩ := mem_window.1 hk
      rw [mem_union, mem_window, mem_window]
      by_cases h : x ∈ SU
      · exact Or.inl ⟨x, h, e⟩
      exact Or.inr ⟨x, mem_sdiff.2 ⟨(mem_union.1 hx).resolve_left h, h⟩, e⟩
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    rw [card_window _ (by omega)]
    exact card_filter_le _ _
  have down : (window PU (col - R) R).card
      ≤ (window (PU ∩ PI) (col - R) R).card + (PU \ PI).card := by
    have sub : window PU (col - R) R
        ⊆ window (PU ∩ PI) (col - R) R ∪ window (PU \ PI) (col - R) R := by
      intro k hk
      obtain ⟨x, hx, e⟩ := mem_window.1 hk
      rw [mem_union, mem_window, mem_window]
      by_cases h : x ∈ PI
      · exact Or.inl ⟨x, mem_inter.2 ⟨hx, h⟩, e⟩
      exact Or.inr ⟨x, mem_sdiff.2 ⟨hx, h⟩, e⟩
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    rw [card_window _ (by omega)]
    exact card_filter_le _ _
  omega

/-- **The cut before the top row.**  Once the union has excess one, the mass of `U` is sharp. -/
theorem cut_before_top {SU PU SI PI : Finset (Fin (col + 1))} (total : SU.card = PU.card + 1)
    {u : PowerSeries HField} (u0 : coeff 0 u = 1) (mem : vec col u ∈ homog SU PU)
    (gain : (SI \ SU).card + (PU \ PI).card ≤ 1) (RA : R < col - R)
    (one : (window (SU ∪ SI) (col - R) R).card = (window (PU ∩ PI) (col - R) R).card + 1) :
    (SU.filter fun x => x.val < col - R).card
        = (PU.filter fun x => x.val < col - R).card + 1 ∧
      (window SU (col - R) R).card = (window PU (col - R) R).card := by
  have pos := positive_top u0 mem RA
  have a := split_top SU RA
  have b := split_top PU RA
  have up : (window (SU ∪ SI) (col - R) R).card
      ≤ (window SU (col - R) R).card + (SI \ SU).card := by
    have sub : window (SU ∪ SI) (col - R) R
        ⊆ window SU (col - R) R ∪ window (SI \ SU) (col - R) R := by
      intro k hk
      obtain ⟨x, hx, e⟩ := mem_window.1 hk
      rw [mem_union, mem_window, mem_window]
      by_cases h : x ∈ SU
      · exact Or.inl ⟨x, h, e⟩
      exact Or.inr ⟨x, mem_sdiff.2 ⟨(mem_union.1 hx).resolve_left h, h⟩, e⟩
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    rw [card_window _ (by omega)]
    exact card_filter_le _ _
  have down : (window PU (col - R) R).card
      ≤ (window (PU ∩ PI) (col - R) R).card + (PU \ PI).card := by
    have sub : window PU (col - R) R
        ⊆ window (PU ∩ PI) (col - R) R ∪ window (PU \ PI) (col - R) R := by
      intro k hk
      obtain ⟨x, hx, e⟩ := mem_window.1 hk
      rw [mem_union, mem_window, mem_window]
      by_cases h : x ∈ PI
      · exact Or.inl ⟨x, mem_inter.2 ⟨hx, h⟩, e⟩
      exact Or.inr ⟨x, mem_sdiff.2 ⟨hx, h⟩, e⟩
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    rw [card_window _ (by omega)]
    exact card_filter_le _ _
  omega

/-- **`P_k` and `Z_k`.**  With the cuts before the top row on both headings and `L = (U')^*`
contained in `U`, the two deletions give excess one through `R`, and `Z_k = L[A, col]` lies in
`U[A, col]`. -/
theorem initial_and_contains {SU PU SU' PU' : Finset (Fin (col + 1))}
    (total' : SU'.card = PU'.card + 1) {u u' : PowerSeries HField} (u0 : coeff 0 u = 1)
    (u0' : coeff 0 u' = 1) (mem : vec col u ∈ homog SU PU) (mem' : vec col u' ∈ homog SU' PU')
    (RA : R < col - R) (turned : Contains (turnSet PU') (turnSet SU') SU PU)
    (cut : (SU.filter fun x => x.val < col - R).card
      = (PU.filter fun x => x.val < col - R).card + 1)
    (bal' : (window SU' (col - R) R).card = (window PU' (col - R) R).card) :
    (window SU 0 R).card = (window PU 0 R).card + 1 ∧
      Contains (turnSet (window PU' 0 R)) (turnSet (window SU' 0 R))
        (window SU (col - R) R) (window PU (col - R) R) := by
  have suffix : ∀ T : Finset (Fin (col + 1)),
      window (turnSet T) (col - R) R = turnSet (window T 0 R) := fun T => by
    rw [window_turn _ _ (by omega), show col - (col - R) - R = 0 by omega]
  have prefix_ : ∀ T : Finset (Fin (col + 1)),
      window (turnSet T) 0 R = turnSet (window T (col - R) R) := fun T => by
    rw [window_turn _ _ (by omega), show col - 0 - R = col - R by omega]
  have pre : ∀ T : Finset (Fin (col + 1)),
      (T.filter fun x => x.val ≤ R).card = (window T 0 R).card := fun T => by
    rw [card_window T (by omega)]
    exact congrArg card (filter_congr fun x _ => by omega)
  have suf : ∀ T : Finset (Fin (col + 1)),
      (T.filter fun x => col - R ≤ x.val).card = (window T (col - R) R).card := fun T => by
    rw [card_window T (by omega)]
    refine congrArg card (filter_congr fun x _ => ?_)
    have := x.isLt
    omega
  have positive : ∀ (S P : Finset (Fin (col + 1))) (u : PowerSeries HField), coeff 0 u = 1 →
      vec col u ∈ homog S P →
      (P.filter fun x => x.val ≤ R).card < (S.filter fun x => x.val ≤ R).card := by
    intro S P u u0 mem
    have ne : vec col u 0 ≠ 0 := by
      change coeff (0 : Fin (col + 1)).val u ≠ 0
      rw [Fin.val_zero, u0]
      exact one_ne_zero
    exact head_forces_excess mem ne ⟨R, by omega⟩
  have balZ : ((turnSet PU').filter fun x => x.val ≤ R).card
      = ((turnSet SU').filter fun x => x.val ≤ R).card := by
    rw [pre, pre, prefix_, prefix_, card_turnSet, card_turnSet, bal']
  have sufZ : ((turnSet PU').filter fun x => col - R ≤ x.val).card + 1
      ≤ ((turnSet SU').filter fun x => col - R ≤ x.val).card := by
    rw [suf, suf, suffix, suffix, card_turnSet, card_turnSet]
    have p := positive SU' PU' u' u0' mem'
    rw [pre, pre] at p
    omega
  obtain ⟨one, _⟩ := cut_after turned (turn_excess total') R (col - R) RA balZ sufZ
    (positive SU PU u u0 mem) cut
  rw [pre, pre] at one
  refine ⟨one, ?_⟩
  have w := turned.window (col - R) R
  rwa [suffix, suffix] at w

/-- **The top conditions on both headings.**  `E, E'` are any masks of excess one on the windowed
unions; their excess is what `top_ending` produces from `top_excess`. -/
theorem top_conditions {SU PU SI PI SU' PU' SI' PI' : Finset (Fin (col + 1))}
    (total : SU.card = PU.card + 1) (total' : SU'.card = PU'.card + 1)
    {u u' : PowerSeries HField} (u0 : coeff 0 u = 1) (u0' : coeff 0 u' = 1)
    (mem : vec col u ∈ homog SU PU) (mem' : vec col u' ∈ homog SU' PU')
    (gain : (SI \ SU).card + (PU \ PI).card ≤ 1)
    (gain' : (SI' \ SU').card + (PU' \ PI').card ≤ 1) (RA : R < col - R)
    (turned : Contains (turnSet PU') (turnSet SU') SU PU)
    {c c' : ℕ → HField} {Rs : ℕ → ℕ} {j k : ℕ} (Rk : Rs k = R)
    (E : Ending u c Rs j k) (E' : Ending u' c' Rs j k)
    (ES : E.S.card = (window (SU ∪ SI) (col - R) R).card
      ∧ E.P.card = (window (PU ∩ PI) (col - R) R).card
      ∧ ∀ x : Fin (Rs k + 1), (∀ y ∈ window SU (col - R) R, y.val = x.val → x ∈ E.S)
        ∧ (x ∈ E.P → ∃ y ∈ window PU (col - R) R, y.val = x.val))
    (ES' : E'.S.card = (window (SU' ∪ SI') (col - R) R).card
      ∧ E'.P.card = (window (PU' ∩ PI') (col - R) R).card
      ∧ ∀ x : Fin (Rs k + 1), (∀ y ∈ window SU' (col - R) R, y.val = x.val → x ∈ E'.S)
        ∧ (x ∈ E'.P → ∃ y ∈ window PU' (col - R) R, y.val = x.val)) :
    Heading E SU PU SU' PU' ∧ Heading E' SU' PU' SU PU := by
  have turned' : Contains (turnSet PU) (turnSet SU) SU' PU' := by
    have t := turned.turn
    rwa [turn_turn, turn_turn] at t
  have one : (window (SU ∪ SI) (col - R) R).card
      = (window (PU ∩ PI) (col - R) R).card + 1 := by
    rw [← ES.1, ← ES.2.1]
    exact E.excess
  have one' : (window (SU' ∪ SI') (col - R) R).card
      = (window (PU' ∩ PI') (col - R) R).card + 1 := by
    rw [← ES'.1, ← ES'.2.1]
    exact E'.excess
  obtain ⟨cut, bal⟩ := cut_before_top total u0 mem gain RA one
  obtain ⟨cut', bal'⟩ := cut_before_top total' u0' mem' gain' RA one'
  obtain ⟨init, sub⟩ := initial_and_contains total' u0 u0' mem mem' RA turned cut bal'
  obtain ⟨init', sub'⟩ := initial_and_contains total u0' u0 mem' mem RA turned' cut' bal
  subst Rk
  refine ⟨⟨⟨fun x hx => (ES.2.2 x).1 x (sub.1 hx) rfl, fun x hx => ?_⟩, init⟩,
    ⟨⟨fun x hx => (ES'.2.2 x).1 x (sub'.1 hx) rfl, fun x hx => ?_⟩, init'⟩⟩
  · obtain ⟨y, yP, e⟩ := (ES.2.2 x).2 hx
    have : y = x := Fin.ext e
    exact sub.2 (this ▸ yP)
  · obtain ⟨y, yP, e⟩ := (ES'.2.2 x).2 hx
    have : y = x := Fin.ext e
    exact sub'.2 (this ▸ yP)

/-- **The top endings with their conditions, on both headings.**  For each heading `u C = -d`
with `d` homogeneous on `(U ∪ I)`, the column differences obey `eq:force-chain`, `I` has at most
one gain over `U`, and `(U')^*` is contained in `U`.  Then both top endings exist, `Z_k` is
contained in them and `P_k, P'_k` have excess one: the hypotheses of `endings` and of
`lineFacts_of_endings`. -/
theorem top_endings {j k : ℕ} (Rs : ℕ → ℕ) (c c' : ℕ → HField)
    (mono : ∀ h, j ≤ h → h ≤ k → Rs h ≤ Rs k)
    (inj : ∀ h i, j ≤ h → h ≤ k → j ≤ i → i ≤ k → Rs h = Rs i → h = i)
    (RA : Rs k < col - Rs k)
    {SU PU SI PI SU' PU' SI' PI' : Finset (Fin (col + 1))}
    (total : SU.card = PU.card + 1) (total' : SU'.card = PU'.card + 1)
    {u u' C C' : PowerSeries HField} (u0 : coeff 0 u = 1) (u0' : coeff 0 u' = 1)
    (mem : vec col u ∈ homog SU PU) (mem' : vec col u' ∈ homog SU' PU')
    (gain : (SI \ SU).card + (PU \ PI).card ≤ 1)
    (gain' : (SI' \ SU').card + (PU' \ PI').card ≤ 1)
    (turned : Contains (turnSet PU') (turnSet SU') SU PU)
    (ck : c (col - Rs k) ≠ 0) (ck' : c' (col - Rs k) ≠ 0)
    (chain : ∀ y, col - Rs k ≤ y → y ≤ col → (∀ h, j ≤ h → h ≤ k → col - Rs h ≠ y) → c y = 0)
    (chain' : ∀ y, col - Rs k ≤ y → y ≤ col → (∀ h, j ≤ h → h ≤ k → col - Rs h ≠ y) → c' y = 0)
    (least : ∀ y < col - Rs k, c y = 0) (least' : ∀ y < col - Rs k, c' y = 0)
    (hC : ∀ y ≤ col, coeff y C = c y) (hC' : ∀ y ≤ col, coeff y C' = c' y)
    {d d' : Fin (col + 1) → HField} (hd : d ∈ homog (SU ∪ SI) (PU ∩ PI))
    (hd' : d' ∈ homog (SU' ∪ SI') (PU' ∩ PI')) (huC : vec col (u * C) = -d)
    (huC' : vec col (u' * C') = -d') :
    ∃ (E : Ending u (fun h => c (col - Rs h)) Rs j k)
      (E' : Ending u' (fun h => c' (col - Rs h)) Rs j k),
      Heading E SU PU SU' PU' ∧ Heading E' SU' PU' SU PU := by
  have bound : Rs k ≤ col := by omega
  obtain ⟨E, ES, EP⟩ := top_ending Rs c mono inj bound le_rfl ck chain least u C u0 hC hd huC
    (top_excess total u0 mem gain RA)
  obtain ⟨E', ES', EP'⟩ := top_ending Rs c' mono inj bound le_rfl ck' chain' least' u' C' u0'
    hC' hd' huC' (top_excess total' u0' mem' gain' RA)
  have data : ∀ (S P : Finset (Fin (col + 1))) (SI PI : Finset (Fin (col + 1)))
      (ES EP : Finset (Fin (Rs k + 1))),
      ES = window (S ∪ SI) (col - Rs k) (Rs k) → EP = window (P ∩ PI) (col - Rs k) (Rs k) →
      ES.card = (window (S ∪ SI) (col - Rs k) (Rs k)).card ∧
        EP.card = (window (P ∩ PI) (col - Rs k) (Rs k)).card ∧
        ∀ x : Fin (Rs k + 1), (∀ y ∈ window S (col - Rs k) (Rs k), y.val = x.val → x ∈ ES) ∧
          (x ∈ EP → ∃ y ∈ window P (col - Rs k) (Rs k), y.val = x.val) := by
    intro S P SI PI ES EP eS eP
    refine ⟨by rw [eS], by rw [eP], fun x => ⟨fun y hy e => ?_, fun hx => ?_⟩⟩
    · have : y = x := Fin.ext e
      obtain ⟨z, zS, zv⟩ := mem_window.1 (this ▸ hy)
      rw [eS]
      exact mem_window.2 ⟨z, mem_union_left _ zS, zv⟩
    · rw [eP] at hx
      obtain ⟨z, zP, zv⟩ := mem_window.1 hx
      exact ⟨x, mem_window.2 ⟨z, (mem_inter.1 zP).1, zv⟩, rfl⟩
  have H := top_conditions total total' u0 u0' mem mem' gain gain' RA turned (Rs := Rs) rfl E E'
    (data SU PU SI PI E.S E.P ES EP) (data SU' PU' SI' PI' E'.S E'.P ES' EP')
  exact ⟨E, E', H⟩

/-- The hypotheses of `top_endings` are consistent: `col = 1`, one level, `u = 1`, `U` with the
single input `0`, the free head with one gain at `1`, and `c_1 = 1`. -/
example : ∃ (c : ℕ → HField) (E : Ending 1 (fun h => c (1 - 0 * h)) (fun _ => 0) 0 0),
    Heading E ({0} : Finset (Fin 2)) ∅ {0} ∅ := by
  set c : ℕ → HField := fun y => if y = 1 then 1 else 0 with hc
  have u1 : vec 1 (1 : PowerSeries HField) ∈ homog ({0} : Finset (Fin 2)) ∅ := by
    refine (vec_mem_homog_iff _ _ _).2 ⟨fun x hx => ?_, fun p hp => absurd hp (notMem_empty p)⟩
    rw [PowerSeries.coeff_one, ite_eq_right]
    intro e
    exact hx (mem_singleton.2 (Fin.ext e))
  have d : -vec 1 (PowerSeries.X : PowerSeries HField)
      ∈ homog (({0} : Finset (Fin 2)) ∪ {0, 1}) (∅ ∩ ∅) := by
    refine mem_homog.2 ⟨fun x hx => absurd hx (not_not.2 (by revert x; decide)), fun p hp => ?_⟩
    exact absurd (mem_inter.1 hp).1 (notMem_empty p)
  have huC : vec 1 (1 * PowerSeries.X : PowerSeries HField)
      = - -vec 1 (PowerSeries.X : PowerSeries HField) := by
    rw [one_mul, neg_neg]
  have hC : ∀ y ≤ 1, coeff y (PowerSeries.X : PowerSeries HField) = c y := by
    intro y _
    rw [PowerSeries.coeff_X]
  have least : ∀ y < 1, c y = 0 := fun y hy => by
    rw [hc]
    exact ite_eq_right (Nat.ne_of_lt hy)
  have chain : ∀ y, 1 - 0 ≤ y → y ≤ 1 → (∀ h, 0 ≤ h → h ≤ 0 → 1 - 0 ≠ y) → c y = 0 :=
    fun y h1 h2 h3 => absurd (show 1 - 0 = y by omega) (h3 0 le_rfl le_rfl)
  have c1 : c (1 - 0) ≠ 0 := by
    rw [hc]
    exact one_ne_zero
  obtain ⟨E, _, H, _⟩ := top_endings (col := 1) (j := 0) (k := 0) (fun _ => 0) c c
    (fun _ _ _ => le_rfl) (fun h i _ a _ b _ => by omega) Nat.one_pos
    (SU := {0}) (PU := ∅) (SI := {0, 1}) (PI := ∅) (SU' := {0}) (PU' := ∅) (SI' := {0, 1})
    (PI' := ∅) (by decide) (by decide) (u := 1) (u' := 1) (C := PowerSeries.X)
    (C' := PowerSeries.X) (by simp) (by simp) u1 u1 (by decide) (by decide)
    ⟨by decide, by decide⟩ c1 c1 chain chain least least hC hC d d huC huC
  refine ⟨c, ?_⟩
  have e : (fun h => c (1 - 0 * h)) = fun _ => c (1 - 0) := by
    funext h
    rw [Nat.zero_mul]
  rw [e]
  exact ⟨E, H⟩

variable {M : ℕ} (F : ForceData M)

/-- **The `top` fact for a free head of a word.**  The unit of `F` is that of the word, the slab
is the word's slab mask at `T = col + n`, and the ratios `α` are those of its column
differences. -/
theorem top_field_of_word {A : Diagram} {N G n : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (G0 : 0 < G) (cut₀ : IsCut A (G - 1)) (cut₁ : IsCut A (G + n))
    (h : G + n < N) (cut : IsCut A n) (column : Fin (n + 1))
    (fits : column.val + F.dist + M ≤ n) (slab₀ : IsCut A (G + (column.val + F.dist) - 1))
    (slab₁ : IsCut A (G + (column.val + F.dist) + M))
    (sameY : ∀ x ≤ M, (G + (column.val + F.dist) + x ∈ boundaryY A
      ↔ column.val + F.dist + x ∈ boundaryY A))
    (sameX : ∀ x ≤ M, (G + (column.val + F.dist) + x ∈ boundaryX A
      ↔ column.val + F.dist + x ∈ boundaryX A))
    (unit : F.unit = uS hA)
    (slab : F.slab = gapMask hA (s := G + (column.val + F.dist)) (by omega) slab₀ slab₁)
    (bound : ∀ i, F.level ≤ i → i ≤ F.data.k → F.data.rem (F.data.t i) ≤ column.val)
    (chain : ∀ h i, F.level ≤ h → h < i → i ≤ F.data.k →
      F.data.rem (F.data.t h) < F.data.rem (F.data.t i))
    (cT : columnDifference hA hN G n column (column.val + F.dist) ≠ 0)
    (ck : columnDifference hA hN G n column
      (column.val - F.data.rem (F.data.t F.data.k)) ≠ 0)
    (least : ∀ y < column.val - F.data.rem (F.data.t F.data.k),
      columnDifference hA hN G n column y = 0)
    (rows : ∀ y, column.val - F.data.rem (F.data.t F.data.k) ≤ y →
      y < column.val + F.dist →
      (∀ i, F.level ≤ i → i ≤ F.data.k → column.val - F.data.rem (F.data.t i) ≠ y) →
      columnDifference hA hN G n column y = 0)
    (suppg : ∀ i, F.level ≤ i → i ≤ F.data.k → ∀ x : Fin (M + 1), x ∉ (F.gap i).S →
      coeff (F.date i + x.val) F.unit = 0)
    (testg : ∀ i, F.level ≤ i → i ≤ F.data.k → ∀ p ∈ (F.gap i).P,
      coeff (F.date i + p.val) (hS * F.unit) = 0)
    (w : Fin (M + 1))
    (alpha : F.α w.val = columnDifference hA hN G n column (column.val + F.dist + w.val)
      / columnDifference hA hN G n column (column.val + F.dist)) :
    ∑ i ∈ Icc F.level F.data.k,
      columnDifference hA hN G n column (column.val - F.data.rem (F.data.t i))
          / columnDifference hA hN G n column (column.val - F.data.rem (F.data.t F.data.k))
        * ∑ l : Fin (M + 1),
          ((F.gap i).stopPostRow F.unit w (F.α w.val) l
            - F.slab.stopPostRow F.unit w (F.α w.val) l) * postForce F.unit (F.date i) l.val
      = 0 := by
  have dist := F.dist_pos
  have le : ∀ i, F.level ≤ i → i ≤ F.data.k →
      F.data.rem (F.data.t i) ≤ F.data.rem (F.data.t F.data.k) := by
    intro i li ik
    rcases eq_or_lt_of_le ik with e | e
    · rw [e]
    · exact (chain i F.data.k li e le_rfl).le
  have date : ∀ i, F.level ≤ i → i ≤ F.data.k →
      column.val + F.dist - (column.val - F.data.rem (F.data.t i)) = F.date i := by
    intro i li ik
    have := bound i li ik
    unfold ForceData.date
    omega
  have lk := F.level_le
  have key := top_of_word (A := A) (N := N) (G := G) (n := n) (m := M)
    (T := column.val + F.dist) hA hN G0 cut₀ cut₁ h cut column fits slab₀ slab₁ (by omega)
    sameY sameX (Icc F.level F.data.k) (fun i => column.val - F.data.rem (F.data.t i)) F.data.k
    (mem_Icc.2 ⟨lk, le_rfl⟩)
    (fun i hi => by
      rw [mem_Icc] at hi
      have := le i hi.1 hi.2
      omega)
    (fun x hx y hy e => by
      have hx' := mem_Icc.1 (mem_coe.1 hx)
      have hy' := mem_Icc.1 (mem_coe.1 hy)
      have bx := bound x hx'.1 hx'.2
      have by' := bound y hy'.1 hy'.2
      change column.val - F.data.rem (F.data.t x) = column.val - F.data.rem (F.data.t y) at e
      have e' : F.data.rem (F.data.t x) = F.data.rem (F.data.t y) := by omega
      rcases lt_trichotomy x y with q | q | q
      · exact absurd e' (chain x y hx'.1 q hy'.2).ne
      · exact q
      · exact absurd e'.symm (chain y x hy'.1 q hx'.2).ne)
    cT ck least (fun y a b c => rows y a b fun i li ik => c i (mem_Icc.2 ⟨li, ik⟩)) F.gap
    (fun i hi x hx => by
      rw [mem_Icc] at hi
      rw [date i hi.1 hi.2, ← unit]
      exact suppg i hi.1 hi.2 x hx)
    (fun i hi p hp => by
      rw [mem_Icc] at hi
      rw [date i hi.1 hi.2, ← unit]
      exact testg i hi.1 hi.2 p hp) w
  rw [alpha, slab, unit]
  refine (sum_congr rfl fun i hi => ?_).trans key
  rw [mem_Icc] at hi
  rw [date i hi.1 hi.2]

end SkewExistenceAyb.Forces
