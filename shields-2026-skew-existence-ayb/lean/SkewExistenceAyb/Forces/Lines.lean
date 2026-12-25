/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LastColumn.Weak

/-!
# `subsec:force-lines`: the spaces of a mask and the descent of the ending line

A mask on `[0, n]` is a set `S` of inputs and a set `P` of prohibited outputs; its space `V(E)`
consists of the inputs on `S` whose heat vanishes on `P`.

* `head_forces_excess`: a homogeneous input with nonzero head forces strictly positive excess on
  every prefix.
* `homog_line`: at total excess one a weak mask has a space which is a line.
* `homog_head_ne_zero`: with strictly positive excess on every prefix the generator of the line
  has a nonzero head.
* `ending_line_descend`: the algebra by which `eq:ending-line` passes from one level to the next.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **The space `V(E)`** of a mask: inputs supported on `S` with no heat output on `P`. -/
def homog (S P : Finset (Fin (n + 1))) : Submodule HField (Fin (n + 1) → HField) where
  carrier := {v | (∀ x, x ∉ S → v x = 0) ∧ ∀ p ∈ P, (heatSquare n *ᵥ v) p = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun p _ => by simp⟩
  add_mem' hu hv := ⟨fun x hx => by simp [hu.1 x hx, hv.1 x hx], fun p hp => by
    rw [mulVec_add, Pi.add_apply, hu.2 p hp, hv.2 p hp, add_zero]⟩
  smul_mem' c v hv := ⟨fun x hx => by simp [hv.1 x hx], fun p hp => by
    rw [mulVec_smul, Pi.smul_apply, hv.2 p hp, smul_zero]⟩

theorem mem_homog {S P : Finset (Fin (n + 1))} {v : Fin (n + 1) → HField} :
    v ∈ homog S P ↔
      (∀ x, x ∉ S → v x = 0) ∧ ∀ p ∈ P, (heatSquare n *ᵥ v) p = 0 := Iff.rfl

/-- A square with a padded inverse has no homogeneous solution. -/
theorem eq_zero_of_paddedInverse {K : Type*} [Field K] {m : ℕ} {T L : Matrix (Fin m) (Fin m) K}
    {S P : Finset (Fin m)} (hL : IsPaddedInverse T S P L) (u : Fin m → K)
    (supp : ∀ x, x ∉ S → u x = 0) (test : ∀ p ∈ P, (T *ᵥ u) p = 0) : u = 0 := by
  have h1 : L *ᵥ (T *ᵥ u) = 0 := by
    funext x
    change ∑ p, L x p * (T *ᵥ u) p = 0
    refine sum_eq_zero fun p _ => ?_
    by_cases hp : p ∈ P
    · rw [test p hp, mul_zero]
    · rw [show L x p = 0 from by_contra fun c => hp (hL.support _ _ c).2, zero_mul]
  funext x
  by_cases hx : x ∈ S
  swap
  · exact supp x hx
  have h2 : ((L * T) *ᵥ u) x = u x := by
    change ∑ y, (L * T) x y * u y = u x
    rw [sum_eq_single x]
    · rw [hL.left x hx x hx, ite_eq_left rfl, one_mul]
    · intro y _ hy
      by_cases hyS : y ∈ S
      · rw [hL.left x hx y hyS, ite_eq_right hy.symm, zero_mul]
      · rw [supp y hyS, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  rw [← h2, ← mulVec_mulVec, h1]

/-- A prefix count rises by at most one. -/
theorem card_le_step (s : Finset (Fin (n + 1))) (j k : Fin (n + 1))
    (h : j.val + 1 = k.val) :
    (s.filter (· ≤ j)).card ≤ (s.filter (· ≤ k)).card ∧
      (s.filter (· ≤ k)).card ≤ (s.filter (· ≤ j)).card + 1 := by
  have e : ∀ x : Fin (n + 1), x ≤ k ↔ x ≤ j ∨ x = k := by
    intro x
    simp only [Fin.le_def, Fin.ext_iff]
    omega
  refine ⟨card_le_card fun x hx => ?_, ?_⟩
  · rw [mem_filter] at hx ⊢
    exact ⟨hx.1, (e x).2 (Or.inl hx.2)⟩
  · have sub : s.filter (· ≤ k) ⊆ insert k (s.filter (· ≤ j)) := by
      intro x hx
      rw [mem_filter] at hx
      rcases (e x).1 hx.2 with h1 | h1
      · exact mem_insert_of_mem (mem_filter.2 ⟨hx.1, h1⟩)
      · exact h1 ▸ mem_insert_self _ _
    exact (card_le_card sub).trans (card_insert_le _ _)

private theorem card_le_zero (s : Finset (Fin (n + 1))) :
    s.filter (· ≤ 0) = if (0 : Fin (n + 1)) ∈ s then {0} else ∅ := by
  ext x
  simp only [mem_filter, Fin.le_zero_iff]
  split_ifs with h
  · rw [mem_singleton]
    exact ⟨fun hx => hx.2, fun hx => ⟨hx ▸ h, hx⟩⟩
  · simp only [notMem_empty, iff_false]
    rintro ⟨hx, rfl⟩
    exact h hx

/-- **A nonzero head forces positive excess.**  A first return of the excess to zero would be an
invertible weak solve. -/
theorem head_forces_excess {S P : Finset (Fin (n + 1))} {v : Fin (n + 1) → HField}
    (hv : v ∈ homog S P) (head : v 0 ≠ 0) (k : Fin (n + 1)) :
    (P.filter (· ≤ k)).card < (S.filter (· ≤ k)).card := by
  by_contra bad
  have h0S : (0 : Fin (n + 1)) ∈ S := by_contra fun c => head (hv.1 0 c)
  obtain ⟨m, hm, least⟩ := (univ.filter fun k : Fin (n + 1) =>
    ¬(P.filter (· ≤ k)).card < (S.filter (· ≤ k)).card).exists_min_image id
      ⟨k, mem_filter.2 ⟨mem_univ _, bad⟩⟩
  have hm' := (mem_filter.1 hm).2
  have before : ∀ j, j < m → (P.filter (· ≤ j)).card < (S.filter (· ≤ j)).card := by
    intro j hj
    by_contra c
    exact absurd (least j (mem_filter.2 ⟨mem_univ _, c⟩)) (not_le.2 hj)
  have bal : (S.filter (· ≤ m)).card = (P.filter (· ≤ m)).card := by
    rcases Nat.eq_zero_or_pos m.val with hz | hp
    · have : m = 0 := Fin.ext hz
      subst this
      rw [card_le_zero, card_le_zero, ite_eq_left h0S] at hm' ⊢
      split_ifs at hm' ⊢
      · rfl
      · simp at hm'
    · set j : Fin (n + 1) := ⟨m.val - 1, by omega⟩ with hj
      have hjv : j.val = m.val - 1 := rfl
      have h1 := before j (by rw [Fin.lt_def]; omega)
      have h2 := card_le_step S j m (by omega)
      have h3 := card_le_step P j m (by omega)
      omega
  let W : WeakMask n :=
    { S := S.filter (· ≤ m)
      P := P.filter (· ≤ m)
      card_eq := bal
      weak := fun j => by
        have e : ∀ s : Finset (Fin (n + 1)), (s.filter (· ≤ m)).filter (· ≤ j)
            = s.filter (· ≤ min j m) := by
          intro s
          rw [filter_filter]
          exact filter_congr fun x _ => by rw [le_min_iff, and_comm]
        rw [e, e]
        rcases lt_or_ge j m with h | h
        · rw [min_eq_left h.le]
          exact (before j h).le
        · rw [min_eq_right h]
          exact bal.ge }
  set u : Fin (n + 1) → HField := fun x => if x ≤ m then v x else 0 with hu
  have zero : u = 0 := by
    refine eq_zero_of_paddedInverse W.isPaddedInverse u (fun x hx => ?_) (fun p hp => ?_)
    · simp only [hu]
      split_ifs with h
      · exact hv.1 x fun c => hx (mem_filter.2 ⟨c, h⟩)
      · rfl
    · obtain ⟨hpP, hpm⟩ := mem_filter.1 hp
      rw [← hv.2 p hpP]
      change ∑ s, heatSquare n p s * u s = ∑ s, heatSquare n p s * v s
      refine sum_congr rfl fun s _ => ?_
      rcases le_or_gt s m with h | h
      · rw [hu]
        simp only [ite_eq_left h]
      · rw [heatSquare_lower p s (lt_of_le_of_lt hpm h), zero_mul, zero_mul]
  have := congrFun zero 0
  simp only [hu, ite_eq_left (Fin.zero_le m), Pi.zero_apply] at this
  exact head this

/-! ### Total excess one -/

private theorem heat_castSucc (p s : Fin (n + 1)) :
    heatSquare (n + 1) p.castSucc s.castSucc = heatSquare n p s := by
  rw [heatSquare_apply, heatSquare_apply, Fin.val_castSucc, Fin.val_castSucc]

private theorem heat_mulVec_castSucc (z : Fin (n + 2) → HField) (hz : z (Fin.last (n + 1)) = 0)
    (p : Fin (n + 1)) :
    (heatSquare (n + 1) *ᵥ z) p.castSucc = (heatSquare n *ᵥ fun x => z x.castSucc) p := by
  change ∑ s, heatSquare (n + 1) p.castSucc s * z s = ∑ s, heatSquare n p s * z s.castSucc
  rw [Fin.sum_univ_castSucc, hz, mul_zero, add_zero]
  exact sum_congr rfl fun s _ => by rw [heat_castSucc]

private theorem filter_map_castSucc (s : Finset (Fin (n + 1))) (j : Fin (n + 2)) :
    ((s.map Fin.castSuccEmb).filter (· ≤ j)).card
      = (s.filter fun x => x.val ≤ j.val).card := by
  rw [filter_map, card_map]
  rfl

/-- **At total excess one the space of a weak mask is a line**, by appending a fall. -/
theorem homog_line {S P : Finset (Fin (n + 1))} (total : S.card = P.card + 1)
    (weak : ∀ k, (P.filter (· ≤ k)).card ≤ (S.filter (· ≤ k)).card) :
    ∃ v ∈ homog S P, v ≠ 0 ∧ ∀ y ∈ homog S P, ∃ c : HField, y = c • v := by
  set last : Fin (n + 2) := Fin.last (n + 1) with hlast
  have notP : last ∉ P.map Fin.castSuccEmb := by
    rw [mem_map]
    rintro ⟨x, _, hx⟩
    exact Fin.castSucc_ne_last x hx
  have notS : last ∉ S.map Fin.castSuccEmb := by
    rw [mem_map]
    rintro ⟨x, _, hx⟩
    exact Fin.castSucc_ne_last x hx
  let W : WeakMask (n + 1) :=
    { S := S.map Fin.castSuccEmb
      P := insert last (P.map Fin.castSuccEmb)
      card_eq := by rw [card_insert_of_notMem notP, card_map, card_map, total]
      weak := fun k => by
        rcases eq_or_ne k last with rfl | hk
        · rw [filter_true_of_mem fun x _ => Fin.le_last x,
            filter_true_of_mem fun x _ => Fin.le_last x, card_insert_of_notMem notP, card_map,
            card_map, total]
        · have hk' : k.val < n + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt)
            fun c => hk (Fin.ext c)
          have h1 : ¬ last ≤ k := by
            rw [Fin.le_def, hlast, Fin.val_last]
            omega
          rw [filter_insert, ite_eq_right h1, filter_map_castSucc, filter_map_castSucc]
          have e : ∀ s : Finset (Fin (n + 1)), s.filter (fun x => x.val ≤ k.val)
              = s.filter (· ≤ ⟨k.val, hk'⟩) := fun s => filter_congr fun x _ => Iff.rfl
          rw [e, e]
          exact weak _ }
  have hW := W.isPaddedInverse
  have lastP : last ∈ W.P := mem_insert_self _ _
  have castP : ∀ p ∈ P, p.castSucc ∈ W.P := fun p hp =>
    mem_insert_of_mem (mem_map_of_mem Fin.castSuccEmb hp)
  set z : Fin (n + 2) → HField := fun x => W.inverse x last with hz
  have zS : ∀ x, x ∉ W.S → z x = 0 := fun x hx =>
    by_contra fun c => hx (hW.support _ _ c).1
  have zlast : z last = 0 := zS _ notS
  have zT : ∀ p ∈ W.P, (heatSquare (n + 1) *ᵥ z) p = if p = last then 1 else 0 :=
    fun p hp => hW.right p hp last lastP
  set v : Fin (n + 1) → HField := fun x => z x.castSucc with hv
  have vmem : v ∈ homog S P := by
    refine ⟨fun x hx => zS _ fun c => ?_, fun p hp => ?_⟩
    · obtain ⟨x', hx', e⟩ := mem_map.1 c
      exact hx (Fin.castSucc_injective _ e ▸ hx')
    · rw [hv, ← heat_mulVec_castSucc z zlast, zT _ (castP p hp),
        ite_eq_right (Fin.castSucc_ne_last p)]
  refine ⟨v, vmem, ?_, ?_⟩
  · intro h
    have e : z = 0 := by
      funext x
      induction x using Fin.lastCases with
      | last => exact zlast
      | cast x => exact congrFun h x
    have := zT last lastP
    rw [e, mulVec_zero, Pi.zero_apply, ite_eq_left rfl] at this
    exact zero_ne_one this
  · intro y hy
    set y' : Fin (n + 2) → HField := Fin.lastCases 0 y with hy'
    have ylast : y' last = 0 := Fin.lastCases_last
    have ycast : (fun x : Fin (n + 1) => y' x.castSucc) = y := by
      funext x
      exact Fin.lastCases_castSucc x
    set c := (heatSquare (n + 1) *ᵥ y') last with hc
    refine ⟨c, ?_⟩
    have zero : y' - c • z = 0 := by
      refine eq_zero_of_paddedInverse hW _ (fun x hx => ?_) (fun p hp => ?_)
      · have : y' x = 0 := by
          induction x using Fin.lastCases with
          | last => exact ylast
          | cast x =>
            change (Fin.lastCases 0 y x.castSucc : HField) = 0
            rw [Fin.lastCases_castSucc]
            exact hy.1 x fun c => hx (mem_map_of_mem Fin.castSuccEmb c)
        rw [Pi.sub_apply, Pi.smul_apply, this, zS x hx, smul_zero, sub_zero]
      · rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, zT p hp, smul_eq_mul]
        rcases mem_insert.1 hp with rfl | hp'
        · rw [ite_eq_left rfl, mul_one, ← hc, sub_self]
        · obtain ⟨q, hq, rfl⟩ := mem_map.1 hp'
          have e1 : (heatSquare (n + 1) *ᵥ y') q.castSucc = 0 := by
            rw [heat_mulVec_castSucc y' ylast, ycast, hy.2 q hq]
          rw [show Fin.castSuccEmb q = q.castSucc from rfl,
            ite_eq_right (Fin.castSucc_ne_last q), mul_zero, sub_zero, e1]
    funext x
    have := congrFun zero x.castSucc
    rw [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at this
    rw [← congrFun ycast x]
    exact this

/-- **The generator has a nonzero head** when every prefix has strictly positive excess. -/
theorem homog_head_ne_zero {S P : Finset (Fin (n + 1))} (total : S.card = P.card + 1)
    (pos : ∀ k, (P.filter (· ≤ k)).card < (S.filter (· ≤ k)).card)
    {v : Fin (n + 1) → HField} (hv : v ∈ homog S P) (ne : v ≠ 0) : v 0 ≠ 0 := by
  intro h0
  have z := pos 0
  rw [card_le_zero, card_le_zero] at z
  have h0S : (0 : Fin (n + 1)) ∈ S := by
    by_contra c
    rw [ite_eq_right c, card_empty] at z
    omega
  have h0P : (0 : Fin (n + 1)) ∉ P := fun c => by
    rw [ite_eq_left c, ite_eq_left h0S] at z
    exact lt_irrefl _ z
  have erase : ∀ k : Fin (n + 1), ((S.erase 0).filter (· ≤ k)).card
      = (S.filter (· ≤ k)).card - 1 := by
    intro k
    rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨h0S, Fin.zero_le k⟩)]
  let W : WeakMask n :=
    { S := S.erase 0
      P := P
      card_eq := by rw [card_erase_of_mem h0S, total, Nat.add_sub_cancel]
      weak := fun k => by
        rw [erase]
        have := pos k
        omega }
  refine ne (eq_zero_of_paddedInverse W.isPaddedInverse v (fun x hx => ?_) hv.2)
  rcases eq_or_ne x 0 with rfl | hx0
  · exact h0
  · exact hv.1 x fun c => hx (mem_erase.2 ⟨hx0, c⟩)

/-- A check of the hypotheses of `homog_line` and `homog_head_ne_zero`: inputs `0, 1`, one test
at `1`. -/
example : ({0, 1} : Finset (Fin 2)).card = ({1} : Finset (Fin 2)).card + 1 ∧
    ∀ k : Fin 2, (({1} : Finset (Fin 2)).filter (· ≤ k)).card
      < (({0, 1} : Finset (Fin 2)).filter (· ≤ k)).card := by decide

/-! ### The ending line -/

/-- **The descent step of `eq:ending-line`.**  Let `v` be the input of the level `i + 1`,
`v / u ≡ ∑_{h=j}^{i+1} (c_h / c_{i+1}) z^{R_{i+1} - R_h}`.  Subtracting `u`, shifting down by
`s = R_{i+1} - R_i` and dividing by the first difference gives the input of the level `i` with
the same congruence. -/
theorem ending_line_descend {K : Type*} [Field K] (u v : PowerSeries K) (c : ℕ → K)
    (R : ℕ → ℕ) (j i : ℕ) (hji : j ≤ i) (ci : c i ≠ 0) (ci1 : c (i + 1) ≠ 0)
    (mono : ∀ h ∈ Icc j i, R h ≤ R i) (lt : R i < R (i + 1))
    (line : PowerSeries.X ^ (R (i + 1) + 1) ∣ v - u * ∑ h ∈ Icc j (i + 1),
      PowerSeries.C (c h / c (i + 1)) * PowerSeries.X ^ (R (i + 1) - R h)) :
    ∃ w : PowerSeries K,
      v - u = PowerSeries.C (c i / c (i + 1)) * PowerSeries.X ^ (R (i + 1) - R i) * w ∧
      PowerSeries.X ^ (R i + 1) ∣ w - u * ∑ h ∈ Icc j i,
        PowerSeries.C (c h / c i) * PowerSeries.X ^ (R i - R h) := by
  obtain ⟨q, hq⟩ := line
  set Si := ∑ h ∈ Icc j i, PowerSeries.C (c h / c i) * PowerSeries.X ^ (R i - R h) with hSi
  set s := R (i + 1) - R i with hs
  have split : ∑ h ∈ Icc j (i + 1),
        PowerSeries.C (c h / c (i + 1)) * PowerSeries.X ^ (R (i + 1) - R h)
      = 1 + PowerSeries.C (c i / c (i + 1)) * PowerSeries.X ^ s * Si := by
    rw [sum_Icc_succ_top (by omega), div_self ci1, map_one, Nat.sub_self, pow_zero, mul_one,
      add_comm, hSi, mul_sum]
    congr 1
    refine sum_congr rfl fun h hh => ?_
    have := mono h hh
    have e : R (i + 1) - R h = s + (R i - R h) := by omega
    have e' : c h / c (i + 1) = c i / c (i + 1) * (c h / c i) := by field_simp
    rw [e, e', map_mul, pow_add]
    ring
  have inv : PowerSeries.C (c i / c (i + 1)) * PowerSeries.C (c (i + 1) / c i) = 1 := by
    rw [← map_mul, div_mul_div_cancel₀ ci1, div_self ci, map_one]
  refine ⟨u * Si + PowerSeries.C (c (i + 1) / c i) * PowerSeries.X ^ (R i + 1) * q, ?_, ?_⟩
  · have e : R (i + 1) + 1 = s + (R i + 1) := by omega
    have hv : v = u * (1 + PowerSeries.C (c i / c (i + 1)) * PowerSeries.X ^ s * Si)
        + PowerSeries.X ^ s * PowerSeries.X ^ (R i + 1) * q := by
      rw [← pow_add, ← e, ← split, ← hq]
      ring
    rw [hv]
    linear_combination (-(PowerSeries.X ^ s * PowerSeries.X ^ (R i + 1) * q)) * inv
  · rw [add_sub_cancel_left]
    exact Dvd.intro_left (PowerSeries.C (c (i + 1) / c i) * q) (by ring)

end SkewExistenceAyb.Forces
