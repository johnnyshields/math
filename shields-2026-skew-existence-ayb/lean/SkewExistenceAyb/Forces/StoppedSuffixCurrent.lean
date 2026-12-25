/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Opened
import SkewExistenceAyb.Forces.WindowWords

/-!
# `lem:stopped-suffix` for two gap masks of a word

Here `τ` is the date `a` of the paper, `H_i` the post rows, `B = H₂ - H₁`,
`B_* = M_{1/u} (L₂ - L₁)` and `λ` the entry `0` of `(L₂ - L₁) f`.

* `ShortItems`: the condition on the positive items through `w`, proper interiors included.
* `stopped_rows_agree`: `B` is supported strictly before `δ`, when `η` and `B f` use only the
  letters below `τ + δ`.
* `rows_diff_mem_span`: `B` lies in the span of the rows of `B_*` before `δ`.
* `rows_eq_of_multiples`: if `B f = 0` and those rows are multiples of row zero, `H₁ = H₂`.
* `rows_vanish_of_eq`: at `λ ≠ 0` the common row vanishes from `τ + δ` on, and from `τ` on when
  `η` uses only the letters below `τ`.

Both gaps `[s_i, s_i + n]` are windows of one word, of one length `n`, between cuts.

**Differs from the paper's route.**  When both surviving borders are first items of their gaps,
the turned inputs are identified from the force equation for any width, so the widths are not split
at `2τ`.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.History SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

variable {A E D D₁ D₂ : Diagram} {n K : ℕ}

/-- **The item condition of `lem:stopped-suffix`** on the gap `[s, s + n]` at the row `w`: a
positive item `[g, j]` of the gap through `w`, at any height, with `g > 0` and `j ≥ τ + δ` has
`g ≤ δ` and `j - g ≤ 2τ`. -/
def ShortItems (A : Diagram) (s n τ δ w : ℕ) : Prop :=
  ∀ g j, 0 < g → g ≤ w → w < j → j ≤ n → τ + δ ≤ j →
    heightB A (s + j) = heightB A (s + g - 1) →
    (∀ k, g ≤ k → k < j → heightB A (s + g - 1) < heightB A (s + k)) →
    g ≤ δ ∧ j - g ≤ 2 * τ

/-- The weak mask of the word of an item. -/
noncomputable def itemMask (hE : IsConnectedSkew E) {s : ℕ} (I : ItemOf E s K D) : WeakMask K :=
  gapMask hE I.one_le I.cut_left I.cut_right

private theorem itemMask_S (hE : IsConnectedSkew E) {s : ℕ} (I : ItemOf E s K D) (k : Fin (K + 1)) :
    k ∈ (itemMask hE I).S ↔ k.val ∈ boundaryY D := by
  rw [I.mem_boundaryY (Nat.lt_succ_iff.1 k.isLt)]
  unfold itemMask gapMask
  exact mem_filter.trans (and_iff_right (mem_univ _))

private theorem itemMask_P (hE : IsConnectedSkew E) {s : ℕ} (I : ItemOf E s K D) (k : Fin (K + 1)) :
    k ∈ (itemMask hE I).P ↔ k.val ∈ boundaryX D := by
  rw [I.mem_boundaryX (Nat.lt_succ_iff.1 k.isLt)]
  unfold itemMask gapMask
  exact mem_filter.trans (and_iff_right (mem_univ _))

private theorem zero_notMem_boundaryX (hD : IsConnectedSkew D) (K0 : 0 < span D) :
    0 ∉ boundaryX D := by
  intro c
  have v := vA_test hD c (by omega)
  rw [vA, heat, sum_range_one, uA_zero, show hK 0 = 1 by simp [hK], mul_one] at v
  exact one_ne_zero v

/-- Items with the same turned inputs have the same weak inverse, in any two ambient words.

TODO-COPIED: from the label argument of `rows_eq_of_equal_items` (`Forces/BottomWord.lean`). -/
private theorem itemMask_inverse_eq {E₁ E₂ : Diagram} (hE₁ : IsConnectedSkew E₁)
    (hE₂ : IsConnectedSkew E₂) {s₁ s₂ : ℕ} (I₁ : ItemOf E₁ s₁ K D₁) (I₂ : ItemOf E₂ s₂ K D₂)
    (K0 : 0 < K) (same : ∀ j, uA (isConnectedSkew_rotate I₂.connected) j
      = uA (isConnectedSkew_rotate I₁.connected) j) :
    (itemMask hE₁ I₁).inverse = (itemMask hE₂ I₂).inverse := by
  have sp₁ : span D₁ = K := I₁.span_eq
  have sp₂ : span D₂ = K := I₂.span_eq
  have labels : ∀ k ≤ K, (k ∈ boundaryX D₁ ↔ k ∈ boundaryX D₂) ∧
      (k ∈ boundaryY D₁ ↔ k ∈ boundaryY D₂) := by
    intro k hk
    by_cases k0 : k = 0
    · subst k0
      have y : ∀ {D : Diagram} (hD : IsConnectedSkew D), 0 ∈ boundaryY D := by
        intro D hD
        rw [← uA_ne_zero_iff hD, uA_zero]
        exact one_ne_zero
      exact ⟨iff_of_false (zero_notMem_boundaryX I₁.connected (by omega))
          (zero_notMem_boundaryX I₂.connected (by omega)),
        iff_of_true (y I₁.connected) (y I₂.connected)⟩
    have h := boundary_eq_of_inputs (N := K) (w := K - 1) I₁.connected I₂.connected sp₁ sp₂
      (by omega) (fun j _ => (same j).symm) (k := K - k) (by omega)
    rwa [show K - (K - k) = k by omega] at h
  have eS : (itemMask hE₁ I₁).S = (itemMask hE₂ I₂).S := by
    ext k
    rw [itemMask_S, itemMask_S]
    exact (labels _ (Nat.lt_succ_iff.1 k.isLt)).2
  have eP : (itemMask hE₁ I₁).P = (itemMask hE₂ I₂).P := by
    ext k
    rw [itemMask_P, itemMask_P]
    exact (labels _ (Nat.lt_succ_iff.1 k.isLt)).1
  refine paddedInverse_unique (itemMask hE₁ I₁).isPaddedInverse ?_
  rw [eS, eP]
  exact (itemMask hE₂ I₂).isPaddedInverse

/-- The inverse of a gap on the columns of an item starting with it is that of the item. -/
private theorem gap_item_inverse (hE : IsConnectedSkew E) {s : ℕ} (s0 : 0 < s)
    (cut₀ : IsCut E (s - 1)) (cut₁ : IsCut E (s + n)) (h : s + n < span E) (I : ItemOf E s K D)
    (Kn : K ≤ n) (x y : Fin (K + 1)) :
    (gapMask hE s0 cut₀ cut₁).inverse ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
      = (itemMask hE I).inverse x y := by
  unfold itemMask
  rw [gapMask_inverse hE rfl s0 cut₀ cut₁ h,
    gapMask_inverse hE rfl I.one_le I.cut_left I.cut_right (by omega)]

/-- **Row zero of a gap starting with an item** is the turned input of the item over its monic. -/
private theorem gap_row_zero (hE : IsConnectedSkew E) {s : ℕ} (s0 : 0 < s)
    (cut₀ : IsCut E (s - 1)) (cut₁ : IsCut E (s + n)) (h : s + n < span E) (I : ItemOf E s K D)
    (Kn : K ≤ n) (y : Fin (n + 1)) :
    (gapMask hE s0 cut₀ cut₁).inverse 0 y
      = if y.val ≤ K then uA (isConnectedSkew_rotate I.connected) (K - y.val) / chi I.connected
        else 0 := by
  split_ifs with c
  · have a := gap_item_inverse hE s0 cut₀ cut₁ h I Kn 0 ⟨y.val, by omega⟩
    unfold itemMask at a
    rw [item_row hE I] at a
    exact a
  · have stop : (gapMask hE s0 cut₀ cut₁).IsStop ⟨K, by omega⟩ :=
      (gapMask_isStop_iff hE s0 cut₀ cut₁ _).2 I.cut_right
    exact inverse_eq_zero_of_stop _ _ stop 0 y (Fin.zero_le _) (Fin.lt_def.2 (not_le.1 c))

private theorem rowFactor_zero (u : PowerSeries HField) (w : Fin (n + 1)) (η : HField)
    {x : Fin (n + 1)} (hx : w.val < x.val) : rowFactor u w η x = 0 := by
  have x0 : x ≠ 0 := fun c => by
    have := congrArg Fin.val c
    rw [Fin.val_zero] at this
    omega
  rw [rowFactor, ite_eq_right x0, sub_zero, toep, of_apply,
    ite_eq_right (show ¬x ≤ w from fun c => by
      have : x.val ≤ w.val := c
      omega)]

/-- A post row read on a longer window that agrees with a shorter one on the rows through `w`. -/
private theorem postRow_window (u : PowerSeries HField) (η : HField) {m : ℕ} (mn : m ≤ n)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (L' : Matrix (Fin (m + 1)) (Fin (m + 1)) HField)
    (w : Fin (n + 1)) (w' : Fin (m + 1)) (hw : w'.val = w.val)
    (y : Fin (n + 1)) (y' : Fin (m + 1))
    (same : ∀ (x : Fin (n + 1)) (x' : Fin (m + 1)), x.val = x'.val → L x y = L' x' y') :
    postRow u L w η y = postRow u L' w' η y' := by
  have wm := w'.isLt
  rw [postRow_eq_sum, postRow_eq_sum]
  symm
  refine Fintype.sum_of_injective (Fin.castLE (by omega : m + 1 ≤ n + 1))
    (Fin.castLE_injective _) _ _ (fun x hx => ?_) (fun x => ?_)
  · have : ¬x.val < m + 1 := fun c => hx ⟨⟨x.val, c⟩, Fin.ext rfl⟩
    rw [rowFactor_zero u w η (by omega), zero_mul]
  · have xl := x.isLt
    have f : rowFactor u w' η x = rowFactor u w η (Fin.castLE (by omega : m + 1 ≤ n + 1) x) := by
      have z : (x = 0) = (Fin.castLE (by omega : m + 1 ≤ n + 1) x = 0) := by
        simp only [Fin.ext_iff, Fin.val_castLE, Fin.val_zero]
      simp only [rowFactor, z, toep, of_apply, Fin.le_def, Fin.val_castLE, hw]
    rw [f, same (Fin.castLE _ x) x rfl]

/-- `postRow_opened` for a gap of another word `E`, with the unit of the word `A`.

TODO-COPIED: from `postRow_opened` (`Forces/Opened.lean`). -/
private theorem postRow_shift (hE : IsConnectedSkew E) (u : PowerSeries HField) {s g : ℕ}
    (s0 : 0 < s) (g0 : 0 < g) (cut₀ : IsCut E (s - 1)) (cut₁ : IsCut E (s + n))
    (h : s + n < span E) (opening : IsCut E (s + g - 1)) (w : Fin (n + 1)) (gw : g ≤ w.val)
    (η : HField) (s0' : 0 < s + g) (cut₁' : IsCut E (s + g + (n - g))) (w' : Fin (n - g + 1))
    (hw' : w'.val = w.val - g) (y : Fin (n + 1)) (y' : Fin (n - g + 1)) (hy : y.val = g + y'.val) :
    postRow u (gapMask hE s0 cut₀ cut₁).inverse w η y
      = postRow u (gapMask hE s0' opening cut₁').inverse w' 0 y' := by
  have wn := w.isLt
  have gn : g ≤ n := by omega
  have h' : s + g + (n - g) < span E := by omega
  set W := gapMask hE s0 cut₀ cut₁ with hW
  set V := gapMask hE s0' opening cut₁' with hV
  have gk : g - 1 < n + 1 := by omega
  have stop : W.IsStop ⟨g - 1, gk⟩ := by
    refine (gapMask_isStop_iff hE s0 cut₀ cut₁ _).2 ?_
    change IsCut E (s + (g - 1))
    rwa [show s + (g - 1) = s + g - 1 by omega]
  have zero : ∀ x : Fin (n + 1), x.val < g → W.inverse x y = 0 := fun x hx =>
    inverse_eq_zero_of_stop W _ stop x y (Fin.le_def.2 (by change x.val ≤ g - 1; omega))
      (Fin.lt_def.2 (by change g - 1 < y.val; omega))
  have same : ∀ (x : Fin (n + 1)) (x' : Fin (n - g + 1)), x.val = g + x'.val →
      W.inverse x y = V.inverse x' y' := by
    intro x x' hx
    rw [hW, hV, gapMask_inverse hE rfl s0 cut₀ cut₁ h,
      gapMask_inverse hE rfl s0' opening cut₁' h']
    congr 2 <;> omega
  have factor : ∀ (x : Fin (n + 1)) (x' : Fin (n - g + 1)), x.val = g + x'.val →
      rowFactor u w η x = rowFactor u w' 0 x' := by
    intro x x' hx
    have x0 : x ≠ 0 := fun c => by
      have := congrArg Fin.val c
      rw [Fin.val_zero] at this
      omega
    rw [rowFactor, rowFactor, ite_eq_right x0, sub_zero]
    simp only [ite_self, sub_zero, toep, of_apply, Fin.le_def]
    exact if_congr (by omega) (congrArg (fun k => coeff k u⁻¹) (by omega)) rfl
  rw [postRow_eq_sum, postRow_eq_sum]
  symm
  refine Fintype.sum_of_injective (fun x : Fin (n - g + 1) => (⟨g + x.val, by omega⟩ : Fin (n + 1)))
    (fun a b c => Fin.ext (by
      have := congrArg Fin.val c
      change g + a.val = g + b.val at this
      omega)) _ _ (fun x hx => ?_) (fun x => ?_)
  · have : x.val < g := by
      by_contra c
      have xl := x.isLt
      refine hx ⟨⟨x.val - g, by omega⟩, Fin.ext ?_⟩
      change g + (x.val - g) = x.val
      omega
    rw [zero x this, mul_zero]
  · rw [factor ⟨g + x.val, by omega⟩ x rfl, same ⟨g + x.val, by omega⟩ x rfl]

/-- TODO-COPIED: from the private `low_of_padded` (`Forces/BottomWord.lean`). -/
private theorem low_of_tests {V : WeakMask n} {K : ℕ}
    (P : ∀ p ∈ V.P, p.val < K) (x y : Fin (n + 1)) : V.inverse x y ∈ lettersBefore K := by
  have hV := V.isPaddedInverse
  by_cases h : V.inverse x y = 0
  · rw [h]
    exact zero_mem _
  intro ℓ hℓ
  have dT : ∀ (p : Fin (n + 1)), p ∈ V.P → ∀ s, dh ℓ (heatSquare n p s) = 0 := by
    intro p hp s
    have := P p hp
    rw [heatSquare_eq_toep, toep, of_apply]
    split_ifs
    · rw [hS, PowerSeries.coeff_mk, dh_hK, ite_eq_right (by omega)]
    · exact dh_zero ℓ
  have d := congrFun (congrFun (dM_paddedInverse hV ℓ) x) y
  have e : ∀ a b, dM ℓ V.inverse a b = dh ℓ (V.inverse a b) := fun a b => by
    simp only [dM, map_apply]
  rw [← e, d, Matrix.neg_apply, mul_apply, neg_eq_zero]
  refine sum_eq_zero fun s _ => ?_
  rw [mul_apply, sum_eq_zero fun p _ => ?_, zero_mul]
  by_cases hp : p ∈ V.P
  · rw [show dM ℓ (heatSquare n) p s = dh ℓ (heatSquare n p s) from by
      simp only [dM, map_apply], dT p hp s, mul_zero]
  · rw [show V.inverse x p = 0 from by_contra fun c => hp (hV.support _ _ c).2, zero_mul]

/-- **The proper mask of a first item** is the gap of its word between the cuts `0` and `K - 1`,
moved one position. -/
private theorem proper_inverse {V : WeakMask n} (hD : IsConnectedSkew D) (m1 : 0 < 1)
    (cut₀ : IsCut D (1 - 1)) {m : ℕ} (cut₁ : IsCut D (1 + m)) (mn : m + 1 ≤ n)
    (memS : ∀ x, x ∈ V.S ↔ x.val ∈ boundaryY D ∧ x.val ≠ 0 ∧ x.val < m + 2)
    (memP : ∀ x, x ∈ V.P ↔ x.val ∈ boundaryX D ∧ x.val < m + 2)
    (x y : Fin (m + 1)) :
    V.inverse ⟨x.val + 1, by omega⟩ ⟨y.val + 1, by omega⟩
      = (gapMask hD m1 cut₀ cut₁).inverse x y := by
  set X := gapMask hD m1 cut₀ cut₁ with hX
  have hV := V.isPaddedInverse
  let e : Fin (m + 1) → Fin (n + 1) := fun x => ⟨x.val + 1, by omega⟩
  have inj : Function.Injective e := fun a b c => by
    have := congrArg Fin.val c
    change a.val + 1 = b.val + 1 at this
    exact Fin.ext (by omega)
  have XS : ∀ x : Fin (m + 1), x ∈ X.S ↔ e x ∈ V.S := fun x => by
    have xl := x.isLt
    rw [memS, hX]
    change x ∈ gapS D 1 m ↔ x.val + 1 ∈ boundaryY D ∧ x.val + 1 ≠ 0 ∧ x.val + 1 < m + 2
    rw [gapS, mem_filter, Nat.add_comm x.val 1]
    exact ⟨fun h => ⟨h.2, by omega, by omega⟩, fun h => ⟨mem_univ _, h.1⟩⟩
  have XP : ∀ x : Fin (m + 1), x ∈ X.P ↔ e x ∈ V.P := fun x => by
    have xl := x.isLt
    rw [memP, hX]
    change x ∈ gapP D 1 m ↔ x.val + 1 ∈ boundaryX D ∧ x.val + 1 < m + 2
    rw [gapP, mem_filter, Nat.add_comm x.val 1]
    exact ⟨fun h => ⟨h.2, by omega⟩, fun h => ⟨mem_univ _, h.1⟩⟩
  have range : ∀ q : Fin (n + 1), q.val ≠ 0 → q.val < m + 2 → q ∈ Set.range e := fun q q0 qm =>
    ⟨⟨q.val - 1, by omega⟩, Fin.ext (by change q.val - 1 + 1 = q.val; omega)⟩
  have heat : ∀ p s : Fin (m + 1), heatSquare m p s = heatSquare n (e p) (e s) := fun p s => by
    rw [heatSquare_apply, heatSquare_apply]
    refine congrArg _ (congrArg _ ?_)
    change (p.val : ℤ) - s.val = ((p.val + 1 : ℕ) : ℤ) - ((s.val + 1 : ℕ) : ℤ)
    push_cast
    ring
  have inv : IsPaddedInverse (heatSquare m) X.S X.P
      (Matrix.of fun x y => V.inverse (e x) (e y)) := by
    refine ⟨fun x y h => ?_, fun x hx x' hx' => ?_, fun y hy y' hy' => ?_⟩
    · have := hV.support _ _ h
      exact ⟨(XS x).2 this.1, (XP y).2 this.2⟩
    · have a := hV.left _ ((XS x).1 hx) _ ((XS x').1 hx')
      rw [mul_apply] at a ⊢
      rw [if_congr inj.eq_iff.symm rfl rfl, ← a]
      refine Fintype.sum_of_injective e inj _ _ (fun q hq => ?_) (fun q => ?_)
      · rw [show V.inverse (e x) q = 0 from by_contra fun c => ?_, zero_mul]
        have h := (memP q).1 (hV.support _ _ c).2
        refine hq (range q (fun q0 => ?_) h.2)
        rw [q0] at h
        exact zero_notMem_boundaryX hD (by have := cut₁.1; omega) h.1
      · rw [of_apply, heat]
    · have a := hV.right _ ((XP y).1 hy) _ ((XP y').1 hy')
      rw [mul_apply] at a ⊢
      rw [if_congr inj.eq_iff.symm rfl rfl, ← a]
      refine Fintype.sum_of_injective e inj _ _ (fun q hq => ?_) (fun q => ?_)
      · rw [show V.inverse q (e y') = 0 from by_contra fun c => ?_, mul_zero]
        have h := (memS q).1 (hV.support _ _ c).1
        exact hq (range q h.2.1 h.2.2)
      · rw [of_apply, heat]
  exact congrFun (congrFun (paddedInverse_unique inv X.isPaddedInverse) x) y

/-- **The surviving border** of a post row `H` with last nonzero column `M`: from column `a` on it
is the post row of the item `[a, M]`, equal to a low row plus a multiple of the turned input. -/
private def Border (u : PowerSeries HField) (τ δ o w : ℕ) (η : HField) (A₀ : Diagram) (s₀ : ℕ)
    (H : Fin (n + 1) → HField) (M : Fin (n + 1)) : Prop :=
  ∃ a, o + a ≤ δ ∧ a ≤ w ∧ a ≤ M.val ∧ (0 < o + a → M.val - a ≤ 2 * τ) ∧
    ∃ (E : Diagram) (hE : IsConnectedSkew E) (s : ℕ) (D : Diagram) (I : ItemOf E s (M.val - a) D)
      (R : Fin (n + 1) → HField) (ν : HField),
      ν ≠ 0 ∧ ν ∈ lettersBefore (M.val - a) ∧ (∀ y, R y ∈ lettersBefore (M.val - a)) ∧
      H M = ν / chi I.connected ∧
      (a = 0 → Nonempty (ItemOf A₀ s₀ (M.val - a) D)) ∧
      (∀ y : Fin (n + 1), a ≤ y.val → y.val ≤ M.val →
        H y = R y + ν * (uA (isConnectedSkew_rotate I.connected) (M.val - y.val)
          / chi I.connected)) ∧
      ∀ (y : Fin (n + 1)) (y' : Fin (M.val - a + 1)) (w' : Fin (M.val - a + 1)),
        y.val = a + y'.val → w'.val = w - a →
        H y = postRow u (itemMask hE I).inverse w' (if o + a = 0 then η else 0) y'

/-- **The first surviving border**, descending through proper interiors.  The window `[s, s + n]` of
`E` sits at position `o` of the original gap. -/
private theorem exists_border (u : PowerSeries HField) {τ δ : ℕ} (τ0 : 0 < τ)
    (inv : ∀ t < τ, coeff t u⁻¹ ∈ lettersBefore τ) (n : ℕ) :
    ∀ (E : Diagram) (hE : IsConnectedSkew E) (s : ℕ) (s0 : 0 < s) (cut₀ : IsCut E (s - 1))
      (cut₁ : IsCut E (s + n)), s + n < span E → ∀ (o : ℕ) (w : Fin (n + 1)), o + w.val < τ →
      ∀ (η : HField), η ∈ lettersBefore (τ + δ) → (0 < o → η = 0) →
      (∀ g j, 0 < o + g → g ≤ w.val → w.val < j → j ≤ n → τ + δ ≤ o + j →
        heightB E (s + j) = heightB E (s + g - 1) →
        (∀ k, g ≤ k → k < j → heightB E (s + g - 1) < heightB E (s + k)) →
        o + g ≤ δ ∧ j - g ≤ 2 * τ) →
      ∀ M : Fin (n + 1), τ + δ ≤ o + M.val →
      postRow u (gapMask hE s0 cut₀ cut₁).inverse w η M ≠ 0 →
      (∀ y : Fin (n + 1), M.val < y.val →
        postRow u (gapMask hE s0 cut₀ cut₁).inverse w η y = 0) →
      Border u τ δ o w.val η E s (postRow u (gapMask hE s0 cut₀ cut₁).inverse w η) M := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E hE s s0 cut₀ cut₁ inside o w oτ η hη η0 short M Mτ atM past
  have wn := w.isLt
  have Mn : M.val ≤ n := Nat.lt_succ_iff.1 M.isLt
  -- no cut from `w` to the date
  have nocut : ∀ k, w.val ≤ k → o + k < τ + δ → k ≤ n → ¬IsCut E (s + k) := by
    intro k wk kτ kn cut
    have := gapMask_stopFrom_lt hE s0 cut₀ cut₁ w ⟨k, by omega⟩ (Fin.le_def.2 wk)
      (b := τ + δ - o) (by change k < τ + δ - o; omega) cut
    refine atM ?_
    rw [← stopPostRow_eq]
    exact stopPostRow_eq_zero _ u w η M (Fin.lt_def.2 (by omega))
  -- the opening of the whole through `w`
  set g := Nat.findGreatest (fun g => IsCut E (s + g - 1)) w.val with hg
  have opening : IsCut E (s + g - 1) :=
    Nat.findGreatest_spec (P := fun g => IsCut E (s + g - 1)) (m := 0) (Nat.zero_le _)
      (by simpa using cut₀)
  have gw : g ≤ w.val := Nat.findGreatest_le _
  have great : ∀ k, g < k → k ≤ w.val → ¬IsCut E (s + k - 1) := fun k h1 h2 q =>
    absurd (Nat.le_findGreatest (P := fun g => IsCut E (s + g - 1)) h2 q) (not_le.2 h1)
  have notcut : ¬IsCut E (s + g) := by
    intro c
    rcases eq_or_lt_of_le gw with h | h
    · exact nocut g (by omega) (by omega) (by omega) c
    · exact great (g + 1) (by omega) h (by rwa [show s + (g + 1) - 1 = s + g by omega])
  have cw := closedWord_wordX_wordY hE
  have sE : s + g < span E := by omega
  rcases exists_item_of_cut cw (a := s + g) (by omega) sE opening.2 with q | ⟨e, eE, q⟩
  · exact absurd ⟨sE, q.2.2⟩ notcut
  have lt := q.lt
  have ecut : IsCut E (s + (e - s)) := by
    rw [show s + (e - s) = e by omega]
    exact ⟨eE, q.ret⟩
  have en : e - s ≤ n := by
    by_contra c
    have := q.above (s + n) (by omega) (by omega)
    have r : wordHeight (wordX E) (wordY E) (s + n) = 1 := cut₁.2
    omega
  have we : w.val < e - s := by
    by_contra c
    rcases eq_or_lt_of_le (not_lt.1 c) with h | h
    · exact nocut (e - s) (by omega) (by omega) en ecut
    · refine great (e - s + 1) (by omega) (by omega) ?_
      rwa [show s + (e - s + 1) - 1 = s + (e - s) by omega]
  have eτ : τ + δ ≤ o + (e - s) := by
    by_contra c
    exact nocut (e - s) (by omega) (by omega) en ecut
  set K := e - (s + g) with hKv
  have gK : g + K = e - s := by omega
  have og : o + g ≤ δ ∧ (0 < o + g → K ≤ 2 * τ) := by
    rcases Nat.eq_zero_or_pos (o + g) with h | h
    · exact ⟨by omega, fun c => by omega⟩
    have hs : heightB E (s + g - 1) = 1 := opening.2
    have := short g (e - s) h gw we en eτ (ecut.2.trans hs.symm) fun k gk ke => by
      rw [hs]
      exact q.above (s + k) (by omega) (by omega)
    exact ⟨this.1, fun _ => by omega⟩
  -- the window started at the opening
  have s0' : 0 < s + g := by omega
  have cut₁' : IsCut E (s + g + (n - g)) := by rwa [show s + g + (n - g) = s + n by omega]
  have inside' : s + g + (n - g) < span E := by omega
  set η' : HField := if g = 0 then η else 0 with hη'
  have η'o : (if o + g = 0 then η else 0) = η' := by
    rw [hη']
    rcases Nat.eq_zero_or_pos o with h | h
    · rw [h, Nat.zero_add]
    · rw [η0 h]
      simp only [ite_self]
  set w' : Fin (n - g + 1) := ⟨w.val - g, by omega⟩ with hw'
  set W := gapMask hE s0' opening cut₁' with hW
  have shift : ∀ (y : Fin (n + 1)) (y' : Fin (n - g + 1)), y.val = g + y'.val →
      postRow u (gapMask hE s0 cut₀ cut₁).inverse w η y = postRow u W.inverse w' η' y' := by
    intro y y' hy
    by_cases g0 : g = 0
    · have a : η' = η := by rw [hη', ite_eq_left g0]
      have gen : ∀ (b : ℕ) (b0 : 0 < s + b) (c₀ : IsCut E (s + b - 1))
          (c₁ : IsCut E (s + b + (n - b))), b = 0 → ∀ (v : Fin (n - b + 1)) (z : Fin (n - b + 1)),
          v.val = w.val → z.val = y.val →
          postRow u (gapMask hE s0 cut₀ cut₁).inverse w η y
            = postRow u (gapMask hE b0 c₀ c₁).inverse v η z := by
        intro b b0 c₀ c₁ hb v z hv hz
        subst hb
        obtain rfl : v = w := Fin.ext hv
        obtain rfl : z = y := Fin.ext hz
        rfl
      rw [a]
      exact gen g s0' opening cut₁' g0 w' y' (by change w.val - g = w.val; omega) (by omega)
    · have a : η' = 0 := by rw [hη', ite_eq_right g0]
      rw [a]
      exact postRow_shift hE u s0 (Nat.pos_of_ne_zero g0) cut₀ cut₁ inside opening w gw η s0'
        cut₁' w' rfl y y' hy
  -- the first item
  obtain ⟨D, I⟩ := exists_itemOf hE q eE
  rw [← hKv] at I
  have spD : span D = K := I.span_eq
  have Kn : K ≤ n - g := by omega
  have K0 : 0 < K := by omega
  set kK : Fin (n - g + 1) := ⟨K, by omega⟩ with hkK
  have stopK : W.IsStop kK := (gapMask_isStop_iff hE s0' opening cut₁' _).2 I.cut_right
  have first : W.stopFrom 0 = kK := by
    refine le_antisymm (min'_le _ _ (mem_filter.2 ⟨mem_univ _, Fin.zero_le _, stopK⟩)) ?_
    by_contra c
    have c' : (W.stopFrom 0).val < K := Fin.lt_def.1 (not_le.1 c)
    have cut := (gapMask_isStop_iff hE s0' opening cut₁' _).1 (W.stopFrom_spec 0).2
    have := q.above (s + g + (W.stopFrom 0).val) (by omega) (by omega)
    have r : wordHeight (wordX E) (wordY E) (s + g + (W.stopFrom 0).val) = 1 := cut.2
    omega
  set χ := chi I.connected with hχ
  have χ0 : χ ≠ 0 := chi_ne_zero _
  set t := uA (isConnectedSkew_rotate I.connected) with ht
  have rowzero : ∀ y : Fin (n - g + 1), W.inverse 0 y
      = if y.val ≤ K then t (K - y.val) / χ else 0 :=
    fun y => gap_row_zero hE s0' opening cut₁' inside' I Kn y
  have corner : W.inverse 0 kK = χ⁻¹ := by
    rw [rowzero, ite_eq_left (le_refl K), Nat.sub_self, ht, uA_zero, one_div]
  have zeroS : (0 : Fin (n - g + 1)) ∈ W.S := by
    have : W.inverse 0 kK ≠ 0 := by rw [corner]; exact inv_ne_zero χ0
    exact (W.isPaddedInverse.support _ _ this).1
  obtain ⟨V, j, -, -, VS, VP, update⟩ :=
    first_whole_update W zeroS kK first K0 χ0 corner
  have VPK : ∀ x ∈ V.P, x.val < K := fun x hx => Fin.lt_def.1 ((VP x).1 hx).2
  set R : Fin (n - g + 1) → HField := fun y => postRow u V.inverse w' η' y with hR
  have Rend : ∀ y : Fin (n - g + 1), K ≤ y.val → R y = 0 := by
    intro y hy
    simp only [hR]
    rw [postRow_eq_sum]
    refine sum_eq_zero fun x _ => ?_
    rw [show V.inverse x y = 0 from by_contra fun c => by
      have := VPK y (V.isPaddedInverse.support _ _ c).2
      omega, mul_zero]
  have rowstop : ∀ y : Fin (n - g + 1), K < y.val → postRow u W.inverse w' η' y = 0 := by
    intro y hy
    have st : W.stopFrom w' ≤ kK :=
      min'_le _ _ (mem_filter.2 ⟨mem_univ _, Fin.le_def.2 (by change w.val - g ≤ K; omega), stopK⟩)
    have st' : (W.stopFrom w').val ≤ K := Fin.le_def.1 st
    rw [← stopPostRow_eq]
    exact stopPostRow_eq_zero _ u w' η' y (Fin.lt_def.2 (by omega))
  set ν := ∑ x : Fin (n - g + 1), rowFactor u w' η' x * uA I.connected x.val with hν
  have split : ∀ y : Fin (n - g + 1), y.val ≤ K →
      postRow u W.inverse w' η' y = R y + ν * W.inverse 0 y := by
    intro y hy
    simp only [hR]
    rw [hν, postRow_eq_sum, postRow_eq_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x.val ≤ w'.val
    swap
    · rw [rowFactor_zero u w' η' (by omega)]
      ring
    have xK : x.val ≤ K := by
      have : w'.val = w.val - g := rfl
      omega
    have col : W.inverse x kK = uA I.connected x.val / χ :=
      item_column hE rfl I (n := n - g) cut₁' inside' Kn ⟨x.val, by omega⟩
    rw [update x (Fin.le_def.2 xK) y (Fin.le_def.2 hy), col]
    field_simp
  set M' : Fin (n - g + 1) := ⟨M.val - g, by omega⟩ with hM'
  have Mv : M'.val = M.val - g := rfl
  have atM' : postRow u W.inverse w' η' M' ≠ 0 := by
    rwa [← shift M M' (by omega)]
  have past' : ∀ y : Fin (n - g + 1), M'.val < y.val → postRow u W.inverse w' η' y = 0 := by
    intro y hy
    have yl := y.isLt
    rw [← shift ⟨g + y.val, by omega⟩ y rfl]
    exact past _ (by change M.val < g + y.val; omega)
  have MK : M'.val ≤ K := by
    by_contra c
    exact atM' (rowstop M' (by omega))
  have gM : g ≤ M.val := by omega
  have τK : τ ≤ M.val - g := by omega
  have ηK : o + g = 0 → η' ∈ lettersBefore (M.val - g) := by
    intro h
    rw [← η'o, ite_eq_left h]
    exact lettersBefore_mono (by omega) hη
  have factor : ∀ x, rowFactor u w' η' x ∈ lettersBefore (M.val - g) := by
    intro x
    refine sub_mem ?_ ?_
    · rw [toep, of_apply]
      split_ifs
      · refine lettersBefore_mono τK (inv _ ?_)
        have : w'.val = w.val - g := rfl
        omega
      · exact zero_mem _
    · split_ifs
      · rcases Nat.eq_zero_or_pos (o + g) with h | h
        · exact ηK h
        · rw [← η'o, ite_eq_right (by omega)]
          exact zero_mem _
      · exact zero_mem _
  by_cases ν0 : ν ≠ 0
  · -- the border of this item survives
    have atK : postRow u W.inverse w' η' kK = ν / χ := by
      rw [split kK le_rfl, Rend kK le_rfl, zero_add, corner, div_eq_mul_inv]
    have KM : K = M.val - g := by
      have : K ≤ M'.val := by
        by_contra c
        have := past' kK (show M'.val < K by omega)
        rw [atK] at this
        exact div_ne_zero ν0 χ0 this
      omega
    have main : ∀ (L : ℕ) (IL : ItemOf E (s + g) L D), L = M.val - g → L = K →
        Border u τ δ o w.val η E s (postRow u (gapMask hE s0 cut₀ cut₁).inverse w η) M := by
      intro L IL hL hLK
      subst hL
      rw [← hLK] at rowzero split Rend VPK gK og
      refine ⟨g, og.1, gw, gM, fun h => ?_, E, hE, s + g, D, IL, ?_⟩
      · have := og.2 h
        omega
      refine ⟨fun y => if h : y.val - g < n - g + 1 then R ⟨y.val - g, h⟩ else 0, ν, ν0, ?_, ?_,
        ?_, fun h => ?_, ?_, ?_⟩
      · rw [hν]
        refine sum_mem fun x _ => mul_mem (factor x) ?_
        intro a ha
        exact dh_uA I.connected (by omega) x.val
      · intro y
        dsimp only
        split_ifs
        · rw [hR]
          dsimp only
          rw [postRow_eq_sum]
          exact sum_mem fun x _ => mul_mem (factor x)
            (lettersBefore_mono (by omega) (low_of_tests VPK x _))
        · exact zero_mem _
      · rw [shift M kK (by change M.val = g + K; omega), atK]
      · have gen : ∀ t, t = s → ItemOf E t (M.val - g) D → Nonempty (ItemOf E s (M.val - g) D) :=
          fun t ht J => ⟨ht ▸ J⟩
        exact gen (s + g) (by omega) IL
      · intro y gy yM
        have yl : y.val - g < n - g + 1 := by omega
        dsimp only
        rw [dite_eq_left yl, shift y ⟨y.val - g, yl⟩ (by change y.val = g + (y.val - g); omega),
          split _ (show y.val - g ≤ M.val - g by omega), rowzero,
          ite_eq_left (show y.val - g ≤ M.val - g by omega),
          show M.val - g - (y.val - g) = M.val - y.val by omega]
      · intro y y' v hy hv
        have y'l := y'.isLt
        rw [η'o, shift y ⟨y'.val, by omega⟩ hy]
        refine postRow_window u η' (by omega) _ _ w' v (by rw [hv]) _ _ fun x x' hx => ?_
        have x'l := x'.isLt
        have a := gap_item_inverse hE s0' opening cut₁' inside' IL (by omega) x' y'
        rw [← hW] at a
        rw [← a]
        congr 1
        exact Fin.ext hx
    exact main _ (KM ▸ I) rfl KM.symm
  · -- the border scalar vanishes: continue in the proper interior
    push Not at ν0
    have proper : ∀ y : Fin (n - g + 1), postRow u W.inverse w' η' y = R y := by
      intro y
      by_cases hy : y.val ≤ K
      · rw [split y hy, ν0, zero_mul, add_zero]
      · rw [rowstop y (by omega), Rend y (by omega)]
    have w'0 : 0 < w'.val := by
      by_contra c
      refine atM' ?_
      rw [proper]
      simp only [hR]
      rw [postRow_eq_sum]
      refine sum_eq_zero fun x _ => ?_
      by_cases hx : x.val = 0
      · have x0 : x = 0 := Fin.ext hx
        rw [show V.inverse x M' = 0 from by_contra fun h =>
          ((VS x).1 (V.isPaddedInverse.support _ _ h).1).2.1 x0, mul_zero]
      · rw [rowFactor_zero u w' η' (by omega), zero_mul]
    have w'v : w'.val = w.val - g := rfl
    have K2 : 2 ≤ K := by omega
    obtain ⟨m, hm⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
    have cwD := closedWord_wordX_wordY I.connected
    have c₀ : IsCut D (1 - 1) := ⟨by omega, cwD.height_first⟩
    have c₁ : IsCut D (1 + m) := by
      rw [show 1 + m = span D - 1 by omega]
      exact ⟨by omega, cwD.height_pred⟩
    set X := gapMask I.connected Nat.one_pos c₀ c₁ with hX
    have VS' : ∀ x, x ∈ V.S ↔ x.val ∈ boundaryY D ∧ x.val ≠ 0 ∧ x.val < m + 2 := by
      intro x
      rw [VS]
      have key : x.val < K → (x ∈ W.S ↔ x.val ∈ boundaryY D) := fun xK => by
        rw [I.mem_boundaryY xK.le, hW]
        exact mem_filter.trans (and_iff_right (mem_univ _))
      rw [Fin.lt_def, show kK.val = K from rfl,
        show (x ≠ 0) = (x.val ≠ 0) by simp only [ne_eq, Fin.ext_iff, Fin.val_zero]]
      exact ⟨fun h => ⟨(key h.2.2).1 h.1, h.2.1, by omega⟩,
        fun h => ⟨(key (by omega)).2 h.1, h.2.1, by omega⟩⟩
    have VP' : ∀ x, x ∈ V.P ↔ x.val ∈ boundaryX D ∧ x.val < m + 2 := by
      intro x
      rw [VP]
      have key : x.val < K → (x ∈ W.P ↔ x.val ∈ boundaryX D) := fun xK => by
        rw [I.mem_boundaryX xK.le, hW]
        exact mem_filter.trans (and_iff_right (mem_univ _))
      rw [Fin.lt_def, show kK.val = K from rfl]
      exact ⟨fun h => ⟨(key h.2).1 h.1, by omega⟩,
        fun h => ⟨(key (by omega)).2 h.1, by omega⟩⟩
    set v : Fin (m + 1) := ⟨w'.val - 1, by omega⟩ with hv
    have inner : ∀ (y : Fin (n - g + 1)) (z : Fin (m + 1)), y.val = z.val + 1 →
        R y = postRow u X.inverse v 0 z := by
      intro y z hy
      have zl := z.isLt
      simp only [hR]
      rw [postRow_eq_sum, postRow_eq_sum]
      symm
      refine Fintype.sum_of_injective
        (fun x : Fin (m + 1) => (⟨x.val + 1, by omega⟩ : Fin (n - g + 1)))
        (fun a b c => Fin.ext (by
          have := congrArg Fin.val c
          change a.val + 1 = b.val + 1 at this
          omega)) _ _ (fun x hx => ?_) (fun x => ?_)
      · by_cases x0 : x.val = 0
        · have x0' : x = 0 := Fin.ext x0
          rw [show V.inverse x y = 0 from by_contra fun h =>
            ((VS x).1 (V.isPaddedInverse.support _ _ h).1).2.1 x0', mul_zero]
        rw [rowFactor_zero u w' η' ?_, zero_mul]
        by_contra c
        exact hx ⟨⟨x.val - 1, by omega⟩, Fin.ext (by change x.val - 1 + 1 = x.val; omega)⟩
      · have xl := x.isLt
        have e : y = ⟨z.val + 1, by omega⟩ := Fin.ext hy
        have a := proper_inverse (V := V) I.connected Nat.one_pos c₀ c₁ (by omega) VS' VP' x z
        rw [← hX, ← e] at a
        have nz : (⟨x.val + 1, by omega⟩ : Fin (n - g + 1)) ≠ 0 := fun c => by
          have := congrArg Fin.val c
          rw [Fin.val_zero] at this
          change x.val + 1 = 0 at this
          omega
        have f : rowFactor u v 0 x = rowFactor u w' η' ⟨x.val + 1, by omega⟩ := by
          rw [rowFactor, rowFactor, ite_eq_right nz]
          simp only [ite_self, sub_zero, toep, of_apply, Fin.le_def]
          exact if_congr (by change x.val ≤ w'.val - 1 ↔ x.val + 1 ≤ w'.val; omega)
            (congrArg (fun k => coeff k u⁻¹)
              (by change w'.val - 1 - x.val = w'.val - (x.val + 1); omega)) rfl
        rw [f, a]
    -- the columns of the proper interior
    have MK1 : M'.val < K := by
      by_contra c
      exact atM' (by rw [proper, Rend M' (by omega)])
    have down : ∀ (y : Fin (n + 1)) (z : Fin (m + 1)), y.val = g + 1 + z.val →
        postRow u (gapMask hE s0 cut₀ cut₁).inverse w η y = postRow u X.inverse v 0 z := by
      intro y z hy
      have zl := z.isLt
      rw [shift y ⟨z.val + 1, by omega⟩ (by change y.val = g + (z.val + 1); omega), proper]
      exact inner _ z rfl
    set M'' : Fin (m + 1) := ⟨M.val - g - 1, by omega⟩ with hM''
    have M''v : M''.val = M.val - g - 1 := rfl
    have vv : v.val = w'.val - 1 := rfl
    have at'' : postRow u X.inverse v 0 M'' ≠ 0 := by
      rwa [← down M M'' (by omega)]
    have past'' : ∀ z : Fin (m + 1), M''.val < z.val → postRow u X.inverse v 0 z = 0 := by
      intro z hz
      have zl := z.isLt
      rw [← down ⟨g + 1 + z.val, by omega⟩ z rfl]
      exact past _ (by change M.val < g + 1 + z.val; omega)
    have height : ∀ k ≤ K, heightB E (s + g + k) = 1 + heightB D k := by
      intro k hk
      have h : heightB E (s + g + k) = heightB E (s + g - 1) + heightB D k := by
        unfold heightB wordHeight
        rw [show s + g + k + 1 = s + g + (k + 1) by omega, sum_range_add,
          show s + g - 1 + 1 = s + g by omega]
        refine congrArg _ (sum_congr rfl fun i hi => ?_)
        have := mem_range.1 hi
        rw [I.wordX_eq i (by omega), I.wordY_eq i (by omega)]
      rw [h, show heightB E (s + g - 1) = 1 from opening.2]
    have short' : ∀ g₂ j₂, 0 < o + g + 1 + g₂ → g₂ ≤ v.val → v.val < j₂ → j₂ ≤ m →
        τ + δ ≤ o + g + 1 + j₂ → heightB D (1 + j₂) = heightB D (1 + g₂ - 1) →
        (∀ k, g₂ ≤ k → k < j₂ → heightB D (1 + g₂ - 1) < heightB D (1 + k)) →
        o + g + 1 + g₂ ≤ δ ∧ j₂ - g₂ ≤ 2 * τ := by
      intro g₂ j₂ _ h2 h3 h4 h5 h6 h7
      rw [show 1 + g₂ - 1 = g₂ by omega] at h6 h7
      have base : heightB E (s + (g + 1 + g₂) - 1) = 1 + heightB D g₂ := by
        rw [show s + (g + 1 + g₂) - 1 = s + g + g₂ by omega, height g₂ (by omega)]
      have := short (g + 1 + g₂) (g + 1 + j₂) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by
          rw [base, show s + (g + 1 + j₂) = s + g + (1 + j₂) by omega,
            height (1 + j₂) (by omega), h6]) fun k hk1 hk2 => by
          rw [base, show s + k = s + g + (1 + (k - g - 1)) by omega, height _ (by omega)]
          have := h7 (k - g - 1) (by omega) (by omega)
          omega
      exact ⟨by omega, by omega⟩
    obtain ⟨a, aδ, aw, aM, aτ, E', hE', s', D', I', R', ν', ν'0, ν'low,
      R'low, at', -, row', item'⟩ :=
      ih m (by omega) D I.connected 1 Nat.one_pos c₀ c₁ (by omega) (o + g + 1) v
        (by omega) 0 (zero_mem _) (fun _ => rfl) short' M'' (by omega) at'' past''
    have main : ∀ (L : ℕ) (IL : ItemOf E' s' L D'), L = M''.val - a → L = M.val - (g + 1 + a) →
        (∀ y : Fin (m + 1), a ≤ y.val → y.val ≤ M''.val → postRow u X.inverse v 0 y
          = R' y + ν' * (uA (isConnectedSkew_rotate IL.connected) (M''.val - y.val)
            / chi IL.connected)) →
        postRow u X.inverse v 0 M'' = ν' / chi IL.connected →
        (∀ (y : Fin (m + 1)) (y' w'' : Fin (L + 1)), y.val = a + y'.val → w''.val = v.val - a →
          postRow u X.inverse v 0 y = postRow u (itemMask hE' IL).inverse w''
            (if o + g + 1 + a = 0 then 0 else 0) y') →
        ν' ∈ lettersBefore L → (∀ y, R' y ∈ lettersBefore L) →
        Border u τ δ o w.val η E s (postRow u (gapMask hE s0 cut₀ cut₁).inverse w η) M := by
      intro L IL hL hLM rowL atL itemL νL RL
      subst hLM
      refine ⟨g + 1 + a, by omega, by omega, by omega, fun _ => ?_, E', hE', s', D', IL,
        fun y => if h : y.val - (g + 1) < m + 1 then R' ⟨y.val - (g + 1), h⟩ else 0, ν', ν'0, νL,
        fun y => ?_, ?_, fun h => absurd h (by omega),
        fun y ay yM => ?_, fun y y' w'' hy hw'' => ?_⟩
      · have := aτ (by omega)
        omega
      · dsimp only
        split_ifs
        · exact RL _
        · exact zero_mem _
      · rw [down M M'' (by omega), atL]
      · have yl : y.val - (g + 1) < m + 1 := by omega
        dsimp only
        rw [dite_eq_left yl, down y ⟨y.val - (g + 1), yl⟩
          (by change y.val = g + 1 + (y.val - (g + 1)); omega),
          rowL _ (by change a ≤ y.val - (g + 1); omega)
            (by change y.val - (g + 1) ≤ M''.val; omega),
          show M''.val - (y.val - (g + 1)) = M.val - y.val by omega]
      · have y'l := y'.isLt
        have zl : y.val - (g + 1) < m + 1 := by omega
        rw [down y ⟨y.val - (g + 1), zl⟩ (by change y.val = g + 1 + (y.val - (g + 1)); omega),
          itemL ⟨y.val - (g + 1), zl⟩ y' w'' (by change y.val - (g + 1) = a + y'.val; omega)
            (by omega), ite_self, ite_eq_right (show o + (g + 1 + a) ≠ 0 by omega)]
    have L : M''.val - a = M.val - (g + 1 + a) := by omega
    exact main _ I' rfl L row' at' item' ν'low R'low

/-- **Two surviving borders opening at the start of the gaps** have the same turned inputs, by the
pole of the difference of the two opening inputs.

TODO-COPIED: from the pole argument of `rows_end_or_eq` (`Forces/BottomWord.lean`). -/
private theorem first_inputs_eq {A₁ A₂ : Diagram} (hA₁ : IsConnectedSkew A₁)
    (hA₂ : IsConnectedSkew A₂) {P : Diagram} (hP : IsConnectedSkew P)
    {s₁ s₂ n τ δ : ℕ} (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A₁ (s₁ - 1)) (cut₁₁ : IsCut A₁ (s₁ + n))
    (cut₂₀ : IsCut A₂ (s₂ - 1)) (cut₂₁ : IsCut A₂ (s₂ + n))
    (g₁ : s₁ + n < span A₁) (g₂ : s₂ + n < span A₂)
    (u : PowerSeries HField) (u0 : coeff 0 u = 1) (τ0 : 0 < τ) (Ps : span P = τ)
    (uP : ∀ k < τ, coeff k u = uA hP k) (hu : ∀ k < τ, coeff k u ∈ lettersBefore τ)
    (f : Fin (n + 1) → HField) (hf : f = fun l => postForce u τ l.val)
    (W₁ W₂ : WeakMask n) (hW₁ : W₁ = gapMask hA₁ s₁0 cut₁₀ cut₁₁)
    (hW₂ : W₂ = gapMask hA₂ s₂0 cut₂₀ cut₂₁)
    (B : Fin (n + 1) → HField) (low : B ⬝ᵥ f ∈ lettersBefore (τ + δ))
    {D₁ D₂ : Diagram} (I₁ : ItemOf A₁ s₁ K D₁) (I₂ : ItemOf A₂ s₂ K D₂) (K0 : 0 < K) (Kn : K ≤ n)
    (Mτ : τ + δ ≤ K) (χe : chi I₁.connected = chi I₂.connected)
    (ν₁ : HField) (ν₁0 : ν₁ ≠ 0) (ν₁low : ν₁ ∈ lettersBefore K)
    (R₁ R₂ : Fin (n + 1) → HField) (R₁low : ∀ y, R₁ y ∈ lettersBefore K)
    (R₂low : ∀ y, R₂ y ∈ lettersBefore K)
    (hB : B = fun y => (R₂ y + ν₁ * W₂.inverse 0 y) - (R₁ y + ν₁ * W₁.inverse 0 y)) :
    ∀ j, uA (isConnectedSkew_rotate I₂.connected) j
      = uA (isConnectedSkew_rotate I₁.connected) j := by
  classical
  set χ := chi I₁.connected with hχ
  have χ0 : χ ≠ 0 := chi_ne_zero _
  have row₁ : ∀ y : Fin (n + 1), W₁.inverse 0 y = if y.val ≤ K then
      uA (isConnectedSkew_rotate I₁.connected) (K - y.val) / chi I₁.connected else 0 :=
    fun y => hW₁ ▸ gap_row_zero hA₁ s₁0 cut₁₀ cut₁₁ g₁ I₁ Kn y
  have row₂ : ∀ y : Fin (n + 1), W₂.inverse 0 y = if y.val ≤ K then
      uA (isConnectedSkew_rotate I₂.connected) (K - y.val) / chi I₂.connected else 0 :=
    fun y => hW₂ ▸ gap_row_zero hA₂ s₂0 cut₂₀ cut₂₁ g₂ I₂ Kn y
  set ℓ : ℕ+ := ⟨K, K0⟩ with hℓ
  have hℓv : (ℓ : ℕ) = K := rfl
  have sp₁ : span D₁ = K := I₁.span_eq
  have sp₂ : span D₂ = K := I₂.span_eq
  have γlow : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = K →
      chi hD - hK K ∈ lettersBefore K := by
    intro D hD sp a ha
    rw [sub_eq_add_neg, dh_add, dh_neg, dh_chi hD (by omega), dh_hK, sp]
    by_cases e : (a : ℕ) = K
    · rw [ite_eq_left e, ite_eq_left e.symm, add_neg_cancel]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e), neg_zero, add_zero]
  have dlow : ∀ x ∈ lettersBefore K, dh ℓ x = 0 := fun x hx => hx ℓ (by omega)
  have schur : cellSchur D₁ = cellSchur D₂ :=
    cellSchur_eq_of_chi_eq I₁.connected I₂.connected (sp₁.trans sp₂.symm) χe
  set t₁ := uA (isConnectedSkew_rotate I₁.connected) with ht₁
  set t₂ := uA (isConnectedSkew_rotate I₂.connected) with ht₂
  set ε : ℕ → HField := fun j => t₂ j - t₁ j with hε
  have tlow : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = K → ∀ j,
      uA (isConnectedSkew_rotate hD) j ∈ lettersBefore K := by
    intro D hD sp j a ha
    exact dh_uA _ (by rw [span_rotate]; omega) j
  have εlow : ∀ j, ε j ∈ lettersBefore K := fun j =>
    sub_mem (tlow I₂.connected sp₂ j) (tlow I₁.connected sp₁ j)
  set R : Fin (n + 1) → HField := fun y => R₂ y - R₁ y with hR
  have Rlow : ∀ y, R y ∈ lettersBefore K := fun y => sub_mem (R₂low y) (R₁low y)
  set ψ₁ := (W₁.inverse *ᵥ f) 0 with hψ₁
  set ψ₂ := (W₂.inverse *ᵥ f) 0 with hψ₂
  have RF : R ⬝ᵥ f + ν₁ * (ψ₂ - ψ₁) = B ⬝ᵥ f := by
    have e : B = R + ν₁ • (W₂.inverse 0 - W₁.inverse 0) := by
      funext y
      simp only [hB, hR, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      ring
    rw [e, add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul]
    rfl
  by_contra ne
  have differ : ∃ j, ε j ≠ 0 := by
    obtain ⟨j, hj⟩ := not_forall.1 ne
    exact ⟨j, sub_ne_zero.2 hj⟩
  -- the turned inputs agree through `τ - 1`
  set c : Fin (n + 1) → HField := fun y =>
    χ * R y + ν₁ * (if y.val ≤ K then ε (K - y.val) else 0) with hc
  have cf : ∑ y, c y * postForce u τ y.val = χ * (B ⬝ᵥ f) := by
    have diff : ∀ y : Fin (n + 1), W₂.inverse 0 y - W₁.inverse 0 y
        = (if y.val ≤ K then ε (K - y.val) else 0) / χ := by
      intro y
      rw [row₁, row₂, ← χe, ← hχ]
      split_ifs
      · simp only [hε, ht₁, ht₂, sub_div]
      · rw [sub_self, zero_div]
    have e : ∑ y, c y * postForce u τ y.val = χ * (R ⬝ᵥ f + ν₁ * (ψ₂ - ψ₁)) := by
      have ψ : ψ₂ - ψ₁ = ∑ y, (W₂.inverse 0 y - W₁.inverse 0 y) * f y := by
        simp only [hψ₁, hψ₂, mulVec, dotProduct, sub_mul, sum_sub_distrib]
      rw [ψ, dotProduct, mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [diff]
      simp only [hc, hf]
      field_simp
    rw [e, RF]
  have χK : χ ∈ lettersBefore (K + 1) := by
    have : χ = (χ - hK K) + hK K := by ring
    rw [this]
    refine add_mem (lettersBefore_mono (by omega) (γlow I₁.connected sp₁)) fun a ha => ?_
    rw [dh_hK, ite_eq_right (by omega)]
  have clow : ∀ y, c y ∈ lettersBefore (K + 1) := fun y => by
    refine add_mem (mul_mem χK (lettersBefore_mono (by omega) (Rlow y)))
      (mul_mem (lettersBefore_mono (by omega) ν₁low) ?_)
    split_ifs
    · exact lettersBefore_mono (by omega) (εlow _)
    · exact zero_mem _
  have czero := force_separation_from τ0 (show τ ≤ K + 1 by omega) u u0
    (fun k hk => lettersBefore_mono (by omega) (hu k hk)) c clow
    (by rw [cf]; exact mul_mem χK (lettersBefore_mono (by omega) low))
  have εzero : ∀ j < τ, ε j = 0 := by
    intro j hj
    have jK : j ≤ K := by omega
    have z := czero ⟨K - j, by omega⟩ (by change K + 1 ≤ τ + (K - j); omega)
    simp only [hc] at z
    rw [ite_eq_left (show K - j ≤ K by omega), show K - (K - j) = j by omega] at z
    have d := congrArg (dh ℓ) z
    have dχ : dh ℓ χ = 1 := by
      rw [dh_chi I₁.connected (by omega), ite_eq_left (by omega)]
    rw [dh_add, dh_mul, dh_mul, dχ, dlow _ (Rlow _), dlow _ ν₁low, dlow _ (εlow j), dh_zero,
      one_mul, mul_zero, zero_mul, mul_zero, add_zero, add_zero, add_zero] at d
    rw [d, mul_zero, zero_add] at z
    exact (mul_eq_zero.1 z).resolve_left ν₁0
  set k := Nat.find differ with hk
  have kne : ε k ≠ 0 := Nat.find_spec differ
  have kbelow : ∀ i < k, ε i = 0 := fun i hi => not_not.1 (Nat.find_min differ hi)
  have τk : τ ≤ k := by
    by_contra c'
    exact kne (εzero k (by omega))
  have tvan : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = K → ∀ j, K ≤ j →
      uA (isConnectedSkew_rotate hD) j = 0 := fun hD sp j hj =>
    uA_of_le _ (by rw [span_rotate]; omega)
  have kK : k < K := by
    by_contra c'
    exact kne (by simp only [hε, ht₁, ht₂, tvan I₂.connected sp₂ k (by omega),
      tvan I₁.connected sp₁ k (by omega), sub_self])
  have pole := ((same_class hP I₁.connected I₂.connected (l := τ) (s := K) τ0 Ps sp₁ sp₂ K0 schur
    (k := k) (by omega) kK (fun i hi => (sub_eq_zero.1 (kbelow i hi)).symm)
    (fun e => kne (sub_eq_zero.2 e.symm))).2 τk).2
  -- the two opening inputs are `-ψ`
  have opening : ∀ {D : Diagram} (hD : IsConnectedSkew D) (sp : span D = K) (W : WeakMask n),
      (∀ y : Fin (n + 1), W.inverse 0 y = if y.val ≤ K then
        uA (isConnectedSkew_rotate hD) (K - y.val) / chi hD else 0) →
      itemInput hP hD τ K = -(W.inverse *ᵥ f) 0 := by
    intro D hD sp W e
    have force : ∀ y, coeff (τ + y) (hS * uS hP) = postForce u τ y := by
      intro y
      have e : uS hP = (PowerSeries.trunc τ u : PowerSeries HField) := by
        ext k
        rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, uS, PowerSeries.coeff_mk]
        split_ifs with c
        · exact (uP k c).symm
        · exact uA_of_le hP (by omega)
      rw [postForce_eq_coeff, e]
    have sum : coeff (τ + K) (hS * uS hP * uS (isConnectedSkew_rotate hD))
        = ∑ y ∈ range (K + 1), postForce u τ y * uA (isConnectedSkew_rotate hD) (K - y) := by
      rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Prod.swap_prod_mk]
      have tail : ∀ j, K ≤ j → uA (isConnectedSkew_rotate hD) j = 0 := tvan hD sp
      rw [show (τ + K).succ = (K + 1) + τ by omega, sum_range_add,
        sum_eq_zero (s := range τ) fun j _ => by
          rw [uS, uS, PowerSeries.coeff_mk, tail _ (by omega), mul_zero], add_zero,
        ← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [show τ + K - (K + 1 - 1 - j) = τ + j by omega, force,
        show K + 1 - 1 - j = K - j by omega]
      congr 1
      rw [uS, PowerSeries.coeff_mk]
    have ψ : (W.inverse *ᵥ f) 0 = (∑ y ∈ range (K + 1),
        postForce u τ y * uA (isConnectedSkew_rotate hD) (K - y)) / chi hD := by
      change ∑ y, W.inverse 0 y * f y = _
      have term : ∀ y : Fin (n + 1), W.inverse 0 y * f y
          = (fun y => (if y ≤ K then uA (isConnectedSkew_rotate hD) (K - y) else 0)
              * postForce u τ y / chi hD) y.val := by
        intro y
        rw [e]
        simp only [hf]
        split_ifs
        · ring
        · simp
      rw [sum_congr rfl fun y _ => term y, Fin.sum_univ_eq_sum_range
        (fun y => (if y ≤ K then uA (isConnectedSkew_rotate hD) (K - y) else 0)
          * postForce u τ y / chi hD), sum_div,
        ← sum_subset (range_mono (show K + 1 ≤ n + 1 by omega)) fun y _ hy => by
          rw [ite_eq_right (by rw [mem_range] at hy; omega), zero_mul, zero_div]]
      refine sum_congr rfl fun y hy => ?_
      have := mem_range.1 hy
      rw [ite_eq_left (by omega)]
      ring
    rw [itemInput, sum, ψ]
  have Δ : itemInput hP I₂.connected τ K - itemInput hP I₁.connected τ K = -(ψ₂ - ψ₁) := by
    rw [opening I₁.connected sp₁ W₁ row₁, opening I₂.connected sp₂ W₂ row₂]
    change -ψ₂ - -ψ₁ = _
    ring
  -- a pole against an affine expression
  obtain ⟨z, a, b, za, aa, ba, a0, e⟩ := pole
  have hℓ' : (⟨K, K0⟩ : ℕ+) = ℓ := rfl
  rw [hℓ'] at za aa ba e
  set x := itemInput hP I₂.connected τ K - itemInput hP I₁.connected τ K with hx
  have den : dh ℓ (hK ℓ + b) = 1 := by rw [dh_add, dh_hK_self, ba, add_zero]
  have d0 : hK ℓ + b ≠ 0 := fun c' => by
    rw [c', dh_zero] at den
    exact zero_ne_one den
  have first : dh ℓ x = -(a / (hK ℓ + b) ^ 2) := by
    rw [e, dh_add, za, zero_add, dh_quot ℓ d0, aa, den, zero_mul, zero_sub, mul_one, neg_div]
  have second : dh ℓ (dh ℓ x) ≠ 0 := by
    have d2 : dh ℓ ((hK ℓ + b) ^ 2) = 2 * (hK ℓ + b) := by
      rw [pow_two, dh_mul, den]
      ring
    rw [first, dh_neg, dh_quot ℓ (pow_ne_zero 2 d0), aa, d2, zero_mul, zero_sub, neg_div,
      neg_neg]
    exact div_ne_zero (mul_ne_zero a0 (mul_ne_zero two_ne_zero d0))
      (pow_ne_zero _ (pow_ne_zero _ d0))
  have affine : ν₁ * x = R ⬝ᵥ f - B ⬝ᵥ f := by
    rw [Δ]
    linear_combination -RF
  have df : ∀ y : Fin (n + 1), dh ℓ (dh ℓ (f y)) = 0 := by
    intro y
    have d1 : dh ℓ (f y) = ∑ i ∈ range τ, coeff i u * (if τ + y.val - i = K then 1 else 0) := by
      simp only [hf, postForce]
      rw [dh_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [dh_mul, hu i (mem_range.1 hi) ℓ (by omega), mul_zero, add_zero, dh_hK, hℓv, mul_comm]
    rw [d1, dh_sum]
    refine sum_eq_zero fun i hi => ?_
    have c1 : dh ℓ (if τ + y.val - i = K then (1 : HField) else 0) = 0 := by
      split_ifs
      · simpa using dh_algebraMap ℓ 1
      · exact dh_zero ℓ
    rw [dh_mul, hu i (mem_range.1 hi) ℓ (by omega), c1, zero_mul, mul_zero, add_zero]
  have dd := congrArg (fun q => dh ℓ (dh ℓ q)) affine
  have left : dh ℓ (dh ℓ (ν₁ * x)) = ν₁ * dh ℓ (dh ℓ x) := by
    rw [dh_mul, dlow _ ν₁low, zero_mul, zero_add, dh_mul, dlow _ ν₁low, zero_mul, zero_add]
  have right : dh ℓ (dh ℓ (R ⬝ᵥ f)) = 0 := by
    rw [dotProduct, dh_sum, dh_sum]
    refine sum_eq_zero fun y _ => ?_
    rw [dh_mul, dlow _ (Rlow y), zero_mul, zero_add, dh_mul, dlow _ (Rlow y), zero_mul,
      zero_add, df, mul_zero]
  rw [left, show dh ℓ (dh ℓ (R ⬝ᵥ f - B ⬝ᵥ f)) = 0 by
    rw [dh_sub, dh_sub, right, dlow _ (lettersBefore_mono (by omega) low), dh_zero, sub_zero]] at dd
  exact second ((mul_eq_zero.1 dd).resolve_left ν₁0)
/-- **The support assertion of `lem:stopped-suffix`**: the two post rows agree from column `δ`
on, that is `B = H₂ - H₁` is supported strictly before `δ`.  `B f` need only use the letters below
`τ + δ`.

TODO-COPIED: from the turned-input and half-span steps of
`rows_end_or_supp` (`Forces/Opened.lean`). -/
theorem stopped_rows_agree_cross {A₁ A₂ : Diagram} (hA₁ : IsConnectedSkew A₁)
    (hA₂ : IsConnectedSkew A₂) {s₁ s₂ n τ δ : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A₁ (s₁ - 1)) (cut₁₁ : IsCut A₁ (s₁ + n))
    (cut₂₀ : IsCut A₂ (s₂ - 1)) (cut₂₁ : IsCut A₂ (s₂ + n))
    (g₁ : s₁ + n < span A₁) (g₂ : s₂ + n < span A₂)
    (τ0 : 0 < τ) (before : IsCut A₁ (τ - 1)) (w : Fin (n + 1)) (δw : δ ≤ w.val) (wτ : w.val < τ)
    (η : HField) (hη : η ∈ lettersBefore (τ + δ))
    (low : ∑ y, (postRow (uS hA₁) (gapMask hA₂ s₂0 cut₂₀ cut₂₁).inverse w η y
        - postRow (uS hA₁) (gapMask hA₁ s₁0 cut₁₀ cut₁₁).inverse w η y)
          * postForce (uS hA₁) τ y.val ∈ lettersBefore (τ + δ))
    (al₁ : ShortItems A₁ s₁ n τ δ w.val) (al₂ : ShortItems A₂ s₂ n τ δ w.val) :
    ∀ l : Fin (n + 1), δ ≤ l.val →
      postRow (uS hA₁) (gapMask hA₁ s₁0 cut₁₀ cut₁₁).inverse w η l
        = postRow (uS hA₁) (gapMask hA₂ s₂0 cut₂₀ cut₂₁).inverse w η l := by
  classical
  have δτ : δ < τ := by omega
  set u := uS hA₁ with hu_def
  set W₁ := gapMask hA₁ s₁0 cut₁₀ cut₁₁ with hW₁
  set W₂ := gapMask hA₂ s₂0 cut₂₀ cut₂₁ with hW₂
  set f : Fin (n + 1) → HField := fun l => postForce u τ l.val with hf
  set H₁ : Fin (n + 1) → HField := fun y => postRow u W₁.inverse w η y with hH₁
  set H₂ : Fin (n + 1) → HField := fun y => postRow u W₂.inverse w η y with hH₂
  change ∀ l : Fin (n + 1), δ ≤ l.val → H₁ l = H₂ l
  set B : Fin (n + 1) → HField := fun y => H₂ y - H₁ y with hB
  change B ⬝ᵥ f ∈ lettersBefore (τ + δ) at low
  have u0 : coeff 0 u = 1 := by rw [hu_def, uS, PowerSeries.coeff_mk, uA_zero]
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA₁ before
  have Ps : span P = τ := by omega
  have uP : ∀ k < τ, coeff k u = uA hP k := fun k hk => by
    rw [hu_def, uS, PowerSeries.coeff_mk, hPu k (by omega)]
  have hu : ∀ k < τ, coeff k u ∈ lettersBefore τ := fun k hk a ha => by
    rw [uP k hk]
    exact dh_uA hP (by omega) k
  have inv := unit_inv_low u u0 hu
  -- the derivative at `h_{τ+s}` when both rows vanish from a column at most `h_{τ+s}`
  have deriv : ∀ (s : Fin (n + 1)), δ ≤ s.val → ∀ m, m ≤ τ + s.val →
      (∀ y : Fin (n + 1), m ≤ y.val → H₁ y = 0 ∧ H₂ y = 0) →
      ∑ l : Fin (n + 1), B l
        * (if s ≤ l then coeff (l.val - s.val) (PowerSeries.trunc τ u : PowerSeries HField)
          else 0) = 0 := by
    intro s hs m hm zero
    set ℓ : ℕ+ := ⟨τ + s.val, by omega⟩ with hℓ
    have hℓv : (ℓ : ℕ) = τ + s.val := rfl
    have still : ∀ (W : WeakMask n), (∀ y : Fin (n + 1), m ≤ y.val →
        postRow u W.inverse w η y = 0) → ∀ y, dh ℓ (postRow u W.inverse w η y) = 0 := by
      intro W e y
      rw [dh_etaRow W.isPaddedInverse u w η ℓ (fun k hk => inv k (by omega) ℓ (by omega))
        (hη ℓ (by omega)), neg_eq_zero]
      refine sum_eq_zero fun q _ => ?_
      rw [sum_eq_zero fun p _ => ?_, zero_mul]
      rw [toep_X_pow]
      split_ifs with c
      · rw [e p (by omega), zero_mul]
      · rw [mul_zero]
    have d : dh ℓ (∑ y, B y * postForce u τ y.val) = 0 := low ℓ (by omega)
    rw [dh_sum] at d
    refine Eq.trans (sum_congr rfl fun y _ => ?_) d
    have dB : dh ℓ (B y) = 0 := by
      simp only [hB, hH₁, hH₂]
      rw [sub_eq_add_neg, dh_add, dh_neg,
        still _ (fun y hy => (zero y hy).2), still _ (fun y hy => (zero y hy).1), neg_zero,
        add_zero]
    rw [dh_mul, dB, zero_mul, zero_add, dh_postForce u hu ℓ hℓv y s rfl]
    rfl
  have U0 : coeff 0 (PowerSeries.trunc τ u : PowerSeries HField) = 1 := by
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left τ0, u0]
  by_cases far : ∀ y : Fin (n + 1), τ + δ ≤ y.val → H₁ y = 0 ∧ H₂ y = 0
  · intro l hl
    refine (sub_eq_zero.1 (support_below_of_suffix (z := τ + δ) U0 B
      (fun y hy => by simp only [hB, (far y hy).1, (far y hy).2, sub_self])
      (fun s hs _ => deriv s hs (τ + δ) (by omega) far) l hl)).symm
  push Not at far
  obtain ⟨l₀, hl₀, ne₀⟩ := far
  obtain ⟨M, hM, max⟩ := (univ.filter fun y : Fin (n + 1) => τ + δ ≤ y.val ∧
      ¬(H₁ y = 0 ∧ H₂ y = 0)).exists_max_image (fun y => y.val)
    ⟨l₀, mem_filter.2 ⟨mem_univ _, hl₀, fun c => ne₀ c.1 c.2⟩⟩
  obtain ⟨-, Mτ, Mne⟩ := mem_filter.1 hM
  have Mn : M.val ≤ n := Nat.lt_succ_iff.1 M.isLt
  have beyond : ∀ y : Fin (n + 1), M.val < y.val → H₁ y = 0 ∧ H₂ y = 0 := fun y hy => by
    by_contra c
    have := max y (mem_filter.2 ⟨mem_univ _, by omega, c⟩)
    omega
  have supp : ∀ y : Fin (n + 1), δ ≤ y.val → M.val - τ + 1 ≤ y.val → B y = 0 := by
    intro y yδ yM
    refine support_below_of_suffix (z := M.val + 1) (δ := M.val - τ + 1) U0 B
      (fun y hy => by
        have := beyond y (by omega)
        simp only [hB, this.1, this.2, sub_self])
      (fun s hs _ => deriv s (by omega) (M.val + 1) (by omega) fun y hy => beyond y (by omega))
      y yM
  have equalM : H₁ M = H₂ M := (sub_eq_zero.1 (supp M (by omega) (by omega))).symm
  have M1 : H₁ M ≠ 0 := fun c => Mne ⟨c, equalM ▸ c⟩
  have M2 : H₂ M ≠ 0 := equalM ▸ M1
  have border := fun (E : Diagram) (hE : IsConnectedSkew E) (s : ℕ) (s0 : 0 < s)
      (cut₀ : IsCut E (s - 1)) (cut₁ : IsCut E (s + n))
      (g : s + n < span E) (al : ShortItems E s n τ δ w.val) =>
    exists_border u τ0 inv n E hE s s0 cut₀ cut₁ g 0 w (by omega) η hη
      (fun c => absurd c (lt_irrefl 0)) (fun g j g0 gw wj jn τj e above => by
        rw [Nat.zero_add] at g0 τj ⊢
        exact al g j g0 gw wj jn τj e above) M (by omega)
  obtain ⟨a₁, a₁δ, a₁w, a₁M, a₁τ, E₁, hE₁, t₁', D₁, I₁, R₁, ν₁, ν₁0, ν₁low, R₁low, at₁, amb₁,
    row₁, item₁⟩ := border A₁ hA₁ s₁ s₁0 cut₁₀ cut₁₁ g₁ al₁ M1 fun y hy => (beyond y hy).1
  obtain ⟨a₂, a₂δ, a₂w, a₂M, a₂τ, E₂, hE₂, t₂', D₂, I₂, R₂, ν₂, ν₂0, ν₂low, R₂low, at₂, amb₂,
    row₂, item₂⟩ := border A₂ hA₂ s₂ s₂0 cut₂₀ cut₂₁ g₂ al₂ M2 fun y hy => (beyond y hy).2
  rw [Nat.zero_add] at a₁δ a₂δ
  simp only [Nat.zero_add] at a₁τ a₂τ item₁ item₂
  have γlow : ∀ {D : Diagram} (hD : IsConnectedSkew D) {K : ℕ}, span D = K → 0 < K →
      chi hD - hK K ∈ lettersBefore K := by
    intro D hD K sp K0 b hb
    rw [sub_eq_add_neg, dh_add, dh_neg, dh_chi hD (by omega), dh_hK, sp]
    by_cases e : (b : ℕ) = K
    · rw [ite_eq_left e, ite_eq_left e.symm, add_neg_cancel]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e), neg_zero, add_zero]
  have borders : ν₁ / chi I₁.connected = ν₂ / chi I₂.connected := by
    rw [← at₁, ← at₂]
    exact equalM
  have same : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with h | h | h
    · exact absurd (widths_separate (K := M.val - a₁) (L := M.val - a₂) (by omega) (by omega)
        ν₁low ν₂low (γlow I₁.connected I₁.span_eq (by omega))
        (γlow I₂.connected I₂.span_eq (by omega)) (chi_ne_zero _) (chi_ne_zero _) borders) ν₂0
    · exact h
    · exact absurd (widths_separate (K := M.val - a₂) (L := M.val - a₁) (by omega) (by omega)
        ν₂low ν₁low (γlow I₂.connected I₂.span_eq (by omega))
        (γlow I₁.connected I₁.span_eq (by omega)) (chi_ne_zero _) (chi_ne_zero _)
        borders.symm) ν₁0
  subst same
  set K := M.val - a₁ with hKv
  have K0 : 0 < K := by omega
  set ℓ : ℕ+ := ⟨K, K0⟩ with hℓ
  have hℓv : (ℓ : ℕ) = K := rfl
  have sp₁ : span D₁ = K := I₁.span_eq
  have sp₂ : span D₂ = K := I₂.span_eq
  set χ := chi I₁.connected with hχ
  have χ0 : χ ≠ 0 := chi_ne_zero _
  have dlow : ∀ x ∈ lettersBefore K, dh ℓ x = 0 := fun x hx => hx ℓ (by omega)
  have eqs : χ = chi I₂.connected ∧ ν₁ = ν₂ := by
    have e : ν₁ / (hK ℓ + (χ - hK K)) - ν₂ / (hK ℓ + (chi I₂.connected - hK K)) = 0 := by
      rw [hℓv, add_sub_cancel, add_sub_cancel]
      exact sub_eq_zero.2 borders
    have := (borders_separate ℓ ν₁ ν₂ _ _ 0 (dlow _ ν₁low) (dlow _ ν₂low)
      (dlow _ (γlow I₁.connected sp₁ K0)) (dlow _ (γlow I₂.connected sp₂ K0)) (dh_zero ℓ) e).2
    rcases this with ⟨p, q⟩ | ⟨-, q, -⟩
    · exact ⟨sub_left_injective p, q⟩
    · exact absurd q ν₁0
  obtain ⟨χe, νe⟩ := eqs
  subst νe
  -- the turned inputs agree
  have turned : ∀ j, uA (isConnectedSkew_rotate I₂.connected) j
      = uA (isConnectedSkew_rotate I₁.connected) j := by
    by_cases a0 : a₁ = 0
    · -- both borders are those of the first items of the gaps
      obtain ⟨J₁⟩ := amb₁ a0
      obtain ⟨J₂⟩ := amb₂ (by omega)
      have KM : K = M.val := by omega
      have split : ∀ (W : WeakMask n) (H R : Fin (n + 1) → HField)
          (t : ℕ → HField) (ρ : HField),
          (∀ y, W.inverse 0 y = if y.val ≤ K then t (K - y.val) / ρ else 0) →
          (∀ y : Fin (n + 1), M.val < y.val → H y = 0) →
          (∀ y : Fin (n + 1), y.val ≤ M.val → H y = R y + ν₁ * (t (M.val - y.val) / ρ)) →
          ∀ y, H y = (if y.val ≤ M.val then R y else 0) + ν₁ * W.inverse 0 y := by
        intro W H R t ρ row past low y
        rw [row, KM]
        split_ifs with c
        · exact low y c
        · rw [mul_zero, add_zero]
          exact past y (by omega)
      have h₁ := split W₁ H₁ R₁ _ _
        (fun y => hW₁ ▸ gap_row_zero hA₁ s₁0 cut₁₀ cut₁₁ g₁ J₁ (by omega) y)
        (fun y hy => (beyond y hy).1) (fun y hy => row₁ y (by omega) hy)
      have h₂ := split W₂ H₂ R₂ _ _
        (fun y => hW₂ ▸ gap_row_zero hA₂ s₂0 cut₂₀ cut₂₁ g₂ J₂ (by omega) y)
        (fun y hy => (beyond y hy).2) (fun y hy => row₂ y (by omega) hy)
      have Rlow : ∀ (R : Fin (n + 1) → HField), (∀ y, R y ∈ lettersBefore K) →
          ∀ y : Fin (n + 1), (if y.val ≤ M.val then R y else 0) ∈ lettersBefore K := by
        intro R hR y
        split_ifs
        · exact hR y
        · exact zero_mem _
      refine first_inputs_eq hA₁ hA₂ hP s₁0 s₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ u u0 τ0 Ps uP hu f hf
        W₁ W₂ hW₁ hW₂ B low J₁ J₂ K0 (by omega) (by omega) χe ν₁ ν₁0 ν₁low
        _ _ (Rlow R₁ R₁low) (Rlow R₂ R₂low) ?_
      funext y
      rw [hB]
      dsimp only
      rw [h₁ y, h₂ y]
    · -- a later opening: the whole has width at most `2τ`
      have K2 := a₁τ (Nat.pos_of_ne_zero a0)
      have tlow : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = K → ∀ j,
          uA (isConnectedSkew_rotate hD) j ∈ lettersBefore K := by
        intro D hD sp j b hb
        exact dh_uA _ (by rw [span_rotate]; omega) j
      have near : ∀ j < τ, uA (isConnectedSkew_rotate I₁.connected) j
          = uA (isConnectedSkew_rotate I₂.connected) j := by
        intro j hj
        set y : Fin (n + 1) := ⟨M.val - j, by omega⟩ with hy
        have yv : y.val = M.val - j := rfl
        have far : H₁ y = H₂ y := (sub_eq_zero.1 (supp y (by omega) (by omega))).symm
        have a : H₁ y = R₁ y + ν₁ * (uA (isConnectedSkew_rotate I₁.connected) j / χ) := by
          have r := row₁ y (by omega) (by omega)
          rwa [show M.val - y.val = j by omega] at r
        have b : H₂ y = R₂ y + ν₁ * (uA (isConnectedSkew_rotate I₂.connected) j / χ) := by
          have r := row₂ y (by omega) (by omega)
          rwa [show M.val - y.val = j by omega, ← χe] at r
        set t₁ := uA (isConnectedSkew_rotate I₁.connected) j with ht₁
        set t₂ := uA (isConnectedSkew_rotate I₂.connected) j with ht₂
        have e : χ * (R₂ y - R₁ y) + ν₁ * (t₂ - t₁) = 0 := by
          rw [a, b] at far
          field_simp at far
          linear_combination -far
        have d := congrArg (dh ℓ) e
        have dχ : dh ℓ χ = 1 := by
          rw [dh_chi I₁.connected (by omega), ite_eq_left (by omega)]
        have dR : dh ℓ (R₂ y - R₁ y) = 0 := dlow _ (sub_mem (R₂low _) (R₁low _))
        have dt : dh ℓ (t₂ - t₁) = 0 :=
          dlow _ (sub_mem (tlow I₂.connected sp₂ j) (tlow I₁.connected sp₁ j))
        rw [dh_add, dh_mul, dh_mul, dχ, dR, dlow _ ν₁low, dt, dh_zero, one_mul, mul_zero,
          add_zero, zero_mul, mul_zero, add_zero, add_zero] at d
        rw [d, mul_zero, zero_add] at e
        exact (sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left ν₁0)).symm
      have sch : cellSchur D₁ = cellSchur D₂ :=
        cellSchur_eq_of_chi_eq I₁.connected I₂.connected (sp₁.trans sp₂.symm) χe
      by_contra c
      push Not at c
      have ex : ∃ j, uA (isConnectedSkew_rotate I₁.connected) j
          ≠ uA (isConnectedSkew_rotate I₂.connected) j :=
        let ⟨j, h⟩ := c
        ⟨j, h.symm⟩
      set t := Nat.find ex with ht
      have td : uA (isConnectedSkew_rotate I₁.connected) t
          ≠ uA (isConnectedSkew_rotate I₂.connected) t := Nat.find_spec ex
      have tbig : τ ≤ t := by
        by_contra q
        exact td (near t (by omega))
      have low' : ∀ i < t, uA (isConnectedSkew_rotate I₁.connected) i
          = uA (isConnectedSkew_rotate I₂.connected) i :=
        fun i hi => not_not.1 (Nat.find_min ex hi)
      have ne : ¬IsTranslate (rotate D₁) (rotate D₂) := by
        rintro ⟨v, hv⟩
        exact td (congrFun (CenterWitness.uA_translate (isConnectedSkew_rotate I₁.connected)
          (isConnectedSkew_rotate I₂.connected) v hv) t)
      have half := eq_half (isConnectedSkew_rotate I₁.connected)
        (isConnectedSkew_rotate I₂.connected)
        (by rw [cellSchur_rotate, cellSchur_rotate, sch]) ne (show 0 < t by omega) low' td
      rw [span_rotate, sp₁] at half
      omega
  have masks := itemMask_inverse_eq hE₁ hE₂ I₁ I₂ K0 turned
  intro l hl
  by_cases lM : M.val < l.val
  · rw [(beyond l lM).1, (beyond l lM).2]
  have a := item₁ l ⟨l.val - a₁, by omega⟩ ⟨w.val - a₁, by omega⟩
    (by change l.val = a₁ + (l.val - a₁); omega) rfl
  have b := item₂ l ⟨l.val - a₁, by omega⟩ ⟨w.val - a₁, by omega⟩
    (by change l.val = a₁ + (l.val - a₁); omega) rfl
  rw [← masks] at b
  exact a.trans b.symm

/-- The original same-word statement is the diagonal case of the cross-word core. -/
theorem stopped_rows_agree (hA : IsConnectedSkew A) {s₁ s₂ n τ δ : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n))
    (g₁ : s₁ + n < span A) (g₂ : s₂ + n < span A)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (w : Fin (n + 1)) (δw : δ ≤ w.val) (wτ : w.val < τ)
    (η : HField) (hη : η ∈ lettersBefore (τ + δ))
    (low : ∑ y, (postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η y
        - postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η y)
          * postForce (uS hA) τ y.val ∈ lettersBefore (τ + δ))
    (al₁ : ShortItems A s₁ n τ δ w.val) (al₂ : ShortItems A s₂ n τ δ w.val) :
    ∀ l : Fin (n + 1), δ ≤ l.val →
      postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η l
        = postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η l :=
  stopped_rows_agree_cross hA hA s₁0 s₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ τ0 before
    w δw wτ η hη low al₁ al₂


/-- **The rank step with the earlier rows kept.**  Let `Z` have minimal rank among the matrices with
the same visible entries and let `B = Z_w - η Z_0` be supported strictly before `δ`, where a visible
entry of a row `≥ δ` lies in a column `≥ δ`.  Then `B` lies in the span of the rows of `Z` before
`δ`.

TODO-COPIED: from `mem_span_of_visible_minimal` (`CoreA/WholeForce.lean`). -/
theorem mem_span_rows_of_visible_minimal {K : Type*} [Field K] {m : ℕ} [NeZero m]
    (Z : Matrix (Fin m) (Fin m) K) (V : Fin m → Fin m → Prop)
    (minimal : ∀ W : Matrix (Fin m) (Fin m) K, (∀ i j, V i j → W i j = Z i j) → Z.rank ≤ W.rank)
    (δ : ℕ) (vis : ∀ i j : Fin m, δ ≤ i.val → V i j → δ ≤ j.val) (w : Fin m) (η : K)
    (supp : ∀ j : Fin m, δ ≤ j.val → Z w j - η * Z 0 j = 0) :
    (fun j => Z w j - η * Z 0 j) ∈ Submodule.span K (Z '' {i | i.val < δ}) := by
  set B : Fin m → K := fun j => Z w j - η * Z 0 j with hB
  by_contra hne
  -- a column killed by the earlier rows with `B y = 1`
  obtain ⟨y, hy0, hy1⟩ : ∃ y : Fin m → K, (∀ i : Fin m, i.val < δ → Z i ⬝ᵥ y = 0)
      ∧ B ⬝ᵥ y = 1 := by
    obtain ⟨φ, hφB, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
    set y : Fin m → K := fun j => φ (Pi.single j 1) with hy
    have rep : ∀ v : Fin m → K, φ v = v ⬝ᵥ y := by
      intro v
      conv_lhs => rw [pi_eq_sum_univ' v]
      rw [map_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    have h0 : ∀ i : Fin m, i.val < δ → φ (Z i) = 0 := by
      intro i hi
      have : φ (Z i) ∈ Submodule.map φ (Submodule.span K (Z '' {i | i.val < δ})) :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, hi, rfl⟩)
      rwa [hφ, Submodule.mem_bot] at this
    refine ⟨(φ B)⁻¹ • y, fun i hi => ?_, ?_⟩
    · rw [dotProduct_smul, ← rep, h0 i hi, smul_zero]
    · rw [dotProduct_smul, ← rep, smul_eq_mul, inv_mul_cancel₀ hφB]
  set P : Matrix (Fin m) (Fin m) K := 1 - vecMulVec y B with hP
  set W := Z * P with hW
  have Wij : ∀ i j, W i j = Z i j - (Z i ⬝ᵥ y) * B j := by
    intro i j
    rw [hW, hP, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, mul_vecMulVec,
      vecMulVec_apply]
    rfl
  have agree : ∀ i j, V i j → W i j = Z i j := by
    intro i j hv
    rw [Wij]
    by_cases hi : i.val < δ
    · rw [hy0 i hi, zero_mul, sub_zero]
    · rw [show B j = 0 from supp j (vis i j (by omega) hv), mul_zero, sub_zero]
  have eB : B = Z w - η • Z 0 := rfl
  -- the rank drops
  have lt : W.rank < Z.rank := by
    have le : LinearMap.range W.mulVecLin ≤ LinearMap.range Z.mulVecLin := by
      rw [hW, mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le fun e => ?_)
    have By : ∀ v, B ⬝ᵥ (P *ᵥ v) = 0 := by
      intro v
      rw [hP, sub_mulVec, one_mulVec, dotProduct_sub, vecMulVec_mulVec]
      have : (MulOpposite.op (B ⬝ᵥ v) • y) = (B ⬝ᵥ v) • y := by
        funext j
        simp [mul_comm]
      rw [this, dotProduct_smul, hy1, smul_eq_mul, mul_one, sub_self]
    have Wrow : ∀ u ∈ LinearMap.range W.mulVecLin, u w - η * u 0 = 0 := by
      rintro u ⟨v, rfl⟩
      have h := By v
      have e2 : ∀ i, (W *ᵥ v) i = Z i ⬝ᵥ (P *ᵥ v) := by
        intro i
        rw [hW, ← mulVec_mulVec]
        rfl
      rw [mulVecLin_apply, e2, e2]
      rw [eB, sub_dotProduct, smul_dotProduct, smul_eq_mul] at h
      exact h
    have mem : Z *ᵥ y ∈ LinearMap.range W.mulVecLin := e ▸ ⟨y, rfl⟩
    have h := Wrow _ mem
    change Z w ⬝ᵥ y - η * (Z 0 ⬝ᵥ y) = 0 at h
    rw [eB, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hy1
    rw [hy1] at h
    exact one_ne_zero h
  exact absurd (minimal W agree) (not_le.2 lt)

private theorem toep_inv_low (u : PowerSeries HField) (u0 : coeff 0 u = 1) :
    (∀ i j : Fin (n + 1), i < j → toep n u⁻¹ i j = 0) ∧
      (∀ i : Fin (n + 1), toep n u⁻¹ i i = 1) := by
  refine ⟨fun i j h => by rw [toep, of_apply, ite_eq_right (not_le.2 h)], fun i => ?_⟩
  rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, _root_.inv_one]

/-- The difference of two post rows is the compensated row of `B_*`. -/
private theorem postRow_sub (u : PowerSeries HField) (u0 : coeff 0 u = 1)
    (L₁ L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (w : Fin (n + 1)) (η : HField) :
    (toep n u⁻¹ * (L₂ - L₁)) 0 = (L₂ - L₁) 0 ∧
      (fun j => (toep n u⁻¹ * (L₂ - L₁)) w j - η * (toep n u⁻¹ * (L₂ - L₁)) 0 j)
        = fun j => postRow u L₂ w η j - postRow u L₁ w η j := by
  obtain ⟨D0, D1⟩ := toep_inv_low (n := n) u u0
  have Z0 : (toep n u⁻¹ * (L₂ - L₁)) 0 = (L₂ - L₁) 0 := by
    funext j
    rw [mul_apply, sum_eq_single 0]
    · rw [D1, one_mul]
    · exact fun b _ hb => by rw [D0 0 b (Fin.pos_of_ne_zero hb), zero_mul]
    · exact fun c => absurd (mem_univ _) c
  refine ⟨Z0, funext fun j => ?_⟩
  have e : (toep n u⁻¹ : Matrix _ _ HField) * (L₂ - L₁)
      = toep n u⁻¹ * L₂ - toep n u⁻¹ * L₁ := Matrix.mul_sub _ _ _
  rw [Z0, e, Matrix.sub_apply]
  simp only [postRow, Matrix.sub_apply]
  ring

/-- **The row-span assertion of `lem:stopped-suffix`**: `B` lies in the span of the rows of `B_*`
before `δ`. -/
theorem rows_diff_mem_span (hA : IsConnectedSkew A) {s₁ s₂ n τ δ : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n)) 
    (g₁ : s₁ + n < span A) (g₂ : s₂ + n < span A)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (w : Fin (n + 1)) (δw : δ ≤ w.val) (wτ : w.val < τ)
    (η : HField) (hη : η ∈ lettersBefore (τ + δ))
    (low : ∑ y, (postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η y
        - postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η y)
          * postForce (uS hA) τ y.val ∈ lettersBefore (τ + δ))
    (al₁ : ShortItems A s₁ n τ δ w.val) (al₂ : ShortItems A s₂ n τ δ w.val) :
    (fun l => postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η l
        - postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η l)
      ∈ Submodule.span HField ((toep n (uS hA)⁻¹ * ((gapMask hA s₂0 cut₂₀ cut₂₁).inverse
        - (gapMask hA s₁0 cut₁₀ cut₁₁).inverse)) '' {i | i.val < δ}) := by
  have agree := stopped_rows_agree hA s₁0 s₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ τ0 before w δw wτ η
    hη low al₁ al₂
  set u := uS hA with hu_def
  set W₁ := gapMask hA s₁0 cut₁₀ cut₁₁
  set W₂ := gapMask hA s₂0 cut₂₀ cut₂₁
  have u0 : coeff 0 u = 1 := by rw [hu_def, uS, PowerSeries.coeff_mk, uA_zero]
  obtain ⟨D0, D1⟩ := toep_inv_low (n := n) u u0
  obtain ⟨-, B⟩ := postRow_sub u u0 W₁.inverse W₂.inverse w η
  rw [← B]
  refine mem_span_rows_of_visible_minimal _ (fun i j => i ≤ j)
    (fun W h => rank_le_of_visible W₁.isPaddedInverse W₂.isPaddedInverse W₁.card_eq D0
      (fun i => by rw [D1]; exact one_ne_zero) W h)
    δ (fun i j hi hij => le_trans hi hij) w η fun j hj => ?_
  rw [congrFun B j, agree j hj, sub_self]

/-- **The row equality of `lem:stopped-suffix`**: if `B f = 0` and the earlier positive rows of
`B_*` are multiples of row zero, the two post rows are equal.  When `λ = 0`, row zero vanishes by
first-item separation. -/
theorem rows_eq_of_multiples (hA : IsConnectedSkew A) {s₁ s₂ n τ δ : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n)) 
    (g₁ : s₁ + n < span A) (g₂ : s₂ + n < span A)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (w : Fin (n + 1)) (δw : δ ≤ w.val) (wτ : w.val < τ)
    (η : HField) (hη : η ∈ lettersBefore (τ + δ))
    (scalar : ∑ y, (postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η y
        - postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η y)
          * postForce (uS hA) τ y.val = 0)
    (rows : ∀ i : Fin (n + 1), i ≠ 0 → i.val < δ → ∃ c : HField,
      (toep n (uS hA)⁻¹ * ((gapMask hA s₂0 cut₂₀ cut₂₁).inverse
        - (gapMask hA s₁0 cut₁₀ cut₁₁).inverse)) i
        = c • (toep n (uS hA)⁻¹ * ((gapMask hA s₂0 cut₂₀ cut₂₁).inverse
          - (gapMask hA s₁0 cut₁₀ cut₁₁).inverse)) 0)
    (al₁ : ShortItems A s₁ n τ δ w.val) (al₂ : ShortItems A s₂ n τ δ w.val) :
    postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η
      = postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η := by
  have mem := rows_diff_mem_span hA s₁0 s₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ τ0 before w δw wτ η
    hη (by rw [scalar]; exact zero_mem _) al₁ al₂
  set u := uS hA with hu_def
  set W₁ := gapMask hA s₁0 cut₁₀ cut₁₁
  set W₂ := gapMask hA s₂0 cut₂₀ cut₂₁
  have u0 : coeff 0 u = 1 := by rw [hu_def, uS, PowerSeries.coeff_mk, uA_zero]
  obtain ⟨Z0, -⟩ := postRow_sub u u0 W₁.inverse W₂.inverse w η
  set Z := toep n u⁻¹ * (W₂.inverse - W₁.inverse) with hZ
  set B : Fin (n + 1) → HField :=
    fun l => postRow u W₂.inverse w η l - postRow u W₁.inverse w η l with hB
  have line : Submodule.span HField (Z '' {i | i.val < δ}) ≤ Submodule.span HField {Z 0} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    rcases eq_or_ne i 0 with rfl | i0
    · exact Submodule.mem_span_singleton_self _
    · obtain ⟨c, hc⟩ := rows i i0 hi
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (line mem)
  change c • Z 0 = B at hc
  have B0 : B = 0 := by
    by_cases lam : ((W₂.inverse - W₁.inverse) *ᵥ fun l => postForce u τ l.val) 0 = 0
    · obtain ⟨SU, PU, excess, supp, test, positive⟩ := prefix_of_word hA τ0 before
      have e := row_zero_of_psi τ0 excess u u0 supp test positive W₁ W₂ lam
      have : Z 0 = 0 := by
        rw [Z0]
        funext j
        rw [Matrix.sub_apply, e, sub_self, Pi.zero_apply]
      rw [← hc, this, smul_zero]
    · have e : B ⬝ᵥ (fun l : Fin (n + 1) => postForce u τ l.val) = 0 := scalar
      rw [← hc, smul_dotProduct, smul_eq_mul, Z0] at e
      rw [← hc, (mul_eq_zero.1 e).resolve_right lam, zero_smul]
  funext l
  exact (sub_eq_zero.1 (congrFun B0 l)).symm

/-- **The strict ending of `lem:stopped-suffix`**: at `λ ≠ 0` two equal post rows vanish from column
`m` on, whenever `η` uses only the letters below `m` and `m ≥ τ`.  Take `m = τ + δ`, or `m = τ`
for a compensation using only the letters below `τ`. -/
theorem rows_vanish_of_eq (hA : IsConnectedSkew A) {s₁ s₂ n τ m : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n))
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (τm : τ ≤ m) (w : Fin (n + 1)) (wτ : w.val < τ)
    (η : HField) (hη : η ∈ lettersBefore m)
    (lam : (((gapMask hA s₂0 cut₂₀ cut₂₁).inverse - (gapMask hA s₁0 cut₁₀ cut₁₁).inverse)
      *ᵥ fun l => postForce (uS hA) τ l.val) 0 ≠ 0)
    (equal : postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η
      = postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η) :
    ∀ l : Fin (n + 1), m ≤ l.val →
      postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η l = 0 := by
  set u := uS hA with hu_def
  set W₁ := gapMask hA s₁0 cut₁₀ cut₁₁
  set W₂ := gapMask hA s₂0 cut₂₀ cut₂₁
  set H := postRow u W₁.inverse w η with hH
  have u0 : coeff 0 u = 1 := by rw [hu_def, uS, PowerSeries.coeff_mk, uA_zero]
  have hu : ∀ k < τ, coeff k u ∈ lettersBefore τ := by
    obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA before
    intro k hk a ha
    rw [hu_def, uS, PowerSeries.coeff_mk, ← hPu k (by omega)]
    exact dh_uA hP (by omega) k
  have inv := unit_inv_low u u0 hu
  have row0 : (W₂.inverse - W₁.inverse) 0 ≠ 0 := fun c => lam (by
    change (W₂.inverse - W₁.inverse) 0 ⬝ᵥ _ = 0
    rw [c, zero_dotProduct])
  obtain ⟨y, hy⟩ := Function.ne_iff.1 row0
  intro l hl
  induction hk : n + 1 - l.val using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    subst hk
    have beyond : ∀ p : Fin (n + 1), l.val < p.val → H p = 0 := fun p hp => by
      have := p.isLt
      exact ih (n + 1 - p.val) (by omega) p (by omega) rfl
    set ℓ : ℕ+ := ⟨l.val, by omega⟩ with hℓ
    have hℓv : (ℓ : ℕ) = l.val := rfl
    have low : ∀ k ≤ w.val, dh ℓ (coeff k u⁻¹) = 0 :=
      fun k hk => inv k (by omega) ℓ (by omega)
    have collapse : ∀ W : WeakMask n,
        (∑ q, (∑ p, H p * toep n (PowerSeries.X ^ (ℓ : ℕ)) p q) * W.inverse q y)
          = H l * W.inverse 0 y := by
      intro W
      rw [sum_eq_single 0]
      · rw [sum_eq_single l]
        · rw [toep_X_pow, ite_eq_left (by rw [Fin.val_zero, Nat.zero_add, hℓv]), mul_one]
        · intro p _ pl
          rw [toep_X_pow, ite_eq_right (fun c => pl (Fin.ext (by
            rw [c, Fin.val_zero, Nat.zero_add, hℓv]))), mul_zero]
        · exact fun c => absurd (mem_univ _) c
      · intro q _ q0
        have : 0 < q.val := Fin.pos_of_ne_zero q0
        rw [sum_eq_zero fun p _ => ?_, zero_mul]
        rw [toep_X_pow]
        split_ifs with c
        · rw [beyond p (by omega), zero_mul]
        · rw [mul_zero]
      · exact fun c => absurd (mem_univ _) c
    have d₁ := dh_etaRow W₁.isPaddedInverse u w η ℓ low (hη ℓ (by omega)) y
    have d₂ := dh_etaRow W₂.isPaddedInverse u w η ℓ low (hη ℓ (by omega)) y
    rw [← equal] at d₂
    have e := d₂.symm.trans d₁
    rw [neg_inj, collapse W₁, collapse W₂] at e
    have : H l * (W₂.inverse - W₁.inverse) 0 y = 0 := by
      rw [Matrix.sub_apply, mul_sub, e, sub_self]
    exact (mul_eq_zero.1 this).resolve_right hy

end SkewExistenceAyb.Forces
