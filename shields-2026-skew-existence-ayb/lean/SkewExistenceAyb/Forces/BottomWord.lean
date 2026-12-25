/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.LongWhole
import SkewExistenceAyb.Forces.Bottom
import SkewExistenceAyb.Forces.TerminalHead

/-!
# The bottom equality of `lem:whole-force` for two gaps of a word

* `AlignedBefore`: the openings through `w` end before a given column.
* `rows_end_or_eq`: the support assertion of `lem:stopped-suffix` for two gap masks: the two
  post rows vanish from column `τ + δ` on, or they are equal.
* `bottom_row_eq`: the two post rows are equal (the bottom equation of `lem:whole-force`).

**Differs from the paper's route.**  The turned inputs are identified from the force equation for a
first item of any width, so the widths are not split at `2τ`; and when the two first items have the
same turned inputs, the rows agree without any condition on `ψ_0`.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.History SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

variable {A D D₁ D₂ : Diagram} {N s n : ℕ}

/-- **Leading alignment on a gap** starting at `s` at the row `w`: either a cut ends the whole
touching `w` before `s + b`, or no item opens after the gap's start through `w` and the proper
interior of the first item returns to its base height before `s + b`. -/
def AlignedBefore (A : Diagram) (s n b w : ℕ) : Prop :=
  (∃ k, w ≤ k ∧ k < b ∧ k ≤ n ∧ IsCut A (s + k)) ∨
    ((∀ k < w, ¬IsCut A (s + k)) ∧ ∃ k, w ≤ k ∧ k < b ∧ heightB A (s + k) = 2)

/-- The row `e_w^t M_{1/u} - η e_0^t`. -/
noncomputable def rowFactor (u : PowerSeries HField) (w : Fin (n + 1)) (η : HField)
    (x : Fin (n + 1)) : HField :=
  toep n u⁻¹ w x - if x = 0 then η else 0

private theorem rowFactor_above (u : PowerSeries HField) (w : Fin (n + 1)) (η : HField)
    {x : Fin (n + 1)} (hx : ¬x ≤ w) : rowFactor u w η x = 0 := by
  have x0 : x ≠ 0 := fun c => hx (c ▸ Fin.zero_le _)
  rw [rowFactor, ite_eq_right x0, sub_zero, toep, of_apply, ite_eq_right hx]

theorem postRow_eq_sum (u : PowerSeries HField)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (w : Fin (n + 1)) (η : HField)
    (y : Fin (n + 1)) : postRow u L w η y = ∑ x, rowFactor u w η x * L x y := by
  change (toep n u⁻¹ * L) w y - η * L 0 y = _
  simp only [rowFactor, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true]
  rfl

/-- The derivative of a compensated row with a low compensation. -/
theorem dh_etaRow {L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    {S P : Finset (Fin (n + 1))} (h : IsPaddedInverse (heatSquare n) S P L)
    (u : PowerSeries HField) (w : Fin (n + 1)) (η : HField) (ℓ : ℕ+)
    (hu : ∀ k ≤ w.val, dh ℓ (coeff k u⁻¹) = 0) (hη : dh ℓ η = 0) (y : Fin (n + 1)) :
    dh ℓ (postRow u L w η y)
      = -∑ q, (∑ p, postRow u L w η p * toep n (PowerSeries.X ^ (ℓ : ℕ)) p q) * L q y := by
  set E := toep n (PowerSeries.X ^ (ℓ : ℕ)) with hE
  have dL : ∀ x, dh ℓ (L x y) = -(L * E * L) x y := by
    intro x
    have e := congrFun (congrFun (dM_paddedInverse h ℓ) x) y
    rw [heatSquare_eq_toep, dM_toep_hS] at e
    simpa only [dM, map_apply, Matrix.neg_apply] using e
  have dr : ∀ x, dh ℓ (rowFactor u w η x) = 0 := by
    intro x
    have a : dh ℓ (toep n u⁻¹ w x) = 0 := by
      rw [toep, of_apply]
      split_ifs with c
      · exact hu _ (by omega)
      · exact dh_zero ℓ
    have b : dh ℓ (if x = 0 then η else 0) = 0 := by
      split_ifs
      · exact hη
      · exact dh_zero ℓ
    rw [rowFactor, sub_eq_add_neg, dh_add, dh_neg, a, b, neg_zero, add_zero]
  set r : Fin (n + 1) → HField := rowFactor u w η with hr
  have row : ∀ p, postRow u L w η p = (r ᵥ* L) p := fun p => postRow_eq_sum u L w η p
  have left : dh ℓ (postRow u L w η y) = -(r ᵥ* (L * E * L)) y := by
    rw [postRow_eq_sum, dh_sum]
    change _ = -∑ x, r x * (L * E * L) x y
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [dh_mul, dr, zero_mul, zero_add, dL, mul_neg]
  rw [left, ← vecMul_vecMul, ← vecMul_vecMul]
  simp only [row]
  rfl

private theorem low_of_padded {V : WeakMask n} {K : ℕ}
    (P : ∀ p ∈ V.P, p.val < K) (x y : Fin (n + 1)) :
    V.inverse x y ∈ lettersBefore K := by
  have hV := V.isPaddedInverse
  by_cases h : V.inverse x y = 0
  · rw [h]
    exact zero_mem _
  obtain ⟨xS, yP⟩ := hV.support _ _ h
  intro ℓ hℓ
  have dT : ∀ (p : Fin (n + 1)), p ∈ V.P → ∀ s, s ∈ V.S → dh ℓ (heatSquare n p s) = 0 := by
    intro p hp s _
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
  by_cases hs : s ∈ V.S
  swap
  · rw [show V.inverse s y = 0 from by_contra fun c => hs (hV.support _ _ c).1, mul_zero]
  rw [mul_apply, sum_eq_zero fun p _ => ?_, zero_mul]
  by_cases hp : p ∈ V.P
  · rw [show dM ℓ (heatSquare n) p s = dh ℓ (heatSquare n p s) from by
      simp only [dM, map_apply], dT p hp s hs, mul_zero]
  · rw [show V.inverse x p = 0 from by_contra fun c => hp (hV.support _ _ c).2, zero_mul]

/-- **Equal first items give equal rows.** -/
theorem rows_eq_of_equal_items (hA : IsConnectedSkew A) (hN : span A = N)
    {s₁ s₂ n K : ℕ} (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n)) (g₁ : s₁ + n < N) (g₂ : s₂ + n < N)
    (I₁ : ItemOf A s₁ K D₁) (I₂ : ItemOf A s₂ K D₂) (K0 : 0 < K) (Kn : K ≤ n)
    (same : ∀ j, uA (isConnectedSkew_rotate I₂.connected) j
      = uA (isConnectedSkew_rotate I₁.connected) j)
    (w : Fin (n + 1)) (η : HField) (wK : w.val ≤ K) :
    postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η
      = postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η := by
  have sp₁ : span D₁ = K := I₁.span_eq
  have sp₂ : span D₂ = K := I₂.span_eq
  have labels : ∀ k ≤ K, (k ∈ boundaryX D₁ ↔ k ∈ boundaryX D₂) ∧
      (k ∈ boundaryY D₁ ↔ k ∈ boundaryY D₂) := by
    intro k hk
    by_cases k0 : k = 0
    · subst k0
      have x : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = K → 0 ∉ boundaryX D := by
        intro D hD sp c
        have v := vA_test hD c (by omega)
        rw [vA, heat, sum_range_one, uA_zero, show hK 0 = 1 by simp [hK], mul_one] at v
        exact one_ne_zero v
      have y : ∀ {D : Diagram} (hD : IsConnectedSkew D), 0 ∈ boundaryY D := by
        intro D hD
        rw [← uA_ne_zero_iff hD, uA_zero]
        exact one_ne_zero
      exact ⟨iff_of_false (x I₁.connected sp₁) (x I₂.connected sp₂),
        iff_of_true (y I₁.connected) (y I₂.connected)⟩
    have h := boundary_eq_of_inputs (N := K) (w := K - 1) I₁.connected I₂.connected sp₁ sp₂
      (by omega) (fun j _ => (same j).symm) (k := K - k) (by omega)
    rwa [show K - (K - k) = k by omega] at h
  have mem : ∀ {s : ℕ} {D : Diagram} (I : ItemOf A s K D),
      (∀ k : Fin (K + 1), k ∈ (gapMask hA I.one_le I.cut_left I.cut_right).S
          ↔ k.val ∈ boundaryY D) ∧
        ∀ k : Fin (K + 1), k ∈ (gapMask hA I.one_le I.cut_left I.cut_right).P
          ↔ k.val ∈ boundaryX D := by
    intro s D I
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [I.mem_boundaryY (Nat.lt_succ_iff.1 k.isLt)]
      unfold gapMask
      exact mem_filter.trans (and_iff_right (mem_univ _))
    · rw [I.mem_boundaryX (Nat.lt_succ_iff.1 k.isLt)]
      unfold gapMask
      exact mem_filter.trans (and_iff_right (mem_univ _))
  have eS : (gapMask hA I₁.one_le I₁.cut_left I₁.cut_right).S
      = (gapMask hA I₂.one_le I₂.cut_left I₂.cut_right).S := by
    ext k
    rw [(mem I₁).1, (mem I₂).1]
    exact (labels _ (Nat.lt_succ_iff.1 k.isLt)).2
  have eP : (gapMask hA I₁.one_le I₁.cut_left I₁.cut_right).P
      = (gapMask hA I₂.one_le I₂.cut_left I₂.cut_right).P := by
    ext k
    rw [(mem I₁).2, (mem I₂).2]
    exact (labels _ (Nat.lt_succ_iff.1 k.isLt)).1
  have eV : (gapMask hA I₁.one_le I₁.cut_left I₁.cut_right).inverse
      = (gapMask hA I₂.one_le I₂.cut_left I₂.cut_right).inverse := by
    refine paddedInverse_unique (gapMask hA I₁.one_le I₁.cut_left I₁.cut_right).isPaddedInverse ?_
    rw [eS, eP]
    exact (gapMask hA I₂.one_le I₂.cut_left I₂.cut_right).isPaddedInverse
  have sK₁ : s₁ + K < N := by omega
  have sK₂ : s₂ + K < N := by omega
  have st₁ : (gapMask hA s₁0 cut₁₀ cut₁₁).IsStop ⟨K, by omega⟩ :=
    (gapMask_isStop_iff hA s₁0 cut₁₀ cut₁₁ _).2 I₁.cut_right
  have st₂ : (gapMask hA s₂0 cut₂₀ cut₂₁).IsStop ⟨K, by omega⟩ :=
    (gapMask_isStop_iff hA s₂0 cut₂₀ cut₂₁ _).2 I₂.cut_right
  have rows : ∀ x : Fin (n + 1), x.val ≤ K → ∀ y,
      (gapMask hA s₁0 cut₁₀ cut₁₁).inverse x y = (gapMask hA s₂0 cut₂₀ cut₂₁).inverse x y := by
    intro x xK y
    by_cases yK : y.val ≤ K
    · have a : (gapMask hA s₁0 cut₁₀ cut₁₁).inverse x y
          = (gapMask hA I₁.one_le I₁.cut_left I₁.cut_right).inverse
              ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
        rw [gapMask_inverse hA hN s₁0 cut₁₀ cut₁₁ g₁,
          gapMask_inverse hA hN I₁.one_le I₁.cut_left I₁.cut_right sK₁]
      have b : (gapMask hA s₂0 cut₂₀ cut₂₁).inverse x y
          = (gapMask hA I₂.one_le I₂.cut_left I₂.cut_right).inverse
              ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
        rw [gapMask_inverse hA hN s₂0 cut₂₀ cut₂₁ g₂,
          gapMask_inverse hA hN I₂.one_le I₂.cut_left I₂.cut_right sK₂]
      rw [a, b, eV]
    · have xf : x ≤ (⟨K, by omega⟩ : Fin (n + 1)) := Fin.le_def.2 xK
      have yf : (⟨K, by omega⟩ : Fin (n + 1)) < y := Fin.lt_def.2 (not_le.1 yK)
      rw [inverse_eq_zero_of_stop _ _ st₁ x y xf yf, inverse_eq_zero_of_stop _ _ st₂ x y xf yf]
  funext y
  rw [postRow_eq_sum, postRow_eq_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ≤ w
  · have : x.val ≤ w.val := Fin.le_def.1 hx
    rw [rows x (by omega)]
  · rw [rowFactor_above _ _ _ hx, zero_mul, zero_mul]

/-- **A nonzero row past column `τ + δ` comes from a long first item**: the whole touching `w`
ends at the last nonzero column `M`, and the row is its proper row plus a multiple of row zero. -/
theorem long_first_item (hA : IsConnectedSkew A) (hN : span A = N) {s n τ δ : ℕ}
    (s0 : 0 < s) (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n)) (g : s + n < N)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (w : Fin (n + 1)) (wτ : w.val < τ)
    (η : HField) (hη : η ∈ lettersBefore (τ + δ)) (M : Fin (n + 1)) (Mτ : τ + δ ≤ M.val)
    (al : AlignedBefore A s n (τ + δ) w.val)
    (atM : postRow (uS hA) (gapMask hA s0 cut₀ cut₁).inverse w η M ≠ 0)
    (past : ∀ y : Fin (n + 1), M.val < y.val →
      postRow (uS hA) (gapMask hA s0 cut₀ cut₁).inverse w η y = 0) :
      ∃ m, m = M.val ∧
      ∃ (D : Diagram) (I : ItemOf A s m D) (R : Fin (n + 1) → HField) (ν : HField),
        ν ≠ 0 ∧ ν = (∑ x : Fin (n + 1), rowFactor (uS hA) w η x * uA I.connected x.val) ∧
        ν ∈ lettersBefore m ∧ (∀ y, R y ∈ lettersBefore m) ∧
        (∀ y : Fin (n + 1), m ≤ y.val + 0 → R y = 0) ∧
        (∀ y : Fin (n + 1), (gapMask hA s0 cut₀ cut₁).inverse 0 y
          = if y.val ≤ m then
              uA (isConnectedSkew_rotate I.connected) (m - y.val) / chi I.connected else 0) ∧
        (∀ y, postRow (uS hA) (gapMask hA s0 cut₀ cut₁).inverse w η y
          = R y + ν * (gapMask hA s0 cut₀ cut₁).inverse 0 y) ∧
        postRow (uS hA) (gapMask hA s0 cut₀ cut₁).inverse w η M = ν / chi I.connected := by
  classical
  set u := uS hA with hu_def
  have u0 : coeff 0 u = 1 := by rw [hu_def, uS, PowerSeries.coeff_mk, uA_zero]
  have hu : ∀ k < τ, coeff k u ∈ lettersBefore τ := by
    obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA before
    intro k hk a ha
    rw [hu_def, uS, PowerSeries.coeff_mk, ← hPu k (by omega)]
    exact dh_uA hP (by omega) k
  have inv := unit_inv_low u u0 hu
  have row : ∀ (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (y : Fin (n + 1)),
      postRow u L w 0 y = (toep n u⁻¹ * L) w y := fun L y => by
    rw [postRow, zero_mul, sub_zero]
  set W := gapMask hA s0 cut₀ cut₁ with hW
  set K := W.stopFrom w with hK'
  have rowstop : ∀ y : Fin (n + 1), K < y → postRow u W.inverse w η y = 0 := fun y hy => by
    rw [← stopPostRow_eq]
    exact stopPostRow_eq_zero W u w η y hy
  have MK : M.val ≤ K.val := by
    by_contra c
    exact atM (rowstop M (show K.val < M.val by omega))
  have noend : ¬∃ k, w.val ≤ k ∧ k < τ + δ ∧ k ≤ n ∧ IsCut A (s + k) := by
    rintro ⟨k, wk, kτ, kn, cut⟩
    have := gapMask_stopFrom_lt hA s0 cut₀ cut₁ w ⟨k, by omega⟩ (Fin.le_def.2 wk)
      (b := τ + δ) kτ cut
    rw [← hW, ← hK'] at this
    omega
  obtain ⟨nocut, k, wk, kτ, height⟩ := al.resolve_left noend
  have first : W.stopFrom 0 = K := by
    have geW : w ≤ W.stopFrom 0 := by
      by_contra c
      have c' : (W.stopFrom 0).val < w.val := not_le.1 c
      exact nocut _ c' ((gapMask_isStop_iff hA s0 cut₀ cut₁ _).1 (W.stopFrom_spec 0).2)
    exact le_antisymm
      (min'_le _ _ (mem_filter.2 ⟨mem_univ _, Fin.zero_le _, (W.stopFrom_spec w).2⟩))
      (min'_le _ _ (mem_filter.2 ⟨mem_univ _, geW, (W.stopFrom_spec 0).2⟩))
  have K0 : 0 < K.val := by omega
  obtain ⟨D, I⟩ := first_item hA s0 cut₀ cut₁ K first K0
  have Kn : K.val ≤ n := Nat.lt_succ_iff.1 K.isLt
  have sK : s + K.val < N := by omega
  set χ := chi I.connected with hχ
  have χ0 : χ ≠ 0 := chi_ne_zero _
  have spD : span D = K.val := I.span_eq
  -- the column `K` and the row `0` on the window of the item
  have column : ∀ x : Fin (n + 1), x ≤ K → W.inverse x K = uA I.connected x.val / χ := by
    intro x hx
    have := item_column hA hN I (n := n) cut₁ g Kn ⟨x.val, by
      have : x.val ≤ K.val := Fin.le_def.1 hx
      omega⟩
    exact this
  have window : ∀ x y : Fin (K.val + 1),
      W.inverse ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
        = (gapMask hA (s := s) (n := K.val) I.one_le I.cut_left I.cut_right).inverse x y := by
    intro x y
    rw [hW, gapMask_inverse hA hN s0 cut₀ cut₁ g, gapMask_inverse hA hN I.one_le I.cut_left
      I.cut_right sK]
  have rowzero : ∀ y : Fin (n + 1), W.inverse 0 y
      = if y.val ≤ K.val then uA (isConnectedSkew_rotate I.connected) (K.val - y.val) / χ
        else 0 := by
    intro y
    split_ifs with c
    · have a := window 0 ⟨y.val, by omega⟩
      rw [item_row hA I] at a
      exact a
    · have z := stopPostRow_eq_zero W 1 0 0 y (show (W.stopFrom 0) < y by
        rw [first]
        exact Fin.lt_def.2 (by omega))
      rw [stopPostRow_eq, postRow, zero_mul, sub_zero] at z
      have one : toep n (1 : PowerSeries HField)⁻¹ = 1 := by
        have i1 : (1 : PowerSeries HField)⁻¹ = 1 := by
          rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp), one_mul]
        rw [i1]
        ext a b
        rw [toep, of_apply, one_apply, PowerSeries.coeff_one]
        by_cases e : a = b
        · subst e
          simp
        rw [ite_eq_right e]
        split_ifs with q r
        · exfalso
          have : b.val ≤ a.val := q
          exact e (Fin.ext (by omega))
        · rfl
        · rfl
      rwa [one, Matrix.one_mul] at z
  have corner : W.inverse 0 K = χ⁻¹ := by
    rw [rowzero, ite_eq_left le_rfl, Nat.sub_self, uA_zero, one_div]
  have zeroS : (0 : Fin (n + 1)) ∈ W.S := by
    have : W.inverse 0 K ≠ 0 := by rw [corner]; exact inv_ne_zero χ0
    exact (W.isPaddedInverse.support _ _ this).1
  obtain ⟨V, j, jv, Vstop, VS, VP, update⟩ :=
    first_whole_update W zeroS K first K0 χ0 corner
  have hV := V.isPaddedInverse
  have VPK : ∀ x ∈ V.P, x.val < K.val := fun x hx => ((VP x).1 hx).2
  have Vlow : ∀ x y, V.inverse x y ∈ lettersBefore K.val := low_of_padded VPK
  -- the proper interior ends the row of the proper mask
  have kK : k < K.val := by omega
  set kk : Fin (n + 1) := ⟨k, by omega⟩ with hkk
  have Vk : V.IsStop kk := by
    have e := gap_excess (n := n) (s := s) hA s0 cut₀ kk (by
      have := cut₁.1
      change s + k ≤ span A
      omega)
    change heightB A (s + k) - 1 = _ at e
    rw [height] at e
    have eS : V.S.filter (· ≤ kk) = (W.S.filter (· ≤ kk)).erase 0 := by
      ext x
      rw [mem_filter, mem_erase, mem_filter, VS]
      constructor
      · rintro ⟨⟨a, b, -⟩, c⟩
        exact ⟨b, a, c⟩
      · rintro ⟨b, a, c⟩
        have : x.val ≤ k := Fin.le_def.1 c
        exact ⟨⟨a, b, Fin.lt_def.2 (by omega)⟩, c⟩
    have eP : V.P.filter (· ≤ kk) = W.P.filter (· ≤ kk) := by
      ext x
      rw [mem_filter, mem_filter, VP]
      constructor
      · rintro ⟨⟨a, -⟩, c⟩
        exact ⟨a, c⟩
      · rintro ⟨a, c⟩
        have : x.val ≤ k := Fin.le_def.1 c
        exact ⟨⟨a, Fin.lt_def.2 (by omega)⟩, c⟩
    have zk : (0 : Fin (n + 1)) ∈ W.S.filter (· ≤ kk) := mem_filter.2 ⟨zeroS, Fin.zero_le _⟩
    change (V.S.filter (· ≤ kk)).card = (V.P.filter (· ≤ kk)).card
    rw [eS, eP, card_erase_of_mem zk]
    change (2 : ℤ) - 1 = ((W.S.filter (· ≤ kk)).card : ℤ) - (W.P.filter (· ≤ kk)).card at e
    omega
  set R : Fin (n + 1) → HField := fun y => postRow u V.inverse w η y with hR
  have Rend : ∀ y : Fin (n + 1), τ + δ ≤ y.val → R y = 0 := by
    intro y hy
    have st : V.stopFrom w ≤ kk :=
      min'_le _ _ (mem_filter.2 ⟨mem_univ _, Fin.le_def.2 wk, Vk⟩)
    have st' : (V.stopFrom w).val ≤ k := Fin.le_def.1 st
    simp only [hR]
    rw [← stopPostRow_eq]
    exact stopPostRow_eq_zero V u w η y (Fin.lt_def.2 (by omega))
  set ν := ∑ x : Fin (n + 1), rowFactor u w η x * uA I.connected x.val with hν
  have Mlow : ∀ x, rowFactor u w η x ∈ lettersBefore K.val := fun x => by
    refine sub_mem ?_ ?_
    · rw [toep, of_apply]
      split_ifs
      · exact lettersBefore_mono (by omega) (inv _ (by omega))
      · exact zero_mem _
    · split_ifs
      · exact lettersBefore_mono (by omega) hη
      · exact zero_mem _
  have wK : w.val ≤ K.val := by omega
  have expand : ∀ (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (y : Fin (n + 1)),
      postRow u L w η y = ∑ x, rowFactor u w η x * L x y := fun L y => postRow_eq_sum u L w η y
  have above : ∀ x : Fin (n + 1), ¬x ≤ w → rowFactor u w η x = 0 := fun x hx =>
    rowFactor_above u w η hx
  have atK : postRow u W.inverse w η K = ν / χ := by
    rw [expand, hν, sum_div]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ≤ w
    · rw [column x (le_trans hx (Fin.le_def.2 wK)), mul_div_assoc]
    · rw [above x hx, zero_mul, zero_mul, zero_div]
  have split : ∀ y, postRow u W.inverse w η y = R y + ν * W.inverse 0 y := by
    intro y
    by_cases hy : y ≤ K
    swap
    · have hy' : K < y := not_le.1 hy
      have h1 : R y = 0 := Rend y (by
        have : K.val < y.val := hy'
        omega)
      have h2 : W.inverse 0 y = 0 := by
        rw [rowzero, ite_eq_right (by
          have : K.val < y.val := hy'
          omega)]
      rw [rowstop y hy', h1, h2, mul_zero, add_zero]
    have νe : ν = postRow u W.inverse w η K * χ := by rw [atK, div_mul_cancel₀ _ χ0]
    have Ke : postRow u W.inverse w η K = ∑ x, rowFactor u w η x * W.inverse x K := expand _ _
    rw [νe, Ke, expand, hR]
    dsimp only
    rw [expand, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ≤ w
    · rw [update x (le_trans hx (Fin.le_def.2 wK)) y hy]
      ring
    · rw [above x hx]
      ring
  have Hne : postRow u W.inverse w η K ≠ 0 := by
    intro c
    apply atM
    have ν0 : ν = 0 := by
      rw [atK, div_eq_zero_iff] at c
      exact c.resolve_right χ0
    rw [split, ν0, zero_mul, add_zero]
    exact Rend M (by omega)
  have KM : K = M := by
    have : K.val ≤ M.val := by
      by_contra c
      exact Hne (past K (by omega))
    exact Fin.ext (by omega)
  have KMv : K.val = M.val := congrArg Fin.val KM
  have ν0 : ν ≠ 0 := fun c => Hne (by rw [atK, c, zero_div])
  have νlow : ν ∈ lettersBefore K.val := by
    refine sum_mem fun x _ => mul_mem (Mlow x) ?_
    intro a ha
    exact dh_uA I.connected (by omega) x.val
  have Rlow : ∀ y, R y ∈ lettersBefore K.val := fun y => by
    simp only [hR]
    rw [expand]
    exact sum_mem fun x _ => mul_mem (Mlow x) (Vlow x y)
  have RK : ∀ y : Fin (n + 1), K.val ≤ y.val + 0 → R y = 0 := by
    intro y hy
    have z : ∀ x, V.inverse x y = 0 := fun x => by_contra fun c => by
      have := VPK y (hV.support _ _ c).2
      omega
    simp only [hR]
    rw [expand]
    exact sum_eq_zero fun x _ => by rw [z, mul_zero]
  exact ⟨K.val, KMv, D, I, R, ν, ν0, rfl, νlow, Rlow, RK, rowzero, split, KM ▸ atK⟩

/-- **The support assertion of `lem:stopped-suffix`** for two gap masks of a word: the two post
rows vanish from column `τ + δ` on, or they are equal. -/
theorem rows_end_or_eq (hA : IsConnectedSkew A) (hN : span A = N) {s₁ s₂ n τ δ : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n)) (g₁ : s₁ + n < N) (g₂ : s₂ + n < N)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (w : Fin (n + 1)) (wτ : w.val < τ)
    (η : HField) (hη : η ∈ lettersBefore (τ + δ))
    (scalar : ∑ y, (postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η y
        - postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η y)
          * postForce (uS hA) τ y.val = 0)
    (al₁ : AlignedBefore A s₁ n (τ + δ) w.val) (al₂ : AlignedBefore A s₂ n (τ + δ) w.val) :
    (∀ l : Fin (n + 1), τ + δ ≤ l.val →
      postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η l = 0 ∧
        postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η l = 0) ∨
      postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η
        = postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η := by
  classical
  set u := uS hA with hu_def
  set W₁ := gapMask hA s₁0 cut₁₀ cut₁₁ with hW₁
  set W₂ := gapMask hA s₂0 cut₂₀ cut₂₁ with hW₂
  set f : Fin (n + 1) → HField := fun l => postForce u τ l.val with hf
  set H₁ : Fin (n + 1) → HField := fun y => postRow u W₁.inverse w η y with hH₁
  set H₂ : Fin (n + 1) → HField := fun y => postRow u W₂.inverse w η y with hH₂
  change (∀ l : Fin (n + 1), τ + δ ≤ l.val → H₁ l = 0 ∧ H₂ l = 0) ∨ H₁ = H₂
  refine or_iff_not_imp_left.2 fun far => ?_
  push Not at far
  obtain ⟨l, hl, ne⟩ := far
  -- the unit before the date
  have u0 : coeff 0 u = 1 := by rw [hu_def, uS, PowerSeries.coeff_mk, uA_zero]
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA before
  have Ps : span P = τ := by omega
  have uP : ∀ k < τ, coeff k u = uA hP k := fun k hk => by
    rw [hu_def, uS, PowerSeries.coeff_mk, hPu k (by omega)]
  have hu : ∀ k < τ, coeff k u ∈ lettersBefore τ := fun k hk a ha => by
    rw [uP k hk]
    exact dh_uA hP (by omega) k
  have inv := unit_inv_low u u0 hu
  -- the last nonzero column
  obtain ⟨M, hM, max⟩ := (univ.filter fun y : Fin (n + 1) => τ + δ ≤ y.val ∧
      ¬(H₁ y = 0 ∧ H₂ y = 0)).exists_max_image (fun y => y.val)
    ⟨l, mem_filter.2 ⟨mem_univ _, hl, fun c => ne c.1 c.2⟩⟩
  obtain ⟨-, Mτ, Mne⟩ := mem_filter.1 hM
  have beyond : ∀ y : Fin (n + 1), M.val < y.val → H₁ y = 0 ∧ H₂ y = 0 := fun y hy => by
    by_contra c
    have := max y (mem_filter.2 ⟨mem_univ _, by omega, c⟩)
    omega
  have low : ∀ (ℓ : ℕ+), τ ≤ (ℓ : ℕ) → ∀ k ≤ w.val, dh ℓ (coeff k u⁻¹) = 0 :=
    fun ℓ hℓ k hk => inv k (by omega) ℓ hℓ
  have still : ∀ (W : WeakMask n), (∀ y : Fin (n + 1), M.val < y.val →
      postRow u W.inverse w η y = 0) → ∀ (ℓ : ℕ+), M.val < (ℓ : ℕ) → τ + δ ≤ (ℓ : ℕ) → ∀ y,
      dh ℓ (postRow u W.inverse w η y) = 0 := by
    intro W e ℓ hℓ hτ y
    rw [dh_etaRow W.isPaddedInverse u w η ℓ (low ℓ (by omega)) (hη ℓ hτ), neg_eq_zero]
    refine sum_eq_zero fun q _ => ?_
    rw [sum_eq_zero fun p _ => ?_, zero_mul]
    rw [toep_X_pow]
    split_ifs with c
    · rw [e p (by omega), zero_mul]
    · rw [mul_zero]
  set B : Fin (n + 1) → HField := fun y => H₂ y - H₁ y with hB
  have Bf : B ⬝ᵥ f = 0 := scalar
  have supp : ∀ y : Fin (n + 1), M.val - τ + 1 ≤ y.val → B y = 0 := by
    have U0 : coeff 0 (PowerSeries.trunc τ u : PowerSeries HField) = 1 := by
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left τ0, u0]
    refine support_below_of_suffix (z := M.val + 1) U0 B
      (fun y hy => by
        have := beyond y (by omega)
        simp only [hB, this.1, this.2, sub_self]) fun s hs hsz => ?_
    set ℓ : ℕ+ := ⟨τ + s.val, by omega⟩ with hℓ
    have hℓv : (ℓ : ℕ) = τ + s.val := rfl
    have d := congrArg (dh ℓ) Bf
    rw [dotProduct, dh_sum, dh_zero] at d
    refine Eq.trans (sum_congr rfl fun y _ => ?_) d
    have dB : dh ℓ (B y) = 0 := by
      simp only [hB, hH₁, hH₂]
      rw [sub_eq_add_neg, dh_add, dh_neg,
        still W₂ (fun y hy => (beyond y hy).2) ℓ (by omega) (by omega),
        still W₁ (fun y hy => (beyond y hy).1) ℓ (by omega) (by omega), neg_zero, add_zero]
    rw [dh_mul, dB, zero_mul, zero_add, hf, dh_postForce u hu ℓ hℓv y s rfl]
    rfl
  have equalM : H₁ M = H₂ M := (sub_eq_zero.1 (supp M (by omega))).symm
  have M1 : H₁ M ≠ 0 := fun c => Mne ⟨c, equalM ▸ c⟩
  have M2 : H₂ M ≠ 0 := equalM ▸ M1
  have item := fun (s : ℕ) (s0 : 0 < s) (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n))
      (g : s + n < N) => long_first_item hA hN s0 cut₀ cut₁ g τ0 before w wτ η hη M Mτ
  obtain ⟨_, rfl, D₁, I₁, R₁, ν₁, ν₁0, -, ν₁low, R₁low, -, row₁, split₁, at₁⟩ :=
    item s₁ s₁0 cut₁₀ cut₁₁ g₁ al₁ M1 fun y hy => (beyond y hy).1
  obtain ⟨_, e₂, D₂, I₂, R₂, ν₂, ν₂0, -, ν₂low, R₂low, -, row₂, split₂, at₂⟩ :=
    item s₂ s₂0 cut₂₀ cut₂₁ g₂ al₂ M2 fun y hy => (beyond y hy).2
  subst e₂
  rw [← hu_def] at split₁ at₁ split₂ at₂
  rw [← hW₁] at row₁ split₁ at₁
  rw [← hW₂] at row₂ split₂ at₂
  set K := M.val with hKM
  have K0 : 0 < K := by omega
  have Kn : K ≤ n := Nat.lt_succ_iff.1 M.isLt
  set ℓ : ℕ+ := ⟨K, K0⟩ with hℓ
  have hℓv : (ℓ : ℕ) = K := rfl
  have sp₁ : span D₁ = K := I₁.span_eq
  have sp₂ : span D₂ = K := I₂.span_eq
  -- equal monics and numerators
  set χ := chi I₁.connected with hχ
  have χ0 : χ ≠ 0 := chi_ne_zero _
  have γlow : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = K →
      chi hD - hK K ∈ lettersBefore K := by
    intro D hD sp a ha
    rw [sub_eq_add_neg, dh_add, dh_neg, dh_chi hD (by omega), dh_hK, sp]
    by_cases e : (a : ℕ) = K
    · rw [ite_eq_left e, ite_eq_left e.symm, add_neg_cancel]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e), neg_zero, add_zero]
  have dlow : ∀ x ∈ lettersBefore K, dh ℓ x = 0 := fun x hx => hx ℓ (by omega)
  have same : χ = chi I₂.connected ∧ ν₁ = ν₂ := by
    have e : ν₁ / (hK ℓ + (χ - hK K)) - ν₂ / (hK ℓ + (chi I₂.connected - hK K)) = 0 := by
      rw [hℓv, add_sub_cancel, add_sub_cancel, ← at₁, ← at₂]
      exact sub_eq_zero.2 equalM
    have := (borders_separate ℓ ν₁ ν₂ _ _ 0 (dlow _ ν₁low) (dlow _ ν₂low)
      (dlow _ (γlow I₁.connected sp₁)) (dlow _ (γlow I₂.connected sp₂)) (dh_zero ℓ) e).2
    rcases this with ⟨a, b⟩ | ⟨-, b, -⟩
    · exact ⟨sub_left_injective a, b⟩
    · exact absurd b ν₁0
  obtain ⟨χe, νe⟩ := same
  subst νe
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
  have RF : R ⬝ᵥ f + ν₁ * (ψ₂ - ψ₁) = 0 := by
    have e : B = R + ν₁ • (W₂.inverse 0 - W₁.inverse 0) := by
      funext y
      simp only [hB, hH₁, hH₂, hR, split₁, split₂, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      ring
    rw [e, add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul] at Bf
    exact Bf
  by_cases differ : ∃ j, ε j ≠ 0
  swap
  · push Not at differ
    exact rows_eq_of_equal_items hA hN s₁0 s₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ I₁ I₂ K0 Kn
      (fun j => (sub_eq_zero.1 (differ j))) w η (show w.val ≤ K by omega)
  exfalso
  -- the turned inputs agree through `τ - 1`
  set c : Fin (n + 1) → HField := fun y =>
    χ * R y + ν₁ * (if y.val ≤ K then ε (K - y.val) else 0) with hc
  have cf : ∑ y, c y * postForce u τ y.val = 0 := by
    have diff : ∀ y : Fin (n + 1), W₂.inverse 0 y - W₁.inverse 0 y
        = (if y.val ≤ K then ε (K - y.val) else 0) / χ := by
      intro y
      rw [row₁, row₂, ← χe]
      split_ifs
      · simp only [hε, ht₁, ht₂, sub_div]
        rfl
      · rw [sub_self, zero_div]
    have e : ∑ y, c y * postForce u τ y.val = χ * (R ⬝ᵥ f + ν₁ * (ψ₂ - ψ₁)) := by
      have ψ : ψ₂ - ψ₁ = ∑ y, (W₂.inverse 0 y - W₁.inverse 0 y) * f y := by
        simp only [hψ₁, hψ₂, mulVec, dotProduct, sub_mul, sum_sub_distrib]
      rw [ψ, dotProduct, mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [diff]
      simp only [hc, hf]
      field_simp
    rw [e, RF, mul_zero]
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
    (fun k hk => lettersBefore_mono (by omega) (hu k hk)) c clow (by rw [cf]; exact zero_mem _)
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
  have affine : ν₁ * x = R ⬝ᵥ f := by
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
  rw [left, right] at dd
  exact second ((mul_eq_zero.1 dd).resolve_left ν₁0)

/-- **The bottom equality of `lem:whole-force`**: the post rows of the two gaps of date `z` agree,
given the scalar equation, the earlier rows, first-item separation and the alignment of the
openings through `w` before column `z + δ`. -/
theorem bottom_row_eq (hA : IsConnectedSkew A) (hN : span A = N) {s₁ s₂ n z δ : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n)) (g₁ : s₁ + n < N) (g₂ : s₂ + n < N)
    (z0 : 0 < z) (before : IsCut A (z - 1)) (δz : δ < z) (w : Fin (n + 1)) (wz : w.val < z)
    (η : HField) (hη : η ∈ lettersBefore (z + δ))
    (al₁ : AlignedBefore A s₁ n (z + δ) w.val) (al₂ : AlignedBefore A s₂ n (z + δ) w.val)
    (scalar : ∑ y, (postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η y
        - postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η y)
          * postForce (uS hA) z y.val = 0)
    (rows : ∀ i : Fin (n + 1), i ≠ 0 → i.val < δ →
      (toep n (uS hA)⁻¹ * ((gapMask hA s₂0 cut₂₀ cut₂₁).inverse
        - (gapMask hA s₁0 cut₁₀ cut₁₁).inverse)) i = 0)
    (zeroth : (((gapMask hA s₂0 cut₂₀ cut₂₁).inverse - (gapMask hA s₁0 cut₁₀ cut₁₁).inverse)
          *ᵥ fun l => postForce (uS hA) z l.val) 0 = 0 →
      (gapMask hA s₁0 cut₁₀ cut₁₁).inverse 0 = (gapMask hA s₂0 cut₂₀ cut₂₁).inverse 0) :
    postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w η
      = postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w η := by
  rcases rows_end_or_eq hA hN s₁0 s₂0 cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ z0 before w wz η hη scalar
    al₁ al₂ with far | equal
  swap
  · exact equal
  set u := uS hA with hu_def
  set W₁ := gapMask hA s₁0 cut₁₀ cut₁₁ with hW₁
  set W₂ := gapMask hA s₂0 cut₂₀ cut₂₁ with hW₂
  set f : Fin (n + 1) → HField := fun l => postForce u z l.val with hf
  have u0 : coeff 0 u = 1 := by rw [hu_def, uS, PowerSeries.coeff_mk, uA_zero]
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA before
  have hu : ∀ k < z, coeff k u ∈ lettersBefore z := fun k hk a ha => by
    rw [hu_def, uS, PowerSeries.coeff_mk, ← hPu k (by omega)]
    exact dh_uA hP (by omega) k
  have D0 : ∀ i j : Fin (n + 1), i < j → toep n u⁻¹ i j = 0 := fun i j h => by
    rw [toep, of_apply, ite_eq_right (not_le.2 h)]
  have D1 : ∀ i : Fin (n + 1), toep n u⁻¹ i i ≠ 0 := fun i => by
    rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, _root_.inv_one]
    exact one_ne_zero
  have inv := unit_inv_low u u0 hu
  refine postRow_eq_of_data W₁.isPaddedInverse W₂.isPaddedInverse z0 u u0 hu w η
    (fun k hk => inv k (by omega)) hη δz (fun l hl => (far l (by omega)).1)
    (fun l hl => (far l (by omega)).2) scalar (fun t ht _ p q hp => ?_) (fun i j => i ≤ j)
    (fun W agree => rank_le_of_visible W₁.isPaddedInverse W₂.isPaddedInverse W₁.card_eq
      D0 D1 W agree)
    rows (fun i j hi hij => le_trans hi hij) ?_
  · rw [(far p (by omega)).1, zero_mul]
  · by_cases h0 : ((W₂.inverse - W₁.inverse) *ᵥ f) 0 = 0
    · refine Or.inr (funext fun j => ?_)
      have e := zeroth h0
      rw [mul_apply]
      refine sum_eq_zero fun x _ => ?_
      rcases eq_or_ne x 0 with rfl | hx
      · rw [Matrix.sub_apply, e, sub_self, mul_zero]
      · rw [D0 0 x (Fin.pos_of_ne_zero hx), zero_mul]
    · exact Or.inl h0

end SkewExistenceAyb.Forces
