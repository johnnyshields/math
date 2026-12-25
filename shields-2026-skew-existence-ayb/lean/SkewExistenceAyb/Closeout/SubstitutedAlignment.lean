/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Closeout.GaugedAlignment
import SkewExistenceAyb.Slab.Substitution

/-!
# Proper alignment in substituted coordinates

The last sentence of `lem:proper-alignment`.  A common substitution `z ↦ φ(z) = z θ(z)` on both
exponents of `X` carries `eq:short-conjugation` at an item `[a, a+l]` to the same identity with
the gauge `(φ/z)^a ν(φ)`, so the assertions hold in substituted coordinates for the transformed
gauges.
-/

namespace SkewExistenceAyb.Closeout

open Finset SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff X C)
open SkewExistenceAyb.Slab (subst)

variable {N a l e b c d : ℕ}

/-! ### Substitution and multiplication in one variable -/

section Ring

variable {K : Type*} [CommRing K] (θ f : PowerSeries K) (Y Y' : ℕ → ℕ → K)

/-- Multiplication of an array by a series in its second exponent. -/
noncomputable def mulY (u v : ℕ) : K := ∑ t ∈ range (v + 1), coeff t f * Y u (v - t)

/-- Multiplication of an array by a series in its first exponent. -/
noncomputable def mulX (u v : ℕ) : K := mulY f (fun i j => Y j i) v u

theorem hasSubst_phi : PowerSeries.HasSubst (X * θ) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)

theorem coeff_subst_phi (g : PowerSeries K) (v : ℕ) :
    coeff v (g.subst (X * θ)) = ∑ k ∈ range (v + 1), coeff k g * coeff v ((X * θ) ^ k) := by
  rw [PowerSeries.coeff_subst' (hasSubst_phi θ)]
  refine (finsum_eq_sum_of_support_subset _ fun k hk => ?_).trans
    (sum_congr rfl fun k _ => smul_eq_mul _ _)
  rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  by_contra h
  refine hk ?_
  have : coeff v ((X * θ) ^ k) = 0 := by
    rw [mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_right h]
  change coeff k g • coeff v ((X * θ) ^ k) = 0
  rw [this, smul_zero]

theorem subst_row (u v : ℕ) :
    subst θ Y u v = ∑ i ∈ range (u + 1),
      coeff u ((X * θ) ^ i) * coeff v ((PowerSeries.mk (Y i)).subst (X * θ)) := by
  unfold SkewExistenceAyb.Slab.subst
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_subst_phi, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_mk]
  ring

theorem subst_mulY (u v : ℕ) :
    subst θ (mulY f Y) u v = mulY (f.subst (X * θ)) (subst θ Y) u v := by
  have row : ∀ i, (PowerSeries.mk (mulY f Y i)) = f * PowerSeries.mk (Y i) := by
    intro i
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_congr rfl fun t _ => by rw [PowerSeries.coeff_mk]
  rw [subst_row]
  have expand : ∀ i, coeff v ((PowerSeries.mk (mulY f Y i)).subst (X * θ))
      = ∑ t ∈ range (v + 1), coeff t (f.subst (X * θ))
          * coeff (v - t) ((PowerSeries.mk (Y i)).subst (X * θ)) := by
    intro i
    rw [row, PowerSeries.subst_mul (hasSubst_phi θ), PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [expand, mulY, subst_row θ Y, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring

theorem subst_swap (u v : ℕ) : subst θ (fun i j => Y j i) u v = subst θ Y v u := by
  unfold SkewExistenceAyb.Slab.subst
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem subst_mulX (u v : ℕ) :
    subst θ (mulX f Y) u v = mulX (f.subst (X * θ)) (subst θ Y) u v := by
  have h1 : mulX f Y = fun i j => mulY f (fun i j => Y j i) j i := rfl
  have h2 : (fun i j => subst θ Y j i) = subst θ (fun i j => Y j i) := by
    funext i j
    rw [subst_swap]
  rw [h1, subst_swap, subst_mulY, mulX, h2]

theorem subst_sub (u v : ℕ) :
    subst θ (fun i j => Y i j - Y' i j) u v = subst θ Y u v - subst θ Y' u v := by
  unfold SkewExistenceAyb.Slab.subst
  simp only [sub_mul, sum_sub_distrib]

theorem subst_neg (u v : ℕ) : subst θ (fun i j => -Y i j) u v = -subst θ Y u v := by
  unfold SkewExistenceAyb.Slab.subst
  simp only [neg_mul, sum_neg_distrib]

theorem sum_shift (a n : ℕ) (g : PowerSeries K) (w : ℕ → K) :
    ∑ t ∈ range (n + 1), coeff t (X ^ a * g) * w (n - t)
      = if a ≤ n then ∑ s ∈ range (n - a + 1), coeff s g * w (n - a - s) else 0 := by
  simp only [PowerSeries.coeff_X_pow_mul', ite_mul, zero_mul]
  split_ifs with h
  · rw [show n + 1 = a + (n - a + 1) by omega, sum_range_add, sum_eq_zero, zero_add]
    · refine sum_congr rfl fun s _ => ?_
      rw [ite_eq_left (Nat.le_add_right a s), Nat.add_sub_cancel_left, Nat.sub_sub]
    · intro t ht
      rw [mem_range] at ht
      rw [ite_eq_right (by omega)]
  · refine sum_eq_zero fun t ht => ?_
    rw [mem_range] at ht
    rw [ite_eq_right (by omega)]

end Ring

/-! ### The substituted lists and gauges -/

variable {F G A : Diagram} {h : Coequal F G N} {θ : PowerSeries HField}

/-- `[X']_{ij} = X'_{i, N-j}` for `X'(u, v) = X(φ u, φ v)`. -/
noncomputable def substRx (θ : PowerSeries HField) (h : Coequal F G N) (i j : ℕ) : HField :=
  subst θ (ent h.xM) i (N - j)

/-- The transformed gauge `(φ/z)^a ν(φ)` at opening `a`. -/
noncomputable def substGauge (θ : PowerSeries HField) (a : ℕ) (ν : PowerSeries HField) :
    PowerSeries HField :=
  θ ^ a * ν.subst (X * θ)

theorem substRx_rot (i j : ℕ) : substRx θ h.rot i j = -substRx θ h i j := by
  unfold substRx
  rw [← subst_neg]
  congr 1
  funext p q
  exact h.ent_rot p q

/-- **`eq:short-conjugation` in substituted coordinates.** -/
theorem substituted_item (hθ : PowerSeries.constantCoeff θ = 1) (r : h.ReachLE e)
    {D D' : Diagram} (M : Matched (D := D) (D' := D') h a l) :
    Gauged.Item (substRx θ h) (substGauge θ a (M.left.nu h.left)) N a l e := by
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  have ha := M.left.one_le
  set ν := M.left.nu h.left with hν
  have nu0 : PowerSeries.constantCoeff ν = 1 := (constantCoeff_nu M.left h.left).1
  set Y : ℕ → ℕ → HField := ent h.xM with hY
  -- the reach: `X` vanishes below the antidiagonal `N - e`
  have low : ∀ p q, p + q < N - e → Y p q = 0 := by
    intro p q hpq
    have := r.entry (i := p) (j := N - q) (by omega) (Nat.sub_le _ _)
    rwa [show N - (N - q) = q by omega] at this
  have low' : ∀ p q, p + q < N - e → subst θ Y p q = 0 := fun p q hpq =>
    (SkewExistenceAyb.Slab.subst_vanishes_iff hθ (Y := Y) (a := p) (b := q)).2
      (fun i hi j hj => low i j (by omega)) p le_rfl q le_rfl
  have gauge0 : coeff 0 (substGauge θ a ν) = 1 := by
    have e1 : PowerSeries.constantCoeff (ν.subst (X * θ)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subst_phi]
      simp [nu0]
    rw [substGauge, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, hθ, e1,
      one_pow, one_mul]
  refine ⟨ha, hlN, gauge0, fun {j w} hj hjw => ?_⟩
  -- the difference of the two sides as an array
  set f : PowerSeries HField := X ^ a * ν with hf
  set Δ : ℕ → ℕ → HField := fun u v => mulY f Y u v - mulX f Y u v with hΔ
  have left : ∀ (g : PowerSeries HField) (Z : ℕ → ℕ → HField) (u v : ℕ),
      mulY (X ^ a * g) Z u v
        = if a ≤ v then ∑ s ∈ range (v - a + 1), coeff s g * Z u (v - a - s) else 0 :=
    fun g Z u v => sum_shift a v g (Z u)
  have right : ∀ (g : PowerSeries HField) (Z : ℕ → ℕ → HField) (u v : ℕ),
      mulX (X ^ a * g) Z u v
        = if a ≤ u then ∑ s ∈ range (u - a + 1), coeff s g * Z (u - a - s) v else 0 :=
    fun g Z u v => sum_shift a u g (fun k => Z k v)
  -- the raw identity on the box
  have box : ∀ u ≤ a + (j + w), ∀ v ≤ N - j - e, Δ u v = 0 := by
    intro u hu v hv
    simp only [hΔ, hf]
    rw [left ν Y u v, right ν Y u v, sub_eq_zero]
    by_cases hau : a ≤ u
    swap
    · rw [ite_eq_right hau]
      split_ifs with hav
      · refine sum_eq_zero fun s _ => ?_
        rw [low _ _ (by omega), mul_zero]
      · rfl
    rw [ite_eq_left hau]
    obtain ⟨α, rfl⟩ := Nat.exists_eq_add_of_le hau
    rw [show a + α - a = α by omega]
    by_cases hsmall : α + v < N - e
    · have z2 : ∑ s ∈ range (α + 1), coeff s ν * Y (α - s) v = 0 :=
        sum_eq_zero fun s _ => by rw [low _ _ (by omega), mul_zero]
      rw [z2]
      split_ifs with hav
      · exact sum_eq_zero fun s _ => by rw [low _ _ (by omega), mul_zero]
      · rfl
    have hav : a ≤ v := by omega
    rw [ite_eq_left hav]
    obtain ⟨j', hj'⟩ : ∃ j', j' = N - e - v := ⟨_, rfl⟩
    obtain ⟨w', hw'⟩ : ∃ w', w' = α - j' := ⟨_, rfl⟩
    have conj := M.kernel_conjugation r (j := j') (w := w') (by omega) (by omega)
    have conj' : ∑ s ∈ range (w' + 1), coeff s ν * Y (a + α) (v - a - s)
        = ∑ s ∈ range (w' + 1), coeff s ν * Y (α - s) v := by
      rw [← sub_eq_zero, ← sum_sub_distrib, ← conj]
      refine sum_congr rfl fun s hs => ?_
      rw [mem_range] at hs
      rw [← hν, mul_sub]
      unfold Coequal.rx
      rw [← hY, show a + j' + w' = a + α by omega,
        show N - (a + j' + e + s) = v - a - s by omega, show j' + w' - s = α - s by omega,
        show N - (j' + e) = v by omega]
    have e1 : ∑ s ∈ range (v - a + 1), coeff s ν * Y (a + α) (v - a - s)
        = ∑ s ∈ range (w' + 1), coeff s ν * Y (a + α) (v - a - s) := by
      refine (sum_subset (range_mono (by omega)) fun s hs hs' => ?_).symm
      rw [mem_range] at hs hs'
      rw [low _ _ (by omega), mul_zero]
    have e2 : ∑ s ∈ range (α + 1), coeff s ν * Y (α - s) v
        = ∑ s ∈ range (w' + 1), coeff s ν * Y (α - s) v := by
      refine (sum_subset (range_mono (by omega)) fun s hs hs' => ?_).symm
      rw [mem_range] at hs hs'
      rw [low _ _ (by omega), mul_zero]
    rw [e1, e2, conj']
  -- substitute
  have sub0 : subst θ Δ (a + (j + w)) (N - j - e) = 0 :=
    (SkewExistenceAyb.Slab.subst_vanishes_iff hθ (Y := Δ)).2 box _ le_rfl _ le_rfl
  have fsub : f.subst (X * θ) = X ^ a * substGauge θ a ν := by
    rw [hf, PowerSeries.subst_mul (hasSubst_phi θ), PowerSeries.subst_pow (hasSubst_phi θ),
      PowerSeries.subst_X (hasSubst_phi θ), mul_pow, mul_assoc, substGauge]
  rw [show subst θ Δ (a + (j + w)) (N - j - e)
      = subst θ (mulY f Y) (a + (j + w)) (N - j - e)
        - subst θ (mulX f Y) (a + (j + w)) (N - j - e) from subst_sub _ _ _ _ _,
    subst_mulY, subst_mulX, fsub, left, right, ite_eq_left (by omega : a ≤ N - j - e),
    ite_eq_left (by omega : a ≤ a + (j + w)), Nat.add_sub_cancel_left] at sub0
  set g := substGauge θ a ν with hg
  have e1 : ∑ s ∈ range (N - j - e - a + 1),
        coeff s g * subst θ Y (a + (j + w)) (N - j - e - a - s)
      = ∑ s ∈ range (w + 1), coeff s g * subst θ Y (a + (j + w)) (N - j - e - a - s) := by
    refine (sum_subset (range_mono (by omega)) fun s hs hs' => ?_).symm
    rw [mem_range] at hs hs'
    rw [low' _ _ (by omega), mul_zero]
  have e2 : ∑ s ∈ range (j + w + 1), coeff s g * subst θ Y (j + w - s) (N - j - e)
      = ∑ s ∈ range (w + 1), coeff s g * subst θ Y (j + w - s) (N - j - e) := by
    refine (sum_subset (range_mono (by omega)) fun s hs hs' => ?_).symm
    rw [mem_range] at hs hs'
    rw [low' _ _ (by omega), mul_zero]
  rw [e1, e2, ← sum_sub_distrib] at sub0
  rw [← sub0]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  unfold substRx
  rw [← hY, mul_sub, show a + j + w = a + (j + w) by omega,
    show N - (a + j + e + s) = N - j - e - a - s by omega,
    show N - (j + e) = N - j - e by omega]

/-- **`lem:proper-alignment` in substituted coordinates.**  With the leading list and the lists
read on `X' = X(φ u, φ v)`, a positive item `[a, a+l]` with `l > b + c` has `b ∣ a`,
`l ≡ c (mod b)`, `l ≥ 2 b + c`, and both transformed gauges are one through order `b - 1`. -/
theorem proper_alignment_substituted (hθ : PowerSeries.constantCoeff θ = 1) (r : h.ReachLE e)
    {B : ZMod d → HField} {g : ℕ → ZMod b → HField}
    (H : Gauged.LeadingCycle (substRx θ h) N e b c d B)
    (L : Gauged.FullLists (substRx θ h) N e b c g) {n : ℕ} {D : ℕ → ℕ}
    (Gr : Growth g e c d n D) (hN : (N : ZMod b) = c) (hA : ItemOf F a l A)
    (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (hl : b + c < l) :
    b ∣ a ∧ (l : ZMod b) = c ∧ 2 * b + c ≤ l ∧
      (∀ s, 0 < s → s < b → coeff s (substGauge θ a (hA.nu h.left)) = 0) ∧
      ∀ s, 0 < s → s < b → coeff s (substGauge θ (N - (a + l)) (hA.mu h.left)) = 0 := by
  have hed := H.lt_step
  have hdb : d ≤ b := Nat.le_of_dvd H.pos H.step_dvd
  obtain ⟨A', M, -⟩ := h.reach_match_item r hA hpos (by omega)
  have M' := substituted_item hθ (Coequal.reachLE_rot r) M.turn
  rw [show substRx θ h.rot = -substRx θ h from funext fun i => funext fun j => substRx_rot i j]
    at M'
  exact H.proper_alignment_growth L Gr hN (substituted_item hθ r M) M' hl

end SkewExistenceAyb.Closeout
