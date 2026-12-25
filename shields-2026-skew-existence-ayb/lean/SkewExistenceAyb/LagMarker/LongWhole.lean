/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.ShortWindow
import SkewExistenceAyb.Forces.BorderDescent
import SkewExistenceAyb.Forces.ItemColumn
import SkewExistenceAyb.Forces.Border
import SkewExistenceAyb.Coefficient.Opening
import SkewExistenceAyb.Boundary.PairedInput
import SkewExistenceAyb.Boundary.Letters

/-!
# The long first item of `lem:stopped-suffix`

The two compensated rows of a pair of gaps end before column `τ + w`, even when the first item of a
gap is long.  Otherwise the last nonzero column `M` of the rows is the common end of the two first
items.  Their borders give equal monics and numerators, the force equation makes the turned inputs
of the two items agree through `τ - 1`, and a first difference of the turned inputs at or past `τ`
is a simple pole of the difference of the two opening inputs in `h_M`, while the same equation makes
that difference affine in `h_M`.

**Differs from the paper's route.**  The turned inputs are identified from the force equation for a
first item of any width, so the widths are not split at `2τ`.
-/

namespace SkewExistenceAyb.LagMarker

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces SkewExistenceAyb.History
open PowerSeries (coeff)

variable {A D : Diagram} {N s n : ℕ}

/-! ## The first item of a gap -/

/-- A first whole of positive width is a positive item of the word. -/
theorem first_item (hA : IsConnectedSkew A) (s0 : 0 < s) (cut₀ : IsCut A (s - 1))
    (cut₁ : IsCut A (s + n)) (K : Fin (n + 1))
    (first : (gapMask hA s0 cut₀ cut₁).stopFrom 0 = K) (K0 : 0 < K.val) :
    ∃ D, ItemOf A s K.val D := by
  set W := gapMask hA s0 cut₀ cut₁ with hW
  have sA : s < span A := by have := cut₁.1; omega
  have cw := closedWord_wordX_wordY hA
  have stopK : IsCut A (s + K.val) :=
    (gapMask_isStop_iff hA s0 cut₀ cut₁ K).1 (first ▸ (W.stopFrom_spec 0).2)
  have least : ∀ k : Fin (n + 1), IsCut A (s + k.val) → K ≤ k := fun k c => by
    rw [← first]
    exact min'_le _ _ (mem_filter.2 ⟨mem_univ _, Fin.zero_le _,
      (gapMask_isStop_iff hA s0 cut₀ cut₁ k).2 c⟩)
  rcases exists_item_of_cut cw s0 sA cut₀.2 with h | ⟨b, hb, h⟩
  · have := least 0 (by rw [Fin.val_zero, Nat.add_zero]; exact ⟨sA, h.2.2⟩)
    have : K.val ≤ 0 := Fin.le_def.1 this
    omega
  have lt := h.lt
  have e : b = s + K.val := by
    have bK : b ≤ s + K.val := by
      by_contra c
      have := h.above (s + K.val) (by omega) (by omega)
      have r : wordHeight (wordX A) (wordY A) (s + K.val) = 1 := stopK.2
      omega
    have Kn : b - s < n + 1 := by
      have := K.isLt
      omega
    have := least ⟨b - s, Kn⟩ (by
      change IsCut A (s + (b - s))
      rw [show s + (b - s) = b by omega]
      exact ⟨hb, h.ret⟩)
    have : K.val ≤ b - s := Fin.le_def.1 this
    omega
  obtain ⟨D, hD⟩ := exists_itemOf hA h hb
  exact ⟨D, by rwa [show K.val = b - s by omega]⟩

/-- **Row zero of an item** is its turned input, read backwards, over its monic. -/
theorem item_row (hA : IsConnectedSkew A) {a l : ℕ} (I : ItemOf A a l D) (y : Fin (l + 1)) :
    (gapMask hA (s := a) (n := l) I.one_le I.cut_left I.cut_right).inverse 0 y
      = uA (isConnectedSkew_rotate I.connected) (l - y.val) / chi I.connected := by
  set W := gapMask hA (s := a) (n := l) I.one_le I.cut_left I.cut_right with hW
  have hL := W.isPaddedInverse
  set hD' := isConnectedSkew_rotate I.connected with hD''
  set χ := chi I.connected with hχ
  have χ0 : χ ≠ 0 := chi_ne_zero _
  have sp : span D = l := I.span_eq
  have spr : span (rotate D) = l := span_rotate.trans sp
  set v : Fin (l + 1) → HField := fun k => uA hD' (l - k.val) / χ with hv
  have mX : ∀ k : Fin (l + 1), k ∈ W.P ↔ k.val ∈ boundaryX D := by
    intro k
    have kl : k.val ≤ l := Nat.lt_succ_iff.1 k.isLt
    rw [I.mem_boundaryX kl]
    change k ∈ univ.filter (fun k : Fin (l + 1) => a + k.val ∈ boundaryX A) ↔ _
    rw [mem_filter]
    exact and_iff_right (mem_univ _)
  have mY : ∀ k : Fin (l + 1), k ∈ W.S ↔ k.val ∈ boundaryY D := by
    intro k
    have kl : k.val ≤ l := Nat.lt_succ_iff.1 k.isLt
    rw [I.mem_boundaryY kl]
    change k ∈ univ.filter (fun k : Fin (l + 1) => a + k.val ∈ boundaryY A) ↔ _
    rw [mem_filter]
    exact and_iff_right (mem_univ _)
  have zeroS : (0 : Fin (l + 1)) ∈ W.S := by
    rw [mY]
    obtain ⟨S⟩ := nonempty_seats I.connected
    exact S.mem_boundaryY.2 ⟨0, by rw [S.y_zero, Fin.val_zero]⟩
  -- `v` solves row zero against every input
  have solve : ∀ x ∈ W.S, (v ᵥ* heatSquare l) x = if x = 0 then 1 else 0 := by
    intro x hx
    have xl : x.val ≤ l := Nat.lt_succ_iff.1 x.isLt
    have sum : (v ᵥ* heatSquare l) x = vA hD' (l - x.val) / χ := by
      change ∑ k : Fin (l + 1), v k * heatSquare l k x = _
      have term : ∀ k : Fin (l + 1), v k * heatSquare l k x
          = (fun k => (if x.val ≤ k then uA hD' (l - k) * hK (k - x.val) else 0) / χ) k.val := by
        intro k
        rw [heatSquare_eq_toep, toep, of_apply, hS, PowerSeries.coeff_mk, hv]
        change uA hD' (l - k.val) / χ * (if x ≤ k then hK (k.val - x.val) else 0)
          = (if x.val ≤ k.val then uA hD' (l - k.val) * hK (k.val - x.val) else 0) / χ
        by_cases c : x ≤ k
        · have c' : x.val ≤ k.val := c
          rw [ite_eq_left c, ite_eq_left c']
          ring
        · have c' : ¬x.val ≤ k.val := c
          rw [ite_eq_right c, ite_eq_right c', mul_zero, zero_div]
      rw [sum_congr rfl fun k _ => term k, Fin.sum_univ_eq_sum_range
        (fun k => (if x.val ≤ k then uA hD' (l - k) * hK (k - x.val) else 0) / χ), ← sum_div]
      congr 1
      obtain ⟨m, hm⟩ : ∃ m, m = x.val := ⟨_, rfl⟩
      rw [← hm]
      have ml : m ≤ l := hm ▸ xl
      rw [vA, heat, show range (l + 1) = range (m + (l - m + 1)) by congr 1; omega, sum_range_add,
        sum_eq_zero fun k hk => ite_eq_right (by have := mem_range.1 hk; omega), zero_add,
        ← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [ite_eq_left (by omega), mul_comm, show l - (m + (l - m + 1 - 1 - j)) = j by omega,
        show m + (l - m + 1 - 1 - j) - m = l - m - j by omega]
    rw [sum]
    split_ifs with c
    · have top : vA hD' l = χ := by
        have e := vA_span hD'
        rw [spr] at e
        rw [e, hD'', chi_rotate]
      rw [c, Fin.val_zero, Nat.sub_zero, top, div_self χ0]
    · have x0 : x.val ≠ 0 := fun e => c (Fin.ext (by rw [Fin.val_zero, e]))
      have mem : l - x.val ∈ boundaryX (rotate D) := by
        rw [mem_boundaryX_rotate I.connected, sp]
        refine ⟨by omega, ?_⟩
        rw [show l - (l - x.val) = x.val by omega]
        exact (mY x).1 hx
      rw [vA_test hD' mem (by rw [spr]; omega), zero_div]
  have vP : ∀ k, k ∉ W.P → v k = 0 := by
    intro k hk
    have kl : k.val ≤ l := Nat.lt_succ_iff.1 k.isLt
    have nY : l - k.val ∉ boundaryY (rotate D) := fun c => by
      rw [mem_boundaryY_rotate I.connected, sp, show l - (l - k.val) = k.val by omega] at c
      exact hk ((mX k).2 c.2)
    rw [hv]
    change uA hD' (l - k.val) / χ = 0
    rw [(isInput_uA hD').support _ nY, zero_div]
  -- the difference is killed by every input, so vanishes
  set d : Fin (l + 1) → HField := fun k => W.inverse 0 k - v k with hd
  have dP : ∀ k, k ∉ W.P → d k = 0 := fun k hk => by
    have z : W.inverse 0 k = 0 := by_contra fun c => hk (hL.support _ _ c).2
    simp only [hd, z, vP k hk, sub_self]
  have dheat : ∀ x ∈ W.S, (d ᵥ* heatSquare l) x = 0 := by
    intro x hx
    have a : (W.inverse 0 ᵥ* heatSquare l) x = if x = 0 then 1 else 0 := by
      have e : (W.inverse * heatSquare l) 0 x = if (0 : Fin (l + 1)) = x then 1 else 0 :=
        hL.left 0 zeroS x hx
      rw [show (W.inverse 0 ᵥ* heatSquare l) x = (W.inverse * heatSquare l) 0 x from rfl, e]
      exact if_congr eq_comm rfl rfl
    have e : d = W.inverse 0 - v := rfl
    rw [e, sub_vecMul, Pi.sub_apply, a, solve x hx, sub_self]
  have zero : d y = 0 := by
    by_cases hy : y ∈ W.P
    swap
    · exact dP y hy
    have e : d y = (d ᵥ* (heatSquare l * W.inverse)) y := by
      change d y = ∑ k, d k * (heatSquare l * W.inverse) k y
      rw [sum_eq_single y]
      · rw [hL.right y hy y hy, ite_eq_left rfl, mul_one]
      · intro k _ ky
        by_cases hk : k ∈ W.P
        · rw [hL.right k hk y hy, ite_eq_right ky, mul_zero]
        · rw [dP k hk, zero_mul]
      · exact fun c => absurd (mem_univ _) c
    rw [e, ← vecMul_vecMul]
    change ∑ x, (d ᵥ* heatSquare l) x * W.inverse x y = 0
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ W.S
    · rw [dheat x hx, zero_mul]
    · rw [show W.inverse x y = 0 from by_contra fun c => hx (hL.support _ _ c).1, mul_zero]
  exact sub_eq_zero.1 zero

/-! ## Removing the first border -/

/-- **A first whole is its proper mask and a rank one term.**  On the columns of the whole the
weak inverse is that of the proper mask plus `χ L_{x K} L_{0 y}`, where `L_{0 K} = χ⁻¹`. -/
theorem first_whole_update (W : WeakMask n) (h0 : (0 : Fin (n + 1)) ∈ W.S) (K : Fin (n + 1))
    (first : W.stopFrom 0 = K) (K0 : 0 < K.val) {χ : HField} (χ0 : χ ≠ 0)
    (corner : W.inverse 0 K = χ⁻¹) :
    ∃ (V : WeakMask n) (j : Fin (n + 1)), j.val = K.val - 1 ∧ V.IsStop j ∧
      (∀ s, s ∈ V.S ↔ s ∈ W.S ∧ s ≠ 0 ∧ s < K) ∧ (∀ p, p ∈ V.P ↔ p ∈ W.P ∧ p < K) ∧
      ∀ x ≤ K, ∀ y ≤ K, W.inverse x y = V.inverse x y + χ * W.inverse x K * W.inverse 0 y := by
  obtain ⟨V, j, jv, Vstop, VS, VP, KP⟩ := properMask_exists W h0 K first K0
  refine ⟨V, j, jv, Vstop, VS, VP, fun x xK y yK => ?_⟩
  have stop : W.IsStop K := first ▸ (W.stopFrom_spec 0).2
  set C := W.cut K stop with hC
  have hL := C.isPaddedInverse
  have hV := V.isPaddedInverse
  have CS : ∀ s, s ∈ C.S ↔ s ∈ W.S ∧ s ≤ K := fun s => mem_filter
  have CP : ∀ p, p ∈ C.P ↔ p ∈ W.P ∧ p ≤ K := fun p => mem_filter
  have KC : K ∈ C.P := (CP K).2 ⟨KP, le_rfl⟩
  have eq : ∀ a ≤ K, ∀ b ≤ K, C.inverse a b = W.inverse a b :=
    fun a ha b hb => W.inverse_cut K stop a b ha hb
  have decomp : ∀ x y, y ∈ V.P → C.inverse x y
      = V.inverse x y - C.inverse x K * (heatSquare n *ᵥ fun s => V.inverse s y) K := by
    intro x y hy
    set col : Fin (n + 1) → HField := fun s => V.inverse s y with hcol
    set last : Fin (n + 1) → HField := fun s => C.inverse s K with hlast
    set r := (heatSquare n *ᵥ col) K with hr
    obtain ⟨yW, yK⟩ := (VP y).1 hy
    have yC : y ∈ C.P := (CP y).2 ⟨yW, yK.le⟩
    have zero' : (fun s => C.inverse s y) - (col - r • last) = 0 := by
      refine eq_zero_of_paddedInverse hL _ (fun s hs => ?_) (fun p hp => ?_)
      · have a : C.inverse s y = 0 := by_contra fun c => hs (hL.support _ _ c).1
        have b : C.inverse s K = 0 := by_contra fun c => hs (hL.support _ _ c).1
        have d : V.inverse s y = 0 := by
          by_contra c
          obtain ⟨sW, _, sK⟩ := (VS s).1 (hV.support _ _ c).1
          exact hs ((CS s).2 ⟨sW, sK.le⟩)
        rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, hcol, hlast]
        simp only [a, b, d, smul_zero, sub_zero]
      · have c1 : (heatSquare n *ᵥ fun s => C.inverse s y) p = if p = y then 1 else 0 :=
          hL.right p hp y yC
        have c2 : (heatSquare n *ᵥ last) p = if p = K then 1 else 0 := hL.right p hp K KC
        rw [mulVec_sub, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply,
          c1, c2, smul_eq_mul]
        obtain ⟨pW, pK⟩ := (CP p).1 hp
        rcases eq_or_lt_of_le pK with e | e
        · rw [ite_eq_right (by rw [e]; exact yK.ne'), ite_eq_left e, mul_one, e, ← hr,
            sub_self, sub_zero]
        · have pV : p ∈ V.P := (VP p).2 ⟨pW, e⟩
          have c3 : (heatSquare n *ᵥ col) p = if p = y then 1 else 0 := hV.right p pV y hy
          rw [c3, ite_eq_right e.ne, mul_zero, sub_zero, sub_self]
    have := congrFun zero' x
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero] at this
    rw [this, hcol, hlast, smul_eq_mul, mul_comm r]
  have V0 : ∀ y, V.inverse 0 y = 0 := fun y =>
    by_contra fun c => ((VS 0).1 (hV.support _ _ c).1).2.1 rfl
  by_cases hy : y ∈ V.P
  · have a := decomp x y hy
    have b := decomp 0 y hy
    rw [V0, zero_sub, eq 0 (Fin.zero_le _) y yK, eq 0 (Fin.zero_le _) K le_rfl, corner] at b
    have r : (heatSquare n *ᵥ fun s => V.inverse s y) K = -(χ * W.inverse 0 y) := by
      rw [b]
      field_simp
    rw [eq x xK y yK, eq x xK K le_rfl, r] at a
    rw [a]
    ring
  have Vz : V.inverse x y = 0 := by_contra fun c => hy (hV.support _ _ c).2
  rw [Vz, zero_add]
  by_cases yK' : y = K
  · rw [yK', corner]
    field_simp
  have z : ∀ a ≤ K, W.inverse a y = 0 := by
    intro a ha
    rw [← eq a ha y yK]
    by_contra c
    have yC := (CP y).1 (hL.support _ _ c).2
    exact hy ((VP y).2 ⟨yC.1, lt_of_le_of_ne yC.2 yK'⟩)
  rw [z x xK, z 0 (Fin.zero_le _), mul_zero]

/-! ## Alignment and the ends of the rows -/

/-- **Leading alignment on a gap** starting at `s`, at the row `w` and the date `τ`: either a cut
ends the whole touching `w` before `s + τ + w`, or no item opens after the gap's start through `w`
and the proper interior of the first item returns to its base height before `s + τ + w`. -/
def Aligned (A : Diagram) (s n τ w : ℕ) : Prop :=
  (∃ k, w ≤ k ∧ k < τ + w ∧ k ≤ n ∧ IsCut A (s + k)) ∨
    ((∀ k < w, ¬IsCut A (s + k)) ∧ ∃ k, w ≤ k ∧ k < τ + w ∧ heightB A (s + k) = 2)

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

/-- **The rows end before column `τ + w`**, the first items of the gaps being of any width.  The
force equation at `w` and the discrepancy at `0` are those of `lem:stopped-suffix`. -/
theorem gap_rows_end (hA : IsConnectedSkew A) (hN : span A = N) {s₁ s₂ n τ : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n)) (g₁ : s₁ + n < N) (g₂ : s₂ + n < N)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (w : Fin (n + 1)) (wτ : w.val < τ)
    (lead : ((gapMask hA s₂0 cut₂₀ cut₂₁).inverse *ᵥ fun l => postForce (uS hA) τ l.val) 0
      ≠ ((gapMask hA s₁0 cut₁₀ cut₁₁).inverse *ᵥ fun l => postForce (uS hA) τ l.val) 0)
    (scalar : (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA s₂0 cut₂₀ cut₂₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val)) w
        = (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA s₁0 cut₁₀ cut₁₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val)) w)
    (al₁ : Aligned A s₁ n τ w.val) (al₂ : Aligned A s₂ n τ w.val)
    (l : Fin (n + 1)) (hl : τ + w.val ≤ l.val) :
    postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w 0 l = 0 ∧
      postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w 0 l = 0 := by
  classical
  set u := uS hA with hu_def
  set W₁ := gapMask hA s₁0 cut₁₀ cut₁₁ with hW₁
  set W₂ := gapMask hA s₂0 cut₂₀ cut₂₁ with hW₂
  set f : Fin (n + 1) → HField := fun l => postForce u τ l.val with hf
  set H₁ : Fin (n + 1) → HField := fun y => postRow u W₁.inverse w 0 y with hH₁
  set H₂ : Fin (n + 1) → HField := fun y => postRow u W₂.inverse w 0 y with hH₂
  change H₁ l = 0 ∧ H₂ l = 0
  by_contra ne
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
  obtain ⟨M, hM, max⟩ := (univ.filter fun y : Fin (n + 1) => τ + w.val ≤ y.val ∧
      ¬(H₁ y = 0 ∧ H₂ y = 0)).exists_max_image (fun y => y.val)
    ⟨l, mem_filter.2 ⟨mem_univ _, hl, ne⟩⟩
  obtain ⟨-, Mτ, Mne⟩ := mem_filter.1 hM
  have beyond : ∀ y : Fin (n + 1), M.val < y.val → H₁ y = 0 ∧ H₂ y = 0 := fun y hy => by
    by_contra c
    have := max y (mem_filter.2 ⟨mem_univ _, by omega, c⟩)
    omega
  have low : ∀ (ℓ : ℕ+), τ ≤ (ℓ : ℕ) → ∀ k ≤ w.val, dh ℓ (coeff k u⁻¹) = 0 :=
    fun ℓ hℓ k hk => inv k (by omega) ℓ hℓ
  have still : ∀ (W : WeakMask n), (∀ y : Fin (n + 1), M.val < y.val →
      postRow u W.inverse w 0 y = 0) → ∀ (ℓ : ℕ+), M.val < (ℓ : ℕ) → τ ≤ (ℓ : ℕ) → ∀ y,
      dh ℓ (postRow u W.inverse w 0 y) = 0 := by
    intro W e ℓ hℓ hτ y
    rw [dh_compensatedRow W.isPaddedInverse u w ℓ (low ℓ hτ), neg_eq_zero]
    refine sum_eq_zero fun q _ => ?_
    rw [sum_eq_zero fun p _ => ?_, zero_mul]
    rw [toep_X_pow]
    split_ifs with c
    · rw [e p (by omega), zero_mul]
    · rw [mul_zero]
  set B : Fin (n + 1) → HField := fun y => H₂ y - H₁ y with hB
  have row : ∀ (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (y : Fin (n + 1)),
      postRow u L w 0 y = (toep n u⁻¹ * L) w y := fun L y => by
    rw [postRow, zero_mul, sub_zero]
  have Bf : B ⬝ᵥ f = 0 := by
    have e : ∀ W : WeakMask n, (fun y => postRow u W.inverse w 0 y) ⬝ᵥ f
        = (toep n u⁻¹ *ᵥ (W.inverse *ᵥ f)) w := fun W => by
      rw [mulVec_mulVec]
      change _ = (fun y => (toep n u⁻¹ * W.inverse) w y) ⬝ᵥ f
      exact congrArg (· ⬝ᵥ f) (funext fun y => row _ y)
    have : B = H₂ - H₁ := rfl
    rw [this, sub_dotProduct, hH₁, hH₂, e, e, scalar, sub_self]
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
  -- both rows come from first items ending at `M`
  have item : ∀ (s : ℕ) (s0 : 0 < s) (cut₀ : IsCut A (s - 1)) (cut₁ : IsCut A (s + n))
      (g : s + n < N), Aligned A s n τ w.val →
      postRow u (gapMask hA s0 cut₀ cut₁).inverse w 0 M ≠ 0 →
      (∀ y : Fin (n + 1), M.val < y.val →
        postRow u (gapMask hA s0 cut₀ cut₁).inverse w 0 y = 0) →
      ∃ m, m = M.val ∧
      ∃ (D : Diagram) (I : ItemOf A s m D) (R : Fin (n + 1) → HField) (ν : HField),
        ν ≠ 0 ∧ ν = (∑ x : Fin (n + 1), toep n u⁻¹ w x * uA I.connected x.val) ∧
        ν ∈ lettersBefore m ∧ (∀ y, R y ∈ lettersBefore m) ∧
        (∀ y : Fin (n + 1), m ≤ y.val + 0 → R y = 0) ∧
        (∀ y : Fin (n + 1), (gapMask hA s0 cut₀ cut₁).inverse 0 y
          = if y.val ≤ m then
              uA (isConnectedSkew_rotate I.connected) (m - y.val) / chi I.connected else 0) ∧
        (∀ y, postRow u (gapMask hA s0 cut₀ cut₁).inverse w 0 y
          = R y + ν * (gapMask hA s0 cut₀ cut₁).inverse 0 y) ∧
        postRow u (gapMask hA s0 cut₀ cut₁).inverse w 0 M = ν / chi I.connected := by
    intro s s0 cut₀ cut₁ g al atM past
    set W := gapMask hA s0 cut₀ cut₁ with hW
    set K := W.stopFrom w with hK'
    have rowstop : ∀ y : Fin (n + 1), K < y → postRow u W.inverse w 0 y = 0 := fun y hy => by
      rw [← stopPostRow_eq]
      exact stopPostRow_eq_zero W u w 0 y hy
    have MK : M.val ≤ K.val := by
      by_contra c
      exact atM (rowstop M (show K.val < M.val by omega))
    have noend : ¬∃ k, w.val ≤ k ∧ k < τ + w.val ∧ k ≤ n ∧ IsCut A (s + k) := by
      rintro ⟨k, wk, kτ, kn, cut⟩
      have := gapMask_stopFrom_lt hA s0 cut₀ cut₁ w ⟨k, by omega⟩ (Fin.le_def.2 wk)
        (b := τ + w.val) kτ cut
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
    set R : Fin (n + 1) → HField := fun y => postRow u V.inverse w 0 y with hR
    have Rend : ∀ y : Fin (n + 1), τ + w.val ≤ y.val → R y = 0 := by
      intro y hy
      have st : V.stopFrom w ≤ kk :=
        min'_le _ _ (mem_filter.2 ⟨mem_univ _, Fin.le_def.2 wk, Vk⟩)
      have st' : (V.stopFrom w).val ≤ k := Fin.le_def.1 st
      simp only [hR]
      rw [← stopPostRow_eq]
      exact stopPostRow_eq_zero V u w 0 y (Fin.lt_def.2 (by omega))
    set ν := ∑ x : Fin (n + 1), toep n u⁻¹ w x * uA I.connected x.val with hν
    have Mlow : ∀ x, toep n u⁻¹ w x ∈ lettersBefore K.val := fun x => by
      rw [toep, of_apply]
      split_ifs
      · exact lettersBefore_mono (by omega) (inv _ (by omega))
      · exact zero_mem _
    have wK : w.val ≤ K.val := by omega
    have expand : ∀ (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (y : Fin (n + 1)),
        postRow u L w 0 y = ∑ x, toep n u⁻¹ w x * L x y := fun L y => by
      rw [row, mul_apply]
    have above : ∀ x : Fin (n + 1), ¬x ≤ w → toep n u⁻¹ w x = 0 := fun x hx => by
      rw [toep, of_apply, ite_eq_right hx]
    have atK : postRow u W.inverse w 0 K = ν / χ := by
      rw [expand, hν, sum_div]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ≤ w
      · rw [column x (le_trans hx (Fin.le_def.2 wK)), mul_div_assoc]
      · rw [above x hx, zero_mul, zero_mul, zero_div]
    have split : ∀ y, postRow u W.inverse w 0 y = R y + ν * W.inverse 0 y := by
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
      have νe : ν = postRow u W.inverse w 0 K * χ := by rw [atK, div_mul_cancel₀ _ χ0]
      have Ke : postRow u W.inverse w 0 K = ∑ x, toep n u⁻¹ w x * W.inverse x K := expand _ _
      rw [νe, Ke, expand, hR]
      dsimp only
      rw [expand, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ≤ w
      · rw [update x (le_trans hx (Fin.le_def.2 wK)) y hy]
        ring
      · rw [above x hx]
        ring
    have Hne : postRow u W.inverse w 0 K ≠ 0 := by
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
  obtain ⟨_, rfl, D₁, I₁, R₁, ν₁, ν₁0, -, ν₁low, R₁low, -, row₁, split₁, at₁⟩ :=
    item s₁ s₁0 cut₁₀ cut₁₁ g₁ al₁ M1 fun y hy => (beyond y hy).1
  obtain ⟨_, e₂, D₂, I₂, R₂, ν₂, ν₂0, -, ν₂low, R₂low, -, row₂, split₂, at₂⟩ :=
    item s₂ s₂0 cut₂₀ cut₂₁ g₂ al₂ M2 fun y hy => (beyond y hy).2
  subst e₂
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
  set δ : ℕ → HField := fun j => t₂ j - t₁ j with hδ
  have tlow : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = K → ∀ j,
      uA (isConnectedSkew_rotate hD) j ∈ lettersBefore K := by
    intro D hD sp j a ha
    exact dh_uA _ (by rw [span_rotate]; omega) j
  have δlow : ∀ j, δ j ∈ lettersBefore K := fun j =>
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
  -- the turned inputs agree through `τ - 1`
  set c : Fin (n + 1) → HField := fun y =>
    χ * R y + ν₁ * (if y.val ≤ K then δ (K - y.val) else 0) with hc
  have cf : ∑ y, c y * postForce u τ y.val = 0 := by
    have diff : ∀ y : Fin (n + 1), W₂.inverse 0 y - W₁.inverse 0 y
        = (if y.val ≤ K then δ (K - y.val) else 0) / χ := by
      intro y
      rw [row₁, row₂, ← χe]
      split_ifs
      · simp only [hδ, ht₁, ht₂, sub_div]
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
    · exact lettersBefore_mono (by omega) (δlow _)
    · exact zero_mem _
  have czero := force_separation_from τ0 (show τ ≤ K + 1 by omega) u u0
    (fun k hk => lettersBefore_mono (by omega) (hu k hk)) c clow (by rw [cf]; exact zero_mem _)
  have δzero : ∀ j < τ, δ j = 0 := by
    intro j hj
    have jK : j ≤ K := by omega
    have z := czero ⟨K - j, by omega⟩ (by change K + 1 ≤ τ + (K - j); omega)
    simp only [hc] at z
    rw [ite_eq_left (show K - j ≤ K by omega), show K - (K - j) = j by omega] at z
    have d := congrArg (dh ℓ) z
    have dχ : dh ℓ χ = 1 := by
      rw [dh_chi I₁.connected (by omega), ite_eq_left (by omega)]
    rw [dh_add, dh_mul, dh_mul, dχ, dlow _ (Rlow _), dlow _ ν₁low, dlow _ (δlow j), dh_zero,
      one_mul, mul_zero, zero_mul, mul_zero, add_zero, add_zero, add_zero] at d
    rw [d, mul_zero, zero_add] at z
    exact (mul_eq_zero.1 z).resolve_left ν₁0
  -- the turned inputs differ somewhere
  have differ : ∃ j, δ j ≠ 0 := by
    by_contra all
    push Not at all
    apply lead
    have e : W₂.inverse 0 = W₁.inverse 0 := by
      funext y
      rw [row₁, row₂, ← χe]
      split_ifs
      · rw [← sub_eq_zero.1 (all (K - y.val))]
      · rfl
    simp only [hψ₁, hψ₂, mulVec, e]
  set k := Nat.find differ with hk
  have kne : δ k ≠ 0 := Nat.find_spec differ
  have kbelow : ∀ i < k, δ i = 0 := fun i hi => not_not.1 (Nat.find_min differ hi)
  have τk : τ ≤ k := by
    by_contra c'
    exact kne (δzero k (by omega))
  have tvan : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = K → ∀ j, K ≤ j →
      uA (isConnectedSkew_rotate hD) j = 0 := fun hD sp j hj =>
    uA_of_le _ (by rw [span_rotate]; omega)
  have kK : k < K := by
    by_contra c'
    exact kne (by simp only [hδ, ht₁, ht₂, tvan I₂.connected sp₂ k (by omega),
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

variable (hA : IsConnectedSkew A) (hN : span A = N)

include hN in
/-- **`lem:short-window-row`** for a table `C` whose two placements are read on the gaps of a word
after the head adjustment.  The gaps are aligned (no later opening reaches column `τ + w`, and the
proper interior of a long first item returns below it); the first item itself may have any width.
Conditional on the reflection, the incoming comparison, the placements, the common negative input,
`Θ_{τ+w} = 0` and `Θ_τ ≠ 0` (`scalar`, `lead`). -/
theorem short_window_row_of_aligned (C : ℤ → ℤ → HField) (b c d e t R i : ℤ) {o₁ o₂ m n τ ι : ℕ}
    (h₁ : o₁ + m < N) (h₂ : o₂ + m < N)
    {S P : Finset (Fin (m + 1))} (total : S.card = P.card + 1)
    (weak : ∀ k, (P.filter (· ≤ k)).card ≤ (S.filter (· ≤ k)).card)
    (unit : vec m (uS hA) ∈ homog S P)
    (inputs₁ : gapS A o₁ m ⊆ S) (inputs₂ : gapS A o₂ m ⊆ S)
    (tests₁ : P ⊆ gapP A o₁ m) (tests₂ : P ⊆ gapP A o₂ m)
    (cut₁₀ : IsCut A (o₁ + (m + 1) - 1)) (cut₁₁ : IsCut A (o₁ + (m + 1) + n))
    (cut₂₀ : IsCut A (o₂ + (m + 1) - 1)) (cut₂₁ : IsCut A (o₂ + (m + 1) + n))
    (g₁ : o₁ + (m + 1) + n < N) (g₂ : o₂ + (m + 1) + n < N) (tn : m + 1 + n < N)
    (inputs : ∀ k : Fin (n + 1), m + 1 + k.val ∈ boundaryY A → o₂ + (m + 1) + k.val ∈ boundaryY A)
    (tests : ∀ k : Fin (n + 1), o₂ + (m + 1) + k.val ∈ boundaryX A → m + 1 + k.val ∈ boundaryX A)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (ιτ : ι ≤ τ)
    (ιi : i = (ι : ℤ)) (ιn : ι ≤ n + 1)
    (lead : ((gapMask hA (s := o₂ + (m + 1)) (by omega) cut₂₀ cut₂₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val) 0
      ≠ ((gapMask hA (s := o₁ + (m + 1)) (by omega) cut₁₀ cut₁₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val) 0)
    (scalar : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι →
      (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA (s := o₂ + (m + 1)) (by omega) cut₂₀ cut₂₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val)) w
        = (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA (s := o₁ + (m + 1)) (by omega) cut₁₀ cut₁₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val)) w)
    (aligned : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι →
      Aligned A (o₁ + (m + 1)) n τ w.val ∧ Aligned A (o₂ + (m + 1)) n τ w.val)
    (reflected : ∀ j, e < j → j < t - R + i →
      C (c - R - (t - R + i + e - j) + (t + i)) (c - R - (t - R + i + e - j) + e)
          - C (b - (t - R + i + e - j) + (t + i)) (b - (t - R + i + e - j) + e)
        = C (c - R - j + (t + i)) (c - R - j + e) - C (b - j + (t + i)) (b - j + e))
    (incoming : ∀ x p, R < x → x < t → 0 < p → p < t - R → placementDiff C (c - R) b x p = 0)
    (placements : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι → e < i - w.val →
      i - w.val ≠ t - R + e → ∃ (p : ℕ) (y₁ y₂ : Fin (N + 1)),
        y₁.val + p = o₁ ∧ y₂.val + p = o₂ ∧
        (∀ k, 1 ≤ k → backInput hA hN o₁ y₁ k = backInput hA hN o₂ y₂ k) ∧
        C (c - R + (t + w.val)) (c - R - (i - w.val - e))
          = kernelEntry hA hN (o₁ + (m + 1) + w.val) y₁.val ∧
        C (b + (t + w.val)) (b - (i - w.val - e))
          = kernelEntry hA hN (o₂ + (m + 1) + w.val) y₂.val)
    (he : 0 ≤ e) {j : ℤ} (lower : e < j) (upper : j < t - R + i) (off : ¬d ∣ i - j)
    (center : j ≠ t - R + e) :
    C (c - R - j + (t + i)) (c - R - j + e) = C (b - j + (t + i)) (b - j + e) := by
  have hu : ∀ k < τ, coeff k (uS hA) ∈ lettersBefore τ := by
    obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix hA before
    intro k hk a ha
    rw [uS, PowerSeries.coeff_mk, ← hPu k (by omega)]
    exact dh_uA hP (by omega) k
  refine short_window_row_of_gaps hA hN C b c d e t R i h₁ h₂ total weak unit inputs₁ inputs₂
    tests₁ tests₂ cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ tn inputs tests τ0 hu ιτ ιi ιn lead scalar
    (fun w w0 wi l hl => ?_) reflected incoming placements he lower upper off center
  exact gap_rows_end hA hN (s₁ := o₁ + (m + 1)) (s₂ := o₂ + (m + 1)) (by omega) (by omega)
    cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ τ0 before w (by omega) lead (scalar w w0 wi)
    (aligned w w0 wi).1 (aligned w w0 wi).2 l hl

end SkewExistenceAyb.LagMarker
