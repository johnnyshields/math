/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Pass2
import SkewExistenceAyb.Tests.Pass1
import SkewExistenceAyb.Tests.Core

/-!
# `prop:upper-chain` from the two end items, with periodic arms

With the arms periodic at every grade, `eq:nested-upper-law` holds summed over all the grades of
the word, the unpaired entries vanishing by `tail_zero_low`.

* `upper_chain_of_end_items_all`.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {l b c d : ℕ} {F₀ G : Diagram} {F : ℕ → ZMod b → HField}

/-- **The unpaired entry vanishes**: it crosses `l - b`, its translates by multiples of `b` down
to the cut at `C` have the same entry when the differences along them vanish, and the last one
crosses the cut. -/
lemma tail_zero_low [NeZero b] (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c)
    (stripR : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot y (y + R) = 0)
    {C : ℕ} (cut : IsCut F₀ C) (hC : (C : ZMod b) = c) (hC1 : 2 * b + c ≤ C)
    (hC2 : C + b ≤ l) {D : ℕ} (hD : D ∣ b) {z R : ℕ} (hz : z + b ≤ l) (h1 : l - b < z + R)
    (h2 : z + R < l) (hp : (z : ZMod D) ≠ 0)
    (zero : ∀ z', b ≤ z' → z' + b ≤ z → (z' : ZMod D) ≠ 0 → diffZ h b R z' = 0) :
    cI h z (z + R) = 0 := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  by_cases hR : b + c < R
  · have k := stripR (l - z - R) R (by omega) (by omega) hR
    rw [Short.cI_rot h hreach (by omega), show l - (l - z - R) - R = z by omega,
      show l - (l - z - R) = z + R by omega] at k
    exact k
  have hdvd : b ∣ l - b - C := by
    refine (ZMod.natCast_eq_zero_iff _ _).1 ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hlc, hC, ZMod.natCast_self, sub_zero,
      sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have step : ∀ j, j ≤ k → cI h z (z + R) = cI h (z - j * b) (z - j * b + R) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hjk : j * b + b ≤ b * k := by
        rw [← Nat.succ_mul, Nat.mul_comm b k]
        exact Nat.mul_le_mul_right b hj
      rw [ih (by omega), Nat.succ_mul]
      set z' := z - (j * b + b) with hz'
      have e : z - j * b = z' + b := by omega
      have hp' : (z' : ZMod D) ≠ 0 := by
        have eb : (b : ZMod D) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hD
        have ez : z = z' + (j + 1) * b := by rw [Nat.succ_mul]; omega
        intro h0
        refine hp ?_
        rw [ez, Nat.cast_add, Nat.cast_mul, eb, mul_zero, add_zero, h0]
      have k0 := zero z' (by omega) (by omega) hp'
      rw [Short.diffZ_valid h (show Short.Valid l b R z' by unfold Short.Valid; omega)] at k0
      rw [e]
      exact (sub_eq_zero.1 k0).symm
  have hkb : k * b = l - b - C := by rw [Nat.mul_comm]; omega
  rw [step k le_rfl, hkb]
  exact cM_eq_zero_of_cut h.left h.span_left cut (by omega) (by omega) (by omega)

namespace Short

/-- **The upper law from periodic arms**, summed over every grade of the word. -/
theorem laws_of_periodic [NeZero d] [NeZero b] {hdb : d ∣ b}
    (hdb' : d < b) (hcb : c < b)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    {A A' : ℕ} (cutA : IsCut F₀ (A - 1)) (cutA' : IsCut (rotate F₀) (A' - 1))
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + A' + b + c ≤ l)
    (stripL : ∀ y R, 0 < y → y < b → b + c < R → cI h y (y + R) = 0)
    (stripR : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot y (y + R) = 0)
    {θ : ℕ}
    (negv : ∀ T x u : ℕ, θ < T → b ≤ x → x < u → u < x + b →
      cI h (x + b - u) (x + b - u + (T + u)) = 0)
    (negv' : ∀ T x u : ℕ, θ < T → b ≤ x → x < u → u < x + b →
      cI h.rot (x + b - u) (x + b - u + (T + u)) = 0) :
    UpperLaw θ l b d (l + 1) F (diffZ h b) ∧
      UpperLaw θ l b d (l + 1) F (Short.flip l b (diffZ h b)) ∧
      Short.LowStarts (d := d) θ c l b (l + 1) F (diffZ h b) (diffZ h b) ∧
      Short.LowStarts (d := d) θ c l b (l + 1) F (diffZ h b) (Short.flip l b (diffZ h b)) := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have shiftb : ∀ z : ℕ, ((z + b : ℕ) : ZMod b) = z := fun z => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have bd : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdb
  set Δ := diffZ h b with hΔ
  have supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y := fun T y => diffZ_supp h
  -- the cuts of the two end items, seen from both headings
  have cutQ : IsCut F₀ (l - A') := by
    have h1 := cutA'
    have h2 : 1 ≤ A' := by omega
    refine ⟨by rw [h.span_left]; omega, ?_⟩
    have h3 := h1.1
    rw [span_rotate, h.span_left] at h3
    have h4 := h1.2
    rw [Induction.heightB_rotate h.left (by rw [h.span_left]; omega), h.span_left] at h4
    rwa [show l - 1 - (A' - 1) = l - A' by omega] at h4
  have cutP : IsCut (rotate F₀) (l - A) := by
    have h1 := cutA
    have h2 : 1 ≤ A := by omega
    refine ⟨by rw [span_rotate, h.span_left]; omega, ?_⟩
    rw [Induction.heightB_rotate h.left (by rw [h.span_left]; omega), h.span_left,
      show l - 1 - (l - A) = A - 1 by omega]
    exact h1.2
  have castQ : ∀ X : ℕ, b ∣ X → X ≤ l → ((l - X : ℕ) : ZMod b) = c := by
    intro X hX hXl
    rw [Nat.cast_sub hXl, hlc, (ZMod.natCast_eq_zero_iff _ _).2 hX, sub_zero]
  -- the vanishings in the doubly rotated end strip
  have stripRR : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot.rot y (y + R) = 0 := by
    intro y R h1 h2 h3
    by_cases h4 : l ≤ y + R
    · unfold cI
      rw [show l - (y + R) = 0 by omega]
      exact ent_cM_col_zero _ _ _
    have k := Short.cI_rot h.rot (reach_rot hreach) (z := y) (T := R) (by omega)
    have k' := Short.cI_rot h hreach (z := l - y - R) (T := R) (by omega)
    rw [show l - y - R + R = l - y by omega] at k'
    rw [k, k', show l - (l - y - R) - R = y by omega,
      show l - (l - y - R) = y + R by omega]
    exact stripL y R h1 h2 h3
  have rarm : ∀ u i, (h.rot.board 0 (reach_rot hreach)).arm u i
      = -(h.board 0 hreach).arm u i := by
    intro u i
    change armF (SkewExistenceAyb.ent h.rot.xM) l 0 u i
      = -armF (SkewExistenceAyb.ent h.xM) l 0 u i
    unfold armF
    split_ifs
    · rw [h.ent_rot]
    · rw [neg_zero]
  have rper : ∀ u i, u < i → i < l →
      (h.rot.board 0 (reach_rot hreach)).arm u i = -F u (i : ZMod b) :=
    fun u i hu hi => by rw [rarm, periodic u i hu hi]
  have rotsum : ∀ (T x : ℕ) (r : ZMod b),
      (∑ u ∈ range (l + 1),
        ((-F u ((x : ZMod b) + r) - -F u (r + u)) * diffZ h.rot b (T + u) (x - u)
          + (-F u ((x : ZMod b) + T + u) + -F u (r + u))
            * diffZ h.rot b (T + u) (x + upShift r)))
      = ∑ u ∈ range (l + 1),
        ((F u ((x : ZMod b) + r) - F u (r + u)) * Short.flip l b Δ (T + u) (x - u)
          + (F u ((x : ZMod b) + T + u) + F u (r + u))
            * Short.flip l b Δ (T + u) (x + upShift r)) := by
    intro T x r
    refine sum_congr rfl fun u _ => ?_
    rw [Short.diffZ_rot h hreach, Short.diffZ_rot h hreach, ← hΔ]
    ring
  -- the unpaired entry vanishes, in either heading
  have tail₁ : ∀ {D : ℕ}, D ∣ b → ∀ z R : ℕ, z + b ≤ l → l - b < z + R → z + R < l →
      (z : ZMod D) ≠ 0 →
      (∀ z', b ≤ z' → z' + b ≤ z → (z' : ZMod D) ≠ 0 → Δ R z' = 0) →
      cI h z (z + R) = 0 := by
    intro D hD z R h1 h2 h3 h4 h5
    exact tail_zero_low h hreach hlc stripR cutQ (castQ A' hA' (by omega)) (by omega) (by omega)
      hD h1 h2 h3 h4 h5
  have tail₂ : ∀ {D : ℕ}, D ∣ b → ∀ z R : ℕ, z + b ≤ l → l - b < z + R → z + R < l →
      (z : ZMod D) ≠ 0 →
      (∀ z', b ≤ z' → z' + b ≤ z → (z' : ZMod D) ≠ 0 → Short.flip l b Δ R z' = 0) →
      cI h.rot z (z + R) = 0 := by
    intro D hD z R h1 h2 h3 h4 h5
    refine tail_zero_low h.rot (reach_rot hreach) hlc stripRR cutP (castQ A hA (by omega))
      (by omega) (by omega) hD h1 h2 h3 h4 fun z' a1 a2 a3 => ?_
    rw [Short.diffZ_rot h hreach, ← hΔ, h5 z' a1 a2 a3, neg_zero]
  have castS : ∀ {D : ℕ} (hD : D ∣ b) (x : ℕ) (r : ZMod b),
      ((x + upShift r : ℕ) : ZMod D) = (x : ZMod D) + ZMod.castHom hD (ZMod D) r := by
    intro D hD x r
    rw [Nat.cast_add, Short.cast_shift hD]
  -- the chain of translates of an entry at a start below `b`
  have chainz : ∀ (g : ℕ → ℕ → HField) (X R y' : ℕ), b ∣ X → b ≤ X → 0 < y' → y' < b →
      b ≤ y' + R → y' + R + X < l → (∀ z : ℕ, (z : ZMod b) = y' → 0 < z → z + b + R < l →
        g z (z + R) = g (z + b) (z + b + R)) →
      (∀ z : ℕ, z ≤ X - 1 → X - 1 < z + R → z + R < l → g z (z + R) = 0) →
      g y' (y' + R) = 0 := by
    intro g X R y' hX hbX h1 h2 h3 h4 step cut
    obtain ⟨k, hk⟩ := hX
    have k1 : 1 ≤ k := Nat.pos_of_ne_zero fun e0 => by
      rw [e0, mul_zero] at hk
      omega
    have top : y' + (k - 1) * b = X - b + y' := by
      rw [hk, Nat.sub_one_mul, Nat.mul_comm b k]
      have := Nat.le_mul_of_pos_left b k1
      omega
    have chain : ∀ j, j ≤ k - 1 → g y' (y' + R) = g (y' + j * b) (y' + j * b + R) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have jb : (j + 1) * b ≤ (k - 1) * b := Nat.mul_le_mul_right b hj
        rw [Nat.succ_mul] at jb
        rw [ih (by omega), Nat.succ_mul, ← Nat.add_assoc]
        refine step _ ?_ (by omega) (by omega)
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    rw [chain (k - 1) le_rfl, top]
    exact cut _ (by omega) (by omega) (by omega)
  have stripRR' : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot.rot y (y + R) = 0 := stripRR
  -- the identity at the starts below `b` of the exceptional progression
  have low0₁ : Short.LowStarts (d := d) θ c l b (l + 1) F Δ Δ := by
    intro T y hT y0 yb yT hy hTc twoc hc0 ih
    have neg : ∀ u, y < u → u < y + b → cI h (y + b - u) (y + b - u + (T + u)) = 0 := by
      intro u u1 u2
      by_cases hb' : b + c < T + u
      · exact stripL _ _ (by omega) (by omega) hb'
      refine chainz (cI h) A (T + u) (y + b - u) hA hbA (by omega) (by omega) (by omega)
        (by omega) (fun z zb z0 zl => ?_) (fun z a1 a2 a3 => ?_)
      · have zd : (z : ZMod d) = ((y + b - u : ℕ) : ZMod d) := Short.cast_of_cast hdb zb
        have e : (z : ZMod d) + ((T + u : ℕ) : ZMod d) ≠ c := by
          rw [zd, ← Nat.cast_add, show y + b - u + (T + u) = y + T + b by omega, Nat.cast_add,
            Nat.cast_add, bd, add_zero, hy, hTc, twoc]
          exact hc0.symm
        have k := (ih (T + u) (by omega)).zero z (Or.inr e)
        rw [hΔ, Short.diffZ_valid h (show Short.Valid l b (T + u) z by
          unfold Short.Valid; omega)] at k
        exact sub_eq_zero.1 k
      · exact cM_eq_zero_of_cut h.left h.span_left cutA a1 a2 (by omega)
    refine ordered_of_ends h hreach periodic (by omega) yT (d : ZMod b) neg fun u a1 a2 a3 => ?_
    have sb := Short.upShift_le (d : ZMod b)
    have sd : upShift (d : ZMod b) = d := upShift_natCast (Nat.pos_of_ne_zero (NeZero.ne d)) hdb'.le
    have hp' : ((y + upShift (d : ZMod b) : ℕ) : ZMod d) ≠ 0 := by
      rwa [sd, Nat.cast_add, ZMod.natCast_self, add_zero, hy]
    rw [tail₁ hdb (y + upShift (d : ZMod b)) (T + u) (by omega) (by omega) (by omega) hp'
      (fun z' _ _ hz => (ih (T + u) (by omega)).zero z' (Or.inl hz)), mul_zero]
  have low0₂ : Short.LowStarts (d := d) θ c l b (l + 1) F Δ (Short.flip l b Δ) := by
    intro T y hT y0 yb yT hy hTc twoc hc0 ih
    have neg : ∀ u, y < u → u < y + b → cI h.rot (y + b - u) (y + b - u + (T + u)) = 0 := by
      intro u u1 u2
      by_cases hb' : b + c < T + u
      · exact stripR _ _ (by omega) (by omega) hb'
      refine chainz (cI h.rot) A' (T + u) (y + b - u) hA' hbA' (by omega) (by omega) (by omega)
        (by omega) (fun z zb z0 zl => ?_) (fun z a1 a2 a3 => ?_)
      · have zd : (z : ZMod d) = ((y + b - u : ℕ) : ZMod d) := Short.cast_of_cast hdb zb
        have e : (z : ZMod d) + ((T + u : ℕ) : ZMod d) ≠ c := by
          rw [zd, ← Nat.cast_add, show y + b - u + (T + u) = y + T + b by omega, Nat.cast_add,
            Nat.cast_add, bd, add_zero, hy, hTc, twoc]
          exact hc0.symm
        have k : diffZ h.rot b (T + u) z = 0 := by
          rw [Short.diffZ_rot h hreach, ← hΔ, (ih (T + u) (by omega)).zero z (Or.inr e), neg_zero]
        rw [Short.diffZ_valid h.rot (show Short.Valid l b (T + u) z by
          unfold Short.Valid; omega)] at k
        exact sub_eq_zero.1 k
      · exact cM_eq_zero_of_cut h.rot.left h.rot.span_left cutA' a1 a2 (by omega)
    have key := ordered_of_ends (F := fun u r => -F u r) h.rot (reach_rot hreach) rper
      (T := T) (x := y) (by omega) yT (d : ZMod b) neg fun u a1 a2 a3 => by
        have sb := Short.upShift_le (d : ZMod b)
        have sd : upShift (d : ZMod b) = d :=
          upShift_natCast (Nat.pos_of_ne_zero (NeZero.ne d)) hdb'.le
        have hp' : ((y + upShift (d : ZMod b) : ℕ) : ZMod d) ≠ 0 := by
          rwa [sd, Nat.cast_add, ZMod.natCast_self, add_zero, hy]
        rw [tail₂ hdb (y + upShift (d : ZMod b)) (T + u) (by omega) (by omega) (by omega) hp'
          (fun z' _ _ hz => (ih (T + u) (by omega)).zero z' (Or.inl hz)), mul_zero]
    rwa [rotsum] at key
  have law₁ : UpperLaw θ l b d (l + 1) F Δ := by
    intro D hDb _ T x r hT hx _ hq hvan
    have hx' := hx
    unfold Short.Id at hx'
    have hxb : b ≤ x := by omega
    refine ordered_of_ends h hreach periodic (by omega) hx'.2 r (negv T x · hT hxb) fun u
        a1 a2 a3 => ?_
    have sb := Short.upShift_le r
    have hp' : ((x + upShift r : ℕ) : ZMod D) ≠ 0 := by rwa [castS hDb]
    rw [tail₁ hDb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp'
      (fun z' _ _ hz => hvan _ _ (by omega) hz), mul_zero]
  have law₂ : UpperLaw θ l b d (l + 1) F (Short.flip l b Δ) := by
    intro D hDb _ T x r hT hx _ hq hvan
    have hx' := hx
    unfold Short.Id at hx'
    have hxb : b ≤ x := by omega
    have key := ordered_of_ends (F := fun u r => -F u r) h.rot (reach_rot hreach) rper
      (T := T) (x := x) (by omega) hx'.2 r (negv' T x · hT hxb) fun u a1 a2 a3 => by
        have sb := Short.upShift_le r
        have hp' : ((x + upShift r : ℕ) : ZMod D) ≠ 0 := by rwa [castS hDb]
        rw [tail₂ hDb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp'
          (fun z' _ _ hz => hvan _ _ (by omega) hz), mul_zero]
    rwa [rotsum] at key
  exact ⟨law₁, law₂, low0₁, low0₂⟩

end Short

/-- **`prop:upper-chain`, the confinement**, for every `c < b`, from a positive item at each end
with offsets `A`, `A'` multiples of `b` and `A + A' + b + c <= l`, and a grid chain reaching
`b`. -/
theorem Short.upper_chain_of_end_items_all [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hcb : c < b)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    {A A' K K' : ℕ} {E E' : Diagram} (hI : ItemOf F₀ A K E) (hn : b ≤ K)
    (hU : ∀ k < b, uA hI.connected k = uA h.left k)
    (hUt : ∀ k < b, uA (isConnectedSkew_rotate hI.connected) k
      = uA (isConnectedSkew_rotate h.left) k)
    (width : ∀ a e, IsPositiveItem (wordX E) (wordY E) a e → a < b → e < K → e - a ≤ b + c)
    (hI' : ItemOf (rotate F₀) A' K' E') (hn' : b ≤ K')
    (hU' : ∀ k < b, uA hI'.connected k = uA h.rot.left k)
    (hUt' : ∀ k < b, uA (isConnectedSkew_rotate hI'.connected) k
      = uA (isConnectedSkew_rotate h.rot.left) k)
    (width' : ∀ a e, IsPositiveItem (wordX E') (wordY E') a e → a < b → e < K' → e - a ≤ b + c)
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (hsum : A + A' + b + c ≤ l)
    (hDb : Grid c d F b)
    {D : ℕ} (hD : Grid c d F D) (y T : ℕ) (hy : 0 < y) (hyl : y + b + T < l)
    (hT : 0 < T) (hne : cI h y (y + T) ≠ cI h (y + b) (y + b + T)) :
    (∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ D' ∣ D ∧ T = c % D' ∧ (y : ZMod D') = 0) ∨
      (c % D < T ∧ D ∣ b ∧ (y : ZMod D) = 0 ∧ (T : ZMod D) = c) := by
  have stripL : ∀ y R, 0 < y → y < b → b + c < R → cI h y (y + R) = 0 :=
    fun y R h1 h2 h3 => strip_entry_eq_zero h.left h.span_left hI hn hU width h1 h2 h3
  have stripR : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot y (y + R) = 0 :=
    fun y R h1 h2 h3 =>
      strip_entry_eq_zero h.rot.left h.rot.span_left hI' hn' hU' width' h1 h2 h3
  exact Short.confinement_of_law L hdb' hcb h hreach hlc (fun u i _ => periodic u i)
    (U := l + 1) (by omega)
    (fun θ negv negv' => Short.laws_of_periodic (hdb := hdb) hdb' hcb h hreach hlc periodic
      hI.cut_left
      hI'.cut_left hA hA' hbA hbA' hsum stripL stripR negv negv')
    hI hn hU hUt width hI' hn' hU' hUt' width' hA hA' hbA hbA' hsum hDb hD y T hy hyl hT hne

end SkewExistenceAyb.Tests
