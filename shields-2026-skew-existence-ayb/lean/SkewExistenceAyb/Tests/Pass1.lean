/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Tests.Margins

/-!
# The pass at reaches above `c`, and what it says about the end strips

* `first_pass`: for every `c < b`, at reaches `T > c`, the translated differences are compared at
  every grid: they need `D | y` and `T = c` mod `D`.
* `no_item_of_width_b`: if the grids reach `b`, no positive item of width in `[b, b + c]` opens in
  the first `b` positions; the aligned width `b + c` does not occur there.
* `end_items_short`, `end_copy_all_reaches`: hence the items of the end word there are shorter
  than `b`, and the copies of the end strip hold at every positive reach.
* `end_copies_of_items`: the same from the end items alone.
-/

namespace SkewExistenceAyb.Tests

open SkewExistenceAyb SkewExistenceAyb.Columns SkewExistenceAyb.Placements
  SkewExistenceAyb.Slab SkewGluing SkewRestorationClock.Words Finset
open PowerSeries (coeff)

variable {l b c d : ℕ} {F₀ G : Diagram} {F : ℕ → ZMod b → HField}

namespace Short

/-- **The comparisons at reaches above `c`**, at every grid, for every `c < b`. -/
theorem first_pass [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hcb : c < b)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c) (hl : 8 * b + 2 * c ≤ l)
    (periodic : ∀ u i, u < i → i < l → (h.board 0 hreach).arm u i = F u (i : ZMod b))
    {A A' : ℕ} (cutA : IsCut F₀ (A - 1)) (cutA' : IsCut (rotate F₀) (A' - 1))
    (stripL : ∀ y R, 0 < y → y < b → b + c < R → cI h y (y + R) = 0)
    (stripR : ∀ y R, 0 < y → y < b → b + c < R → cI h.rot y (y + R) = 0)
    (copyA : ∀ y T : ℕ, c < T → 0 < y → y < b → y + A + T ≤ l →
      cI h y (y + T) = cI h (y + A) (y + A + T))
    (copyA' : ∀ y T : ℕ, c < T → 0 < y → y < b → y + A' + T ≤ l →
      cI h.rot y (y + T) = cI h.rot (y + A') (y + A' + T))
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (h2A : 2 * A + A' ≤ l) (h2A' : A + 2
        * A' ≤ l)
    (margins : 2 * (c % d) = d → 2 * b ≤ A ∧ 2 * b ≤ A')
    {D : ℕ} (hD : Grid c d F D) :
    ∀ T y : ℕ, c < T → 0 < y → y + b + T < l → cI h y (y + T) ≠ cI h (y + b) (y + b + T) →
      (y : ZMod D) = 0 ∧ (T : ZMod D) = c := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have shiftb : ∀ z : ℕ, ((z + b : ℕ) : ZMod b) = z := fun z => by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have bd : (b : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdb
  set Tm := l - A - A' with hTmdef
  have hbTm : b ≤ Tm := by omega
  set Δ := diffZ h b with hΔ
  have supp : ∀ T y, Δ T y ≠ 0 → Valid l b T y := fun T y => diffZ_supp h
  have ρd : c % d ≤ c := Nat.mod_le _ _
  have m0 : ∀ T, c < T → b + (c - T) = b := fun T h => by omega
  have left : ∀ y T : ℕ, c < T → T ≤ Tm → 0 < y → y < b + (c - T) →
      cI h y (y + T) = cI h (y + A) (y + A + T) := by
    intro y T h1 h2 h3 h4
    rw [m0 T h1] at h4
    exact copyA y T h1 h3 h4 (by omega)
  have right : ∀ y T : ℕ, c < T → T ≤ Tm → y + T < l → l < y + T + (b + (c - T)) →
      cI h y (y + T) = cI h (y - A') (y - A' + T) := by
    intro y T h1 h2 h3 h4
    rw [m0 T h1] at h4
    have k := copyA' (l - y - T) T h1 (by omega) (by omega) (by omega)
    rw [Short.cI_rot h hreach (by omega), Short.cI_rot h hreach (by omega),
      show l - (l - y - T) - T = y by omega, show l - (l - y - T) = y + T by omega,
      show l - (l - y - T + A') - T = y - A' by omega,
      show l - (l - y - T + A') = y - A' + T by omega] at k
    exact k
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
      (∀ z', b + c ≤ z' → z' + b ≤ z → (z' : ZMod D) ≠ 0 → Δ R z' = 0) →
      cI h z (z + R) = 0 := by
    intro D hD z R h1 h2 h3 h4 h5
    exact tail_zero h hreach hlc stripR cutQ (castQ A' hA' (by omega)) (by omega) (by omega)
      hD h1 h2 h3 h4 h5
  have tail₂ : ∀ {D : ℕ}, D ∣ b → ∀ z R : ℕ, z + b ≤ l → l - b < z + R → z + R < l →
      (z : ZMod D) ≠ 0 →
      (∀ z', b + c ≤ z' → z' + b ≤ z → (z' : ZMod D) ≠ 0 → Short.flip l b Δ R z' = 0) →
      cI h.rot z (z + R) = 0 := by
    intro D hD z R h1 h2 h3 h4 h5
    refine tail_zero h.rot (reach_rot hreach) hlc stripRR cutP (castQ A hA (by omega))
      (by omega) (by omega) hD h1 h2 h3 h4 fun z' a1 a2 a3 => ?_
    rw [Short.diffZ_rot h hreach, ← hΔ, h5 z' a1 a2 a3, neg_zero]
  have castS : ∀ {D : ℕ} (hD : D ∣ b) (x : ℕ) (r : ZMod b),
      ((x + upShift r : ℕ) : ZMod D) = (x : ZMod D) + ZMod.castHom hD (ZMod D) r := by
    intro D hD x r
    rw [Nat.cast_add, Short.cast_shift hD]
  -- the identity away from the closing end
  have low₁ : Short.OrderedLow c hdb l c (l + 1) F Δ := by
    intro T x r hT hx hr _ _
    have hx' := hx
    unfold Short.Id at hx'
    exact ordered_of_strips h hreach periodic stripL stripR (by omega) hx.1 hr (by omega) r
  have low₂ : Short.OrderedLow c hdb l c (l + 1) F (Short.flip l b Δ) := by
    intro T x r hT hx hr _ _
    have hx' := hx
    unfold Short.Id at hx'
    have key := ordered_of_strips (F := fun u r => -F u r) h.rot (reach_rot hreach) rper stripR
      stripRR (T := T) (x := x) (by omega) hx.1 hr (by omega) r
    rwa [rotsum] at key
  -- the identity at any start, once the unpaired entry vanishes
  have step₁ : Short.OrderedAll c hdb l c (l + 1) B F Δ := by
    intro T x r hT hx hp hq hvan h0
    have hx' := hx
    unfold Short.Id at hx'
    refine ordered_of_tail h hreach periodic stripL (by omega) hx.1 hx.2 r fun u a1 a2 a3 => ?_
    have sb := Short.upShift_le r
    have hp' : ((x + upShift r : ℕ) : ZMod d) ≠ 0 := by rwa [castS hdb]
    rw [show x + upShift r + (T + u) = x + upShift r + T + u by omega] at *
    have zero : (∀ z', b + c ≤ z' → z' + b ≤ x + upShift r → (z' : ZMod d) ≠ 0 →
        Δ (T + u) z' = 0) → cI h (x + upShift r) (x + upShift r + T + u) = 0 := fun k => by
      have := tail₁ hdb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp' k
      rwa [← Nat.add_assoc] at this
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · rcases h0 with h0 | h0
      · have m : F 0 ((x : ZMod b) + T + (0 : ℕ)) + F 0 (r + (0 : ℕ)) = 0 := by
          rw [L.leading, L.leading, Nat.cast_zero, add_zero, add_zero, map_add, map_natCast,
            map_natCast]
          exact h0
        rw [m, zero_mul]
      · rw [zero h0, mul_zero]
    · rw [zero fun z' _ _ hz => hvan _ _ (by omega) hz, mul_zero]
  have step₂ : Short.OrderedAll c hdb l c (l + 1) B F (Short.flip l b Δ) := by
    intro T x r hT hx hp hq hvan h0
    have hx' := hx
    unfold Short.Id at hx'
    have key := ordered_of_tail (F := fun u r => -F u r) h.rot (reach_rot hreach) rper stripR
      (T := T) (x := x) (by omega) hx.1 hx.2 r fun u a1 a2 a3 => by
        have sb := Short.upShift_le r
        have hp' : ((x + upShift r : ℕ) : ZMod d) ≠ 0 := by rwa [castS hdb]
        have zero : (∀ z', b + c ≤ z' → z' + b ≤ x + upShift r → (z' : ZMod d) ≠ 0 →
            Short.flip l b Δ (T + u) z' = 0) →
            cI h.rot (x + upShift r) (x + upShift r + (T + u)) = 0 := fun k =>
          tail₂ hdb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp' k
        rcases Nat.eq_zero_or_pos u with rfl | hu
        · rcases h0 with h0 | h0
          · have m : -F 0 ((x : ZMod b) + T + (0 : ℕ)) + -F 0 (r + (0 : ℕ)) = 0 := by
              rw [L.leading, L.leading, Nat.cast_zero, add_zero, add_zero, map_add, map_natCast,
                map_natCast, ← neg_add, neg_eq_zero]
              exact h0
            rw [m, zero_mul]
          · rw [zero h0, mul_zero]
        · rw [zero fun z' _ _ hz => hvan _ _ (by omega) hz, mul_zero]
    rwa [rotsum] at key
  have row0 : ∀ p, cI h 0 p = 0 := fun p => ent_cM_row_zero _ _ _
  have col0 : ∀ x p, l ≤ p → cI h x p = 0 := fun x p hp => by
    unfold cI
    rw [show l - p = 0 by omega]
    exact ent_cM_col_zero _ _ _
  -- entries of reach above `Tm` cross one of the two cuts
  have far_zero : ∀ z R : ℕ, Tm < R → cI h z (z + R) = 0 := by
    intro z R hR
    rcases Nat.eq_zero_or_pos z with rfl | hz0
    · exact row0 _
    by_cases h1 : l ≤ z + R
    · exact col0 _ _ h1
    by_cases h2 : z ≤ A - 1
    · exact cM_eq_zero_of_cut h.left h.span_left cutA h2 (by omega) (by omega)
    · exact cM_eq_zero_of_cut h.left h.span_left cutQ (by omega) (by omega) (by omega)
  have big : ∀ T y : ℕ, Δ T y ≠ 0 → T ≤ Tm := by
    intro T y hne'
    by_contra hT'
    have hv := supp _ _ hne'
    rw [hΔ, diffZ_valid h hv, far_zero _ _ (by omega), far_zero _ _ (by omega),
      sub_self] at hne'
    exact hne' rfl
  -- a private entry of reach at least `b` vanishes once the differences of its reach are compared
  have indiv : ∀ R : ℕ, b ≤ R → CompAt d c Δ R → ∀ z : ℕ,
      ((z : ZMod d) ≠ 0 ∨ (z : ZMod d) + R ≠ c) → cI h z (z + R) = 0 := by
    intro R hR hcomp z hp
    rcases Nat.eq_zero_or_pos z with rfl | hz0
    · exact row0 _
    by_cases h1 : l ≤ z + R
    · exact col0 _ _ h1
    by_cases hRm : Tm < R
    · exact far_zero _ _ hRm
    -- a translate crossing a cut: of the left item for a nonzero residue, of the right one else
    obtain ⟨y, hy0, hyR, hyz, hchain, zero⟩ : ∃ y : ℕ, 0 < y ∧ y + R < l ∧ y % b = z % b ∧
        (z : ZMod d) + 0 = z ∧ cI h y (y + R) = 0 := by
      by_cases hz : z % b = 0
      swap
      · set s := A - min R (A - 1) with hs
        have s1 : 0 < s := by omega
        have h3 := Nat.mod_lt z hb0
        have r := Nat.mod_lt (z % b + b - s % b) hb0
        have ym : (s + (z % b + b - s % b) % b) % b = z % b := by
          have h4 := Nat.mod_lt s hb0
          rw [Nat.add_mod, Nat.mod_mod]
          rcases le_or_gt (s % b) (z % b) with h5 | h5
          · rw [show z % b + b - s % b = (z % b - s % b) + b by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show z % b - s % b < b by omega),
              show s % b + (z % b - s % b) = z % b by omega, Nat.mod_eq_of_lt h3]
          · rw [Nat.mod_eq_of_lt (show z % b + b - s % b < b by omega),
              show s % b + (z % b + b - s % b) = z % b + b by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt h3]
        have ub : s + (z % b + b - s % b) % b ≤ A - 1 := by
          by_cases hsA : b ≤ A - s
          · omega
          have hs1 : s = 1 := by omega
          have hAb : A = b := by
            obtain ⟨k, hk⟩ := hA
            have : b * k < b * 2 := by omega
            have : k < 2 := Nat.lt_of_mul_lt_mul_left this
            interval_cases k <;> omega
          have : s + (z % b + b - s % b) % b ≠ b := by
            intro e
            rw [e, Nat.mod_self] at ym
            exact hz ym.symm
          omega
        refine ⟨s + (z % b + b - s % b) % b, by omega, by omega, ym, by simp, ?_⟩
        exact cM_eq_zero_of_cut h.left h.span_left cutA ub (by omega) (by omega)
      · set C := l - A' with hC
        have zb : b ∣ z := Nat.dvd_of_mod_eq_zero hz
        have zd : (z : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hdb.trans zb)
        have CAR : A + R ≤ C := by omega
        -- the multiple of `b` just above `C - R`
        set y := (C - R) / b * b + b with hy
        have dm := Nat.div_add_mod' (C - R) b
        have mm := Nat.mod_lt (C - R) hb0
        have yb : b ∣ y := Nat.dvd_add (Nat.dvd_mul_left _ _) dvd_rfl
        have yR : y + R < l := by
          have h1' : y + R ≤ l := by omega
          refine lt_of_le_of_ne h1' fun e => ?_
          have ec' : (R : ZMod d) = c := by
            have h6 : ((y + R : ℕ) : ZMod b) = c := by rw [e, hlc]
            have h7 := congrArg (ZMod.castHom hdb (ZMod d)) h6
            rw [map_natCast, map_natCast, Nat.cast_add,
              (ZMod.natCast_eq_zero_iff _ _).2 (hdb.trans yb), zero_add] at h7
            exact h7
          exact hp.elim (fun h => h zd) (fun h => h (by rw [zd, zero_add, ec']))
        refine ⟨y, by omega, yR, by rw [Nat.mod_eq_zero_of_dvd yb, hz], by simp, ?_⟩
        exact cM_eq_zero_of_cut h.left h.span_left cutQ (by omega) (by omega) (by omega)
    have same : ∀ k u : ℕ, 0 < u → u + k * b + R < l → ((u : ZMod d) = z) →
        cI h u (u + R) = cI h (u + k * b) (u + k * b + R) := by
      intro k
      induction k with
      | zero => intro u _ _ _; rw [Nat.zero_mul, Nat.add_zero]
      | succ k ih =>
        intro u hu hul hud
        rw [Nat.succ_mul] at hul ⊢
        have hv : Valid l b R u := by
          unfold Valid
          omega
        have z0 : Δ R u = 0 := hcomp.zero u (by rw [hud]; exact hp)
        rw [hΔ, diffZ_valid h hv] at z0
        rw [sub_eq_zero.1 z0, ih (u + b) (by omega) (by omega)
          (by rw [Nat.cast_add, bd, add_zero, hud]),
          show u + b + k * b = u + (k * b + b) by omega]
    have yd : (y : ZMod d) = z :=
      cast_of_cast hdb ((ZMod.natCast_eq_natCast_iff' _ _ _).2 hyz)
    rcases le_total y z with h3 | h3
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h3).1 hyz
      have e : y + k * b = z := by rw [mul_comm]; omega
      have := same k y hy0 (by omega) yd
      rw [e] at this
      rw [← this, zero]
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h3).1 hyz.symm
      have e : z + k * b = y := by rw [mul_comm]; omega
      have := same k z hz0 (by omega) rfl
      rw [e] at this
      rw [this, zero]
  -- every nonzero difference is seen at an inner start: outside the core it is a sum of
  -- differences at starts `b` further in, and those outside the core vanish
  have rep : Represented c l b c Tm Δ := by
    intro T z hT hTm hz hne'
    have hT' : c < T := hT
    obtain ⟨kA, hkA⟩ := hA
    obtain ⟨kA', hkA'⟩ := hA'
    have inner : ∀ w, b ≤ w → w + T + 2 * b ≤ l → Inner l b c T w := by
      intro w h1 h2
      unfold Inner
      omega
    have val : ∀ w, Valid l b T w → Δ T w = cI h w (w + T) - cI h (w + b) (w + b + T) :=
      fun w hv => diffZ_valid h hv
    have tele : ∀ k w : ℕ, (∀ j < k, Valid l b T (w + j * b)) →
        cI h w (w + T) - cI h (w + k * b) (w + k * b + T) = ∑ j ∈ range k, Δ T (w + j * b) := by
      intro k w hv
      have e : ∀ j ∈ range k, Δ T (w + j * b)
          = cI h (w + j * b) (w + j * b + T)
            - cI h (w + (j + 1) * b) (w + (j + 1) * b + T) := by
        intro j hj
        rw [val _ (hv j (mem_range.1 hj)), show w + j * b + b = w + (j + 1) * b by
          rw [Nat.succ_mul]; omega]
      rw [sum_congr rfl e, sum_range_sub' (fun j => cI h (w + j * b) (w + j * b + T)),
        Nat.zero_mul, Nat.add_zero]
    have copyL : ∀ w, 0 < w → w < b → cI h w (w + T) = cI h (w + A) (w + A + T) :=
      fun w h1 h2 => left w T hT hTm h1 (by rw [m0 T hT']; exact h2)
    have copyR : ∀ w, w + T < l → l < w + T + b →
        cI h w (w + T) = cI h (w - A') (w - A' + T) :=
      fun w h1 h2 => right w T hT hTm h1 (by rw [m0 T hT']; exact h2)
    -- a position outside the core is far from the other end unless that margin is `b`
    have farR : ∀ w, b ≤ w → l < w + T + 2 * b → Valid l b T w → kA' = 1 → Δ T w = 0 := by
      intro w h1 h2 hv hk
      have eA : A' = b := by rw [hkA', hk, mul_one]
      have k := copyR (w + b) (by unfold Valid at hv; omega) (by omega)
      rw [eA, Nat.add_sub_cancel] at k
      rw [val w hv, k, sub_self]
    have farL : ∀ w, 0 < w → w < b → Valid l b T w → kA = 1 → Δ T w = 0 := by
      intro w h1 h2 hv hk
      have eA : A = b := by rw [hkA, hk, mul_one]
      rw [val w hv, copyL w h1 h2, eA, sub_self]
    have kA1 : 1 ≤ kA := Nat.pos_of_ne_zero fun e => by
      rw [e, mul_zero] at hkA
      omega
    have kA1' : 1 ≤ kA' := Nat.pos_of_ne_zero fun e => by
      rw [e, mul_zero] at hkA'
      omega
    have count : ∀ j m n : ℕ, j + 1 ≤ m → 1 ≤ n → b * (m + n - 3) < b * j → n = 1 := by
      intro j m n h1 h2 h3
      have := Nat.lt_of_mul_lt_mul_left h3
      omega
    have expand : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → 2 ≤ m + n - 1 →
        b * (m + n - 3) + 2 * b + (if m + n = 2 then b else 0) = b * m + b * n
          - (if m + n = 2 then 0 else b) := by
      intro m n h1 h2 _
      by_cases h : m + n = 2
      · have : m = 1 := by omega
        have : n = 1 := by omega
        subst m n
        simp
        omega
      · rw [ite_eq_right h, ite_eq_right h, ← Nat.mul_add,
          show m + n = (m + n - 3) + 3 by omega, Nat.add_sub_cancel]
        rw [Nat.mul_add]
        omega
    have key : ∀ j m n : ℕ, j + 1 ≤ m → 1 ≤ n → b * m + b * n < b * j + 3 * b → n = 1 := by
      intro j m n h1 h2 h3
      rw [← Nat.mul_add, show b * j + 3 * b = b * (j + 3) by rw [Nat.mul_add]; omega] at h3
      have := Nat.lt_of_mul_lt_mul_left h3
      omega
    unfold Valid at hz
    have hsum : A + T + A' ≤ l := by omega
    by_cases h1 : z < b
    · have e1 : cI h z (z + T) - cI h (z + b) (z + b + T)
          = -∑ j ∈ range (kA - 1), Δ T (z + b + j * b) := by
        have eA : z + b + (kA - 1) * b = z + A := by
          rw [hkA, Nat.sub_one_mul, Nat.mul_comm b kA]
          have := Nat.le_mul_of_pos_left b kA1
          omega
        have t := tele (kA - 1) (z + b) fun j hj => by
          have : (j + 1) * b ≤ (kA - 1) * b := Nat.mul_le_mul_right b hj
          rw [Nat.succ_mul] at this
          unfold Valid
          omega
        rw [eA] at t
        rw [copyL z hz.1 h1, ← t]
        ring
      have hne'' : ∑ j ∈ range (kA - 1), Δ T (z + b + j * b) ≠ 0 := by
        intro e
        refine hne' ?_
        rw [val z hz, e1, e, neg_zero]
      obtain ⟨j, hj, hjne⟩ := exists_ne_zero_of_sum_ne_zero hne''
      have hj' := mem_range.1 hj
      have jb : (j + 1) * b ≤ (kA - 1) * b := Nat.mul_le_mul_right b hj'
      have eA' : (kA - 1) * b + b = A := by
        rw [hkA, Nat.sub_one_mul, Nat.mul_comm b kA]
        have := Nat.le_mul_of_pos_left b kA1
        omega
      rw [Nat.succ_mul] at jb
      refine ⟨z + b + j * b, inner _ (by omega) ?_,
        by rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
          add_zero], hjne⟩
      by_contra hout
      have hv := supp _ _ hjne
      -- the position lies beyond the core only if the right margin is `b`
      have : kA' = 1 := by
        refine key (j + 1) kA kA' (by omega) kA1' ?_
        rw [← hkA, ← hkA', Nat.mul_comm b (j + 1), Nat.succ_mul]
        omega
      exact hjne (farR _ (by omega) (by omega) hv this)
    by_cases h2 : z + T + 2 * b ≤ l
    · exact ⟨z, inner z (by omega) h2, rfl, hne'⟩
    have eA' : (kA' - 1) * b + b = A' := by
      rw [hkA', Nat.sub_one_mul, Nat.mul_comm b kA']
      have := Nat.le_mul_of_pos_left b kA1'
      omega
    have big_z : (kA' - 1) * b < z := by omega
    set w0 := z - (kA' - 1) * b with hw0
    have e1 : cI h z (z + T) - cI h (z + b) (z + b + T)
        = -∑ j ∈ range (kA' - 1), Δ T (w0 + j * b) := by
      have ez : w0 + (kA' - 1) * b = z := by omega
      have t := tele (kA' - 1) w0 fun j hj => by
        have : (j + 1) * b ≤ (kA' - 1) * b := Nat.mul_le_mul_right b hj
        rw [Nat.succ_mul] at this
        unfold Valid
        omega
      rw [ez] at t
      have k := copyR (z + b) (by omega) (by omega)
      rw [show z + b - A' = w0 by omega] at k
      rw [k, ← t]
      ring
    have hne'' : ∑ j ∈ range (kA' - 1), Δ T (w0 + j * b) ≠ 0 := by
      intro e
      refine hne' ?_
      rw [val z hz, e1, e, neg_zero]
    obtain ⟨j, hj, hjne⟩ := exists_ne_zero_of_sum_ne_zero hne''
    have hj' := mem_range.1 hj
    have jb : (j + 1) * b ≤ (kA' - 1) * b := Nat.mul_le_mul_right b hj'
    rw [Nat.succ_mul] at jb
    have wcast : ((w0 + j * b : ℕ) : ZMod b) = z := by
      rw [show (z : ℕ) = w0 + (kA' - 1) * b by omega]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    refine ⟨w0 + j * b, inner _ ?_ (by omega), wcast, hjne⟩
    by_contra hout
    have hv := supp _ _ hjne
    have : kA = 1 := by
      refine key (kA' - 1 - j) kA' kA (by omega) kA1 ?_
      rw [← hkA, ← hkA']
      have e2 : b * (kA' - 1 - j) + j * b + b = A' := by
        rw [Nat.mul_comm b, Nat.sub_mul]
        omega
      omega
    unfold Valid at hv
    exact hjne (farL _ hv.1 (by omega) (supp _ _ hjne) this)
  -- the zero-shift line
  have hZ : LineAll c c l b B Δ := by
    intro T x hT ih hxb hxl hp hend
    have yarm : ∀ p u : ℕ, p ≤ l → yI h (p + u) p = (h.board 0 hreach).arm u (p + u) := by
      intro p u hp
      change _ = armF (SkewExistenceAyb.ent h.xM) l 0 u (p + u)
      rw [armF, ite_eq_left (by omega), show l + u - 0 - (p + u) = l - p by omega]
      rfl
    have T0 : 0 < T := by omega
    have xv : Valid l b T x := by
      unfold Valid
      omega
    set n := max 1 (b - T) with hn
    have ends : ∀ u < n, yI h (x + T + u) (x + T) = yI h (x + b + T + u) (x + b + T) := by
      intro u hu
      rw [yarm _ _ (by omega), yarm _ _ (by omega), periodic _ _ (by omega) (by omega),
        periodic _ _ (by omega) (by omega), show x + b + T + u = x + T + u + b by omega, shiftb]
    have starts : ∀ s < n, s ≤ x → s ≤ x + b →
        yI h x (x - s) = yI h (x + b) (x + b - s) := by
      intro s hs h1 h2
      have e1 := yarm (x - s) s (by omega)
      have e2 := yarm (x + b - s) s (by omega)
      rw [Nat.sub_add_cancel h1] at e1
      rw [Nat.sub_add_cancel h2] at e2
      rw [e1, e2, periodic _ _ (by omega) (by omega), periodic _ _ (by omega) (by omega),
        shiftb]
    have xb : ((x + b : ℕ) : ZMod d) = x := by rw [Nat.cast_add, bd, add_zero]
    have farC : ∀ s, n ≤ s → ∀ z : ℕ, (z : ZMod d) = x → cI h z (z + T + s) = 0 := by
      intro s hs z ez
      rw [Nat.add_assoc]
      exact indiv _ (by omega) (ih _ (by omega)) z (Or.inl (by rwa [ez]))
    have farO : ∀ s, n ≤ s → ∀ z : ℕ, ((z + T : ℕ) : ZMod d) = (x : ZMod d) + T →
        cI h (z - s) (z + T) = 0 := by
      intro s hs z ez
      by_cases hsz : s ≤ z
      swap
      · rw [show z - s = 0 by omega, row0]
      rw [show z + T = z - s + (T + s) by omega]
      refine indiv _ (by omega) (ih _ (by omega)) _ (Or.inr ?_)
      have er : ((z - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
        rw [← ez, ← Nat.cast_add, show z - s + (T + s) = z + T by omega]
      rwa [er]
    have eC : ((x + T : ℕ) : ZMod d) = (x : ZMod d) + T := by rw [Nat.cast_add]
    have eO : ((x + b + T : ℕ) : ZMod d) = (x : ZMod d) + T := by rw [Nat.cast_add, xb]
    have longC : ∀ s, 0 < s → cI h x (x + T + s) = cI h (x + b) (x + b + T + s) := by
      intro s hs
      by_cases hv : x + b + (T + s) < l
      · have z : Δ (T + s) x = 0 := (ih _ (by omega)).zero _ (Or.inl hp)
        rw [hΔ, diffZ_valid h ⟨by omega, hv⟩, ← Nat.add_assoc, ← Nat.add_assoc] at z
        exact sub_eq_zero.1 z
      rw [col0 (x + b) _ (by omega), Nat.add_assoc,
        indiv _ (by omega) (ih _ (by omega)) x (Or.inl hp)]
    have longO : ∀ s, 0 < s → cI h (x - s) (x + T) = cI h (x + b - s) (x + b + T) := by
      intro s hs
      by_cases hs' : b - T ≤ s
      · have e1 : cI h (x - s) (x + T) = 0 := by
          by_cases hsz : s ≤ x
          swap
          · rw [show x - s = 0 by omega, row0]
          rw [show x + T = x - s + (T + s) by omega]
          refine indiv _ (by omega) (ih _ (by omega)) _ (Or.inr ?_)
          have er : ((x - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
            rw [← eC, ← Nat.cast_add, show x - s + (T + s) = x + T by omega]
          rwa [er]
        have e2 : cI h (x + b - s) (x + b + T) = 0 := by
          by_cases hsz : s ≤ x + b
          swap
          · rw [show x + b - s = 0 by omega, row0]
          rw [show x + b + T = x + b - s + (T + s) by omega]
          refine indiv _ (by omega) (ih _ (by omega)) _ (Or.inr ?_)
          have er : ((x + b - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
            rw [← eO, ← Nat.cast_add, show x + b - s + (T + s) = x + b + T by omega]
          rwa [er]
        rw [e1, e2]
      have hv : Valid l b (T + s) (x - s) := by
        unfold Valid
        omega
      have z : Δ (T + s) (x - s) = 0 := by
        refine (ih _ (by omega)).zero _ (Or.inr ?_)
        have er : ((x - s : ℕ) : ZMod d) + ((T + s : ℕ) : ZMod d) = (x : ZMod d) + T := by
          rw [← eC, ← Nat.cast_add, show x - s + (T + s) = x + T by omega]
        rwa [er]
      rw [hΔ, diffZ_valid h hv, show x - s + (T + s) = x + T by omega,
        show x - s + b = x + b - s by omega,
        show x + b - s + (T + s) = x + b + T by omega] at z
      exact sub_eq_zero.1 z
    have key := zero_line_trunc h hreach (x := x) (x' := x + b) (n := n) T0 (by omega)
      (by omega) (by omega) ends starts longC longO (fun s hs => farC s hs x rfl)
      (fun s hs => farO s hs x eC)
    have d0 : yI h x x = B x := by
      have e := yarm x 0 (by omega)
      rw [Nat.add_zero] at e
      rw [e, periodic _ _ (by omega) (by omega), L.leading, map_natCast]
    have dT : yI h (x + T) (x + T) = -B ((c : ZMod d) - T - x) := by
      have e := yarm (x + T) 0 (by omega)
      rw [Nat.add_zero] at e
      rw [e, periodic _ _ (by omega) (by omega), L.leading, map_natCast, Nat.cast_add, sub_sub,
        add_comm (T : ZMod d), L.refl, neg_neg]
    rw [d0, dT] at key
    rw [hΔ, diffZ_valid h xv]
    linear_combination key
  -- the descent at `d`
  have base : ∀ T, c < T → CompAt d c Δ T := by
    intro T hT
    refine Short.compared_all (U := l + 1) L hdb' (by omega) hlc hl supp low₁ low₂ step₁ step₂
      hZ (Tm := Tm) rep
      (fun T hT' z hne' => ?high)
      (fun T y => cI h y (y + T)) (fun T y hv => Short.diffZ_valid h hv)
      (fun T h1 h2 h3 h4 => ?twin) T hT
    case high => exact absurd (big T z hne') (by omega)
    have hρd := Nat.mod_lt c hd0
    have ρc : ((c % d : ℕ) : ZMod d) = c := ZMod.natCast_mod c d
    set ρ := c % d with hρ
    obtain ⟨m1, m2⟩ := margins h3
    have dA : (A : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hdb.trans hA)
    have twoc : (c : ZMod d) + c = 0 := by
      rw [← ρc, ← Nat.cast_add, ← two_mul, h3, ZMod.natCast_self]
    have hTc : c + d ≤ T := by
      have m : c ≡ T [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).1 h4.symm
      have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 m)
      omega
    -- a start `y₁ ≡ A - c` mod `b` whose entry crosses the cut near the closing end
    obtain ⟨y1, y1l, y1u, y1v, lt01, y1m⟩ : ∃ y1 : ℕ, l - A' - T < y1 ∧ y1 ≤ l - A' ∧
        y1 + T + b ≤ l ∧ A - ρ < y1 ∧ y1 % b = (A - ρ) % b := by
      by_cases hT2 : b ≤ T
      swap
      · refine ⟨l - A' - c - ρ, by omega, by omega, by omega, by omega,
          (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_⟩
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega : ρ ≤ A),
          castQ A' hA' (by omega), (ZMod.natCast_eq_zero_iff _ _).2 hA]
        ring
      set top := min (l - A') (l - b - T) with htop
      have r1 := Nat.mod_lt (top + b - (A - ρ) % b) hb0
      have r2 := Nat.mod_lt (A - ρ) hb0
      have gap : b ≤ min T (A' - b) := by omega
      refine ⟨top - (top + b - (A - ρ) % b) % b, by omega, by omega, by omega, by omega, ?_⟩
      have key : top - (top + b - (A - ρ) % b) % b + b
          = (A - ρ) % b + b * ((top + b - (A - ρ) % b) / b) := by
        have := Nat.div_add_mod (top + b - (A - ρ) % b) b
        omega
      have := congrArg (· % b) key
      simpa only [Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' lt01.le).1 y1m.symm
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => by
      rw [e, mul_zero] at hk
      omega
    have e1 : A - ρ + k * b = y1 := by
      rw [mul_comm]
      omega
    refine ⟨A - ρ, k, hk0, by omega, by omega, ?_, ?_⟩
    · rw [Nat.cast_sub (by omega), dA, ρc]
      linear_combination -twoc
    · have z : ∀ (c' y : ℕ), IsCut F₀ c' → y ≤ c' → c' < y + T → y + T ≤ l →
          cI h y (y + T) = 0 := fun c' y hc' a1 a2 a3 =>
        cM_eq_zero_of_cut h.left h.span_left hc' a1 a2 a3
      rw [e1, z (A - 1) _ cutA (by omega) (by omega) (by omega),
        z (l - A') _ cutQ (by omega) (by omega) (by omega)]
  -- the growth
  have refl : ∀ i < b, ∀ w : ZMod b, F i ((c : ZMod b) + i - w) = -F i w := by
    intro i hi w
    set j := b + (w - (b : ZMod b)).val with hj
    have j1 : b ≤ j := Nat.le_add_right _ _
    have j2 : j < b + b := Nat.add_lt_add_left (ZMod.val_lt _) _
    have jw : (j : ZMod b) = w := by
      rw [hj, Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have e := (h.board 0 hreach).arm_skew (u := i) (i := l + i - j) (j := j)
      (by change l + i - j + j + 0 = l + i; omega)
    rw [periodic _ _ (by omega) (by omega), periodic _ _ (by omega) (by omega),
      Nat.cast_sub (by omega), Nat.cast_add, hlc, jw] at e
    exact e
  -- the identity at every grid
  have ordΔ : ∀ {D : ℕ} (hDb : D ∣ b),
      (∀ R z : ℕ, c < R → (z : ZMod D) ≠ 0 → Δ R z = 0) →
      (∀ R z : ℕ, c < R → (z : ZMod D) ≠ 0 → Short.flip l b Δ R z = 0) →
      Short.Ordered c hDb l c (l + 1) F Δ ∧
        Short.Ordered c hDb l c (l + 1) F (Short.flip l b Δ) := by
    intro D hDb level levelf
    constructor
    · intro T x r hT hx _ hq
      have hx' := hx
      unfold Short.Id at hx'
      refine ordered_of_tail h hreach periodic stripL (by omega) hx.1 hx.2 r fun u a1 a2 a3 => ?_
      have sb := Short.upShift_le r
      have hp' : ((x + upShift r : ℕ) : ZMod D) ≠ 0 := by rwa [castS hDb]
      have z0 := tail₁ hDb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp'
        fun z' _ _ hz => level _ _ (by omega) hz
      rw [z0, mul_zero]
    · intro T x r hT hx _ hq
      have hx' := hx
      unfold Short.Id at hx'
      have key := ordered_of_tail (F := fun u r => -F u r) h.rot (reach_rot hreach) rper stripR
        (T := T) (x := x) (by omega) hx.1 hx.2 r fun u a1 a2 a3 => by
          have sb := Short.upShift_le r
          have hp' : ((x + upShift r : ℕ) : ZMod D) ≠ 0 := by rwa [castS hDb]
          have z0 := tail₂ hDb (x + upShift r) (T + u) (by omega) (by omega) (by omega) hp'
            fun z' _ _ hz => levelf _ _ (by omega) hz
          rw [z0, mul_zero]
      rwa [rotsum] at key
  -- the comparison at every grid
  have grid : ∀ {D : ℕ}, Grid c d F D → ∀ R z : ℕ, c < R → Δ R z ≠ 0 →
      (z : ZMod D) = 0 ∧ (R : ZMod D) = c := by
    intro D hD
    induction hD with
    | base => exact fun R z hR hne' => base R hR z hne'
    | @succ D E hD s ih =>
      obtain ⟨hdD, hDb⟩ := hD.dvd (hdb := hdb)
      have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDb hb0
      have hDleb : D ≤ b := Nat.le_of_dvd hb0 hDb
      have level : ∀ R z : ℕ, c < R → (z : ZMod D) ≠ 0 → Δ R z = 0 := by
        intro R z hR hz
        by_contra h0
        exact hz (ih R z hR h0).1
      have levelf : ∀ R z : ℕ, c < R → (z : ZMod D) ≠ 0 → Short.flip l b Δ R z = 0 := by
        intro R z hR hz
        by_contra h0
        have hy := Short.flip_supp h0
        rw [Short.flip_valid hy] at h0
        obtain ⟨a1, a2⟩ := ih R _ hR h0
        rw [Short.cast_flip hDb hlc hy] at a1
        exact hz (by linear_combination -a1 - a2)
      obtain ⟨o1, o2⟩ := ordΔ hDb level levelf
      have far : ∀ R z : ℕ, c < R → Δ R z ≠ 0 → D + c ≤ R := by
        intro R z hR hne'
        have e := (ih R z hR hne').2
        rw [CharP.natCast_eq_natCast (ZMod D) D] at e
        have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hR.le).1 e.symm)
        omega
      have g1 := Short.growth_short (τ := c) (θ := c) (κ := c) (Tm := Tm) s o1 supp le_rfl le_rfl
        (by omega) (fun i hi w => refl i (by omega) w)
        (fun R z hR h0 => (ih R z hR h0).1) big rep
      have g2 := Short.growth_short (τ := c) (θ := c) (κ := c) (Tm := Tm)
        (Δ := Short.flip l b Δ) s o2 (fun _ _ => Short.flip_supp) le_rfl le_rfl (by omega)
        (fun i hi w => refl i (by omega) w)
        (fun R z hR h0 => by
          have hy := Short.flip_supp h0
          rw [Short.flip_valid hy] at h0
          obtain ⟨a1, a2⟩ := ih R _ hR h0
          rw [Short.cast_flip hDb hlc hy] at a1
          linear_combination -a1 - a2)
        (fun R z h0 => by
          have hy := Short.flip_supp h0
          rw [Short.flip_valid hy] at h0
          exact big R _ h0) (rep.flip hb0 hlc)
      intro R z hR hne'
      have hz := supp _ _ hne'
      have x0 := g1 R z (far R z hR hne') hne'
      have xe := g2 R (l - b - R - z) (far R z hR hne') (by rwa [Short.flip_flip hz])
      rw [Short.cast_flip s.dvd_right hlc hz, x0, sub_zero, sub_eq_zero] at xe
      exact ⟨x0, xe.symm⟩
  intro T y hT hy hyl hne
  refine grid hD T y hT ?_
  rw [hΔ, Short.diffZ_valid h ⟨hy, hyl⟩]
  exact sub_ne_zero.2 hne

end Short

/-- **No item of intermediate width in the end strip.**  If the translated differences of reach
above `c` need their start on `b`, then no positive item of width in `[b, b + c]` opens at
`1 <= a < b`: its extreme is nonzero, private, and equal to its translate across the cut before
`A`.  The width `b + c` of an aligned leaf occurs only at a start on `b`, hence not there. -/
theorem no_item_of_width_b [NeZero b] (h : Coequal F₀ G l) (hcb : c < b)
    (compare : ∀ T y : ℕ, c < T → 0 < y → y + b + T < l →
      cI h y (y + T) ≠ cI h (y + b) (y + b + T) → (y : ZMod b) = 0)
    {A : ℕ} (cutA : IsCut F₀ (A - 1)) (hA : b ∣ A) (hbA : b ≤ A) (hl : A + 2 * b + c ≤ l)
    {a e : ℕ} (item : IsPositiveItem (wordX F₀) (wordY F₀) a e) (ha : a < b)
    (hbw : b ≤ e - a) (hw : e - a ≤ b + c) : False := by
  have hb0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have a1 := item.one_le
  have ae := item.lt
  have el : e < span F₀ := by
    rw [h.span_left]
    omega
  obtain ⟨E, hE⟩ := exists_itemOf h.left item el
  have ne := hE.extreme_ne_zero h.left h.span_left
  set w := e - a with hwdef
  change cI h a (a + w) ≠ 0 at ne
  obtain ⟨k, hk⟩ := hA
  have k1 : 1 ≤ k := Nat.pos_of_ne_zero fun e0 => by
    rw [e0, mul_zero] at hk
    omega
  have top : a + (k - 1) * b = A - b + a := by
    rw [hk, Nat.sub_one_mul, Nat.mul_comm b k]
    have := Nat.le_mul_of_pos_left b k1
    omega
  have chain : ∀ j, j ≤ k - 1 → cI h a (a + w) = cI h (a + j * b) (a + j * b + w) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have jb : (j + 1) * b ≤ (k - 1) * b := Nat.mul_le_mul_right b hj
      rw [Nat.succ_mul] at jb
      rw [ih (by omega), Nat.succ_mul, ← Nat.add_assoc]
      by_contra hne
      have h0 := compare w (a + j * b) (by omega) (by omega) (by omega) hne
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at h0
      exact absurd (Nat.le_of_dvd a1 ((ZMod.natCast_eq_zero_iff _ _).1 h0)) (by omega)
  have zero : cI h (A - b + a) (A - b + a + w) = 0 :=
    cM_eq_zero_of_cut h.left h.span_left cutA (by omega) (by omega) (by omega)
  refine ne ?_
  rw [chain (k - 1) le_rfl, top, zero]

/-- The items of the end word opening before `b` are shorter than `b`. -/
theorem end_items_short [NeZero b] (h : Coequal F₀ G l) (hcb : c < b)
    (compare : ∀ T y : ℕ, c < T → 0 < y → y + b + T < l →
      cI h y (y + T) ≠ cI h (y + b) (y + b + T) → (y : ZMod b) = 0)
    {A K : ℕ} {E : Diagram} (hI : ItemOf F₀ A K E) (hn : b ≤ K)
    (hU : ∀ k < b, uA hI.connected k = uA h.left k)
    (width : ∀ a e, IsPositiveItem (wordX E) (wordY E) a e → a < b → e < K → e - a ≤ b + c)
    (hA : b ∣ A) (hbA : b ≤ A) (hl : A + 2 * b + c ≤ l) :
    ∀ a e, IsPositiveItem (wordX E) (wordY E) a e → a < b → e < K → e - a ≤ b - 1 := by
  intro a e item ha he
  have hAK : A + K < l := h.span_left ▸ hI.lt_span
  have itemF := ((items_of_strip h.left h.span_left hI.connected hI.span_eq (by omega) hn hU
    ha).2 item he).1
  by_contra hlong
  exact no_item_of_width_b h hcb compare hI.cut_left hA hbA hl itemF ha (by omega)
    (width a e item ha he)

/-- **The copy of the end strip at every positive reach**, the source of the pass `T <= c`. -/
theorem end_copy_all_reaches [NeZero b] (h : Coequal F₀ G l) (hcb : c < b)
    (compare : ∀ T y : ℕ, c < T → 0 < y → y + b + T < l →
      cI h y (y + T) ≠ cI h (y + b) (y + b + T) → (y : ZMod b) = 0)
    {A K : ℕ} {E : Diagram} (hI : ItemOf F₀ A K E) (hn : b ≤ K)
    (hU : ∀ k < b, uA hI.connected k = uA h.left k)
    (hUt : ∀ k < b, uA (isConnectedSkew_rotate hI.connected) k
      = uA (isConnectedSkew_rotate h.left) k)
    (width : ∀ a e, IsPositiveItem (wordX E) (wordY E) a e → a < b → e < K → e - a ≤ b + c)
    (hA : b ∣ A) (hbA : b ≤ A) (hl : A + 2 * b + c ≤ l)
    {x T : ℕ} (hx : 0 < x) (hxb : x < b) (hT : 0 < T) (hxT : A + x + T ≤ l) :
    cI h x (x + T) = cI h (A + x) (A + x + T) :=
  first_strip_copy_all h.left h.span_left hI hn hU hUt
    (end_items_short h hcb compare hI hn hU width hA hbA hl) hx hxb hT (by omega) hxT

namespace Short

/-- **The end copies at every reach, from the pass above `c`**: for `c < b`, items at both ends and
grids reaching `b`, the strip of length `b` copies by `A` at every positive reach, so the pass at
`T <= c` has its copies. -/
theorem end_copies_of_items [NeZero d] [NeZero b] {hdb : d ∣ b}
    {B : ZMod d → HField} (L : ListsZero hdb B F c) (hdb' : d < b) (hcb : c < b)
    (h : Coequal F₀ G l)
    (hreach : ∀ i j, i + j + 0 < l → SkewExistenceAyb.ent h.xM i j = 0)
    (hlc : (l : ZMod b) = c) (hl : 8 * b + 2 * c ≤ l)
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
    (hA : b ∣ A) (hA' : b ∣ A') (hbA : b ≤ A) (hbA' : b ≤ A') (h2A : 2 * A + A' ≤ l) (h2A' : A + 2
        * A' ≤ l)
    (margins : 2 * (c % d) = d → 2 * b ≤ A ∧ 2 * b ≤ A')
    (hD : Grid c d F b) (hsize : A + 2 * b + c ≤ l) :
    ∀ x T : ℕ, 0 < x → x < b → 0 < T → A + x + T ≤ l →
      cI h x (x + T) = cI h (A + x) (A + x + T) := by
  have pass := first_pass L hdb' hcb h hreach hlc hl periodic (A := A) (A' := A')
    hI.cut_left hI'.cut_left
    (fun _ _ h1 h2 h3 => strip_entry_eq_zero h.left h.span_left hI hn hU width h1 h2 h3)
    (fun _ _ h1 h2 h3 =>
      strip_entry_eq_zero h.rot.left h.rot.span_left hI' hn' hU' width' h1 h2 h3)
    (fun y T h1 h2 h3 h4 => by
      have k := first_strip_copy_all h.left h.span_left hI hn hU hUt width (x := y) (T := T)
        h2 h3 (by omega) (by omega) (by omega)
      unfold cI
      rw [Nat.add_comm y A]
      exact k)
    (fun y T h1 h2 h3 h4 => by
      have k := first_strip_copy_all h.rot.left h.rot.span_left hI' hn' hU' hUt' width'
        (x := y) (T := T) h2 h3 (by omega) (by omega) (by omega)
      unfold cI
      rw [Nat.add_comm y A']
      exact k)
    hA hA' hbA hbA' h2A h2A' margins hD
  intro x T hx hxb hT hxT
  exact end_copy_all_reaches h hcb (fun T y h1 h2 h3 h4 => (pass T y h1 h2 h3 h4).1) hI hn hU hUt
    width hA hbA hsize hx hxb hT hxT

end Short

end SkewExistenceAyb.Tests
