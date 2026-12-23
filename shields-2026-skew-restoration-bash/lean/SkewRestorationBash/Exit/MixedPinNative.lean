/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedPinFlags
import SkewRestorationBash.Exit.MixedLiveCandidate
import SkewRestorationBash.Exit.MixedHeadWeight
import SkewRestorationBash.MixedCalibratedChart

/-!
# The native flag data of an all-live mixed mate, from the pin-level data

`mixed_native_of_pin_flags` converts the pin-level conclusions `MixedLivePinCaps` at every live pin
(`mixed_pin_flags_consistent`) into the integer flag data of the marked return: the half-turn
`turn`, the flags `XU`, `YU` of the live component with its candidate zero
`insert t' (XU.erase s')`, and the words of the pin windows and of the two caps in terms of them.
The cap boards are not used: the heights of the cap flags come from the heights of the closed
flags of the heads, and the contacts, the flag profile and the cap contact come from
`mixed_live_candidate` and `mixed_mark_flags_of_cap_moves`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- Prefix count after deleting a member. -/
theorem card_prefix_erase_int {S : Finset ℤ} {a : ℤ} (ha : a ∈ S) (k : ℤ) :
    (((S.erase a).filter (· ≤ k)).card : ℤ) =
      (S.filter (· ≤ k)).card - (if a ≤ k then 1 else 0) := by
  rw [Finset.filter_erase]
  by_cases hak : a ≤ k
  · have hm : a ∈ S.filter (· ≤ k) := Finset.mem_filter.mpr ⟨ha, hak⟩
    simp only [Finset.card_erase_of_mem hm, Nat.cast_sub (Finset.card_pos.mpr ⟨a, hm⟩),
      Nat.cast_one, ite_eq_left hak]
  · have hm : a ∉ S.filter (· ≤ k) := fun h ↦ hak (Finset.mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem hm, ite_eq_right hak, sub_zero]

/-- Prefix count after inserting a new member. -/
theorem card_prefix_insert_int {S : Finset ℤ} {u : ℤ} (hu : u ∉ S) (k : ℤ) :
    (((insert u S).filter (· ≤ k)).card : ℤ) =
      (S.filter (· ≤ k)).card + (if u ≤ k then 1 else 0) := by
  rw [Finset.filter_insert]
  by_cases huk : u ≤ k
  · have hm : u ∉ S.filter (· ≤ k) := fun h ↦ hu (Finset.mem_filter.mp h).1
    simp only [huk, if_true, Finset.card_insert_of_notMem hm, Nat.cast_add, Nat.cast_one]
  · simp [huk]

/-- A deleting cap (column zero and one row removed) of a head whose flag height is positive on
`[0, a)` has nonnegative height. -/
theorem height_deleting_cap {X Y : Finset ℤ} {a : ℤ} (ha : a ∈ X) (ha0 : 0 ≤ a) (h0 : (0 : ℤ) ∈ Y)
    (hnn : ∀ k, 0 ≤ height X Y k) (hpos : ∀ k, 0 ≤ k → k < a → 1 ≤ height X Y k) (k : ℤ) :
    0 ≤ height (X.erase a) (Y.erase 0) k := by
  unfold SkewRibbonPeriod.height
  rw [card_prefix_erase_int ha, card_prefix_erase_int h0]
  have hk := hnn k
  unfold SkewRibbonPeriod.height at hk
  by_cases hk0 : 0 ≤ k
  · by_cases hak : a ≤ k
    · simp only [hak, hk0, if_true]
      omega
    · have := hpos k hk0 (by omega)
      unfold SkewRibbonPeriod.height at this
      simp only [hak, hk0, if_true, if_false]
      omega
  · have hak : ¬ a ≤ k := by omega
    simp only [hak, hk0, if_false]
    omega

/-- A keeping cap (column zero replaced by a positive column `u`) of a head whose flag height is
positive on `[0, u)` has nonnegative height. -/
theorem height_keeping_cap {X Y : Finset ℤ} {u : ℤ} (hu0 : 0 < u) (hu : u ∉ Y) (h0 : (0 : ℤ) ∈ Y)
    (hnn : ∀ k, 0 ≤ height X Y k) (hpos : ∀ k, 0 ≤ k → k < u → 1 ≤ height X Y k) (k : ℤ) :
    0 ≤ height X (insert u (Y.erase 0)) k := by
  have hu' : u ∉ Y.erase 0 := fun h => hu (Finset.mem_of_mem_erase h)
  unfold SkewRibbonPeriod.height
  rw [card_prefix_insert_int hu', card_prefix_erase_int h0]
  have hk := hnn k
  unfold SkewRibbonPeriod.height at hk
  by_cases hk0 : 0 ≤ k
  · by_cases huk : u ≤ k
    · simp only [huk, hk0, if_true]
      omega
    · have := hpos k hk0 (by omega)
      unfold SkewRibbonPeriod.height at this
      simp only [huk, hk0, if_true, if_false]
      omega
  · have huk : ¬ u ≤ k := by omega
    simp only [huk, hk0, if_false]
    omega

/-- The half-turn reflection of integer flags from the reflection of natural flags. -/
theorem reflect_castFlags {A B : Finset ℕ} {w : ℕ} (hA : ∀ x ∈ A, x ≤ w) (hB : ∀ y ∈ B, y ≤ w)
    (h : ∀ k : ℕ, k ≤ w → (k ∈ B ↔ w - k ∈ A)) :
    mixedReflectFlags (w : ℤ) (castFlags A) = castFlags B := by
  ext z
  rw [mem_mixedReflectFlags]
  constructor
  · intro hz
    obtain ⟨n, hn, e⟩ := Finset.mem_image.mp hz
    have hnw := hA n hn
    have hk : ((w - n : ℕ) : ℤ) = z := by
      rw [Nat.cast_sub hnw]; omega
    rw [← hk]
    refine mem_castFlags.mpr ((h (w - n) (Nat.sub_le _ _)).mpr ?_)
    rwa [Nat.sub_sub_self hnw]
  · intro hz
    obtain ⟨k, hk, e⟩ := Finset.mem_image.mp hz
    have hkw := hB k hk
    have hmem := (h k hkw).mp hk
    have : (w : ℤ) - z = ((w - k : ℕ) : ℤ) := by
      rw [Nat.cast_sub hkw]; omega
    rw [this]
    exact mem_castFlags.mpr hmem

/-- The weight of the closed flags of the mark is its area. -/
theorem mixedFlagWeight_betaXY {W : Diagram} (hW : IsConnectedSkew W) :
    mixedFlagWeight (betaX W) (betaY W) = (W.card : ℤ) := by
  let P := (cellProfile W).2
  change (∑ i ∈ Finset.univ.image P.xi, i) - (∑ i ∈ Finset.univ.image P.zeta, i) = _
  rw [Finset.sum_image (fun a _ b _ h => P.xi_strictAnti.injective h),
    Finset.sum_image (fun a _ b _ h => P.zeta_strictAnti.injective h),
    ← Finset.sum_sub_distrib, SkewRibbonPeriod.card_eq_sum_rows hW, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => P.xi_sub_zeta i

/-- **The native flag data of an all-live mixed mate from the pin-level data.**  The window words and
the cap flags are those of the readings `mixedCalibratedRead H σ`; the mark is `W` with `t < s`; the
caps `(rc σ, Cc σ)` have paired weight `2 area(W) - s + t - w` in total.  At every live pin the heads
carry the pin-level data `MixedLivePinCaps`.  The conclusion is the inner statement of
`MixedAllLiveNative`. -/
theorem mixed_native_of_pin_flags {W H : Diagram} {w p M : ℕ} {s t : ℤ} (hsource : t < s)
    (hWc : IsConnectedSkew W) (hH : IsConnectedSkew H) (hsp : SkewGluing.span H = M * p + w)
    (hM : 2 ≤ M) (Cc rc : Bool → Finset ℕ)
    (hcb : ∀ σ, (∀ x ∈ rc σ, 1 ≤ x ∧ x ≤ w) ∧ (∀ y ∈ Cc σ, 1 ≤ y ∧ y ≤ w))
    (hcw : ∀ σ (x : ℕ), 1 ≤ x → x ≤ w →
      (Xw (mixedCalibratedRead H σ) (x : ℤ) = 1 ↔ x ∈ rc σ) ∧
        (Yw (mixedCalibratedRead H σ) (x : ℤ) = 1 ↔ x ∈ Cc σ))
    (hpin : ∀ j, 0 < j → j < M → MixedLivePinCaps W H w p Cc rc j)
    (hweight : mixedFlagWeight (castFlags (rc false)) (castFlags (Cc false)) +
      mixedFlagWeight (castFlags (rc true)) (castFlags (Cc true)) =
        2 * (W.card : ℤ) - s + t - (w : ℤ)) :
    ∃ (turn : Bool) (XU YU : Finset ℤ) (t' s' : ℤ) (Cd : Finset ℤ),
      s' ∈ XU ∧ t' ∉ XU ∧ t' < s' ∧ s' ≤ (w : ℤ) ∧ 0 ≤ t' ∧
      MixedMarkedFlagProfile XU YU (w : ℤ) ∧
      ((s' = (w : ℤ) ∧ Cd = mixedReflectFlags (w : ℤ) (insert t' (XU.erase s'))) ∨
        (s' < (w : ℤ) ∧ (w : ℤ) ∈ insert t' (XU.erase s') ∧
          Cd = insert ((w : ℤ) - s')
            ((mixedReflectFlags (w : ℤ) (insert t' (XU.erase s'))).erase 0))) ∧
      (∀ j : ℕ, 0 < j → j < M → ∀ x : ℕ, x ≤ w →
        (Xw (mixedCalibratedRead H turn) ((j * p + x : ℕ) : ℤ) = 1 ↔
            (x : ℤ) ∈ mixedReflectFlags (w : ℤ) YU) ∧
          (Yw (mixedCalibratedRead H turn) ((j * p + x : ℕ) : ℤ) = 1 ↔
            (x : ℤ) ∈ mixedReflectFlags (w : ℤ) XU)) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ w →
        (Xw (mixedCalibratedRead H turn) (x : ℤ) = 1 ↔
            (x : ℤ) ∈ mixedReflectFlags (w : ℤ) YU) ∧
          (Yw (mixedCalibratedRead H turn) (x : ℤ) = 1 ↔ (x : ℤ) ∈ Cd)) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ w →
        (Xw (rotate (mixedCalibratedRead H turn)) (x : ℤ) = 1 ↔
            (x : ℤ) ∈ (insert t' (XU.erase s')).erase t') ∧
          (Yw (rotate (mixedCalibratedRead H turn)) (x : ℤ) = 1 ↔ (x : ℤ) ∈ YU.erase 0)) := by
  classical
  have h0Cc : ∀ σ, 0 ∉ Cc σ := fun σ h => by have := ((hcb σ).2 0 h).1; omega
  obtain ⟨XN, YN, τ, a, u, hcard, hrng, hwin, hturn, ⟨hc1, haX, hanr, hr1, hu, hc2, hr2⟩, harea,
    hh0, hhpos⟩ := mixed_pin_flags_consistent hWc hH hsp hM Cc rc h0Cc hpin
  have hw0 : 0 ≤ (w : ℤ) := Int.natCast_nonneg w
  -- the reflections of the closed flags
  have hrefY : ∀ σ, mixedReflectFlags (w : ℤ) (castFlags (YN σ)) = castFlags (XN (!σ)) :=
    fun σ => reflect_castFlags (hrng σ).2.1 (hrng (!σ)).1 fun k hk => ((hturn σ k hk).1)
  have hrefX : ∀ σ, mixedReflectFlags (w : ℤ) (castFlags (XN σ)) = castFlags (YN (!σ)) :=
    fun σ => reflect_castFlags (hrng σ).1 (hrng (!σ)).2.1 fun k hk => ((hturn σ k hk).2)
  have hcardU : (castFlags (XN τ)).card = (castFlags (YN τ)).card := by
    rw [card_castFlags, card_castFlags, (hcard τ).1, (hcard τ).2]
  have hxU : ∀ i ∈ castFlags (XN τ), 0 ≤ i ∧ i ≤ (w : ℤ) := by
    intro i hi
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨Int.natCast_nonneg n, by exact_mod_cast (hrng τ).1 n hn⟩
  have hyU : ∀ i ∈ castFlags (YN τ), 0 ≤ i ∧ i ≤ (w : ℤ) := by
    intro i hi
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨Int.natCast_nonneg n, by exact_mod_cast (hrng τ).2.1 n hn⟩
  have h0Y : (0 : ℤ) ∈ castFlags (YN τ) := by
    have := (mem_castFlags (S := YN τ) (x := 0)).mpr (hrng τ).2.2.2
    simpa using this
  have hcastE0 : castFlags ((YN τ).erase 0) = (castFlags (YN τ)).erase 0 := by
    have := castFlags_erase (YN τ) 0
    simpa using this
  have hcastE0' : castFlags ((YN (!τ)).erase 0) = (castFlags (YN (!τ))).erase 0 := by
    have := castFlags_erase (YN (!τ)) 0
    simpa using this
  have ha_w : a ≤ w := (hrng τ).1 a haX
  have hu_pos : 1 ≤ u := by
    have : u ∈ Cc (!τ) := by rw [hc2]; exact Finset.mem_insert_self _ _
    exact ((hcb (!τ)).2 u this).1
  have hu_w : u ≤ w := by
    have : u ∈ Cc (!τ) := by rw [hc2]; exact Finset.mem_insert_self _ _
    exact ((hcb (!τ)).2 u this).2
  -- the cap flags
  have hL : castFlags (rc τ) = (castFlags (XN τ)).erase (a : ℤ) := by rw [hr1, castFlags_erase]
  have hI : castFlags (Cc τ) = (castFlags (YN τ)).erase 0 := by rw [hc1, hcastE0]
  have hR : castFlags (rc (!τ)) = mixedReflectFlags (w : ℤ) (castFlags (YN τ)) := by
    rw [hr2, hrefY]
  have hC : castFlags (Cc (!τ)) =
      insert (u : ℤ) ((mixedReflectFlags (w : ℤ) (castFlags (XN τ))).erase 0) := by
    rw [hc2, castFlags_insert, hrefX, hcastE0']
  have hdel : MixedCapDeletes (castFlags (XN τ)) (castFlags (YN τ)) (castFlags (rc τ))
      (castFlags (Cc τ)) :=
    ⟨h0Y, hI, ⟨(a : ℤ), mem_castFlags.mpr haX, hL⟩⟩
  have h0refl : (0 : ℤ) ∈ mixedReflectFlags (w : ℤ) (castFlags (XN τ)) := by
    rw [hrefX]
    have := (mem_castFlags (S := YN (!τ)) (x := 0)).mpr (hrng (!τ)).2.2.2
    simpa using this
  have hukeep : (u : ℤ) ∉ mixedReflectFlags (w : ℤ) (castFlags (XN τ)) := by
    rw [hrefX]; exact fun h => hu (mem_castFlags.mp h)
  have hkeep : MixedCapKeepsRows (mixedReflectFlags (w : ℤ) (castFlags (YN τ)))
      (mixedReflectFlags (w : ℤ) (castFlags (XN τ))) (castFlags (rc (!τ)))
      (castFlags (Cc (!τ))) :=
    ⟨hR, Or.inr ⟨h0refl, (u : ℤ), by rw [hC]; exact Finset.mem_insert_self _ _,
      by exact_mod_cast hu_pos, hukeep, hC⟩⟩
  have hbC : ∀ i ∈ castFlags (Cc (!τ)), 0 ≤ i ∧ i ≤ (w : ℤ) := by
    intro i hi
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨Int.natCast_nonneg n, by exact_mod_cast ((hcb (!τ)).2 n hn).2⟩
  have hc0 : (0 : ℤ) ∉ castFlags (Cc (!τ)) := fun h => h0Cc (!τ) (mem_castFlags.mp (by simpa using h))
  -- heights of the caps
  have hposτ : ∀ k, 0 ≤ k → k < (w : ℤ) → 1 ≤ height (castFlags (XN τ)) (castFlags (YN τ)) k :=
    hhpos τ
  have hHL : ∀ k, 0 ≤ height (castFlags (rc τ)) (castFlags (Cc τ)) k := by
    intro k
    rw [hL, hI]
    exact height_deleting_cap (mem_castFlags.mpr haX) (Int.natCast_nonneg a) h0Y (hh0 τ)
      (fun k hk0 hk1 => hposτ k hk0 (lt_of_lt_of_le hk1 (by exact_mod_cast ha_w))) k
  have hHR : ∀ k, 0 ≤ height (castFlags (rc (!τ))) (castFlags (Cc (!τ))) k := by
    intro k
    have hR' : castFlags (rc (!τ)) = castFlags (XN (!τ)) := by rw [hr2]
    have hC' : castFlags (Cc (!τ)) = insert (u : ℤ) ((castFlags (YN (!τ))).erase 0) := by
      rw [hc2, castFlags_insert, hcastE0']
    rw [hR', hC']
    exact height_keeping_cap (by exact_mod_cast hu_pos) (fun h => hu (mem_castFlags.mp h))
      (by have := (mem_castFlags (S := YN (!τ)) (x := 0)).mpr (hrng (!τ)).2.2.2; simpa using this)
      (hh0 (!τ)) (fun k hk0 hk1 => hhpos (!τ) k hk0
        (lt_of_lt_of_le hk1 (by exact_mod_cast hu_w))) k
  -- the paired weight
  have hwU : mixedFlagWeight (castFlags (XN τ)) (castFlags (YN τ)) = (W.card : ℤ) := by
    unfold mixedFlagWeight
    rw [sum_castFlags, sum_castFlags]
    exact harea τ
  have hwtτ : mixedFlagWeight (castFlags (rc τ)) (castFlags (Cc τ)) +
      mixedFlagWeight (castFlags (rc (!τ))) (castFlags (Cc (!τ))) =
        2 * (W.card : ℤ) - s + t - (w : ℤ) := by
    rw [← hweight]
    cases τ
    · rfl
    · simp only [Bool.not_true]; rw [add_comm]
  have hweight' : mixedFlagWeight (castFlags (rc τ)) (castFlags (Cc τ)) +
      mixedFlagWeight (castFlags (rc (!τ))) (castFlags (Cc (!τ))) =
        mixedFlagWeight (castFlags (XN τ)) (castFlags (YN τ)) +
          mixedFlagWeight (mixedReflectFlags (w : ℤ) (castFlags (YN τ)))
            (mixedReflectFlags (w : ℤ) (castFlags (XN τ))) - (s - t) - (w : ℤ) := by
    rw [mixedFlagWeight_reflect hcardU, hwU, hwtτ]; ring
  obtain ⟨a', t'', ha', ht''U, hL', hI', ht0, hta, haw, had, hdel', hkeep', hcard', hbd', hZ',
    herase, hback, hwt'⟩ := mixed_live_candidate (U := castFlags (XN τ)) (Y := castFlags (YN τ))
    (L := castFlags (rc τ)) (I := castFlags (Cc τ)) (R := castFlags (rc (!τ)))
    (C := castFlags (Cc (!τ))) (w := (w : ℤ)) (t := t) (s := s) hsource hcardU hxU hbC hdel hkeep
    (hh0 τ) hHL hweight'
  obtain ⟨t3, s3, ht3, hs3, hL3, hI3, h03, h3s3, hs3w, hdiff3, -, -, -, hcontact, hprof, -⟩ :=
    mixed_mark_flags_of_cap_moves (X := insert t'' ((castFlags (XN τ)).erase a'))
      (Y := castFlags (YN τ)) (L := castFlags (rc τ)) (I := castFlags (Cc τ))
      (R := castFlags (rc (!τ))) (C := castFlags (Cc (!τ))) (w := (w : ℤ)) (t := t) (s := s) hw0
      hsource hcard' hbd' hyU hbC hc0 hdel' hkeep' hZ' hHL hHR hwt'
  -- the deleted row of the candidate zero is `t''`, and the inserted row is `a'`
  have ht3eq : t3 = t'' := by
    by_contra hne
    have hm : t'' ∈ (insert t'' ((castFlags (XN τ)).erase a')).erase t3 :=
      Finset.mem_erase.mpr ⟨fun h => hne h.symm, Finset.mem_insert_self _ _⟩
    rw [← hL3, hL'] at hm
    exact ht''U (Finset.mem_of_mem_erase hm)
  subst ht3eq
  have hs3eq : s3 = a' := by omega
  subst hs3eq
  have hback' : insert s3 ((insert t3 ((castFlags (XN τ)).erase s3)).erase t3) =
      castFlags (XN τ) := hback
  have hmk : insert s3 ((insert t3 ((castFlags (XN τ)).erase s3)).erase t3) = castFlags (XN τ) :=
    hback'
  rw [hmk] at hprof
  -- the reading of the half-turn
  have hrot : rotate (mixedCalibratedRead H (!τ)) = mixedCalibratedRead H τ := by
    cases τ <;> simp [mixedCalibratedRead, SkewGluing.rotate_rotate]
  refine ⟨!τ, castFlags (XN τ), castFlags (YN τ), t3, s3, castFlags (Cc (!τ)), ha', ht''U, hta, haw,
    ht0, hprof, ?_, ?_, ?_, ?_⟩
  · exact hcontact
  · intro j hj hjM x hx
    have h := hwin j hj hjM (!τ) x hx
    rw [hrefY, hrefX]
    exact ⟨h.1.trans mem_castFlags.symm, h.2.trans mem_castFlags.symm⟩
  · intro x hx1 hxw
    have h := hcw (!τ) x hx1 hxw
    rw [hrefY]
    refine ⟨h.1.trans ?_, h.2.trans mem_castFlags.symm⟩
    rw [hr2]; exact mem_castFlags.symm
  · intro x hx1 hxw
    have h := hcw τ x hx1 hxw
    rw [hrot, herase, ← hL', ← hI']
    exact ⟨h.1.trans mem_castFlags.symm, h.2.trans mem_castFlags.symm⟩

end SkewRestorationBash
