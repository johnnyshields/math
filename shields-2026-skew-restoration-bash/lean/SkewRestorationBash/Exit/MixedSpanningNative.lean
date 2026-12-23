/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedPinNative

/-!
# The native flag data of a mixed mate with a connected spanning zero board, from the pin-level data

When every interior step is non-live and the zero board of the mark is connected spanning, the
heads of the mate at every pin carry the pole of the zero board.  `mixed_spanning_native_of_pin_flags`
is `mixed_native_of_pin_flags` with the connected diagram `ZD` of the zero board (area
`area W - (s - t)`) in the role of the mark: the heads `E σ` are those of `ZD`, the caps are
relative to them, and `mixed_mark_flags_of_cap_moves` applies to the head itself, which is the
candidate zero.  Its conclusion is the native data with every window of the carrying reading of the
zero type `(reflect YU, reflect (insert t' (XU.erase s')))`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- **The native flag data of a mate with a connected spanning zero board.**  `W` is the diagram of
the zero board (the heads carry its pole); the caps `(rc σ, Cc σ)` have paired weight
`2 area(W) + (s - t) - w` in total.  The conclusion is the native data of the carrying reading with
all windows of zero type. -/
theorem mixed_spanning_native_of_pin_flags {W H : Diagram} {w p M : ℕ} {s t : ℤ} (hsource : t < s)
    (hWc : IsConnectedSkew W) (hH : IsConnectedSkew H) (hsp : SkewGluing.span H = M * p + w)
    (hM : 2 ≤ M) (Cc rc : Bool → Finset ℕ)
    (hcb : ∀ σ, (∀ x ∈ rc σ, 1 ≤ x ∧ x ≤ w) ∧ (∀ y ∈ Cc σ, 1 ≤ y ∧ y ≤ w))
    (hcw : ∀ σ (x : ℕ), 1 ≤ x → x ≤ w →
      (Xw (mixedCalibratedRead H σ) (x : ℤ) = 1 ↔ x ∈ rc σ) ∧
        (Yw (mixedCalibratedRead H σ) (x : ℤ) = 1 ↔ x ∈ Cc σ))
    (hpin : ∀ j, 0 < j → j < M → MixedLivePinCaps W H w p Cc rc j)
    (hweight : mixedFlagWeight (castFlags (rc false)) (castFlags (Cc false)) +
      mixedFlagWeight (castFlags (rc true)) (castFlags (Cc true)) =
        2 * (W.card : ℤ) + (s - t) - (w : ℤ)) :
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
            (x : ℤ) ∈ mixedReflectFlags (w : ℤ) (insert t' (XU.erase s')))) ∧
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
        2 * (W.card : ℤ) + (s - t) - (w : ℤ) := by
    rw [← hweight]
    cases τ
    · rfl
    · simp only [Bool.not_true]; rw [add_comm]
  have hweight' : mixedFlagWeight (castFlags (rc τ)) (castFlags (Cc τ)) +
      mixedFlagWeight (castFlags (rc (!τ))) (castFlags (Cc (!τ))) =
        mixedFlagWeight (castFlags (XN τ)) (castFlags (YN τ)) +
          mixedFlagWeight (mixedReflectFlags (w : ℤ) (castFlags (YN τ)))
            (mixedReflectFlags (w : ℤ) (castFlags (XN τ))) + (s - t - (w : ℤ)) := by
    rw [mixedFlagWeight_reflect hcardU, hwU, hwtτ]; ring
  obtain ⟨t3, s3, ht3, hs3, hL3, hI3, h03, h3s3, hs3w, hdiff3, -, -, -, hcontact, hprof, -⟩ :=
    mixed_mark_flags_of_cap_moves (X := castFlags (XN τ))
      (Y := castFlags (YN τ)) (L := castFlags (rc τ)) (I := castFlags (Cc τ))
      (R := castFlags (rc (!τ))) (C := castFlags (Cc (!τ))) (w := (w : ℤ)) (t := t) (s := s) hw0
      hsource hcardU hxU hyU hbC hc0 hdel hkeep (hh0 τ) hHL hHR hweight'
  -- the head is the candidate zero of the mark
  have hXU : insert t3 ((insert s3 ((castFlags (XN τ)).erase t3)).erase s3) = castFlags (XN τ) := by
    have hn : s3 ∉ (castFlags (XN τ)).erase t3 := fun h => hs3 (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert hn]
    exact Finset.insert_erase ht3
  have ht3U : t3 ∉ insert s3 ((castFlags (XN τ)).erase t3) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · exact (Finset.notMem_erase t3 _) h
  -- the reading of the half-turn
  have hrot : rotate (mixedCalibratedRead H (!τ)) = mixedCalibratedRead H τ := by
    cases τ <;> simp [mixedCalibratedRead, SkewGluing.rotate_rotate]
  have hLeq : castFlags (rc τ) = (insert t3 ((insert s3 ((castFlags (XN τ)).erase t3)).erase s3)).erase t3 := by
    rw [hXU, ← hL3]
  refine ⟨!τ, insert s3 ((castFlags (XN τ)).erase t3), castFlags (YN τ), t3, s3, castFlags (Cc (!τ)),
    Finset.mem_insert_self _ _, ht3U, h3s3, hs3w, h03, hprof, ?_, ?_, ?_, ?_⟩
  · rw [hXU]; exact hcontact
  · intro j hj hjM x hx
    have h := hwin j hj hjM (!τ) x hx
    rw [hXU, hrefX τ, hrefY τ]
    exact ⟨h.1.trans mem_castFlags.symm, h.2.trans mem_castFlags.symm⟩
  · intro x hx1 hxw
    have h := hcw (!τ) x hx1 hxw
    rw [hrefY]
    refine ⟨h.1.trans ?_, h.2.trans mem_castFlags.symm⟩
    rw [hr2]; exact mem_castFlags.symm
  · intro x hx1 hxw
    have h := hcw τ x hx1 hxw
    rw [hrot, ← hLeq, ← hI3]
    exact ⟨h.1.trans mem_castFlags.symm, h.2.trans mem_castFlags.symm⟩

end SkewRestorationBash
