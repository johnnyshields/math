/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardFlags.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Components
import SkewRestorationClock.Ribbon.SortedSquare
import SkewRestorationClock.Ribbon.WindowLink

/-!
# The flags of a board and the positive components of its pairing

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, «The actual end counts») and the definitions of `sec:clock` (weak
height, positive components): the bridge between the blocks `compIdx` of an increasing weak pairing
`e : C ≃ I` of a board and the positive components of its flag pair.

The flags of the board are the pair `(rows, columns) = (I, C)` read in `ℕ` (`boardFlags`).  The
weak height before a position `k` is the number of pairs `(c, e c)` with `c < k ≤ e c`
(`hAt_boardFlags`), so a column is a start exactly when the weak height before it is zero
(`isStart_iff_hAt`).  The interval `[a, b]` is a positive component of the flags exactly when `a` is a
start whose block has a row beyond `a`, and `b` is the largest row of the block (`isPosComp_iff`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

section BoardFlags

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

/-- The flags of a board: its rows and its columns, as sets of positions. -/
def boardFlags (_e : C ≃ I) : Flags :=
  (I.image fun r : Fin (m + 1) => (r : ℕ), C.image fun c : Fin (m + 1) => (c : ℕ))

open Classical in
/-- The number of pairs of the board that cross the cut before `k`: `c < k ≤ e c`. -/
noncomputable def cross (e : C ≃ I) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun c : C =>
    ((c : Fin (m + 1)) : ℕ) < k ∧ k ≤ ((e c : Fin (m + 1)) : ℕ)).card

open Classical in
theorem card_image_val_filter (S : Finset (Fin (m + 1))) (k : ℕ) :
    ((S.image fun r : Fin (m + 1) => (r : ℕ)).filter fun j => j < k).card =
      (Finset.univ.filter fun c : S => ((c : Fin (m + 1)) : ℕ) < k).card := by
  rw [← Finset.card_image_of_injective (Finset.univ.filter fun c : S => ((c : Fin (m + 1)) : ℕ) < k)
    (f := fun c : S => ((c : Fin (m + 1)) : ℕ)) (fun x y h => Subtype.ext (Fin.ext h))]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, h⟩; exact ⟨⟨r, hr⟩, h, rfl⟩
  · rintro ⟨c, h, rfl⟩; exact ⟨⟨c.1, c.2, rfl⟩, h⟩

theorem hAt_eq_card (F : Flags) (k : ℕ) :
    hAt F k = ((F.2.filter fun j => j < k).card : ℤ) - ((F.1.filter fun j => j < k).card : ℤ) := by
  classical
  unfold hAt step
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_boole]
  have h1 : ∀ S : Finset ℕ, (Finset.filter (fun j => j ∈ S) (Finset.range k)).card =
      (S.filter fun j => j < k).card := fun S => by
    congr 1; ext x; simp [and_comm]
  simp only [h1]

open Classical in
/-- **The weak height of the flags of a board is the number of pairs crossing the cut.** -/
theorem hAt_boardFlags (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (k : ℕ) :
    hAt (boardFlags e) k = (cross e k : ℤ) := by
  rw [hAt_eq_card]
  unfold boardFlags
  simp only
  rw [card_image_val_filter, card_image_val_filter]
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun c : C => ((c : Fin (m + 1)) : ℕ) < k)
    (fun c : C => ((e c : Fin (m + 1)) : ℕ) < k)
  have h2 : (Finset.univ.filter fun r : I => ((r : Fin (m + 1)) : ℕ) < k).card =
      (Finset.univ.filter fun c : C => ((e c : Fin (m + 1)) : ℕ) < k).card :=
    Finset.card_bij (fun r _ => e.symm r) (fun r hr => by simpa using hr)
      (fun r _ r' _ h => by simpa using h) (fun c hc => ⟨e c, by simpa using hc, by simp⟩)
  have h3 : (Finset.univ.filter fun c : C => ((e c : Fin (m + 1)) : ℕ) < k) =
      ((Finset.univ.filter fun c : C => ((c : Fin (m + 1)) : ℕ) < k).filter
        fun c : C => ((e c : Fin (m + 1)) : ℕ) < k) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hweak c
    constructor
    · intro h; exact ⟨by omega, h⟩
    · intro h; exact h.2
  have h4 : ((Finset.univ.filter fun c : C => ((c : Fin (m + 1)) : ℕ) < k).filter
        fun c : C => ¬ ((e c : Fin (m + 1)) : ℕ) < k) =
      Finset.univ.filter fun c : C => ((c : Fin (m + 1)) : ℕ) < k ∧
        k ≤ ((e c : Fin (m + 1)) : ℕ) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [h2, h3]
  unfold cross
  rw [← h4]
  omega

theorem isStart_iff_cross (e : C ≃ I) (s : C) :
    IsStart e s ↔ cross e ((s : Fin (m + 1)) : ℕ) = 0 := by
  classical
  unfold cross IsStart
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h c _ ⟨h1, h2⟩
    have := h c h1
    omega
  · intro h c hc
    by_contra hn
    exact h (Finset.mem_univ c) ⟨hc, not_lt.mp hn⟩

theorem cut_of_cross_zero (e : C ≃ I) {d : ℕ} (h : cross e d = 0) (c : C)
    (hc : ((c : Fin (m + 1)) : ℕ) < d) : ((e c : Fin (m + 1)) : ℕ) < d := by
  classical
  unfold cross at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  by_contra hn
  exact h (Finset.mem_univ c) ⟨hc, not_lt.mp hn⟩

theorem cross_pos {e : C ≃ I} {d : ℕ} (h : 0 < cross e d) :
    ∃ c : C, ((c : Fin (m + 1)) : ℕ) < d ∧ d ≤ ((e c : Fin (m + 1)) : ℕ) := by
  classical
  unfold cross at h
  obtain ⟨c, hc⟩ := Finset.card_pos.mp h
  exact ⟨c, (Finset.mem_filter.mp hc).2⟩

theorem cross_zero_of {e : C ≃ I} {d : ℕ}
    (h : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < d → ((e c : Fin (m + 1)) : ℕ) < d) :
    cross e d = 0 := by
  classical
  unfold cross
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ ⟨h1, h2⟩
  have := h c h1
  omega

theorem cross_pos_of {e : C ≃ I} {d : ℕ} (c : C) (h1 : ((c : Fin (m + 1)) : ℕ) < d)
    (h2 : d ≤ ((e c : Fin (m + 1)) : ℕ)) : 0 < cross e d := by
  classical
  unfold cross
  exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, h1, h2⟩⟩

/-- **A positive component is the block of a start.**  `[a, b]` is a positive component of the flags
of a board with weak pairing exactly when `a` is a start, `a < b`, and `b` is the largest row of the
block of `a`. -/
theorem isPosComp_iff (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (a b : ℕ) :
    IsPosComp (boardFlags e) a b ↔ ∃ s : C, ((s : Fin (m + 1)) : ℕ) = a ∧ IsStart e s ∧ a < b ∧
      (∃ c : C, compIdx e c = compIdx e s ∧ ((e c : Fin (m + 1)) : ℕ) = b) ∧
      ∀ c : C, compIdx e c = compIdx e s → ((e c : Fin (m + 1)) : ℕ) ≤ b := by
  classical
  unfold IsPosComp
  simp only [hAt_boardFlags e hweak]
  constructor
  · rintro ⟨hab, h0, hpos, hend⟩
    have h0' : cross e a = 0 := by exact_mod_cast h0
    have hend' : cross e (b + 1) = 0 := by exact_mod_cast hend
    obtain ⟨s, hs1, hs2⟩ := cross_pos (e := e) (d := a + 1) (by
      have := hpos a le_rfl (by omega); exact_mod_cast this)
    have hsa : ((s : Fin (m + 1)) : ℕ) = a := by
      by_contra hne
      have hlt : ((s : Fin (m + 1)) : ℕ) < a := by omega
      have := cross_pos_of (e := e) (d := a) s hlt (by omega)
      omega
    have hstart : IsStart e s := (isStart_iff_cross e s).mpr (by rw [hsa]; exact h0')
    -- the block of `s` is `[a, b]`
    have hblock : ∀ c : C, compIdx e c = compIdx e s ↔
        (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) ≤ b) := by
      intro c
      constructor
      · intro hc
        constructor
        · by_contra hn
          have := compIdx_lt_of_cut (e := e) (d := a) (cut_of_cross_zero e h0') (c := c) (c₀ := s)
            (by omega) (by omega)
          omega
        · by_contra hn
          have := compIdx_lt_of_cut (e := e) (d := b + 1) (cut_of_cross_zero e hend') (c := s)
            (c₀ := c) (by omega) (by omega)
          omega
      · rintro ⟨h1, h2⟩
        apply le_antisymm
        · unfold compIdx
          refine Finset.card_le_card fun t ht => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          refine ⟨?_, ht.2⟩
          by_contra hn
          have hj := hpos (((t : Fin (m + 1)) : ℕ) - 1) (by omega) (by omega)
          have hz := (isStart_iff_cross e t).mp ht.2
          have : ((t : Fin (m + 1)) : ℕ) - 1 + 1 = ((t : Fin (m + 1)) : ℕ) := by omega
          rw [this] at hj
          omega
        · exact compIdx_mono (by omega)
    refine ⟨s, hsa, hstart, hab, ?_, ?_⟩
    · obtain ⟨c, hc1, hc2⟩ := cross_pos (e := e) (d := b) (by
        have := hpos (b - 1) (by omega) (by omega)
        rw [show b - 1 + 1 = b by omega] at this; exact_mod_cast this)
      have hec : ((e c : Fin (m + 1)) : ℕ) = b := by
        have := cut_of_cross_zero e hend' c (by omega); omega
      refine ⟨c, (hblock c).mpr ⟨?_, by omega⟩, hec⟩
      by_contra hn
      have := cut_of_cross_zero e h0' c (by omega)
      omega
    · intro c hc
      have := (hblock c).mp hc
      have := cut_of_cross_zero e hend' c (by omega)
      omega
  · rintro ⟨s, hsa, hstart, hab, ⟨c1, hc1, hc1b⟩, hmax⟩
    subst hsa
    have h0 := (isStart_iff_cross e s).mp hstart
    refine ⟨hab, by exact_mod_cast h0, fun j hj1 hj2 => ?_, ?_⟩
    · by_contra hn
      have hz : cross e (j + 1) = 0 := by omega
      have hcut := cut_of_cross_zero e hz
      have hc1j : j < ((c1 : Fin (m + 1)) : ℕ) := by
        by_contra hh
        have := hcut c1 (by omega)
        omega
      have := compIdx_lt_of_cut (e := e) (d := j + 1) hcut (c := s) (c₀ := c1) (by omega) (by omega)
      omega
    · have hz : cross e (b + 1) = 0 := by
        refine cross_zero_of fun c hc => ?_
        by_contra hn
        rcases lt_trichotomy (compIdx e c) (compIdx e s) with h | h | h
        · have := sorted_cut (e := e) c s h
          have := hweak s
          omega
        · have := hmax c h
          omega
        · have := sorted_cut (e := e) c1 c (by omega)
          omega
      exact_mod_cast congrArg (fun x : ℕ => (x : ℤ)) hz

end BoardFlags

end SkewRestorationClock.Ribbon
