/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardTurn.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardColors
import SkewRestorationClock.Ribbon.EdgeCommon

/-!
# The turned board: starts of the opposite reading are reflected ends

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`: "The opposite private square has count `m` by
repetition and reflection", "The last private square is the turn of the opposite first one").

The turned board of a board `e : C ≃ I` has columns `rev I` and rows `rev C` (`board_antiT`), paired
by `turnPair e : rev I ≃ rev C`.  The pairing is increasing and weak, the number of pairs crossing
the cut before `k` is that of `e` crossing the cut before `m + 1 - k` (`cross_turn`), the positive
components of the turned flags are the reflected positive components (`isPosComp_turn`), and a
color is preserved by the reflection (`flagColor_rev`).  Hence a start of a color of the turned
board at `a'` is the reflection `m - b` of the end `b` of a positive component of the same color of
the board (`mem_startsOf_turn`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

section Turn

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

theorem mem_rev_map {S : Finset (Fin (m + 1))} {x : Fin (m + 1)} :
    x ∈ S.map Fin.revPerm.toEmbedding ↔ Fin.rev x ∈ S := by
  rw [Finset.mem_map_equiv]; simp

/-- The pairing of the turned board: the column `rev (e c)` goes to the row `rev c`. -/
def turnPair (e : C ≃ I) :
    (I.map Fin.revPerm.toEmbedding) ≃ (C.map Fin.revPerm.toEmbedding) :=
  (Equiv.subtypeEquiv Fin.revPerm (fun x => by simp)).trans
    (e.symm.trans (Equiv.subtypeEquiv Fin.revPerm (fun c => by simp)))

theorem turnPair_val (e : C ≃ I) (c : C) :
    ((turnPair e ⟨Fin.rev (e c : Fin (m + 1)), mem_rev_map.mpr (by simp)⟩ :
      C.map Fin.revPerm.toEmbedding) : Fin (m + 1)) = Fin.rev (c : Fin (m + 1)) := by
  simp [turnPair, Equiv.subtypeEquiv]

theorem turnPair_eq (e : C ≃ I) (x : I.map Fin.revPerm.toEmbedding) (c : C)
    (h : (e c : Fin (m + 1)) = Fin.rev (x : Fin (m + 1))) :
    ((turnPair e x : C.map Fin.revPerm.toEmbedding) : Fin (m + 1)) = Fin.rev (c : Fin (m + 1)) := by
  have hx : x = ⟨Fin.rev (e c : Fin (m + 1)), mem_rev_map.mpr (by simp)⟩ :=
    Subtype.ext (by
      show (x : Fin (m + 1)) = Fin.rev (e c : Fin (m + 1))
      rw [h, Fin.rev_rev])
  rw [hx]
  exact turnPair_val e c

/-- The column of the original board paired with a column of the turned board. -/
noncomputable def partner (e : C ≃ I) (x : I.map Fin.revPerm.toEmbedding) : C :=
  e.symm ⟨Fin.rev (x : Fin (m + 1)), mem_rev_map.mp (by simpa using x.2)⟩

theorem partner_spec (e : C ≃ I) (x : I.map Fin.revPerm.toEmbedding) :
    (e (partner e x) : Fin (m + 1)) = Fin.rev (x : Fin (m + 1)) := by
  simp [partner]

theorem turnPair_partner (e : C ≃ I) (x : I.map Fin.revPerm.toEmbedding) :
    ((turnPair e x : C.map Fin.revPerm.toEmbedding) : Fin (m + 1)) =
      Fin.rev ((partner e x : C) : Fin (m + 1)) :=
  turnPair_eq e x _ (partner_spec e x)

theorem turnPair_weak (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (x : I.map Fin.revPerm.toEmbedding) :
    ((x : Fin (m + 1)) : ℕ) ≤ ((turnPair e x : C.map Fin.revPerm.toEmbedding) : Fin (m + 1)) := by
  rw [turnPair_partner]
  have h1 := hweak (partner e x)
  have h2 := congrArg Fin.val (partner_spec e x)
  simp only [Fin.val_rev] at h1 h2 ⊢
  have := x.1.2
  omega

theorem turnPair_mono (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (x y : I.map Fin.revPerm.toEmbedding) (hxy : ((x : Fin (m + 1)) : ℕ) < (y : Fin (m + 1))) :
    ((turnPair e x : C.map Fin.revPerm.toEmbedding) : Fin (m + 1)).val <
      ((turnPair e y : C.map Fin.revPerm.toEmbedding) : Fin (m + 1)).val := by
  rw [turnPair_partner, turnPair_partner]
  have h1 := congrArg Fin.val (partner_spec e x)
  have h2 := congrArg Fin.val (partner_spec e y)
  simp only [Fin.val_rev] at h1 h2 ⊢
  have hx := x.1.2
  have hy := y.1.2
  by_contra hn
  have hle : ((partner e x : C) : Fin (m + 1)).val ≤ ((partner e y : C) : Fin (m + 1)).val := by
    omega
  rcases hle.lt_or_eq with hlt | heq
  · have := he _ _ hlt
    omega
  · have : partner e x = partner e y := Subtype.ext (Fin.ext heq)
    rw [this] at h1
    omega

open Classical in
/-- **The crossing count of the turned board.** -/
theorem cross_turn (e : C ≃ I) (k : ℕ) :
    cross (turnPair e) k = cross e (m + 1 - k) := by
  unfold cross
  symm
  refine Finset.card_bij (fun c _ => (⟨Fin.rev (e c : Fin (m + 1)),
    mem_rev_map.mpr (by simp)⟩ : I.map Fin.revPerm.toEmbedding)) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have h1 := turnPair_val e c
    simp only [Fin.val_rev] at h1 ⊢
    rw [h1]
    simp only [Fin.val_rev]
    have := (e c).1.2
    have := c.1.2
    omega
  · intro c _ c' _ h
    have := congrArg (fun x : I.map Fin.revPerm.toEmbedding => x.1) h
    simp only [Fin.rev_inj] at this
    exact e.injective (Subtype.ext this)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨partner e x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := congrArg Fin.val (partner_spec e x)
      have h2 := turnPair_partner e x
      have h3 := congrArg Fin.val h2
      simp only [Fin.val_rev] at h1 h3
      have := x.1.2
      have := (partner e x).1.2
      omega
    · exact Subtype.ext (by
        show Fin.rev (e (partner e x) : Fin (m + 1)) = (x : Fin (m + 1))
        rw [partner_spec, Fin.rev_rev])

theorem cross_big (e : C ≃ I) {j : ℕ} (hj : m < j) : cross e j = 0 := by
  classical
  refine cross_zero_of fun c hc => ?_
  have := (e c).1.2
  omega

theorem isPosComp_iff_cross (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (a b : ℕ) :
    IsPosComp (boardFlags e) a b ↔ a < b ∧ cross e a = 0 ∧
      (∀ j, a ≤ j → j < b → 0 < cross e (j + 1)) ∧ cross e (b + 1) = 0 := by
  unfold IsPosComp
  simp only [hAt_boardFlags e hweak]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by exact_mod_cast h2, fun j hj hj' => by exact_mod_cast h3 j hj hj',
      by exact_mod_cast h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by exact_mod_cast h2, fun j hj hj' => by exact_mod_cast h3 j hj hj',
      by exact_mod_cast h4⟩

/-- **The positive components of the turned flags are the reflected positive components.** -/
theorem isPosComp_turn (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (a b : ℕ) :
    IsPosComp (boardFlags (turnPair e)) a b ↔ b ≤ m ∧ IsPosComp (boardFlags e) (m - b) (m - a) := by
  have hweak' := turnPair_weak e hweak
  rw [isPosComp_iff_cross _ hweak', isPosComp_iff_cross _ hweak]
  simp only [cross_turn]
  constructor
  · rintro ⟨hab, h0, hpos, hend⟩
    have hbm : b ≤ m := by
      by_contra hn
      by_cases ha : a ≤ m
      · have := hpos m ha (by omega)
        rw [show m + 1 - (m + 1) = 0 by omega] at this
        have h00 : cross e 0 = 0 := cross_zero_of fun c hc => by omega
        omega
      · have := hpos a le_rfl hab
        rw [show m + 1 - (a + 1) = 0 by omega] at this
        have h00 : cross e 0 = 0 := cross_zero_of fun c hc => by omega
        omega
    refine ⟨hbm, by omega, ?_, ?_, ?_⟩
    · rw [show m + 1 - (b + 1) = m - b by omega] at hend; exact hend
    · intro j' h1 h2
      have := hpos (m - 1 - j') (by omega) (by omega)
      rwa [show m + 1 - (m - 1 - j' + 1) = j' + 1 by omega] at this
    · rw [show m - a + 1 = m + 1 - a by omega]; exact h0
  · rintro ⟨hbm, hab, h0, hpos, hend⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [show m + 1 - a = m - a + 1 by omega]; exact hend
    · intro j h1 h2
      have := hpos (m - 1 - j) (by omega) (by omega)
      rwa [show m - 1 - j + 1 = m + 1 - (j + 1) by omega] at this
    · rw [show m + 1 - (b + 1) = m - b by omega]; exact h0

end Turn

section Reflect

/-- The reflection of a pair of local flags in `[0, ℓ]`: rows and columns are exchanged and
reflected. -/
def revFlags (ℓ : ℕ) (f : Flags) : Flags :=
  (f.2.image fun x => ℓ - x, f.1.image fun x => ℓ - x)

/-- A color is preserved by the reflection of the local flags. -/
theorem flagColor_revFlags {s : Lambda} {ℓ : ℕ} {f : Flags} (h1 : ∀ x ∈ f.1, x ≤ ℓ)
    (h2 : ∀ x ∈ f.2, x ≤ ℓ) (h : FlagColor s f) : FlagColor s (revFlags ℓ f) := by
  classical
  obtain ⟨n, r, c, hr, hc, hrr, hcc, hass⟩ := h
  have hrle : ∀ k, r k ≤ ℓ := fun k => h1 _ (by
    have : r k ∈ Set.range r := ⟨k, rfl⟩
    rw [hrr] at this; exact this)
  have hcle : ∀ k, c k ≤ ℓ := fun k => h2 _ (by
    have : c k ∈ Set.range c := ⟨k, rfl⟩
    rw [hcc] at this; exact this)
  have hcm : ∀ y, y ∈ f.2 ↔ ∃ k, c k = y := fun y => by
    have := Set.ext_iff.mp hcc y
    simpa using this.symm
  have hrm : ∀ y, y ∈ f.1 ↔ ∃ k, r k = y := fun y => by
    have := Set.ext_iff.mp hrr y
    simpa using this.symm
  refine ⟨n, fun i => ℓ - c (Fin.rev i), fun i => ℓ - r (Fin.rev i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have := hc (Fin.rev_lt_rev.mpr hij)
    have := hcle (Fin.rev i)
    have := hcle (Fin.rev j)
    simp only
    omega
  · intro i j hij
    have := hr (Fin.rev_lt_rev.mpr hij)
    have := hrle (Fin.rev i)
    have := hrle (Fin.rev j)
    simp only
    omega
  · ext x
    simp only [Set.mem_range, revFlags, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨c (Fin.rev i), (hcm _).mpr ⟨_, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, rfl⟩ := (hcm y).mp hy
      exact ⟨Fin.rev k, by simp⟩
  · ext x
    simp only [Set.mem_range, revFlags, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨r (Fin.rev i), (hrm _).mpr ⟨_, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, rfl⟩ := (hrm y).mp hy
      exact ⟨Fin.rev k, by simp⟩
  · have hmat : jtInc (fun i => ((ℓ - c (Fin.rev i) : ℕ) : ℤ)) (fun i => ((ℓ - r (Fin.rev i) : ℕ) : ℤ))
        = ((jtInc (fun i => (r i : ℤ)) (fun i => (c i : ℤ))).transpose).submatrix Fin.rev Fin.rev := by
      refine Matrix.ext fun i j => ?_
      simp only [jtInc, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
      congr 1
      have := hrle (Fin.rev j)
      have := hcle (Fin.rev i)
      omega
    have hd : (((jtInc (fun i => (r i : ℤ)) (fun i => (c i : ℤ))).transpose).submatrix
        Fin.rev Fin.rev).det = (jtInc (fun i => (r i : ℤ)) (fun i => (c i : ℤ))).det :=
      (Matrix.det_submatrix_equiv_self Fin.revPerm _).trans (Matrix.det_transpose _)
    rw [hmat, hd]
    exact hass

theorem revFlags_revFlags {ℓ : ℕ} {f : Flags} (h1 : ∀ x ∈ f.1, x ≤ ℓ) (h2 : ∀ x ∈ f.2, x ≤ ℓ) :
    revFlags ℓ (revFlags ℓ f) = f := by
  classical
  unfold revFlags
  refine Prod.ext ?_ ?_
  · simp only
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      have := h1 z hz
      rwa [show ℓ - (ℓ - z) = z by omega]
    · intro hx
      exact ⟨ℓ - x, ⟨x, hx, rfl⟩, by have := h1 x hx; omega⟩
  · simp only
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      have := h2 z hz
      rwa [show ℓ - (ℓ - z) = z by omega]
    · intro hx
      exact ⟨ℓ - x, ⟨x, hx, rfl⟩, by have := h2 x hx; omega⟩

theorem flagColor_revFlags_iff {s : Lambda} {ℓ : ℕ} {f : Flags} (h1 : ∀ x ∈ f.1, x ≤ ℓ)
    (h2 : ∀ x ∈ f.2, x ≤ ℓ) : FlagColor s (revFlags ℓ f) ↔ FlagColor s f := by
  constructor
  · intro h
    have h1' : ∀ x ∈ (revFlags ℓ f).1, x ≤ ℓ := fun x hx => by
      simp only [revFlags, Finset.mem_image] at hx
      obtain ⟨y, -, rfl⟩ := hx; omega
    have h2' : ∀ x ∈ (revFlags ℓ f).2, x ≤ ℓ := fun x hx => by
      simp only [revFlags, Finset.mem_image] at hx
      obtain ⟨y, -, rfl⟩ := hx; omega
    have := flagColor_revFlags h1' h2' h
    rwa [revFlags_revFlags h1 h2] at this
  · exact flagColor_revFlags h1 h2

section TurnFlags

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

theorem boardFlags_turn (e : C ≃ I) : boardFlags (turnPair e) = revFlags m (boardFlags e) := by
  classical
  unfold boardFlags revFlags
  refine Prod.ext ?_ ?_
  · simp only
    ext x
    simp only [Finset.mem_image, mem_rev_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr' : Fin.rev r ∈ C := hr
      exact ⟨((Fin.rev r : Fin (m + 1)) : ℕ), ⟨Fin.rev r, hr', rfl⟩, by simp [Fin.val_rev]; omega⟩
    · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨Fin.rev c, by simpa using hc, by simp [Fin.val_rev]⟩
  · simp only
    ext x
    simp only [Finset.mem_image, mem_rev_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr' : Fin.rev r ∈ I := hr
      exact ⟨((Fin.rev r : Fin (m + 1)) : ℕ), ⟨Fin.rev r, hr', rfl⟩, by simp [Fin.val_rev]; omega⟩
    · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨Fin.rev c, by simpa using hc, by simp [Fin.val_rev]⟩

theorem localFlags_revFlags {F : Flags} {a b : ℕ} (hab' : a ≤ b) (hab : b ≤ m) (h1 : ∀ x ∈ F.1, x ≤ m)
    (h2 : ∀ x ∈ F.2, x ≤ m) :
    localFlags (revFlags m F) a b = revFlags (b - a) (localFlags F (m - b) (m - a)) := by
  classical
  unfold localFlags revFlags
  refine Prod.ext ?_ ?_
  · simp only
    ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨⟨z, hz, rfl⟩, ha, hb⟩, rfl⟩
      have := h2 z hz
      exact ⟨z - (m - b), ⟨z, ⟨hz, by omega, by omega⟩, rfl⟩, by omega⟩
    · rintro ⟨u, ⟨z, ⟨hz, ha, hb⟩, rfl⟩, rfl⟩
      have := h2 z hz
      exact ⟨m - z, ⟨⟨z, hz, rfl⟩, by omega, by omega⟩, by omega⟩
  · simp only
    ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨⟨z, hz, rfl⟩, ha, hb⟩, rfl⟩
      have := h1 z hz
      exact ⟨z - (m - b), ⟨z, ⟨hz, by omega, by omega⟩, rfl⟩, by omega⟩
    · rintro ⟨u, ⟨z, ⟨hz, ha, hb⟩, rfl⟩, rfl⟩
      have := h1 z hz
      exact ⟨m - z, ⟨⟨z, hz, rfl⟩, by omega, by omega⟩, by omega⟩

theorem localFlags_le (F : Flags) (a b : ℕ) :
    (∀ x ∈ (localFlags F a b).1, x ≤ b - a) ∧ (∀ x ∈ (localFlags F a b).2, x ≤ b - a) := by
  classical
  constructor
  · intro x hx
    simp only [localFlags, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨y, ⟨-, h1, h2⟩, rfl⟩ := hx
    omega
  · intro x hx
    simp only [localFlags, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨y, ⟨-, h1, h2⟩, rfl⟩ := hx
    omega

theorem boardFlags_le (e : C ≃ I) :
    (∀ x ∈ (boardFlags e).1, x ≤ m) ∧ (∀ x ∈ (boardFlags e).2, x ≤ m) := by
  classical
  constructor
  · intro x hx
    simp only [boardFlags, Finset.mem_image] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact Nat.lt_succ_iff.mp y.2
  · intro x hx
    simp only [boardFlags, Finset.mem_image] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact Nat.lt_succ_iff.mp y.2

/-- **A start of the turned board is a reflected end.**  A start of the color `s₀` of the turned
board at `a'` is the reflection of the end `m - a'` of a positive component of the same color of the
board. -/
theorem mem_startsOf_turn (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (s₀ : Lambda)
    (a' L : ℕ) :
    a' ∈ startsOf (FlagColor s₀) (boardFlags (turnPair e)) True L ↔
      a' < L ∧ ∃ a, a' ≤ m ∧ IsPosComp (boardFlags e) a (m - a') ∧
        FlagColor s₀ (localFlags (boardFlags e) a (m - a')) := by
  classical
  unfold startsOf
  simp only [Finset.mem_filter, Finset.mem_range, eq_iff_iff, iff_true]
  obtain ⟨hF1, hF2⟩ := boardFlags_le e
  constructor
  · rintro ⟨hL, b, hP, hcol⟩
    obtain ⟨hbm, hP'⟩ := (isPosComp_turn e hweak a' b).mp hP
    have hab : a' < b := hP.1
    refine ⟨hL, m - b, by omega, hP', ?_⟩
    rw [boardFlags_turn, localFlags_revFlags hab.le hbm hF1 hF2] at hcol
    obtain ⟨l1, l2⟩ := localFlags_le (boardFlags e) (m - b) (m - a')
    exact (flagColor_revFlags_iff (s := s₀) (fun x hx => by have := l1 x hx; omega)
      (fun x hx => by have := l2 x hx; omega)).mp hcol
  · rintro ⟨hL, a, ha', hP, hcol⟩
    have hab : a < m - a' := hP.1
    have hP' : IsPosComp (boardFlags (turnPair e)) a' (m - a) :=
      (isPosComp_turn e hweak a' (m - a)).mpr ⟨by omega, by rw [show m - (m - a) = a by omega]; exact hP⟩
    refine ⟨hL, m - a, hP', ?_⟩
    rw [boardFlags_turn, localFlags_revFlags (by omega) (by omega) hF1 hF2]
    rw [show m - (m - a) = a by omega]
    obtain ⟨l1, l2⟩ := localFlags_le (boardFlags e) a (m - a')
    exact (flagColor_revFlags_iff (s := s₀) (fun x hx => by have := l1 x hx; omega)
      (fun x hx => by have := l2 x hx; omega)).mpr hcol

/-- **The starts of a color of the turned board.**  A position `a'` is a start of the color `s₀` of
the turned board exactly when `m - a'` is the end of a positive component of the board whose local
flags have the color `s₀`. -/
theorem mem_startsColor_turn (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda}
    (hs₀ : Prime s₀) (a' : ℕ) :
    a' ∈ startsColor (turnPair e) s₀ ↔
      a' < m + 1 ∧ ∃ a, a' ≤ m ∧ IsPosComp (boardFlags e) a (m - a') ∧
        FlagColor s₀ (localFlags (boardFlags e) a (m - a')) := by
  rw [startsColor_eq_startsOf (turnPair_mono e he) (turnPair_weak e hweak) hs₀,
    mem_startsOf_turn e hweak]

end TurnFlags

end Reflect

end SkewRestorationClock.Ribbon
