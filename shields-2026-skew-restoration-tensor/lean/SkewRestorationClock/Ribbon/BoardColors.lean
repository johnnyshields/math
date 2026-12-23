/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardColors.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardFlags
import SkewRestorationClock.Ribbon.BoardSeat
import SkewRestorationClock.Ribbon.BlockFactor
import SkewRestorationClock.Ribbon.WindowShift

/-!
# The color of a block is a function of its local flags

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, «The actual end counts») and the definitions of `sec:clock`
(colors, starts): the color of a positive component of the flags of a board is the associate
class of the determinant of its Jacobi--Trudi matrix, a function of the local flags
(`FlagColor`).  For a board with increasing weak pairing and a positive component `[a, b]` of its
flags (`isPosComp_iff`), the block determinant of the start `a` is an associate of the prime
`s` exactly when the local flags of `[a, b]` have color `s` (`flagColor_iff`).  Consequently the
starts of the color `s` of the board (`startsColor`) are the starts of the color `FlagColor s` in
the sense of `Components.startsOf` (`startsColor_eq_startsOf`), which is where `suffix_lists`
applies.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

section BoardColors

/-- The color `s` of a pair of local flags: the rows and columns are the images of strictly
increasing lists whose Jacobi--Trudi determinant is an associate of `s`. -/
def FlagColor (s : Lambda) (f : Flags) : Prop :=
  ∃ (n : ℕ) (r c : Fin (n + 1) → ℕ), StrictMono r ∧ StrictMono c ∧ Set.range r = ↑f.1 ∧
    Set.range c = ↑f.2 ∧
    Associated s (jtInc (fun i => (r i : ℤ)) (fun i => (c i : ℤ))).det

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

theorem mem_local_cols (a b x : ℕ) :
    x ∈ (localFlags (boardFlags e) a b).2 ↔
      ∃ c : C, a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) ≤ b ∧
        ((c : Fin (m + 1)) : ℕ) - a = x := by
  classical
  simp only [localFlags, boardFlags, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨y, ⟨⟨c, hc, rfl⟩, h1, h2⟩, rfl⟩; exact ⟨⟨c, hc⟩, h1, h2, rfl⟩
  · rintro ⟨c, h1, h2, rfl⟩; exact ⟨c.1.val, ⟨⟨c.1, c.2, rfl⟩, h1, h2⟩, rfl⟩

theorem mem_local_rows (a b x : ℕ) :
    x ∈ (localFlags (boardFlags e) a b).1 ↔
      ∃ r : I, a ≤ ((r : Fin (m + 1)) : ℕ) ∧ ((r : Fin (m + 1)) : ℕ) ≤ b ∧
        ((r : Fin (m + 1)) : ℕ) - a = x := by
  classical
  simp only [localFlags, boardFlags, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨y, ⟨⟨c, hc, rfl⟩, h1, h2⟩, rfl⟩; exact ⟨⟨c, hc⟩, h1, h2, rfl⟩
  · rintro ⟨c, h1, h2, rfl⟩; exact ⟨c.1.val, ⟨⟨c.1, c.2, rfl⟩, h1, h2⟩, rfl⟩

/-- The block of a start of a positive component is the set of columns in `[a, b]`. -/
theorem posComp_block
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a b : ℕ}
    (h : IsPosComp (boardFlags e) a b) (s : C) (hs : ((s : Fin (m + 1)) : ℕ) = a) (c : C) :
    compIdx e c = compIdx e s ↔
      (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) ≤ b) := by
  classical
  obtain ⟨hab, h0, hpos, hend⟩ := h
  rw [hAt_boardFlags e hweak] at h0 hend
  have h0' : cross e a = 0 := by exact_mod_cast h0
  have hend' : cross e (b + 1) = 0 := by exact_mod_cast hend
  have hpos' : ∀ j, a ≤ j → j < b → 0 < cross e (j + 1) := fun j h1 h2 => by
    have := hpos j h1 h2
    rw [hAt_boardFlags e hweak] at this
    exact_mod_cast this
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
      have hj := hpos' (((t : Fin (m + 1)) : ℕ) - 1) (by omega) (by omega)
      have hz := (isStart_iff_cross e t).mp ht.2
      have : ((t : Fin (m + 1)) : ℕ) - 1 + 1 = ((t : Fin (m + 1)) : ℕ) := by omega
      rw [this] at hj
      omega
    · exact compIdx_mono (by omega)

theorem card_eq_of_range_eq {n n' : ℕ} (r : Fin (n + 1) → ℕ) (r' : Fin (n' + 1) → ℕ)
    (h : StrictMono r) (h' : StrictMono r') (hr : Set.range r = Set.range r') : n = n' := by
  classical
  have h1 := Set.ncard_range_of_injective h.injective
  have h2 := Set.ncard_range_of_injective h'.injective
  rw [hr] at h1
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 h2
  omega

/-- The block of a positive component is positive. -/
theorem exists_posBlock
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a b : ℕ}
    (h : IsPosComp (boardFlags e) a b) (s : C) (hs : ((s : Fin (m + 1)) : ℕ) = a) :
    Nonempty (PosBlock e (compIdx e s)) := by
  classical
  rcases block_cases e he hweak (compIdx e s) ⟨s, rfl⟩ with ⟨c0, hc0, hone, hee⟩ | hP
  · exfalso
    obtain ⟨s', hs'a, -, hab, ⟨c1, hc1, hc1b⟩, -⟩ := (isPosComp_iff e hweak a b).mp h
    have hs's : s' = s := Subtype.ext (Fin.ext (by omega))
    subst hs's
    have h1 : s' = c0 := hone s' rfl
    have h2 : c1 = c0 := hone c1 hc1
    subst h1; subst h2
    omega
  · exact hP

/-- **The color of a block is the color of its local flags.**  For a positive component `[a, b]` of
the flags of a board and the start `s` at `a`, the local flags of `[a, b]` have color `s₀` exactly
when the block determinant of `s` is an associate of `s₀`. -/
theorem flagColor_iff
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a b : ℕ}
    (hP : IsPosComp (boardFlags e) a b) (s : C) (hs : ((s : Fin (m + 1)) : ℕ) = a)
    (s₀ : Lambda) :
    FlagColor s₀ (localFlags (boardFlags e) a b) ↔ Associated s₀ (bdet e (compIdx e s)) := by
  classical
  obtain ⟨P⟩ := exists_posBlock he hweak hP s hs
  have hblk := posComp_block hweak hP s hs
  obtain ⟨s', hs'a, -, hab, ⟨c1, hc1, hc1b⟩, hmax⟩ := (isPosComp_iff e hweak a b).mp hP
  have hs's : s = s' := Subtype.ext (Fin.ext (by omega))
  subst hs's
  have hge : ∀ i, a ≤ (((P.φ i).1 : C) : Fin (m + 1)).val := fun i =>
    ((hblk _).mp (P.φ i).2).1
  have hrge : ∀ i, a ≤ ((e (P.φ i).1 : Fin (m + 1)) : ℕ) := fun i =>
    le_trans (hge i) (hweak _)
  have hrle : ∀ i, ((e (P.φ i).1 : Fin (m + 1)) : ℕ) ≤ b := fun i => hmax _ (P.φ i).2
  have hcmono : StrictMono fun i => (((P.φ i).1 : C) : Fin (m + 1)).val - a := by
    intro i j hij
    dsimp only
    have : (((P.φ i).1 : C) : Fin (m + 1)).val < (((P.φ j).1 : C) : Fin (m + 1)).val :=
      P.φ.strictMono hij
    have := hge i
    omega
  have hrmono : StrictMono fun i => ((e (P.φ i).1 : Fin (m + 1)) : ℕ) - a := by
    intro i j hij
    dsimp only
    have : (((P.φ i).1 : C) : Fin (m + 1)).val < (((P.φ j).1 : C) : Fin (m + 1)).val :=
      P.φ.strictMono hij
    have := he _ _ this
    have := hrge i
    omega
  have hrangec : Set.range (fun i => (((P.φ i).1 : C) : Fin (m + 1)).val - a) =
      ↑(localFlags (boardFlags e) a b).2 := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, mem_local_cols]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(P.φ i).1, hge i, ((hblk _).mp (P.φ i).2).2, rfl⟩
    · rintro ⟨c, h1, h2, rfl⟩
      obtain ⟨i, hi⟩ := P.φ.surjective ⟨c, (hblk c).mpr ⟨h1, h2⟩⟩
      exact ⟨i, by rw [show (P.φ i).1 = c from congrArg Subtype.val hi]⟩
  have hrangeR : Set.range (fun i => ((e (P.φ i).1 : Fin (m + 1)) : ℕ) - a) =
      ↑(localFlags (boardFlags e) a b).1 := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, mem_local_rows]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e (P.φ i).1, hrge i, hrle i, rfl⟩
    · rintro ⟨r, h1, h2, rfl⟩
      have hr : e (e.symm r) = r := e.apply_symm_apply r
      have hcc : ((e.symm r : C) : Fin (m + 1)) ≤ ((r : I) : Fin (m + 1)) := by
        have := hweak (e.symm r); rw [hr] at this; exact this
      have hh0 : ¬ ((e.symm r : C) : Fin (m + 1)).val < a := by
        intro hlt
        have h0 : cross e a = 0 := by
          have := hP.2.1; rw [hAt_boardFlags e hweak] at this; exact_mod_cast this
        have := cut_of_cross_zero e h0 (e.symm r) hlt
        rw [hr] at this
        omega
      obtain ⟨i, hi⟩ := P.φ.surjective ⟨e.symm r, (hblk _).mpr ⟨by omega, by
        have : ((e.symm r : C) : Fin (m + 1)).val ≤ ((r : I) : Fin (m + 1)).val := hcc
        omega⟩⟩
      refine ⟨i, ?_⟩
      have : (P.φ i).1 = e.symm r := congrArg Subtype.val hi
      simp only [this, hr]
  have hdet : (jtInc (fun i => ((((e (P.φ i).1 : Fin (m + 1)) : ℕ) - a : ℕ) : ℤ))
      (fun i => (((((P.φ i).1 : C) : Fin (m + 1)).val - a : ℕ) : ℤ))).det = bdet e (compIdx e s) := by
    rw [PosBlock.bdet_eq]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [jtInc, Matrix.of_apply, PosBlock.rows, PosBlock.cols]
    congr 1
    have := hrge i
    have := hge j
    omega
  constructor
  · rintro ⟨n', r', c', hr', hc', hrr, hcc, hass⟩
    have hn1 : P.n = n' := card_eq_of_range_eq _ _ hrmono hr' (by rw [hrangeR, hrr])
    subst hn1
    have h1 : r' = fun i => ((e (P.φ i).1 : Fin (m + 1)) : ℕ) - a :=
      ((StrictMono.range_inj_of_wellFoundedLT hrmono hr').mp (by rw [hrangeR, hrr])).symm
    have h2 : c' = fun i => (((P.φ i).1 : C) : Fin (m + 1)).val - a :=
      ((StrictMono.range_inj_of_wellFoundedLT hcmono hc').mp (by rw [hrangec, hcc])).symm
    subst h1 h2
    rw [← hdet]; exact hass
  · intro hass
    exact ⟨P.n, _, _, hrmono, hcmono, hrangeR, hrangec, by rw [hdet]; exact hass⟩

/-- **The starts of a color of a board are the starts of that color in the flag model.**  For a
prime `s₀`, the starts of the blocks of the board whose determinant is an associate of `s₀` are the
starts `Components.startsOf` of the color `FlagColor s₀` of the flags of the board. -/
theorem startsColor_eq_startsOf
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda}
    (hs₀ : Prime s₀) :
    startsColor e s₀ = startsOf (FlagColor s₀) (boardFlags e) True (m + 1) := by
  classical
  ext x
  rw [mem_startsColor]
  unfold startsOf
  simp only [Finset.mem_filter, Finset.mem_range, eq_iff_iff, iff_true]
  constructor
  · rintro ⟨c, ⟨hst, hass⟩, rfl⟩
    refine ⟨c.1.2, ?_⟩
    rcases block_cases e he hweak (compIdx e c) ⟨c, rfl⟩ with ⟨c0, hc0, hone, hee⟩ | ⟨⟨P⟩⟩
    · exfalso
      have h1 : bdet e (compIdx e c) = 1 :=
        block_det_unit e (compIdx e) (compIdx e c) c0 hc0 hone hee
      rw [h1] at hass
      exact hs₀.not_isUnit (associated_one_iff_isUnit.mp hass)
    · have hopen : P.openC = c := by
        apply le_antisymm (P.openC_le rfl)
        by_contra hn
        have hlt : ((P.openC : Fin (m + 1)) : ℕ) < ((c : Fin (m + 1)) : ℕ) := not_le.mp hn
        have := compIdx_lt_of_cut (e := e) (d := ((c : Fin (m + 1)) : ℕ)) (fun c' hc' => hst c' hc')
          (c := P.openC) (c₀ := c) hlt le_rfl
        rw [P.compIdx_openC] at this
        omega
      obtain ⟨cs, hcs, hmax⟩ := (Finset.univ.filter fun d : C => compIdx e d = compIdx e c).exists_max_image
        (fun d => ((e d : Fin (m + 1)) : ℕ)) ⟨c, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs hmax
      have hpos := P.hpos
      have hopen' : (((P.φ 0).1 : C) : Fin (m + 1)).val = ((c : Fin (m + 1)) : ℕ) := by
        have : (P.φ 0).1 = c := hopen
        rw [this]
      have hle := hmax (P.φ 0).1 (P.φ 0).2
      have hab : ((c : Fin (m + 1)) : ℕ) < ((e cs : Fin (m + 1)) : ℕ) := by
        have : ((e (P.φ 0).1 : Fin (m + 1)) : ℕ) ≤ ((e cs : Fin (m + 1)) : ℕ) := hle
        omega
      have hP := (isPosComp_iff e hweak ((c : Fin (m + 1)) : ℕ) ((e cs : Fin (m + 1)) : ℕ)).mpr
        ⟨c, rfl, hst, hab, ⟨cs, hcs, rfl⟩, fun d hd => hmax d hd⟩
      exact ⟨_, hP, (flagColor_iff he hweak hP c rfl s₀).mpr hass⟩
  · rintro ⟨hx, b, hP, hcol⟩
    obtain ⟨s, hsa, hst, -, -, -⟩ := (isPosComp_iff e hweak x b).mp hP
    exact ⟨s, ⟨hst, (flagColor_iff he hweak hP s hsa s₀).mp hcol⟩, hsa⟩

end BoardColors

end SkewRestorationClock.Ribbon
