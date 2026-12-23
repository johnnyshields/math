/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymCapMinor
import SkewRestorationBash.Exit.AsymSlotsSeparate

/-!
# The cap slope of a beta board and its height

The position sets of a normalized beta board have the height `heightU`.  The cap that deletes the
true column zero and a row `s'` has charge `heightU - 1_{k < s'}`, and the least output of its
terminal slope is one step after the last zero-charge cut.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCofactorIndependence (BetaDiagram)

section Counting

theorem card_filter_erase_le (S : Finset ℤ) {a : ℤ} (ha : a ∈ S) (k : ℤ) :
    (((S.erase a).filter (· ≤ k)).card : ℤ) =
      ((S.filter (· ≤ k)).card : ℤ) - (if a ≤ k then 1 else 0) := by
  rw [Finset.filter_erase]
  by_cases h : a ≤ k
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, h⟩), if_pos h]
    have : 0 < (S.filter (· ≤ k)).card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩⟩
    omega
  · rw [Finset.erase_eq_of_notMem (by simp [h]), if_neg h]
    simp

theorem height_erase_erase (X Y : Finset ℤ) {a b : ℤ} (ha : a ∈ X) (hb : b ∈ Y) (k : ℤ) :
    SkewRibbonPeriod.height (X.erase a) (Y.erase b) k =
      SkewRibbonPeriod.height X Y k + (if a ≤ k then 1 else 0) - (if b ≤ k then 1 else 0) := by
  unfold SkewRibbonPeriod.height
  rw [card_filter_erase_le Y hb, card_filter_erase_le X ha]
  ring

theorem height_step (X Y : Finset ℤ) (k : ℤ) :
    SkewRibbonPeriod.height X Y k = SkewRibbonPeriod.height X Y (k - 1) +
      SkewRibbonPeriod.indicator Y k - SkewRibbonPeriod.indicator X k := by
  unfold SkewRibbonPeriod.height
  rw [SkewRibbonPeriod.card_filter_le_step Y k, SkewRibbonPeriod.card_filter_le_step X k]
  ring

end Counting

section Positions

variable {n : ℕ}

/-- The row positions of a beta board, measured from the last column beta. -/
def Xpos (U : BetaDiagram (n + 1)) : Finset ℤ :=
  Finset.univ.image fun i => U.row i - U.col (Fin.last n)

/-- The column positions of a beta board, measured from the last column beta. -/
def Ypos (U : BetaDiagram (n + 1)) : Finset ℤ :=
  Finset.univ.image fun i => U.col i - U.col (Fin.last n)

theorem card_Xpos (U : BetaDiagram (n + 1)) : (Xpos U).card = n + 1 := by
  unfold Xpos
  rw [Finset.card_image_of_injective _ (fun a b h => U.row_strictAnti.injective (by
    simpa using h))]
  simp

theorem card_Ypos (U : BetaDiagram (n + 1)) : (Ypos U).card = n + 1 := by
  unfold Ypos
  rw [Finset.card_image_of_injective _ (fun a b h => U.col_strictAnti.injective (by
    simpa using h))]
  simp

theorem heightU_eq (U : BetaDiagram (n + 1)) (k : ℕ) :
    heightU U k = SkewRibbonPeriod.height (Xpos U) (Ypos U) k := by
  unfold heightU SkewRibbonPeriod.height Xpos Ypos
  rw [Finset.filter_image, Finset.filter_image,
    Finset.card_image_of_injective _ (fun a b h => U.col_strictAnti.injective (by
      simpa using h)),
    Finset.card_image_of_injective _ (fun a b h => U.row_strictAnti.injective (by
      simpa using h))]

theorem mem_Xpos_le (U : BetaDiagram (n + 1)) {x : ℤ} (hx : x ∈ Xpos U) :
    0 ≤ x ∧ x ≤ U.row 0 - U.col (Fin.last n) := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  have h1 := U.row_strictAnti.antitone (Fin.zero_le i)
  have h2 := U.col_strictAnti.antitone (Fin.le_last i)
  have h3 := U.row_nonempty i
  constructor <;> omega

theorem mem_Ypos_le (U : BetaDiagram (n + 1)) {x : ℤ} (hx : x ∈ Ypos U) :
    0 ≤ x ∧ x < U.row 0 - U.col (Fin.last n) := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  have h1 := U.row_strictAnti.antitone (Fin.zero_le i)
  have h2 := U.col_strictAnti.antitone (Fin.le_last i)
  have h3 := U.row_nonempty i
  constructor <;> omega

theorem zero_mem_Ypos (U : BetaDiagram (n + 1)) : (0 : ℤ) ∈ Ypos U :=
  Finset.mem_image.mpr ⟨Fin.last n, Finset.mem_univ _, by simp⟩

theorem top_mem_Xpos (U : BetaDiagram (n + 1)) : U.row 0 - U.col (Fin.last n) ∈ Xpos U :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩

theorem pos_of_mem_Ypos_erase (U : BetaDiagram (n + 1)) {x : ℤ}
    (hx : x ∈ (Ypos U).erase 0) : 0 < x := by
  have h := mem_Ypos_le U (Finset.mem_of_mem_erase hx)
  have := Finset.ne_of_mem_erase hx
  omega

theorem height_big (U : BetaDiagram (n + 1)) {l : ℤ} (hl : U.row 0 - U.col (Fin.last n) ≤ l) :
    SkewRibbonPeriod.height (Xpos U) (Ypos U) l = 0 := by
  unfold SkewRibbonPeriod.height
  have hX : (Xpos U).filter (· ≤ l) = Xpos U :=
    Finset.filter_true_of_mem fun x hx => (mem_Xpos_le U hx).2.trans hl
  have hY : (Ypos U).filter (· ≤ l) = Ypos U :=
    Finset.filter_true_of_mem fun x hx => ((mem_Ypos_le U hx).2.le).trans hl
  rw [hX, hY, card_Xpos, card_Ypos]
  simp

theorem height_neg (U : BetaDiagram (n + 1)) {l : ℤ} (hl : l < 0) :
    SkewRibbonPeriod.height (Xpos U) (Ypos U) l = 0 := by
  unfold SkewRibbonPeriod.height
  have hX : (Xpos U).filter (· ≤ l) = ∅ :=
    Finset.filter_false_of_mem fun x hx => by have := (mem_Xpos_le U hx).1; omega
  have hY : (Ypos U).filter (· ≤ l) = ∅ :=
    Finset.filter_false_of_mem fun x hx => by have := (mem_Ypos_le U hx).1; omega
  rw [hX, hY]
  simp

end Positions

section Slope

variable {n : ℕ}

/-- **The least output of the cap slope against the height of the beta board.**  Let `U` be a
connected board of span `w` and `s'` the position of a row below the top.  The cap that deletes
the true column zero and the row `s'` has terminal slope with no coefficient up to `kmax` and a
nonzero coefficient at `kmax + 1`, where `kmax` is the last `k < s'` with `heightU U k = 1`. -/
theorem e11_cap_slope_order (U : BetaDiagram (n + 1)) (hU : U.Connected) {w s' kmax : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (hs' : (s' : ℤ) ∈ Xpos U) (hsw : s' < w)
    (hmax : IsGreatest {k : ℕ | k < s' ∧ heightU U k = 1} kmax)
    (B : Matrix ↥((Ypos U).erase 0) ↥((Xpos U).erase (s' : ℤ)) (markedCapLowerField w))
    (hMB : ordinaryCapMatrix (markedCapLowerRaw w) ((Xpos U).erase (s' : ℤ)) ((Ypos U).erase 0) *
      B = 1)
    (hBM : B * ordinaryCapMatrix (markedCapLowerRaw w) ((Xpos U).erase (s' : ℤ))
      ((Ypos U).erase 0) = 1) :
    (∀ m : ℕ, m ≤ kmax → (ordinaryTerminalSlope B w).coeff m = 0) ∧
      (ordinaryTerminalSlope B w).coeff (kmax + 1) ≠ 0 := by
  classical
  have hX : (w : ℤ) ∈ Xpos U := by rw [hw]; exact top_mem_Xpos U
  have hwne : (w : ℤ) ≠ s' := by omega
  have hwR : (w : ℤ) ∈ (Xpos U).erase (s' : ℤ) := Finset.mem_erase.mpr ⟨hwne, hX⟩
  have hpos : ∀ k : ℕ, k < w → 1 ≤ heightU U k := fun k hk =>
    heightU_pos hU (by rw [← hw]; exact_mod_cast hk)
  obtain ⟨hk1a, hk1b⟩ := hmax.1
  have hkmax := hmax.2
  have hH : ∀ l : ℤ, SkewRibbonPeriod.height ((Xpos U).erase (s' : ℤ)) ((Ypos U).erase 0) l =
      SkewRibbonPeriod.height (Xpos U) (Ypos U) l + (if (s' : ℤ) ≤ l then 1 else 0) -
        (if (0 : ℤ) ≤ l then 1 else 0) := fun l =>
    height_erase_erase _ _ hs' (zero_mem_Ypos U) l
  have hcut : SkewRibbonPeriod.height ((Xpos U).erase (s' : ℤ)) ((Ypos U).erase 0) (kmax : ℤ) = 0 := by
    rw [hH, ← heightU_eq U kmax, hk1b, if_neg (by omega), if_pos (by omega)]
    norm_num
  have hH1 : 1 ≤ SkewRibbonPeriod.height ((Xpos U).erase (s' : ℤ)) ((Ypos U).erase 0)
      ((kmax : ℤ) + 1) := by
    rw [hH]
    have hq : ((kmax : ℤ) + 1) = ((kmax + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hq, ← heightU_eq U (kmax + 1)]
    have hp := hpos (kmax + 1) (by omega)
    by_cases hs : s' ≤ kmax + 1
    · rw [if_pos (by exact_mod_cast hs), if_pos (by positivity)]
      omega
    · have hne : heightU U (kmax + 1) ≠ 1 := fun h1 => by
        have := hkmax ⟨by omega, h1⟩
        omega
      rw [if_neg (by exact_mod_cast hs), if_pos (by positivity)]
      omega
  have hc : (kmax : ℤ) + 1 ∈ (Ypos U).erase 0 := by
    by_contra hnot
    have hstep := height_step ((Xpos U).erase (s' : ℤ)) ((Ypos U).erase 0) ((kmax : ℤ) + 1)
    rw [show (kmax : ℤ) + 1 - 1 = kmax by ring, hcut] at hstep
    unfold SkewRibbonPeriod.indicator at hstep
    rw [if_neg hnot] at hstep
    split_ifs at hstep <;> omega
  have hcard : ((Xpos U).erase (s' : ℤ)).card = ((Ypos U).erase 0).card := by
    rw [Finset.card_erase_of_mem hs', Finset.card_erase_of_mem (zero_mem_Ypos U), card_Xpos,
      card_Ypos]
  have hR : ∀ r ∈ ((Xpos U).erase (s' : ℤ)).erase (w : ℤ), r < w := by
    intro r hr
    have h1 := Finset.ne_of_mem_erase hr
    have h2 := (mem_Xpos_le U (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).2
    omega
  have hfeas : ∀ l : ℤ, 0 ≤ SkewRibbonPeriod.height (((Xpos U).erase (s' : ℤ)).erase (w : ℤ))
      (((Ypos U).erase 0).erase ((kmax : ℤ) + 1)) l := by
    intro l
    rw [height_erase_erase _ _ hwR hc, hH]
    by_cases hl0 : l < 0
    · rw [height_neg U hl0, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      norm_num
    · by_cases hlw : (w : ℤ) ≤ l
      · rw [height_big U (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
          if_pos (by omega)]
        norm_num
      · have hlt : l.toNat < w := by omega
        have hl' : ((l.toNat : ℕ) : ℤ) = l := Int.toNat_of_nonneg (by omega)
        have h := asym_minor_charge_nonneg hmax hpos l.toNat hlt
        rw [← hl', ← heightU_eq U l.toNat]
        rw [hl']
        rw [← hl'] at h ⊢
        split_ifs at h ⊢ <;> omega
  have := terminal_slope_least_output (R := (Xpos U).erase (s' : ℤ)) (C := (Ypos U).erase 0)
    (k := (kmax : ℤ)) (by positivity) hwR hc hcard hR (fun c hc' => pos_of_mem_Ypos_erase U hc')
    hcut hfeas (by exact_mod_cast hk1a.trans hsw) B hMB hBM
  refine ⟨fun m hm => this.1 m (by exact_mod_cast hm), ?_⟩
  have h2 : ((kmax : ℤ) + 1).toNat = kmax + 1 := by omega
  rw [h2] at this
  exact this.2

end Slope

end SkewRestorationBash
