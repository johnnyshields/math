-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/SeamFibers.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/SeamFibers.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/SeamFibers.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.SeamLabels

/-!
# Pairing the rows and columns of the top-degree matrix block by block

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"): every diagonal block of
`eq:marked-floor` is square, and so is every internal marked band.

The fine label refines `labR`/`labC` on the seam: an internal seam beta of quotient `a` gets
`L + 3 + a`, and the row `L g + u` and the column `0` share `L + 3`.  For natural beta lists
`ρ` (rows) and `κ` (columns) of a source with the heights of `𝒫(g, u)` (`SeamHeights`: the beta
height is `1` on the singleton diagonals and at least `1` below the span, the top row is `L g + u`
and the last column `0`), every fine fiber has as many rows as columns (`fine_card_eq`), each
fiber being a window `(lo, hi]` between two heights `1`.  `seam_pairing` gives a bijection of
rows to columns preserving the fine label.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset

/-- The fine row label. -/
def fineR (g u L v : ℕ) : ℕ :=
  if labR g u L v = L + 1 then L + 3 + (if v / g < L then v / g else 0) else labR g u L v

/-- The fine column label. -/
def fineC (g u L v : ℕ) : ℕ :=
  if labC g u L v = L + 1 then L + 3 + (if 1 ≤ v / g then v / g else 0) else labC g u L v

/-- The coarse label of a fine one. -/
def coarse (L c : ℕ) : ℕ := if L + 3 ≤ c then L + 1 else c

theorem coarse_fineR (g u L v : ℕ) : coarse L (fineR g u L v) = labR g u L v := by
  have := labR_lt g u L v
  unfold coarse fineR; generalize v / g = q; split_ifs <;> omega

theorem coarse_fineC (g u L v : ℕ) : coarse L (fineC g u L v) = labC g u L v := by
  have := labC_lt g u L v
  unfold coarse fineC; generalize v / g = q; split_ifs <;> omega

/-- The heights of a source with `𝒫(g, u)`, read on its natural beta lists. -/
structure SeamHeights {m : ℕ} (ρ κ : Fin m → ℕ) (g u L : ℕ) : Prop where
  hu : u < g
  hu2 : 2 ≤ u
  hL : 0 < L
  ρinj : Function.Injective ρ
  κinj : Function.Injective κ
  ρle : ∀ i, ρ i ≤ L * g + u
  ρpos : ∀ i, 0 < ρ i
  ρtop : ∃ i, ρ i = L * g + u
  κlt : ∀ j, κ j < L * g + u
  κzero : ∃ j, κ j = 0
  sing : ∀ a < L, hgtN ρ κ (u + a * g) = 1 ∧ hgtN ρ κ ((a + 1) * g - 1) = 1
  pos : ∀ t, t < L * g + u → 1 ≤ hgtN ρ κ t

variable {m : ℕ} {ρ κ : Fin m → ℕ} {g u L : ℕ}

theorem cnt_eq_of_window (ρ κ : Fin m → ℕ) {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {lo hi : ℕ} (hlh : lo ≤ hi) (hP : ∀ i, P (ρ i) ↔ lo < ρ i ∧ ρ i ≤ hi)
    (hQ : ∀ j, Q (κ j) ↔ lo < κ j ∧ κ j ≤ hi) (hh : hgtN ρ κ lo = hgtN ρ κ hi) :
    (univ.filter fun i => P (ρ i)).card = (univ.filter fun j => Q (κ j)).card := by
  have := win_card ρ κ hlh
  have e1 : (univ.filter fun i => P (ρ i)) = univ.filter fun i => lo < ρ i ∧ ρ i ≤ hi :=
    Finset.filter_congr fun i _ => hP i
  have e2 : (univ.filter fun j => Q (κ j)) = univ.filter fun j => lo < κ j ∧ κ j ≤ hi :=
    Finset.filter_congr fun j _ => hQ j
  rw [e1, e2]
  omega

theorem card_eq_one_of_unique (f : Fin m → ℕ) (hf : Function.Injective f) {c : ℕ}
    (h : ∃ i, f i = c) : (univ.filter fun i => f i = c).card = 1 := by
  obtain ⟨i, hi⟩ := h
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun hj => hf (hj.trans hi.symm), fun hj => hj ▸ hi⟩

theorem hgtN_zero (h : SeamHeights ρ κ g u L) : hgtN ρ κ 0 = 1 := by
  unfold hgtN
  have e1 : (univ.filter fun j => κ j ≤ 0) = univ.filter fun j => κ j = 0 :=
    Finset.filter_congr fun j _ => by omega
  have e2 : (univ.filter fun i => ρ i ≤ 0) = ∅ := by
    ext i; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := h.ρpos i; omega
  rw [e1, e2, card_eq_one_of_unique κ h.κinj h.κzero]
  simp

theorem hgtN_last (h : SeamHeights ρ κ g u L) : hgtN ρ κ (L * g + u - 1) = 1 := by
  unfold hgtN
  have e1 : (univ.filter fun j => κ j ≤ L * g + u - 1) = univ :=
    Finset.filter_true_of_mem fun j _ => by have := h.κlt j; omega
  have c1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun i => ρ i ≤ L * g + u - 1)
  have e2 : (univ.filter fun i => ¬ ρ i ≤ L * g + u - 1) =
      univ.filter fun i => ρ i = L * g + u :=
    Finset.filter_congr fun i _ => by have := h.ρle i; have := h.ρpos i; omega
  rw [e2, card_eq_one_of_unique ρ h.ρinj h.ρtop] at c1
  rw [Finset.card_univ, Fintype.card_fin] at c1
  rw [e1, Finset.card_univ, Fintype.card_fin]
  omega

/-- The lower end of the window of a fine label. -/
def winLo (g u L c : ℕ) : ℕ :=
  if c < L then u + (L - 1 - c) * g else if c = L then 0 else if c = L + 2 then L * g - 1
  else (c - (L + 3)) * g - 1

/-- The upper end of the window of a fine label. -/
def winHi (g u L c : ℕ) : ℕ :=
  if c < L then (L - 1 - c + 1) * g - 1 else if c = L then u else if c = L + 2 then L * g + u - 1
  else (c - (L + 3)) * g + u

/-- A label with a window: neither the coarse seam label, nor the shared label of the row
`L g + u` and the column `0`, nor beyond the internal bands. -/
def HasWin (L c : ℕ) : Prop := c ≠ L + 1 ∧ c ≠ L + 3 ∧ c < 2 * L + 3

theorem fineR_top {g u L : ℕ} (hu : u < g) (hL : 0 < L) : fineR g u L (L * g + u) = L + 3 := by
  have hl : labR g u L (L * g + u) = L + 1 := by
    rw [labR_seam_iff hu le_rfl hL, band_div hu, band_mod hu]; omega
  unfold fineR; rw [if_pos hl, band_div hu]; simp

theorem fineC_zero {g u L : ℕ} (hu : u < g) (hL : 0 < L) : fineC g u L 0 = L + 3 := by
  have hl : labC g u L 0 = L + 1 := by
    rw [labC_seam_iff hu (Nat.zero_le _) hL]; simp
  unfold fineC; rw [if_pos hl]; simp

theorem winHi_lt {g u L c : ℕ} (hu : u < g) (hL : 0 < L) (hc : HasWin L c) :
    winHi g u L c < L * g + u := by
  have hg : 0 < g := by omega
  obtain ⟨-, -, hc3⟩ := hc
  unfold winHi
  split_ifs with h1 h2 h3
  · have : (L - 1 - c + 1) * g ≤ L * g := Nat.mul_le_mul_right g (by omega)
    have : g ≤ L * g := Nat.le_mul_of_pos_left g hL
    omega
  · have : g ≤ L * g := Nat.le_mul_of_pos_left g hL; omega
  · have : g ≤ L * g := Nat.le_mul_of_pos_left g hL; omega
  · have : (c - (L + 3)) * g < L * g := Nat.mul_lt_mul_of_pos_right (by omega) hg
    omega

/-- **The fiber of a label with a window is the window.** -/
theorem fine_window {g u L c : ℕ} (hu : u < g) (hu2 : 2 ≤ u) (hL : 0 < L) (hc : HasWin L c) :
    (∀ v, 0 < v → v ≤ L * g + u → (fineR g u L v = c ↔ winLo g u L c < v ∧ v ≤ winHi g u L c)) ∧
    (∀ v, v < L * g + u → (fineC g u L v = c ↔ winLo g u L c < v ∧ v ≤ winHi g u L c)) := by
  have hg : 0 < g := by omega
  have hLg : g ≤ L * g := Nat.le_mul_of_pos_left g hL
  obtain ⟨hc1, hc3, hc5⟩ := hc
  have fR : ∀ v, v ≤ L * g + u → (fineR g u L v = c ↔
      (c < L + 3 ∧ labR g u L v = c) ∨
      (L + 3 ≤ c ∧ labR g u L v = L + 1 ∧ (if v / g < L then v / g else 0) = c - (L + 3))) := by
    intro v hv
    have := labR_lt g u L v
    unfold fineR; generalize v / g = q; split_ifs <;> omega
  have fC : ∀ v, v ≤ L * g + u → (fineC g u L v = c ↔
      (c < L + 3 ∧ labC g u L v = c) ∨
      (L + 3 ≤ c ∧ labC g u L v = L + 1 ∧ (if 1 ≤ v / g then v / g else 0) = c - (L + 3))) := by
    intro v hv
    have := labC_lt g u L v
    unfold fineC; generalize v / g = q; split_ifs <;> omega
  rcases lt_or_ge c L with hcL | hcL
  · -- a private band `a = L - 1 - c`
    set a := L - 1 - c with ha
    have hcA : c = L - 1 - a := by omega
    have haL : a < L := by omega
    have hlo : winLo g u L c = u + a * g := by unfold winLo; rw [if_pos hcL]
    have hhi : winHi g u L c = (a + 1) * g - 1 := by unfold winHi; rw [if_pos hcL]
    have key : ∀ v, (u < v % g ∧ v / g = a) ↔ (winLo g u L c < v ∧ v ≤ winHi g u L c) := by
      intro v
      have pw := private_window_iff (m := v) (a := a) hu
      rw [hlo, hhi, show u + a * g = a * g + u by ring, ← pw, not_le]
    refine ⟨fun v _ hv => ?_, fun v hv => ?_⟩
    · rw [fR v hv, ← key, hcA, ← labR_private_iff hu hv haL, ← hcA]; omega
    · rw [fC v hv.le, ← key, hcA, ← labC_private_iff hu hv.le haL, ← hcA]; omega
  rcases Nat.lt_or_ge c (L + 1) with hcL1 | hcL1
  · -- the bottom cap
    have hcE : c = L := by omega
    have hlo : winLo g u L c = 0 := by unfold winLo; rw [if_neg (by omega), if_pos hcE]
    have hhi : winHi g u L c = u := by unfold winHi; rw [if_neg (by omega), if_pos hcE]
    rw [hlo, hhi]
    refine ⟨fun v hv0 hv => ?_, fun v hv => ?_⟩
    · have qr := quot_res_iff (a := 0) (v := v) hu
      simp only [zero_mul, zero_add] at qr
      rw [fR v hv, hcE]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact ⟨hv0, (qr.mp ((labR_bot_iff hu hv hL).mp h)).2⟩
        · omega
      · intro h; exact Or.inl ⟨by omega, (labR_bot_iff hu hv hL).mpr (qr.mpr ⟨Nat.zero_le _, h.2⟩)⟩
    · have qr := quot_res_iff (a := 0) (v := v) hu
      simp only [zero_mul, zero_add] at qr
      have e0 := (qr_facts hu hv.le).2.2.2
      rw [fC v hv.le, hcE]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · have h' := (labC_bot_iff hu hv.le hL).mp h
          refine ⟨?_, (qr.mp ⟨h'.1, h'.2.1⟩).2⟩
          by_contra h0; exact h'.2.2 (e0.mp (by omega)).2
        · omega
      · intro h
        left
        refine ⟨by omega, (labC_bot_iff hu hv.le hL).mpr ?_⟩
        have := qr.mpr ⟨Nat.zero_le _, h.2⟩
        exact ⟨this.1, this.2, fun h0 => by have := e0.mpr ⟨this.1, h0⟩; omega⟩
  rcases Nat.lt_or_ge c (L + 3) with hcL3 | hcL3
  · -- the top cap
    have hcE : c = L + 2 := by omega
    have hlo : winLo g u L c = L * g - 1 := by
      unfold winLo; rw [if_neg (by omega), if_neg (by omega), if_pos hcE]
    have hhi : winHi g u L c = L * g + u - 1 := by
      unfold winHi; rw [if_neg (by omega), if_neg (by omega), if_pos hcE]
    rw [hlo, hhi]
    refine ⟨fun v _ hv => ?_, fun v hv => ?_⟩
    · have qr' := quot_res_iff (g := g) (a := L) (v := v) (u := u - 1) (by omega)
      rw [fR v hv, hcE, labR_top_iff hu hv hL]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · have := qr'.mp ⟨h.1, by omega⟩; omega
        · omega
      · intro h; left
        have := qr'.mpr ⟨by omega, by omega⟩
        exact ⟨by omega, this.1, by omega⟩
    · have qr := quot_res_iff (a := L) (v := v) hu
      rw [fC v hv.le, hcE, labC_top_iff hu hv.le hL]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · have := qr.mp h; omega
        · omega
      · intro h; left
        exact ⟨by omega, qr.mpr ⟨by omega, by omega⟩⟩
  · -- an internal band `a = c - (L + 3)`
    set a := c - (L + 3) with ha
    have ha1 : 1 ≤ a := by omega
    have haL : a < L := by omega
    have hag : g ≤ a * g := Nat.le_mul_of_pos_left g (by omega)
    have hlo : winLo g u L c = a * g - 1 := by
      unfold winLo; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hhi : winHi g u L c = a * g + u := by
      unfold winHi; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hlo, hhi]
    refine ⟨fun v _ hv => ?_, fun v hv => ?_⟩
    · have qr := quot_res_iff (a := a) (v := v) hu
      rw [fR v hv, labR_seam_iff hu hv hL]
      constructor
      · rintro (⟨hh, -⟩ | ⟨-, ⟨hr, hs⟩, hq⟩)
        · omega
        · rcases hs with hs | hs
          · simp only [hs.2, ↓reduceIte] at hq
            have := qr.mp ⟨by omega, hr⟩; omega
          · simp only [show ¬ v / g < L by omega, ↓reduceIte] at hq; omega
      · intro hh
        have := qr.mpr ⟨by omega, hh.2⟩
        right
        exact ⟨by omega, ⟨this.2, Or.inl ⟨by omega, by omega⟩⟩, by rw [this.1, if_pos haL]⟩
    · have qr := quot_res_iff (a := a) (v := v) hu
      rw [fC v hv.le, labC_seam_iff hu hv.le hL]
      constructor
      · rintro (⟨hh, -⟩ | ⟨-, ⟨hr, hs⟩, hq⟩)
        · omega
        · rcases hs with hs | hs
          · simp only [hs.1, ↓reduceIte] at hq
            have := qr.mp ⟨by omega, hr⟩; omega
          · simp only [hs.1, show ¬ 1 ≤ 0 by omega, ↓reduceIte] at hq; omega
      · intro hh
        have := qr.mpr ⟨by omega, hh.2⟩
        right
        exact ⟨by omega, ⟨this.2, Or.inl ⟨by omega, by omega⟩⟩, by rw [this.1, if_pos ha1]⟩

/-- **The heights at the two ends of a window are `1`.** -/
theorem win_hgt (h : SeamHeights ρ κ g u L) {c : ℕ} (hc : HasWin L c) :
    winLo g u L c ≤ winHi g u L c ∧ hgtN ρ κ (winLo g u L c) = 1 ∧
      hgtN ρ κ (winHi g u L c) = 1 := by
  have hu := h.hu
  have hL := h.hL
  have hg : 0 < g := by omega
  obtain ⟨hc1, hc3, hc5⟩ := hc
  unfold winLo winHi
  split_ifs with h1 h2 h3
  · set a := L - 1 - c
    have := h.sing a (by omega)
    refine ⟨by have : (a + 1) * g = a * g + g := by ring
               omega, this.1, this.2⟩
  · exact ⟨by omega, hgtN_zero h, by simpa using (h.sing 0 hL).1⟩
  · refine ⟨by omega, ?_, hgtN_last h⟩
    have := (h.sing (L - 1) (by omega)).2
    rwa [show L - 1 + 1 = L by omega] at this
  · set a := c - (L + 3)
    have h1 := (h.sing (a - 1) (by omega)).2
    have h2 := (h.sing a (by omega)).1
    rw [show a - 1 + 1 = a by omega] at h1
    refine ⟨by omega, h1, by rw [show a * g + u = u + a * g by ring]; exact h2⟩

/-- **Every fine fiber is square.** -/
theorem fine_card_eq (h : SeamHeights ρ κ g u L) (c : ℕ) :
    (univ.filter fun i => fineR g u L (ρ i) = c).card =
      (univ.filter fun j => fineC g u L (κ j) = c).card := by
  have hu := h.hu
  have hL := h.hL
  have hρ := h.ρle
  have hκ : ∀ j, κ j ≤ L * g + u := fun j => (h.κlt j).le
  have fR : ∀ v, v ≤ L * g + u → fineR g u L v = c →
      (c < L + 3 ∧ c ≠ L + 1) ∨ (L + 3 ≤ c ∧ c < 2 * L + 3) := by
    intro v hv hfc
    have := labR_lt g u L v
    have := (qr_facts hu hv).1
    unfold fineR at hfc; generalize v / g = q at *; split_ifs at hfc <;> omega
  have fC : ∀ v, v ≤ L * g + u → fineC g u L v = c →
      (c < L + 3 ∧ c ≠ L + 1) ∨ (L + 3 ≤ c ∧ c < 2 * L + 3) := by
    intro v hv hfc
    have := labC_lt g u L v
    unfold fineC at hfc
    split_ifs at hfc with h1 h2
    · have := (labC_seam_iff hu hv hL).mp h1; omega
    · omega
    · omega
  by_cases hw : HasWin L c
  · obtain ⟨hR, hC⟩ := fine_window hu h.hu2 hL hw
    obtain ⟨hle, h1, h2⟩ := win_hgt h hw
    exact cnt_eq_of_window ρ κ (P := fun v => fineR g u L v = c)
      (Q := fun v => fineC g u L v = c) hle (fun i => hR _ (h.ρpos i) (hρ i))
      (fun j => hC _ (h.κlt j)) (by rw [h1, h2])
  · by_cases hc3 : c = L + 3
    · subst hc3
      have r1 : ∀ i, fineR g u L (ρ i) = L + 3 ↔ ρ i = L * g + u := by
        intro i
        have hf := qr_facts hu (hρ i)
        have hl := labR_lt g u L (ρ i)
        refine ⟨fun hi => ?_, fun he => he ▸ fineR_top hu hL⟩
        unfold fineR at hi
        split_ifs at hi with h1 h2
        · have := (labR_seam_iff hu (hρ i) hL).mp h1; omega
        · have := (labR_seam_iff hu (hρ i) hL).mp h1
          exact hf.2.2.1.mpr ⟨by omega, by omega⟩
        · omega
      have r2 : ∀ j, fineC g u L (κ j) = L + 3 ↔ κ j = 0 := by
        intro j
        have hf := qr_facts hu (hκ j)
        have hl := labC_lt g u L (κ j)
        refine ⟨fun hj => ?_, fun he => he ▸ fineC_zero hu hL⟩
        unfold fineC at hj
        split_ifs at hj with h1 h2
        · omega
        · have := (labC_seam_iff hu (hκ j) hL).mp h1
          exact hf.2.2.2.mpr ⟨by omega, by omega⟩
        · omega
      rw [Finset.filter_congr fun i _ => r1 i, Finset.filter_congr fun j _ => r2 j,
        card_eq_one_of_unique ρ h.ρinj h.ρtop, card_eq_one_of_unique κ h.κinj h.κzero]
    · have e1 : (univ.filter fun i => fineR g u L (ρ i) = c) = ∅ := by
        ext i; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hi
        have := fR _ (hρ i) hi
        exact hw ⟨by omega, hc3, by omega⟩
      have e2 : (univ.filter fun j => fineC g u L (κ j) = c) = ∅ := by
        ext j; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hj
        have := fC _ (hκ j) hj
        exact hw ⟨by omega, hc3, by omega⟩
      rw [e1, e2]

/-- **The pairing of rows with columns by fine label.** -/
theorem seam_pairing (h : SeamHeights ρ κ g u L) :
    ∃ e : Fin m ≃ Fin m, ∀ i, fineC g u L (κ (e i)) = fineR g u L (ρ i) := by
  have hc : ∀ c, Fintype.card {i // fineR g u L (ρ i) = c} =
      Fintype.card {j // fineC g u L (κ j) = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact fine_card_eq h c
  exact ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)),
    fun i => Equiv.ofFiberEquiv_map (fun c => Fintype.equivOfCardEq (hc c)) i⟩

end SkewRibbonPeriod
