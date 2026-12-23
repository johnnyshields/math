/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidates
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCapWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOneTail
import SkewRestorationBash.TerminalNativeDictionary

/-!
# The flag inclusions of the candidate boards against the two cap boards

With the calibrated words of the mate, the live and zero candidate boards of the overlap \(U\) and
their half-turns sit against the first-window boards of the two readings exactly as a literal cap
does: the cap rows are the live rows without the row slot \(x\), the live columns are the cap
columns together with column zero, and the zero board deletes the slot pair \((x, y)\).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY mem_betaX_iff_Xw mem_betaY_iff_Yw)

/-- **The flag inclusions.** -/
theorem tts_candidate_containments {H H₂ U : Diagram} (eH : H₂ = rotate H)
    (hH : IsConnectedSkew H)
    (hU : IsConnectedSkew U) {M p w : ℕ} (hUw : span U = w) (hspan : span H = M * p + w)
    {x y : ℤ} (hx : x ∈ betaX U) (hy : y ∈ betaY U)
    (hcal : OrdinaryCapCalibratedWords H U M p w x y)
    (s t : Fin (w + 1)) (hsx : (s.val : ℤ) = x) (hty : (t.val : ℤ) = y)
    (C Co V Z Vo Zo : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hC : ∀ i : Fin (w + 1), (i ∈ C.rows ↔ 1 ≤ i.val ∧ Xw H i.val = 1) ∧
      (i ∈ C.cols ↔ 1 ≤ i.val ∧ Yw H i.val = 1))
    (hCo : ∀ i : Fin (w + 1), (i ∈ Co.rows ↔ 1 ≤ i.val ∧ Xw H₂ i.val = 1) ∧
      (i ∈ Co.cols ↔ 1 ≤ i.val ∧ Yw H₂ i.val = 1))
    (hV : ∀ i : Fin (w + 1),
      (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U))
    (hZr : Z.rows = V.rows.erase s) (hZc : Z.cols = V.cols.erase t)
    (hVo : ∀ i : Fin (w + 1), (i ∈ Vo.rows ↔ i.rev ∈ V.cols) ∧ (i ∈ Vo.cols ↔ i.rev ∈ V.rows))
    (hZo : ∀ i : Fin (w + 1), (i ∈ Zo.rows ↔ i.rev ∈ Z.cols) ∧ (i ∈ Zo.cols ↔ i.rev ∈ Z.rows)) :
    (0 : Fin (w + 1)) ∉ C.cols ∧ (0 : Fin (w + 1)) ∉ Co.cols ∧
    C.rows ⊆ V.rows ∧ C.rows ⊆ Z.rows ∧ V.cols ⊆ insert 0 C.cols ∧ Z.cols ⊆ insert 0 C.cols ∧
    Co.rows ⊆ Vo.rows ∧ Co.rows ⊆ Zo.rows ∧ Vo.cols ⊆ insert 0 Co.cols ∧
    Zo.cols ⊆ insert 0 Co.cols ∧ s ∈ V.rows ∧ s ∉ Z.rows := by
  subst eH
  have hsp : (span H : ℤ) = (M : ℤ) * p + w := by exact_mod_cast hspan
  have hUwZ : (span U : ℤ) = w := by exact_mod_cast hUw
  have hX := (mem_betaX_iff_Xw hU x).mp hx
  have hY := (mem_betaY_iff_Yw hU y).mp hy
  rw [hUwZ] at hX hY
  obtain ⟨hcal1, hcal2⟩ := hcal
  have hbX : ∀ i : Fin (w + 1), (i.val : ℤ) ∈ betaX U ↔ 1 ≤ i.val ∧ Xw U i.val = 1 := by
    intro i
    rw [mem_betaX_iff_Xw hU, hUwZ]
    have := i.isLt
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨by exact_mod_cast h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨by exact_mod_cast h1, by omega, h3⟩
  have hbY : ∀ i : Fin (w + 1), (i.val : ℤ) ∈ betaY U ↔ i.val < w ∧ Yw U i.val = 1 := by
    intro i
    rw [mem_betaY_iff_Yw hU, hUwZ]
    constructor
    · rintro ⟨-, h2, h3⟩; exact ⟨by exact_mod_cast h2, h3⟩
    · rintro ⟨h2, h3⟩; exact ⟨by omega, by exact_mod_cast h2, h3⟩
  have hbitU : ∀ k : ℤ, 0 ≤ k → k ≤ w → Xw U k = 0 ∨ Xw U k = 1 := fun k h0 h1 =>
    Xw_bit hU h0 (by omega)
  have hbitUY : ∀ k : ℤ, 0 ≤ k → k ≤ w → Yw U k = 0 ∨ Yw U k = 1 := fun k h0 h1 =>
    Yw_bit hU h0 (by omega)
  have hrotX : ∀ i : ℤ, 0 ≤ i → i ≤ w → Xw (rotate H) i = Yw H ((span H : ℤ) - i) := by
    intro i h0 h1
    have h := (terminal_closed_words_rotate hH (x := (span H : ℤ) - i) (by omega) (by omega)).1
    rwa [sub_sub_cancel] at h
  have hrotY : ∀ i : ℤ, 0 ≤ i → i ≤ w → Yw (rotate H) i = Xw H ((span H : ℤ) - i) := by
    intro i h0 h1
    have h := (terminal_closed_words_rotate hH (x := (span H : ℤ) - i) (by omega) (by omega)).2
    rwa [sub_sub_cancel] at h
  have hs0 : 1 ≤ s.val := by
    have := (hbX s).mp (by rw [hsx]; exact hx); exact this.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := ((hC 0).2.mp h).1; simp at this
  · intro h; have := ((hCo 0).2.mp h).1; simp at this
  · -- C.rows ⊆ V.rows
    intro i hi
    obtain ⟨h1, h2⟩ := (hC i).1.mp hi
    have hh := (hcal1 i.val (by omega) (by have := i.isLt; omega)).1
    rw [(hV i).1, hbX]
    refine ⟨h1, ?_⟩
    have hb := hbitU i.val (by omega) (by have := i.isLt; omega)
    split_ifs at hh <;> omega
  · -- C.rows ⊆ Z.rows
    intro i hi
    obtain ⟨h1, h2⟩ := (hC i).1.mp hi
    have hh := (hcal1 i.val (by omega) (by have := i.isLt; omega)).1
    rw [hZr, Finset.mem_erase, (hV i).1, hbX]
    have hb := hbitU i.val (by omega) (by have := i.isLt; omega)
    refine ⟨fun he => ?_, h1, ?_⟩
    · have : (i.val : ℤ) = x := by rw [he, hsx]
      rw [if_pos this] at hh; omega
    · split_ifs at hh <;> omega
  · -- V.cols ⊆ insert 0 C.cols
    intro i hi
    rw [Finset.mem_insert]
    rw [(hV i).2, hbY] at hi
    by_cases h0 : i.val = 0
    · left; exact Fin.ext h0
    · right
      refine (hC i).2.mpr ⟨by omega, ?_⟩
      have hh := (hcal1 i.val (by omega) (by have := i.isLt; omega)).2
      omega
  · -- Z.cols ⊆ insert 0 C.cols
    intro i hi
    rw [Finset.mem_insert]
    rw [hZc, Finset.mem_erase, (hV i).2, hbY] at hi
    by_cases h0 : i.val = 0
    · left; exact Fin.ext h0
    · right
      refine (hC i).2.mpr ⟨by omega, ?_⟩
      have hh := (hcal1 i.val (by omega) (by have := i.isLt; omega)).2
      omega
  · -- Co.rows ⊆ Vo.rows
    intro i hi
    obtain ⟨h1, h2⟩ := (hCo i).1.mp hi
    have hil := i.isLt
    have hrv : (i.rev.val : ℤ) = (w : ℤ) - i.val := by simp [Fin.val_rev]; omega
    have hr := hrotX i.val (by omega) (by omega)
    have hk : (span H : ℤ) - i.val = (M : ℤ) * p + (i.rev.val : ℤ) := by rw [hsp, hrv]; ring
    have hh := (hcal2 (i.rev.val : ℤ) (by omega) (by omega)).2
    rw [hr, hk] at h2
    have hbb := hbitUY (i.rev.val : ℤ) (by omega) (by omega)
    rw [(hVo i).1, (hV i.rev).2, hbY]
    refine ⟨by omega, ?_⟩
    split_ifs at hh <;> omega
  · -- Co.rows ⊆ Zo.rows
    intro i hi
    obtain ⟨h1, h2⟩ := (hCo i).1.mp hi
    have hil := i.isLt
    have hrv : (i.rev.val : ℤ) = (w : ℤ) - i.val := by simp [Fin.val_rev]; omega
    have hr := hrotX i.val (by omega) (by omega)
    have hk : (span H : ℤ) - i.val = (M : ℤ) * p + (i.rev.val : ℤ) := by rw [hsp, hrv]; ring
    have hh := (hcal2 (i.rev.val : ℤ) (by omega) (by omega)).2
    rw [hr, hk] at h2
    have hbb := hbitUY (i.rev.val : ℤ) (by omega) (by omega)
    rw [(hZo i).1, hZc, Finset.mem_erase, (hV i.rev).2, hbY]
    refine ⟨fun he => ?_, by omega, ?_⟩
    · have : (i.rev.val : ℤ) = y := by rw [he, hty]
      rw [if_pos this] at hh
      have hYy := hY.2.2
      rw [← this] at hYy
      omega
    · split_ifs at hh <;> omega
  · -- Vo.cols ⊆ insert 0 Co.cols
    intro i hi
    rw [Finset.mem_insert]
    have hil := i.isLt
    have hrv : (i.rev.val : ℤ) = (w : ℤ) - i.val := by simp [Fin.val_rev]; omega
    rw [(hVo i).2, (hV i.rev).1, hbX] at hi
    by_cases h0 : i.val = 0
    · left; exact Fin.ext h0
    · right
      refine (hCo i).2.mpr ⟨by omega, ?_⟩
      have hr := hrotY i.val (by omega) (by omega)
      have hk : (span H : ℤ) - i.val = (M : ℤ) * p + (i.rev.val : ℤ) := by rw [hsp, hrv]; ring
      have hh := (hcal2 (i.rev.val : ℤ) (by omega) (by omega)).1
      rw [hr, hk, hh]
      exact hi.2
  · -- Zo.cols ⊆ insert 0 Co.cols
    intro i hi
    rw [Finset.mem_insert]
    have hil := i.isLt
    have hrv : (i.rev.val : ℤ) = (w : ℤ) - i.val := by simp [Fin.val_rev]; omega
    rw [(hZo i).2, hZr, Finset.mem_erase, (hV i.rev).1, hbX] at hi
    by_cases h0 : i.val = 0
    · left; exact Fin.ext h0
    · right
      refine (hCo i).2.mpr ⟨by omega, ?_⟩
      have hr := hrotY i.val (by omega) (by omega)
      have hk : (span H : ℤ) - i.val = (M : ℤ) * p + (i.rev.val : ℤ) := by rw [hsp, hrv]; ring
      have hh := (hcal2 (i.rev.val : ℤ) (by omega) (by omega)).1
      rw [hr, hk, hh]
      exact hi.2.2
  · rw [(hV s).1, hbX]; exact (hbX s).mp (by rw [hsx]; exact hx)
  · rw [hZr]; simp

end SkewRestorationBash
