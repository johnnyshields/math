/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/HeadIncl.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.RibbonJoin

/-!
# The head inclusions at one head

`Ribbon.headSupp_incl_at_of_sel`: the statement of `Ribbon.headSupp_incl_of_sel` at a single internal
head `j`, from the inclusions of the window selections at the two windows `j p` and `(M - j) p` only.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
  SkewRestorationClock

/-- **`hincl` at one head from the inclusions of the window selections at that head.** -/
theorem headSupp_incl_at_of_sel {r : ℕ} (P : Profile (r + 1)) {p w M : ℕ} (hp : 1 ≤ p)
    (hconn : IsConnectedSkew P.cells) (hN : Prof.span P = M * p + w)
    (hw0 : 0 + (w + 1) ≤ Prof.span P + 1) {j : ℕ} (h1 : 1 ≤ j) (h2 : j < M)
    (hA : ∀ hws : j * p + (w + 1) ≤ Prof.span P + 1,
      Incl w (j * p) hw0 hws (Finset.univ.image (Prof.properCol P))
        (Finset.univ.image (Prof.properRow P)))
    (hB : ∀ hws : (M - j) * p + (w + 1) ≤ Prof.span P + 1,
      Incl w ((M - j) * p) hw0 hws ((Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding)
        ((Finset.univ.image (Prof.properCol P)).map Fin.revPerm.toEmbedding)) :
    headSupp P.cells p w j ⊆ headSupp P.cells p w 0 ∧
        headSupp P.cells p w M ⊆ headSupp P.cells p w j := by
  classical
  have hword : ∀ k, wordX P.cells k = 0 ∨ wordX P.cells k = 1 := fun k => by
    rw [Prof.wordX_cells]; split_ifs <;> simp
  have hwordY : ∀ k, wordY P.cells k = 0 ∨ wordY P.cells k = 1 := fun k => by
    rw [Prof.wordY_cells]; split_ifs <;> simp
  have hjp : 0 < j * p := Nat.mul_pos (by omega) (by omega)
  have hmp : j * p ≤ M * p := Nat.mul_le_mul_right p h2.le
  have hjlt : j * p < M * p := Nat.mul_lt_mul_of_pos_right h2 (by omega)
  have hMp : 0 < M * p := by omega
  have hmp' : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
  have hws : j * p + (w + 1) ≤ Prof.span P + 1 := by omega
  have hwM : M * p + (w + 1) ≤ Prof.span P + 1 := by omega
  have hwb : (M - j) * p + (w + 1) ≤ Prof.span P + 1 := by omega
  have hspanE : SkewGluing.span P.cells = M * p + w := by rw [Prof.span_cells]; exact hN
  set m := Prof.span P with hm
  set Ci := Finset.univ.image (Prof.properCol P) with hCi
  set Ii := Finset.univ.image (Prof.properRow P) with hIi
  have hAj := hA hws
  have hBj := hB hwb
  constructor
  · rintro ⟨ℓ, r⟩ hmem
    rw [mem_headSupp_iff] at hmem ⊢
    obtain ⟨hr, hs⟩ := hmem
    refine ⟨hr, ?_⟩
    cases ℓ
    · -- the label X: the row r of the head 0 lies in the head j
      simp only [support] at hs ⊢
      by_contra hne
      have hX0 : wordX P.cells (0 * p + r) = 1 := by
        rcases hword (0 * p + r) with h | h
        · exfalso; apply hne; rw [h]; norm_num
        · exact h
      have hmem0 : (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel 0 w hw0 Ii :=
        (mem_winSel_rows P hw0 _).mpr ⟨by simpa using hX0, by simp; omega⟩
      have hmemj := hAj.1 hmem0
      have := ((mem_winSel_rows P hws _).mp hmemj).1
      simp only at this
      omega
    · -- the label Y: the column of the head j lies in the head 0
      simp only [support] at hs ⊢
      by_cases hr0 : r = 0
      · subst hr0; simpa using wordY_zero P.cells
      · have hx : (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel (j * p) w hws Ci :=
          (mem_winSel_cols P hws _).mpr ⟨hs, by simp; omega⟩
        rcases Finset.mem_insert.mp (hAj.2 hx) with h | h
        · exfalso; apply hr0; simpa [Fin.ext_iff] using h
        · simpa using ((mem_winSel_cols P hw0 _).mp h).1
  · rintro ⟨ℓ, r⟩ hmem
    rw [mem_headSupp_iff] at hmem ⊢
    obtain ⟨hr, hs⟩ := hmem
    refine ⟨hr, ?_⟩
    have hwr : (m + 1 - ((M - j) * p + (w + 1))) = j * p := by omega
    have hw0r : (m + 1 - (0 + (w + 1))) = M * p := by omega
    have hrw : (m + 1 - ((M - j) * p + (w + 1))) + (w + 1) ≤ m + 1 := by omega
    have hrw0 : (m + 1 - (0 + (w + 1))) + (w + 1) ≤ m + 1 := by omega
    cases ℓ
    · -- X: the row r of the head j lies in the head M
      simp only [support] at hs ⊢
      by_contra hne
      have hXj : wordX P.cells (j * p + r) = 1 := by
        rcases hword (j * p + r) with h | h
        · exfalso; apply hne; rw [h]; norm_num
        · exact h
      have hmj : (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel (j * p) w hws Ii :=
        (mem_winSel_rows P hws _).mpr ⟨hXj, by simp; omega⟩
      have hrev : Fin.rev (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel ((M - j) * p) w hwb
          (Ii.map Fin.revPerm.toEmbedding) := by
        rw [mem_winSel_rev hwb hrw, Fin.rev_rev, winSel_congr_pos hwr hrw hws]
        exact hmj
      rcases Finset.mem_insert.mp (hBj.2 hrev) with h | h
      · have : r = w := by
          have := congrArg Fin.val h
          simp [Fin.val_rev] at this; omega
        subst this
        have := wordX_span hconn
        rw [hspanE] at this
        simp at hs
        omega
      · rw [mem_winSel_rev hw0 hrw0, Fin.rev_rev, winSel_congr_pos hw0r hrw0 hwM] at h
        have := ((mem_winSel_rows P hwM _).mp h).1
        simp only at this
        omega
    · -- Y: the column of the head M lies in the head j
      simp only [support] at hs ⊢
      have hx : (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel (M * p) w hwM Ci :=
        (mem_winSel_cols P hwM _).mpr ⟨hs, by simp; omega⟩
      have hrev : Fin.rev (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel 0 w hw0
          (Ci.map Fin.revPerm.toEmbedding) := by
        rw [mem_winSel_rev hw0 hrw0, Fin.rev_rev, winSel_congr_pos hw0r hrw0 hwM]
        exact hx
      have hrev' := hBj.1 hrev
      rw [mem_winSel_rev hwb hrw, Fin.rev_rev, winSel_congr_pos hwr hrw hws] at hrev'
      exact ((mem_winSel_cols P hws _).mp hrev').1

end SkewRestorationClock.Ribbon
