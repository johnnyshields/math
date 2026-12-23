/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndWindow.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import SkewRestorationClock.Operators.UniqueEndFinal
import SkewRestorationClock.Ribbon.WindowShift
import SkewRestorationClock.Ribbon.BoardColors

/-!
# The heads of a board are `HeadBoard`s

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "Let `n^σ_i(l)` indicate this color at local start `l` in head `i`".

* `colorStart_iff_mem`: `ColorStart e s x` is `x ∈ startsColor e s` for an irreducible `s`.
* `HeadBoard.ofWindow`: for a padded inverse `L` of `M_H` with an increasing weak pairing and cuts at
  the two ends of a window `[a, a + w]`, the principal block of `L` on the window is a `HeadBoard`
  (the padded inverse of the local square, with the local pairing `winPair`).
* `ofWindow_start`: its start indicator of the color `s` at the local position `x` is `1` exactly
  when `a + x` is a start of the color of the global board.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix

section Starts

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

/-- The opening column of a positive block is a start. -/
theorem isStart_openC {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) {k : ℕ} (P : PosBlock e k) :
    IsStart e P.openC := by
  intro c hc
  by_contra hn
  push Not at hn
  have h1 := compIdx_mono (e := e) (le_of_lt hc)
  rw [P.compIdx_openC] at h1
  rcases lt_or_eq_of_le h1 with hlt | heq
  · have := sorted_cut (e := e) c P.openC (by rw [P.compIdx_openC]; exact hlt)
    omega
  · have := P.openC_le heq
    have := Fin.le_def.mp this
    have := Fin.lt_def.mp hc
    omega

open Classical in
theorem colorStart_iff_mem {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Irreducible s) (x : ℕ) : ColorStart e s x ↔ x ∈ startsColor e s := by
  rw [mem_startsColor]
  constructor
  · rintro ⟨k, P, hass, hx⟩
    exact ⟨P.openC, ⟨isStart_openC he P, by rw [P.compIdx_openC]; exact hass⟩, hx⟩
  · rintro ⟨c, ⟨hst, hass⟩, rfl⟩
    rcases block_cases e he hweak (compIdx e c) ⟨c, rfl⟩ with ⟨c0, hc0, hone, hee⟩ | ⟨⟨P⟩⟩
    · exfalso
      have h1 : bdet e (compIdx e c) = 1 :=
        block_det_unit e (compIdx e) (compIdx e c) c0 hc0 hone hee
      rw [h1] at hass
      exact hs.not_isUnit (associated_one_iff_isUnit.mp hass)
    · have hopen : P.openC = c := by
        apply le_antisymm (P.openC_le rfl)
        by_contra hn
        have hlt : ((P.openC : Fin (m + 1)) : ℕ) < ((c : Fin (m + 1)) : ℕ) := not_le.mp hn
        have := compIdx_lt_of_cut (e := e) (d := ((c : Fin (m + 1)) : ℕ)) (fun c' hc' => hst c' hc')
          (c := P.openC) (c₀ := c) hlt le_rfl
        rw [P.compIdx_openC] at this
        omega
      exact ⟨_, P, hass, by rw [hopen]⟩

end Starts

section Window

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- **A cut window of a board is a head.** -/
noncomputable def HeadBoard.ofWindow
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) : HeadBoard w :=
  have hb1 := balanced_of_isCut he hweak hL hc1
  have hb2 := balanced_of_isCut he hweak hL hc2
  have hwin := hwin_of_balanced hweak hb1 hb2
  { C := Finset.univ.filter fun j => winEmb a w hw j ∈ C
    I := Finset.univ.filter fun j => winEmb a w hw j ∈ I
    e := winPair hw e hwin
    L := blk L a a (w + 1)
    hL := isPaddedInverse_blk hL hw hc1 hc2
    he := fun j j' h => winPair_mono hw he hwin j j' h
    hweak := fun j => by
      have h1 := winPair_spec hw e hwin j
      have h2 := colWinEquiv_val hw C j
      have h3 := hweak (colWinEquiv hw C j).1
      omega }

open Classical in
/-- **The start indicator of a head is that of the board.** -/
theorem ofWindow_start
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) {s : Lambda} (hs : Irreducible s) (x : ℕ) :
    (HeadBoard.ofWindow he hweak hL hw hc1 hc2).start s x = 1 ↔
      (a + x ∈ startsColor e s ∧ x < w + 1) := by
  have hb1 := balanced_of_isCut he hweak hL hc1
  have hb2 := balanced_of_isCut he hweak hL hc2
  have hwin := hwin_of_balanced hweak hb1 hb2
  unfold HeadBoard.start
  have hloc := HeadBoard.he (HeadBoard.ofWindow he hweak hL hw hc1 hc2)
  have hlw := HeadBoard.hweak (HeadBoard.ofWindow he hweak hL hw hc1 hc2)
  have key : ColorStart (HeadBoard.ofWindow he hweak hL hw hc1 hc2).e s x ↔
      (a + x ∈ startsColor e s ∧ x < w + 1) := by
    rw [colorStart_iff_mem hloc hlw hs x]
    constructor
    · intro h'
      have := (startsColor_window hw hwin hb1 hb2 s (a + x)).mpr ⟨x, h', rfl⟩
      exact ⟨this.1, by omega⟩
    · rintro ⟨hx, hxw⟩
      obtain ⟨y, hy, hyx⟩ := (startsColor_window hw hwin hb1 hb2 s (a + x)).mp
        ⟨hx, by omega, by omega⟩
      have : y = x := by omega
      subst this
      exact hy
  rw [← key]
  split_ifs with h <;> simp [h]

end Window

end SkewRestorationClock.Operators
