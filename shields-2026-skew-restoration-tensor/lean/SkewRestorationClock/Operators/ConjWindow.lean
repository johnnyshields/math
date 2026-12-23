/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ConjWindow.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.ConjBoards

/-!
# Window selections of conjugate boards, and the turn

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): the rows half of the support inclusion is the columns half for the
conjugate profile.

Two selections `(C, I)` (in `Fin (k + 1)`) and `(Cc, Ic)` (in `Fin (k' + 1)`) are conjugate at span
`m` when `natSet Cc` is the set of positions of `[1, m - 1]` outside `natSet I` and `natSet Ic` the
positions outside `natSet C` (the relation of the selections of a profile and of its conjugate,
`mem_natC_conj`).  For a window `[a, a + w]` inside `[1, m - 1]` whose selection is that of a
profile
`P` of span `w`, the window selection of `(Cc, Ic)` is that of `conjProfile P`
(`win_conj_C`, `win_conj_I`), and a column inclusion for `Cc` between the window and the initial
window is the row inclusion `I_0 ⊆ I_a` (`rows_of_conj_cols`).  The turned selections
`(I.map rev, C.map rev)` and `(Ic.map rev, Cc.map rev)` are again conjugate (`conj_turn_C`,
`conj_turn_I`).  `chi_antiT`: the terminal value `[z^m] V` of a board and of its turn agree.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix PowerSeries SkewGluing

/-- Turning a selection twice is the identity. -/
theorem map_rev_rev {k : ℕ} (S : Finset (Fin (k + 1))) :
    (S.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = S := by
  rw [Finset.map_map]
  ext x
  simp [Finset.mem_map]

/-- **The terminal value of a board and of its turn agree**: `[z^m] V_L = [z^m] V_{L^*}`. -/
theorem chi_antiT {K : Type*} [Field K] {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (H : K⟦X⟧) : coeff m (valueV m (antiT L) H) = coeff m (valueV m L H) := by
  have key : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) K, coeff m (valueV m M H) =
      coeff m H - ∑ c : Fin (m + 1), ∑ i : Fin (m + 1),
        M c i * coeff (i : ℕ) H * coeff (m - (c : ℕ)) H := by
    intro M
    set w : Fin (m + 1) → K := M *ᵥ coeffVec m H with hw
    have h1 : coeff m (valueV m M H) = coeff m H - coeff m (ofVec m w * H) := by
      rw [valueV, unitU, mul_sub, mul_one, map_sub, mul_comm H (ofVec m w)]
    have h2 : coeff m (ofVec m w * H) = ∑ c : Fin (m + 1), w c * coeff (m - (c : ℕ)) H := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [← Fin.sum_univ_eq_sum_range (fun k => coeff k (ofVec m w) * coeff (m - k) H) (m + 1)]
      exact Finset.sum_congr rfl fun c _ => by rw [coeff_ofVec_fin]
    rw [h1, h2]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hw, Matrix.mulVec, dotProduct, coeffVec, Finset.sum_mul]
  rw [key, key]
  congr 1
  have e : ∀ i' c' : Fin (m + 1), antiT L (Fin.revPerm c') (Fin.revPerm i') *
      coeff ((Fin.revPerm i' : Fin (m + 1)) : ℕ) H * coeff (m - ((Fin.revPerm c' : Fin (m + 1)) :
        ℕ)) H =
      L i' c' * coeff (c' : ℕ) H * coeff (m - (i' : ℕ)) H := by
    intro i' c'
    have h1 := i'.2
    have h2 := c'.2
    simp only [antiT_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
    rw [show m + 1 - ((i' : ℕ) + 1) = m - (i' : ℕ) by omega,
      show m - (m + 1 - ((c' : ℕ) + 1)) = (c' : ℕ) by omega]
    ring
  calc ∑ c : Fin (m + 1), ∑ i : Fin (m + 1), antiT L c i * coeff (i : ℕ) H * coeff (m - (c : ℕ)) H
      = ∑ i : Fin (m + 1), ∑ c : Fin (m + 1), antiT L c i * coeff (i : ℕ) H *
          coeff (m - (c : ℕ)) H := Finset.sum_comm
    _ = ∑ i' : Fin (m + 1), ∑ c : Fin (m + 1), antiT L c (Fin.revPerm i') *
          coeff ((Fin.revPerm i' : Fin (m + 1)) : ℕ) H * coeff (m - (c : ℕ)) H :=
        (Equiv.sum_comp Fin.revPerm (fun i => ∑ c : Fin (m + 1), antiT L c i * coeff (i : ℕ) H *
          coeff (m - (c : ℕ)) H)).symm
    _ = ∑ i' : Fin (m + 1), ∑ c' : Fin (m + 1), antiT L (Fin.revPerm c') (Fin.revPerm i') *
          coeff ((Fin.revPerm i' : Fin (m + 1)) : ℕ) H *
          coeff (m - ((Fin.revPerm c' : Fin (m + 1)) : ℕ)) H :=
        Finset.sum_congr rfl fun i' _ =>
          (Equiv.sum_comp Fin.revPerm (fun c => antiT L c (Fin.revPerm i') *
            coeff ((Fin.revPerm i' : Fin (m + 1)) : ℕ) H * coeff (m - (c : ℕ)) H)).symm
    _ = ∑ i' : Fin (m + 1), ∑ c' : Fin (m + 1), L i' c' * coeff (c' : ℕ) H *
          coeff (m - (i' : ℕ)) H :=
        Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun c' _ => e i' c'

/-- The conjugate relation of two selections survives the turn. -/
theorem conj_rel_turn {k k' m : ℕ} (hk : k = m) (hk' : k' = m) {X : Finset (Fin (k + 1))}
    {Xc : Finset (Fin (k' + 1))}
    (hrel : ∀ y : ℕ, y ∈ natSet Xc ↔ 1 ≤ y ∧ y + 1 ≤ m ∧ y ∉ natSet X) :
    ∀ y : ℕ, y ∈ natSet (Xc.map Fin.revPerm.toEmbedding) ↔
      1 ≤ y ∧ y + 1 ≤ m ∧ y ∉ natSet (X.map Fin.revPerm.toEmbedding) := by
  subst hk hk'
  intro y
  rw [mem_natSet_map_rev, mem_natSet_map_rev, hrel]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, by omega, fun ⟨_, hA⟩ => h4 hA⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, by omega, fun hA => h3 ⟨by omega, hA⟩⟩

/-- **The window selection of the conjugate of a head: the columns.** -/
theorem win_conj_C {k k' m a w n : ℕ} (P : Profile n) (hs : Prof.span P = w) (hw0 : 0 < w)
    (hw : a + (w + 1) ≤ k + 1) (hwc : a + (w + 1) ≤ k' + 1) (ha1 : 1 ≤ a)
    (hbm : a + (w + 1) ≤ m) {I : Finset (Fin (k + 1))} {Cc : Finset (Fin (k' + 1))}
    (hIs : winSel a w hw I = insert (Fin.last w) (Prof.selI P w))
    (hrel : ∀ y : ℕ, y ∈ natSet Cc ↔ 1 ≤ y ∧ y + 1 ≤ m ∧ y ∉ natSet I) :
    winSel a w hwc Cc = insert 0 (Prof.selC (conjProfile P) w) := by
  ext x
  rw [mem_insert_selC_conj P hs hw0, ← hIs, mem_winSel_iff, mem_winSel_iff, hrel]
  have := x.2
  constructor
  · rintro ⟨_, _, h3⟩ h4
    exact h3 h4
  · intro h
    exact ⟨by omega, by omega, h⟩

/-- **The window selection of the conjugate of a head: the rows.** -/
theorem win_conj_I {k k' m a w n : ℕ} (P : Profile n) (hs : Prof.span P = w) (hw0 : 0 < w)
    (hw : a + (w + 1) ≤ k + 1) (hwc : a + (w + 1) ≤ k' + 1) (ha1 : 1 ≤ a)
    (hbm : a + (w + 1) ≤ m) {C : Finset (Fin (k + 1))} {Ic : Finset (Fin (k' + 1))}
    (hCs : winSel a w hw C = insert 0 (Prof.selC P w))
    (hrel : ∀ y : ℕ, y ∈ natSet Ic ↔ 1 ≤ y ∧ y + 1 ≤ m ∧ y ∉ natSet C) :
    winSel a w hwc Ic = insert (Fin.last w) (Prof.selI (conjProfile P) w) := by
  ext x
  rw [mem_insert_selI_conj P hs hw0, ← hCs, mem_winSel_iff, mem_winSel_iff, hrel]
  have := x.2
  constructor
  · rintro ⟨_, _, h3⟩ h4
    exact h3 h4
  · intro h
    exact ⟨by omega, by omega, h⟩

/-- **The rows half from the columns half of the conjugate.**  If the columns of the conjugate
window are columns of the initial window, the rows of the initial window are rows of the window. -/
theorem rows_of_conj_cols {k k' m a w : ℕ} (hw0 : 0 + (w + 1) ≤ k + 1) (hw : a + (w + 1) ≤ k + 1)
    (hw0c : 0 + (w + 1) ≤ k' + 1) (hwc : a + (w + 1) ≤ k' + 1) (ha1 : 1 ≤ a)
    (hbm : a + (w + 1) ≤ m) {I : Finset (Fin (k + 1))} {Cc : Finset (Fin (k' + 1))}
    (hI1 : ∀ y ∈ natSet I, 1 ≤ y)
    (hrel : ∀ y : ℕ, y ∈ natSet Cc ↔ 1 ≤ y ∧ y + 1 ≤ m ∧ y ∉ natSet I)
    (hconc : ∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel a w hwc Cc → winEmb 0 w hw0c x ∈ Cc) :
    winSel 0 w hw0 I ⊆ winSel a w hw I := by
  intro x hx
  by_contra hne
  rw [mem_winSel_iff] at hx hne
  rw [zero_add] at hx
  have hx0 : x ≠ 0 := by
    intro h0
    have := hI1 _ hx
    rw [h0] at this
    simp at this
  have hxc : x ∈ winSel a w hwc Cc := by
    rw [mem_winSel_iff, hrel]
    have := x.2
    exact ⟨by omega, by omega, hne⟩
  have h3 := hconc x hx0 hxc
  have h4 : (0 + (x : ℕ)) ∈ natSet Cc := (mem_natSet_iff Cc _).mpr h3
  rw [hrel, zero_add] at h4
  exact h4.2.2 hx

end SkewRestorationClock.Operators
