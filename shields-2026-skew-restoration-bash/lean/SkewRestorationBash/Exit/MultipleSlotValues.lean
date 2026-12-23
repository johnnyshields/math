/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleWindowPositions
import SkewRestorationBash.GeneralMarkSolution

/-!
# The variable slots of a link at its initial period

The link `Z` starts at the least column `ζ_L` of the later child `Y_b`, so its first period is that
child's first period read in the mate: the mate's head band at the child's start grid is the native
head band of `ω.compose A` (`child_native_head`), whose variable slots read `(x_0, y_0) = (0, 1)`
(`slot_values_initial`).  Transported through the flag lemmas of `MultipleLinkFlags`, this is the
hypothesis of `profile_hprefix_of_periodic_words` that no slot residue is an initial row and every
slot residue is an initial column of the numerator.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- **Slot values of a link at its initial period.**  `hhead` is the child's head band: the mate's
words at its start grid `a` are those of the native composite `ω.compose A` in its first period. -/
theorem link_slot_values {H : Diagram} (hH : IsConnectedSkew H)
    {F v u n' : ℕ} (h : LinkHyps (cellProfile H).2 F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard (cellProfile H).2 h).row)
    (hQz : Q.zeta = (linkBoard (cellProfile H).2 h).col)
    {ω : MarkedInner} {s t : ℤ} (hω : ω.IsLegal) (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period)
    {A : Diagram} (hA : IsConnectedSkew A) {a : ℕ}
    (hζ : (cellProfile H).2.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ =
      ((a * ω.period.toNat : ℕ) : ℤ))
    (hhead : ∀ x : ℤ, 0 ≤ x → x ≤ ω.widthZ →
      Xw H (((a * ω.period.toNat : ℕ) : ℤ) + x) = Xw (ω.compose A) x ∧
        Yw H (((a * ω.period.toNat : ℕ) : ℤ) + x) = Yw (ω.compose A) x)
    (htop : (ω.widthZ : ℤ) < Q.xi 0)
    (hin : a * ω.period.toNat + ω.width < span H)
    (hLcut : ∀ hlt : F + n' + 3 ≤ (cellProfile H).1, (cellProfile H).2.xi ⟨F + n' + 3, by omega⟩ <
      (cellProfile H).2.zeta ⟨F + n' + 1, by have := h.hL; omega⟩)
    (hFcut : ∀ hF : 0 < F, (cellProfile H).2.xi ⟨F + 1, by have := h.hL; omega⟩ <
      (cellProfile H).2.zeta ⟨F - 1, by have := h.hL; omega⟩)
    (hdelC : ∀ x : ℤ, 0 ≤ x → x ≤ ω.widthZ → x + (cellProfile H).2.zeta ⟨F + n' + 1, by
      have := h.hL; omega⟩ ≠ (cellProfile H).2.zeta ⟨v, by
        have := h.hL; have := h.hvu; have := h.huL; omega⟩) :
    (∀ r : ℕ, (r : ℤ) ∈ holesB ω.case s t → Xw Q.cells (r : ℤ) = 0) ∧
      (∀ r : ℕ, (r : ℤ) ∈ holesA ω.case s t → Yw Q.cells (r : ℤ) = 1) := by
  obtain ⟨hX0, hY0⟩ := slot_values_initial hω hph hp hA
  let Qc := SkewRibbonPeriod.toCornerProfile Q
  have hspanQ : (span Q.cells : ℤ) = Q.xi 0 := by
    change (CornerGluing.span Qc.cells : ℤ) = _
    rw [Qc.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
    rfl
  have hwZ : ω.widthZ = (ω.width : ℤ) := rfl
  have hconn : IsConnectedSkew Q.cells := Q.isConnectedSkew_cells
  have hp0 : 0 < ω.period.toNat := by have := hω.period_pos; omega
  -- positions of the mate corresponding to a slot residue
  have hpos (r : ℕ) (hr : (r : ℤ) ≤ ω.widthZ) :
      ((a * ω.period.toNat + r : ℕ) : ℤ) = (r : ℤ) + (cellProfile H).2.zeta
        ⟨F + n' + 1, by have := h.hL; omega⟩ := by
    rw [hζ]; push_cast; ring
  constructor
  · intro r hr
    have hrb := (SkewRibbonPeriod.holesB_bounds hph hr)
    obtain ⟨r, rfl⟩ : ∃ r' : ℕ, r' = r := ⟨r, rfl⟩
    by_cases h0 : r = 0
    · subst h0; simp [Xw_zero]
    have hrpos : 0 < r := Nat.pos_of_ne_zero h0
    have hbit := Xw_bit hconn (k := (r : ℤ)) (by positivity) (by rw [hspanQ]; omega)
    rcases hbit with hb | hb
    · exact hb
    · exfalso
      have h1 := (original_profile_proper_flag_words Qc (k := (r : ℤ)) (by exact_mod_cast hrpos)
        (by change (r : ℤ) < (span Q.cells : ℤ); rw [hspanQ]; omega)).1.mpr hb
      have h2 := (link_row_mem_iff (cellProfile H).2 h Q hQx (x := (r : ℤ))
        (by exact_mod_cast hrpos) (by omega) hLcut).mp h1
      have hyH := (rows_mem_iff_word hH (x := a * ω.period.toNat + r) (by omega)
        (by omega)).mp (by rw [hpos r hrb.2]; exact h2.1)
      have hh := (hhead (r : ℤ) (by positivity) hrb.2).1
      have e : ((a * ω.period.toNat + r : ℕ) : ℤ) = ((a * ω.period.toNat : ℕ) : ℤ) + (r : ℤ) := by
        push_cast; ring
      rw [e] at hyH
      rw [hyH, hX0 r hr] at hh
      omega
  · intro r hr
    have hrb := (SkewRibbonPeriod.holesA_bounds hph hr)
    by_cases h0 : r = 0
    · subst h0; simp [Yw_zero]
    have hrpos : 0 < r := Nat.pos_of_ne_zero h0
    have hh := (hhead (r : ℤ) (by positivity) hrb.2).2
    rw [hY0 r hr] at hh
    have e : ((a * ω.period.toNat + r : ℕ) : ℤ) = ((a * ω.period.toNat : ℕ) : ℤ) + (r : ℤ) := by
      push_cast; ring
    have hyH : ((a * ω.period.toNat + r : ℕ) : ℤ) ∈
        Set.range (fun k : Fin (cellProfile H).1 => (cellProfile H).2.zeta k.castSucc) :=
      (cols_mem_iff_word hH (x := a * ω.period.toNat + r) (by omega) (by omega)).mpr
        (by rw [e]; exact hh)
    rw [hpos r hrb.2] at hyH
    have h3 := (link_col_mem_iff (cellProfile H).2 h Q hQx hQz (x := (r : ℤ))
        (by exact_mod_cast hrpos) (by omega) hFcut).mpr
      ⟨hyH, hdelC (r : ℤ) (by positivity) hrb.2⟩
    exact (original_profile_proper_flag_words Qc (k := (r : ℤ)) (by exact_mod_cast hrpos)
      (by change (r : ℤ) < (span Q.cells : ℤ); rw [hspanQ]; omega)).2.mp h3

end SkewRestorationBash
