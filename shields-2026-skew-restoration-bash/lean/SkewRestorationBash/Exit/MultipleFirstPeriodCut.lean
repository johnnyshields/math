/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkWords
import SkewRestorationBash.Exit.MultipleBracketTops
import SkewRestorationBash.OrdinaryPinchConsumer

/-!
# The first-period cut of a link

The link of two occurrences starts at the least column `a p` of the lower one.  Its own diagram has
a square cut at `p` when the lower occurrence's first period has one, even though the mate has none
at `(a + 1) p`: the occurrence's start column is a proper column of the mate and the excluded last
column of the link.  The cut is read off the word height: the link's closed words on `(0, p)` are
those of the occurrence (`link_words_transfer`, then the placed words of the mate), so
`hwd Q (p - 1)` is `hwd C (p - 1)` of the occurrence's chart `C`, which is `1`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

section Cut

variable {F v u n' : ℕ}

/-- **The link has a square cut at `p` when the lower occurrence's chart has.** -/
theorem link_first_period_cut {H C : Diagram} (hH : IsConnectedSkew H) (hC : IsConnectedSkew C)
    (h : LinkHyps (cellProfile H).2 F v u n') (Q : SkewGluing.Profile n')
    (hQx : Q.xi = (linkBoard (cellProfile H).2 h).row)
    (hQz : Q.zeta = (linkBoard (cellProfile H).2 h).col)
    (hLcut : ∀ hlt : F + n' + 3 ≤ (cellProfile H).1, (cellProfile H).2.xi ⟨F + n' + 3, by omega⟩ <
      (cellProfile H).2.zeta ⟨F + n' + 1, by have := h.hL; omega⟩)
    (hFcut : ∀ hF : 0 < F, (cellProfile H).2.xi ⟨F + 1, by have := h.hL; omega⟩ <
      (cellProfile H).2.zeta ⟨F - 1, by have := h.hL; omega⟩)
    {p z S : ℕ} (hp : 0 < p) (hSp : p ≤ S)
    (hz : (cellProfile H).2.zeta ⟨F + n' + 1, by have := h.hL; omega⟩ = (z : ℤ))
    (hξ : (cellProfile H).2.xi ⟨u + 1, by have := h.hL; have := h.huL; omega⟩ = ((z + S : ℕ) : ℤ))
    (hsep : (cellProfile H).2.xi ⟨u + 1, by have := h.hL; have := h.huL; omega⟩ <
      (cellProfile H).2.zeta ⟨v, by have := h.hL; have := h.hvu; have := h.huL; omega⟩)
    (hzp : z + p < span H)
    (hwords : ∀ k : ℕ, 0 < k → k < p →
      Xw H ((z + k : ℕ) : ℤ) = Xw C (k : ℤ) ∧ Yw H ((z + k : ℕ) : ℤ) = Yw C (k : ℤ))
    (hCcut : HasPhysicalSquareCutBefore C p) (hCp : p - 1 < span C) :
    HasPhysicalSquareCutBefore Q.cells p := by
  have hL := h.hL
  have hvu := h.hvu
  have huL := h.huL
  have hFv := h.hFv
  have hconnQ : IsConnectedSkew Q.cells := Q.isConnectedSkew_cells
  let Qc := SkewRibbonPeriod.toCornerProfile Q
  have hspanQ : (span Q.cells : ℤ) = Q.xi 0 := by
    change (CornerGluing.span Qc.cells : ℤ) = _
    rw [Qc.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
    rfl
  -- the link is taller than `p`
  have hS0 : (cellProfile H).2.zeta ⟨v, by omega⟩ ≤ (cellProfile H).2.xi ⟨F + 1, by omega⟩ := by
    have h1 : (cellProfile H).2.zeta ⟨v, by omega⟩ ≤ (cellProfile H).2.zeta ⟨F, by omega⟩ :=
      (cellProfile H).2.zeta_strictAnti.antitone (Fin.mk_le_mk.mpr h.hFv)
    exact h1.trans ((cellProfile H).2.zeta_le_xi_succ ⟨F, by omega⟩)
  have htop := link_top (cellProfile H).2 h Q hQx
    (S := (cellProfile H).2.xi ⟨F + 1, by omega⟩ - (cellProfile H).2.zeta ⟨v, by omega⟩) rfl
  have hQxi : (S : ℤ) < Q.xi 0 := by
    have h4 : (Q.topVar : ℤ) = Q.xi 0 := Q.topVar_coe
    have h5 : (((Q.topVar : ℕ) : ℤ)) = Q.xi 0 := h4
    rw [← h5, htop, hz]
    rw [hξ] at hsep
    push_cast at hsep
    linarith
  have hpQ : p - 1 < span Q.cells := by
    have : (((p - 1 : ℕ)) : ℤ) < (span Q.cells : ℤ) := by
      rw [hspanQ]
      have : ((p : ℕ) : ℤ) ≤ (S : ℤ) := by exact_mod_cast hSp
      have h6 : (((p - 1 : ℕ)) : ℤ) < (p : ℤ) := by
        have : 0 < p := hp
        omega
      linarith
    exact_mod_cast this
  have hQcut := physical_square_cut_after_iff_word_height hconnQ hpQ
  have hCcut' := (physical_square_cut_after_iff_word_height hC hCp).mp (by
    rwa [Nat.sub_add_cancel hp] at *)
  rw [← Nat.sub_add_cancel hp, hQcut]
  rw [← hCcut']
  unfold hwd
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  by_cases h0 : i = 0
  · subst h0; simp [Xw_zero, Yw_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = (k : ℤ) := ⟨i.toNat, (Int.toNat_of_nonneg hi.1).symm⟩
    have hk0 : 0 < k := by
      have : k ≠ 0 := fun e => h0 (by rw [e]; rfl)
      omega
    have hkp : k < p := by
      have := hi.2
      have : (k : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by simpa using this
      omega
    have hkz : k + z < span H := by omega
    have hk : (k : ℤ) < Q.xi 0 := by
      have : (k : ℤ) < (S : ℤ) := by exact_mod_cast (by omega : k < S)
      linarith
    have hdelR : ((k + z : ℕ) : ℤ) ≠ (cellProfile H).2.xi ⟨u + 1, by omega⟩ := by
      rw [hξ]; push_cast; omega
    have hdelC : ((k + z : ℕ) : ℤ) ≠ (cellProfile H).2.zeta ⟨v, by omega⟩ := by
      have : ((k + z : ℕ) : ℤ) < (cellProfile H).2.xi ⟨u + 1, by omega⟩ := by
        rw [hξ]; push_cast; omega
      intro e
      rw [e] at this
      linarith
    obtain ⟨hx, hy⟩ := link_words_transfer hH h Q hQx hQz hLcut hFcut hk0 hk hz hkz hdelR hdelC
    obtain ⟨hx', hy'⟩ := hwords k hk0 hkp
    have e : k + z = z + k := by ring
    rw [e] at hx hy
    rw [hx, hy, hx', hy']

end Cut

end SkewRestorationBash
