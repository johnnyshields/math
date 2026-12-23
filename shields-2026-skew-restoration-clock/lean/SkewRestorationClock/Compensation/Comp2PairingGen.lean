/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.N17Unique

/-!
# The index pairing of the proper selection

The pairing `ζ_i -> ξ_{i+1}` of the proper selection of a profile is order preserving and weak
(`indexPairing_mono`, `indexPairing_weak`), so the proper padded inverse of the transported board
`castBoard P hm'` has a selection with an order-paired weak selection (`castBoard_pairing`).  This
is the witness that the hypotheses of the unique-end inclusions are satisfiable.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows Matrix PowerSeries

/-- The columns `ζ_i` of the proper selection, as a function on `Fin n` into the selection. -/
def colSel {n : ℕ} (P : Profile n) (i : Fin n) : Finset.univ.image (Prof.properCol P) :=
  ⟨Prof.properCol P i, by simp⟩

/-- The rows `ξ_{i+1}` of the proper selection, as a function on `Fin n` into the selection. -/
def rowSel {n : ℕ} (P : Profile n) (i : Fin n) : Finset.univ.image (Prof.properRow P) :=
  ⟨Prof.properRow P i, by simp⟩

theorem colSel_bij {n : ℕ} (P : Profile n) : Function.Bijective (colSel P) :=
  ⟨fun a b h => Prof.properCol_injective P (congrArg Subtype.val h), fun ⟨c, hc⟩ => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨i, rfl⟩⟩

theorem rowSel_bij {n : ℕ} (P : Profile n) : Function.Bijective (rowSel P) :=
  ⟨fun a b h => Prof.properRow_injective P (congrArg Subtype.val h), fun ⟨c, hc⟩ => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨i, rfl⟩⟩

/-- The index pairing `ζ_i -> ξ_{i+1}` of the proper selection of `P`. -/
noncomputable def indexPairing {n : ℕ} (P : Profile n) :
    (Finset.univ.image (Prof.properCol P)) ≃ (Finset.univ.image (Prof.properRow P)) :=
  (Equiv.ofBijective (colSel P) (colSel_bij P)).symm.trans
    (Equiv.ofBijective (rowSel P) (rowSel_bij P))

theorem indexPairing_col {n : ℕ} (P : Profile n) (i : Fin n) :
    ((indexPairing P (colSel P i) : Finset.univ.image (Prof.properRow P)) :
      Fin (Prof.span P + 1)) = Prof.properRow P i := by
  unfold indexPairing
  rw [Equiv.trans_apply]
  have : (Equiv.ofBijective (colSel P) (colSel_bij P)).symm (colSel P i) = i :=
    (Equiv.symm_apply_eq _).2 rfl
  rw [this]
  rfl

theorem indexPairing_val {n : ℕ} (P : Profile n) (c : Finset.univ.image (Prof.properCol P)) :
    ∃ i : Fin n, ((c : Fin (Prof.span P + 1)) = Prof.properCol P i) ∧
      ((indexPairing P c : Fin (Prof.span P + 1)) = Prof.properRow P i) := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
  exact ⟨i, rfl, indexPairing_col P i⟩

theorem indexPairing_mono {n : ℕ} (P : Profile n) :
    ∀ c d : Finset.univ.image (Prof.properCol P),
      ((c : Fin (Prof.span P + 1)) : ℕ) < (d : Fin (Prof.span P + 1)) →
      ((indexPairing P c : Fin (Prof.span P + 1)) : ℕ) <
        ((indexPairing P d : Fin (Prof.span P + 1)) : ℕ) := by
  intro c d hcd
  obtain ⟨i, hi, hie⟩ := indexPairing_val P c
  obtain ⟨j, hj, hje⟩ := indexPairing_val P d
  rw [hie, hje]
  rw [hi, hj] at hcd
  simp only [Prof.properCol, Prof.colIdx, Prof.properRow, Prof.rowIdx] at hcd ⊢
  have z1 := P.zeta_nonneg i.castSucc
  have z2 := P.zeta_nonneg j.castSucc
  have x1 := P.xi_pos i.succ
  have x2 := P.xi_pos j.succ
  have hz : P.zeta i.castSucc < P.zeta j.castSucc := by simp at hcd; omega
  have hij : j.castSucc < i.castSucc := by
    by_contra hn
    have := P.zeta_strictAnti.antitone (not_lt.mp hn)
    omega
  have hij' : j.succ < i.succ := by
    have : j < i := hij
    exact Fin.succ_lt_succ_iff.mpr this
  have := P.xi_strictAnti hij'
  omega

theorem indexPairing_weak {n : ℕ} (P : Profile n) :
    ∀ c : Finset.univ.image (Prof.properCol P),
      ((c : Fin (Prof.span P + 1)) : ℕ) ≤ ((indexPairing P c : Fin (Prof.span P + 1)) : ℕ) := by
  intro c
  obtain ⟨i, hi, hie⟩ := indexPairing_val P c
  rw [hie, hi]
  simp only [Prof.properCol, Prof.colIdx, Prof.properRow, Prof.rowIdx]
  have := P.zeta_le_xi_succ i
  have := P.zeta_nonneg i.castSucc
  omega

/-- The proper selection of a transported board, with its index pairing. -/
theorem castBoard_pairing {n : ℕ} (P : Profile n) {m' : ℕ} (hm' : Prof.span P = m') :
    ∃ (CH IH : Finset (Fin (m' + 1)))
      (_ : IsPaddedInverse (mulMat m' jtSeries) (castBoard P hm') CH IH) (e : CH ≃ IH),
      (∀ c d : CH, ((c : Fin (m' + 1)) : ℕ) < (d : Fin (m' + 1)) →
        ((e c : Fin (m' + 1)) : ℕ) < ((e d : Fin (m' + 1)) : ℕ)) ∧
      ∀ c : CH, ((c : Fin (m' + 1)) : ℕ) ≤ ((e c : Fin (m' + 1)) : ℕ) := by
  subst hm'
  exact ⟨_, _, Prof.isPaddedInverse_properPaddedInverse P, indexPairing P, indexPairing_mono P,
    indexPairing_weak P⟩

end SkewRestorationClock.Cell
