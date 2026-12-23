/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CopyMinor.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.CopyHeight
import SkewRestorationClock.Ribbon.Homog.UnitRank
import SkewRestorationClock.Ribbon.ExtremeEntry

/-!
# A positive height gives a nonzero extreme entry

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "A selected column in a positive component has a nonzero inverse entry
against its last row: deleting the two seats leaves a feasible sorted minor by strict internal
height."

For a padded inverse `L` of `M_𝓗[I, C]` (`mulMat m jtSeries`), `a ∈ C`, `b ∈ I`, `a ≤ b`, such that
the weak height `cnt C t - cnt I t` is at least `1` on `[a, b)`, the entry `L a b` is nonzero
(`L_ne_zero_of_height`): the square with the column `a` and the row `b` deleted is feasible, hence
invertible (`detΛ_ne_zero`), and `L` is its bordered inverse.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators Matrix Finset

variable {m : ℕ}

theorem cnt_erase_add_ite {S : Finset (Fin (m + 1))} {x : Fin (m + 1)} (hx : x ∈ S) (t : ℕ) :
    cnt (S.erase x) t + (if (x : ℕ) ≤ t then 1 else 0) = cnt S t := by
  classical
  unfold cnt
  rw [Finset.filter_erase]
  by_cases h : (x : ℕ) ≤ t
  · rw [if_pos h, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx, h⟩)]
    have : 0 < (S.filter fun c : Fin (m + 1) => (c : ℕ) ≤ t).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩
    omega
  · rw [if_neg h, Finset.erase_eq_of_notMem (by simp [h])]
    rfl

/-- **A positive height gives a nonzero extreme entry.** -/
theorem L_ne_zero_of_height {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    {a b : Fin (m + 1)} (ha : a ∈ C) (hb : b ∈ I) (hab : a ≤ b)
    (hpos : ∀ t : ℕ, (a : ℕ) ≤ t → t < (b : ℕ) → cnt I t < cnt C t) : L a b ≠ 0 := by
  classical
  have hlow : ∀ i c : Fin (m + 1), i < c → mulMat m jtSeries i c = 0 :=
    fun i c hic => mulMat_lower jtSeries i c hic
  have hH1 := cnt_le_of_paddedInverse hL hlow
  have hcard := hL.card_eq
  set C' := C.erase a with hC'
  set I' := I.erase b with hI'
  have hcard' : C'.card = I'.card := by
    rw [hC', hI', Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb, hcard]
  have hfeas : ∀ t : ℕ, cnt I' t ≤ cnt C' t := by
    intro t
    have e1 := cnt_erase_add_ite ha t
    have e2 := cnt_erase_add_ite hb t
    rw [← hC'] at e1
    rw [← hI'] at e2
    have h1 := hH1 t
    have hab' := Fin.le_def.mp hab
    by_cases hta : (a : ℕ) ≤ t
    · by_cases htb : (b : ℕ) ≤ t
      · rw [if_pos hta] at e1; rw [if_pos htb] at e2; omega
      · rw [if_pos hta] at e1; rw [if_neg htb] at e2
        have := hpos t hta (by omega)
        omega
    · rw [if_neg hta] at e1
      rw [if_neg (by omega : ¬ (b : ℕ) ≤ t)] at e2
      omega
  -- the sorted pairing of the minor
  have hsorted := sorted_of_feas (K := C') (R := I') (k := C'.card) rfl hcard'.symm hfeas
  let φ := C'.orderIsoOfFin rfl
  let ψ := I'.orderIsoOfFin hcard'.symm
  let e : C' ≃ I' := φ.symm.toEquiv.trans ψ.toEquiv
  have he : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ) := by
    intro c d hcd
    have h1 : φ.symm c < φ.symm d :=
      (OrderIso.lt_iff_lt _).mpr (Subtype.coe_lt_coe.mp (Fin.lt_def.mpr hcd))
    have h2 : ψ (φ.symm c) < ψ (φ.symm d) := (OrderIso.lt_iff_lt _).mpr h1
    exact Fin.lt_def.mp (Subtype.coe_lt_coe.mpr h2)
  have hweak : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ) := by
    intro c
    have h1 := hsorted (φ.symm c)
    have hc : ((c : C') : Fin (m + 1)) = C'.orderEmbOfFin rfl (φ.symm c) := by
      rw [← Finset.coe_orderIsoOfFin_apply]
      simp [φ]
    have hec : ((e c : I') : Fin (m + 1)) = I'.orderEmbOfFin hcard'.symm (φ.symm c) := by
      rw [← Finset.coe_orderIsoOfFin_apply]
      rfl
    rw [hc, hec]
    exact Fin.le_def.mp h1
  have hdet : (squareOf (mulMat m jtSeries) e).det ≠ 0 := by
    have hΛ := Ribbon.Homog.detΛ_ne_zero he hweak
    rw [Ribbon.det_square_jt_eq]
    exact fun h0 => hΛ ((IsFractionRing.injective _ LambdaField) (h0.trans (map_zero _).symm))
  -- `L` is the bordered inverse of the inverse of the minor
  have hL' := isPaddedInverse_paddedInv (mulMat m jtSeries) e hdet
  have ha' : a ∉ C' := by simp [hC']
  have hb' : b ∉ I' := by simp [hI']
  have hLf : ∃ Lf, IsPaddedInverse (mulMat m jtSeries) Lf (insert a C') (insert b I') :=
    ⟨L, by
      have e1 : insert a C' = C := by rw [hC']; exact Finset.insert_erase ha
      have e2 : insert b I' = I := by rw [hI']; exact Finset.insert_erase hb
      rw [e1, e2]; exact hL⟩
  have hχ := borderChi_ne_zero a b hL' ha' hb' hLf
  have hLb := isPaddedInverse_borderInv a b hL' ha' hb' hχ
  have e1 : insert a C' = C := by rw [hC']; exact Finset.insert_erase ha
  have e2 : insert b I' = I := by rw [hI']; exact Finset.insert_erase hb
  rw [e1, e2] at hLb
  have hLeq := hL.unique hLb
  rw [hLeq]
  exact Ribbon.borderInv_extreme_ne_zero hL' ha' hb' hχ

end SkewRestorationClock.Domino
