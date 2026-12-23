/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairNative.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairLower
import SkewRestorationClock.Compensation.Comp2NativePairSupport

/-!
# `lem:native-pair`: a spanning head with the native residue is a neutral choice

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "Compare the full labeled supports \((Y,1-X)\), before deleting either
extreme seat in \eqref{eq:cap-table}.  The evaluated coframe puts the spanning head inside the
initial support of \(K\) in that read.  Turning the opposite inclusion back exchanges and
complements the labels, so the head contains the terminal support.  The two caps differ in exactly
the two descending slots.  The balanced head has \(w+1\) occupied seats, hence one of the two
neutral choices.  These literal flags determine its padded inverse and, with the given gauges, its
projection."

`pair_head_native` assembles `pair_head_upper` and `pair_head_lower` (the four inclusions of the
head's flags against the initial caps of the two readings) with `head_native_of_supports`: a
spanning head whose matrix `-K` has the native residue, whose coframe coordinates at its seats are
nonzero, and whose initial windows carry the cap table of a base, has the flags of one of the two
neutral choices and the padded inverse (hence every gauged head) of any padded inverse with those
flags.

`zero_not_mem_rows`: a board with column `0` unselected has row `0` unselected.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction SkewGluing
  SkewRestorationClock.Ribbon

theorem zero_not_mem_rows {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) :
    (0 : Fin (m + 1)) ∉ I := by
  intro hI
  have h1 := hL.right 0 hI 0 hI
  rw [if_pos rfl] at h1
  have : ∑ c ∈ C, mulMat m jtSeries 0 c * L c 0 = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    have hc0 : (c : ℕ) ≠ 0 := fun h => h0 (by have : c = 0 := Fin.ext h; rwa [this] at hc)
    have hn : ¬ ((c : ℕ) ≤ ((0 : Fin (m + 1)) : ℕ)) := by rw [Fin.val_zero]; omega
    simp only [mulMat_apply, if_neg hn, zero_mul]
  rw [this] at h1
  exact zero_ne_one h1

/-- **A spanning head with the native residue and nonzero coframe coordinates is neutral.**  The
head, boards and nonvanishing inputs are those of `pair_head_upper` and `pair_head_lower`;
`CA`, `IA` (`CJ`, `IJ`) are the column and row flags of the first window of the board of the head's
reading (of the other reading), `hCA`, `hIA`, `hCJ`, `hIJ` identify them with the flags of the
boards, and `hI`, `hT` identify the initial cap of the base with `(IA, 0 ∪ CA)` and its terminal cap
with the turn of `(IJ, 0 ∪ CJ)`. -/
theorem pair_head_native {w : ℕ} (hw : 0 < w) {J : Type*} [Fintype J] [DecidableEq J]
    (rows cols : (J ⊕ Unit) ↪ Fin (w + 1)) (hr : rows (Sum.inr ()) = Fin.last w)
    (hc : cols (Sum.inr ()) = 0)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin (Finset.univ.map cols) (Finset.univ.map rows))
    (hproper : ((mulMat w jtSeries).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)).det ≠ 0)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    {m' : ℕ} {Lb' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) PhysicalCoframeField}
    {C' I' : Finset (Fin (m' + 1))} (hLb' : IsPaddedInverse (mulMat m' jtSeries) Lb' C' I')
    (h0' : (0 : Fin (m' + 1)) ∉ C') (hwm' : w + 1 ≤ m' + 1) (hcut' : IsCut Lb' (w + 1))
    (hK : HeadResidueNative w
      (-(twoSided w (unitU m Lb jtSeries) Lwin *
        (mulMat w (unitU m Lb jtSeries)⁻¹ * mulMat w (unitU m' Lb' jtSeries)⁻¹))))
    (hnzC : ∀ B : Matrix J J (markedCapLowerField w),
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 → ∀ i, creationCoeff (lowerLetters w) rows B i ≠ 0)
    (hnzT : ∀ B : Matrix J J (markedCapLowerField w),
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 → ∀ j, terminalCoeff (lowerLetters w) cols B j ≠ 0)
    (hnzV : ∀ B : Matrix J J (markedCapLowerField w),
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 →
      ∀ k : Fin (w + 1), 0 < (k : ℕ) → (k : ℕ) < w → k ∉ Set.range rows →
        PowerSeries.coeff (k : ℕ) (Hpole w (liveSchurRoot (lowerLetters w) rows cols B) *
          PowerSeries.map (evalRingHom (liveSchurRoot (lowerLetters w) rows cols B))
            (headCreation (lowerLetters w) rows cols B)) ≠ 0)
    (hnzW : ∀ B : Matrix J J (markedCapLowerField w),
      (Shields.toeplitzLower (lowerLetters w) (w + 1)).submatrix (rows ∘ Sum.inl)
        (cols ∘ Sum.inl) * B = 1 →
      ∀ d : ℕ, 0 < d → d < w → (⟨w - d, by omega⟩ : Fin (w + 1)) ∉ Set.range cols →
        PowerSeries.coeff d (Hpole w (liveSchurRoot (lowerLetters w) rows cols B) *
          PowerSeries.map (evalRingHom (liveSchurRoot (lowerLetters w) rows cols B))
            (headTerminal (lowerLetters w) rows cols B)) ≠ 0)
    {CA IA CJ IJ : Finset (Fin (w + 1))}
    (hCA : ∀ k : Fin (w + 1), k ∈ CA ↔ (⟨k, by omega⟩ : Fin (m + 1)) ∈ C)
    (hIA : ∀ k : Fin (w + 1), k ∈ IA ↔ (⟨k, by omega⟩ : Fin (m + 1)) ∈ I)
    (hCJ : ∀ k : Fin (w + 1), k ∈ CJ ↔ (⟨k, by omega⟩ : Fin (m' + 1)) ∈ C')
    (hIJ : ∀ k : Fin (w + 1), k ∈ IJ ↔ (⟨k, by omega⟩ : Fin (m' + 1)) ∈ I')
    {cs : AttachCase} {s t : ℕ} {R Cb : Finset ℕ} (hbase : IsBase cs s t R Cb)
    (hbal : R.card = Cb.card)
    (hI : slotHead cs s t R Cb 0 1 = (IA.image Fin.val, insert 0 (CA.image Fin.val)))
    (hT : slotHead cs s t R Cb 1 0 =
      turnFlags w (IJ.image Fin.val, insert 0 (CJ.image Fin.val))) :
    ∃ e : ℤ, (e = 0 ∨ e = 1) ∧
      ((Finset.univ.map rows).image Fin.val, (Finset.univ.map cols).image Fin.val) =
        slotHead cs s t R Cb e e ∧
      ∀ (Ln : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
        (Cn In : Finset (Fin (w + 1))),
        IsPaddedInverse (mulMat w jtSeries) Ln Cn In →
        In.image Fin.val = (slotHead cs s t R Cb e e).1 →
        Cn.image Fin.val = (slotHead cs s t R Cb e e).2 →
        Lwin = Ln ∧ ∀ a : PhysicalCoframeField⟦X⟧,
          gaugedHead jtSeries a Lwin = gaugedHead jtSeries a Ln := by
  classical
  obtain ⟨hup1, hup2⟩ := pair_head_upper hw rows cols hr hc hL rfl rfl hproper hLb h0 hwm hcut
    hLb' h0' hwm' hcut' hK hnzC hnzT
  obtain ⟨hlo1, hlo2⟩ := pair_head_lower hw rows cols hr hc hL rfl rfl hproper hLb h0 hwm hcut
    hLb' h0' hwm' hcut' hK hnzV hnzW
  have hrow0 := zero_not_mem_rows hLb h0
  have hrow0' := zero_not_mem_rows hLb' h0'
  refine head_native_of_supports hL hbase hbal ?_ ?_ hT ?_ ?_
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx <;>
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.lt_succ_iff.mp y.isLt
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      exact Nat.lt_succ_iff.mp y.isLt
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Nat.zero_le _
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
        exact Nat.lt_succ_iff.mp y.isLt
  · -- inside the initial support
    rw [hI]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨a, haIA, rfl⟩ := Finset.mem_image.mp hx
      have haI := (hIA a).mp haIA
      refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
      rw [Finset.mem_map]
      by_cases haw : (a : ℕ) = w
      · exact ⟨Sum.inr (), Finset.mem_univ _, by rw [hr]; exact (Fin.ext haw).symm⟩
      · have ha0 : 0 < (a : ℕ) := by
          rcases Nat.eq_zero_or_pos (a : ℕ) with h | h
          · exact absurd (by
              have : (⟨a, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext h
              rwa [this] at haI) hrow0
          · exact h
        have haw' : (a : ℕ) < w := lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) haw
        obtain ⟨z, hz⟩ := hlo1 a ha0 haw' (by omega) haI
        exact ⟨z, Finset.mem_univ _, hz⟩
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, -, rfl⟩ := Finset.mem_map.mp hb
      rcases z with i | ⟨⟩
      · have hk := hup1 i (by have := (cols (Sum.inl i)).isLt; omega)
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, (hCA _).mpr hk, rfl⟩)
      · rw [hc]; exact Finset.mem_insert_self _ _
  · -- inside the initial support of the opposite reading, turned
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨a, haIJ, rfl⟩ := Finset.mem_image.mp hx
      have haI := (hIJ a).mp haIJ
      have ha0 : 0 < (a : ℕ) := by
        rcases Nat.eq_zero_or_pos (a : ℕ) with h | h
        · exact absurd (by
            have : (⟨a, by omega⟩ : Fin (m' + 1)) = 0 := Fin.ext h
            rwa [this] at haI) hrow0'
        · exact h
      have hale : (a : ℕ) ≤ w := Nat.lt_succ_iff.mp a.isLt
      simp only [turnFlags, Finset.mem_image]
      by_cases haw : (a : ℕ) = w
      · exact ⟨0, ⟨cols (Sum.inr ()), Finset.mem_map.mpr ⟨Sum.inr (), Finset.mem_univ _, rfl⟩,
          by rw [hc]; rfl⟩, by omega⟩
      · have haw' : (a : ℕ) < w := lt_of_le_of_ne hale haw
        obtain ⟨z, hz⟩ := hlo2 a ha0 haw' (by omega) haI
        refine ⟨w - a, ⟨cols z, Finset.mem_map.mpr ⟨z, Finset.mem_univ _, rfl⟩, ?_⟩, by omega⟩
        have := congrArg Fin.val hz
        simpa using this
    · intro x hx
      simp only [turnFlags, Finset.mem_image] at hx
      obtain ⟨r, ⟨b, hb, rfl⟩, rfl⟩ := hx
      obtain ⟨z, -, rfl⟩ := Finset.mem_map.mp hb
      rcases z with j | ⟨⟩
      · have hk := hup2 j (by have := (rows (Sum.inl j)).isLt; omega)
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨w - (rows (Sum.inl j) : ℕ), by omega⟩, (hCJ _).mpr hk, rfl⟩)
      · rw [hr]
        simp only [Fin.val_last, Nat.sub_self]
        exact Finset.mem_insert_self _ _

end SkewRestorationClock.Compensation
