/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.ChartReceipt
import SkewAreaInduction.NativeFlagIntervals
import SkewRibbonPeriod.Coincident.Entry.BandChart

/-!
# Partition of the original native closed words

The private intervals, the positive-residue heads, the seams and the true
terminal overhang are different physical seats. Assemble them before using
the decoder; the current-area key is a consequence of the actual chart.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction

/-- A positive private residue inside a complete period reads its unshifted native position. -/
theorem central_natPos_bulk {p j m r : ℤ} (hp : 0 < p) (hj : 0 ≤ j) (hjm : j < m)
    (hr : 0 < r) (hrp : r < p) : natPos p m (j * p + r) = r := by
  have hdiv : (r - 1) / p = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hs := natPos_suffix_of_pos (f := p) (a := j) (b := m - j) hp hj hr
  rw [show j + (m - j) = m by omega, add_comm r (j * p)] at hs
  rw [hs, natPos, ite_eq_right (not_le.mpr hr), hdiv, min_eq_left (by omega), mul_zero, sub_zero]

private theorem central_natPos_overhang {p m r : ℤ} (hp : 0 < p) (hm : 0 ≤ m)
    (hr : 0 < r) (hrp : r < p) : natPos p m (m * p + r) = p + r := by
  have hdiv : (r - 1) / p = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hs := natPos_suffix_of_pos (f := p) (a := m) (b := (0 : ℤ)) hp hm hr
  rw [add_zero, add_comm r (m * p)] at hs
  rw [hs, natPos, ite_eq_right (not_le.mpr hr), hdiv]
  simp
  ring

private theorem proper_row_range_iff_full {r : ℕ} (P : Profile r) {k : ℤ} (hk : k < P.xi 0) :
    k ∈ Set.range (P.xi ∘ Fin.succ) ↔ k ∈ Finset.univ.image P.xi := by
  constructor
  · rintro ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, hi⟩
  · rintro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    revert hi
    refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i
    intro he
    exact ((ne_of_lt hk) he.symm).elim

private theorem proper_col_range_iff_full {r : ℕ} (P : Profile r) {k : ℤ} (hk : 0 < k) :
    k ∈ Set.range (P.zeta ∘ Fin.castSucc) ↔ k ∈ Finset.univ.image P.zeta := by
  constructor
  · rintro ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, hi⟩
  · rintro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    revert hi
    refine Fin.lastCases ?_ (fun j hj => ⟨j, hj⟩) i
    intro he
    rw [P.zeta_last] at he
    exact ((ne_of_gt hk) he.symm).elim

/-- Interior rows and columns of the actual physical proper profiles read the
original closed words. Thus literal central flag return pays both words,
without substituting the determinant or rank of the returned board. -/
theorem original_interior_word_eq_of_literal_flags {H E : Diagram}
    (hH : IsConnectedSkew H) (hE : IsConnectedSkew E) {k r : ℤ}
    (hk : 0 < k) (hkTop : k < (span H : ℤ)) (hr : 0 < r) (hrTop : r < (span E : ℤ))
    (hrows : k ∈ Set.range ((cellProfile H).2.xi ∘ Fin.succ) ↔
      r ∈ Set.range ((cellProfile E).2.xi ∘ Fin.succ))
    (hcols : k ∈ Set.range ((cellProfile H).2.zeta ∘ Fin.castSucc) ↔
      r ∈ Set.range ((cellProfile E).2.zeta ∘ Fin.castSucc)) :
    Xw H k = Xw E r ∧ Yw H k = Yw E r := by
  obtain ⟨vh, hph⟩ := hH.exists_translate_cells
  obtain ⟨ve, hpe⟩ := hE.exists_translate_cells
  have htopH := SkewRibbonPeriod.span_eq_xi_zero hH
  have htopE := SkewRibbonPeriod.span_eq_xi_zero hE
  rw [proper_row_range_iff_full _ (hkTop.trans_eq htopH),
    proper_row_range_iff_full _ (hrTop.trans_eq htopE),
    SkewRibbonPeriod.CapFrame.mem_xi_iff_Xw_of hph,
    SkewRibbonPeriod.CapFrame.mem_xi_iff_Xw_of hpe] at hrows
  rw [proper_col_range_iff_full _ hk, proper_col_range_iff_full _ hr,
    SkewRibbonPeriod.CapFrame.mem_zeta_iff_Yw_of hph,
    SkewRibbonPeriod.CapFrame.mem_zeta_iff_Yw_of hpe] at hcols
  have hx := Xw_bit hH hk.le hkTop.le
  have hy := Xw_bit hE hr.le hrTop.le
  have hx' := Yw_bit hH hk.le hkTop.le
  have hy' := Yw_bit hE hr.le hrTop.le
  constructor <;> omega

/-- The strict decoder consumes the actual same-read private word, the
unmasked positive-residue head words, both seam words and the true terminal
partial window. The reference at a positive seam is `p`, not `0`.
No chart of an equal-whole representative is used. -/
theorem prescribed_fiber_of_original_band_words {n : ℕ} (hJ : JointPackage n)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hs : cellSchur F = cellSchur H)
    (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    {ω : MarkedInner} (hω : ω.IsLegal) (hf : 2 ≤ ω.period)
    {s t : ℤ} (hph : ω.HasPhases s t) {m : ℕ} (hm : 2 ≤ m)
    (hN : (span H : ℤ) = m * ω.period + ω.widthZ)
    (hCentral : ∀ j r : ℤ, 0 ≤ j → j < (m : ℤ) → ω.widthZ < r → r < ω.period →
      Xw H (j * ω.period + r) = Xw ω.E r ∧ Yw H (j * ω.period + r) = Yw ω.E r)
    (hHeads : ∀ j r : ℤ, 0 ≤ j → j < (m : ℤ) → 0 < r → r ≤ ω.widthZ →
      (r ∉ holesB ω.case s t → Xw H (j * ω.period + r) = Xw ω.E r) ∧
      (r ∉ holesA ω.case s t → Yw H (j * ω.period + r) = Yw ω.E r))
    (hSeams : ∀ j : ℤ, 0 < j → j ≤ (m : ℤ) →
      (0 ∉ holesB ω.case s t → Xw H (j * ω.period) = Xw ω.E ω.period) ∧
      (0 ∉ holesA ω.case s t → Yw H (j * ω.period) = Yw ω.E ω.period))
    (hTerminal : ∀ r : ℤ, 0 < r → r ≤ ω.widthZ →
      (r ∉ holesB ω.case s t → Xw H ((m : ℤ) * ω.period + r) = Xw ω.E (ω.period + r)) ∧
      (r ∉ holesA ω.case s t → Yw H ((m : ℤ) * ω.period + r) = Yw ω.E (ω.period + r))) :
    ∃ ψ : Chart, ψ.ω = ω ∧ span ψ.D = m ∧ ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
      (2 ≤ ψ.D.card ∧ ψ.D.card ≤ n) ∧ (2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card ≤ n) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  apply prescribed_fiber_of_native_words hJ hχ hs hn hH hω hf hph hm hN
  intro k hk hkN
  let p := ω.period
  let j := k / p
  let r := k % p
  have hp : 0 < p := hω.period_pos
  have hw₀ : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hwp : ω.widthZ < p := hω.2.2.1.2
  have hj : 0 ≤ j := Int.ediv_nonneg hk hp.le
  have hr : 0 ≤ r := Int.emod_nonneg k hp.ne'
  have hrp : r < p := Int.emod_lt_of_pos k hp
  have hkr : j * p + r = k := by
    simpa only [j, r, mul_comm p (k / p)] using Int.mul_ediv_add_emod k p
  have hjm : j ≤ (m : ℤ) := by
    apply Int.lt_add_one_iff.mp
    apply (Int.ediv_lt_iff_lt_mul hp).mpr
    have hupper : k ≤ (m : ℤ) * p + ω.widthZ := hkN.trans_eq hN
    rw [add_mul, one_mul]
    omega
  by_cases hr₀ : r = 0
  · by_cases hj₀ : j = 0
    · have hk₀ : k = 0 := by rw [hj₀, hr₀, zero_mul, add_zero] at hkr; exact hkr.symm
      rw [hk₀]
      simp [natPos, Xw_zero, Yw_zero]
    · have hjp : 0 < j := lt_of_le_of_ne hj (Ne.symm hj₀)
      have hk' : k = j * p := by simpa only [hr₀, add_zero] using hkr.symm
      have hnpos : natPos p (m : ℤ) k = p := by
        rw [hk']
        have ht := natPos_suffix_seam (b := (m : ℤ) - j) hp hjp (by omega)
        rwa [show j + ((m : ℤ) - j) = (m : ℤ) by omega] at ht
      have h := hSeams j hjp hjm
      change (r ∉ holesB ω.case s t → Xw H k = Xw ω.E (natPos p (m : ℤ) k)) ∧
        (r ∉ holesA ω.case s t → Yw H k = Yw ω.E (natPos p (m : ℤ) k))
      rw [hr₀, hnpos, hk']
      exact h
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr₀)
    by_cases hjEq : j = (m : ℤ)
    · have hrw : r ≤ ω.widthZ := by
        have hh : (m : ℤ) * p + r = k := by rwa [hjEq] at hkr
        have huh : k ≤ (m : ℤ) * p + ω.widthZ := hkN.trans_eq hN
        omega
      have hnpos : natPos p (m : ℤ) k = p + r := by
        rw [← hkr, hjEq]
        exact central_natPos_overhang hp (by positivity) hrpos hrp
      change (r ∉ holesB ω.case s t → Xw H k = Xw ω.E (natPos p (m : ℤ) k)) ∧
        (r ∉ holesA ω.case s t → Yw H k = Yw ω.E (natPos p (m : ℤ) k))
      rw [hnpos, ← hkr, hjEq]
      exact hTerminal r hrpos hrw
    · have hjLt : j < (m : ℤ) := lt_of_le_of_ne hjm hjEq
      have hnpos : natPos p (m : ℤ) k = r := by
        rw [← hkr]
        exact central_natPos_bulk hp hj hjLt hrpos hrp
      change (r ∉ holesB ω.case s t → Xw H k = Xw ω.E (natPos p (m : ℤ) k)) ∧
        (r ∉ holesA ω.case s t → Yw H k = Yw ω.E (natPos p (m : ℤ) k))
      rw [hnpos, ← hkr]
      by_cases hrw : r ≤ ω.widthZ
      · exact hHeads j r hj hjLt hrpos hrw
      · have hh := hCentral j r hj hjLt (lt_of_not_ge hrw) hrp
        exact ⟨fun _ => hh.1, fun _ => hh.2⟩

end SkewRestorationClock
