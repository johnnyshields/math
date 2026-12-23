/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadNative
import SkewRestorationBash.Exit.StraightHeadNoReturnRank
import SkewRestorationBash.Exit.StraightHeadHeadBits
import SkewRestorationBash.Exit.StraightHeadHeadWindow
import SkewRestorationBash.OrdinaryOneTailEntrance
import SkewRibbonPeriod.Aligned.LiftSection.PositiveLists

/-!
# Straight-row marks: the free heads are native

For a mark whose overlap `W` is a straight row (attachments `(H,H)`), the ordinary phases are
`s = w`, `t = 0`, and the closed words of the composite on a head band read the outer's coarse bits at
the row's single row `w` and single column `0`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner SkewRibbonPeriod

/-- The closed words of a straight row of length `w` on `[0, w]`: one marked row `w` and one marked
column `0`. -/
def RowWords (W : Diagram) (w : ℕ) : Prop :=
  ∀ x : ℤ, 0 ≤ x → x ≤ (w : ℤ) →
    Xw W x = (if x = w then 1 else 0) ∧ Yw W x = (if x = 0 then 1 else 0)

theorem rowWords_of_eq {w : ℕ} (hwpos : 1 ≤ w) : RowWords (rowCells 0 (w : ℤ)) w :=
  fun _ h0 h1 => ⟨Xw_row hwpos h0 h1, Yw_row hwpos h0 h1⟩

theorem row_phases {ω : MarkedInner} (h : ω.IsLegalNonempty) (hHH : ω.case = .a)
    (hf : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) {w : ℕ}
    (hwid : ω.width = w) (hRW : RowWords ω.W w) (hwpos : 1 ≤ w) {s t : ℤ}
    (hph : ω.IsPhases s t) :
    s = w ∧ t = 0 := by
  have hc := ordinary_source_hh_live_contacts h hD hHH hf hph
  have hwidth : ω.widthZ = w := by
    simp [MarkedInner.widthZ, hwid]
  have h1 := hph.1
  have h2 := hph.2.1
  have h3 := hph.2.2.1
  have h4 := hph.2.2.2.1
  rw [hwidth] at h2 h4
  have xs := (hRW s (by omega : 0 ≤ s) h2).1
  have yt := (hRW t h3 (by omega : t ≤ w)).2
  rw [xs] at hc
  rw [yt] at hc
  refine ⟨?_, ?_⟩
  · by_contra hne
    rw [if_neg hne] at hc
    exact absurd hc.1 (by norm_num)
  · by_contra hne
    rw [if_neg hne] at hc
    exact absurd hc.2 (by norm_num)

theorem row_band_words {ω : MarkedInner} (h : ω.IsLegalNonempty) (hHH : ω.case = .a)
    (hf : 2 ≤ ω.period) {A : Diagram} (hA : IsConnectedSkew A) {w : ℕ}
    (hwid : ω.width = w) (hRW : RowWords ω.W w) (hwpos : 1 ≤ w) {j x : ℤ} (hj : 0 ≤ j)
    (hjm : j ≤ (span A : ℤ)) (hx : 0 ≤ x) (hxw : x ≤ w) :
    Xw (ω.compose A) (j * ω.period + x) = (if x = w then Xw A j else 0) ∧
      Yw (ω.compose A) (j * ω.period + x) = (if x = 0 then Yw A j else 0) := by
  obtain ⟨s, t, hph⟩ := h.exists_phases
  obtain ⟨hs, ht⟩ := row_phases h hHH hf hA hwid hRW hwpos hph
  have hwidth : ω.widthZ = w := by
    simp [MarkedInner.widthZ, hwid]
  have := terminal_ordinary_native_band_words h hHH hph hf hA hj hjm hx (by rw [hwidth]; exact hxw)
  rw [hs, ht, (hRW x hx hxw).1, (hRW x hx hxw).2] at this
  refine ⟨?_, ?_⟩
  · rw [this.1]
    by_cases hxe : x = w
    · simp [hxe]
    · simp [hxe]
  · rw [this.2]
    by_cases hxe : x = 0
    · simp [hxe]
    · simp [hxe]

open scoped Classical in
theorem properWindow_words_flags {D : Diagram} (hD : IsConnectedSkew D) {n a m : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (ha : 0 < a) (hw : a + m ≤ n + 1)
    (hcw : ∀ i, (a ≤ (wholeProperRows (cellProfile D).2 hT i).val ∧
        (wholeProperRows (cellProfile D).2 hT i).val < a + m) ↔
      (a ≤ (wholeProperCols (cellProfile D).2 hT i).val ∧
        (wholeProperCols (cellProfile D).2 hT i).val < a + m)) :
    ∃ (k : ℕ) (hR : (Finset.univ.filter fun i : Fin m => Xw D ((a + i.val : ℕ) : ℤ) = 1).card = k)
      (hC : (Finset.univ.filter fun i : Fin m => Yw D ((a + i.val : ℕ) : ℤ) = 1).card = k),
      properWindowRank (cellProfile D).2 hT a (a + m) = k ∧
      properWindowDet (cellProfile D).2 hT a (a + m) =
        setDetK (Finset.univ.filter fun i : Fin m => Xw D ((a + i.val : ℕ) : ℤ) = 1)
          (Finset.univ.filter fun i : Fin m => Yw D ((a + i.val : ℕ) : ℤ) = 1) k hR hC := by
  have sD : (span D : ℤ) = ((n + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hD).trans hT
  obtain ⟨k, hR, hC, hc, hdet⟩ := properWindowDet_eq_setDetK_shift (D := D) (hT := hT) hw
    (Finset.univ.filter fun i : Fin m => Xw D ((a + i.val : ℕ) : ℤ) = 1)
    (Finset.univ.filter fun i : Fin m => Yw D ((a + i.val : ℕ) : ℤ) = 1)
    (fun i => by
      have := i.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_range_rowPos_iff_Xw hD (by omega) (by omega) |>.symm)
    (fun i => by
      have := i.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_range_colPos_iff_Yw hD (by omega) (by omega) |>.symm) hcw
  exact ⟨k, hR, hC, hc, hdet⟩

end SkewRestorationBash
