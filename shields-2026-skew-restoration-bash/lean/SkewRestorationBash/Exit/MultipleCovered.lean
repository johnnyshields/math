/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCentralWords
import SkewRestorationBash.Exit.MultiplePackedFrame

/-!
# Covered grids: the mate's words are the child's

A grid `j` of the mate is covered when it lies in the closed grid interval `[a, a + t]` of a high
component placed at `a p` with span `t p + w`.  Through a common mark the head band at a covered
grid is a native band of the mark, and at `a ≤ j < a + t` the central words are the inner's.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

/-- A grid in the closed grid interval `[a, a + t]` of a high component of the mate. -/
def CoveredGrid (H : Diagram) (p w j : ℕ) : Prop :=
  ∃ Y ∈ edgeComponents (interior H), p ≤ span Y ∧ ∃ a t : ℕ,
    (minContent Y - minContent H).toNat = a * p ∧ span Y = t * p + w ∧ a ≤ j ∧ j ≤ a + t

/-- A grid in the half-open interval `[a, a + t)` of a high component. -/
def CoveredInside (H : Diagram) (p w j : ℕ) : Prop :=
  ∃ Y ∈ edgeComponents (interior H), p ≤ span Y ∧ ∃ a t : ℕ,
    (minContent Y - minContent H).toNat = a * p ∧ span Y = t * p + w ∧ a ≤ j ∧ j < a + t

theorem covered_native_head {ω : MarkedInner} (hLN : ω.IsLegalNonempty) {H : Diagram}
    (hH : IsConnectedSkew H) {n : ℕ} (hspan : span H = n + 1)
    (hch : ∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y)
    {j : ℕ} (hj : CoveredGrid H ω.period.toNat ω.width j) : CellsNativeHeadAt H ω j := by
  obtain ⟨Y, hY, hh, a, t', e, hsp, hlo, hhi⟩ := hj
  have hp0 : 0 < ω.period.toNat := by have := hLN.1.period_pos; omega
  have hpl := cells_component_placed hH hY
  rw [e] at hpl
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha : a = 0 := by omega
    rw [ha] at hpl
    have h1 := cellsStart_zero H ω.period.toNat (span Y)
    rw [cellsStartIndicator_eq_ite, if_pos (by simpa using hpl)] at h1
    omega
  obtain ⟨A, v, hA, hYe⟩ := hch Y hY hh
  have hper : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hLN.1.period_pos.le
  have hcz : (span (ω.compose A) : ℤ) = (span A : ℤ) * ω.period + ω.widthZ :=
    MarkedInner.span_compose_Z hLN.1 hA
  have hSY : span Y = span A * ω.period.toNat + ω.width := by
    have h1 : (span Y : ℤ) = ((span A * ω.period.toNat + ω.width : ℕ) : ℤ) := by
      push_cast
      rw [hYe, span_translate, hcz, hper]
      rfl
    exact_mod_cast h1
  have htA : span A = t' := by
    have : span A * ω.period.toNat = t' * ω.period.toNat := by omega
    exact Nat.eq_of_mul_eq_mul_right hp0 this
  have hi : j - a ≤ span A := by omega
  have := child_native_head hLN hH hspan hch ha1 hY hh e (j - a) A hA hSY hi
  have hk : a + (j - a) = j := by omega
  rwa [hk] at this

theorem covered_central {ω : MarkedInner} (hLN : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hf : 2 ≤ ω.period) {H : Diagram}
    (hH : IsConnectedSkew H) {n : ℕ} (hspan : span H = n + 1)
    (hch : ∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y)
    {j : ℕ} (hj : CoveredInside H ω.period.toNat ω.width j) :
    ∀ x : ℤ, ω.widthZ < x → x < ω.period →
      Xw H ((j : ℤ) * ω.period + x) = Xw ω.E x ∧ Yw H ((j : ℤ) * ω.period + x) = Yw ω.E x := by
  obtain ⟨Y, hY, hh, a, t', e, hsp, hlo, hhi⟩ := hj
  have hp0 : 0 < ω.period.toNat := by have := hLN.1.period_pos; omega
  obtain ⟨A, v, hA, hYe⟩ := hch Y hY hh
  have hper : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hLN.1.period_pos.le
  have hcz : (span (ω.compose A) : ℤ) = (span A : ℤ) * ω.period + ω.widthZ :=
    MarkedInner.span_compose_Z hLN.1 hA
  have hSY : span Y = span A * ω.period.toNat + ω.width := by
    have h1 : (span Y : ℤ) = ((span A * ω.period.toNat + ω.width : ℕ) : ℤ) := by
      push_cast
      rw [hYe, span_translate, hcz, hper]
      rfl
    exact_mod_cast h1
  have htA : span A = t' := by
    have : span A * ω.period.toNat = t' * ω.period.toNat := by omega
    exact Nat.eq_of_mul_eq_mul_right hp0 this
  have hi : j - a < span A := by omega
  have := child_central_words hLN hph hf hH hspan hch hY hh e (j - a) A hA hSY hi
  have hk : a + (j - a) = j := by omega
  rw [hk] at this
  exact this

/-- **The several-component exit from the words at uncovered grids.**  For a nonline source of
positive width whose interior has several components, one noncell, the chart of the mate follows
from the words of the mate at the grids no high child covers (head band and seam) and at the
central positions outside the half-open interval of a child, for the common mark.  Packed sources
have no uncovered grid, so only the private gaps remain there. -/
theorem multiple_exit_of_uncovered_words {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hk : hasInteriorTopology χ.D .multipleNoncell)
    (hnl : ¬ LineInner χ.ω) (hwpos : 0 < χ.ω.width)
    (huncov : ∀ (ω : MarkedInner) (s t : ℤ), ω.IsLegalNonempty → ω.period = χ.ω.period →
      ω.width = χ.ω.width → (ω = χ.ω ∨ ω = χ.ω.rotate) → ω.IsPhases s t →
      (∀ Y ∈ edgeComponents (interior H), ω.period.toNat ≤ span Y → ChildThrough ω Y) →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D →
        (¬ CoveredGrid H χ.ω.period.toNat χ.ω.width j →
          CellsHeadWordsAt H ω s t j ∧
          ((0 ∉ holesB ω.case s t → Xw H ((j : ℤ) * ω.period) = Xw ω.E ω.period) ∧
            (0 ∉ holesA ω.case s t → Yw H ((j : ℤ) * ω.period) = Yw ω.E ω.period))) ∧
        (¬ CoveredInside H χ.ω.period.toNat χ.ω.width j →
          ∀ r : ℤ, ω.widthZ < r → r < ω.period →
            Xw H ((j : ℤ) * ω.period + r) = Xw ω.E r ∧
              Yw H ((j : ℤ) * ω.period + r) = Yw ω.E r)) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht0, cellSchur_translate]
    rfl
  have hq0 : 2 ≤ χ.ω.period := by
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by
      exact_mod_cast (show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).two_le_period
    rw [(show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).period_toNat] at hnat
    exact hnat
  obtain ⟨-, Z0, hZ0, hZ0c⟩ := hk
  have hZ02 : 2 ≤ span Z0 :=
    two_le_span_of_two_le_card (isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hZ0)
      hZ0c
  obtain ⟨Y0, hY0, hh0, hsch0⟩ := exists_high_child hω0 hD hD2 hH hwhole hZ0
  obtain ⟨ω, s, t, hLN, hper, hwid, hωm, hph, hch, hfirst, hlast, hterm⟩ :=
    packed_frame_no_central hJ hχ hn hH hs hnl hwpos hY0 hZ0 hZ02 hsch0
  have hpt : ω.period.toNat = χ.ω.period.toNat := by rw [hper]
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq0
  have hU := huncov ω s t hLN hper hwid hωm hph hch
  have hspan : span H = (span H - 1) + 1 := by have := SkewGluing.span_pos hH; omega
  have hwZ : ω.widthZ = (χ.ω.width : ℤ) := by
    change (ω.width : ℤ) = _
    rw [hwid]
  have hpz := Int.toNat_of_nonneg hω0.period_pos.le
  obtain ⟨hfirst0, -⟩ := mate_first_last_words hω0 hq0 hD hD2 hH hwhole hLN.1 hper hwid hY0 hh0
    (hch Y0 hY0 (by rw [hpt]; exact hh0))
  refine multiple_exit_of_band_words hJ hχ hH hs hn ⟨ω, hLN.1, hper, hwid, s, t,
    Or.inr ⟨hLN.2, hph⟩, ?_, ?_, ?_, hterm⟩
  · -- central words
    intro j r hj0 hj hr0 hr1
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0).symm⟩
    have hkM : k < span χ.D := by exact_mod_cast hj
    rcases Nat.eq_zero_or_pos k with h0 | hk1
    · subst h0
      obtain ⟨rn, rfl⟩ : ∃ rn : ℕ, r = rn := ⟨r.toNat, (Int.toNat_of_nonneg (by
        have : (0 : ℤ) ≤ ω.widthZ := by change (0 : ℤ) ≤ (ω.width : ℤ); positivity
        omega)).symm⟩
      have hrp : rn < χ.ω.period.toNat := by
        have : (rn : ℤ) < ω.period := hr1
        rw [hper] at this
        omega
      have := hfirst0 rn hrp
      simp only [Nat.cast_zero, zero_mul, zero_add]
      exact this
    · by_cases hc : CoveredInside H χ.ω.period.toNat χ.ω.width k
      · have hc' : CoveredInside H ω.period.toNat ω.width k := by rw [hpt, hwid]; exact hc
        exact covered_central hLN hph hq' hH hspan hch hc' r hr0 hr1
      · exact (hU k hk1 hkM).2 hc r hr0 hr1
  · -- head words
    intro j r hj0 hj hr0 hrw
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0).symm⟩
    have hkM : k < span χ.D := by exact_mod_cast hj
    rcases Nat.eq_zero_or_pos k with h0 | hk1
    · subst h0; exact hfirst r hr0 hrw
    · by_cases hc : CoveredGrid H χ.ω.period.toNat χ.ω.width k
      · have hc' : CoveredGrid H ω.period.toNat ω.width k := by rw [hpt, hwid]; exact hc
        exact (native_head_seam_words hLN hph hq' (covered_native_head hLN hH hspan hch hc')).1 r
          hr0 hrw
      · exact (hU k hk1 hkM).1 hc |>.1 r hr0 hrw
  · -- seam words
    intro j hj0 hj
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, (Int.toNat_of_nonneg hj0.le).symm⟩
    have hk1 : 1 ≤ k := by exact_mod_cast hj0
    by_cases hkM : k = span χ.D
    · subst hkM; exact hlast
    · have hlt : k < span χ.D := by
        have : (k : ℤ) ≤ (span χ.D : ℤ) := hj
        omega
      by_cases hc : CoveredGrid H χ.ω.period.toNat χ.ω.width k
      · have hc' : CoveredGrid H ω.period.toNat ω.width k := by rw [hpt, hwid]; exact hc
        exact (native_head_seam_words hLN hph hq' (covered_native_head hLN hH hspan hch hc')).2
      · exact ((hU k hk1 hlt).1 hc).2

end SkewRestorationBash
