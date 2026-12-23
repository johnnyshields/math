/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedCapBitSum
import SkewRestorationBash.Exit.LiveCapPinFull
import SkewRestorationBash.Exit.StraightHeadBoardDet
import SkewRestorationBash.Exit.StraightHeadReflection
import SkewRestorationBash.Exit.MixedSourceBands

/-!
# Paired cap ranks of the mixed (c) mate

`subsec:two-mixed-tails-e51`: "Actual trace \(-\operatorname{tr}(Q\mathsf H)\) reads rank ... the
original paired matrix equalities therefore give the same paired ranks as the source."  The paired
normalized cap sum of the mate equals that of the source, and each paired sum has trace minus the
sum of its two ranks (`trace_paired_live_caps`), so the mate's two caps have the same total rank as
the source's.  For the mixed (c) source the first caps have \(r-1\) and \(r\) columns, where \(r\)
is the number of column flags of the mark, so the mate's total is \(2r-1\).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The mate's two caps have the same total rank as the source's.** -/
theorem actual_cap_rank_sum_eq {F H : Diagram} {N w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    {M p : ℕ} (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (f : OrdinaryRibbonGridCuts F M p w) (f' : OrdinaryRibbonGridCuts (rotate F) M p w)
    (h : OrdinaryRibbonGridCuts H M p w) (h' : OrdinaryRibbonGridCuts (rotate H) M p w)
    (F₁ : OneTailActualCap F w) (F₂ : OneTailActualCap (rotate F) w)
    (H₁ : OneTailActualCap H w) (H₂ : OneTailActualCap (rotate H) w) :
    H₁.cols.card + H₂.cols.card = F₁.cols.card + F₂.cols.card := by
  have hm := ordinary_one_tail_original_true_cap_pair hF hH hs hNF hNH hN hp hM f f' h h'
    F₁ F₂ H₁ H₂
  have tF := trace_paired_live_caps
    (rows := fun τ => if τ then F₂.rows else F₁.rows) (cols := fun τ => if τ then F₂.cols else F₁.cols)
    (fun τ => by cases τ; exact F₁.physicalBoard.inverse; exact F₂.physicalBoard.inverse)
    (fun τ => by cases τ; exact F₁.no_zero; exact F₂.no_zero)
    (fun τ => by cases τ; exact F₁.physicalBoard.inverse_mul_raw; exact F₂.physicalBoard.inverse_mul_raw)
  have tH := trace_paired_live_caps
    (rows := fun τ => if τ then H₂.rows else H₁.rows) (cols := fun τ => if τ then H₂.cols else H₁.cols)
    (fun τ => by cases τ; exact H₁.physicalBoard.inverse; exact H₂.physicalBoard.inverse)
    (fun τ => by cases τ; exact H₁.no_zero; exact H₂.no_zero)
    (fun τ => by cases τ; exact H₁.physicalBoard.inverse_mul_raw; exact H₂.physicalBoard.inverse_mul_raw)
  change -Matrix.trace ((liveCapNormalized F₁.physicalBoard.inverse F₁.no_zero +
      liveCapNormalized F₂.physicalBoard.inverse F₂.no_zero) * rawBeforePole w) =
    ((F₁.cols.card + F₂.cols.card : ℕ) : PhysicalCoframeField) at tF
  change -Matrix.trace ((liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero +
      liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero) * rawBeforePole w) =
    ((H₁.cols.card + H₂.cols.card : ℕ) : PhysicalCoframeField) at tH
  rw [hm, tF] at tH
  exact_mod_cast tH.symm

/-- **The first caps of the mixed (c) source have \(r-1\) and \(r\) columns**, with \(r\) the number
of column flags of the mark. -/
theorem mixed_c_source_cap_rank_sum {χ : Chart}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {N : ℕ}
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hwN : χ.ω.width < N + 1)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1)) :
    ((OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut).cols.card +
        (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr).cols.card : ℕ) + 1 =
      2 * (Finset.univ.filter (fun k : Fin (χ.ω.width + 1) => Yw χ.ω.W (k.val : ℤ) = 1)).card := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  have hGr : (cellProfile (rotate F₀)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead F₀ hF hNF true).top
  have hωL : χ.ω.IsLegal := hχ.1.2.2.2
  have hω : χ.ω.IsLegalNonempty := ⟨hωL, hW⟩
  have hD := hχ.1.1
  have hpZ : (p : ℤ) = χ.ω.period := hω.1.period_toNat_cast
  have hspan : (span F₀ : ℤ) = (span χ.D : ℤ) * χ.ω.period + χ.ω.widthZ :=
    MarkedInner.span_compose_Z hω.1 hD
  have hspanN : (span F₀ : ℤ) = ((M * p + w : ℕ) : ℤ) := by
    rw [hspan]; push_cast; rw [hpZ]; rfl
  have hfwd := cap_flags_of_words hF hFTop hwN hcut
  have hrev := cap_flags_of_words (isConnectedSkew_rotate hF) hGr hwN hcutr
  have hWspan : span χ.ω.W = w := rfl
  have hY0 : Yw χ.ω.W 0 = 1 := Yw_zero _
  have hYw : Yw χ.ω.W (w : ℤ) = 0 := by
    have := Yw_span (P := χ.ω.W) (span_pos hω.nonemptyMark.2.1)
    rwa [hWspan] at this
  -- forward cap: columns are the column flags of the mark in positions 1..w
  have hA : (OneTailActualCap.ofCut F₀ w hcut).cols =
      Finset.univ.filter (fun x : Fin (w + 1) => 1 ≤ x.val ∧ Yw χ.ω.W (x.val : ℤ) = 1) := by
    ext x
    rw [(hfwd x).2, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hx := mixed_c_source_pin_words hχ hW hc hph (j := 0) (Nat.zero_le _) (k := x.val)
      (by have := x.isLt; omega)
    rw [Nat.zero_mul, Nat.zero_add] at hx
    rw [hx.2]
  have hB : (OneTailActualCap.ofCut (rotate F₀) w hcutr).rows =
      Finset.univ.filter (fun x : Fin (w + 1) => 1 ≤ x.val ∧ Yw χ.ω.W ((w - x.val : ℕ) : ℤ) = 1) := by
    ext x
    rw [(hrev x).1, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hxw := x.isLt
    by_cases h1 : 1 ≤ x.val
    · have hxs : (x.val : ℤ) ≤ (span F₀ : ℤ) := by rw [hspanN]; push_cast; omega
      rw [Xw_rotate_eq_one_iff hF (by positivity) hxs]
      have hk := mixed_c_source_pin_words hχ hW hc hph (j := M) le_rfl (k := w - x.val)
        (by omega)
      have e : (span F₀ : ℤ) - (x.val : ℤ) = ((M * p + (w - x.val) : ℕ) : ℤ) := by
        rw [hspanN]; push_cast [Nat.cast_sub (by omega : x.val ≤ w)]; ring
      rw [e, hk.2]
    · simp [h1]
  have hrC : (OneTailActualCap.ofCut (rotate F₀) w hcutr).cols.card =
      (OneTailActualCap.ofCut (rotate F₀) w hcutr).rows.card :=
    (OneTailActualCap.ofCut (rotate F₀) w hcutr).physicalBoard.card_rows_eq_card_cols.symm
  set Q : Fin (w + 1) → Prop := fun k => Yw χ.ω.W (k.val : ℤ) = 1 with hQ
  have hQ0 : Q 0 := by simpa [hQ] using hY0
  have hQl : ¬ Q (Fin.last w) := by simp [hQ, hYw]
  -- count of the forward cap
  have c1 : (Finset.univ.filter (fun x : Fin (w + 1) => 1 ≤ x.val ∧ Q x)).card + 1 =
      (Finset.univ.filter Q).card := by
    have : Finset.univ.filter (fun x : Fin (w + 1) => 1 ≤ x.val ∧ Q x) =
        (Finset.univ.filter Q).erase 0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => by subst h; simp at h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.pos_of_ne_zero fun h0 => h1 (Fin.ext (by simpa using h0)), h2⟩
    rw [this, Finset.card_erase_add_one (by simpa using hQ0)]
  -- count of the turned cap
  have c2 : (Finset.univ.filter (fun x : Fin (w + 1) =>
      1 ≤ x.val ∧ Yw χ.ω.W ((w - x.val : ℕ) : ℤ) = 1)).card = (Finset.univ.filter Q).card := by
    apply Finset.card_bij (fun x _ => x.rev)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hQ, Fin.val_rev] at hx ⊢
      have := x.isLt
      have e : w + 1 - (x.val + 1) = w - x.val := by omega
      rw [e]; exact hx.2
    · intro a _ b _ h
      exact Fin.rev_injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨k.rev, ?_, Fin.rev_rev k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
      have hkl : k ≠ Fin.last w := fun h => hQl (h ▸ hk)
      have hkv : k.val < w := by
        have := k.isLt
        have : k.val ≠ w := fun h => hkl (Fin.ext (by simpa using h))
        omega
      refine ⟨by omega, ?_⟩
      have e : w - (w + 1 - (k.val + 1)) = k.val := by omega
      rw [e]; exact hk
  simp only [hQ] at c1 c2
  rw [hrC, hB, hA]
  have key : ∀ a b c : ℕ, a + 1 = c → b = c → a + b + 1 = 2 * c := by
    intros; omega
  convert key _ _ _ c1 c2 using 3

end SkewRestorationBash
