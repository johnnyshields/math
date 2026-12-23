/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.OrientationProfile
import SkewRibbonPeriod.Aligned.LiftSection.ConormalCaps

/-!
# `lem:conormal-caps` from a single occurrence

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "the first
and last `q` windows of the original `E` are the complete windows of one permitted transport of
the original marked `U`".

The occurrence profile `G` of `orientation_profile` carries the lower window of the parent and
its reflected upper window.  The fine factorization of the single occurrence `G.cells` is applied
once, giving one fiber member `translate t (ω ∘ A)` with `ω ∈ {η, η*}`; `BothWin` of it against
`ω.E` holds by `bothWin_self`, and the two halves transfer to the parent along the lower pairs
(`win_transfer_lower`) and the reflected upper pairs (`win_transfer_upper`).  Hence
`ConormalCapsStatement` holds without further input, and `ConormalOrientation` is not needed.

**Differs from the paper's route.**  The paper cancels the link identities along the chain to
compare every occurrence with the first; here `noncell_end_windows` has already done that, and
the lower and upper windows of the parent are read off the same occurrence.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor

private theorem profile_xi_zero {m : ℕ} (G : Profile m) : G.xi 0 = (span G.cells : ℤ) := by
  have := congrArg (fun a : AnyProfile => a.2.xi 0) (cellProfile_cells G)
  exact this.symm.trans (xi_zero_eq_span (Profile.isConnectedSkew_cells G))

/-- The first window of the parent is a window of any diagram with the same lower pairs. -/
theorem win_transfer_lower {m q : ℕ} {F₀ : Diagram} {G : Profile m} {U : Diagram}
    (hF₀c : IsConnectedSkew F₀) (hsp : (q : ℤ) < span F₀)
    (hpairs : ∀ a b : ℤ, (∃ j : Fin (cellProfile F₀).1, (cellProfile F₀).2.xi j.succ = a ∧
          (cellProfile F₀).2.zeta j.castSucc = b ∧ b < q) ↔
        ∃ j : Fin m, G.xi j.succ = a ∧ G.zeta j.castSucc = b ∧ b < q)
    (hW : Win G.cells U) (hUs : (span U : ℤ) = q) :
    (∀ x ∈ betaX F₀, 0 < x → x < q → x ∈ betaX U) ∧
      ∀ y ∈ betaY U, y < q → y ∈ betaY F₀ := by
  refine ⟨fun x hx h0 hlt => ?_, fun y hy hyq => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
    cases i using Fin.cases with
    | zero =>
      exfalso
      have : (cellProfile F₀).2.xi 0 = span F₀ := xi_zero_eq_span hF₀c
      omega
    | succ j =>
      have hb := (cellProfile F₀).2.zeta_le_xi_succ j
      obtain ⟨j', h1, -, -⟩ := (hpairs x ((cellProfile F₀).2.zeta j.castSucc)).1
        ⟨j, hi, rfl, by omega⟩
      have hxG : x ∈ betaX G.cells := by
        rw [betaX_cells]; exact Finset.mem_image.2 ⟨j'.succ, Finset.mem_univ _, h1⟩
      exact hW.1 x hxG h0 (by rw [hUs]; exact hlt)
  · have hyG := hW.2 y hy
    by_cases hy00 : y = 0
    · rw [hy00]; exact (betaY_iff_word hF₀c 0).2 (Or.inl rfl)
    · rw [betaY_cells] at hyG
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hyG
      induction i using Fin.lastCases with
      | last => exfalso; exact hy00 (by rw [← hi]; exact G.zeta_last)
      | cast j =>
        obtain ⟨j', -, h2, -⟩ := (hpairs (G.xi j.succ) y).2 ⟨j, rfl, hi, hyq⟩
        exact Finset.mem_image.2 ⟨j'.castSucc, Finset.mem_univ _, h2⟩

/-- The last window of the parent, through the reflected upper pairs. -/
theorem win_transfer_upper {m q : ℕ} {F₀ : Diagram} {G : Profile m} {U : Diagram}
    (hF₀c : IsConnectedSkew F₀) (hsp : (q : ℤ) < span F₀)
    (hpairs : ∀ a b : ℤ, (∃ j : Fin (cellProfile F₀).1,
          (cellProfile F₀).2.xi 0 - (cellProfile F₀).2.zeta j.castSucc = a ∧
          (cellProfile F₀).2.xi 0 - (cellProfile F₀).2.xi j.succ = b ∧ b < q) ↔
        ∃ j : Fin m, G.xi 0 - G.zeta j.castSucc = a ∧ G.xi 0 - G.xi j.succ = b ∧ b < q)
    (hW : Win (rotate G.cells) U) (hUs : (span U : ℤ) = q) :
    (∀ x ∈ betaX (rotate F₀), 0 < x → x < q → x ∈ betaX U) ∧
      ∀ y ∈ betaY U, y < q → y ∈ betaY (rotate F₀) := by
  have hVc : IsConnectedSkew G.cells := Profile.isConnectedSkew_cells G
  have hz : (cellProfile F₀).2.xi 0 = span F₀ := xi_zero_eq_span hF₀c
  have hzG : G.xi 0 = (span G.cells : ℤ) := profile_xi_zero G
  refine ⟨fun x hx h0 hlt => ?_, fun y hy hyq => ?_⟩
  · rw [mem_betaX_rotate hF₀c] at hx
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
    induction i using Fin.lastCases with
    | last =>
      exfalso
      have : (cellProfile F₀).2.zeta (Fin.last _) = 0 := (cellProfile F₀).2.zeta_last
      omega
    | cast j =>
      have hb := (cellProfile F₀).2.zeta_le_xi_succ j
      obtain ⟨j', h1, -, -⟩ := (hpairs x ((cellProfile F₀).2.xi 0 -
        (cellProfile F₀).2.xi j.succ)).1 ⟨j, by omega, rfl, by omega⟩
      have hxG : x ∈ betaX (rotate G.cells) := by
        rw [mem_betaX_rotate hVc, betaY_cells]
        exact Finset.mem_image.2 ⟨j'.castSucc, Finset.mem_univ _, by omega⟩
      exact hW.1 x hxG h0 (by rw [hUs]; exact hlt)
  · have hyG := hW.2 y hy
    by_cases hy00 : y = 0
    · rw [hy00]; exact (betaY_iff_word (isConnectedSkew_rotate hF₀c) 0).2 (Or.inl rfl)
    · rw [mem_betaY_rotate hVc, betaX_cells] at hyG
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hyG
      cases i using Fin.cases with
      | zero => exfalso; apply hy00; omega
      | succ j =>
        obtain ⟨j', -, h2, -⟩ := (hpairs (G.xi 0 - G.zeta j.castSucc) y).2
          ⟨j, rfl, by omega, hyq⟩
        rw [mem_betaY_rotate hF₀c]
        exact Finset.mem_image.2 ⟨j'.succ, Finset.mem_univ _, by omega⟩


/-- **`lem:conormal-caps`**: one occurrence of the high prime supplies one fiber member, and both
end windows of `E` are windows of its representative. -/
theorem conormal_caps_single : ConormalCapsStatement := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  have hset0 := hset
  obtain ⟨hJ, -, hn, hmin⟩ := hset
  obtain ⟨hχ, hχ', ⟨t, ht⟩, ⟨t', ht'⟩, hFH, -, -, hk, hp, hw, hu', hbk, huq⟩ := hyp
  obtain ⟨hDc, hDc2, hE2, hωl⟩ := hχ
  obtain ⟨hCc, hCc2, hU2, hηl⟩ := hχ'
  have hs : cellSchur F = cellSchur H := hFH
  have hemp : χ'.ω.IsEmptyMark := isEmptyMark_of_width hηl.1 (by rw [hu', hu])
  have hq2 : 2 ≤ χ'.ω.period := by
    have := Chart.IsProperLegal.two_le_period (χ := χ') ⟨hCc, hCc2, hU2, hηl⟩
    have h2 : ((χ'.period.toNat : ℕ) : ℤ) = χ'.ω.period := Int.toNat_of_nonneg (by
      have : (0 : ℤ) < χ'.ω.period := hηl.period_pos
      omega)
    omega
  have hq0 : 0 < χ'.ω.period := by omega
  have hqc : ((χ'.period.toNat : ℕ) : ℤ) = χ'.ω.period := Int.toNat_of_nonneg hq0.le
  obtain ⟨Z, hZ, hZn⟩ := hnc
  have hZ' : Z ∈ edgeComponents (interior χ'.D) := hZ
  have hEc : IsConnectedSkew χ.ω.E := hωl.1.1
  have hFc0 : IsConnectedSkew χ.parent := hωl.isConnectedSkew_compose hDc
  have hFc : IsConnectedSkew F := by rw [ht]; exact isConnectedSkew_translate _ hFc0
  have hFC : cellSchur F = cellSchur (χ'.ω.compose χ'.D) := by
    rw [hs, ht', cellSchur_translate]; rfl
  have hperq : (χ'.period.toNat : ℤ) < χ.ω.period := by
    have e : χ.ω.period = (k : ℤ) * χ'.period := hp
    rw [hqc]
    have : χ'.ω.period = χ'.period := rfl
    nlinarith
  have hspF : ((χ'.period.toNat : ℕ) : ℤ) < span F := by
    have h1 : span F = span (χ.ω.compose χ.D) := by
      rw [ht]; exact span_translate ..
    have hspan := MarkedInner.span_compose hDc hωl
    have hD1 : (1 : ℤ) ≤ span χ.D := by exact_mod_cast span_pos hDc
    have hw0 : (0 : ℤ) ≤ χ.ω.width := by positivity
    rw [h1]
    nlinarith
  have hFt : translate t (χ.ω.compose χ.D) = F := ht.symm
  have hper : χ'.period = (χ'.period.toNat : ℤ) := by rw [hqc]; rfl
  have hFt' : F = translate t (χ.ω.compose χ.D) := ht
  obtain ⟨m, G, hGs, hpl, hpu⟩ := orientation_profile hηl hq2 hCc hCc2 hFc hFC hZ' hZn
  have hGc : IsConnectedSkew (χ'.ω.compose χ'.D) := hηl.isConnectedSkew_compose hCc
  have hZc : IsConnectedSkew Z := isConnectedSkew_component (CornerGluing.IsSkew.interior hCc.1) hZ'
  have hVc : IsConnectedSkew G.cells := Profile.isConnectedSkew_cells G
  have hVs : cellSchur G.cells = cellSchur (χ'.ω.compose Z) := by
    rw [cellSchur_of_isConnectedSkew hVc, cellProfile_cells]; exact hGs
  have hZcard : (χ'.ω.compose Z).card < (χ'.ω.compose χ'.D).card := by
    have := (toCornerMark_isLegal hηl).child_card_descent hCc hCc2 hZ'
    rwa [toCornerMark_compose, toCornerMark_compose] at this
  have hHcard : F.card = (χ'.ω.compose χ'.D).card := card_eq_of_cellSchur_eq hGc hFc.1 hFC
  have hVcard : G.cells.card = (χ'.ω.compose Z).card :=
    card_eq_of_cellSchur_eq (hηl.isConnectedSkew_compose hZc) hVc.1 hVs
  have hLE : χ'.ω.IsLegalEmpty := ⟨hηl, hemp.1⟩
  have hEc' : IsConnectedSkew χ'.ω.E := hηl.1.1
  have hspE : (span χ'.ω.E : ℤ) = χ'.ω.period := MarkedInner.IsLegalEmpty.span_eq hLE
  have hpw := paper_parent_window hωl hDc t hperq
  have hFRc : IsConnectedSkew (rotate F) := isConnectedSkew_rotate hFc
  have hωr : χ.ω.rotate.IsLegal := isLegal_rotate hωl
  have hDr : IsConnectedSkew (rotate χ.D) := isConnectedSkew_rotate hDc
  have hperqr : (χ'.period.toNat : ℤ) < χ.ω.rotate.period := hperq
  have hpwr := paper_parent_window hωr hDr (-t) hperqr
  have hFRt : translate (-t) (χ.ω.rotate.compose (rotate χ.D)) = rotate F := by
    rw [rotate_compose hDc.2.1, ← rotate_translate_eq, hFt]
  have hspFR : (χ'.period.toNat : ℤ) < (span (rotate F) : ℤ) := by
    rw [span_rotate]; exact hspF
  have hfin : ∀ U : Diagram, BothWin G.cells U → (U = χ'.ω.E ∨ U = rotate χ'.ω.E) →
      ∃ U : Diagram, IsConnectedSkew U ∧ (span U : ℤ) = χ'.period ∧
        (∀ j : ℕ+, cellSchur ((emptyMarkH U).compose (rowCells 0 ((j : ℕ) : ℤ))) =
          cellSchur (χ'.ω.compose (rowCells 0 ((j : ℕ) : ℤ)))) ∧
        (U = χ'.ω.E ∨ U = rotate χ'.ω.E) ∧ BothWin χ.ω.E U := by
    intro U hW hU
    obtain ⟨c1, c2, c3⟩ := conormal_rep_data hηl hemp hU
    have hUs : (span U : ℤ) = (χ'.period.toNat : ℤ) := c2.trans hper
    have hUs' : (span (rotate U) : ℤ) = (χ'.period.toNat : ℤ) := by rw [span_rotate]; exact hUs
    obtain ⟨l1, l2⟩ := win_transfer_lower hFc hspF hpl hW.1 hUs
    obtain ⟨u1, u2⟩ := win_transfer_upper hFc hspF hpu hW.2 hUs'
    refine ⟨U, c1, c2, c3, hU, ⟨fun x hx h0 hlt => ?_, fun y hy => ?_⟩,
      ⟨fun x hx h0 hlt => ?_, fun y hy => ?_⟩⟩
    · have hlt' : x < (χ'.period.toNat : ℤ) := by rw [← hUs]; exact hlt
      exact l1 x (by rw [hFt']; exact hpw.1 x hx h0 hlt') h0 hlt'
    · obtain ⟨-, hyl⟩ := betaY_bounds c1 hy
      have hyF := l2 y hy (by rw [← hUs]; exact hyl)
      exact hpw.2 y (by rw [← hFt']; exact hyF) (by rw [← hUs]; exact hyl)
    · have hlt' : x < (χ'.period.toNat : ℤ) := by rw [← hUs']; exact hlt
      refine u1 x ?_ h0 hlt'
      rw [← hFRt]; exact hpwr.1 x hx h0 hlt'
    · obtain ⟨-, hyl⟩ := betaY_bounds (isConnectedSkew_rotate c1) hy
      have hyl' : y < (χ'.period.toNat : ℤ) := by rw [← hUs']; exact hyl
      have hyF := u2 y hy hyl'
      rw [← hFRt] at hyF
      exact hpwr.2 y hyF hyl'
  obtain ⟨V', ⟨A, hA, -, -, hcase⟩, t0, hVt⟩ := fine_factor hset0 hs hZc hZn ⟨hVc, hVs⟩ (by
    have := hset0.2.2.1; omega)
  rcases hcase with rfl | rfl
  · refine hfin χ'.ω.E ?_ (Or.inl rfl)
    rw [hVt, bothWin_translate (hηl.isConnectedSkew_compose hA)]
    exact bothWin_self hLE hA
  · have hLE' : χ'.ω.rotate.IsLegalEmpty := isLegalEmpty_rotate hLE
    refine hfin χ'.ω.rotate.E ?_ (Or.inr rfl)
    rw [hVt, bothWin_translate (hLE'.1.isConnectedSkew_compose hA)]
    exact bothWin_self hLE' hA

/-- **`prop:noncell-realization`, empty-mark branch**, with no orientation input. -/
theorem emptyNoncellRealization_single : EmptyNoncellRealization :=
  emptyNoncellRealization' conormal_caps_single

end SkewRibbonPeriod
