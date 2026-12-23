/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadChartMain.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SpanHeadMain
import SkewRestorationClock.Operators.WindowProfile
import SkewRestorationClock.Operators.ChiValue

/-!
# `lem:span-head` on a chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): at a common internal cut head of a chart with a spanning member on
the mate, the support is contained in the initial support pair.

`lem_span_head_main` takes the chart, a window `[t p, t p + w]` with `w` the width of the cap, the
statement that the plus head of the mate spans the window with no start inside, and for the other
reading the dichotomy: it omits column `0`, or it spans with no start inside.  The head profiles
`P`, `P'` are produced from the selections (`window_profile`); the residue of the source sum
(`SourceResidue`, one occurrence or two) and the equality of the terminal Schur complements
of the two head profiles are named inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- The pole part of the source sum of the two principal `𝒦`-blocks of the head at the window
`[a, a + w]` is `k e ⊗ e_w`. -/
def SourceResidue {r : ℕ} (PF : Profile (r + 1)) (a w : ℕ) (k : KK)
    (ι : LambdaField →+* LaurentSeries KK) : Prop :=
  ∀ i j : Fin (w + 1), ∃ φ : PowerSeries KK, ι ((kOp (blk (Prof.properPaddedInverse PF) a a (w + 1))
      (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
      (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) +
    kOp (blk (antiT (Prof.properPaddedInverse PF)) a a (w + 1))
      (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
      (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)) i j) =
    ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
      (PowerSeries.C (k * (if i = 0 ∧ j = Fin.last w then (1 : KK) else 0)))

/-- **`lem:span-head`** on a chart, with the plus head of the mate spanning. -/
theorem lem_span_head_main {F : Diagram} {χ : Chart} {p : ℕ} (hchart : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D)
    (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hwid : w = χ.ω.width) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    -- the plus head spans with no start inside
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH ∧ Fin.last w ∈ winSel (t * p) w hw IH ∧
        NoStart (winSel (t * p) w hw CH) (winSel (t * p) w hw IH))
    -- the other reading omits column `0`, or spans with no start inside
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' → (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH' →
      Fin.last w ∈ winSel (t * p) w hw IH' ∧
        NoStart (winSel (t * p) w hw CH') (winSel (t * p) w hw IH'))
    -- the terminal Schur complements of the two head profiles agree
    (hχeq : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w)
      (hs' : Prof.span P' = w),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) = hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) =
        hs' ▸ Prof.fullPaddedInverse P' →
      coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) =
        coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries))
    -- the residue of the source sum at the pole of the plus head: one occurrence (the other
    -- reading omits column `0`)
    (hZ1 : ∀ {n : ℕ} (P : Profile n) (hs : Prof.span P = w),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) = hs ▸ Prof.fullPaddedInverse P →
      (∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
        IsPaddedInverse (mulMat (Prof.span PF) jtSeries)
          (antiT (hm ▸ Prof.properPaddedInverse PH)) CH' IH' →
        (0 : Fin (w + 1)) ∉ winSel (t * p) w hw CH') →
      ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q) →
      ι (borderChi (mulMat w jtSeries) (hs ▸ Prof.properPaddedInverse P) 0 (Fin.last w)) =
        HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK) →
      SourceResidue PF (t * p) w 1 ι)
    -- and two occurrences
    (hZ2 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w)
      (hs' : Prof.span P' = w),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) = hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) =
        hs' ▸ Prof.fullPaddedInverse P' →
      ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q) →
      ι (borderChi (mulMat w jtSeries) (hs ▸ Prof.properPaddedInverse P) 0 (Fin.last w)) =
        HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK) →
      SourceResidue PF (t * p) w 2 ι) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw CH →
        ∃ h : w + 1 ≤ Prof.span PF + 1, winEmb 0 w (by omega) x ∈ CH) ∧
      ((0 : Fin (w + 1)) ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : w + 1 ≤ Prof.span PF + 1,
          winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨_, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS ht
  have e : t * p + χ.ω.width + 1 = t * p + (w + 1) := by omega
  rw [e] at cH' cHa'
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hp0, hpl, hpstart⟩ := hspanp CH IH hH
  obtain ⟨n, P, hs, hhead, hCs, hIs⟩ := window_profile hw0 hw hH cH cH' hp0 hpl hpstart
  by_cases h0m : (0 : Fin (w + 1)) ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding)
  · -- both readings span
    obtain ⟨hml, hmstart⟩ := hspanm _ _ hH' h0m
    obtain ⟨n', P', hs', hheadm, hCms, hIms⟩ := window_profile hw0 hw hH' cHa cHa' h0m hml hmstart
    have hχ0 := hχeq P P' hs hs' hhead hheadm
    have hZ0 := hZ2 P P' hs hs' hhead hheadm
    subst hs
    obtain ⟨CH₂, IH₂, hH₂, hp, hq⟩ := lem_span_head_two hchart hF' hD PF PH v hFeq hS ht hm P P'
      hwid hs' hw
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH).1, ← Prof.selC_self P]; exact hCs)
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH).2, ← Prof.selI_self P]; exact hIs)
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH').1]; exact hCms)
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH').2]; exact hIms)
      hχ0 hZ0
    obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH
    refine ⟨CH₂, IH₂, hH₂, ?_, ?_⟩
    · intro x hx0 hx
      have hx' : x ∈ insert 0 (Finset.univ.image (Prof.properCol P)) := by
        rw [← Prof.selC_self P, ← hCs]; exact hx
      rcases Finset.mem_insert.mp hx' with h | h
      · exact absurd h hx0
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
        exact hp j
    · intro _ x hx0 hx
      have hx' : x ∈ insert 0 (Prof.selC P' (Prof.span P)) := by rw [← hCms]; exact hx
      rcases Finset.mem_insert.mp hx' with h | h
      · exact absurd h hx0
      · exact hq x h
  · -- the other reading omits column `0`
    have hnon : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
        IsPaddedInverse (mulMat (Prof.span PF) jtSeries)
          (antiT (hm ▸ Prof.properPaddedInverse PH)) CH' IH' →
        (0 : Fin (w + 1)) ∉ (Finset.univ.filter fun j => winEmb (t * p) w hw j ∈ CH') := by
      intro CH' IH' h'
      rw [(padded_sel_unique h' hH').1]
      exact h0m
    have hZ0 := hZ1 P hs hhead hnon
    subst hs
    obtain ⟨c, ι, hι, hχ⟩ := exists_pole_expansion_any P
    obtain ⟨CH₂, IH₂, hH₂, hp⟩ := lem_span_head_final hchart hF' hD PF PH v hFeq hS ht hm P hwid
      ι c hι hw hhead
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH).1, ← Prof.selC_self P]; exact hCs)
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH).2, ← Prof.selI_self P]; exact hIs)
      1 hχ (by simp) hnon
      (by
        intro i j
        obtain ⟨φ, hφ⟩ := hZ0 c ι hι hχ i j
        exact ⟨φ, by rw [hφ, one_mul]⟩)
    obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH
    refine ⟨CH₂, IH₂, hH₂, ?_, fun h => absurd h h0m⟩
    intro x hx0 hx
    have hx' : x ∈ insert 0 (Finset.univ.image (Prof.properCol P)) := by
      rw [← Prof.selC_self P, ← hCs]; exact hx
    rcases Finset.mem_insert.mp hx' with h | h
    · exact absurd h hx0
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
      exact hp j

end SkewRestorationClock.Operators
