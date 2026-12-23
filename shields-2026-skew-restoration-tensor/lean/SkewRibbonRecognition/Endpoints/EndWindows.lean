-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/EndWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/EndWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/EndWindows.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.EndpointWords
import SkewRibbonRecognition.Endpoints.SpliceCells
import SkewRibbonRecognition.Endpoints.CapsOfLanding
import SkewRibbonRecognition.Endpoints.EndpointIncidence
import SkewRibbonRecognition.Endpoints.CellWords
import SkewRibbonRecognition.Endpoints.SpliceWords

/-!
# The end windows of the endpoint splices

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

Under the hypotheses of `ph:endpoint-splice` (ordinary `(a)` finer, `s = v`, `t = 0`, ordinary upper of
width `0 < w < v`), the first `δ` diagonals of both splices are the cap `B` and the last `δ` are the
cap `D`: the cell diagram of `S = D ◁ J` or `T = J ◁ B`, restricted to the contents `[0, δ - 1]` or
`[N, N + δ - 1]`, is the corresponding cap.  Both caps are windows of `W`, and the splices read the
same boundary words on those windows.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewRibbonRecognition.Comparison

theorem bh_last {n : ℕ} (D : BetaDiagram (n + 1)) (hN : IsNorm D) (hc : D.Connected) :
    bh D (D.row 0 - 1) = 1 := by
  have hs := span_betaCells D hN hc
  have h := heightAt_last (betaCells_connected D hN hc)
  rw [hs] at h
  have hpos := top_pos D hN
  rwa [heightAt_betaCells D hN hc (by omega) (by omega)] at h

theorem heightAt_E_upper (L : LandingData) (hl : L.μ.IsLegalNonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hw : (L.w : ℤ) < L.μ.width) :
    heightAt L.μ.E (L.μ.period + L.w) = heightAt L.μ.W (L.w : ℤ) := by
  have hEc : IsConnectedSkew L.μ.E := hl.isConnectedSkew_E
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hq := hl.width_lt_period
  have hspE := hl.span_eq
  have hmW := hl.minContent_W
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hspW : (span L.μ.W : ℤ) = L.μ.width := rfl
  rw [heightAt_eq hEc (by omega) (by omega), heightAt_eq hWc (by omega) (by omega), hmW]
  have e := height_E_upper hl hph (a := (L.w : ℤ)) (by omega) (by omega)
  have e2 := height_upper hl (a := (L.w : ℤ)) (by omega) (by omega)
  rw [show L.μ.period + (L.w : ℤ) = (L.w : ℤ) + L.μ.period by ring, e, e2]
  simp

theorem normalize_eq_contentWindow_full {W : Diagram} (hW : IsConnectedSkew W) :
    normalize W = contentWindow W 0 ((span W : ℤ) - 1) := by
  have hN := isConnectedSkew_normalize hW
  have hmin : minContent (normalize W) = 0 := by
    have h1 := content_sw hN.2.1
    rw [MarkedInner.sw_normalize_eq hW] at h1
    simpa [content] using h1.symm
  have hmax := MarkedInner.maxContent_normalize hW
  have hfilt : (normalize W).filter (fun x => 0 ≤ content x ∧ content x ≤ (span W : ℤ) - 1) =
      normalize W := by
    apply Finset.filter_true_of_mem
    intro x hx
    have hc := content_mem_contents hx
    have hm := (isConnectedSkew_iff_diagonal.mp hN).mem_contents_iff.mp hc
    omega
  unfold contentWindow
  rw [hfilt]
  exact (normalize_normalize hW.2.1).symm

section Main

variable (L : LandingData) (hy : EndpointHyp L)
include hy

theorem endpoint_nonempty : L.μ.W.Nonempty := by
  have h1 : 1 ≤ (L.μ.width : ℤ) := hy.contacts.1
  have : 0 < span L.μ.W := by
    have : (span L.μ.W : ℤ) = L.μ.width := rfl
    omega
  have hc : (contents L.μ.W).Nonempty := Finset.card_pos.mp this
  unfold contents at hc
  exact Finset.image_nonempty.mp hc

/-- The four window clauses of `ph:endpoint-splice`. -/
theorem endpointSplice_windows :
    contentWindow (betaCells (spliceS L)) 0 (L.δ - 1) = normalize (capB L) ∧
    contentWindow (betaCells (spliceT L)) 0 (L.δ - 1) = normalize (capB L) ∧
    contentWindow (betaCells (spliceS L)) (span L.μ.E : ℤ) ((span L.μ.E : ℤ) + L.δ - 1) =
      normalize (capD L) ∧
    contentWindow (betaCells (spliceT L)) (span L.μ.E : ℤ) ((span L.μ.E : ℤ) + L.δ - 1) =
      normalize (capD L) := by
  obtain ⟨O, -⟩ := hy.upper
  have hWne := endpoint_nonempty L hy
  have hph := hy.contacts
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hWne⟩
  have hwv : (L.w : ℤ) < L.μ.width := by exact_mod_cast hy.w_lt
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hEc : IsConnectedSkew L.μ.E := hl.isConnectedSkew_E
  have hspan : (span L.μ.W : ℤ) = L.μ.width := rfl
  have hwz : L.μ.widthZ = (L.μ.width : ℤ) := rfl
  have hp : Pinches L (L.μ.width : ℤ) 0 :=
    pinches_of_original L hWne hph (by omega) O
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hq := hl.width_lt_period
  have hN : (span L.μ.E : ℤ) = L.μ.period + L.μ.width := hl.span_eq
  -- the caps
  obtain ⟨hBc, hBs⟩ := capB_connected L hWc hwv hspan hp
  obtain ⟨hDc, hDs⟩ := capD_connected L hWc hwv hspan hp
  have hnB : normalize (capB L) = contentWindow L.μ.W 0 (L.δ - 1) := by
    by_cases h0 : L.w = 0
    · have : capB L = L.μ.W := by simp [capB, h0]
      rw [this, normalize_eq_contentWindow_full hWc, hspan, hδ, h0, Nat.cast_zero, sub_zero]
    · have hb : capB L = contentWindow L.μ.W 0 (L.δ - 1) := by simp [capB, h0]
      rw [hb]; exact normalize_contentWindow (hb ▸ hBc)
  have hnD : normalize (capD L) = contentWindow L.μ.W (L.w : ℤ) ((L.μ.width : ℤ) - 1) := by
    by_cases h0 : L.w = 0
    · have : capD L = L.μ.W := by simp [capD, h0]
      rw [this, normalize_eq_contentWindow_full hWc, hspan, h0]; simp
    · have hd : capD L = contentWindow L.μ.W (L.w : ℤ) ((L.μ.width : ℤ) - 1) := by simp [capD, h0]
      rw [hd]; exact normalize_contentWindow (hd ▸ hDc)
  have hpl : heightAt L.μ.W (L.w : ℤ) = 1 := hp.2.2.1
  have hpd : heightAt L.μ.W (L.δ - 1) = 1 := hp.2.2.2
  have hlastW : heightAt L.μ.W ((L.μ.width : ℤ) - 1) = 1 := by
    have := heightAt_last hWc; rwa [hspan] at this
  -- the beta diagrams
  set Jd := betaDiagramOf (cellProfile L.μ.E).2 with hJd
  set Bd := betaDiagramOf (cellProfile (capB L)).2 with hBd
  set Dd := betaDiagramOf (cellProfile (capD L)).2 with hDd
  have nJ : IsNorm Jd := betaDiagramOf_isNorm _
  have nB : IsNorm Bd := betaDiagramOf_isNorm _
  have nD : IsNorm Dd := betaDiagramOf_isNorm _
  have cJ : Jd.Connected := betaDiagramOf_connected _
  have cB : Bd.Connected := betaDiagramOf_connected _
  have cD : Dd.Connected := betaDiagramOf_connected _
  have rJ : Jd.row 0 = (span L.μ.E : ℤ) := xi_zero_cellProfile hEc
  have rB : Bd.row 0 = L.δ := by
    have := xi_zero_cellProfile hBc; rw [hBs] at this; exact this
  have rD : Dd.row 0 = L.δ := by
    have := xi_zero_cellProfile hDc; rw [hDs] at this; exact this
  have hSdef : spliceS L = splice Dd Jd nD nJ := rfl
  have hTdef : spliceT L = splice Jd Bd nJ nB := rfl
  -- words of the three factors
  have wJ : ∀ x : ℤ, 1 ≤ x → x < (span L.μ.E : ℤ) →
      betaWord Jd x = (SkewGluing.wordA L.μ.E x, SkewGluing.wordB L.μ.E x) :=
    fun x h1 h2 => betaWord_profile hEc h1 h2
  have wB : ∀ x : ℤ, 1 ≤ x → x < L.δ →
      betaWord Bd x = (SkewGluing.wordA L.μ.W x, SkewGluing.wordB L.μ.W x) := by
    intro x h1 h2
    by_cases h0 : L.w = 0
    · have : capB L = L.μ.W := by simp [capB, h0]
      rw [hBd, this, betaWord_profile hWc h1 (by omega)]
    · have hb : capB L = contentWindow L.μ.W 0 (L.δ - 1) := by simp [capB, h0]
      rw [hBd, betaWord_profile hBc h1 (by omega)]
      have := wordA_contentWindow hWc (lo := 0) (hi := L.δ - 1) le_rfl (by omega) (by omega)
        (heightAt_zero hWc) hpd (k := x) h1 (by omega)
      have h' := wordB_contentWindow hWc (lo := 0) (hi := L.δ - 1) le_rfl (by omega) (by omega)
        (heightAt_zero hWc) hpd (k := x) h1 (by omega)
      rw [hb, this, h']; simp
  have wD : ∀ x : ℤ, 1 ≤ x → x < L.δ →
      betaWord Dd x =
        (SkewGluing.wordA L.μ.W ((L.w : ℤ) + x), SkewGluing.wordB L.μ.W ((L.w : ℤ) + x)) := by
    intro x h1 h2
    by_cases h0 : L.w = 0
    · have : capD L = L.μ.W := by simp [capD, h0]
      rw [hDd, this, betaWord_profile hWc h1 (by omega)]
      simp [h0]
    · have hd : capD L = contentWindow L.μ.W (L.w : ℤ) ((L.μ.width : ℤ) - 1) := by simp [capD, h0]
      rw [hDd, betaWord_profile hDc h1 (by omega)]
      have := wordA_contentWindow hWc (lo := (L.w : ℤ)) (hi := (L.μ.width : ℤ) - 1) (by omega)
        (by omega) (by omega) hpl hlastW (k := x) h1 (by omega)
      have h' := wordB_contentWindow hWc (lo := (L.w : ℤ)) (hi := (L.μ.width : ℤ) - 1) (by omega)
        (by omega) (by omega) hpl hlastW (k := x) h1 (by omega)
      rw [hd, this, h']
  -- the heights `bh` of the factors at their last diagonal
  have hJ1 : bh Jd (Jd.row 0 - 1) = 1 := bh_last Jd nJ cJ
  have hB1 : bh Bd (Bd.row 0 - 1) = 1 := bh_last Bd nB cB
  -- the cell diagrams of the splices
  have cS := splice_cells_connected Dd Jd nD nJ cD cJ
  have cT := splice_cells_connected Jd Bd nJ nB cJ cB
  have sS := splice_cells_span Dd Jd nD nJ cD cJ
  have sT := splice_cells_span Jd Bd nJ nB cJ cB
  rw [rD, rJ] at sS
  rw [rJ, rB] at sT
  have rS0 : (splice Dd Jd nD nJ).row 0 = L.δ + (span L.μ.E : ℤ) := by
    rw [splice_row_zero, rD, rJ]
  have rT0 : (splice Jd Bd nJ nB).row 0 = (span L.μ.E : ℤ) + L.δ := by
    rw [splice_row_zero, rB, rJ]
  rw [hSdef, hTdef, hnB, hnD]
  have hNδ : (span L.μ.E : ℤ) - L.δ = L.μ.period + L.w := by rw [hN, hδ]; ring
  have hbhJ : ∀ x : ℤ, 0 ≤ x → x < (span L.μ.E : ℤ) → bh Jd x = bhD L.μ.E x := by
    intro x h0 h1
    unfold bh bhD
    have e : ∀ y ∈ Finset.Icc 1 x, (betaWord Jd y).1 - (betaWord Jd y).2 =
        SkewGluing.wordA L.μ.E y - SkewGluing.wordB L.μ.E y := fun y hy => by
      rw [Finset.mem_Icc] at hy
      rw [wJ y hy.1 (by omega)]
    rw [Finset.sum_congr rfl e]
  have hbhJW : ∀ x : ℤ, 0 ≤ x → x ≤ L.δ - 1 → bhD L.μ.E x = bhD L.μ.W x := fun x h0 h1 =>
    bhD_congr (fun y hy1 hy2 => wordA_E_eq_W hl hph hy1 (by omega))
      (fun y hy1 hy2 => wordB_E_eq_W hl hph hy1 (by omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the first window of `S`
    have hhe : heightAt (betaCells (splice Dd Jd nD nJ)) (L.δ - 1) = 1 := by
      rw [heightAt_betaCells _ (splice_norm Dd Jd nD nJ) (splice_connected Dd Jd nD nJ cD cJ)
        (by omega) (by omega), bh_splice_low Dd Jd nD nJ (by omega) (by rw [rJ]; omega),
        hbhJ _ (by omega) (by omega), hbhJW _ (by omega) le_rfl,
        ← heightAt_eq_bhD hWc (by omega) (by omega)]
      exact hpd
    refine contentWindow_eq_of_words cS hWc le_rfl (by omega) (by omega) (heightAt_zero cS) hhe
      le_rfl (by omega) (by omega) (heightAt_zero hWc) hpd (by ring) ?_ ?_
    · intro x h1 h2
      rw [zero_add, splice_cells_wordA_low Dd Jd nD nJ cD cJ h1 (by rw [rJ]; omega),
        wJ x h1 (by omega)]
      exact wordA_E_eq_W hl hph h1 (by omega)
    · intro x h1 h2
      rw [zero_add, splice_cells_wordB_low Dd Jd nD nJ cD cJ h1 (by rw [rJ]; omega),
        wJ x h1 (by omega)]
      exact wordB_E_eq_W hl hph h1 (by omega)
  · -- the first window of `T`
    have hhe : heightAt (betaCells (splice Jd Bd nJ nB)) (L.δ - 1) = 1 := by
      rw [heightAt_betaCells _ (splice_norm Jd Bd nJ nB) (splice_connected Jd Bd nJ nB cJ cB)
        (by omega) (by omega), bh_splice_low Jd Bd nJ nB (by omega) (by rw [rB]; omega)]
      have := hB1; rw [rB] at this; exact this
    refine contentWindow_eq_of_words cT hWc le_rfl (by omega) (by omega) (heightAt_zero cT) hhe
      le_rfl (by omega) (by omega) (heightAt_zero hWc) hpd (by ring) ?_ ?_
    · intro x h1 h2
      rw [zero_add, splice_cells_wordA_low Jd Bd nJ nB cJ cB h1 (by rw [rB]; omega),
        wB x h1 (by omega)]
    · intro x h1 h2
      rw [zero_add, splice_cells_wordB_low Jd Bd nJ nB cJ cB h1 (by rw [rB]; omega),
        wB x h1 (by omega)]
  · -- the last window of `S`
    have hlo : heightAt (betaCells (splice Dd Jd nD nJ)) (span L.μ.E : ℤ) = 1 := by
      rw [heightAt_betaCells _ (splice_norm Dd Jd nD nJ) (splice_connected Dd Jd nD nJ cD cJ)
        (by omega) (by omega)]
      have := bh_splice_high Dd Jd nD nJ hJ1 (x := 0) le_rfl
      rw [rJ] at this
      rw [zero_add] at this
      rw [this]; simp [bh]
    have hhi : heightAt (betaCells (splice Dd Jd nD nJ)) ((span L.μ.E : ℤ) + L.δ - 1) = 1 := by
      have := heightAt_last cS
      rw [sS] at this
      rw [show (span L.μ.E : ℤ) + L.δ - 1 = L.δ + (span L.μ.E : ℤ) - 1 by ring]; exact this
    refine contentWindow_eq_of_words cS hWc (by omega) (by omega) (by omega) hlo hhi
      (by omega) (by omega) (by omega) hpl hlastW (by omega) ?_ ?_
    · intro x h1 h2
      have := splice_cells_wordA_high Dd Jd nD nJ cD cJ (x := x) h1 (by rw [rD]; omega)
      rw [rJ] at this
      rw [show (span L.μ.E : ℤ) + x = x + (span L.μ.E : ℤ) by ring, this,
        wD x h1 (by omega)]
    · intro x h1 h2
      have := splice_cells_wordB_high Dd Jd nD nJ cD cJ (x := x) h1 (by rw [rD]; omega)
      rw [rJ] at this
      rw [show (span L.μ.E : ℤ) + x = x + (span L.μ.E : ℤ) by ring, this,
        wD x h1 (by omega)]
  · -- the last window of `T`
    have hlo : heightAt (betaCells (splice Jd Bd nJ nB)) (span L.μ.E : ℤ) = 1 := by
      rw [heightAt_betaCells _ (splice_norm Jd Bd nJ nB) (splice_connected Jd Bd nJ nB cJ cB)
        (by omega) (by omega)]
      have h1 := bh_splice_high Jd Bd nJ nB hB1 (x := (span L.μ.E : ℤ) - L.δ) (by omega)
      rw [rB] at h1
      rw [show (span L.μ.E : ℤ) - L.δ + L.δ = (span L.μ.E : ℤ) by ring] at h1
      rw [h1, hbhJ _ (by omega) (by omega),
        ← heightAt_eq_bhD hEc (by omega) (by omega)]
      have := heightAt_E_upper L hl hph hwv
      rw [hNδ]
      rw [this]; exact hpl
    have hhi : heightAt (betaCells (splice Jd Bd nJ nB)) ((span L.μ.E : ℤ) + L.δ - 1) = 1 := by
      have := heightAt_last cT
      rw [sT] at this; exact this
    refine contentWindow_eq_of_words cT hWc (by omega) (by omega) (by omega) hlo hhi
      (by omega) (by omega) (by omega) hpl hlastW (by omega) ?_ ?_
    · intro x h1 h2
      have := splice_cells_wordA_high Jd Bd nJ nB cJ cB (x := (span L.μ.E : ℤ) - L.δ + x)
        (by omega) (by rw [rJ]; omega)
      rw [rB] at this
      rw [show (span L.μ.E : ℤ) + x = ((span L.μ.E : ℤ) - L.δ + x) + L.δ by ring, this,
        wJ _ (by omega) (by omega),
        show (span L.μ.E : ℤ) - L.δ + x = L.μ.period + ((L.w : ℤ) + x) by rw [hNδ]; ring]
      dsimp only
      rw [wordA_E_shift hl hph (by omega) (by omega), wordA_E_eq_W hl hph (by omega) (by omega)]
    · intro x h1 h2
      have := splice_cells_wordB_high Jd Bd nJ nB cJ cB (x := (span L.μ.E : ℤ) - L.δ + x)
        (by omega) (by rw [rJ]; omega)
      rw [rB] at this
      rw [show (span L.μ.E : ℤ) + x = ((span L.μ.E : ℤ) - L.δ + x) + L.δ by ring, this,
        wJ _ (by omega) (by omega),
        show (span L.μ.E : ℤ) - L.δ + x = L.μ.period + ((L.w : ℤ) + x) by rw [hNδ]; ring]
      dsimp only
      rw [wordB_E_shift hl hph (by omega) (by omega), wordB_E_eq_W hl hph (by omega) (by omega)]

/-- **Part B of `ph:endpoint-splice`.** -/
theorem endpointSplice_partB : EndpointSplicePartB L := by
  obtain ⟨w1, w2, w3, w4⟩ := endpointSplice_windows L hy
  have hWne := endpoint_nonempty L hy
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, hWne⟩
  have hwv : (L.w : ℤ) < L.μ.width := by exact_mod_cast hy.w_lt
  have hWc : IsConnectedSkew L.μ.W := hl.nonemptyMark.2.1
  have hspan : (span L.μ.W : ℤ) = L.μ.width := rfl
  obtain ⟨O, -⟩ := hy.upper
  have hp : Pinches L (L.μ.width : ℤ) 0 := pinches_of_original L hWne hy.contacts (by
    have : L.μ.widthZ = (L.μ.width : ℤ) := rfl
    omega) O
  obtain ⟨hBc, hBs⟩ := capB_connected L hWc hwv hspan hp
  obtain ⟨hwords, hs1, hs2⟩ := endpointSplice_words L hl.isConnectedSkew_E hBc hBs
  exact ⟨hwords, w1, w2, w3, w4, hs1, hs2⟩

end Main

end SkewRibbonRecognition.Endpoints
