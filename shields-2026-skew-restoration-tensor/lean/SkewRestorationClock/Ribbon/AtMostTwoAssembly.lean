/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/AtMostTwoAssembly.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ChartWords

/-!
# At most two varying labeled residues from the head inclusions

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`, proof): "The initial and terminal populations are `w + 2`, `w` by the unit cuts.
Hence all but two slots are fixed on every head.  Use `lem:private-count`, `prop:two-slots`."

`headSupp B p w j` is the set of labeled residues `(ℓ, r)`, `r ≤ w`, in the support pair of the head
`j` (support of `X` is `1 - X`, support of `Y` is `Y`).  If the support pair of every internal head
contains that of the terminal head and is contained in that of the initial head, the initial head has
two more elements than the terminal head, and no private labeled residue varies, then at most two
labeled residues vary (`card_varies_le_two`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

/-- The support pair of the head `j` of the closed words of `B`. -/
def headSupp (B : Diagram) (p w j : ℕ) : Finset (Label × ℕ) :=
  (Finset.univ ×ˢ Finset.range (w + 1)).filter fun a =>
    support (wordX B) (wordY B) a.1 (j * p + a.2) = 1

theorem card_varies_le_two {B : Diagram} {p w M : ℕ} (hM : 2 ≤ M) (hw : w < p)
    (hN : span B = M * p + w)
    (hword : ∀ k, (wordX B k = 0 ∨ wordX B k = 1) ∧ (wordY B k = 0 ∨ wordY B k = 1))
    (hpriv : ∀ (ℓ : Label) {r0 : ℕ}, w + 1 ≤ r0 → r0 < p → ¬ DiagramVaries B p ℓ r0)
    (hincl : ∀ j, 1 ≤ j → j < M →
      headSupp B p w j ⊆ headSupp B p w 0 ∧ headSupp B p w M ⊆ headSupp B p w j)
    (hpop : (headSupp B p w 0).card = (headSupp B p w M).card + 2) :
    (diagramVariesSet B p).card ≤ 2 := by
  classical
  have hsupp01 : ∀ (ℓ : Label) k, support (wordX B) (wordY B) ℓ k = 0 ∨
      support (wordX B) (wordY B) ℓ k = 1 := fun ℓ k => by
    have := hword k
    cases ℓ <;> simp only [support] <;> omega
  have hMsub0 : headSupp B p w M ⊆ headSupp B p w 0 :=
    (hincl 1 le_rfl (by omega)).2.trans (hincl 1 le_rfl (by omega)).1
  have hsub : diagramVariesSet B p ⊆ headSupp B p w 0 \ headSupp B p w M := by
    intro a ha
    obtain ⟨ℓ, r⟩ := a
    rw [diagramVariesSet, mem_variesSet] at ha
    obtain ⟨hr, hv⟩ := ha
    simp only at hr
    have hrw : r ≤ w := by
      by_contra h
      exact hpriv ℓ (by omega) hr hv
    by_contra hnot
    have hmemj : ∀ j, (ℓ, r) ∈ headSupp B p w j ↔
        support (wordX B) (wordY B) ℓ (j * p + r) = 1 := fun j => by
      simp only [headSupp, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    -- the support is the same at every head
    have hconst : ∀ j ≤ M, support (wordX B) (wordY B) ℓ (j * p + r) =
        support (wordX B) (wordY B) ℓ r := by
      have h0 : (0 : ℕ) * p + r = r := by simp
      by_cases hmem : (ℓ, r) ∈ headSupp B p w 0
      · have hM : (ℓ, r) ∈ headSupp B p w M := by
          by_contra hn; exact hnot (Finset.mem_sdiff.mpr ⟨hmem, hn⟩)
        have h1 : ∀ j ≤ M, (ℓ, r) ∈ headSupp B p w j := fun j hj => by
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · exact hmem
          rcases hj.lt_or_eq with hjM | rfl
          · exact (hincl j hj0 hjM).2 hM
          · exact hM
        intro j hj
        have a1 := (hmemj j).mp (h1 j hj)
        have a2 := (hmemj 0).mp hmem
        rw [h0] at a2
        rw [a1, a2]
      · have h1 : ∀ j ≤ M, (ℓ, r) ∉ headSupp B p w j := fun j hj hmj => by
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · exact hmem hmj
          rcases hj.lt_or_eq with hjM | rfl
          · exact hmem ((hincl j hj0 hjM).1 hmj)
          · exact hmem (hMsub0 hmj)
        intro j hj
        have a1 := hsupp01 ℓ (j * p + r)
        have a2 := hsupp01 ℓ (0 * p + r)
        have n1 := fun h => h1 j hj ((hmemj j).mpr h)
        have n2 := fun h => h1 0 (Nat.zero_le _) ((hmemj 0).mpr h)
        rw [h0] at a2 n2
        rcases a1 with a1 | a1
        · rcases a2 with a2 | a2
          · rw [a1, a2]
          · exact absurd a2 n2
        · exact absurd a1 n1
    refine (not_varies_iff.mpr ?_) hv
    intro i j hi hj hir hjr
    have key : ∀ i, i ≤ span B → i % p = r → ∃ k ≤ M, i = k * p + r := by
      intro i hi hir
      have hdiv := Nat.div_add_mod i p
      rw [hir] at hdiv
      refine ⟨i / p, ?_, by rw [mul_comm] at hdiv; omega⟩
      by_contra hcon
      have : (M + 1) * p ≤ i / p * p := Nat.mul_le_mul_right p (by omega)
      rw [hN] at hi
      nlinarith
    show word (wordX B) (wordY B) ℓ i = word (wordX B) (wordY B) ℓ j
    obtain ⟨ki, hki, rfl⟩ := key i hi hir
    obtain ⟨kj, hkj, rfl⟩ := key j hj hjr
    have e1 := hconst ki hki
    have e2 := hconst kj hkj
    have e3 := support_sub (wordX B) (wordY B) ℓ (ki * p + r) (kj * p + r)
    rw [e1, e2, sub_self] at e3
    split_ifs at e3 <;> omega
  have := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hMsub0] at this
  omega

/-- **At most two labeled residues of the mate vary, from the head inclusions on a chart.**  For a proper
legal chart with ribbon outer, `p = w + 1 + L + 1`, `span D = M' + 1`, and a Schur-equal connected
mate `H`: if the number of positions with `Y = 1` in the last private window equals that in the first
(`hrank`), the support pair of every internal head of `H` contains that of the terminal head and is
contained in that of the initial head (`hincl`), and the initial head has two more elements than the
terminal head (`hpop`), then at most two labeled residues of the closed words of `H` vary. -/
theorem atMostTwoVary_of_inclusions {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hw2 : χ.ω.width + 2 ≤ p) {L M' : ℕ}
    (hL : p = χ.ω.width + 1 + L + 1) (hM' : span χ.D = M' + 1)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))
    (hrank : ((Finset.range (L + 1)).filter fun x =>
        wordY PH.cells (χ.ω.width + 1 + M' * p + x) = 1).card =
      ((Finset.range (L + 1)).filter fun x => wordY PH.cells (χ.ω.width + 1 + x) = 1).card)
    (hincl : ∀ j, 1 ≤ j → j < M' + 1 →
      headSupp PH.cells p χ.ω.width j ⊆ headSupp PH.cells p χ.ω.width 0 ∧
        headSupp PH.cells p χ.ω.width (M' + 1) ⊆ headSupp PH.cells p χ.ω.width j)
    (hpop : (headSupp PH.cells p χ.ω.width 0).card =
      (headSupp PH.cells p χ.ω.width (M' + 1)).card + 2) :
    (diagramVariesSet PH.cells p).card ≤ 2 := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hspanPF : Prof.span PF = (M' + 1) * p + χ.ω.width := by
    have : Prof.span PF = span χ.D * p + χ.ω.width := by
      rw [← hspanF, hFeq, SkewGluing.span_translate]
      unfold Prof.span
      exact (Prof.span_cells (P := PF)).symm
    rw [this, hM']
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hN : SkewGluing.span PH.cells = (M' + 1) * p + χ.ω.width := by
    rw [← hsp, Prof.span_cells]; exact hspanPF
  exact card_varies_le_two (M := M' + 1) (by omega) (by omega) hN
    (fun k => ⟨by rw [Prof.wordX_cells]; split_ifs <;> simp,
      by rw [Prof.wordY_cells]; split_ifs <;> simp⟩)
    (fun ℓ r0 h1 h2 => mate_private_not_varies hχ hF hD PF PH v hFeq hS hw2 hL hM' e he hweak hrank
      ℓ h1 h2) hincl hpop

end SkewRestorationClock.Ribbon
