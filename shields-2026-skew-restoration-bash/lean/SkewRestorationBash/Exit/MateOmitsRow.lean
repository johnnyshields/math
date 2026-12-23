/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MateClearedLive
import SkewRestorationBash.Exit.RowSetWords
import SkewRestorationBash.Exit.MateLivePin

/-!
# From the cap flags of the live-cap theorems to `OmitsRow`

The live-cap theorems state the cap flags as `A.rows.map valEmbedding = (insert w (rowSet U)).erase a`
and `A.cols.map valEmbedding = colSet U`.  For the realization `Wm = betaRealize U` these are the
`OmitsRow` conditions of its closed flags: the closed rows are `insert w (rowSet U)`, the closed
columns are `colSet U` together with `0`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowSet colSet colPos_cast)

theorem colSet_pos {m : ℕ} (U : BetaDiagram (m + 1)) {x : ℕ} (hx : x ∈ colSet U) : 1 ≤ x := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
  have h := colPos_cast U j
  have hlt : U.col (Fin.last m) < U.col j.castSucc := U.col_strictAnti (Fin.castSucc_lt_last j)
  omega

theorem omitsRow_of_cap_flags {m w a : ℕ} {H : Diagram} (U : BetaDiagram (m + 1)) (hU : U.Connected)
    (hUs : SkewCoframeRigidity.Coframe.span U = w) (A : OneTailActualCap H w)
    (hArows : A.rows.map Fin.valEmbedding = (insert w (rowSet U)).erase a)
    (hAcols : A.cols.map Fin.valEmbedding = colSet U)
    (ha : a ∈ insert w (rowSet U)) (haw : a ≤ w)
    (hspan : span (betaRealize U hU) = w) :
    (OneTailClosedFlags.ofSpan (betaRealize U hU) (betaRealize_connected U hU) hspan).OmitsRow
      A.physicalBoard ⟨a, by omega⟩ := by
  have hmemX : ∀ i : Fin (w + 1), (i.val : ℤ) ∈ betaX (betaRealize U hU) ↔
      i.val ∈ insert w (rowSet U) := by
    intro i
    rw [betaRealize_mem_betaX]
    have e : (∃ i', U.row i' - U.col (Fin.last m) = (i.val : ℤ)) ↔ (i.val : ℤ) ∈ Xpos U := by
      unfold Xpos; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [e]
    have := Xpos_mem_iff U i.val
    rw [hUs] at this
    exact this
  have hmemY : ∀ i : Fin (w + 1), (i.val : ℤ) ∈ betaY (betaRealize U hU) ↔
      i.val = 0 ∨ i.val ∈ colSet U := by
    intro i
    rw [betaRealize_mem_betaY]
    have e : (∃ i', U.col i' - U.col (Fin.last m) = (i.val : ℤ)) ↔ (i.val : ℤ) ∈ Ypos U := by
      unfold Ypos; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [e]
    exact Ypos_mem_iff U i.val
  refine ⟨?_, ?_, ?_⟩
  · change (⟨a, _⟩ : Fin (w + 1)) ∈ Finset.univ.filter
      (fun i : Fin (w + 1) => (i.val : ℤ) ∈ betaX (betaRealize U hU))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hmemX ⟨a, by omega⟩).mpr ha
  · change A.rows = (Finset.univ.filter
      (fun i : Fin (w + 1) => (i.val : ℤ) ∈ betaX (betaRealize U hU))).erase ⟨a, _⟩
    ext i
    have h := congrArg (fun S : Finset ℕ => i.val ∈ S) hArows
    simp only [Finset.mem_map, Finset.mem_erase, Fin.valEmbedding_apply] at h
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hmemX]
    constructor
    · intro hi
      have h' := h.mp ⟨i, hi, rfl⟩
      exact ⟨fun e => h'.1 (by rw [e]), h'.2⟩
    · rintro ⟨hne, hmem⟩
      obtain ⟨j, hj, hji⟩ := h.mpr ⟨fun e => hne (Fin.ext e), hmem⟩
      have : j = i := Fin.ext hji
      rwa [← this]
  · change A.cols = (Finset.univ.filter
      (fun i : Fin (w + 1) => (i.val : ℤ) ∈ betaY (betaRealize U hU))).erase 0
    ext i
    have h := congrArg (fun S : Finset ℕ => i.val ∈ S) hAcols
    simp only [Finset.mem_map, Fin.valEmbedding_apply] at h
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hmemY]
    constructor
    · intro hi
      have h' := h.mp ⟨i, hi, rfl⟩
      exact ⟨fun e => by have := colSet_pos U h'; rw [e] at this; simp at this, Or.inr h'⟩
    · rintro ⟨hne, hmem⟩
      rcases hmem with h0 | hc
      · exact absurd (Fin.ext h0) hne
      · obtain ⟨j, hj, hji⟩ := h.mpr hc
        have : j = i := Fin.ext hji
        rwa [← this]

end SkewRestorationBash
