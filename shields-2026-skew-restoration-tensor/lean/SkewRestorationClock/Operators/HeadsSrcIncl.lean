/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSrcIncl.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SourceResidue
import SkewRestorationClock.Ribbon.WindowLists

/-!
# The inclusions of `lem:include` for the source heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`, `lem:include`) with «The actual end counts» (`eq:cap-table`): on the
source, every internal head contains the rows of the initial head and has its columns inside the
columns of the initial head with `0` restored, and the turned statements hold at the terminal end.

`SlotWords` records what the source words give: the entries at the nonslot phases repeat on every
block, the row slots are `0` at the initial block and `1` at the terminal block, the column slots
`1` at the initial block and `0` at the terminal block (the outer bits `(0, 1)` and `(1, 0)` of
`eq:ports`).  The four set statements `Incl` of `SpanHeadSource.lem_span_head_main_src` follow for an
internal block `t` (`hsrcIncl_of_slotWords`).  `slotWords_of_varies` produces `SlotWords` for the
words of a connected diagram with at most two varying residues (`prop:two-slots`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- The slot structure of the source words. -/
structure SlotWords (X Y : ℕ → ℤ) (p M w : ℕ) (R C : Finset ℕ) : Prop where
  repX : ∀ j ≤ M, ∀ r ≤ w, r ∉ R → X (j * p + r) = X r
  repY : ∀ j ≤ M, ∀ r ≤ w, r ∉ C → Y (j * p + r) = Y r
  initX : ∀ r ∈ R, X r = 0
  termX : ∀ r ∈ R, X (M * p + r) = 1
  initY : ∀ r ∈ C, Y r = 1
  termY : ∀ r ∈ C, Y (M * p + r) = 0

section Words

variable {X Y : ℕ → ℤ} {p M w : ℕ} {R C : Finset ℕ} (h : SlotWords X Y p M w R C)
include h

theorem SlotWords.rows_fwd {j : ℕ} (hj : j ≤ M) {r : ℕ} (hr : r ≤ w) (h1 : X r = 1) :
    X (j * p + r) = 1 := by
  by_cases hs : r ∈ R
  · rw [h.initX r hs] at h1; exact absurd h1 (by norm_num)
  · rw [h.repX j hj r hr hs]; exact h1

theorem SlotWords.cols_fwd {j : ℕ} (hj : j ≤ M) {r : ℕ} (hr : r ≤ w) (h1 : Y (j * p + r) = 1) :
    Y r = 1 := by
  by_cases hs : r ∈ C
  · exact h.initY r hs
  · rw [← h.repY j hj r hr hs]; exact h1

theorem SlotWords.cols_bwd {j : ℕ} (hj : j ≤ M) {r : ℕ} (hr : r ≤ w) (h1 : Y (M * p + r) = 1) :
    Y (j * p + r) = 1 := by
  by_cases hs : r ∈ C
  · rw [h.termY r hs] at h1; exact absurd h1 (by norm_num)
  · rw [h.repY j hj r hr hs, ← h.repY M le_rfl r hr hs]; exact h1

theorem SlotWords.rows_bwd {j : ℕ} (hj : j ≤ M) {r : ℕ} (hr : r ≤ w) (h1 : X (j * p + r) = 1) :
    X (M * p + r) = 1 := by
  by_cases hs : r ∈ R
  · exact h.termX r hs
  · rw [h.repX M le_rfl r hr hs, ← h.repX j hj r hr hs]; exact h1

end Words

section Windows

variable {r : ℕ} (PF : Profile (r + 1)) {X Y : ℕ → ℤ} {p M w : ℕ} {R C : Finset ℕ}

/-- **The forward inclusions at an internal block `j`**: rows of the initial window are rows of the
window `j p`, columns of the window `j p` lie in the columns of the initial window with `0`
restored. -/
theorem incl_fwd (hSW : SlotWords (wordX PF.cells) (wordY PF.cells) p M w R C) (hp : 0 < p)
    (hN : Prof.span PF = M * p + w) {j : ℕ} (hjM : j < M) {b : ℕ} (hbj : b = j * p)
    (hw0 : 0 + (w + 1) ≤ Prof.span PF + 1) (hb : b + (w + 1) ≤ Prof.span PF + 1)
    (CF IF : Finset (Fin (Prof.span PF + 1)))
    (hCF : CF = Finset.univ.image (Prof.properCol PF))
    (hIF : IF = Finset.univ.image (Prof.properRow PF)) :
    Incl w b hw0 hb CF IF := by
  subst hbj hCF hIF
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, -⟩ := (mem_winSel_rows PF hw0 x).mp hx
    refine (mem_winSel_rows PF hb x).mpr ⟨?_, ?_⟩
    · have := hSW.rows_fwd (j := j) hjM.le (r := x) (by omega) (by simpa using h1)
      simpa using this
    · have : j * p ≤ (M - 1) * p := Nat.mul_le_mul_right p (by omega)
      have h2 : (M - 1) * p + p = M * p := by
        rw [← Nat.succ_mul]; congr 1; omega
      have := x.2
      omega
  · obtain ⟨h1, -⟩ := (mem_winSel_cols PF hb x).mp hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ((mem_winSel_cols PF hw0 x).mpr ⟨?_, ?_⟩)
      · have := hSW.cols_fwd (j := j) hjM.le (r := x) (by omega) h1
        simpa using this
      · intro hz; apply hx0
        have : (x : ℕ) = 0 := by omega
        exact Fin.ext (by simpa using this)

/-- **The turned inclusions at an internal block `j`**: the window `b` of the turned selections is
the window `j p` of the originals (`b + (w + 1) + j p = m + 1`). -/
theorem incl_bwd (hSW : SlotWords (wordX PF.cells) (wordY PF.cells) p M w R C) (hp : 0 < p)
    (hN : Prof.span PF = M * p + w) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M) {b : ℕ}
    (hbj : Prof.span PF + 1 - (b + (w + 1)) = j * p)
    (hw0 : 0 + (w + 1) ≤ Prof.span PF + 1) (hb : b + (w + 1) ≤ Prof.span PF + 1)
    (CF IF : Finset (Fin (Prof.span PF + 1)))
    (hCF : CF = Finset.univ.image (Prof.properCol PF))
    (hIF : IF = Finset.univ.image (Prof.properRow PF)) :
    Incl w b hw0 hb (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) := by
  subst hCF hIF
  have hjp : p ≤ j * p := Nat.le_mul_of_pos_left p hj1
  have hw0' : (Prof.span PF + 1 - (0 + (w + 1))) + (w + 1) ≤ Prof.span PF + 1 := by omega
  have hb' : (Prof.span PF + 1 - (b + (w + 1))) + (w + 1) ≤ Prof.span PF + 1 := by omega
  have ea : Prof.span PF + 1 - (0 + (w + 1)) = M * p := by omega
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [mem_winSel_rev hw0 hw0'] at hx
    rw [mem_winSel_rev hb hb']
    obtain ⟨h1, -⟩ := (mem_winSel_cols PF hw0' (Fin.rev x)).mp hx
    refine (mem_winSel_cols PF hb' (Fin.rev x)).mpr ⟨?_, ?_⟩
    · rw [ea] at h1
      rw [hbj]
      exact hSW.cols_bwd (j := j) hjM.le (r := Fin.rev x) (by have := (Fin.rev x).2; omega) h1
    · rw [hbj]; omega
  · rw [mem_winSel_rev hb hb'] at hx
    obtain ⟨h1, -⟩ := (mem_winSel_rows PF hb' (Fin.rev x)).mp hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      rw [mem_winSel_rev hw0 hw0']
      refine (mem_winSel_rows PF hw0' (Fin.rev x)).mpr ⟨?_, ?_⟩
      · rw [ea]
        rw [hbj] at h1
        exact hSW.rows_bwd (j := j) hjM.le (r := Fin.rev x) (by have := (Fin.rev x).2; omega) h1
      · rw [ea]
        have hxpos : 0 < (x : ℕ) := by
          rcases Nat.eq_zero_or_pos (x : ℕ) with h | h
          · exact absurd (Fin.ext (by simpa using h)) hx0
          · exact h
        simp only [Fin.val_rev]
        have := x.2
        omega

end Windows

/-- **`hsrcIncl`**: the four inclusions of `lem:include` for the source selection at an internal
block `t`, for every selection of the proper padded inverse. -/
theorem hsrcIncl_of_slotWords {r : ℕ} (PF : Profile (r + 1)) {p M w t : ℕ}
    {R C : Finset ℕ} (hSW : SlotWords (wordX PF.cells) (wordY PF.cells) p M w R C) (hp : 0 < p)
    (hN : Prof.span PF = M * p + w) (ht1 : 1 ≤ t) (htM : t < M)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1) :
    ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) := by
  intro CF IF hsel
  obtain ⟨hCF, hIF⟩ := padded_sel_unique hsel (Prof.isPaddedInverse_properPaddedInverse PF)
  have hMt : (M - t) * p = M * p - t * p := Nat.sub_mul M t p
  have htp : t * p ≤ M * p := Nat.mul_le_mul_right p htM.le
  have hb2 : Prof.span PF + 1 - (t * p + (w + 1)) = (M - t) * p := by omega
  refine ⟨incl_fwd PF hSW hp hN htM rfl _ _ CF IF hCF hIF,
    incl_fwd PF hSW hp hN (j := M - t) (by omega) hb2 _ _ CF IF hCF hIF,
    incl_bwd PF hSW hp hN (j := M - t) (by omega) (by omega) (b := t * p) (by omega) _ _ CF IF hCF
      hIF,
    incl_bwd PF hSW hp hN ht1 htM (b := Prof.span PF + 1 - (t * p + (w + 1))) (by omega) _ _ CF IF
      hCF hIF⟩

/-- **The slot structure of the words of a connected diagram with at most two varying residues.**
The slots are the row and column slots of its attachment case (`prop:two-slots`, `eq:ports`). -/
theorem slotWords_of_varies {B : Diagram} (hB : IsConnectedSkew B) {p M w : ℕ} (hp : 2 ≤ p)
    (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ R C : Finset ℕ, SlotWords (wordX B) (wordY B) p M w R C := by
  obtain ⟨-, χ, h1, h2, h3, h4, hDM, -, -, -, -, -, -, -, s, t, hph, hs, ht, hset, hports⟩ :=
    prop_two_slots hB hp hM hw hN hV
  have hpb : ∀ j, j ≤ M → j * p + w ≤ span B := fun j hj => by
    have : j * p ≤ M * p := Nat.mul_le_mul_right p hj
    omega
  have hrep : ∀ j, j ≤ M → ∀ r, r ≤ w →
      (r ∉ rowSlots χ.ω.case s t → wordX B (j * p + r) = wordX B r) ∧
      (r ∉ colSlots χ.ω.case s t → wordY B (j * p + r) = wordY B r) := by
    intro j hj r hr
    have hmod : (j * p + r) % p = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have key : ∀ ℓ : Label, (ℓ, r) ∉ portSlots χ.ω.case s t →
        word (wordX B) (wordY B) ℓ (j * p + r) = word (wordX B) (wordY B) ℓ r := by
      intro ℓ hℓ
      have hnv : ¬ Varies (span B) p (wordX B) (wordY B) ℓ r := fun hv => hℓ (by
        rw [← hset]; exact mem_variesSet.mpr ⟨by omega, hv⟩)
      exact not_varies_iff.mp hnv (j * p + r) r (by have := hpb j hj; omega) (by omega) hmod
        (Nat.mod_eq_of_lt (by omega))
    exact ⟨fun h => key .X (by rwa [← mem_rowSlots_iff]), fun h => key .Y (by
      rwa [← mem_colSlots_iff])⟩
  have h0 : PortEquations χ.ω.case (wordX B) (wordY B) p s t 0 0 1 := by
    have := hports 0 (by omega)
    simpa [wordX_zero, wordY_zero] using this
  have hMp : PortEquations χ.ω.case (wordX B) (wordY B) p s t M 1 0 := by
    have := hports M (by omega)
    have e1 := wordX_span h1.1
    have e2 := wordY_span h1.1
    rw [hDM] at e1 e2
    rwa [e1, e2] at this
  refine ⟨rowSlots χ.ω.case s t, colSlots χ.ω.case s t, ⟨fun j hj r hr h => (hrep j hj r hr).1 h,
    fun j hj r hr h => (hrep j hj r hr).2 h, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    cases hc : χ.ω.case <;> simp only [hc, PortEquations, rowSlots, Finset.mem_singleton,
      Finset.mem_insert, Finset.notMem_empty, or_false] at h0 hr <;> rcases hr with rfl | rfl <;>
      simp_all
  · intro r hr
    cases hc : χ.ω.case <;> simp only [hc, PortEquations, rowSlots, Finset.mem_singleton,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hMp hr <;> rcases hr with rfl | rfl <;>
      simp_all
  · intro r hr
    cases hc : χ.ω.case <;> simp only [hc, PortEquations, colSlots, Finset.mem_singleton,
      Finset.mem_insert, Finset.notMem_empty, or_false] at h0 hr <;> rcases hr with rfl | rfl <;>
      simp_all
  · intro r hr
    cases hc : χ.ω.case <;> simp only [hc, PortEquations, colSlots, Finset.mem_singleton,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hMp hr <;> rcases hr with rfl | rfl <;>
      simp_all

/-! ## Non-vacuity

The chart figure `domino ∘_ω E` (span `8`, pitch `3`, width `2`, outer length `2`) has the slot
structure. -/

example : ∃ R C : Finset ℕ, SlotWords (wordX (MarkedInner.compose domino chartFigureInner))
    (wordY (MarkedInner.compose domino chartFigureInner)) 3 2 2 R C := by
  have hB : IsConnectedSkew (MarkedInner.compose domino chartFigureInner) := by decide +kernel
  have hN : span (MarkedInner.compose domino chartFigureInner) = 2 * 3 + 2 := by decide +kernel
  have hV : (diagramVariesSet (MarkedInner.compose domino chartFigureInner) 3).card ≤ 2 := by
    decide +kernel
  exact slotWords_of_varies hB (by norm_num) le_rfl (by norm_num) hN hV

end SkewRestorationClock.Operators
