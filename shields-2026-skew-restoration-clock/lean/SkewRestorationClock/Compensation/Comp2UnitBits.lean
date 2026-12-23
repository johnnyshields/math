/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2ThinWidthOne
import SkewRestorationClock.Grid.PrivateBitsChain
import SkewRestorationClock.Compensation.Comp2ThinCutsGiven
import SkewRestorationClock.Domino.SourceCornerLocal
import SkewRestorationClock.Windows.BordersWinThinUniversal

/-!
# The unit entries of the window blocks as flags and as words

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`, `lem:unique-end`, absent or a single unit signature) and «Composition from the
closed boundary words» (`eq:ports`).

* `blk_unit_entry`: the entry `(0, 0)` of the window block of a padded inverse is the indicator of
  the row flag `0` of the window: `(M L)_{00} = M_{00} L_{00}`, and `(M L)_{jj}` is the indicator of
  the row flags (`eq:flags`).
* `unitAgree_iff_flags`: `UnitAgree L s w` is `0 ∈ I_s ↔ 0 ∈ (C.map rev)_s`, the row flag `0` of the
  window of `L` and of the window of its turn.
* `unitAgree_iff_words`: for a profile `PF`, `UnitAgree (properPaddedInverse PF) s w` is
  `X_s = 1 ↔ Y_{span - s} = 1` for the closed words of `PF` (a window with cuts at both ends of the
  board and of its turn, `1 ≤ s`, `s + w < span`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Cell PowerSeries

section Board

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}

/-- **The entry `(0, 0)` of a window block is the indicator of the row flag `0`.** -/
theorem blk_unit_entry (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {s w : ℕ}
    (hw : s + (w + 1) ≤ m + 1) (c1 : IsCut L s) (c2 : IsCut L (s + (w + 1))) :
    Operators.blk L s s (w + 1) 0 0 = if (0 : Fin (w + 1)) ∈ winSel s w hw I then 1 else 0 := by
  have hb := isPaddedInverse_blk hL hw c1 c2
  have hfl := hb.flags_right 0
  have hmul : (mulMat w jtSeries * Operators.blk L s s (w + 1)) 0 0 =
      Operators.blk L s s (w + 1) 0 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
    · simp [mulMat_apply, constantCoeff_jtSeries, coeff_zero_eq_constantCoeff_apply]
    · intro k _ hk
      have : ¬ ((k : ℕ) ≤ 0) := fun h => hk (Fin.ext (by simpa using Nat.le_zero.mp h))
      simp [mulMat_apply, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  change (mulMat w jtSeries * Operators.blk L s s (w + 1)) 0 0 = _ at hfl
  rw [hmul] at hfl
  exact hfl

/-- **`UnitAgree` as the row flag `0` of the window and of the window of the turn.** -/
theorem unitAgree_iff_flags (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {s w : ℕ}
    (hw : s + (w + 1) ≤ m + 1) (c1 : IsCut L s) (c2 : IsCut L (s + (w + 1)))
    (k1 : IsCut (antiT L) s) (k2 : IsCut (antiT L) (s + (w + 1))) :
    UnitAgree L s w ↔ ((0 : Fin (w + 1)) ∈ winSel s w hw I ↔
      (0 : Fin (w + 1)) ∈ winSel s w hw (C.map Fin.revPerm.toEmbedding)) := by
  have hL' := Windows.isPaddedInverse_antiT (H := jtSeries) hL
  unfold UnitAgree
  rw [blk_unit_entry hL hw c1 c2, blk_unit_entry hL' hw k1 k2]
  by_cases h1 : (0 : Fin (w + 1)) ∈ winSel s w hw I <;>
    by_cases h2 : (0 : Fin (w + 1)) ∈ winSel s w hw (C.map Fin.revPerm.toEmbedding) <;>
    simp [h1, h2]

end Board

section Words

variable {n : ℕ}

theorem row_flag_zero_iff_word (P : Profile n) {s w : ℕ} (hw : s + (w + 1) ≤ Prof.span P + 1)
    (hs : s ≠ Prof.span P) :
    (0 : Fin (w + 1)) ∈ winSel s w hw (Finset.univ.image (Prof.properRow P)) ↔
      wordX P.cells s = 1 := by
  have := word_iff_mem_properRow P hw 0 (by simpa using hs)
  unfold winSel
  simpa using this

theorem col_flag_rev_zero_iff_word (P : Profile n) {s w : ℕ} (hw : s + (w + 1) ≤ Prof.span P + 1)
    (hs0 : s ≠ Prof.span P) :
    (0 : Fin (w + 1)) ∈ winSel s w hw
        ((Finset.univ.image (Prof.properCol P)).map Fin.revPerm.toEmbedding) ↔
      wordY P.cells (Prof.span P - s) = 1 := by
  have hws : Prof.span P - s + (0 + 1) ≤ Prof.span P + 1 := by omega
  have hne : Prof.span P - s + ((0 : Fin (0 + 1)) : ℕ) ≠ 0 := by
    have : s ≤ Prof.span P := by omega
    simp only [Fin.val_zero]; omega
  have key := word_iff_mem_properCol P hws 0 hne
  unfold winSel
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.mem_map_equiv]
  have e : (Fin.revPerm : Equiv.Perm (Fin (Prof.span P + 1))).symm (winEmb s w hw 0) =
      winEmb (Prof.span P - s) 0 hws 0 := by
    apply Fin.ext
    simp [winEmb, Fin.revPerm, Fin.rev]
  rw [e, key]
  simp

/-- **`UnitAgree` for a profile as an equation of closed words.** -/
theorem unitAgree_iff_words (P : Profile n) {s w : ℕ} (hw : s + (w + 1) ≤ Prof.span P + 1)
    (hs : s ≠ Prof.span P)
    (c1 : IsCut (Prof.properPaddedInverse P) s)
    (c2 : IsCut (Prof.properPaddedInverse P) (s + (w + 1)))
    (k1 : IsCut (antiT (Prof.properPaddedInverse P)) s)
    (k2 : IsCut (antiT (Prof.properPaddedInverse P)) (s + (w + 1))) :
    UnitAgree (Prof.properPaddedInverse P) s w ↔
      (wordX P.cells s = 1 ↔ wordY P.cells (Prof.span P - s) = 1) := by
  rw [unitAgree_iff_flags (Prof.isPaddedInverse_properPaddedInverse P) hw c1 c2 k1 k2,
    row_flag_zero_iff_word P hw hs, col_flag_rev_zero_iff_word P hw hs]

end Words

section Chart

open SkewRestorationClock.Strip

/-- **At a thin head the two outer bits agree.** -/
theorem thin_bits_eq {D : Diagram} {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span D) (hth : ThinAt D j) :
    wordX D j = wordY D j ∧ wordX D (span D - j) = wordY D (span D - j) := by
  obtain ⟨a, b, c, d⟩ := hth
  refine ⟨?_, ?_⟩
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    unfold heightB at a b
    rw [Nat.add_sub_cancel] at a
    rw [wordHeight_succ] at b
    omega
  · obtain ⟨k, hk⟩ : ∃ k, span D - j = k + 1 := ⟨span D - j - 1, by omega⟩
    have h2 : heightB D k = 1 := by
      have : span D - j - 1 = k := by omega
      rw [this] at d; exact d
    have h1 : heightB D (k + 1) = 1 := by rw [← hk]; exact c
    rw [hk]
    unfold heightB at h1 h2
    rw [wordHeight_succ] at h1
    omega

/-- **`UnitAgree` at a thin window of a chart source in terms of the outer bits and the pattern.**
With `(R, C)` the lists of the block `0` of the composite (the mark's own lists) and `(s, t)` the
phases, `UnitAgree` at the window `j p` is `0 ∈ rows(slotHead (x_j, y_j)) ↔ w ∈ cols(slotHead
(x_{M - j}, y_{M - j}))` (`eq:ports`, `eq:cap-table`). -/
theorem unitAgree_iff_bits {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1)) (u : ℤ × ℤ)
    (hFeq : F = translate u PF.cells) {M' : ℕ} (hM' : span χ.D = M' + 1) {j : ℕ}
    (hj1 : 1 ≤ j) (hjM : j < M' + 1) (hth : ThinAt χ.D j) :
    ∃ s0 t0 : ℕ, χ.ω.HasPhases (s0 : ℤ) (t0 : ℤ) ∧
      (UnitAgree (Prof.properPaddedInverse PF) (j * p) χ.ω.width ↔
        ((0 ∈ (slotHead χ.ω.case s0 t0
            (headLists (wordX (χ.ω.compose χ.D)) (wordY (χ.ω.compose χ.D)) p χ.ω.width 0).1
            (headLists (wordX (χ.ω.compose χ.D)) (wordY (χ.ω.compose χ.D)) p χ.ω.width 0).2
            (wordX χ.D j) (wordY χ.D j)).1) ↔
          (χ.ω.width ∈ (slotHead χ.ω.case s0 t0
            (headLists (wordX (χ.ω.compose χ.D)) (wordY (χ.ω.compose χ.D)) p χ.ω.width 0).1
            (headLists (wordX (χ.ω.compose χ.D)) (wordY (χ.ω.compose χ.D)) p χ.ω.width 0).2
            (wordX χ.D (M' + 1 - j)) (wordY χ.D (M' + 1 - j))).2))) := by
  classical
  have hχ' := hχ
  obtain ⟨⟨hDc, -, -, hω⟩, hpχ⟩ := hχ'
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hpp : χ.ω.period = (p : ℤ) := hpχ
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s1, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t1, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  refine ⟨s1, t1, hph, ?_⟩
  have hS : cellSchur PF.cells = cellSchur F := by rw [hFeq, cellSchur_translate]
  obtain ⟨hm, -, hcuts⟩ := Grid.thin_cuts_of_profile hχ hF PF.isConnectedSkew_cells hS PF 0
    (translate_zero).symm hM' hj1 hjM hth PF u hFeq
  obtain ⟨hspan, -⟩ := Grid.thin_heights hχ hF PF u hFeq hM' hj1 hjM hth
  have hmul : j * p ≤ M' * p := Nat.mul_le_mul_right p (by omega)
  have hp0 : 0 < p := by omega
  have hsM : j * p ≠ Prof.span PF := by
    have : (M' + 1) * p = M' * p + p := by ring
    omega
  have hws : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    have : (M' + 1) * p = M' * p + p := by ring
    omega
  have c1 := hcuts (j * p) (Or.inl rfl)
  have c2 := hcuts (j * p + (χ.ω.width + 1)) (Or.inr (Or.inl rfl))
  rw [unitAgree_iff_words PF hws hsM c1.2.2.1 c2.2.2.1 c1.2.2.2 c2.2.2.2]
  -- the words of `PF` are those of the composite
  have hparC : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hDc
  obtain ⟨t, ht⟩ := hF
  have hspF : span F = Prof.span PF := span_cells_of_translate ⟨u, hFeq⟩
  have hspPar : span (χ.ω.compose χ.D) = Prof.span PF := by
    have : span F = span (χ.ω.compose χ.D) := by
      rw [ht]; exact SkewGluing.span_translate (D := χ.ω.compose χ.D) t
    omega
  have hwords : ∀ k, k ≤ Prof.span PF →
      wordX PF.cells k = wordX (χ.ω.compose χ.D) k ∧
        wordY PF.cells k = wordY (χ.ω.compose χ.D) k := by
    intro k hk
    obtain ⟨a, b⟩ := word_cells_of_translate (PF := PF) (B := F) ⟨u, hFeq⟩ hk
    rw [ht] at a b
    exact ⟨a.trans (wordX_translate hparC t (by omega)),
      b.trans (wordY_translate hparC t (by omega))⟩
  have hjD : j ≤ span χ.D := by omega
  have hj'D : M' + 1 - j ≤ span χ.D := by omega
  have hrow : (0 ∈ (slotHead χ.ω.case s1 t1
        (headLists (wordX (χ.ω.compose χ.D)) (wordY (χ.ω.compose χ.D)) p χ.ω.width 0).1
        (headLists (wordX (χ.ω.compose χ.D)) (wordY (χ.ω.compose χ.D)) p χ.ω.width 0).2
        (wordX χ.D j) (wordY χ.D j)).1) ↔ wordX (χ.ω.compose χ.D) (j * p) = 1 := by
    rw [← compose_head_eq hω hpp hp hph hDc hjD]
    simp [headLists]
  have hcol : (χ.ω.width ∈ (slotHead χ.ω.case s1 t1
        (headLists (wordX (χ.ω.compose χ.D)) (wordY (χ.ω.compose χ.D)) p χ.ω.width 0).1
        (headLists (wordX (χ.ω.compose χ.D)) (wordY (χ.ω.compose χ.D)) p χ.ω.width 0).2
        (wordX χ.D (M' + 1 - j)) (wordY χ.D (M' + 1 - j))).2) ↔
      wordY (χ.ω.compose χ.D) ((M' + 1 - j) * p + χ.ω.width) = 1 := by
    rw [← compose_head_eq hω hpp hp hph hDc hj'D]
    simp [headLists]
  have hspj : Prof.span PF - j * p = (M' + 1 - j) * p + χ.ω.width := by
    rw [hspan, Nat.sub_mul]
    have : j * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
    omega
  have e1 : wordX PF.cells (j * p) = wordX (χ.ω.compose χ.D) (j * p) :=
    (hwords _ (by omega)).1
  have e2 : wordY PF.cells (Prof.span PF - j * p) =
      wordY (χ.ω.compose χ.D) ((M' + 1 - j) * p + χ.ω.width) := by
    have := (hwords (Prof.span PF - j * p) (by omega)).2
    rw [hspj] at this ⊢
    exact this
  rw [e1, e2, hrow, hcol]

/-- **The bit condition at a thin head of a width-one chart**: the unit entries of the two readings
of the source agree at the window `j p`. -/
def UnitBitCond (χ : Chart) (p s t M' j : ℕ) : Prop :=
  (0 ∈ (slotHead χ.ω.case s t
      (headLists (wordX (χ.ω.compose χ.D)) (wordY (χ.ω.compose χ.D)) p χ.ω.width 0).1
      (headLists (wordX (χ.ω.compose χ.D)) (wordY (χ.ω.compose χ.D)) p χ.ω.width 0).2
      (wordX χ.D j) (wordY χ.D j)).1) ↔
    (χ.ω.width ∈ (slotHead χ.ω.case s t
      (headLists (wordX (χ.ω.compose χ.D)) (wordY (χ.ω.compose χ.D)) p χ.ω.width 0).1
      (headLists (wordX (χ.ω.compose χ.D)) (wordY (χ.ω.compose χ.D)) p χ.ω.width 0).2
      (wordX χ.D (M' + 1 - j)) (wordY χ.D (M' + 1 - j))).2)

/-- **`ThinBranchBAt` for a chart of width one from a condition on the outer bits and the pattern.**
If at every thin head `j` of the outer `UnitBitCond` holds (for every pair of phases of the mark),
then `ThinBranchBAt F χ p`; the corners, the unit entries and the mate are not otherwise
involved. -/
theorem thinBranchBAt_w1_of_bits {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hw : χ.ω.width = 1)
    (hbits : ∀ s t : ℕ, χ.ω.HasPhases (s : ℤ) (t : ℤ) → ∀ M' : ℕ, span χ.D = M' + 1 →
      ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j → UnitBitCond χ p s t M' j) :
    ThinBranchBAt F χ p := by
  refine thinBranchBAt_of_unitAgree hχ hF hw ?_
  intro n PF u hFeq M' hM' j hj1 hjM hth
  have hthin' : ThinAt χ.D (M' + 1 - j) := by
    have := Windows.thinAt_symm (D := χ.D) (by omega) hth
    rwa [show span χ.D - j = M' + 1 - j by omega] at this
  refine ⟨?_, ?_⟩
  · obtain ⟨s, t, hph, h⟩ := unitAgree_iff_bits hχ hF PF u hFeq hM' hj1 hjM hth
    exact h.mpr (hbits s t hph M' hM' j hj1 hjM hth)
  · obtain ⟨s, t, hph, h⟩ := unitAgree_iff_bits hχ hF PF u hFeq hM' (j := M' + 1 - j)
      (by omega) (by omega) hthin'
    refine h.mpr ?_
    exact hbits s t hph M' hM' (M' + 1 - j) (by omega) (by omega) hthin'

/-- **At width one the phases of a mark are `(1, 0)`.** -/
theorem hasPhases_width_one {ω : MarkedInner} (hw : ω.width = 1) {s t : ℤ}
    (h : ω.HasPhases s t) : s = 1 ∧ t = 0 := by
  rcases h with ⟨hW, -, -⟩ | ⟨-, hP⟩
  · have : ω.width = 0 := by simp [MarkedInner.width, span, contents, hW]
    omega
  · obtain ⟨h1, h2, h3, h4, -, -⟩ := hP
    have hz : ω.widthZ = 1 := by
      show ((ω.width : ℕ) : ℤ) = 1
      rw [hw]; rfl
    rw [hz] at h2 h4
    omega

/-- **`ThinBranchBAt` for a chart of width one from the bit condition at the phases `(1, 0)`.** -/
theorem thinBranchBAt_w1_of_bits_one {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hw : χ.ω.width = 1)
    (hbits : ∀ M' : ℕ, span χ.D = M' + 1 →
      ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j → UnitBitCond χ p 1 0 M' j) :
    ThinBranchBAt F χ p := by
  refine thinBranchBAt_w1_of_bits hχ hF hw ?_
  intro s t hph M' hM' j hj1 hjM hth
  obtain ⟨hs, ht⟩ := hasPhases_width_one hw hph
  have hs' : s = 1 := by exact_mod_cast hs
  have ht' : t = 0 := by exact_mod_cast ht
  subst hs' ht'
  exact hbits M' hM' j hj1 hjM hth

end Chart

end SkewRestorationClock.Compensation
