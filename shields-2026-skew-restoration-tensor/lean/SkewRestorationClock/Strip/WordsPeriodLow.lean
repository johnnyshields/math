/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPeriodLow.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsDefect
import SkewRestorationClock.Strip.WordsCapBits

/-!
# Band periodicity of the row strip: the columns of the first block

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The
private squares repeat on the strip with the same exterior gauges."

`rowStrip_entry_shift_low`: for `1 ≤ j < p`, `p ≤ i < N p` and `i ≠ p` (the row `p` carries the
multiple of `M_{1/u} T u = e_p`), `P(i, j + p) = P(i - p, j)` for the projection of the strip of a row
outer.  The first block carries the initial cap, so the selections are not closed under the shift at
the phase `t` of the `y`-port (the column `t` for HH, VH; the row `t + p` for VV, HV);
`shift_defect_col`, `shift_defect_row` show that the defect of the translation law is a multiple of
`T u`, and `strip_bits_cap` gives the position facts.  `rowStrip_periodic_low`: for `x ≥ 1` (hence
for every nongrid `x`), `P(x + p, y + p) = P(x, y)` for `1 ≤ y < p`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon
  SkewRestorationClock.Operators SkewRestorationClock.Domino SkewRestorationClock.Windows PowerSeries
  Matrix

variable {ω : MarkedInner} {s t p : ℕ}

theorem rowStrip_entry_shift_low (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {i j : ℕ} (hj1 : 1 ≤ j) (hjp : j < p)
    (hi1 : p ≤ i) (hi : i < N * p) (hip : i ≠ p) :
    Operators.ext (projOp (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R))
        jtSeries) i (j + p) =
      Operators.ext (projOp (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R))
        jtSeries) (i - p) j := by
  obtain ⟨hs, ht, hst⟩ := phases_le hω hph
  have hp0 : 0 < p := by omega
  have hw := width_lt_of_legal hω hp
  have hC := hω.isConnectedSkew_compose hR
  have hsp := strip_span hω hp hR
  rw [hspR] at hsp
  have hNpos : 0 < N := by rw [← hspR]; exact Words.span_pos hR
  have hN2 : 2 ≤ N := by
    by_contra h
    have : N * p ≤ 1 * p := Nat.mul_le_mul_right p (by omega)
    omega
  obtain ⟨hL, h0, hl⟩ := bdL_facts (ω.compose R)
  obtain ⟨B, hB⟩ : ∃ B, B + 1 = N * p := ⟨N * p - 1, by have := Nat.mul_pos hNpos hp0; omega⟩
  have hNp2 : 2 * p ≤ N * p := Nat.mul_le_mul_right p hN2
  have hwin : 0 + (B + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    rw [hsp]; nlinarith
  have c0 : IsCut (bdL (ω.compose R)) 0 := isCut_zero' _
  have cB : IsCut (bdL (ω.compose R)) (0 + (B + 1)) := by
    have := isCut_row_priv hω hp hf hR hspR hRrow (j := N - 1) (by omega)
    have e : 0 + (B + 1) = (N - 1 + 1) * p := by rw [Nat.sub_add_cancel hNpos]; omega
    rw [e]; exact this
  set C := Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2) with hCdef
  set I := Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2) with hIdef
  have hLB : IsPaddedInverse (mulMat B jtSeries) (Operators.blk (bdL (ω.compose R)) 0 0 (B + 1))
      (winSel 0 B hwin C) (winSel 0 B hwin I) := isPaddedInverse_blk hL hwin c0 cB
  have h0B : (0 : Fin (B + 1)) ∉ winSel 0 B hwin C := zero_notMem_winSel_zero hwin h0
  have hs' : IsStripSignal B (winSel 0 B hwin C) (winSel 0 B hwin I) jtSeries
      (unitU B (Operators.blk (bdL (ω.compose R)) 0 0 (B + 1)) jtSeries) := by
    have := isStripSignal_smul_unitU hLB h0B (a := (1 : LambdaField)) one_ne_zero
    simpa using this
  have hU : ∀ n ≤ B, coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R))
      jtSeries) = coeff n (unitU B (Operators.blk (bdL (ω.compose R)) 0 0 (B + 1)) jtSeries) :=
    unitU_gauge_prefix hL hLB h0 h0B (by omega)
      (fun c hc => (mem_posSet_winSel_zero hwin C hc).symm)
      (fun c hc => (mem_posSet_winSel_zero hwin I hc).symm)
  have hU0 : constantCoeff (unitU (Prof.span (cellProfile (ω.compose R)).2)
      (bdL (ω.compose R)) jtSeries) ≠ 0 := by
    rw [unitU_const hL h0]; exact one_ne_zero
  have hblk := blk_projOpOf_local (bdL (ω.compose R)) jtSeries _ hwin c0 cB _ hU hU0
  have hE : ∀ i k (hi : i < B + 1) (hk : k < B + 1),
      Operators.ext (projOp (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R))
        jtSeries) i k = projOpOf (Operators.blk (bdL (ω.compose R)) 0 0 (B + 1)) jtSeries
        (unitU B (Operators.blk (bdL (ω.compose R)) 0 0 (B + 1)) jtSeries) ⟨i, hi⟩ ⟨k, hk⟩ := by
    intro i k hi hk
    have := congrFun (congrFun hblk ⟨i, hi⟩) ⟨k, hk⟩
    rw [← this]
    simp only [Operators.blk, Matrix.of_apply, zero_add]
    rfl
  have hCmem : ∀ x : Fin (B + 1), x ∈ winSel 0 B hwin C ↔
      wordY (ω.compose R) (x : ℕ) = 1 ∧ (x : ℕ) ≠ 0 := by
    intro x
    rw [hCdef, mem_winSel_cols _ hwin x, ← wordY_cellProfile hC]
    simp
  have hImem : ∀ x : Fin (B + 1), x ∈ winSel 0 B hwin I ↔
      wordX (ω.compose R) (x : ℕ) = 1 ∧ (x : ℕ) ≠ Prof.span (cellProfile (ω.compose R)).2 := by
    intro x
    rw [hIdef, mem_winSel_rows _ hwin x, ← wordX_cellProfile hC]
    simp
  -- bits across the shift
  have hbY : ∀ c : ℕ, c + p ≤ B → (wordY (ω.compose R) (c + p) = 1 ↔ wordY (ω.compose R) c = 1) ∨
      ((ω.case = AttachCase.a ∨ ω.case = AttachCase.d) ∧ c = t) := by
    intro c hc
    by_cases hcp : p ≤ c
    · exact Or.inl (strip_bits_shift hω hp hf hph hR hspR hRrow hcp (by omega)).2
    · exact (strip_bits_cap hω hp hf hph hR hspR hRrow hN2 (by omega)).2
  have hbX : ∀ c : ℕ, c + p ≤ B → (wordX (ω.compose R) (c + p) = 1 ↔ wordX (ω.compose R) c = 1) ∨
      (¬ (ω.case = AttachCase.a ∨ ω.case = AttachCase.d) ∧ c = t) := by
    intro c hc
    by_cases hcp : p ≤ c
    · exact Or.inl (strip_bits_shift hω hp hf hph hR hspR hRrow hcp (by omega)).1
    · exact (strip_bits_cap hω hp hf hph hR hspR hRrow hN2 (by omega)).1
  have hpB : p ≤ B := by omega
  have ht' : t < B + 1 := by omega
  let t0 : Fin (B + 1) := ⟨t, ht'⟩
  have hspan : B < Prof.span (cellProfile (ω.compose R)).2 := by omega
  -- position facts, as statements on membership
  have hY0 : wordY (ω.compose R) 0 = 1 := wordY_zero _
  have hX0 : wordX (ω.compose R) 0 = 0 := wordX_zero _
  have hCcl : ∀ (c k : Fin (B + 1)), c ∈ winSel 0 B hwin C → (k : ℕ) = c + p →
      (c : ℕ) ≠ t ∨ ¬ (ω.case = AttachCase.a ∨ ω.case = AttachCase.d) → k ∈ winSel 0 B hwin C := by
    intro c k hc hk hne
    obtain ⟨h1, h2⟩ := (hCmem c).1 hc
    refine (hCmem k).2 ⟨?_, by omega⟩
    rcases hbY (c : ℕ) (by omega) with h | h
    · rw [hk]; exact h.2 h1
    · rcases hne with hne | hne
      · exact absurd h.2 hne
      · exact absurd h.1 hne
  have hIcl : ∀ (k k' : Fin (B + 1)), k ∈ winSel 0 B hwin I → (k' : ℕ) + p = k →
      ((k' : ℕ) ≠ t ∨ (ω.case = AttachCase.a ∨ ω.case = AttachCase.d)) → k' ∈ winSel 0 B hwin I := by
    intro k k' hk hk' hne
    obtain ⟨h1, h2⟩ := (hImem k).1 hk
    refine (hImem k').2 ⟨?_, by omega⟩
    have hkk : (k : ℕ) = (k' : ℕ) + p := hk'.symm
    rw [hkk] at h1
    rcases hbX (k' : ℕ) (by omega) with h | h
    · exact h.mp h1
    · rcases hne with hne | hne
      · exact absurd h.2 hne
      · exact absurd hne h.1
  have hpC : ∀ k : Fin (B + 1), (k : ℕ) = p → t ≠ 0 ∨ ¬ (ω.case = AttachCase.a ∨ ω.case = AttachCase.d)
      → k ∈ winSel 0 B hwin C := by
    intro k hk hne
    refine (hCmem k).2 ⟨?_, by omega⟩
    rcases hbY 0 (by omega) with h | h
    · rw [hk]; have := h.2; simpa [hY0] using this
    · rcases hne with hne | hne
      · exact absurd h.2.symm hne
      · exact absurd h.1 hne
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hpB : p ≤ B := by omega
  -- the defect law
  have hdef : ∀ w : Fin (B + 1) → LambdaField, w 0 = 0 → ∃ κ : LambdaField,
      Operators.blk (bdL (ω.compose R)) 0 0 (B + 1) *ᵥ (mulMat B ((X : LambdaField⟦X⟧) ^ p) *ᵥ w) =
        mulMat B ((X : LambdaField⟦X⟧) ^ p) *ᵥ
            (Operators.blk (bdL (ω.compose R)) 0 0 (B + 1) *ᵥ w) +
          κ • (mulMat B ((X : LambdaField⟦X⟧) ^ p) *ᵥ coeffVec B
            (unitU B (Operators.blk (bdL (ω.compose R)) 0 0 (B + 1)) jtSeries)) := by
    by_cases hY : ω.case = AttachCase.a ∨ ω.case = AttachCase.d
    · refine fun w hw0 => shift_defect_col hLB hs' p hp0 hpB t0 ?_ ?_ ?_ ?_ w hw0
      · exact fun k hk k' hk' _ => hIcl k k' hk hk' (Or.inr hY)
      · intro c hc k hk
        by_cases hct : (c : ℕ) = t
        · exact Or.inr (Fin.ext hct)
        · exact Or.inl (hCcl c k hc hk (Or.inl hct))
      · intro k hk
        by_cases ht0 : t = 0
        · exact Or.inr ht0
        · exact Or.inl (hpC k hk (Or.inl ht0))
      · intro k hk hkI
        obtain ⟨h1, -⟩ := (hImem k).1 hkI
        rcases hbX 0 (by omega) with h | h
        · have := h.mp (by rw [zero_add, ← hk]; exact h1)
          rw [hX0] at this; exact absurd this (by norm_num)
        · exact absurd hY h.1
    · refine fun w hw0 => shift_defect_row hLB hs' hH0 p hp0 hpB t0 ?_ ?_ ?_ ?_ w hw0
      · intro k hk k' hk' _
        by_cases hkt : (k' : ℕ) = t
        · exact Or.inr (Fin.ext hkt)
        · exact Or.inl (hIcl k k' hk hk' (Or.inl hkt))
      · exact fun c hc k hk => hCcl c k hc hk (Or.inr hY)
      · exact fun k hk => Or.inl (hpC k hk (Or.inr hY))
      · intro k hk hkI
        by_contra ht0
        obtain ⟨h1, -⟩ := (hImem k).1 hkI
        rcases hbX 0 (by omega) with h | h
        · have := h.mp (by rw [zero_add, ← hk]; exact h1)
          rw [hX0] at this; exact absurd this (by norm_num)
        · exact ht0 h.2.symm
  have key := projOpOf_entry_shift_of_defect hs' p hdef ⟨j, by omega⟩ ⟨j + p, by omega⟩ hj1 rfl
    ⟨i, by omega⟩ hip
  rw [hE i (j + p) (by omega) (by omega), key]
  simp only [Fin.val_mk, hi1, if_true]
  exact (hE (i - p) j (by omega) (by omega)).symm

/-- **Band periodicity of the row strip, columns of the first block.**  For every row `x ≥ 1` (all
nongrid rows, and the grid rows `x ≥ p`) with `x + p < N p`, `P(x + p, y + p) = P(x, y)` for
`1 ≤ y < p`. -/
theorem rowStrip_periodic_low (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {x y : ℕ} (hx1 : 1 ≤ x) (hx : x + p < N * p)
    (hy1 : 1 ≤ y) (hyp : y < p) :
    entryP (ω.compose R) (x + p) (y + p) = entryP (ω.compose R) x y := by
  have := rowStrip_entry_shift_low hω hp hf hph hR hspR hRrow (i := x + p) (j := y) hy1 hyp
    (by omega) hx (by omega)
  rw [Nat.add_sub_cancel] at this
  exact this

/-- **Band periodicity of the row strip for all columns `y ≥ 1`**, rows `1 ≤ x`, `x + p < N p`. -/
theorem rowStrip_periodic_ge_one (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) :
    ∀ x y, 1 ≤ x → x + p < N * p → 1 ≤ y →
      entryP (ω.compose R) (x + p) (y + p) = entryP (ω.compose R) x y := by
  intro x y hx1 hx hy1
  by_cases hyp : y < p
  · exact rowStrip_periodic_low hω hp hf hph hR hspR hRrow hx1 hx hy1 hyp
  · exact rowStrip_periodic hω hp hf hph hR hspR hRrow x y hx (by omega)

/-- The hypotheses are satisfiable: the case-(a) mark of the chart figure (pitch `3`, width `2`) and
the row `(5)`. -/
example : ∃ s t : ℕ, chartFigureInner.IsLegal ∧ chartFigureInner.HasPhases s t ∧
    ∀ x y, 1 ≤ x → x + 3 < 5 * 3 → 1 ≤ y →
      entryP (chartFigureInner.compose (skewOf [5] [])) (x + 3) (y + 3) =
        entryP (chartFigureInner.compose (skewOf [5] [])) x y := by
  have hleg : chartFigureInner.IsLegal := by decide +kernel
  obtain ⟨s, t, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hleg
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hleg hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  exact ⟨s', t', hleg, hph, rowStrip_periodic_ge_one hleg (by decide +kernel) (by norm_num) hph
    (by decide +kernel) (by decide +kernel : span (skewOf [5] []) = 5) (by decide +kernel)⟩

end SkewRestorationClock.Strip
