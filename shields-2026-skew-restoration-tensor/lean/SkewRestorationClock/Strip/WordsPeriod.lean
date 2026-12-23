/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPeriod.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsShift
import SkewRestorationClock.Strip.WordsWindows
import SkewRestorationClock.Domino.StripData

/-!
# Band periodicity of the row strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "The
private squares repeat on the strip with the same exterior gauges through the band length minus
one."

Words.  `strip_bits_shift`: at the positions `k` with `p ≤ k` and `k + p < N p` of the strip
`R ∘_ω E` the bits `X = 1`, `Y = 1` at `k` and at `k + p` agree (all blocks `1, …, N - 1` read the
neutral bits `(0, 0)`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon
  SkewRestorationClock.Operators SkewRestorationClock.Domino SkewRestorationClock.Windows PowerSeries

variable {ω : MarkedInner} {s t p : ℕ}

theorem slot_phase_le (cs : AttachCase) {w : ℕ} (hs : s ≤ w) (ht : t ≤ w)
    {a : Label × ℕ} (ha : a ∈ portSlots cs s t) : a.2 ≤ w := by
  cases cs <;> simp only [portSlots, Finset.mem_insert, Finset.mem_singleton] at ha <;>
    rcases ha with rfl | rfl <;> simpa

/-- **The bits of the strip repeat with the period `p` from the block `1` to the block `N - 1`.** -/
theorem strip_bits_shift (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {k : ℕ} (hk1 : p ≤ k) (hk2 : k + p < N * p) :
    (wordX (ω.compose R) (k + p) = 1 ↔ wordX (ω.compose R) k = 1) ∧
      (wordY (ω.compose R) (k + p) = 1 ↔ wordY (ω.compose R) k = 1) := by
  obtain ⟨hs, ht, -⟩ := phases_le hω hph
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hsp := span_compose_nat hω hp hR
  rw [hspR] at hsp
  have hC := hω.isConnectedSkew_compose hR
  set j := k / p with hj
  set r := k % p with hr
  have hkjr : k = j * p + r := by
    have := Nat.div_add_mod k p
    rw [hj, hr]; linarith
  have hrp : r < p := Nat.mod_lt _ hp0
  have hj1 : 1 ≤ j := by
    rw [hj]; exact (Nat.le_div_iff_mul_le hp0).2 (by omega)
  have hjN : j + 1 < N := by
    by_contra h
    have : N * p ≤ (j + 1) * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul] at this
    omega
  have hkp : k + p = (j + 1) * p + r := by rw [hkjr]; ring
  by_cases hrw : r ≤ ω.width
  · obtain ⟨Rb, Cb, -, -, hneut⟩ := strip_heads hω hp hf hph hR hspR hRrow
    have e := (hneut j hj1 (by omega)).trans (hneut (j + 1) (by omega) hjN).symm
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [headLists] at e1 e2
    constructor
    · have := Finset.ext_iff.1 e1 r
      simp only [Finset.mem_filter, Finset.mem_range] at this
      rw [hkp, hkjr]
      constructor
      · intro h; exact (this.2 ⟨by omega, h⟩).2
      · intro h; exact (this.1 ⟨by omega, h⟩).2
    · have := Finset.ext_iff.1 e2 r
      simp only [Finset.mem_filter, Finset.mem_range] at this
      rw [hkp, hkjr]
      constructor
      · intro h; exact (this.2 ⟨by omega, h⟩).2
      · intro h; exact (this.1 ⟨by omega, h⟩).2
  · have hmod : (k + p) % p = k % p := by rw [Nat.add_mod_right]
    have hle1 : k ≤ span (ω.compose R) := by rw [hsp]; nlinarith
    have hle2 : k + p ≤ span (ω.compose R) := by rw [hsp]; omega
    have key : ∀ ℓ, support (wordX (ω.compose R)) (wordY (ω.compose R)) ℓ (k + p) =
        support (wordX (ω.compose R)) (wordY (ω.compose R)) ℓ k := by
      intro ℓ
      refine support_compose_class hω hp hf hph hR hle2 hle1 hmod ℓ ?_
      intro hmem
      have := slot_phase_le ω.case hs ht hmem
      simp only at this
      omega
    constructor
    · have := key Label.X
      simp only [support] at this
      constructor <;> intro h <;> omega
    · have := key Label.Y
      simp only [support] at this
      rw [this]

/-- **Translation law of the row strip.**  For `p ≤ j`, `p ≤ i` and `j + p < N p`, `i < N p`:
`P(i, j + p) = P(i - p, j)` for `P = projOp (bdL (ω ∘ R))`.  The board is truncated at the cut `N p`
(`P` on the first `N p` indices is the projection of the principal block, with the gauge of that
block), whose selections are closed under the shift above the cut `p` (`strip_bits_shift`). -/
theorem rowStrip_entry_shift (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {i j : ℕ} (hi1 : p ≤ i) (hj1 : p ≤ j)
    (hi : i < N * p) (hjp : j + p < N * p) :
    Operators.ext (projOp (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R))
        jtSeries) i (j + p) =
      Operators.ext (projOp (Prof.span (cellProfile (ω.compose R)).2) (bdL (ω.compose R))
        jtSeries) (i - p) j := by
  have hp0 : 0 < p := by omega
  have hw := width_lt_of_legal hω hp
  have hC := hω.isConnectedSkew_compose hR
  have hsp := strip_span hω hp hR
  rw [hspR] at hsp
  have hNpos : 0 < N := by rw [← hspR]; exact Words.span_pos hR
  obtain ⟨hL, h0, hl⟩ := bdL_facts (ω.compose R)
  obtain ⟨B, hB⟩ : ∃ B, B + 1 = N * p := ⟨N * p - 1, by have := Nat.mul_pos hNpos hp0; omega⟩
  have hwin : 0 + (B + 1) ≤ Prof.span (cellProfile (ω.compose R)).2 + 1 := by
    rw [hsp]; nlinarith
  have c0 : IsCut (bdL (ω.compose R)) 0 := isCut_zero' _
  have cB : IsCut (bdL (ω.compose R)) (0 + (B + 1)) := by
    have := isCut_row_priv hω hp hf hR hspR hRrow (j := N - 1) (by omega)
    have e : 0 + (B + 1) = (N - 1 + 1) * p := by rw [Nat.sub_add_cancel hNpos]; omega
    rw [e]; exact this
  have cp : IsCut (bdL (ω.compose R)) p := by
    have := isCut_row_priv hω hp hf hR hspR hRrow (j := 0) hNpos
    simpa using this
  set C := Finset.univ.image (Prof.properCol (cellProfile (ω.compose R)).2) with hCdef
  set I := Finset.univ.image (Prof.properRow (cellProfile (ω.compose R)).2) with hIdef
  have hLB : IsPaddedInverse (mulMat B jtSeries) (Operators.blk (bdL (ω.compose R)) 0 0 (B + 1))
      (winSel 0 B hwin C) (winSel 0 B hwin I) := isPaddedInverse_blk hL hwin c0 cB
  have h0B : (0 : Fin (B + 1)) ∉ winSel 0 B hwin C := zero_notMem_winSel_zero hwin h0
  have hs : IsStripSignal B (winSel 0 B hwin C) (winSel 0 B hwin I) jtSeries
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
  -- the cut of the block
  have cpB : IsCut (Operators.blk (bdL (ω.compose R)) 0 0 (B + 1)) p := by
    intro k l hk hl
    by_cases hlB : l < B + 1
    · have hkB : k < B + 1 := by omega
      have e1 : Operators.ext (Operators.blk (bdL (ω.compose R)) 0 0 (B + 1)) k l =
          Operators.ext (bdL (ω.compose R)) k l := by
        rw [Operators.ext_fin (Operators.blk _ 0 0 _) ⟨k, hkB⟩ ⟨l, hlB⟩]
        simp only [Operators.blk, Matrix.of_apply, zero_add]
      rw [e1]; exact cp k l hk hl
    · exact Operators.ext_of_ge_right _ (by omega) k
  -- closure of the selections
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
  have hCs : ∀ c ∈ winSel 0 B hwin C, p ≤ (c : ℕ) → ∀ k : Fin (B + 1), (k : ℕ) = c + p →
      k ∈ winSel 0 B hwin C := by
    intro c hc hpc k hk
    obtain ⟨h1, h2⟩ := (hCmem c).1 hc
    have := (strip_bits_shift hω hp hf hph hR hspR hRrow hpc (by omega : (c : ℕ) + p < N * p)).2
    refine (hCmem k).2 ⟨?_, by omega⟩
    rw [hk]; exact this.2 h1
  have hIs : ∀ k ∈ winSel 0 B hwin I, p + p ≤ (k : ℕ) → ∀ k' : Fin (B + 1), (k' : ℕ) + p = k →
      k' ∈ winSel 0 B hwin I := by
    intro k hk hpk k' hk'
    obtain ⟨h1, h2⟩ := (hImem k).1 hk
    have := (strip_bits_shift hω hp hf hph hR hspR hRrow (k := (k' : ℕ)) (by omega)
      (by omega)).1
    refine (hImem k').2 ⟨?_, by omega⟩
    exact this.1 (by rw [hk']; exact h1)
  have key := projOpOf_entry_shift_q hLB hs p p cpB hCs hIs ⟨j, by omega⟩ ⟨j + p, by omega⟩
    hj1 rfl ⟨i, by omega⟩
  rw [hE i (j + p) (by omega) (by omega), key]
  simp only [hi1, dite_true]
  exact (hE (i - p) j (by omega) (by omega)).symm

/-- **Band periodicity of the row strip.**  For every row `x + p < N p` and every column `y ≥ p`,
`P(x + p, y + p) = P(x, y)` for the projection `P` of the strip `R ∘_ω E` of a row outer `R` of span
`N`.  (The columns `y < p`, those of the initial block, are not covered: the selections of the block
`0` are not those of the neutral blocks.) -/
theorem rowStrip_periodic (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) :
    ∀ x y, x + p < N * p → p ≤ y →
      entryP (ω.compose R) (x + p) (y + p) = entryP (ω.compose R) x y := by
  intro x y hx hy
  have hp0 : 0 < p := by omega
  by_cases hyc : y + p < N * p
  · have := rowStrip_entry_shift hω hp hf hph hR hspR hRrow (i := x + p) (j := y)
      (by omega) hy hx hyc
    rw [Nat.add_sub_cancel] at this
    exact this
  · have hN2 : 2 ≤ N := by
      by_contra h
      have : N * p ≤ 1 * p := Nat.mul_le_mul_right p (by omega)
      omega
    have e1 : (N - 1 + 1) * p = N * p := by rw [Nat.sub_add_cancel (by omega)]
    have e2 : (N - 2 + 1) * p = (N - 1) * p := by
      rw [show N - 2 + 1 = N - 1 by omega]
    have e3 : (N - 1) * p + p = N * p := by
      rw [← e1]; ring_nf
    rw [entryP_row_band hω hp hf hR hspR hRrow (j := N - 1) (by omega) (by omega) (by omega),
      entryP_row_band hω hp hf hR hspR hRrow (j := N - 2) (by omega) (by omega) (by omega)]

end SkewRestorationClock.Strip
