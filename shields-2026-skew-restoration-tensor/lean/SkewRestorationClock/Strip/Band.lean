/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Band.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Rows
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# Rows of a composite strip see no input beyond their band

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`, second paragraph): "Every nongrid row of `P` below `mp` agrees with the corresponding
strip row and sees no input beyond its band."

The row strip `R ∘_ω E` of a row outer `R` has height one at every private position
`(j + 1) p - 1` (`heightB_compose_private`), hence a cut of its proper padded inverse at each
`(j + 1) p` (`isCut_properPadded_generic`) and of its projection.  By `row_entry_agreement`, the
entry `(i, k)` of `P_{A ∘ L}` with `p ∤ i`, `i < m p`, vanishes for every `k` at or beyond the end
`(i / p + 1) p` of the band of `i` (`row_entry_band`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon PowerSeries

variable {ω : MarkedInner} {s t p : ℕ}

/-- The sampled height at the private position `(j + 1) p - 1` of a composite is the height of the
outer at `j`. -/
theorem heightB_compose_private (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) {j : ℕ} (hj : j < span A) :
    heightB (ω.compose A) ((j + 1) * p - 1) = heightB A j := by
  have hf' : 2 ≤ ω.period := by rw [hp]; exact_mod_cast hf
  have hC := hω.isConnectedSkew_compose hA
  have hsp := span_compose_nat hω hp hA
  have h1 := (hω.hwd_compose_private hf' hA (j := (j : ℤ)) (by omega) (by exact_mod_cast hj)).2
  have h3 : ((j : ℤ) * ω.period + ω.period - 1) = (((j + 1) * p - 1 : ℕ) : ℤ) := by
    have : 1 ≤ (j + 1) * p := Nat.mul_pos (by omega) (by omega)
    rw [hp, Nat.cast_sub this]
    push_cast
    ring
  rw [h3] at h1
  have hle : (j + 1) * p - 1 ≤ span (ω.compose A) := by
    have : (j + 1) * p ≤ span A * p := Nat.mul_le_mul_right p hj
    omega
  rw [hwd_eq_heightB hC hle, hwd_eq_heightB hA (by omega : j ≤ span A)] at h1
  exact h1

/-- A row outer has height one at every position below its span. -/
theorem heightB_row {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {j : ℕ} (hj : j < N) : heightB R j = 1 := by
  have hcw := closedWord_wordX_wordY hR
  rw [hspR] at hcw
  have hpos := hcw.height_pos j hj
  have hY : ∑ i ∈ Finset.range (j + 1), wordY R i = 1 := by
    rw [Finset.sum_range_succ', wordY_zero]
    have : ∑ i ∈ Finset.range j, wordY R (i + 1) = 0 :=
      Finset.sum_eq_zero fun i hi =>
        hRrow (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega)
    rw [this]; simp
  have hX : 0 ≤ ∑ i ∈ Finset.range (j + 1), wordX R i :=
    Finset.sum_nonneg fun i hi => by
      rcases (hcw.binary_le (k := i) (by have := Finset.mem_range.mp hi; omega)).1 with h | h <;>
        omega
  unfold wordHeight at hpos
  unfold heightB wordHeight
  rw [Finset.sum_sub_distrib, hY] at hpos ⊢
  omega

/-- **A height-one position is a cut of the proper padded inverse** (for a profile with any number
of rows). -/
theorem isCut_properPadded_generic {n : ℕ} (P : Profile n) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ Prof.span P) (hh : heightB P.cells (d - 1) = 1) :
    IsCut (Prof.properPaddedInverse P) d := by
  intro k l hk hl
  unfold Operators.ext
  by_cases hkl : k < Prof.span P + 1 ∧ l < Prof.span P + 1
  · simp only [hkl, and_self, ↓reduceDIte]
    by_cases hkC : (⟨k, hkl.1⟩ : Fin (Prof.span P + 1)) ∈ Finset.univ.image (Prof.properCol P)
    · by_cases hlI : (⟨l, hkl.2⟩ : Fin (Prof.span P + 1)) ∈
          Finset.univ.image (Prof.properRow P)
      · exact Domino.padded_inverse_cut (Prof.isPaddedInverse_properPaddedInverse P)
          (fun i c h => Ribbon.mulMat_lower _ i c h)
          ((Domino.cut_iff_heightB P (show d - 1 < Prof.span P by omega)).mpr hh) hkC
          (by simp only; omega) hlI (by simp only; omega)
      · exact (Prof.isPaddedInverse_properPaddedInverse P).col_eq_zero _ _ hlI
    · exact (Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero _ hkC _
  · simp only [hkl, ↓reduceDIte]

/-- **The entries of the row strip vanish across the end of a band.**  For a row outer `R` of span
`N`, the entry `(i, k)` of `P_{R ∘ L}` is zero when `i < (j + 1) p ≤ k`, `j < N`. -/
theorem entryP_row_band (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {R : Diagram}
    (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {j i k : ℕ} (hj : j < N) (hi : i < (j + 1) * p)
    (hk : (j + 1) * p ≤ k) : entryP (ω.compose R) i k = 0 := by
  have hC' := hω.isConnectedSkew_compose hR
  have hsR := span_compose_nat hω hp hR
  have hspR' : Prof.span (cellProfile (ω.compose R)).2 = span (ω.compose R) := span_cellProfile hC'
  have hjp : (j + 1) * p ≤ N * p := Nat.mul_le_mul_right p hj
  rw [hspR] at hsR
  have hh : heightB (cellProfile (ω.compose R)).2.cells ((j + 1) * p - 1) = 1 := by
    rw [heightB_cellProfile hC' (by omega), heightB_compose_private hω hp hf hR (by omega),
      heightB_row hR hspR hRrow hj]
  have hcut := isCut_properPadded_generic (cellProfile (ω.compose R)).2
    (d := (j + 1) * p) (Nat.mul_pos (Nat.succ_pos j) (by omega)) (by omega) hh
  have hP := cutAt_projOp_of_isCut (Prof.properPaddedInverse (cellProfile (ω.compose R)).2)
    jtSeries hcut
  unfold entryP
  split_ifs with h
  · exact hP ⟨i, h.1⟩ ⟨k, h.2⟩ hi hk
  · rfl

/-- **Rows see no input beyond their band.**  Under the hypotheses of `row_entry_agreement` and for
a row outer `R`, the entry `(i, k)` of `P_{A ∘ L}` is zero for a nongrid row `i < m p` and every
`k` at or beyond the end `(i / p + 1) p` of its band. -/
theorem row_entry_band (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {m N : ℕ}
    (hspA : span A = m) (hspR : span R = N) (hmN : m ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l : LambdaField⟦X⟧} (hl0 : coeff 0 l = 1)
    (hstrip : ∀ n, n < m * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    {i k : ℕ} (hi : i < m * p) (hnp : ¬ p ∣ i) (hk : (i / p + 1) * p ≤ k)
    (hkS : k ≤ span (ω.compose A)) : entryP (ω.compose A) i k = 0 := by
  have hp0 : 0 < p := by omega
  have hk1 : 1 ≤ k := by
    have : 1 ≤ (i / p + 1) * p := Nat.mul_pos (Nat.succ_pos _) hp0
    omega
  rw [row_entry_agreement hω hp hf hA hR hspA hspR hmN hl0 hstrip hi hnp hk1 hkS]
  have hjm : i / p < N := by
    have : i / p < m := by
      by_contra h
      have : m * p ≤ (i / p) * p := Nat.mul_le_mul_right p (by omega)
      have := Nat.div_mul_le_self i p
      omega
    omega
  exact entryP_row_band hω hp hf hR hspR hRrow hjm (by
    rw [mul_comm]; exact Nat.lt_mul_div_succ i hp0) hk

end SkewRestorationClock.Strip
