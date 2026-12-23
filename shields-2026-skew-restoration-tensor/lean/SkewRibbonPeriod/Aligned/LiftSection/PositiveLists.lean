-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveLists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveLists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveLists.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.ProbeLists
import SkewRibbonPeriod.Aligned.LiftSection.PositiveResidueCompose
import SkewGluing.Decoder.Native
import SkewGluing.RowInner

/-!
# The beta lists of a row probe at a positive ordinary-(a) mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, positive case; `eq:coding`, `eq:caps`): the beta lists of
the row probes `Row_j ∘_ω U` at a legal ordinary-(a) mark of positive width, in the form of
`ProbeShape` at an empty mark.

For a mark of period `q`, width `w` and phases `(s, t)`, the probe has span `j q + w` and its two
variable slots in block `i` read the outer row: the slots `i q + s` of the upper word are zero
except at `i = j`, and the slots `i q + t` of the lower word are zero except at `i = 0`; every
other position repeats the word of `E` at the native position `natPos q j`.  Writing this in terms
of the lists `ξ_E`, `ζ_E` of `E`:

* `ξ_F = {j q + s} ∪ {y + k q : k < j, y ∈ ξ_E, y ≢ s, (y ≤ q ∨ k = j - 1)}`,
* `ζ_F = {t} ∪ {z + k q : k < j, z ∈ ζ_E, z ≢ t, (z = 0 ∧ k = 0) ∨ (1 ≤ z ≤ q) ∨
  (q < z ∧ k = j - 1)}`

(`positive_betaX_rowProbe`, `positive_betaY_rowProbe`, `positive_listShape_rowProbe`).  An entry
`y ∈ ξ_E` above `q` survives only in the last copy, so the union of the `j` translates of the lists
loses exactly the entries that two consecutive copies carry as a common value; at coincident
phases `s = t = τ` the interior slots `i q + τ`, `1 ≤ i < j`, are the entries cancelled between the
lists (`scripts/check_positive_lists_exact.py`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-! ### The row as an outer -/

theorem betaX_row {j : ℕ} (hj : 1 ≤ j) (x : ℤ) : x ∈ betaX (rowCells 0 (j : ℤ)) ↔ x = j := by
  have hjz : (0 : ℤ) < j := by exact_mod_cast hj
  have hc := isConnectedSkew_rowCells hjz
  rw [mem_betaX_iff hc, minContent_rowCells hjz]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, rfl⟩
    obtain ⟨rfl, hb0, hbj⟩ := mem_rowCells.1 h1
    have : ¬ (b + 1 < j) := fun hlt => h2 (mem_rowCells.2 ⟨rfl, by omega, hlt⟩)
    simp only [content]
    omega
  · rintro rfl
    refine ⟨(0, (j : ℤ) - 1), ⟨mem_rowCells.2 ⟨rfl, by omega, by omega⟩, fun h => ?_⟩, ?_⟩
    · have := (mem_rowCells.1 h).2.2
      simp only at this
      omega
    · simp only [content]; ring

theorem betaY_row {j : ℕ} (hj : 1 ≤ j) (x : ℤ) : x ∈ betaY (rowCells 0 (j : ℤ)) ↔ x = 0 := by
  have hjz : (0 : ℤ) < j := by exact_mod_cast hj
  have hc := isConnectedSkew_rowCells hjz
  rw [mem_betaY_iff hc, minContent_rowCells hjz]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, rfl⟩
    obtain ⟨rfl, hb0, hbj⟩ := mem_rowCells.1 h1
    have : b = 0 := by
      by_contra hne
      exact h2 (mem_rowCells.2 ⟨rfl, by omega, by omega⟩)
    simp only [content, this]; ring
  · rintro rfl
    refine ⟨(0, 0), ⟨mem_rowCells.2 ⟨rfl, le_rfl, hjz⟩, fun h => ?_⟩, ?_⟩
    · have := (mem_rowCells.1 h).2.1
      simp only at this
      omega
    · simp only [content]; ring

theorem span_row {j : ℕ} : (span (rowCells 0 (j : ℤ)) : ℤ) = j := by
  rw [span_rowCells]; simp

theorem Xw_row {j : ℕ} (hj : 1 ≤ j) {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ j) :
    Xw (rowCells 0 (j : ℤ)) i = if i = j then 1 else 0 := by
  have hjz : (0 : ℤ) < j := by exact_mod_cast hj
  have hc := isConnectedSkew_rowCells hjz
  have hsp := span_row (j := j)
  by_cases hi0 : i = 0
  · subst hi0; rw [Xw_zero, if_neg (by omega)]
  · have hmem := mem_betaX_iff_Xw hc i
    rw [betaX_row hj] at hmem
    rcases Xw_bit hc h0 (by omega) with hb | hb
    · rw [hb, if_neg]
      intro hij
      have := hmem.1 hij
      omega
    · rw [hb, if_pos]
      exact (hmem.2 ⟨by omega, by omega, hb⟩)

theorem Yw_row {j : ℕ} (hj : 1 ≤ j) {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ j) :
    Yw (rowCells 0 (j : ℤ)) i = if i = 0 then 1 else 0 := by
  have hjz : (0 : ℤ) < j := by exact_mod_cast hj
  have hc := isConnectedSkew_rowCells hjz
  have hsp := span_row (j := j)
  have hmem := mem_betaY_iff_Yw hc i
  rw [betaY_row hj] at hmem
  by_cases hi0 : i = 0
  · subst hi0; rw [Yw_zero, if_pos rfl]
  · rw [if_neg hi0]
    by_cases hij : i = j
    · have hz := Yw_span (P := rowCells 0 (j : ℤ)) (by omega)
      rw [hsp] at hz
      rw [hij]; exact hz
    · rcases Yw_bit hc h0 (by omega) with hb | hb
      · exact hb
      · exact absurd (hmem.2 ⟨h0, by omega, hb⟩) hi0

/-! ### The native position -/

/-- The native position of a position `x ∈ [1, j q + w]`: a decomposition `x = z + k q` with
`k < j`, `z ∈ [1, q + w]`, and `z ≤ q` unless `k = j - 1`. -/
theorem natPos_decomp {q w x : ℤ} {j : ℕ} (hq : 0 < q) (hw : 0 ≤ w) (hj : 1 ≤ j) (hx1 : 1 ≤ x)
    (hx2 : x ≤ j * q + w) :
    ∃ k : ℕ, k < j ∧ 1 ≤ natPos q j x ∧ natPos q j x ≤ q + w ∧
      (x < j * q + w → 0 < w → natPos q j x < q + w) ∧
      (natPos q j x ≤ q ∨ k = j - 1) ∧ x = natPos q j x + k * q := by
  have hjz : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have hnp : natPos q j x = x - q * min ((x - 1) / q) ((j : ℤ) - 1) := by
    unfold natPos; rw [if_neg (by omega)]
  have hd1 : q * ((x - 1) / q) ≤ x - 1 := Int.mul_ediv_self_le hq.ne'
  have hd2 : x - 1 < q * ((x - 1) / q) + q := by
    have := Int.lt_mul_ediv_self_add hq (x := x - 1); linarith
  have hd0 : 0 ≤ (x - 1) / q := Int.ediv_nonneg (by omega) hq.le
  rcases le_total ((x - 1) / q) ((j : ℤ) - 1) with hle | hle
  · refine ⟨((x - 1) / q).toNat, by omega, ?_⟩
    have hk : (((x - 1) / q).toNat : ℤ) = (x - 1) / q := Int.toNat_of_nonneg hd0
    rw [hnp, min_eq_left hle]
    refine ⟨by omega, by omega, fun _ _ => by omega, Or.inl (by omega), ?_⟩
    rw [hk]; ring
  · refine ⟨j - 1, by omega, ?_⟩
    rw [hnp, min_eq_right hle]
    have hk : (((j - 1 : ℕ)) : ℤ) = (j : ℤ) - 1 := by push_cast [Nat.cast_sub hj]; ring
    have h1 : (j : ℤ) * q ≤ q * ((x - 1) / q) + q := by nlinarith
    have h2 : q * ((j : ℤ) - 1) ≤ q * ((x - 1) / q) := by nlinarith
    refine ⟨by nlinarith, by nlinarith, fun h _ => by nlinarith, Or.inr rfl, ?_⟩
    rw [hk]; ring

/-- The native position of `z + k q` is `z`, for `k < j` and `z ∈ [1, q + w]` with `z ≤ q` unless
`k = j - 1`. -/
theorem natPos_of {q w z : ℤ} {j k : ℕ} (hq : 0 < q) (_hw : w < q) (hz1 : 1 ≤ z) (_hz2 : z ≤ q + w)
    (hk : k < j) (hc : z ≤ q ∨ k = j - 1) : natPos q j (z + k * q) = z := by
  have hjz : (k : ℤ) + 1 ≤ j := by exact_mod_cast hk
  unfold natPos
  have hpos : ¬ (z + k * q ≤ 0) := by
    have : (0 : ℤ) ≤ k * q := by positivity
    omega
  rw [if_neg hpos]
  rcases hc with hc | hc
  · have : (z + k * q - 1) / q = k := by
      exact ediv_eq_of_bounds hq (by nlinarith) (by nlinarith)
    rw [this, min_eq_left (by omega)]; ring
  · subst hc
    have hk' : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ j)]; ring
    have h1 : (j : ℤ) - 1 ≤ (z + ((j - 1 : ℕ) : ℤ) * q - 1) / q := by
      rw [hk']
      apply Int.le_ediv_of_mul_le hq
      nlinarith
    rw [min_eq_right (by omega), hk']; ring

/-! ### The words of the probe -/

section Words

variable {ω : MarkedInner}

/-- **The words of a positive ordinary-(a) row probe.**  The slots `i q + s` and `i q + t` read
the outer row, and every other position repeats the word of `E` at the native position. -/
theorem positive_words_rowProbe (h : ω.IsLegalNonempty) (hca : ω.case = .a) {s t : ℤ}
    (hph : ω.IsPhases s t) {j : ℕ} (hj : 1 ≤ j) :
    (span (ω.compose (rowCells 0 (j : ℤ))) : ℤ) = j * ω.period + ω.widthZ ∧
    (∀ i : ℤ, 0 ≤ i → i ≤ j →
      Xw (ω.compose (rowCells 0 (j : ℤ))) (i * ω.period + s) = (if i = j then 1 else 0) ∧
      Yw (ω.compose (rowCells 0 (j : ℤ))) (i * ω.period + t) = (if i = 0 then 1 else 0)) ∧
    (∀ k : ℤ, 0 ≤ k → k ≤ span (ω.compose (rowCells 0 (j : ℤ))) → k % ω.period ≠ s →
      Xw (ω.compose (rowCells 0 (j : ℤ))) k = Xw ω.E (natPos ω.period j k)) ∧
    (∀ k : ℤ, 0 ≤ k → k ≤ span (ω.compose (rowCells 0 (j : ℤ))) → k % ω.period ≠ t →
      Yw (ω.compose (rowCells 0 (j : ℤ))) k = Yw ω.E (natPos ω.period j k)) := by
  have hjz : (0 : ℤ) < j := by exact_mod_cast hj
  have hA := isConnectedSkew_rowCells hjz
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hsA := span_row (j := j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [span_compose_Z h.1 hA, hsA]
  · intro i hi0 hij
    have hp := h.1.compose_ports (s := s) (t := t) (Or.inr ⟨h.2, hph⟩) hA i hi0 (by omega)
    simp only [hca, portDecode, Prod.mk.injEq] at hp
    rw [hp.1, hp.2, Xw_row hj hi0 hij, Yw_row hj hi0 hij]
    exact ⟨rfl, rfl⟩
  · intro k hk0 hkN hks
    have := (h.1.compose_native (s := s) (t := t) (Or.inr ⟨h.2, hph⟩) (by omega) hA k hk0
      hkN).1
    rw [hsA] at this
    exact this (by simpa [hca, holesB] using hks)
  · intro k hk0 hkN hkt
    have := (h.1.compose_native (s := s) (t := t) (Or.inr ⟨h.2, hph⟩) (by omega) hA k hk0
      hkN).2
    rw [hsA] at this
    exact this (by simpa [hca, holesA] using hkt)

/-- **The list `ξ` of a positive ordinary-(a) row probe.** -/
theorem positive_betaX_rowProbe (h : ω.IsLegalNonempty) (hca : ω.case = .a) {s t : ℤ}
    (hph : ω.IsPhases s t) {j : ℕ} (hj : 1 ≤ j) (x : ℤ) :
    x ∈ betaX (ω.compose (rowCells 0 (j : ℤ))) ↔ x = j * ω.period + s ∨
      ∃ (k : ℕ) (y : ℤ), k < j ∧ y ∈ betaX ω.E ∧ y % ω.period ≠ s ∧
        (y ≤ ω.period ∨ k = j - 1) ∧ x = y + k * ω.period := by
  have hjz : (0 : ℤ) < j := by exact_mod_cast hj
  have hA := isConnectedSkew_rowCells hjz
  have hC := h.1.isConnectedSkew_compose hA
  have hE := h.1.1.1
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hspE := h.1.1.span_eq
  obtain ⟨hs1, hs2, -, -, -, -⟩ := id hph
  obtain ⟨hN, hslot, hnX, -⟩ := positive_words_rowProbe h hca hph hj
  have hq0 : 0 < ω.period := by omega
  rw [mem_betaX_iff_Xw hC, hN]
  constructor
  · rintro ⟨hx1, hx2, hx3⟩
    by_cases hxs : x % ω.period = s
    · left
      have hdm := Int.mul_ediv_add_emod x ω.period
      set i := x / ω.period with hi
      have hx : x = i * ω.period + s := by rw [hxs] at hdm; linarith
      have hi0 : 0 ≤ i := by
        by_contra hneg
        have : i * ω.period ≤ -ω.period := by nlinarith
        linarith
      have hij : i ≤ j := by
        by_contra hneg
        have : (j + 1 : ℤ) * ω.period ≤ i * ω.period := by nlinarith
        nlinarith
      have := (hslot i hi0 hij).1
      rw [← hx, hx3] at this
      have hie : i = j := by
        by_contra hne
        rw [if_neg hne] at this
        exact one_ne_zero this
      rw [hx, hie]
    · right
      have hxN : 0 ≤ x := by omega
      have hxp := hnX x hxN (by rw [hN]; exact hx2) hxs
      obtain ⟨k, hk, hz1, hz2, -, hc, hxe⟩ := natPos_decomp (q := ω.period) (w := ω.widthZ)
        (x := x) (j := j) hq0 (by omega) hj hx1 hx2
      refine ⟨k, natPos ω.period j x, hk, ?_, ?_, hc, hxe⟩
      · rw [mem_betaX_iff_Xw hE]
        exact ⟨hz1, by omega, by rw [← hxp]; exact hx3⟩
      · intro hm
        apply hxs
        rw [hxe, ← hm]
        simp [Int.add_mul_emod_self_right]
  · rintro (rfl | ⟨k, y, hk, hy, hys, hc, rfl⟩)
    · refine ⟨by nlinarith, by omega, ?_⟩
      have := (hslot j (by omega) le_rfl).1
      rw [if_pos rfl] at this
      exact this
    · obtain ⟨hy1, hy2, hy3⟩ := (mem_betaX_iff_Xw hE y).1 hy
      have hkz : (k : ℤ) + 1 ≤ j := by exact_mod_cast hk
      have hk0 : (0 : ℤ) ≤ k := by positivity
      have hxm : (y + k * ω.period) % ω.period ≠ s := by
        simpa [Int.add_mul_emod_self_right] using hys
      have hkq : 0 ≤ (k : ℤ) * ω.period := by positivity
      have hxr : y + k * ω.period ≤ j * ω.period + ω.widthZ := by
        rcases hc with hc | hc
        · nlinarith
        · have : (k : ℤ) = j - 1 := by
            rw [hc]; push_cast [Nat.cast_sub hj]; ring
          rw [this]; nlinarith
      refine ⟨by omega, hxr, ?_⟩
      rw [hnX _ (by omega) (by rw [hN]; exact hxr) hxm,
        natPos_of (w := ω.widthZ) hq0 hq hy1 (by omega) hk hc]
      exact hy3

/-- **The list `ζ` of a positive ordinary-(a) row probe.** -/
theorem positive_betaY_rowProbe (h : ω.IsLegalNonempty) (hca : ω.case = .a) {s t : ℤ}
    (hph : ω.IsPhases s t) {j : ℕ} (hj : 1 ≤ j) (y : ℤ) :
    y ∈ betaY (ω.compose (rowCells 0 (j : ℤ))) ↔ y = t ∨
      ∃ (k : ℕ) (z : ℤ), k < j ∧ z ∈ betaY ω.E ∧ z % ω.period ≠ t ∧
        ((z = 0 ∧ k = 0) ∨ (1 ≤ z ∧ z ≤ ω.period) ∨ (ω.period < z ∧ k = j - 1)) ∧
        y = z + k * ω.period := by
  have hjz : (0 : ℤ) < j := by exact_mod_cast hj
  have hA := isConnectedSkew_rowCells hjz
  have hC := h.1.isConnectedSkew_compose hA
  have hE := h.1.1.1
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hspE := h.1.1.span_eq
  obtain ⟨-, -, ht1, ht2, -, -⟩ := id hph
  obtain ⟨hN, hslot, -, hnY⟩ := positive_words_rowProbe h hca hph hj
  have hq0 : 0 < ω.period := by omega
  rw [mem_betaY_iff_Yw hC, hN]
  constructor
  · rintro ⟨hy1, hy2, hy3⟩
    by_cases hyt : y % ω.period = t
    · left
      have hdm := Int.mul_ediv_add_emod y ω.period
      set i := y / ω.period with hi
      have hy : y = i * ω.period + t := by rw [hyt] at hdm; linarith
      have hi0 : 0 ≤ i := by
        by_contra hneg
        have : i * ω.period ≤ -ω.period := by nlinarith
        linarith
      have hij : i ≤ j := by
        by_contra hneg
        have : (j + 1 : ℤ) * ω.period ≤ i * ω.period := by nlinarith
        nlinarith
      have := (hslot i hi0 hij).2
      rw [← hy, hy3] at this
      have hie : i = 0 := by
        by_contra hne
        rw [if_neg hne] at this
        exact one_ne_zero this
      rw [hy, hie]; ring
    · right
      have hyp := hnY y hy1 (by rw [hN]; omega) hyt
      by_cases hy0 : y = 0
      · subst hy0
        have h0 : natPos ω.period j 0 = 0 := by unfold natPos; simp
        rw [h0] at hyp
        refine ⟨0, 0, hj, ?_, ?_, Or.inl ⟨rfl, rfl⟩, by simp⟩
        · rw [mem_betaY_iff_Yw hE]
          exact ⟨le_rfl, by omega, by rw [← hyp]; exact hy3⟩
        · simpa using hyt
      · obtain ⟨k, hk, hz1, hz2, hz3, hc, hxe⟩ := natPos_decomp (q := ω.period) (w := ω.widthZ)
          (x := y) (j := j) hq0 (by omega) hj (by omega) (by omega)
        have hz3' := hz3 hy2 (by omega)
        refine ⟨k, natPos ω.period j y, hk, ?_, ?_, ?_, hxe⟩
        · rw [mem_betaY_iff_Yw hE]
          exact ⟨by omega, by omega, by rw [← hyp]; exact hy3⟩
        · intro hm
          apply hyt
          rw [hxe, ← hm]
          simp [Int.add_mul_emod_self_right]
        · rcases hc with hc | hc
          · exact Or.inr (Or.inl ⟨hz1, hc⟩)
          · by_cases hzq : natPos ω.period j y ≤ ω.period
            · exact Or.inr (Or.inl ⟨hz1, hzq⟩)
            · exact Or.inr (Or.inr ⟨by omega, hc⟩)
  · rintro (rfl | ⟨k, z, hk, hz, hzt, hc, rfl⟩)
    · refine ⟨ht1, by nlinarith, ?_⟩
      have := (hslot 0 le_rfl (by omega)).2
      rw [if_pos rfl, zero_mul, zero_add] at this
      exact this
    · obtain ⟨hz1, hz2, hz3⟩ := (mem_betaY_iff_Yw hE z).1 hz
      have hkz : (k : ℤ) + 1 ≤ j := by exact_mod_cast hk
      have hk0 : (0 : ℤ) ≤ k := by positivity
      have hym : (z + k * ω.period) % ω.period ≠ t := by
        simpa [Int.add_mul_emod_self_right] using hzt
      have hkq : 0 ≤ (k : ℤ) * ω.period := by positivity
      have hyr : z + k * ω.period < j * ω.period + ω.widthZ := by
        rcases hc with ⟨rfl, rfl⟩ | ⟨-, hc⟩ | ⟨-, hc⟩
        · simp; nlinarith
        · nlinarith
        · have : (k : ℤ) = j - 1 := by
            rw [hc]; push_cast [Nat.cast_sub hj]; ring
          rw [this]; nlinarith
      refine ⟨by omega, hyr, ?_⟩
      rw [hnY _ (by omega) (by rw [hN]; exact hyr.le) hym]
      rcases hc with ⟨rfl, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h0 : natPos ω.period j (0 + ((0 : ℕ) : ℤ) * ω.period) = 0 := by
          unfold natPos; simp
        rw [h0]; exact hz3
      · rw [natPos_of (w := ω.widthZ) hq0 hq h1 (by omega) hk (Or.inl h2)]; exact hz3
      · rw [natPos_of (w := ω.widthZ) hq0 hq (by omega) (by omega) hk (Or.inr h2)]; exact hz3

end Words

/-! ### The shape of the lists -/

/-- The shape of the beta lists `XF`, `YF` of a row probe with `j` copies at a positive mark of
period `q` and phases `(s, t)`, read from the lists `XE`, `YE` of `E` (compare `ProbeShape` at an
empty mark). -/
structure PositiveListShape (XF YF XE YE : Finset ℤ) (q s t : ℤ) (j : ℕ) : Prop where
  X : ∀ x, x ∈ XF ↔ x = j * q + s ∨
    ∃ (k : ℕ) (y : ℤ), k < j ∧ y ∈ XE ∧ y % q ≠ s ∧ (y ≤ q ∨ k = j - 1) ∧ x = y + k * q
  Y : ∀ y, y ∈ YF ↔ y = t ∨
    ∃ (k : ℕ) (z : ℤ), k < j ∧ z ∈ YE ∧ z % q ≠ t ∧
      ((z = 0 ∧ k = 0) ∨ (1 ≤ z ∧ z ≤ q) ∨ (q < z ∧ k = j - 1)) ∧ y = z + k * q
  XE : ∀ y ∈ XE, 1 ≤ y ∧ y ≤ q + (q - 1)
  YE : ∀ z ∈ YE, 0 ≤ z ∧ z < q + (q - 1)

section Shape

variable {ω : MarkedInner}

/-- **The beta lists of the row probes at a positive ordinary-(a) mark**
(`prop:noncell-realization`, positive case): the nonempty-mark analogue of
`probeShape_rowProbe`.  The lists of `E` lie in `[0, q + w]` with `w < q`. -/
theorem positive_listShape_rowProbe (h : ω.IsLegalNonempty) (hca : ω.case = .a) {s t : ℤ}
    (hph : ω.IsPhases s t) {j : ℕ} (hj : 1 ≤ j) :
    PositiveListShape (betaX (ω.compose (rowCells 0 (j : ℤ))))
      (betaY (ω.compose (rowCells 0 (j : ℤ)))) (betaX ω.E) (betaY ω.E) ω.period s t j := by
  have hE := h.1.1.1
  have hq := h.width_lt_period
  have hspE := h.1.1.span_eq
  refine ⟨positive_betaX_rowProbe h hca hph hj, positive_betaY_rowProbe h hca hph hj, ?_, ?_⟩
  · intro y hy
    obtain ⟨h1, h2, -⟩ := (mem_betaX_iff_Xw hE y).1 hy
    have : ω.widthZ = (ω.width : ℤ) := rfl
    exact ⟨h1, by omega⟩
  · intro z hz
    obtain ⟨h1, h2, -⟩ := (mem_betaY_iff_Yw hE z).1 hz
    have : ω.widthZ = (ω.width : ℤ) := rfl
    exact ⟨h1, by omega⟩

end Shape

end SkewRibbonPeriod
