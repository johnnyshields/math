-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/CapFrame.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/CapFrame.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/CapFrame.lean (dependency closure of the cell admission)
import SkewGluing.Local.ComposeOrd
import SkewGluing.Local.Middle
import SkewGluing.Decoder.Words
import SkewGluing.Lines.Rows

/-!
# The frame of the coincident marked matrix

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "All component slots `B_1, …, B_{L-1}` have the class
`φ = s_{B_*}`, where `B_*` is the actual mark with its common beta `τ` deleted from both lists.  Put
`B_0 = B_L = B_*`."

Let `ω` be a legal ordinary case-(a) mark of period `q`, width `w`, with coincident phases
`s = t = τ`, `0 < τ`, and let `D` be a connected row of `m` cells.  The composite `F = D ∘_ω E` has
its beta lists `X_F = {k : X_F(k) = 1}`, `Y_F = {k : Y_F(k) = 1}` (the closed words `Xw`, `Yw`),
and on each window `[j q, j q + w]` they read, relative to the window:

* at every seam `1 ≤ j < m`: the same lists `(X_*, Y_*)`, with `τ` in neither;
* at the bottom window `j = 0`: `(X_*, Y_* ∪ {τ})`;
* at the top window `j = m`: `(X_* ∪ {τ}, Y_*)`.

So the two cap blocks of the bordered marked matrix, its end column `τ` and end row `m q + τ`
removed, carry exactly the seam lists (`cap_frame`).  The argument reads the diagonals of `F` off
the class rows of the composite (`ord_classRows`): with `ℓ_a`, `h_a` the first and last rows of
`E` at the relative content `a`, the seam has first row `ℓ_a + min (0, dLo a)` and last row `h_a`,
the bottom `ℓ_a`, `h_a`, and the top `ℓ_a + dLo a`, `h_a + dHi a`; for a case-(a) mark with phases
`τ, τ` the offsets are `dLo a = -[a < τ]` and `dHi a = -[τ ≤ a]`.  The ends `j q` and `j q + w`
of the windows are the cap facts of `ord_E_facts`.

`scripts/check_frame_caps.py` checks the same lists from the cell sets.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace CapFrame

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner} {D : Diagram} {τ : ℤ}

/-- A connected row has one row on every diagonal. -/
theorem row_diag (hD : IsConnectedSkew D) (hr : IsRowDiagram D) :
    ∃ r0 : ℤ, ∀ J, minContent D ≤ J → J ≤ maxContent D →
      diagLo D J = r0 ∧ diagHi D J = r0 := by
  obtain ⟨r0, hr0⟩ := hr
  refine ⟨r0, fun J h1 h2 => ?_⟩
  have hc : J ∈ contents D :=
    (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff.mpr ⟨h1, h2⟩
  obtain ⟨i, hi⟩ := mem_contents_iff.mp hc
  have e : i = r0 := hr0 _ hi
  subst e
  exact ⟨diagLo_eq_of hi fun k hk => (hr0 _ hk).ge,
    diagHi_eq_of hi fun k hk => (hr0 _ hk).le⟩

/-- The two offsets of a case-(a) mark with coincident phases `τ, τ`. -/
theorem offsets (hl : ω.IsLegalNonempty) (hca : ω.case = .a) (hph : ω.IsPhases τ τ) {a : ℤ}
    (h0 : 0 ≤ a) (h1 : a ≤ ω.widthZ - 1) :
    ω.dLo a = (if a < τ then -1 else 0) ∧ ω.dHi a = (if τ ≤ a then -1 else 0) := by
  have hmix : ¬ ω.case.IsMixed := by rw [hca]; simp [AttachCase.IsMixed]
  have hT : ω.ordT = 0 := by simp [ordT, hca]
  obtain ⟨hle, -, hb⟩ := (ord_E_facts hl hmix).1 a h0 h1
  obtain ⟨hlo, hhi⟩ := hle hT
  have hL := hph.2.2.2.2.1 a h0 h1
  have hU := hph.2.2.2.2.2 a h0 h1
  unfold TailLower at hL
  unfold TailUpper at hU
  constructor
  · split_ifs with h
    · have := hU.mpr h; omega
    · have : ¬ (ω.dLo a < 0 ∨ 0 < ω.dHi a) := fun h' => h (hU.mp h'); omega
  · split_ifs with h
    · have := hL.mpr h; omega
    · have : ¬ (0 < ω.dLo a ∨ ω.dHi a < 0) := fun h' => h (hL.mp h'); omega

section Rows

variable (hl : ω.IsLegalNonempty) (hca : ω.case = .a) (hph : ω.IsPhases τ τ)
  (hD : IsConnectedSkew D) {r0 : ℤ}
  (hrow : ∀ J, minContent D ≤ J → J ≤ maxContent D → diagLo D J = r0 ∧ diagHi D J = r0)
include hl hca hph hD hrow

omit hl hph hD hrow in
theorem not_mixed : ¬ ω.case.IsMixed := by rw [hca]; simp [AttachCase.IsMixed]

omit hl hph hD in
theorem oLo {J : ℤ} (h1 : minContent D ≤ J) (h2 : J ≤ maxContent D) :
    ω.oRowLo D J = J * ω.rowShift + r0 := by
  unfold oRowLo; rw [hca]; simp only; rw [(hrow J h1 h2).1]

omit hl hph hD in
theorem oHi {J : ℤ} (h1 : minContent D ≤ J) (h2 : J ≤ maxContent D) :
    ω.oRowHi D J = J * ω.rowShift + r0 := by
  unfold oRowHi; rw [hca]; simp only; rw [(hrow J h1 h2).2]

omit hph in
/-- The first row of the composite on a class `(J, a)` of the outer's range. -/
theorem lo_mid {J a : ℤ} (h0 : 0 ≤ a) (h1 : a < ω.period) (hJ1 : minContent D ≤ J)
    (hJ2 : J ≤ maxContent D) :
    diagLo (ω.compose D) (minContent ω.E + (J * ω.period + a)) =
      J * ω.rowShift + r0 + ω.lo a +
        (if a < ω.widthZ ∧ minContent D + 1 ≤ J then min 0 (ω.dLo a) else 0) := by
  have hc := ord_classRows hl hD (not_mixed hca)
  rw [hc.diagLo_eq h0 h1 (Or.inl ⟨hJ1, hJ2⟩)]
  unfold ordLo
  rw [ite_eq_left ⟨hJ1, hJ2⟩]
  by_cases ha : a < ω.widthZ ∧ minContent D + 1 ≤ J
  · rw [ite_eq_left ⟨ha.1, by omega, by omega⟩, ite_eq_left ha,
      oLo hca hrow hJ1 hJ2, oLo hca hrow (J := J - 1) (by omega) (by omega)]
    unfold dLo
    rw [min_def, min_def]
    split_ifs <;> nlinarith
  · rw [ite_eq_right (by omega), ite_eq_right ha, oLo hca hrow hJ1 hJ2]; ring

/-- The last row of the composite on a class `(J, a)` of the outer's range. -/
theorem hi_mid {J a : ℤ} (h0 : 0 ≤ a) (h1 : a < ω.period) (hJ1 : minContent D ≤ J)
    (hJ2 : J ≤ maxContent D) :
    diagHi (ω.compose D) (minContent ω.E + (J * ω.period + a)) = J * ω.rowShift + r0 + ω.hi a := by
  have hc := ord_classRows hl hD (not_mixed hca)
  rw [hc.diagHi_eq h0 h1 (Or.inl ⟨hJ1, hJ2⟩)]
  unfold ordHi
  rw [ite_eq_left ⟨hJ1, hJ2⟩]
  by_cases ha : a < ω.widthZ ∧ minContent D ≤ J - 1 ∧ J - 1 ≤ maxContent D
  · rw [ite_eq_left ha, oHi hca hrow hJ1 hJ2,
      oHi hca hrow (J := J - 1) (by omega) (by omega)]
    have h3 := (offsets hl hca hph h0 (by omega)).2
    unfold dHi at h3
    rw [max_def]
    split_ifs at h3 ⊢ <;> nlinarith
  · rw [ite_eq_right ha, oHi hca hrow hJ1 hJ2]

omit hph in
/-- The first row of the composite on the top class `(M + 1, a)`, `a < w`. -/
theorem lo_top {a : ℤ} (h0 : 0 ≤ a) (h1 : a < ω.widthZ) :
    diagLo (ω.compose D) (minContent ω.E + ((maxContent D + 1) * ω.period + a)) =
      (maxContent D + 1) * ω.rowShift + r0 + ω.lo a + ω.dLo a := by
  have hc := ord_classRows hl hD (not_mixed hca)
  have hq := hl.width_lt_period
  have hmM : minContent D ≤ maxContent D := minContent_le (maxContent_mem hD.2.1)
  rw [hc.diagLo_eq h0 (by omega) (Or.inr ⟨rfl, h1⟩)]
  unfold ordLo
  rw [ite_eq_right (by omega), show maxContent D + 1 - 1 = maxContent D by ring,
    oLo hca hrow hmM le_rfl]
  unfold dLo; ring

omit hph in
/-- The last row of the composite on the top class `(M + 1, a)`, `a < w`. -/
theorem hi_top {a : ℤ} (h0 : 0 ≤ a) (h1 : a < ω.widthZ) :
    diagHi (ω.compose D) (minContent ω.E + ((maxContent D + 1) * ω.period + a)) =
      (maxContent D + 1) * ω.rowShift + r0 + ω.hi a + ω.dHi a := by
  have hc := ord_classRows hl hD (not_mixed hca)
  have hq := hl.width_lt_period
  have hmM : minContent D ≤ maxContent D := minContent_le (maxContent_mem hD.2.1)
  rw [hc.diagHi_eq h0 (by omega) (Or.inr ⟨rfl, h1⟩)]
  unfold ordHi
  rw [ite_eq_right (by omega), show maxContent D + 1 - 1 = maxContent D by ring,
    oHi hca hrow hmM le_rfl]
  unfold dHi; ring

omit hca hph hrow in
/-- The two words of the composite at a position strictly inside, through the classes. -/
theorem words_at {J a : ℤ} (h1 : 1 ≤ (J - minContent D) * ω.period + a)
    (h2 : (J - minContent D) * ω.period + a < span (ω.compose D)) :
    Yw (ω.compose D) ((J - minContent D) * ω.period + a) =
        diagLo (ω.compose D) (minContent ω.E + (J * ω.period + a) - 1) -
          diagLo (ω.compose D) (minContent ω.E + (J * ω.period + a)) ∧
    Xw (ω.compose D) ((J - minContent D) * ω.period + a) =
        diagHi (ω.compose D) (minContent ω.E + (J * ω.period + a) - 1) -
          diagHi (ω.compose D) (minContent ω.E + (J * ω.period + a)) := by
  have hmin := hl.1.minContent_compose hD
  have hpos : minContent (ω.compose D) + ((J - minContent D) * ω.period + a) =
      minContent ω.E + (J * ω.period + a) := by rw [hmin]; ring
  refine ⟨?_, ?_⟩
  · rw [Yw_of_mem h1 h2]; unfold wordA bitA; rw [hpos]
  · rw [Xw_of_mem h1 h2]; unfold wordB bitB; rw [hpos]

end Rows

/-- **The frame of the coincident composite.**  On the windows `[j q, j q + w]` of the composite of
a row outer with a case-(a) mark of coincident phase `τ > 0`, the bottom window carries the seam
lists with `τ` added to the column list, and the top window the seam lists with `τ` added to the
row list. -/
theorem cap_frame (hl : ω.IsLegalNonempty) (hca : ω.case = .a) (hph : ω.IsPhases τ τ)
    (hτ : 0 < τ) (hD : IsConnectedSkew D) (hr : IsRowDiagram D) {j : ℤ} (hj1 : 1 ≤ j)
    (hj : j < (span D : ℤ)) {d : ℤ} (hd0 : 0 ≤ d) (hdw : d ≤ ω.widthZ) :
    Xw (ω.compose D) d = Xw (ω.compose D) (j * ω.period + d) ∧
    Yw (ω.compose D) d = Yw (ω.compose D) (j * ω.period + d) + (if d = τ then 1 else 0) ∧
    Yw (ω.compose D) ((span D : ℤ) * ω.period + d) = Yw (ω.compose D) (j * ω.period + d) ∧
    Xw (ω.compose D) ((span D : ℤ) * ω.period + d) =
      Xw (ω.compose D) (j * ω.period + d) + (if d = τ then 1 else 0) := by
  have hT : ω.ordT = 0 := by simp [ordT, hca]
  have hq := hl.width_lt_period
  have hw := hl.width_pos
  have hτw : τ < ω.widthZ := hph.2.2.2.1
  have hsp := span_eq_of_isConnectedSkew hD
  have hNF : (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ := by
    rw [span_compose hD hl.1]; rfl
  obtain ⟨r0, hrow⟩ := row_diag hD hr
  obtain ⟨⟨-, hlw, -⟩, ⟨-, hhq', hdL0⟩⟩ :=
    (ord_E_facts hl (not_mixed hca)).2.1 hT
  have hoff := fun a (h0 : 0 ≤ a) (h1 : a ≤ ω.widthZ - 1) => offsets hl hca hph h0 h1
  have LM := fun {J a : ℤ} => lo_mid hl hca hD hrow (J := J) (a := a)
  have HM := fun {J a : ℤ} => hi_mid hl hca hph hD hrow (J := J) (a := a)
  have LT := fun {a : ℤ} => lo_top hl hca hD hrow (a := a)
  have HT := fun {a : ℤ} => hi_top hl hca hD hrow (a := a)
  have WA := fun {J a : ℤ} => words_at hl hD (J := J) (a := a)
  obtain ⟨J, rfl⟩ : ∃ J, j = J - minContent D := ⟨j + minContent D, by ring⟩
  have eM : (span D : ℤ) = maxContent D + 1 - minContent D := by omega
  have eB : d = (minContent D - minContent D) * ω.period + d := by ring
  rw [eM] at hj hNF ⊢
  have hJ1 : minContent D + 1 ≤ J := by omega
  have hJM : J ≤ maxContent D := by omega
  have hq0 : 0 < ω.period := by omega
  have hJq : ω.period ≤ (J - minContent D) * ω.period := by nlinarith
  have hJq' : (J - minContent D) * ω.period + ω.period ≤
      (maxContent D + 1 - minContent D) * ω.period := by nlinarith
  have hs1 : 1 ≤ (J - minContent D) * ω.period + d := by omega
  have hs2 : (J - minContent D) * ω.period + d < span (ω.compose D) := by rw [hNF]; omega
  have hsF : 1 ≤ (span (ω.compose D) : ℤ) := by rw [hNF]; omega
  have ec : ∀ J' a : ℤ, minContent ω.E + (J' * ω.period + a) - 1 =
      minContent ω.E + (J' * ω.period + (a - 1)) := fun J' a => by ring
  by_cases hd : d = 0
  · -- the end `j q` of a window: the classes `(J - 1, q - 1)` and `(J, 0)`
    subst hd
    have ec0 : ∀ J', minContent ω.E + (J' * ω.period + 0) - 1 =
        minContent ω.E + ((J' - 1) * ω.period + (ω.period - 1)) := fun J' => by ring
    have ht1 : 1 ≤ (maxContent D + 1 - minContent D) * ω.period + 0 := by omega
    have ht2 : (maxContent D + 1 - minContent D) * ω.period + 0 < span (ω.compose D) := by
      rw [hNF]; omega
    obtain ⟨sY, sX⟩ := WA hs1 hs2
    obtain ⟨tY, tX⟩ := WA ht1 ht2
    rw [sY, sX, tY, tX, ec0, ec0, LM (by omega) (by omega) (by omega) (by omega),
      LM le_rfl hq0 (by omega) hJM, HM (by omega) (by omega) (by omega) (by omega),
      HM le_rfl hq0 (by omega) hJM, show maxContent D + 1 - 1 = maxContent D by ring,
      LM (by omega) (by omega) (by omega) le_rfl, LT le_rfl (by omega),
      HM (by omega) (by omega) (by omega) le_rfl, HT le_rfl (by omega), Xw_zero, Yw_zero]
    have o0 := hoff 0 le_rfl (by omega)
    rw [ite_eq_left hτ, ite_eq_right (by omega)] at o0
    rw [ite_eq_right (show ¬ (ω.period - 1 < ω.widthZ ∧ minContent D + 1 ≤ J - 1) by omega),
      ite_eq_left (show (0 : ℤ) < ω.widthZ ∧ minContent D + 1 ≤ J by omega),
      ite_eq_right (show ¬ (ω.period - 1 < ω.widthZ ∧ minContent D + 1 ≤ maxContent D) by omega),
      ite_eq_right (show (0 : ℤ) ≠ τ by omega), o0.1, o0.2]
    have e1 : ω.dLo 0 = ω.lo (0 + ω.period) - ω.rowShift - ω.lo 0 := rfl
    have e2 : ω.dHi 0 = ω.hi (0 + ω.period) - ω.rowShift - ω.hi 0 := rfl
    rw [zero_add] at e1 e2
    rw [o0.1] at e1 hdL0
    rw [o0.2] at e2
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · rw [min_eq_right (by norm_num)]; linarith
    · rw [min_eq_right (by norm_num)]; linarith
    · linarith
  have hd1 : 1 ≤ d := by omega
  have hoff1 := hoff (d - 1) (by omega) (by omega)
  have hb1 : 1 ≤ (minContent D - minContent D) * ω.period + d := by simp; omega
  have hb2 : (minContent D - minContent D) * ω.period + d < span (ω.compose D) := by
    rw [hNF]; simp; omega
  obtain ⟨sY, sX⟩ := WA hs1 hs2
  obtain ⟨bY, bX⟩ := WA hb1 hb2
  rw [ec] at sY sX bY bX
  rw [LM (by omega) (by omega) (by omega) hJM, LM (by omega) (by omega) (by omega) hJM,
    ite_eq_left (show d - 1 < ω.widthZ ∧ minContent D + 1 ≤ J by omega), hoff1.1] at sY
  rw [HM (by omega) (by omega) (by omega) hJM, HM (by omega) (by omega) (by omega) hJM] at sX
  rw [LM (by omega) (by omega) le_rfl (by omega), LM (by omega) (by omega) le_rfl (by omega),
    ite_eq_right (show ¬ (d - 1 < ω.widthZ ∧ minContent D + 1 ≤ minContent D) by omega),
    ite_eq_right (show ¬ (d < ω.widthZ ∧ minContent D + 1 ≤ minContent D) by omega)] at bY
  rw [HM (by omega) (by omega) le_rfl (by omega), HM (by omega) (by omega) le_rfl (by omega)] at bX
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [eB]
    rw [bX, sX]; ring
  · conv_lhs => rw [eB]
    rw [bY, sY]
    by_cases hdw : d < ω.widthZ
    · rw [ite_eq_left (show d < ω.widthZ ∧ minContent D + 1 ≤ J from ⟨hdw, hJ1⟩),
        (hoff d (by omega) (by omega)).1]
      split_ifs <;> simp <;> omega
    · rw [ite_eq_right (show ¬ (d < ω.widthZ ∧ minContent D + 1 ≤ J) by omega),
        ite_eq_right (show ¬ (d - 1 < τ) by omega), ite_eq_right (show d ≠ τ by omega)]
      simp
  · by_cases hdw : d < ω.widthZ
    · have ht1 : 1 ≤ (maxContent D + 1 - minContent D) * ω.period + d := by omega
      have ht2 : (maxContent D + 1 - minContent D) * ω.period + d < span (ω.compose D) := by
        rw [hNF]; omega
      obtain ⟨tY, -⟩ := WA ht1 ht2
      rw [tY, sY, ec, LT (by omega) (by omega), LT (by omega) hdw,
        ite_eq_left (show d < ω.widthZ ∧ minContent D + 1 ≤ J by omega), hoff1.1,
        (hoff d (by omega) (by omega)).1]
      split_ifs <;> simp <;> omega
    · have hdw' : d = ω.widthZ := by omega
      have eN : (maxContent D + 1 - minContent D) * ω.period + d = (span (ω.compose D) : ℤ) := by
        rw [hNF, hdw']
      rw [eN, Yw_span hsF, sY, ite_eq_right (show ¬ (d < ω.widthZ ∧ minContent D + 1 ≤ J) by omega),
        ite_eq_right (show ¬ (d - 1 < τ) by omega), hdw', hlw]
      simp
  · by_cases hdw : d < ω.widthZ
    · have ht1 : 1 ≤ (maxContent D + 1 - minContent D) * ω.period + d := by omega
      have ht2 : (maxContent D + 1 - minContent D) * ω.period + d < span (ω.compose D) := by
        rw [hNF]; omega
      obtain ⟨-, tX⟩ := WA ht1 ht2
      rw [tX, sX, ec, HT (by omega) (by omega), HT (by omega) hdw, hoff1.2,
        (hoff d (by omega) (by omega)).2]
      split_ifs <;> omega
    · have hdw' : d = ω.widthZ := by omega
      have eN : (maxContent D + 1 - minContent D) * ω.period + d = (span (ω.compose D) : ℤ) := by
        rw [hNF, hdw']
      rw [eN, Xw_span hsF, sX, ite_eq_right (show d ≠ τ by omega)]
      have h3 := hoff1.2
      have e2 : ω.dHi (d - 1) = ω.hi (d - 1 + ω.period) - ω.rowShift - ω.hi (d - 1) := rfl
      rw [ite_eq_left (show τ ≤ d - 1 by omega)] at h3
      obtain ⟨⟨-, -, hdHw⟩, -⟩ := (ord_E_facts hl (not_mixed hca)).2.1 hT
      rw [← hdw'] at hdHw
      linarith

end CapFrame

end SkewRibbonPeriod
