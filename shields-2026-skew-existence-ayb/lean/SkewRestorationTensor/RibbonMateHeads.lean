/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonMateHeads.lean (cited tensor)
import SkewRestorationTensor.RibbonBlockBridge
import SkewRestorationTensor.HeadInclusion
import SkewRestorationTensor.ClosedPath

/-! # Actual ribbon head observations -/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon PowerSeries
open scoped Matrix

/-- The head block is read on the actual proper projection. -/
noncomputable def ribbonActualHead {n : ℕ} (P : Profile n) (p w i : ℕ) :
    ClosedPath.Block LambdaField w :=
  blk (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    (i * p) (i * p) (w + 1)

/-- The initial head has a zero scalar row; it must not be identified with
a full internal head row. -/
theorem ribbon_initial_head_row_zero {n : ℕ} (P : Profile n) (p w : ℕ)
    (j : Fin (w + 1)) :
    ribbonActualHead P p w 0 0 j = 0 := by
  let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
  have hzero : ∀ j, Q 0 j = 0 := padded_projection_row_zero _ _ _ _
    (Prof.isPaddedInverse_properPaddedInverse P) (Prof.properPadded_zero_notMem P)
    constantCoeff_jtSeries
  change ext Q (0 * p + 0) (0 * p + j.val) = 0
  simp only [Nat.zero_mul, zero_add]
  by_cases h : j.val ≤ Prof.span P
  · simpa using (ext_fin Q 0 ⟨j.val, by omega⟩).trans (hzero _)
  · exact ext_of_ge_right Q (by omega) 0

/-- Every physical head has the same paired observation on Schur mates. -/
theorem ribbon_head_pair_eq {n n' : ℕ} (P : Profile n) (Q : Profile n')
    (hs : P.schur = Q.schur) (p w i : ℕ) :
    ribbonActualHead P p w i + ribbonActualHead P.rotate p w i =
      ribbonActualHead Q p w i + ribbonActualHead Q.rotate p w i := by
  exact paired_proper_blocks_eq P Q hs (i * p) (i * p) (w + 1)

/-- The paired head observation is an equality of the actual source and mate
boards, including both half-turn readings. -/
theorem ribbon_mate_paired_heads {F H : Diagram} {p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hS : cellSchur F = cellSchur H) (i : ℕ) :
    ribbonActualHead (cellProfile F).2 p w i +
        ribbonActualHead (cellProfile (rotate F)).2 p w i =
      ribbonActualHead (cellProfile H).2 p w i +
        ribbonActualHead (cellProfile (rotate H)).2 p w i := by
  have hs : (cellProfile F).2.schur = (cellProfile H).2.schur := by
    rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH]
    exact hS
  rw [cellProfile_rotate hF, cellProfile_rotate hH]
  exact ribbon_head_pair_eq _ _ hs p w i

/-- In particular, the paired spanning-head corner is observed at each index. -/
theorem ribbon_mate_paired_head_corners {F H : Diagram} {p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hS : cellSchur F = cellSchur H) (i : ℕ) :
    ribbonActualHead (cellProfile F).2 p w i 0 (Fin.last w) +
        ribbonActualHead (cellProfile (rotate F)).2 p w i 0 (Fin.last w) =
      ribbonActualHead (cellProfile H).2 p w i 0 (Fin.last w) +
        ribbonActualHead (cellProfile (rotate H)).2 p w i 0 (Fin.last w) := by
  have h := congrArg (fun A : ClosedPath.Block LambdaField w => A 0 (Fin.last w))
    (ribbon_mate_paired_heads (p := p) (w := w) hF hH hS i)
  simpa only [Matrix.add_apply] using h

/-- A zero or terminal corner obeys the Riccati equation in its top letter. -/
theorem zero_or_terminal_corner_derivative {m : ℕ} (hm : 0 < m) {v : LambdaField}
    (hv : v = 0 ∨ IsTerminalCorner m v) :
    extendDer (letterDer m) v = -(v ^ 2) := by
  rcases hv with rfl | ⟨n, P, hP, rfl⟩
  · simp
  · have hd : extendDer (letterDer m)
        (coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) = 1 :=
      hP ▸ proper_terminal_top_derivative P (hP.symm ▸ hm)
    have hn : coeff (Prof.span P)
        (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ≠ 0 := by
      rw [← borderChi_eq_coeff]
      exact Prof.borderChi_properPaddedInverse_ne_zero P
    let : Algebra ℤ LambdaField := Ring.toIntAlgebra LambdaField
    have he := (extendDer (letterDer m)).leibniz_of_mul_eq_one
      (inv_mul_cancel₀ hn)
    rw [hd] at he
    simpa using he

/-- Two unordered pairs of zero-or-corner values are determined by their sum.
The top-letter derivative supplies the second symmetric function. -/
theorem zero_or_terminal_corners_unique {m : ℕ} (hm : 0 < m)
    {a b c d : LambdaField}
    (ha : a = 0 ∨ IsTerminalCorner m a) (hb : b = 0 ∨ IsTerminalCorner m b)
    (hc : c = 0 ∨ IsTerminalCorner m c) (hd : d = 0 ∨ IsTerminalCorner m d)
    (hs : a + b = c + d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hder := congrArg (extendDer (letterDer m)) hs
  rw [map_add, map_add, zero_or_terminal_corner_derivative hm ha,
    zero_or_terminal_corner_derivative hm hb, zero_or_terminal_corner_derivative hm hc,
    zero_or_terminal_corner_derivative hm hd] at hder
  have hsq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by linear_combination -hder
  have hp2 : (2 : LambdaField) * (a * b - c * d) = 0 := by
    linear_combination (a + b + c + d) * hs - hsq
  have hp : a * b = c * d := by
    have := (mul_eq_zero.mp hp2).resolve_left (by norm_num)
    exact sub_eq_zero.mp this
  have hroot : (a - c) * (a - d) = 0 := by
    linear_combination a * hs - hp
  rcases mul_eq_zero.mp hroot with h | h
  · left
    have hac := sub_eq_zero.mp h
    exact ⟨hac, by rw [hac] at hs; exact add_left_cancel hs⟩
  · right
    have had := sub_eq_zero.mp h
    refine ⟨had, ?_⟩
    rw [had] at hs
    have : d + b = d + c := by simpa only [add_comm c d] using hs
    exact add_left_cancel this

set_option maxHeartbeats 800000 in
-- The local interval gauges and corner inverse are elaborated together.
/-- At an interval isolated by cuts, its spanning upper entry is either zero
or the reciprocal terminal monic of a component of the full interval span. -/
theorem proper_cut_spanning_corner {n a w : ℕ} (P : Profile n)
    (ha : 0 < a) (hw : 0 < w) (hb : a + w < Prof.span P)
    (hleft : heightB P.cells (a - 1) = 1) (hright : heightB P.cells (a + w) = 1) :
    let r : Fin (Prof.span P + 1) := ⟨a, by omega⟩
    let c : Fin (Prof.span P + 1) := ⟨a + w, by omega⟩
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    Q r c = 0 ∨ IsTerminalCorner w (Q r c) := by
  let r : Fin (Prof.span P + 1) := ⟨a, by omega⟩
  let c : Fin (Prof.span P + 1) := ⟨a + w, by omega⟩
  let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
  change Q r c = 0 ∨ IsTerminalCorner w (Q r c)
  by_cases hz : Q r c = 0
  · exact Or.inl hz
  · right
    have hf : ∀ i j : Fin (Prof.span P + 1), (i : ℕ) ≤ a → a < (j : ℕ) →
        (c : ℕ) - r < (j : ℕ) - i → Q i j = 0 := by
      intro i j hi hj hfar
      by_cases hil : (i : ℕ) < a
      · exact proper_proj_crossing_zero P (p := a - 1) (by omega) hleft
          (by omega) (by omega)
      · have hjr : a + w < (j : ℕ) := by
          change a + w - a < (j : ℕ) - i at hfar
          omega
        exact proper_proj_crossing_zero P hb hright (by omega) hjr
    have hc := proper_projection_corner_of_component_law (proper_component_corner_law P)
      (r := r) (c := c) (p := a) (by change a ≤ a; omega) (by change a < a + w; omega)
      hz hf
    simpa [r, c] using hc

/-- The spanning corner of a cut head on a connected diagram has the same
zero-or-terminal form. -/
theorem diagram_cut_spanning_corner {B : Diagram} {a w : ℕ}
    (hB : IsConnectedSkew B) (ha : 0 < a) (hw : 0 < w) (hb : a + w < span B)
    (hleft : heightB B (a - 1) = 1) (hright : heightB B (a + w) = 1) :
    let Q := projOp (Prof.span (cellProfile B).2)
      (Prof.properPaddedInverse (cellProfile B).2) jtSeries
    ext Q a (a + w) = 0 ∨ IsTerminalCorner w (ext Q a (a + w)) := by
  let P := (cellProfile B).2
  have hs : Prof.span P = span B := diagram_profile_operator_span B hB
  have hleft' : heightB P.cells (a - 1) = 1 := by
    rw [diagram_profile_height B hB]; exact hleft
  have hright' : heightB P.cells (a + w) = 1 := by
    rw [diagram_profile_height B hB]; exact hright
  have h := proper_cut_spanning_corner P ha hw (by omega) hleft' hright'
  change (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      ⟨a, by omega⟩ ⟨a + w, by omega⟩ = 0 ∨
    IsTerminalCorner w ((projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      ⟨a, by omega⟩ ⟨a + w, by omega⟩) at h
  change ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a (a + w) = 0 ∨
    IsTerminalCorner w (ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries) a (a + w))
  rw [ext_fin _ ⟨a, by omega⟩ ⟨a + w, by omega⟩]
  exact h

set_option maxHeartbeats 800000 in
-- The two finite profile indices are transported through both cuts.
/-- At every positive internal index, the two actual mate corner values form
the same unordered pair as the source corner values. -/
theorem ribbon_mate_internal_corner_unordered {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hw : 0 < χ.ω.width) (i : ℕ) (hi0 : 0 < i) (hi : i < span χ.D) :
    let a := ribbonActualHead (cellProfile F).2 p χ.ω.width i 0 (Fin.last χ.ω.width)
    let b := ribbonActualHead (cellProfile (rotate F)).2 p χ.ω.width i 0 (Fin.last χ.ω.width)
    let c := ribbonActualHead (cellProfile H).2 p χ.ω.width i 0 (Fin.last χ.ω.width)
    let d := ribbonActualHead (cellProfile (rotate H)).2 p χ.ω.width i 0 (Fin.last χ.ω.width)
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let M := span χ.D
  let w := χ.ω.width
  have hp0 : 0 < p := by
    have := (chart_numerics hp.symm hχ).2.2.2.1
    omega
  have hsF : span F = M * p + w :=
    (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have hsH : span H = M * p + w :=
    (span_eq_of_cellSchur_eq hF hH hS).symm.trans hsF
  have hsmall : i * p + w < M * p + w := by
    have hiM : i < M := hi
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hiM hp0) w
  have hprev : i - 1 < span χ.D := by omega
  have hprev' : i - 1 + 1 = i := Nat.sub_add_cancel (by omega)
  have cutsF := ribbon_band_cut_transfer hF hF rfl hχ hch hp ribbon i hi
  have prevF := ribbon_band_cut_transfer hF hF rfl hχ hch hp ribbon (i - 1) hprev
  have cutsH := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
  have prevH := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon (i - 1) hprev
  rw [hprev'] at prevF prevH
  have localCorner (B : Diagram) (hB : IsConnectedSkew B)
      (hs : span B = M * p + w)
      (hl : heightB B (i * p - 1) = 1)
      (hr : heightB B (i * p + w) = 1) :
      let x := ribbonActualHead (cellProfile B).2 p w i 0 (Fin.last w)
      x = 0 ∨ IsTerminalCorner w x := by
    have he := diagram_cut_spanning_corner hB (a := i * p) (w := w)
      (Nat.mul_pos hi0 hp0) hw (by rw [hs]; exact hsmall) hl hr
    simpa [ribbonActualHead, SkewRestorationClock.Operators.blk] using he
  have ha := localCorner F hF hsF prevF.2.1 cutsF.1.1
  have hb := localCorner (rotate F) (isConnectedSkew_rotate hF)
    (by rw [span_rotate]; exact hsF) prevF.2.2 cutsF.1.2
  have hc := localCorner H hH hsH prevH.2.1 cutsH.1.1
  have hd := localCorner (rotate H) (isConnectedSkew_rotate hH)
    (by rw [span_rotate]; exact hsH) prevH.2.2 cutsH.1.2
  exact zero_or_terminal_corners_unique hw ha hb hc hd
    (ribbon_mate_paired_head_corners (p := p) (w := w) hF hH hS i)

set_option maxHeartbeats 800000 in
-- The head flag test compares the local and full finite indices.
/-- A repeated actual upper head, together with the transferred cuts, gives the
mate's head support inclusion at every internal copy. -/
theorem ribbon_mate_internal_head_of_rows {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (i : ℕ) (hi : i < span χ.D)
    (rows : ∀ r c : Fin (χ.ω.width + 1), 0 < r.val → r ≤ c →
      ribbonActualHead (cellProfile H).2 p χ.ω.width i r c =
        ribbonActualHead (cellProfile H).2 p χ.ω.width 0 r c) :
    ∀ l r, r ≤ χ.ω.width →
      support (wordX H) (wordY H) l (i * p + r) ≤
        support (wordX H) (wordY H) l r := by
  let P := (cellProfile H).2
  let w := χ.ω.width
  have hM := (chart_numerics hp.symm hχ).2.2.1
  have hw := (chart_numerics hp.symm hχ).2.2.2.1
  have hspan := (diagram_profile_operator_span H hH).trans
    ((span_eq_of_cellSchur_eq hF hH hS).symm.trans
      (chart_numerics_of_isChartOf hp.symm hχ hch).1)
  change Prof.span P = span χ.D * p + w at hspan
  have hm := Nat.mul_le_mul_right p (show i + 1 ≤ span χ.D by omega)
  rw [Nat.add_mul, one_mul] at hm
  have hcut := (ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi).1.1
  have hcut0 := (ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon 0 (by omega)).1.1
  have hc : heightB P.cells (i * p + w) = 1 := by
    rw [diagram_profile_height H hH]; exact hcut
  have hc0 : heightB P.cells w = 1 := by
    rw [diagram_profile_height H hH]; simpa using hcut0
  have hh := proper_cut_head_support_le P (a := i * p) (w := w) (by omega) (by omega) hc0 hc
    (by
      dsimp only
      intro r hr0 hrw c hlo hhi
      let r' : Fin (w + 1) := ⟨r.val, by omega⟩
      let c' : Fin (w + 1) := ⟨c.val - i * p, by omega⟩
      have hrc : r' ≤ c' := by change r.val ≤ c.val - i * p; omega
      have he := rows r' c' hr0 hrc
      dsimp [ribbonActualHead, SkewRestorationClock.Operators.blk, r', c'] at he
      simp only [Nat.zero_mul, zero_add, Nat.add_sub_of_le (by omega : i * p ≤ c.val)] at he
      change ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
        (i * p + r.val) c.val = ext (projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
        r.val (c.val - i * p) at he
      rw [ext_fin _ ⟨i * p + r.val, by omega⟩ c,
        ext_fin _ r ⟨c.val - i * p, by omega⟩] at he
      exact he)
  intro l r hr
  have h := hh l r hr
  have hwords := diagram_profile_words H hH (i * p + r)
  have hwords0 := diagram_profile_words H hH r
  change support (wordX (cellProfile H).2.cells) (wordY (cellProfile H).2.cells) l (i * p + r) ≤
    support (wordX (cellProfile H).2.cells) (wordY (cellProfile H).2.cells) l r at h
  cases l <;> simpa [support, hwords.1, hwords.2, hwords0.1, hwords0.2] using h

set_option maxHeartbeats 800000 in
-- Transporting the turned head requires both dependent profile coordinates.
/-- The two internal head observations bound the terminal cap by the initial
head. The second observation is taken in the turned reading. -/
theorem ribbon_mate_cap_head_of_rows {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (forward : ∀ r c : Fin (χ.ω.width + 1), 0 < r.val → r ≤ c →
      ribbonActualHead (cellProfile H).2 p χ.ω.width 1 r c =
        ribbonActualHead (cellProfile H).2 p χ.ω.width 0 r c)
    (turned : ∀ r c : Fin (χ.ω.width + 1), 0 < r.val → r ≤ c →
      ribbonActualHead (cellProfile (rotate H)).2 p χ.ω.width (span χ.D - 1) r c =
        ribbonActualHead (cellProfile (rotate H)).2 p χ.ω.width 0 r c) :
    ∀ l r, r ≤ χ.ω.width →
      support (wordX H) (wordY H) l (span χ.D * p + r) ≤
        support (wordX H) (wordY H) l r := by
  let M := span χ.D
  let w := χ.ω.width
  have hM : 2 ≤ M := (chart_numerics hp.symm hχ).2.2.1
  have hw : w < p := (chart_numerics hp.symm hχ).2.2.2.1
  have hspan : span H = M * p + w :=
    (span_eq_of_cellSchur_eq hF hH hS).symm.trans
      (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have hSr : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  have hpr : χ.rotate.period = p := chart_turn_period hp
  have hwr : χ.rotate.ω.width = w := by
    change χ.ω.rotate.width = w
    exact MarkedInner.width_rotate χ.ω
  have hMr : span χ.rotate.D = M := by
    change span (rotate χ.D) = M
    exact span_rotate
  have hribbon : ∀ j, j < span χ.rotate.D → heightB χ.rotate.D j = 1 := by
    intro j hj
    change j < span (rotate χ.D) at hj
    rw [span_rotate] at hj
    change heightB (rotate χ.D) j = 1
    rw [heightB_rotate_reflect hχ.1 hj]
    exact ribbon _ (by omega)
  have ht : ∀ r c : Fin (χ.rotate.ω.width + 1), 0 < r.val → r ≤ c →
      ribbonActualHead (cellProfile (rotate H)).2 p χ.rotate.ω.width (M - 1) r c =
        ribbonActualHead (cellProfile (rotate H)).2 p χ.rotate.ω.width 0 r c := by
    rw [hwr]
    exact turned
  have hf := ribbon_mate_internal_head_of_rows hF hH hS hχ hch hp ribbon 1 (by omega) forward
  have hb := ribbon_mate_internal_head_of_rows (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hH) hSr hχ.rotate (TwoRoots.chart_rotate hχ hch) hpr
    hribbon (M - 1) (by rw [hMr]; omega) ht
  intro l r hr
  change support (wordX H) (wordY H) l (M * p + r) ≤
    support (wordX H) (wordY H) l r
  have hstep := hf l r hr
  simp only [one_mul] at hstep
  have hmul : p ≤ M * p := by
    simpa using Nat.mul_le_mul_right p (show 1 ≤ M by omega)
  have hback := hb l.swap (w - r) (by rw [hwr]; omega)
  have hn : (M - 1) * p + (w - r) = span H - (p + r) := by
    rw [hspan]
    have he : (M - 1) * p + p = M * p := by
      calc
        (M - 1) * p + p = ((M - 1) + 1) * p := by simp [Nat.add_mul]
        _ = M * p := by rw [Nat.sub_add_cancel (by omega : 1 ≤ M)]
    omega
  have hn0 : w - r = span H - (M * p + r) := by rw [hspan]; omega
  rw [hn, hn0, support_rotate_complement hH l (by rw [hspan]; omega),
    support_rotate_complement hH l (by rw [hspan]; omega)] at hback
  exact le_trans (by omega) hstep

set_option maxHeartbeats 800000 in
-- The quotient and remainder indices are matched to the two physical heads.
/-- Internal upper-row observations in both readings give the complete mate
head inclusion, including the terminal cap. -/
theorem ribbon_mate_head_of_rows {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (forward : ∀ i, i < span χ.D → ∀ r c : Fin (χ.ω.width + 1), 0 < r.val → r ≤ c →
      ribbonActualHead (cellProfile H).2 p χ.ω.width i r c =
        ribbonActualHead (cellProfile H).2 p χ.ω.width 0 r c)
    (turned : ∀ r c : Fin (χ.ω.width + 1), 0 < r.val → r ≤ c →
      ribbonActualHead (cellProfile (rotate H)).2 p χ.ω.width (span χ.D - 1) r c =
        ribbonActualHead (cellProfile (rotate H)).2 p χ.ω.width 0 r c) :
    ∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
      support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p) := by
  let M := span χ.D
  let w := χ.ω.width
  have hM : 2 ≤ M := (chart_numerics hp.symm hχ).2.2.1
  have hw : w < p := (chart_numerics hp.symm hχ).2.2.2.1
  have hp0 : 0 < p := by omega
  have hspan : span H = M * p + w :=
    (span_eq_of_cellSchur_eq hF hH hS).symm.trans
      (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have hcap := ribbon_mate_cap_head_of_rows hF hH hS hχ hch hp ribbon
    (forward 1 (by omega)) turned
  intro l k hk hr
  have hk' : k < (M + 1) * p := by rw [Nat.add_mul, one_mul]; omega
  have hi : k / p < M + 1 := (Nat.div_lt_iff_lt_mul hp0).2 hk'
  have hsplit : k / p * p + k % p = k := by
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div k p
  by_cases h : k / p < M
  · have he := ribbon_mate_internal_head_of_rows hF hH hS hχ hch hp ribbon
      (k / p) h (forward (k / p) h) l (k % p) hr
    rwa [hsplit] at he
  · have he : k / p = M := by omega
    have hc := hcap l (k % p) hr
    change support (wordX H) (wordY H) l (M * p + k % p) ≤ _ at hc
    rw [← he, hsplit] at hc
    exact hc

end SkewRestorationTensor
