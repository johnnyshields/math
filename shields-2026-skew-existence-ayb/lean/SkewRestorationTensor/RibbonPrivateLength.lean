/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonPrivateLength.lean (cited tensor)
import SkewRestorationTensor.RibbonPrivateCount
import SkewRestorationClock.Ribbon.Homog.Hrank

/-!
# Directed private words of the mate at arbitrary private length

Formalizes the private-count step of `lem:ribbon`: for a proper legal chart of pitch `p` and
width `w` with ribbon outer and a connected Schur mate `H` of the parent, the closed words of `H`
repeat on every private interval `[i p + w + 1, i p + p - 1]`, in each of the two readings, for
every private length `p - w - 1`.  The individual end counts of every irreducible color, with the
unit colors, come from the pole-threshold estimate of the copied
`SkewRestorationClock.Ribbon.Homog.chart_private_words_of_rank`.  The weak increasing pairing and
the two cuts in every reading are manufactured there on the actual proper padded inverse of the
source.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewRestorationClock.Operators

/-- Stationarity from one private interval to the next chains back to the first interval. -/
theorem words_chain_of_stationary {B : Diagram} {p w M : ℕ}
    (hstat : ∀ i, i + 1 < M → ∀ x, x < p - w - 1 →
      wordX B (w + 1 + (i + 1) * p + x) = wordX B (w + 1 + i * p + x) ∧
        wordY B (w + 1 + (i + 1) * p + x) = wordY B (w + 1 + i * p + x)) :
    ∀ j, j < M → ∀ x, x < p - w - 1 →
      wordX B (w + 1 + j * p + x) = wordX B (w + 1 + x) ∧
        wordY B (w + 1 + j * p + x) = wordY B (w + 1 + x) := by
  intro j
  induction j with
  | zero => intro _ x _; simp
  | succ j ih =>
    intro hj x hx
    have h1 := hstat j hj x hx
    have h2 := ih (by omega) x hx
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Stationary private words of a diagram whose closed words repeat from one private interval to
the next give the directed support observation at every private position. -/
theorem private_repeat_of_stationary {B : Diagram} {p w M : ℕ} (hp : 0 < p)
    (hspan : span B = M * p + w)
    (hstat : ∀ i, i + 1 < M → ∀ x, x < p - w - 1 →
      wordX B (w + 1 + (i + 1) * p + x) = wordX B (w + 1 + i * p + x) ∧
        wordY B (w + 1 + (i + 1) * p + x) = wordY B (w + 1 + i * p + x)) :
    ∀ l k, k ≤ span B → w < k % p →
      support (wordX B) (wordY B) l k = support (wordX B) (wordY B) l (k % p) := by
  intro l k hk hr
  have hrp := Nat.mod_lt k hp
  have key := words_chain_of_stationary hstat
  have hdm := Nat.div_add_mod k p
  have hi : k / p < M := by
    by_contra hh
    have hm : M ≤ k / p := by omega
    have hmul := Nat.mul_le_mul_right p hm
    nlinarith [Nat.mul_comm p (k / p)]
  have e := key (k / p) hi (k % p - (w + 1)) (by omega)
  have e1 : w + 1 + k / p * p + (k % p - (w + 1)) = k := by
    have := Nat.mul_comm p (k / p)
    omega
  have e0 : w + 1 + (k % p - (w + 1)) = k % p := by omega
  rw [e1, e0] at e
  cases l <;> simp only [support]
  · rw [e.1]
  · exact e.2

/-- Both closed words of a single-row diagram vanish strictly inside its span. -/
theorem words_zero_of_single_row {B : Diagram} (hB : IsConnectedSkew B)
    (h0 : (cellProfile B).1 = 0) {k : ℕ} (hk0 : 0 < k) (hk : k < span B) :
    wordX B k = 0 ∧ wordY B k = 0 := by
  have hw := diagram_profile_words B hB k
  have hs := diagram_profile_operator_span B hB
  rw [← hw.1, ← hw.2]
  revert hw hs
  generalize cellProfile B = c at h0 ⊢
  obtain ⟨n, P⟩ := c
  change n = 0 at h0
  subst h0
  intro hw hs
  have hx : (P.xi 0).toNat = span B := hs
  rw [Prof.wordX_cells, Prof.wordY_cells]
  have h1 : ¬ ∃ i : Fin 1, P.xi i = k := by
    rintro ⟨i, hi⟩
    have : i = 0 := Subsingleton.elim _ _
    subst this
    have := P.xi_pos 0
    omega
  have h2 : ¬ ∃ i : Fin 1, P.zeta i = k := by
    rintro ⟨i, hi⟩
    have : i = Fin.last 0 := Subsingleton.elim _ _
    subst this
    rw [P.zeta_last] at hi
    omega
  simp [h1, h2]

/-- On the actual chart, the closed words of every connected Schur mate repeat from each private
interval to the next, for a ribbon outer, when the parent has at least two rows. -/
theorem ribbon_mate_private_words_stationary_of_rows {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) (hrows : (cellProfile F).1 ≠ 0) :
    ∀ i, i + 1 < span χ.D → ∀ x, x < p - χ.ω.width - 1 →
      wordX H (χ.ω.width + 1 + (i + 1) * p + x) = wordX H (χ.ω.width + 1 + i * p + x) ∧
        wordY H (χ.ω.width + 1 + (i + 1) * p + x) = wordY H (χ.ω.width + 1 + i * p + x) := by
  classical
  intro i hi x hx
  have hχ' : IsProperLegalOfPitch χ p := ⟨hχ, hp⟩
  have hD : Ribbon.IsRibbon χ.D := ⟨hχ.1, fun k hk => ribbon k hk⟩
  have hw2 : χ.ω.width + 2 ≤ p := by omega
  obtain ⟨v, hv⟩ := hF.exists_translate_cells
  revert hv hrows
  generalize cellProfile F = c
  obtain ⟨n, P⟩ := c
  intro hrows hv
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by change n ≠ 0 at hrows; omega⟩
  have hv' : F = translate v P.cells := hv
  obtain ⟨PH, v', hHeq, hPS⟩ := Ribbon.exists_mate_profile P v hv' hH hS.symm
  have hpad := Prof.isPaddedInverse_properPaddedInverse P
  obtain ⟨e, he⟩ := Ribbon.exists_sorted_pairing (Ribbon.padded_card_eq hpad)
  have hweak := Ribbon.padded_col_le_row hpad e he
  have key := Ribbon.Homog.chart_private_words_of_rank hχ' hch hD P PH v hv' hPS hw2
    (L := p - χ.ω.width - 2) (M' := span χ.D - 1) (by omega) (by omega) e he hweak i
    (by omega) x (by omega)
  have tx : ∀ k, wordX H k = wordX PH.cells k := fun k => by
    rw [hHeq]; exact SkewRestorationClock.Operators.wordX_translate v' PH.isConnectedSkew_cells k
  have ty : ∀ k, wordY H k = wordY PH.cells k := fun k => by
    rw [hHeq]; exact SkewRestorationClock.Operators.wordY_translate v' PH.isConnectedSkew_cells k
  rw [tx, tx, ty, ty]
  exact key

/-- The closed words of every connected Schur mate repeat from each private interval to the next,
for a ribbon outer, at every private length.  A single-row parent has no nonzero word strictly
inside its span. -/
theorem ribbon_mate_private_words_stationary {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    ∀ i, i + 1 < span χ.D → ∀ x, x < p - χ.ω.width - 1 →
      wordX H (χ.ω.width + 1 + (i + 1) * p + x) = wordX H (χ.ω.width + 1 + i * p + x) ∧
        wordY H (χ.ω.width + 1 + (i + 1) * p + x) = wordY H (χ.ω.width + 1 + i * p + x) := by
  by_cases hrows : (cellProfile F).1 = 0
  · intro i hi x hx
    have hH0 : (cellProfile H).1 = 0 :=
      (cellProfile_fst_eq_of_cellSchur_eq hH hF hS.symm).trans hrows
    have hn := chart_numerics hp.symm hχ
    have hspan : span H = span χ.D * p + χ.ω.width :=
      (span_eq_of_cellSchur_eq hF hH hS).symm.trans
        (chart_numerics_of_isChartOf hp.symm hχ hch).1
    have hwp : χ.ω.width < p := hn.2.2.2.1
    have hle := Nat.mul_le_mul_right p (show i + 2 ≤ span χ.D by omega)
    have e1 : (i + 1) * p = i * p + p := by ring
    have e2 : (i + 2) * p = i * p + 2 * p := by ring
    rw [e2] at hle
    have a1 := words_zero_of_single_row hH hH0
      (k := χ.ω.width + 1 + (i + 1) * p + x) (by omega) (by rw [hspan]; omega)
    have a0 := words_zero_of_single_row hH hH0
      (k := χ.ω.width + 1 + i * p + x) (by omega) (by rw [hspan]; omega)
    exact ⟨a1.1.trans a0.1.symm, a1.2.trans a0.2.symm⟩
  · exact ribbon_mate_private_words_stationary_of_rows hF hH hS hχ hch hp ribbon hrows

/-- **Directed private repeat of the mate at arbitrary private length.**  For a proper legal chart
with ribbon outer and every connected Schur mate `H` of the parent, the support of both words of
`H` at a private position equals the support at its residue, in each of the two readings. -/
theorem ribbon_mate_private_repeat {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    (∀ l k, k ≤ span H → χ.ω.width < k % p →
      support (wordX H) (wordY H) l k = support (wordX H) (wordY H) l (k % p)) ∧
    (∀ l k, k ≤ span (rotate H) → χ.ω.width < k % p →
      support (wordX (rotate H)) (wordY (rotate H)) l k =
        support (wordX (rotate H)) (wordY (rotate H)) l (k % p)) := by
  have hn := chart_numerics hp.symm hχ
  have hpos : 0 < p := by omega
  have hpr : χ.rotate.period = p := chart_turn_period hp
  have hwr : χ.rotate.ω.width = χ.ω.width := MarkedInner.width_rotate _
  have spanR : span χ.rotate.D = span χ.D := span_rotate
  have ribbonR (j : ℕ) (hj : j < span χ.rotate.D) : heightB χ.rotate.D j = 1 := by
    rw [spanR] at hj
    change heightB (rotate χ.D) j = 1
    rw [heightB_rotate_reflect hχ.1 hj]
    exact ribbon _ (by omega)
  have eqR : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  have stat := ribbon_mate_private_words_stationary hF hH hS hχ hch hp ribbon
  have statR := ribbon_mate_private_words_stationary (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hH) eqR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpr ribbonR
  have spanH : span H = span χ.D * p + χ.ω.width :=
    (span_eq_of_cellSchur_eq hF hH hS).symm.trans
        (chart_numerics_of_isChartOf hp.symm hχ hch).1
  refine ⟨private_repeat_of_stationary hpos spanH stat, ?_⟩
  refine private_repeat_of_stationary (M := span χ.D) hpos (by rw [span_rotate]; exact spanH) ?_
  intro i hi x hx
  have := statR i (by rw [spanR]; exact hi) x (by rw [hwr]; exact hx)
  rwa [hwr] at this

/-- **Two slots from the head inclusions alone.**  For a proper legal chart with ribbon outer, the
private-interval observations of both readings hold at every private length, so the two directed
head inclusions on the initial phases `k % p ≤ w` bound the varying residues of every connected
Schur mate by two.  The head inclusions are inputs here; this module does not produce them. -/
theorem ribbon_mate_two_slots_of_head_inclusions {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (head : ∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
      support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p))
    (headR : ∀ l k, k ≤ span (rotate H) → k % p ≤ χ.ω.width →
      support (wordX (rotate H)) (wordY (rotate H)) l k ≤
        support (wordX (rotate H)) (wordY (rotate H)) l (k % p)) :
    (diagramVariesSet H p).card ≤ 2 := by
  obtain ⟨priv, privR⟩ := ribbon_mate_private_repeat hF hH hS hχ hch hp ribbon
  exact ribbon_mate_two_slots_of_band_readouts hF hH hS hχ hch hp ribbon ⟨head, priv⟩
    ⟨headR, privR⟩

/-- The actual private projection blocks of the mate are stationary in the plus reading: every copy
equals the first.  Each block is the gauged proper block of the mate on its own private interval
and no sum with the opposite reading is used. -/
theorem ribbon_mate_private_blocks_stationary_plus {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    let Q := (cellProfile H).2
    ∀ i < span χ.D,
      blk (projOp (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries)
          (i * p + χ.ω.width + 1) (i * p + χ.ω.width + 1) (p - χ.ω.width - 1) =
        blk (projOp (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries)
          (χ.ω.width + 1) (χ.ω.width + 1) (p - χ.ω.width - 1) := by
  intro Q i hi
  let w := χ.ω.width
  let ℓ := p - w - 1
  have hn := chart_numerics hp.symm hχ
  have hw : w < p := hn.2.2.2.1
  have hM := hn.2.2.1
  by_cases hℓ : ℓ = 0
  · ext j k
    have := j.isLt
    omega
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
  have hspan : Prof.span Q = span χ.D * p + w := by
    rw [diagram_profile_operator_span H hH, ← span_eq_of_cellSchur_eq hF hH hS,
      (chart_numerics_of_isChartOf hp.symm hχ hch).1]
  have hle := Nat.mul_le_mul_right p (show i + 1 ≤ span χ.D by omega)
  rw [Nat.add_mul, one_mul] at hle
  have hle0 := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega)
  rw [one_mul] at hle0
  have hfit : i * p + w + 1 + ℓ ≤ Prof.span Q := by dsimp [ℓ]; omega
  have hfit0 : w + 1 + ℓ ≤ Prof.span Q := by dsimp [ℓ]; omega
  have cuts := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon i hi
  have cuts0 := ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon 0 (by omega)
  simp only [zero_mul, zero_add, one_mul] at cuts0
  have h₁ : heightB Q.cells (i * p + w + 1 - 1) = 1 := by
    rw [Nat.add_sub_cancel]
    exact (diagram_profile_height H hH _).trans cuts.1.1
  have h₂ : heightB Q.cells (i * p + w + 1 + ℓ - 1) = 1 := by
    rw [show i * p + w + 1 + ℓ - 1 = (i + 1) * p - 1 by
      rw [Nat.add_mul, one_mul]; dsimp [ℓ]; omega]
    exact (diagram_profile_height H hH _).trans cuts.2.1
  have h₁₀ : heightB Q.cells (w + 1 - 1) = 1 := by
    rw [Nat.add_sub_cancel]
    exact (diagram_profile_height H hH _).trans cuts0.1.1
  have h₂₀ : heightB Q.cells (w + 1 + ℓ - 1) = 1 := by
    rw [show w + 1 + ℓ - 1 = p - 1 by dsimp [ℓ]; omega]
    exact (diagram_profile_height H hH _).trans cuts0.2.1
  have chain := words_chain_of_stationary
    (ribbon_mate_private_words_stationary hF hH hS hχ hch hp ribbon)
  have words (r : ℕ) (hr : r < ℓ) :
      wordX Q.cells (i * p + w + 1 + r) = wordX Q.cells (w + 1 + r) ∧
        wordY Q.cells (i * p + w + 1 + r) = wordY Q.cells (w + 1 + r) := by
    have h := chain i hi r hr
    obtain ⟨hX, hY⟩ := diagram_profile_words H hH (i * p + w + 1 + r)
    obtain ⟨hX', hY'⟩ := diagram_profile_words H hH (w + 1 + r)
    have e : w + 1 + i * p + r = i * p + w + 1 + r := by omega
    rw [e] at h
    exact ⟨hX.trans (h.1.trans hX'.symm), hY.trans (h.2.trans hY'.symm)⟩
  have he := proper_cut_blocks_eq_of_words Q (by omega) (by omega) hℓpos hfit hfit0 h₁ h₂ h₁₀ h₂₀
    words
  ext j k
  have e1 := he j k
  have hℓ' : 0 < ℓ := hℓpos
  change SkewRestorationClock.Operators.ext (projOp (Prof.span Q) (Prof.properPaddedInverse Q)
      jtSeries) (i * p + w + 1 + j.val) (i * p + w + 1 + k.val) =
    SkewRestorationClock.Operators.ext (projOp (Prof.span Q) (Prof.properPaddedInverse Q)
      jtSeries) (w + 1 + j.val) (w + 1 + k.val)
  exact (ext_fin _ ⟨i * p + w + 1 + j.val, by omega⟩ ⟨i * p + w + 1 + k.val, by omega⟩).trans
    (e1.trans (ext_fin _ ⟨w + 1 + j.val, by omega⟩ ⟨w + 1 + k.val, by omega⟩).symm)

/-- **The actual private projection blocks of the mate, in both readings, are stationary
individually.**  Each of the two blocks in every copy equals the same block in the first copy, at
every private length; the paired sum is not used. -/
theorem ribbon_mate_private_blocks_stationary {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    let Q := (cellProfile H).2
    let read := fun {n : ℕ} (R : Profile n) (i : ℕ) =>
      blk (projOp (Prof.span R) (Prof.properPaddedInverse R) jtSeries)
        (i * p + χ.ω.width + 1) (i * p + χ.ω.width + 1) (p - χ.ω.width - 1)
    ∀ i < span χ.D, read Q i = read Q 0 ∧ read Q.rotate i = read Q.rotate 0 := by
  have hpr : χ.rotate.period = p := chart_turn_period hp
  have hwr : χ.rotate.ω.width = χ.ω.width := MarkedInner.width_rotate _
  have spanR : span χ.rotate.D = span χ.D := span_rotate
  have ribbonR (j : ℕ) (hj : j < span χ.rotate.D) : heightB χ.rotate.D j = 1 := by
    rw [spanR] at hj
    change heightB (rotate χ.D) j = 1
    rw [heightB_rotate_reflect hχ.1 hj]
    exact ribbon _ (by omega)
  have eqR : cellSchur (rotate F) = cellSchur (rotate H) := by
    simpa only [cellSchur_rotate] using hS
  have plus := ribbon_mate_private_blocks_stationary_plus hF hH hS hχ hch hp ribbon
  have minus := ribbon_mate_private_blocks_stationary_plus (isConnectedSkew_rotate hF)
    (isConnectedSkew_rotate hH) eqR hχ.rotate (TwoRoots.chart_rotate hχ hch) hpr ribbonR
  rw [cellProfile_rotate hH] at minus
  rw [hwr] at minus
  dsimp only at plus minus ⊢
  intro i hi
  exact ⟨by simpa using plus i hi, by simpa using minus i (by rw [spanR]; exact hi)⟩

end SkewRestorationTensor
