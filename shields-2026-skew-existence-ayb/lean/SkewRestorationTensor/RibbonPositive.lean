/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonPositive.lean (cited tensor)
import SkewRestorationTensor.ChartWordBounds
import SkewRestorationTensor.RibbonRestoration

/-!
# Source private blocks at arbitrary overlap

A chart's private phases are outside both port masks. Its words repeat there, and for a ribbon
outer the actual proper projection has identical private blocks at the transferred cuts. This is
the source stationarity used in `lem:ribbon`, without a hypothesis that the overlap is empty.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

/-- Both actual boundary words repeat at every private phase of a legal chart. -/
theorem chart_private_words {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) :
    ∀ i < span χ.D, ∀ r, χ.ω.width < r → r < p →
      wordX F (i * p + r) = wordX F r ∧ wordY F (i * p + r) = wordY F r := by
  let P := χ.parent
  have hP : IsConnectedSkew P := hχ.2.2.2.isConnectedSkew_compose hχ.1
  obtain ⟨hN, hp2, _⟩ := chart_numerics hp.symm hχ
  obtain ⟨s, t, hph⟩ := hχ.2.2.2.exists_hasPhases
  obtain ⟨_, hAhole, hBhole, _⟩ := hph.facts hχ.2.2.2
  obtain ⟨hA, hB⟩ := hχ.2.2.2.periodExcept_both hph hχ.1
  have hp' : χ.ω.period = (p : ℤ) := hp
  rw [hp', Int.toNat_natCast] at hA hB
  obtain ⟨v, hv⟩ := hch
  intro i hi r hr hrp
  let k := i * p + r
  have hkr : k % p = r := by simp [k, Nat.mod_eq_of_lt hrp]
  have hk : k < span P := by
    have hle := Nat.mul_le_mul_right p (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hle
    change span P = span χ.D * p + χ.ω.width at hN
    dsimp [k]
    omega
  have hk0 : 0 < k := by dsimp [k]; omega
  have hr' : 0 < k % p := by rw [hkr]; omega
  have hrP : r < span P := by dsimp [k] at hk; omega
  have ha : (r : ℤ) ∉ holesA χ.ω.case s t := by
    intro hy
    have he := (hAhole r hy).2
    change (r : ℤ) ≤ (χ.ω.width : ℤ) at he
    omega
  have hb : (r : ℤ) ∉ holesB χ.ω.case s t := by
    intro hy
    have he := (hBhole r hy).2
    change (r : ℤ) ≤ (χ.ω.width : ℤ) at he
    omega
  have ex := periodExcept_eq_first (N := span P) (p := p) (k := k) (by omega) hk hr' hB
    (by rwa [hkr])
  have ey := periodExcept_eq_first (N := span P) (p := p) (k := k) (by omega) hk hr' hA
    (by rwa [hkr])
  rw [hkr] at ex ey
  change wordB P (k : ℤ) = wordB P (r : ℤ) at ex
  change wordA P (k : ℤ) = wordA P (r : ℤ) at ey
  rw [wordB_eq_wordX hk0 hk, wordB_eq_wordX (by omega) hrP] at ex
  rw [wordA_eq_wordY hk0 hk, wordA_eq_wordY (by omega) hrP] at ey
  change F = translate v P at hv
  change wordX F k = wordX F r ∧ wordY F k = wordY F r
  rw [hv, wordX_translate hP v hk.le, wordX_translate hP v hrP.le,
    wordY_translate hP v hk.le, wordY_translate hP v hrP.le]
  exact ⟨ex, ey⟩

/-- The actual gauged proper blocks on the source private bands are stationary for every
ribbon outer, at arbitrary overlap. Empty private intervals are included. -/
theorem ribbon_source_private_blocks_any_width {F : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    let P := (cellProfile F).2
    let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
    let w := χ.ω.width
    ∀ i < span χ.D,
      SkewRestorationClock.Operators.blk Q (i * p + w + 1) (i * p + w + 1) (p - w - 1) =
        SkewRestorationClock.Operators.blk Q (w + 1) (w + 1) (p - w - 1) := by
  let P := (cellProfile F).2
  let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
  let w := χ.ω.width
  let ℓ := p - w - 1
  have hn := chart_numerics hp.symm hχ
  have hw : w < p := hn.2.2.2.1
  have hM := hn.2.2.1
  have hspan := (diagram_profile_operator_span F hF).trans
    (chart_numerics_of_isChartOf hp.symm hχ hch).1
  change Prof.span P = span χ.D * p + w at hspan
  have cuts (i : ℕ) (hi : i < span χ.D) :
      heightB P.cells (i * p + w) = 1 ∧ heightB P.cells ((i + 1) * p - 1) = 1 := by
    have hr := ribbon_band_cut_transfer hF hF rfl hχ hch hp ribbon i hi
    rw [diagram_profile_height F hF, diagram_profile_height F hF]
    exact ⟨hr.1.1, hr.2.1⟩
  change ∀ i < span χ.D,
    SkewRestorationClock.Operators.blk Q (i * p + w + 1) (i * p + w + 1) ℓ =
      SkewRestorationClock.Operators.blk Q (w + 1) (w + 1) ℓ
  intro i hi
  ext j k
  have hℓ : 0 < ℓ := Nat.zero_lt_of_lt j.isLt
  have hle := Nat.mul_le_mul_right p (show i + 1 ≤ span χ.D by omega)
  rw [Nat.add_mul, one_mul] at hle
  have hfit : i * p + w + 1 + ℓ ≤ Prof.span P := by dsimp [ℓ]; omega
  have hfit0 : w + 1 + ℓ ≤ Prof.span P := by omega
  have h₁ : heightB P.cells (i * p + w + 1 - 1) = 1 := by
    simpa only [Nat.add_sub_cancel] using (cuts i hi).1
  have h₂ : heightB P.cells (i * p + w + 1 + ℓ - 1) = 1 := by
    rw [show i * p + w + 1 + ℓ - 1 = (i + 1) * p - 1 by
      rw [Nat.add_mul, one_mul]
      dsimp [ℓ]
      omega]
    exact (cuts i hi).2
  have h₁₀ : heightB P.cells (w + 1 - 1) = 1 := by
    simpa only [Nat.zero_mul, zero_add, Nat.add_sub_cancel] using (cuts 0 (by omega)).1
  have h₂₀ : heightB P.cells (w + 1 + ℓ - 1) = 1 := by
    rw [show w + 1 + ℓ - 1 = (0 + 1) * p - 1 by
      rw [zero_add, one_mul]
      dsimp [ℓ]
      omega]
    exact (cuts 0 (by omega)).2
  have words (r : ℕ) (hr : r < ℓ) :
      wordX P.cells (i * p + w + 1 + r) = wordX P.cells (w + 1 + r) ∧
        wordY P.cells (i * p + w + 1 + r) = wordY P.cells (w + 1 + r) := by
    have hrw : w < w + 1 + r := by omega
    have hrp : w + 1 + r < p := by dsimp [ℓ] at hr; omega
    have h := chart_private_words hχ hch hp i hi (w + 1 + r) hrw hrp
    obtain ⟨hX, hY⟩ := diagram_profile_words F hF (i * p + (w + 1 + r))
    obtain ⟨hX', hY'⟩ := diagram_profile_words F hF (w + 1 + r)
    simpa only [Nat.add_assoc] using
      And.intro (hX.trans (h.1.trans hX'.symm)) (hY.trans (h.2.trans hY'.symm))
  have he := proper_cut_blocks_eq_of_words P (by omega) (by omega) hℓ hfit hfit0 h₁ h₂ h₁₀ h₂₀
    words j k
  change SkewRestorationClock.Operators.ext Q (i * p + w + 1 + j.val) (i * p + w + 1 + k.val) =
    SkewRestorationClock.Operators.ext Q (w + 1 + j.val) (w + 1 + k.val)
  exact (ext_fin Q ⟨i * p + w + 1 + j.val, by omega⟩ ⟨i * p + w + 1 + k.val, by omega⟩).trans
    (he.trans (ext_fin Q ⟨w + 1 + j.val, by omega⟩ ⟨w + 1 + k.val, by omega⟩).symm)

/-- A directed ribbon comparison needs upper inclusion on the head phases and repetition of
the private phases. The lower inclusion follows from these observations in the other reading. -/
structure RibbonBandReadout (B : Diagram) (p w : ℕ) : Prop where
  /-- Every occupied head label is present in the initial head. -/
  head : ∀ l k, k ≤ span B → k % p ≤ w →
    support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % p)
  /-- The private support does not vary. -/
  privateRepeat : ∀ l k, k ≤ span B → w < k % p →
    support (wordX B) (wordY B) l k = support (wordX B) (wordY B) l (k % p)

private theorem RibbonBandReadout.upper {B : Diagram} {p w : ℕ} (R : RibbonBandReadout B p w) :
    ∀ l k, k ≤ span B → support (wordX B) (wordY B) l k ≤
      support (wordX B) (wordY B) l (k % p) := by
  intro l k hk
  by_cases h : k % p ≤ w
  · exact R.head l k hk h
  · exact (R.privateRepeat l k hk (lt_of_not_ge h)).le

/-- On a ribbon mate the two directed observations give the full two-slot bound. In particular,
neither the slot count nor the size of an initial or terminal support is an extra hypothesis. -/
theorem ribbon_mate_two_slots_of_band_readouts {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (plus : RibbonBandReadout H p χ.ω.width)
    (minus : RibbonBandReadout (rotate H) p χ.ω.width) :
    (diagramVariesSet H p).card ≤ 2 := by
  obtain ⟨hN, hp2, hM, hw, _⟩ := chart_numerics hp.symm hχ
  have hspan := (span_eq_of_cellSchur_eq hF hH hS).symm.trans
    (chart_numerics_of_isChartOf hp.symm hχ hch).1
  have hN' : 2 * p ≤ span H := by
    have hm := Nat.mul_le_mul_right p hM
    omega
  have hNrot : 2 * p ≤ span (rotate H) := by rwa [span_rotate]
  have hp0 : 0 < p := by omega
  have hLen : p ≤ span H + 1 := by omega
  have cuts := (ribbon_band_cut_transfer hF hH hS hχ hch hp ribbon 0 (by omega)).2
  simp only [zero_add, one_mul] at cuts
  have hx := card_firstSeats_eq_height hH hp0 hLen
  have hy := card_firstSeats_eq_height (isConnectedSkew_rotate hH) hp0
    (by omega : p ≤ span (rotate H) + 1)
  rw [cuts.1] at hx
  rw [cuts.2] at hy
  have hx' : (firstSeats H p).card = p + 1 := by omega
  have hy' : (firstSeats (rotate H) p).card = p + 1 := by omega
  have firstPhase B : ∀ l k, k < p → k ≤ span B →
      support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % p) := by
    intro l k hk _
    rw [Nat.mod_eq_of_lt hk]
  obtain ⟨hhi, hlo⟩ := two_reading_seat_bounds hH hp0 hp0 hLen (dvd_refl p)
    plus.upper (firstPhase H) minus.upper (firstPhase (rotate H))
  refine varying_residues_le_two_of_bounds hH hp0 hLen (firstSeats H p) (reverseLowerSeats H p)
    hx' (card_reverseLowerSeats hp0 hLen hy') ?_ hlo hhi
  intro a ha
  have hu := (Finset.mem_sdiff.mp ha).1
  simpa [seatUniverse] using hu

end SkewRestorationTensor
