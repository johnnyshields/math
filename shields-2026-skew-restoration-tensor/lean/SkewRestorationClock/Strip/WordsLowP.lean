/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsLowP.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsTurn
import SkewRestorationClock.Strip.WordsCap
import SkewRestorationClock.Strip.WordsPeriod
import SkewRestorationClock.Strip.WordsLow

/-!
# The low gauges of a board through degree `p - 1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`): "Its projection is then the corresponding neutral projection with the actual
low gauges, by `lem:windows`."

The low gauges of a board through degree `w` need the first and last window `[0, w]`,
`[m - w, m]`; here the windows
`[0, p - 1]` and `[m - p + 1, m]` are used (the proper board of a composite has the cuts `p` and
`m + 1 - p`), so the gauge product `G = U U'` of a board `LH` agrees with `Γ = gammaPair (ω ∘ A)`
through degree `p - 1`.

* `LowEndsP`: the selection of `LH` in the first window `[0, p - 1]` and in the last window
  `[m - p + 1, m]` is that of the proper board of `ω ∘ A`.
* `lowEndsP_composite`: every composite board has `LowEndsP` against every other (the bits at the
  private phases repeat, those at the head phases are those of `eq:cap-table`).
* `gauge_low_eq_p`: `U'_{LH} U_{LH} ≡ Γ` through degree `p - 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Windows PowerSeries

variable {ω : MarkedInner} {s t p : ℕ}

/-- The selection of the board `(CH, IH)` of span `m` in the windows `[0, p - 1]` and
`[m - p + 1, m]` is that of the proper board of the composite `ω ∘ A`. -/
def LowEndsP {m : ℕ} (CH IH : Finset (Fin (m + 1))) (ω : MarkedInner) (A : Diagram) : Prop :=
  ∃ (h₀ : 0 + (p - 1 + 1) ≤ m + 1)
    (h₀' : 0 + (p - 1 + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1)
    (h₁ : (m - (p - 1)) + (p - 1 + 1) ≤ m + 1)
    (h₂ : (Prof.span (cellProfile (ω.compose A)).2 - (p - 1)) + (p - 1 + 1) ≤
      Prof.span (cellProfile (ω.compose A)).2 + 1),
    winSel 0 (p - 1) h₀ CH =
      winSel 0 (p - 1) h₀' (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) ∧
    winSel 0 (p - 1) h₀ IH =
      winSel 0 (p - 1) h₀' (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)) ∧
    winSel (m - (p - 1)) (p - 1) h₁ CH =
      winSel (Prof.span (cellProfile (ω.compose A)).2 - (p - 1)) (p - 1) h₂
        (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) ∧
    winSel (m - (p - 1)) (p - 1) h₁ IH =
      winSel (Prof.span (cellProfile (ω.compose A)).2 - (p - 1)) (p - 1) h₂
        (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2))

/-- The cut of the proper board of a composite at `p`. -/
theorem isCut_p_first (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) : IsCut (bdL (ω.compose A)) (0 + (p - 1 + 1)) := by
  have hC := hω.isConnectedSkew_compose hA
  have hsp := strip_span hω hp hA
  have hpos := Words.span_pos hA
  have hw := width_lt_of_legal hω hp
  have hSp : p ≤ span A * p := Nat.le_mul_of_pos_left p hpos
  have hh : heightB (cellProfile (ω.compose A)).2.cells (0 + (p - 1 + 1) - 1) = 1 := by
    have e : 0 + (p - 1 + 1) - 1 = (0 + 1) * p - 1 := by omega
    rw [e, heightB_cellProfile hC (by rw [span_compose_nat hω hp hA]; omega),
      heightB_compose_private hω hp hf hA hpos]
    unfold heightB
    rw [wordHeight_zero, wordX_zero, wordY_zero]; norm_num
  exact isCut_properPadded_generic _ (by omega) (by rw [hsp]; omega) hh

/-- The cut of the proper board of a composite at `(span A - 1) p + w + 1`. -/
theorem isCut_head_pen (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram}
    (hA : IsConnectedSkew A) : IsCut (bdL (ω.compose A)) ((span A - 1) * p + ω.width + 1) := by
  have hC := hω.isConnectedSkew_compose hA
  have hsp := strip_span hω hp hA
  have hpos := Words.span_pos hA
  have hw := width_lt_of_legal hω hp
  have hh1 : heightB A (span A - 1) = 1 := by
    have h0 := heightB_span hA
    have hlast : heightB A (span A) =
        heightB A (span A - 1) + (wordY A (span A) - wordX A (span A)) := by
      unfold heightB wordHeight
      obtain ⟨b, hb⟩ : ∃ b, span A = b + 1 := ⟨span A - 1, by omega⟩
      rw [hb, Finset.sum_range_succ _ (b + 1)]
      simp only [Nat.add_sub_cancel]
    rw [wordX_span hA, wordY_span hA] at hlast
    omega
  have hh : heightB (cellProfile (ω.compose A)).2.cells
      ((span A - 1) * p + ω.width + 1 - 1) = 1 := by
    have hmul := Nat.mul_le_mul_right p (Nat.sub_le (span A) 1)
    rw [Nat.add_sub_cancel, heightB_cellProfile hC (by rw [span_compose_nat hω hp hA]; omega),
      heightB_compose_head hω hp hf hA (by omega), hh1]
  have hM : (span A - 1) * p + ω.width + 1 ≤ Prof.span (cellProfile (ω.compose A)).2 := by
    rw [hsp]
    have : (span A - 1) * p ≤ span A * p := Nat.mul_le_mul_right p (by omega)
    have h2 : span A * p = (span A - 1) * p + p := by
      conv_lhs => rw [show span A = (span A - 1) + 1 by omega]
      ring
    omega
  exact isCut_properPadded_generic _ (by omega) hM hh

/-- At the positions `k < p` the bits of two composites agree. -/
theorem bits_first_all (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    {A₁ A₂ : Diagram} (hA₁ : IsConnectedSkew A₁) (hA₂ : IsConnectedSkew A₂) {k : ℕ} (hk : k < p) :
    (wordX (ω.compose A₁) k = 1 ↔ wordX (ω.compose A₂) k = 1) ∧
      (wordY (ω.compose A₁) k = 1 ↔ wordY (ω.compose A₂) k = 1) := by
  obtain ⟨hs, ht, hst⟩ := phases_le hω hph
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  by_cases hkw : k ≤ ω.width
  · have e0 := headLists_zero_compose_eq hω hp hf hph hA₁ hA₂
    have e1 := congrArg Prod.fst e0
    have e2 := congrArg Prod.snd e0
    simp only [headLists] at e1 e2
    constructor
    · have := Finset.ext_iff.1 e1 k
      simp only [Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at this
      exact ⟨fun h => (this.1 ⟨by omega, h⟩).2, fun h => (this.2 ⟨by omega, h⟩).2⟩
    · have := Finset.ext_iff.1 e2 k
      simp only [Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at this
      exact ⟨fun h => (this.1 ⟨by omega, h⟩).2, fun h => (this.2 ⟨by omega, h⟩).2⟩
  · have hpos₁ := Words.span_pos hA₁
    have hpos₂ := Words.span_pos hA₂
    have key : ∀ ℓ, support (wordX (ω.compose A₁)) (wordY (ω.compose A₁)) ℓ k =
        support (wordX (ω.compose A₂)) (wordY (ω.compose A₂)) ℓ k := by
      intro ℓ
      have hport : (ℓ, k % p) ∉ portSlots ω.case s t := by
        intro hmem
        have := slot_phase_le ω.case hs ht hmem
        simp only at this
        rw [Nat.mod_eq_of_lt hk] at this
        omega
      rcases le_total (span A₁) (span A₂) with hle | hle
      · exact support_compose_fixed hω hp hf hph hA₁ hA₂ hle (k := k) (by nlinarith) ℓ hport
      · exact (support_compose_fixed hω hp hf hph hA₂ hA₁ hle (k := k) (by nlinarith) ℓ hport).symm
    constructor
    · have := key Label.X
      simp only [support] at this
      constructor <;> intro h <;> omega
    · have := key Label.Y
      simp only [support] at this
      rw [this]

/-- The bits of a composite at a private phase repeat along the class. -/
theorem bits_class (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    {A : Diagram} (hA : IsConnectedSkew A) {k r : ℕ} (hr : r < p) (hrw : ω.width < r)
    (hkr : k % p = r) (hk : k ≤ span (ω.compose A)) (hr' : r ≤ span (ω.compose A)) :
    (wordX (ω.compose A) k = 1 ↔ wordX (ω.compose A) r = 1) ∧
      (wordY (ω.compose A) k = 1 ↔ wordY (ω.compose A) r = 1) := by
  obtain ⟨hs, ht, -⟩ := phases_le hω hph
  have hmod : k % p = r % p := by rw [hkr, Nat.mod_eq_of_lt hr]
  have key : ∀ ℓ, support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ k =
      support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ r := by
    intro ℓ
    refine support_compose_class hω hp hf hph hA hk hr' hmod ℓ ?_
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

/-- At the positions `m - j`, `j < p`, near the end the bits of two composites agree. -/
theorem bits_last_all (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    {A₁ A₂ : Diagram} (hA₁ : IsConnectedSkew A₁) (hA₂ : IsConnectedSkew A₂) {j : ℕ} (hj : j < p) :
    (wordX (ω.compose A₁) (span A₁ * p + ω.width - j) = 1 ↔
        wordX (ω.compose A₂) (span A₂ * p + ω.width - j) = 1) ∧
      (wordY (ω.compose A₁) (span A₁ * p + ω.width - j) = 1 ↔
        wordY (ω.compose A₂) (span A₂ * p + ω.width - j) = 1) := by
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hpos₁ := Words.span_pos hA₁
  have hpos₂ := Words.span_pos hA₂
  have hSp₁ : p ≤ span A₁ * p := Nat.le_mul_of_pos_left p hpos₁
  have hSp₂ : p ≤ span A₂ * p := Nat.le_mul_of_pos_left p hpos₂
  have hsp₁ := span_compose_nat hω hp hA₁
  have hsp₂ := span_compose_nat hω hp hA₂
  by_cases hjw : j ≤ ω.width
  · have eL := headLists_last_compose_eq hω hp hf hph hA₁ hA₂
    have e1 := congrArg Prod.fst eL
    have e2 := congrArg Prod.snd eL
    simp only [headLists] at e1 e2
    have ek₁ : span A₁ * p + ω.width - j = span A₁ * p + (ω.width - j) := by omega
    have ek₂ : span A₂ * p + ω.width - j = span A₂ * p + (ω.width - j) := by omega
    rw [ek₁, ek₂]
    constructor
    · have := Finset.ext_iff.1 e1 (ω.width - j)
      simp only [Finset.mem_filter, Finset.mem_range] at this
      exact ⟨fun h => (this.1 ⟨by omega, h⟩).2, fun h => (this.2 ⟨by omega, h⟩).2⟩
    · have := Finset.ext_iff.1 e2 (ω.width - j)
      simp only [Finset.mem_filter, Finset.mem_range] at this
      exact ⟨fun h => (this.1 ⟨by omega, h⟩).2, fun h => (this.2 ⟨by omega, h⟩).2⟩
  · obtain ⟨c₁, hc₁⟩ : ∃ c, span A₁ = c + 1 := ⟨span A₁ - 1, by omega⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c, span A₂ = c + 1 := ⟨span A₂ - 1, by omega⟩
    set r := p + ω.width - j with hr
    have hrp : r < p := by omega
    have hrw : ω.width < r := by omega
    have ek₁ : span A₁ * p + ω.width - j = c₁ * p + r := by rw [hc₁, Nat.add_mul, one_mul]; omega
    have ek₂ : span A₂ * p + ω.width - j = c₂ * p + r := by rw [hc₂, Nat.add_mul, one_mul]; omega
    have hm₁ : (c₁ * p + r) % p = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrp]
    have hm₂ : (c₂ * p + r) % p = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrp]
    have b₁ := bits_class hω hp hf hph hA₁ hrp hrw hm₁
      (by rw [hsp₁, hc₁, Nat.add_mul, one_mul]; omega)
      (by rw [hsp₁]; omega)
    have b₂ := bits_class hω hp hf hph hA₂ hrp hrw hm₂
      (by rw [hsp₂, hc₂, Nat.add_mul, one_mul]; omega)
      (by rw [hsp₂]; omega)
    have b₀ := bits_first_all hω hp hf hph hA₁ hA₂ hrp
    rw [ek₁, ek₂]
    exact ⟨b₁.1.trans (b₀.1.trans b₂.1.symm), b₁.2.trans (b₀.2.trans b₂.2.symm)⟩

/-- **Every composite board has `LowEndsP` against every other.** -/
theorem lowEndsP_composite (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A₁ A₂ : Diagram} (hA₁ : IsConnectedSkew A₁)
    (hA₂ : IsConnectedSkew A₂) :
    LowEndsP (p := p) (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A₁)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A₁)).2)) ω A₂ := by
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  have hC₁ := hω.isConnectedSkew_compose hA₁
  have hC₂ := hω.isConnectedSkew_compose hA₂
  have hsp₁ := strip_span hω hp hA₁
  have hsp₂ := strip_span hω hp hA₂
  have hpos₁ := Words.span_pos hA₁
  have hpos₂ := Words.span_pos hA₂
  have hSp₁ : p ≤ span A₁ * p := Nat.le_mul_of_pos_left p hpos₁
  have hSp₂ : p ≤ span A₂ * p := Nat.le_mul_of_pos_left p hpos₂
  have h₀ : 0 + (p - 1 + 1) ≤ Prof.span (cellProfile (ω.compose A₁)).2 + 1 := by omega
  have h₀' : 0 + (p - 1 + 1) ≤ Prof.span (cellProfile (ω.compose A₂)).2 + 1 := by omega
  have h₁ : (Prof.span (cellProfile (ω.compose A₁)).2 - (p - 1)) + (p - 1 + 1) ≤
      Prof.span (cellProfile (ω.compose A₁)).2 + 1 := by omega
  have h₂ : (Prof.span (cellProfile (ω.compose A₂)).2 - (p - 1)) + (p - 1 + 1) ≤
      Prof.span (cellProfile (ω.compose A₂)).2 + 1 := by omega
  refine ⟨h₀, h₀', h₁, h₂, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [mem_winSel_cols _ h₀ x, mem_winSel_cols _ h₀' x, ← wordY_cellProfile hC₁,
      ← wordY_cellProfile hC₂]
    have := (bits_first_all hω hp hf hph hA₁ hA₂ (k := 0 + (x : ℕ)) (by have := x.2; omega)).2
    exact ⟨fun h => ⟨this.1 h.1, h.2⟩, fun h => ⟨this.2 h.1, h.2⟩⟩
  · ext x
    rw [mem_winSel_rows _ h₀ x, mem_winSel_rows _ h₀' x, ← wordX_cellProfile hC₁,
      ← wordX_cellProfile hC₂]
    have := (bits_first_all hω hp hf hph hA₁ hA₂ (k := 0 + (x : ℕ)) (by have := x.2; omega)).1
    have hx := x.2
    exact ⟨fun h => ⟨this.1 h.1, by omega⟩, fun h => ⟨this.2 h.1, by omega⟩⟩
  · ext x
    rw [mem_winSel_cols _ h₁ x, mem_winSel_cols _ h₂ x, ← wordY_cellProfile hC₁,
      ← wordY_cellProfile hC₂]
    have hx := x.2
    have hb := (bits_last_all hω hp hf hph hA₁ hA₂ (j := p - 1 - (x : ℕ)) (by omega)).2
    have e₁ : Prof.span (cellProfile (ω.compose A₁)).2 - (p - 1) + (x : ℕ) =
        span A₁ * p + ω.width - (p - 1 - (x : ℕ)) := by rw [hsp₁]; omega
    have e₂ : Prof.span (cellProfile (ω.compose A₂)).2 - (p - 1) + (x : ℕ) =
        span A₂ * p + ω.width - (p - 1 - (x : ℕ)) := by rw [hsp₂]; omega
    rw [e₁, e₂]
    exact ⟨fun h => ⟨hb.1 h.1, by omega⟩, fun h => ⟨hb.2 h.1, by omega⟩⟩
  · ext x
    rw [mem_winSel_rows _ h₁ x, mem_winSel_rows _ h₂ x, ← wordX_cellProfile hC₁,
      ← wordX_cellProfile hC₂]
    have hx := x.2
    have hb := (bits_last_all hω hp hf hph hA₁ hA₂ (j := p - 1 - (x : ℕ)) (by omega)).1
    have e₁ : Prof.span (cellProfile (ω.compose A₁)).2 - (p - 1) + (x : ℕ) =
        span A₁ * p + ω.width - (p - 1 - (x : ℕ)) := by rw [hsp₁]; omega
    have e₂ : Prof.span (cellProfile (ω.compose A₂)).2 - (p - 1) + (x : ℕ) =
        span A₂ * p + ω.width - (p - 1 - (x : ℕ)) := by rw [hsp₂]; omega
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [e₂]; rw [e₁] at h1; exact hb.1 h1
      · intro h; apply h2; omega
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [e₁]; rw [e₂] at h1; exact hb.2 h1
      · intro h; apply h2; omega

/-- **The gauge product of a board through degree `p - 1`.**  If the selection of the board
`(CH, IH)` of span `m` in the windows `[0, p - 1]` and `[m - p + 1, m]` is that of the proper board
of
`ω ∘ A`, then `U' U` of the board agrees with `Γ = gammaPair (ω ∘ A)` through degree `p - 1`. -/
theorem gauge_low_eq_p {m : ℕ} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH : Finset (Fin (m + 1))} (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0H : (0 : Fin (m + 1)) ∉ CH) (lH : Fin.last m ∉ IH) (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A) (hpm : p - 1 ≤ m)
    (hl : LowEndsP (p := p) CH IH ω A) :
    ∀ n < p, coeff n (unitU m (antiT LH) jtSeries * unitU m LH jtSeries) =
      coeff n (gammaPair (ω.compose A)) := by
  obtain ⟨h₀, h₀', h₁, h₂, c1, c2, c3, c4⟩ := hl
  obtain ⟨hL₂, h0₂, hl₂⟩ := bdL_facts (ω.compose A)
  have hsp := strip_span hω hp hA
  have hpos := Words.span_pos hA
  have hw := width_lt_of_legal hω hp
  have hSp : p ≤ span A * p := Nat.le_mul_of_pos_left p hpos
  have h0H' : (0 : Fin (m + 1)) ∉ IH.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using lH
  have h0₂' : (0 : Fin (Prof.span (cellProfile (ω.compose A)).2 + 1)) ∉
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
        Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using hl₂
  have hb₁ : (m - (p - 1)) + (p - 1 + 1) + 0 = m + 1 := by omega
  have hb₂ : (Prof.span (cellProfile (ω.compose A)).2 - (p - 1)) + (p - 1 + 1) + 0 =
      Prof.span (cellProfile (ω.compose A)).2 + 1 := by omega
  have k2 : IsCut (antiT (bdL (ω.compose A))) (0 + (p - 1 + 1)) := by
    refine isCut_antiT_of _ (by omega) ?_
    have e : Prof.span (cellProfile (ω.compose A)).2 + 1 - (0 + (p - 1 + 1)) =
        (span A - 1) * p + ω.width + 1 := by
      have : span A * p = (span A - 1) * p + p := by
        conv_lhs => rw [show span A = (span A - 1) + 1 by omega]
        ring
      rw [hsp]; omega
    rw [e]; exact isCut_head_pen hω hp hf hA
  have gU : ∀ n ≤ p - 1, coeff n (unitU m LH jtSeries) =
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries) :=
    unitU_low_eq hLH h0H hL₂ h0₂ hpm h₀' (isCut_p_first hω hp hf hA)
      (fun c hc => (mem_posSet_winSel_zero h₀ _ hc).symm.trans
        (by rw [c1]; exact mem_posSet_winSel_zero h₀' _ hc))
      (fun c hc => (mem_posSet_winSel_zero h₀ _ hc).symm.trans
        (by rw [c2]; exact mem_posSet_winSel_zero h₀' _ hc))
  have gU' : ∀ n ≤ p - 1, coeff n (unitU m (antiT LH) jtSeries) =
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) :=
    unitU_low_eq (isPaddedInverse_antiT hLH) h0H' (isPaddedInverse_antiT hL₂) h0₂' hpm h₀' k2
      (turned_low_iff hb₁ hb₂ h₀ h₀' h₁ h₂ c4) (turned_low_iff hb₁ hb₂ h₀ h₀' h₁ h₂ c3)
  have eG : gammaPair (ω.compose A) =
      unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries *
        unitU (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries := rfl
  intro n hn
  rw [eG]
  exact coeff_mul_low_eq gU' gU n (by omega)

/-- `gauge_low_eq_p` in terms of `gOf`: `G_{LH} ≡ Γ` through degree `p - 1`. -/
theorem gOf_low_eq_p {m : ℕ} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH : Finset (Fin (m + 1))} (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0H : (0 : Fin (m + 1)) ∉ CH) (lH : Fin.last m ∉ IH) (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A) (hpm : p - 1 ≤ m)
    (hl : LowEndsP (p := p) CH IH ω A) :
    ∀ n < p, coeff n (gOf m jtSeries LH) = coeff n (gammaPair (ω.compose A)) :=
  gauge_low_eq_p hLH h0H lH hω hp hf hA hpm hl

end SkewRestorationClock.Strip
