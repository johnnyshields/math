/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastSeparation
import SkewRestorationBash.Exit.AllEastOneTailChartWords
import SkewRestorationBash.Exit.AllEastWords
import SkewRestorationBash.Exit.AllEastMarkedGradientWitness

/-!
# The cap words and pin words of the all-east mate at `c ≤ d`, `M ≥ 2`

At an all-east entrance with `M ≥ 2` and `c ≤ d` the first-row-removed defect vanishes, every
interior pin carries one word (for `M = 2` there is a single interior pin), the two column
replacements `t`, `t'` satisfy `t + t' + s = w`, and the lists of the first window, the last window
and the pins are those of a calibrated overlap.

The paper (`rs:interior-cap-separation`): "Form the actual connected candidate mark \(U\) by
adjoining column \(t'\) and row \(s'\) to the actual \(Z_-\) ... All internal true marked boards
are literally the stationary \(Z_-=U\) with its two actual contact flags deleted."

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The relations of a window with the window at the first pin: the row list agrees, the column
list differs by the replaced column. -/
theorem window_relations {R : Diagram} {p w t : ℕ}
    (hrow : ∀ x : ℕ, x ≤ w →
      (Xw R ((1 * p + x : ℕ) : ℤ) = 1 ↔ 1 ≤ x ∧ Xw R (x : ℤ) = 1))
    (hrep : PinColReplace R p w t) :
    (∀ x : ℕ, x ≤ w → (Xw R (x : ℤ) = 1 ↔ Xw R ((1 * p + x : ℕ) : ℤ) = 1)) ∧
      (∀ x : ℕ, x ≤ w →
        (Yw R (x : ℤ) = 1 ↔ (Yw R ((1 * p + x : ℕ) : ℤ) = 1 ∨ x = t))) ∧
      Yw R ((1 * p + t : ℕ) : ℤ) ≠ 1 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · by_cases h0 : x = 0
    · subst h0
      have := (hrow 0 hx)
      rw [Nat.cast_zero, Xw_zero]
      constructor
      · intro h; exact absurd h (by norm_num)
      · intro h; have := this.mp h; omega
    · rw [hrow x hx]
      have : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr h0
      simp [this]
  · rcases hrep with ⟨ht, h0, hx'⟩ | ⟨ht1, htw, h0, hYt, hx'⟩
    · by_cases hz : x = 0
      · subst hz
        rw [Nat.cast_zero, Yw_zero]
        simp [ht]
      · have h1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hz
        rw [← hx' x hx h1]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | h)
          · exact h
          · exact absurd (h.trans ht) hz
    · by_cases hz : x = 0
      · subst hz
        rw [Nat.cast_zero, Yw_zero]
        constructor
        · intro _; exact Or.inl (by simpa using h0)
        · intro _; trivial
      · have h1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hz
        rw [hx' x hx h1]
        constructor
        · intro h
          by_cases hxt : x = t
          · exact Or.inr hxt
          · exact Or.inl ⟨h, hxt⟩
        · rintro (h | h)
          · exact h.1
          · rw [h]; exact hYt
  · rcases hrep with ⟨ht, h0, hx'⟩ | ⟨ht1, htw, h0, hYt, hx'⟩
    · intro h
      rw [ht, Nat.add_zero] at h
      rw [h0] at h
      exact absurd h (by norm_num)
    · have := (hx' t htw ht1)
      intro h
      exact (this.mp h).2 rfl

/-- Membership of a natural number in the image of a flag list under the position map. -/
theorem mem_image_val {w : ℕ} (S : Finset (Fin (w + 1))) (k : ℕ) :
    (k : ℤ) ∈ S.image (fun i : Fin (w + 1) => (i.val : ℤ)) ↔
      ∃ h : k < w + 1, (⟨k, h⟩ : Fin (w + 1)) ∈ S := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
    have hik : i.val = k := by exact_mod_cast e
    have hlt : k < w + 1 := hik ▸ i.isLt
    refine ⟨hlt, ?_⟩
    have : i = ⟨k, hlt⟩ := Fin.ext hik
    rw [← this]
    exact hi
  · rintro ⟨h, hk⟩
    exact Finset.mem_image.mpr ⟨⟨k, h⟩, hk, rfl⟩

/-- **A calibrated overlap exists, and every calibrated overlap has the pin words.**  This is the
form the chart consumer takes; it is the existence of the overlap together with its uniqueness on
words. -/
def AllEastCalibrationPins (H : Diagram) (χ : Chart) : Prop :=
  (∃ (U : Diagram) (x y : ℤ), IsConnectedSkew U ∧ span U = χ.ω.width ∧ 0 < x ∧
    x ≤ χ.ω.width ∧ 0 ≤ y ∧ y < χ.ω.width ∧
    OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y) ∧
  (∀ (U : Diagram) (x y : ℤ), IsConnectedSkew U → span U = χ.ω.width →
    OrdinaryCapCalibratedWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y →
    OrdinaryPinWords H U (span χ.D) χ.ω.period.toNat χ.ω.width x y)

/-- The calibrated overlap and its pin words give the words the exit consumes. -/
theorem allEastChartWords_of_calibrationPins {H : Diagram} {χ : Chart}
    (h : AllEastCalibrationPins H χ) : AllEastChartWords H χ := by
  obtain ⟨⟨U, x, y, hU, hUs, hx0, hxw, hy0, hyw, hcal⟩, hpins⟩ := h
  exact ⟨U, x, y, hU, hUs, hx0, hxw, hy0, hyw, hcal, hpins U x y hU hUs hcal⟩

set_option maxHeartbeats 6400000 in
-- The assembly runs through the exported board and window data.
/-- **The calibrated overlap of the all-east mate from its flag moves.**  The row lists of the
first pin and of the cap agree, one column is replaced, and the interior bands agree on and above
the diagonal. -/
theorem all_east_calibration_of_flags {H : Diagram} {χ : Chart} {s₀ : ℤ} {N : ℕ}
    (hEnt : AllEastEntrance H χ s₀ N) (hM3 : 2 ≤ span χ.D) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hFlags : AllEastFlagMoves H χ hH hNH)
    (hMark : ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y) :
    AllEastCalibrationPins H χ := by
  classical
  obtain ⟨hχ, -, hs, hI, hW, hHH, hph, hshort, hNF, -, -, hAE⟩ := hEnt
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨t, t', htF, htT, hsep⟩ := all_east_separation_of_flags hχ hW hHH hI hph hshort hF hNF
    hH hs hNH hAE hM3 hFlags hMark
  have hs1 : 1 ≤ s₀ := hph.1
  have hrowsA := hFlags.1
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hspH : span H = M * p + w := by rw [hNH]; exact hN
  have hspZ : (span H : ℤ) = ((M * p + w : ℕ) : ℤ) := by rw [hspH]
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have ht : t ≤ w := by omega
  have ht' : t' < w := by omega
  have hle : ∀ j k : ℕ, j ≤ M → k ≤ w → j * p + k ≤ span H := by
    intro j k hj hk
    have := Nat.mul_le_mul_right p hj
    omega
  have hbX : ∀ n : ℕ, n ≤ span H → Xw H (n : ℤ) = 0 ∨ Xw H (n : ℤ) = 1 :=
    fun n hn => Xw_bit hH (by positivity) (by exact_mod_cast hn)
  have hbY : ∀ n : ℕ, n ≤ span H → Yw H (n : ℤ) = 0 ∨ Yw H (n : ℤ) = 1 :=
    fun n hn => Yw_bit hH (by positivity) (by exact_mod_cast hn)
  -- the pin words
  have hpin : ∀ j : ℕ, 0 < j → j < M → ∀ x : ℕ, x ≤ w →
      Xw H ((j * p + x : ℕ) : ℤ) = Xw H ((1 * p + x : ℕ) : ℤ) ∧
        Yw H ((j * p + x : ℕ) : ℤ) = Yw H ((1 * p + x : ℕ) : ℤ) := by
    intro j hj hjM
    exact one_tail_pin_words_eq_of_upper hH (oneTailOriginalRead H hH hNH false).top hN hwp cH hj
      hjM one_pos (by omega)
      (fun x y hxy => hMark false j 1 hj hjM one_pos (by omega) x y hxy)
  -- the window relations of both readings
  obtain ⟨hXF0, hYF0, hY0F0⟩ := window_relations (hrowsA false) htF
  have hXF : ∀ x : ℕ, x ≤ w →
      (Xw H (x : ℤ) = 1 ↔ Xw H ((1 * p + x : ℕ) : ℤ) = 1) := hXF0
  have hYF : ∀ x : ℕ, x ≤ w →
      (Yw H (x : ℤ) = 1 ↔ (Yw H ((1 * p + x : ℕ) : ℤ) = 1 ∨ x = t)) := hYF0
  have hY0F : Yw H ((1 * p + t : ℕ) : ℤ) ≠ 1 := hY0F0
  obtain ⟨hXT0, hYT0, hY0T0⟩ := window_relations (hrowsA true) htT
  have hXT : ∀ x : ℕ, x ≤ w →
      (Xw (rotate H) (x : ℤ) = 1 ↔ Xw (rotate H) ((1 * p + x : ℕ) : ℤ) = 1) := hXT0
  have hYT : ∀ x : ℕ, x ≤ w →
      (Yw (rotate H) (x : ℤ) = 1 ↔ (Yw (rotate H) ((1 * p + x : ℕ) : ℤ) = 1 ∨ x = t')) := hYT0
  have hY0T : Yw (rotate H) ((1 * p + t' : ℕ) : ℤ) ≠ 1 := hY0T0
  -- the first pin and its lists
  obtain ⟨hgf, Bf, Cf, hBf, hCf, -, -⟩ := read_boards hH
    (hT := (oneTailOriginalRead H hH hNH false).top) hN hwp cH (j := 1) one_pos (by omega)
  let SX : Finset ℤ := Bf.rows.image (fun i : Fin (w + 1) => (i.val : ℤ))
  let SY : Finset ℤ := Bf.cols.image (fun i : Fin (w + 1) => (i.val : ℤ))
  have hinj : Function.Injective (fun i : Fin (w + 1) => (i.val : ℤ)) :=
    fun a b (h : (a.val : ℤ) = b.val) => Fin.ext (by exact_mod_cast h)
  have hSXm : ∀ k : ℕ, k ≤ w → ((k : ℤ) ∈ SX ↔ Xw H ((1 * p + k : ℕ) : ℤ) = 1) := by
    intro k hk
    rw [mem_image_val]
    constructor
    · rintro ⟨h, hm⟩
      exact (hBf ⟨k, h⟩).1.mp hm
    · intro h
      exact ⟨by omega, (hBf ⟨k, by omega⟩).1.mpr h⟩
  have hSYm : ∀ k : ℕ, k ≤ w → ((k : ℤ) ∈ SY ↔ Yw H ((1 * p + k : ℕ) : ℤ) = 1) := by
    intro k hk
    rw [mem_image_val]
    constructor
    · rintro ⟨h, hm⟩
      exact (hBf ⟨k, h⟩).2.mp hm
    · intro h
      exact ⟨by omega, (hBf ⟨k, by omega⟩).2.mpr h⟩
  have hcard : SX.card = SY.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
    exact Bf.card_rows_eq_card_cols
  have hSXb : ∀ x ∈ SX, 0 ≤ x ∧ x ≤ w := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    have := i.isLt
    exact ⟨by positivity, by omega⟩
  have hSYb : ∀ y ∈ SY, 0 ≤ y ∧ y ≤ w := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    have := i.isLt
    exact ⟨by positivity, by omega⟩
  -- the lists of the first window and the pins
  have hH1 : ∀ k : ℕ, k ≤ w →
      Xw H (k : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
      Yw H (k : ℤ) = (if ((k : ℤ) ∈ SY ∨ k = t) then 1 else 0) := by
    intro k hk
    refine ⟨word_ite (hbX k (by omega)) ?_, word_ite (hbY k (by omega)) ?_⟩
    · rw [hSXm k hk]; exact hXF k hk
    · rw [hSYm k hk]; exact hYF k hk
  have hH3 : ∀ j : ℕ, 0 < j → j < M → ∀ k : ℕ, k ≤ w →
      Xw H ((j * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SX then 1 else 0) ∧
      Yw H ((j * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0) := by
    intro j hj hjM k hk
    have hv := hle j k hjM.le hk
    obtain ⟨e1, e2⟩ := hpin j hj hjM k hk
    refine ⟨word_ite (hbX _ hv) ?_, word_ite (hbY _ hv) ?_⟩
    · rw [e1, hSXm k hk]
    · rw [e2, hSYm k hk]
  -- the lists of the last window, through the turned reading
  have hlast : ∀ k : ℕ, k ≤ w →
      Xw H ((M * p + k : ℕ) : ℤ) = (if ((k : ℤ) ∈ SX ∨ k = w - t') then 1 else 0) ∧
      Yw H ((M * p + k : ℕ) : ℤ) = (if (k : ℤ) ∈ SY then 1 else 0) := by
    intro k hk
    have hv : M * p + k ≤ span H := by omega
    have hrot := terminal_closed_words_rotate hH (x := ((M * p + k : ℕ) : ℤ)) (by positivity)
      (by exact_mod_cast hv)
    have hpos : (span H : ℤ) - ((M * p + k : ℕ) : ℤ) = ((w - k : ℕ) : ℤ) := by
      rw [hspZ]
      push_cast [Nat.cast_sub hk]
      ring
    rw [hpos] at hrot
    have hrefl := reflect_pin_words hH hspH (j := M - 1) (j' := 1) (by omega) (x := w - k)
      (by omega)
    have hq : w - (w - k) = k := by omega
    rw [hq] at hrefl
    obtain ⟨e1, e2⟩ := hpin (M - 1) (by omega) (by omega) k hk
    refine ⟨word_ite (hbX _ hv) ?_, word_ite (hbY _ hv) ?_⟩
    · rw [← hrot.2, hYT (w - k) (by omega), hrefl.2, e1, hSXm k hk]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by omega)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by omega)
    · rw [← hrot.1, hXT (w - k) (by omega), hrefl.1, e2, hSYm k hk]
  -- the extra positions are absent from the pin lists
  have hsxn : ((w - t' : ℕ) : ℤ) ∉ SX := by
    rw [hSXm _ (by omega)]
    have hrefl := reflect_pin_words hH hspH (j := M - 1) (j' := 1) (by omega) (x := t')
      (by omega)
    obtain ⟨e1, -⟩ := hpin (M - 1) (by omega) (by omega) (w - t') (by omega)
    rw [← e1, ← hrefl.2]
    exact hY0T
  have htxn : (t : ℤ) ∉ SY := by
    rw [hSYm t ht]
    exact hY0F
  exact chart_words_of_lists (M := M) (p := p) (w := w) (sx := w - t') (tx := t) (SX := SX)
    (SY := SY) hH hspH hw0 hSXb hSYb hcard (by omega) (by omega) (by omega) hsxn htxn hH1
    (fun k hk => hlast k hk) hH3

/-- **The calibrated overlap of the all-east mate at `c ≤ d`, `M ≥ 2`.**  The first-row-removed
defect of the forward reading vanishes, and the interior bands agree on and above the diagonal. -/
theorem all_east_calibration_of_defect {H : Diagram} {χ : Chart} {s₀ : ℤ} {N : ℕ}
    (hEnt : AllEastEntrance H χ s₀ N) (hM3 : 2 ≤ span χ.D) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1)
    (hE : dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width 1 - oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width 0) = 0)
    (hMark : ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y) :
    AllEastCalibrationPins H χ := by
  have hEnt' := hEnt
  obtain ⟨hχ, -, hs, hI, hW, hHH, hph, hshort, hNF, -, -, hAE⟩ := hEnt'
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  exact all_east_calibration_of_flags hEnt hM3 hH hNH
    (all_east_flag_moves_of_defect hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE hM3 hE) hMark

/-- **The defect at the reader start.**  At an entrance whose terminal start `c`, terminal span
`d = w - c` and grid count `M` satisfy `cond c d M`, the first-row-removed defect of the forward
reading vanishes at the reader start `c`.
Superseded: `allEastFlagsAt_unconditional` and `allEastWordsOfStationary_all` do not use it. -/
def AllEastDefectAt (cond : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
    ∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1) (c : Fin (χ.ω.width + 1)),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
      cond c.val (χ.ω.width - c.val) (span χ.D) →
        dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
          χ.ω.width 1 - oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
          χ.ω.width 0) = 0

/-- Two grids, with the terminal start at most the terminal span. -/
def AllEastTwoGridsLe : ℕ → ℕ → ℕ → Prop := fun c d M => M = 2 ∧ c ≤ d

/-- **The cap words and pin words of the all-east mate for entrances with `c ≤ d` and at least two
grids.**  They follow from the stationarity of the interior marked windows and the vanishing of the
defect at the reader start; the private stationarity is not consumed.
Superseded: `allEastWordsOfStationary_all`. -/
theorem allEastWordsOfStationary_of_defect {cond : ℕ → ℕ → ℕ → Prop}
    (hcond : ∀ c d M : ℕ, cond c d M → c ≤ d ∧ 2 ≤ M) (hDef : AllEastDefectAt cond) :
    AllEastWordsOfStationary cond := by
  intro H χ s₀ N hEnt c hcR hc _hpriv hMark
  obtain ⟨hcd, hM2⟩ := hcond _ _ _ hc
  have hEnt' := hEnt
  obtain ⟨-, hH, -, -, -, -, -, -, -, hNH, -, -⟩ := hEnt'
  exact allEastChartWords_of_calibrationPins (all_east_calibration_of_defect hEnt hM2 hH hNH
    (hDef H χ s₀ N hEnt hH hNH c hcR hc) (hMark hH hNH))

/-- Item 2 of the all-east exit: the words for `c ≤ d` and `M ≥ 3`.
Superseded: `allEastWordsOfStationary_interior_unconditional`. -/
theorem allEastWordsOfStationary_interior (hDef : AllEastDefectAt AllEastInterior) :
    AllEastWordsOfStationary AllEastInterior :=
  allEastWordsOfStationary_of_defect (fun c d M h => ⟨h.1, by have := h.2; omega⟩) hDef

/-- Item 4 of the all-east exit, with the terminal start at most the terminal span: the words
for two grids.  The two-grid entrances with `d < c` belong to the large start.
Superseded: `allEastWordsOfStationary_twoGrids_unconditional`. -/
theorem allEastWordsOfStationary_twoGridsLe (hDef : AllEastDefectAt AllEastTwoGridsLe) :
    AllEastWordsOfStationary AllEastTwoGridsLe :=
  allEastWordsOfStationary_of_defect (fun c d M h => ⟨h.2, by have := h.1; omega⟩) hDef

/-- **The proper legal chart of the all-east mate from its flag moves and the private
stationarity.** -/
theorem all_east_chart_of_flags_private {H : Diagram} {χ : Chart} {s₀ : ℤ} {N : ℕ}
    (hEnt : AllEastEntrance H χ s₀ N) (hM3 : 2 ≤ span χ.D) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hFlags : AllEastFlagMoves H χ hH hNH)
    (hMark : ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y)
    (hpriv : OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ) := by
  obtain ⟨hcal, hpins⟩ := all_east_calibration_of_flags hEnt hM3 hH hNH hFlags hMark
  obtain ⟨hχ, -, hs, hI, hW, -, -, -, -, -, -, -⟩ := hEnt
  exact ordinary_chart_of_calibration_pin_private hχ hW hI hH hs hcal hpins hpriv

/-- **The proper legal chart of the all-east mate at `c ≤ d`, `M ≥ 2`, from the private
stationarity.**  The vanishing of the defect and the stationarity of the interior marked windows
are the only other inputs. -/
theorem all_east_chart_of_defect_private {H : Diagram} {χ : Chart} {s₀ : ℤ} {N : ℕ}
    (hEnt : AllEastEntrance H χ s₀ N) (hM3 : 2 ≤ span χ.D) (hH : IsConnectedSkew H)
    (hNH : span H = N + 1)
    (hE : dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width 1 - oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width 0) = 0)
    (hMark : ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y)
    (hpriv : OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ) := by
  obtain ⟨hcal, hpins⟩ := all_east_calibration_of_defect hEnt hM3 hH hNH hE hMark
  obtain ⟨hχ, -, hs, hI, hW, -, -, -, -, -, -, -⟩ := hEnt
  exact ordinary_chart_of_calibration_pin_private hχ hW hI hH hs hcal hpins hpriv

/-- **The all-east exit for entrances with `c ≤ d` and at least two grids.**  The proper legal chart
of the mate follows from the private stationarity and the vanishing of the defect at the reader
start; the stationarity of the interior marked windows is unconditional. -/
theorem all_east_interior_chart {cond : ℕ → ℕ → ℕ → Prop}
    (hcond : ∀ c d M : ℕ, cond c d M → c ≤ d ∧ 2 ≤ M) (hDef : AllEastDefectAt cond)
    {H : Diagram} {χ : Chart} {s₀ : ℤ} {N : ℕ} (hEnt : AllEastEntrance H χ s₀ N)
    (hH : IsConnectedSkew H) (hNH : span H = N + 1) (c : Fin (χ.ω.width + 1))
    (hcR : ∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
      BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c)
    (hc : cond c.val (χ.ω.width - c.val) (span χ.D))
    (hpriv : OrdinaryPrivateStationary H χ.ω.period.toNat χ.ω.width) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ) :=
  all_east_chart_of_defect_private hEnt (hcond _ _ _ hc).2 hH hNH
    (hDef H χ s₀ N hEnt hH hNH c hcR hc)
    (allEastMarkedStationary_unconditional H χ s₀ N hEnt hH hNH) hpriv

/-- **The flag moves at the reader start.**  At an entrance whose terminal start `c`, terminal span
`d = w - c` and grid count `M` satisfy `cond c d M`, the flag moves hold. -/
def AllEastFlagsAt (cond : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
    ∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1) (c : Fin (χ.ω.width + 1)),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
      cond c.val (χ.ω.width - c.val) (span χ.D) → AllEastFlagMoves H χ hH hNH

/-- **The cap words and pin words of the all-east mate from the flag moves, for any entrance.**
The calibrated overlap, its uniqueness on words and the pin words follow from the flag moves and
the unconditional stationarity of the interior marked windows; neither the position of the
terminal start nor the private stationarity is used. -/
theorem allEastWordsOfStationary_of_flags {cond : ℕ → ℕ → ℕ → Prop}
    (hFl : AllEastFlagsAt cond) : AllEastWordsOfStationary cond := by
  intro H χ s₀ N hEnt c hcR hc _hpriv hMark
  have hEnt' := hEnt
  obtain ⟨hχ, hH, hs, hI, hW, -, -, -, -, hNH, -, -⟩ := hEnt'
  obtain ⟨hM, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  exact allEastChartWords_of_calibrationPins (all_east_calibration_of_flags hEnt hM hH hNH
    (hFl H χ s₀ N hEnt hH hNH c hcR hc) (hMark hH hNH))

/-- The defect gives the flag moves. -/
theorem allEastFlagsAt_of_defect {cond : ℕ → ℕ → ℕ → Prop} (hDef : AllEastDefectAt cond) :
    AllEastFlagsAt cond := by
  intro H χ s₀ N hEnt hH hNH c hcR hc
  have hEnt' := hEnt
  obtain ⟨hχ, -, hs, hI, hW, hHH, hph, hshort, hNF, -, -, hAE⟩ := hEnt'
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, -⟩ := ordinary_one_tail_original_grid hχ hW hI hH hs
  exact all_east_flag_moves_of_defect hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE hM
    (hDef H χ s₀ N hEnt hH hNH c hcR hc)

/-- Item 3 of the all-east exit: the words for the large start `d < c`, from the flag moves. -/
theorem allEastWordsOfStationary_largeStart (hFl : AllEastFlagsAt AllEastLargeStart) :
    AllEastWordsOfStationary AllEastLargeStart :=
  allEastWordsOfStationary_of_flags hFl

end SkewRestorationBash
