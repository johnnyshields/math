/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceCellCapsChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceCapsChart
import SkewRestorationClock.Strip.WordsFigCriterion

/-!
# The low selections of a child board of an occurrence agree with those of the parent

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): the first `w + 1` selected columns and rows of the board of an occurrence
opening at `a` are those of the parent at `a + x`, with the opening itself removed from the
columns.  `low_sel_of_words` turns equal head words of the parent at `a` and at `0` into the
equality of the positions `≤ w` of the selections of the parent board and of the first child board.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Compensation SkewRestorationClock.Grid
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries

/-- **The positions `≤ w` of the selections of the parent and of the first child agree.** -/
theorem low_sel_of_words {n : ℕ} {P : Profile n} {f : Lambda} {s w : ℕ} (O : ProfileOcc P f s)
    (hr : 0 < O.r) (hws : w < s) (ha : 1 ≤ O.a 1) (hap : O.a 1 + w < Prof.span P)
    (hwords : ∀ x, x ≤ w → wordX P.cells (O.a 1 + x) = wordX P.cells x ∧
      wordY P.cells (O.a 1 + x) = wordY P.cells x)
    {LS : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CS IS : Finset (Fin (s + 1))}
    (h : IsChildBoard O.mate 0 LS CS IS) :
    (∀ c < w + 1, c ∈ posSet (Finset.univ.image (Prof.properCol P)) ↔ c ∈ posSet CS) ∧
      ∀ c < w + 1, c ∈ posSet (Finset.univ.image (Prof.properRow P)) ↔ c ∈ posSet IS := by
  obtain ⟨-, hC, hI⟩ := h
  have e0 : O.e 0 = O.a 1 + s := O.e_eq 0 hr
  have hQc : O.mate.Qc = OccFlags.Qc (profCols P) O.r O.a := rfl
  have hQr : O.mate.Qr = OccFlags.Qr (profRows P) O.r O.e := rfl
  have hm1 : (O.mate).a (0 + 1) = O.a 1 := rfl
  have hm2 : (O.mate).e 0 = O.e 0 := rfl
  have key : ∀ x, x ≤ w → (O.a 1 + x ∈ (Finset.range O.r).image (fun j => O.a (j + 1)) ↔ x = 0) ∧
      (O.a 1 + x ∈ (Finset.range O.r).image O.e ↔ x = s) := fun x hx => by
    have := occ_window_flags O hr (x := x) (by omega)
    simpa using this
  have inWin : ∀ (S : Finset ℕ) (x : ℕ), x ≤ w →
      (O.a 1 + x ∈ window S (O.a 1) (O.e 0 + 1) ↔ O.a 1 + x ∈ S) := by
    intro S x hx
    unfold window above
    simp only [Finset.mem_filter]
    constructor
    · intro h; exact h.1.1
    · intro h; exact ⟨⟨h, by omega⟩, by omega⟩
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hk1 : c ≤ Prof.span P := by omega
    have hk2 : O.a 1 + c ≤ Prof.span P := by omega
    have A : c ∈ posSet (Finset.univ.image (Prof.properCol P)) ↔ c ∈ profCols P :=
      ⟨fun ⟨hh, hm⟩ => (mem_imgCol P ⟨c, hh⟩).1 hm,
        fun hm => ⟨by omega, (mem_imgCol P ⟨c, by omega⟩).2 hm⟩⟩
    have B : c ∈ posSet CS ↔ (O.a 1 + c ∈ profCols P ∧ c ≠ 0) := by
      constructor
      · rintro ⟨hh, hm⟩
        have := (hC c hh).1 hm
        rw [hm1, hm2, hQc] at this
        rw [inWin _ c (by omega)] at this
        unfold OccFlags.Qc at this
        rw [Finset.mem_sdiff] at this
        exact ⟨this.1, fun h0 => this.2 ((key c (by omega)).1.2 h0)⟩
      · rintro ⟨hm, hc0⟩
        refine ⟨by omega, (hC c (by omega)).2 ?_⟩
        rw [hm1, hm2, hQc, inWin _ c (by omega)]
        unfold OccFlags.Qc
        rw [Finset.mem_sdiff]
        exact ⟨hm, fun h0 => hc0 ((key c (by omega)).1.1 h0)⟩
    rw [A, B, ← col_iff_flags P hk1, ← col_iff_flags P hk2, (hwords c (by omega)).2]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · have hk1 : c ≤ Prof.span P := by omega
    have hk2 : O.a 1 + c ≤ Prof.span P := by omega
    have A : c ∈ posSet (Finset.univ.image (Prof.properRow P)) ↔ c ∈ profRows P :=
      ⟨fun ⟨hh, hm⟩ => (mem_imgRow P ⟨c, hh⟩).1 hm,
        fun hm => ⟨by omega, (mem_imgRow P ⟨c, by omega⟩).2 hm⟩⟩
    have B : c ∈ posSet IS ↔ O.a 1 + c ∈ profRows P := by
      constructor
      · rintro ⟨hh, hm⟩
        have := (hI c hh).1 hm
        rw [hm1, hm2, hQr] at this
        rw [inWin _ c (by omega)] at this
        unfold OccFlags.Qr at this
        rw [Finset.mem_sdiff] at this
        exact this.1
      · intro hm
        refine ⟨by omega, (hI c (by omega)).2 ?_⟩
        rw [hm1, hm2, hQr, inWin _ c (by omega)]
        unfold OccFlags.Qr
        rw [Finset.mem_sdiff]
        exact ⟨hm, fun h0 => by have := (key c (by omega)).2.1 h0; omega⟩
    rw [A, B, ← row_iff_flags P hk1, ← row_iff_flags P hk2, (hwords c (by omega)).1]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

/-- **The head words of the source at an occurrence opening at `i p` are those at `0`**, for the
coarse cell of the outer with outer bits `(0, 1)` at `i` (`compose_head_words_cross`). -/
theorem source_head_words {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (St : Setting p w s f P₁ P₂) (hs : s = p + w) {i : ℕ}
    (hi : St.O₁.a 1 = i * p) :
    ∀ x, x ≤ w → wordX P₁.cells (St.O₁.a 1 + x) = wordX P₁.cells x ∧
      wordY P₁.cells (St.O₁.a 1 + x) = wordY P₁.cells x := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨-, hiM, -, -, -, bx, bY, -⟩ :=
    source_cell_outer hχ hch hper hwid hM hM1 hw St hs (k := 0) St.O₁.r_pos hi
  obtain ⟨u, hu⟩ := hch
  have hv : ∃ v, χ.ω.compose χ.D = translate v P₁.cells := ⟨-u, Windows.eq_translate_symm hu⟩
  have hsp : Prof.span P₁ = (M' + 1) * p + χ.ω.width := by
    have := prof_span_of_composite (P := P₁) hω hωp hD hu
    rw [hM] at this; exact this
  obtain ⟨s', t', hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s' to ℕ using hs0
  lift t' to ℕ using ht0
  intro x hx
  have hip : i * p + x ≤ Prof.span P₁ := by
    have : (i + 1) * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
    have e : (i + 1) * p = i * p + p := by ring
    rw [hsp]; omega
  have hx0 : x ≤ Prof.span P₁ := by omega
  have hcross := compose_head_words_cross hω hωp hp2 hph hD hD (j := i) (j' := 0)
    (by omega) (by omega) (by rw [bx, wordX_zero]) (by rw [bY, wordY_zero]) (r := x)
    (by omega)
  rw [zero_mul, zero_add] at hcross
  rw [hi, (word_cells_of_translate hv hip).1, (word_cells_of_translate hv hip).2,
    (word_cells_of_translate hv hx0).1, (word_cells_of_translate hv hx0).2]
  exact hcross

/-- **The caps of the first source cell against the parent.**  The initial head of a child board
of the source occurrence agrees off the first row with the head of the parent at `p` and at
`M' p`. -/
theorem source_child_caps {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (hh1 : heightB χ.D 1 = 1) (hh : heightB χ.D (M' - 1) = 1)
    (St : Setting p w s f P₁ P₂) (hs : s = p + w)
    {LS : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CS IS : Finset (Fin (s + 1))}
    (h : IsChildBoard St.O₁.mate 0 LS CS IS) (cS1 : IsCut LS (w + 1)) :
    InitialCap (Operators.blk (projOp s LS jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) p p
          (w + 1)) ∧
      InitialCap (Operators.blk (projOp s LS jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) (M' * p)
          (M' * p) (w + 1)) := by
  obtain ⟨hspan, cw, cp, cpw, ca, caw, cb⟩ := chart_P1_cuts hχ hch hper hwid hM hM1 hw hh1 hh
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hD : IsConnectedSkew χ.D := hχ.1
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨u, hu⟩ := hch
  have hv : ∃ v, χ.ω.compose χ.D = translate v P₁.cells := ⟨-u, Windows.eq_translate_symm hu⟩
  have hLH := Domino.chart_largeHeights (χ := χ) (p := p) ⟨hχ, hper⟩ (v := u) hu
  have hsp : Prof.span P₁ = (M' + 1) * p + χ.ω.width := by
    have := prof_span_of_composite (P := P₁) hω hωp hD hu
    rw [hM] at this; exact this
  obtain ⟨i, hi, hi1, -⟩ := occOnGrid_of_largeHeights_len (t := 1) hv hsp hLH le_rfl
    (by rw [hs, hwid]; ring) St.O₁ 1 le_rfl St.O₁.r_pos
  obtain ⟨-, hiM, -⟩ := source_cell_outer hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs (k := 0)
    St.O₁.r_pos hi
  have hwords := source_head_words hχ ⟨u, hu⟩ hper hwid hM hM1 hw St hs hi
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hip : i * p + w < Prof.span P₁ := by
    have : (i + 1) * p ≤ M' * p := Nat.mul_le_mul_right p hiM
    have e : (i + 1) * p = i * p + p := by ring
    rw [hspan]; omega
  have hpos : 1 ≤ St.O₁.a 1 := by rw [hi]; exact Nat.mul_pos hi1 (by omega)
  obtain ⟨lowC, lowI⟩ := low_sel_of_words St.O₁ St.O₁.r_pos (by omega) hpos
    (by rw [hi]; exact hip) hwords h
  have hL := Prof.isPaddedInverse_properPaddedInverse P₁
  have h0 := Prof.properPadded_zero_notMem P₁
  have hY := h.1
  have h0Y : (0 : Fin (s + 1)) ∉ CS := (ischild_zero_last St.O₁.mate St.O₁.r_pos h).1
  have hinc := chart_P1_incl hχ ⟨u, hu⟩ hper hwid
  have hMp1 : M' * p + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hwp : p + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hw₀ : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by omega
  have hw₂ : 0 + (w + 1) ≤ s + 1 := by omega
  have i1 := hinc p ⟨1, le_rfl, by omega, (one_mul p).symm⟩ hwp
  have i2 := hinc (M' * p) ⟨M', hM1, by omega, rfl⟩ hMp1
  have cS : IsCut LS (0 + (w + 1)) := by simpa using cS1
  exact ⟨initialCap_of_incl hL h0 hY h0Y hwp hw₂ hw₀ cp cpw cS lowC lowI i1.1 i1.2.1,
    initialCap_of_incl hL h0 hY h0Y hMp1 hw₂ hw₀ ca caw cS lowC lowI i2.1 i2.2.1⟩

end SkewRestorationClock.Cell
