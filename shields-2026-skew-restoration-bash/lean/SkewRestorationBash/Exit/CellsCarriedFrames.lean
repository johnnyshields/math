/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsCarriedNative
import SkewRestorationBash.Exit.CellsWindowsRotate
import SkewRestorationBash.Exit.CellsFreeHeadWords
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailStationary

/-!
# The two frames of a carried mark, and the transfer of native tables

A mark carried with its native data (`CellsCarriedNative`) is the admitted mark `γ` or its half-turn.
`carried_frame` reads off, at the mark's own phases, whether its case, phases and overlap words are
those of the chart's mark or of the half-turned chart mark.  The native zero and one tables depend on a
mark only through its case and its overlap words, so they transfer (`NativeZeroTable.transfer`,
`NativeOneTable.transfer`), and `cellsHeadWordsAt_of_tables_w` then turns the flags of a free head
into `CellsHeadWordsAt` for the carried mark.  The seam word at the grid is the `i = 0` flag of the same
head window (`cellsSeamWordsAt_of_tables`).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- `cellsHeadWordsAt_of_tables` with the width of the native read as a parameter. -/
theorem cellsHeadWordsAt_of_tables_w {H : Diagram} (hH : IsConnectedSkew H) {ω : MarkedInner}
    (hω : ω.IsLegalNonempty) {s t : ℤ} (hph : ω.IsPhases s t) (hp : 2 ≤ ω.period) {w : ℕ}
    (hw : ω.width = w) {L : H8NativeRead w} (hZ : NativeZeroTable ω s t L)
    (hO : NativeOneTable ω s t L) {g : ℕ} (hg : g * ω.period.toNat + w ≤ span H)
    (hfl : (∀ i : Fin (w + 1), (i ∈ L.zero.rows ↔ Xw H ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (i ∈ L.zero.cols ↔ Yw H ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1)) ∨
      (∀ i : Fin (w + 1), (i ∈ L.one.rows ↔ Xw H ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (i ∈ L.one.cols ↔ Yw H ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1))) :
    CellsHeadWordsAt H ω s t g := by
  subst hw
  exact cellsHeadWordsAt_of_tables hH hω hph hp hZ hO hg hfl

/-- The zero table of a native read depends on the mark only through its case and the words of its
overlap up to the width. -/
theorem NativeZeroTable.transfer {ω η : MarkedInner} {s t : ℤ} {w : ℕ} {L : H8NativeRead w}
    (hcase : ω.case = η.case)
    (hW : ∀ x : ℤ, 0 ≤ x → x ≤ w → Xw ω.W x = Xw η.W x ∧ Yw ω.W x = Yw η.W x)
    (h : NativeZeroTable η s t L) : NativeZeroTable ω s t L := by
  intro i
  have hx := hW i.val (by omega) (by have := i.isLt; omega)
  have e1 : nativeGridRowWord ω s t i.val 0 0 = nativeGridRowWord η s t i.val 0 0 := by
    unfold nativeGridRowWord; rw [hcase, hx.1]
  have e2 : nativeGridColWord ω s t i.val 0 0 = nativeGridColWord η s t i.val 0 0 := by
    unfold nativeGridColWord; rw [hcase, hx.2]
  rw [e1, e2]; exact h i

/-- The one table, likewise. -/
theorem NativeOneTable.transfer {ω η : MarkedInner} {s t : ℤ} {w : ℕ} {L : H8NativeRead w}
    (hcase : ω.case = η.case)
    (hW : ∀ x : ℤ, 0 ≤ x → x ≤ w → Xw ω.W x = Xw η.W x ∧ Yw ω.W x = Yw η.W x)
    (h : NativeOneTable η s t L) : NativeOneTable ω s t L := by
  intro i
  have hx := hW i.val (by omega) (by have := i.isLt; omega)
  have e1 : nativeGridRowWord ω s t i.val 1 1 = nativeGridRowWord η s t i.val 1 1 := by
    unfold nativeGridRowWord; rw [hcase, hx.1]
  have e2 : nativeGridColWord ω s t i.val 1 1 = nativeGridColWord η s t i.val 1 1 := by
    unfold nativeGridColWord; rw [hcase, hx.2]
  rw [e1, e2]; exact h i

/-- **The overlap words of the half-turns agree.**  Two nonempty marks with the same overlap words up
to the width and the same displacement have half-turns with the same overlap words up to the width. -/
theorem rotate_overlap_words {γ η : MarkedInner} (hγ : γ.IsLegalNonempty) (hη : η.IsLegalNonempty)
    (hwid : γ.width = η.width)
    (hW : ∀ x : ℤ, 0 ≤ x → x ≤ η.width → Xw γ.W x = Xw η.W x ∧ Yw γ.W x = Yw η.W x) :
    ∀ x : ℤ, 0 ≤ x → x ≤ η.width →
      Xw γ.rotate.W x = Xw η.rotate.W x ∧ Yw γ.rotate.W x = Yw η.rotate.W x := by
  intro x h0 h1
  have cγ : IsConnectedSkew γ.W := hγ.nonemptyMark.2.1
  have cη : IsConnectedSkew η.W := hη.nonemptyMark.2.1
  have uγ : IsConnectedSkew γ.upper := by
    exact isConnectedSkew_translate _ cγ
  have uη : IsConnectedSkew η.upper := by
    exact isConnectedSkew_translate _ cη
  have spγ : span γ.upper = η.width := by
    unfold MarkedInner.upper; rw [SkewGluing.span_translate]; exact hwid
  have spη : span η.upper = η.width := by
    unfold MarkedInner.upper; rw [SkewGluing.span_translate]; rfl
  have hk : (η.width : ℤ) - x ≤ span γ.W := by
    have : span γ.W = γ.width := rfl
    omega
  have hk' : (η.width : ℤ) - x ≤ span η.W := by
    have : span η.W = η.width := rfl
    omega
  have h0' : (0 : ℤ) ≤ (η.width : ℤ) - x := by omega
  have a : Xw γ.upper ((η.width : ℤ) - x) = Xw γ.W ((η.width : ℤ) - x) ∧
      Yw γ.upper ((η.width : ℤ) - x) = Yw γ.W ((η.width : ℤ) - x) := words_translate_all cγ γ.v h0' hk
  have b : Xw η.upper ((η.width : ℤ) - x) = Xw η.W ((η.width : ℤ) - x) ∧
      Yw η.upper ((η.width : ℤ) - x) = Yw η.W ((η.width : ℤ) - x) := words_translate_all cη η.v h0' hk'
  have c := hW ((η.width : ℤ) - x) h0' (by omega)
  have eX : Xw (SkewGluing.rotate γ.upper) x = Yw γ.upper ((span γ.upper : ℤ) - x) :=
    Xw_rotate_eq uγ h0 (by rw [spγ]; exact h1)
  have eY : Yw (SkewGluing.rotate γ.upper) x = Xw γ.upper ((span γ.upper : ℤ) - x) :=
    Yw_rotate_eq uγ h0 (by rw [spγ]; exact h1)
  have fX : Xw (SkewGluing.rotate η.upper) x = Yw η.upper ((span η.upper : ℤ) - x) :=
    Xw_rotate_eq uη h0 (by rw [spη]; exact h1)
  have fY : Yw (SkewGluing.rotate η.upper) x = Xw η.upper ((span η.upper : ℤ) - x) :=
    Yw_rotate_eq uη h0 (by rw [spη]; exact h1)
  rw [spγ] at eX eY
  rw [spη] at fX fY
  change Xw (SkewGluing.rotate γ.upper) x = Xw (SkewGluing.rotate η.upper) x ∧
    Yw (SkewGluing.rotate γ.upper) x = Yw (SkewGluing.rotate η.upper) x
  refine ⟨?_, ?_⟩
  · rw [eX, fX, a.2, b.2, c.2]
  · rw [eY, fY, a.1, b.1, c.1]

/-- **The two frames of a carried mark.**  A mark carried with its native data has, at its own
phases, either the chart's case, phases and overlap words, or those of the half-turned chart mark. -/
theorem carried_frame {χ : Chart} {ω : MarkedInner} (hcn : CellsCarriedNative χ ω)
    (hw1 : 1 ≤ χ.ω.width) (hχ : χ.ω.IsLegalNonempty) {s t s0 t0 : ℤ}
    (h0 : χ.ω.IsPhases s0 t0) (hph : ω.IsPhases s t) :
    ω.IsLegalNonempty ∧
      ((s = s0 ∧ t = t0 ∧ ω.case = χ.ω.case ∧
        ∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.width → Xw ω.W x = Xw χ.ω.W x ∧ Yw ω.W x = Yw χ.ω.W x) ∨
      (s = χ.ω.widthZ - t0 ∧ t = χ.ω.widthZ - s0 ∧ ω.case = χ.ω.rotate.case ∧
        ∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.width →
          Xw ω.W x = Xw χ.ω.rotate.W x ∧ Yw ω.W x = Yw χ.ω.rotate.W x)) := by
  obtain ⟨γ, hγ, hcase, hv, hwid, hphγ, hW, -, hω⟩ := hcn hw1
  rcases hω with rfl | rfl
  · refine ⟨hγ, Or.inl ?_⟩
    have := isPhases_unique ((hphγ s t).mp hph) h0
    exact ⟨this.1, this.2, hcase, hW⟩
  · refine ⟨hγ.rotate, Or.inr ?_⟩
    have hr := hγ.isPhases_rotate ((hphγ s0 t0).mpr h0)
    have hwz : γ.widthZ = χ.ω.widthZ := by
      unfold MarkedInner.widthZ; rw [hwid]
    rw [hwz] at hr
    have := isPhases_unique hph hr
    refine ⟨this.1, this.2, ?_, ?_⟩
    · change γ.case.rotate = χ.ω.case.rotate
      rw [hcase]
    · exact rotate_overlap_words hγ hχ hwid hW

/-- Off the holes the native words at the seam position are the words of the inner at the period. -/
theorem nativeGrid_seam_eq_inner {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hp : 2 ≤ ω.period) (a b : ℤ) :
    (0 ∉ holesB ω.case s t → nativeGridRowWord ω s t 0 a b = Xw ω.E ω.period) ∧
    (0 ∉ holesA ω.case s t → nativeGridColWord ω s t 0 a b = Yw ω.E ω.period) := by
  have hU : IsConnectedSkew ({(0, 0)} : Diagram) := isConnectedSkew_singleton _
  have hs : 1 ≤ span ({(0, 0)} : Diagram) := by exact_mod_cast span_pos hU
  have h2 := native_grid_all_closed_words hω hph hp hU (j := 1) (x := 0) (by omega)
    (by exact_mod_cast hs) le_rfl (by have := hω.width_pos; omega)
  rw [compose_zero_cell] at h2
  simp only [one_mul, add_zero] at h2
  constructor
  · intro hh
    rw [nativeGridRowWord_off_holes ω s t 0 a b _ _ hh, ← h2.1]
  · intro hh
    rw [nativeGridColWord_off_holes ω s t 0 a b _ _ hh, ← h2.2]

/-- **The seam words at a free grid from a native table.**  If the closed words of the mate at the
positions `g p + i` are the rows and columns of the zero table, or of the one table, then the mate has
the seam words of the mark at the grid `g`. -/
theorem cellsSeamWordsAt_of_tables {H : Diagram} (hH : IsConnectedSkew H) {ω : MarkedInner}
    (hω : ω.IsLegalNonempty) {s t : ℤ} (hph : ω.IsPhases s t) (hp : 2 ≤ ω.period) {w : ℕ}
    (hw : ω.width = w) {L : H8NativeRead w} (hZ : NativeZeroTable ω s t L)
    (hO : NativeOneTable ω s t L) {g : ℕ} (hg : g * ω.period.toNat + w ≤ span H)
    (hfl : (∀ i : Fin (w + 1), (i ∈ L.zero.rows ↔ Xw H ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (i ∈ L.zero.cols ↔ Yw H ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1)) ∨
      (∀ i : Fin (w + 1), (i ∈ L.one.rows ↔ Xw H ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (i ∈ L.one.cols ↔ Yw H ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1))) :
    (0 ∉ holesB ω.case s t → Xw H ((g : ℤ) * ω.period) = Xw ω.E ω.period) ∧
    (0 ∉ holesA ω.case s t → Yw H ((g : ℤ) * ω.period) = Yw ω.E ω.period) := by
  subst hw
  have hpZ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hω.1.period_pos.le
  have hpos : ((g : ℤ) * ω.period) = ((g * ω.period.toNat + 0 + 0 : ℕ) : ℤ) := by
    push_cast; rw [hpZ]; ring
  rw [hpos]
  have hEs : (span ω.E : ℤ) = ω.period + ω.width := hω.span_eq
  have hEc := hω.isConnectedSkew_E
  have hper1 : (1 : ℤ) ≤ ω.period := by omega
  have hXb := Xw_bit hH (k := ((g * ω.period.toNat + 0 + 0 : ℕ) : ℤ)) (by positivity)
    (by push_cast; have : (span H : ℤ) ≥ g * ω.period.toNat + ω.width := by exact_mod_cast hg
        omega)
  have hYb := Yw_bit hH (k := ((g * ω.period.toNat + 0 + 0 : ℕ) : ℤ)) (by positivity)
    (by push_cast; have : (span H : ℤ) ≥ g * ω.period.toNat + ω.width := by exact_mod_cast hg
        omega)
  have hXe := Xw_bit hEc (k := ω.period) (by omega) (by omega)
  have hYe := Yw_bit hEc (k := ω.period) (by omega) (by omega)
  have hi : (0 : ℕ) < ω.width + 1 := by omega
  have z0 : ((⟨0, hi⟩ : Fin (ω.width + 1)).val : ℕ) = 0 := rfl
  constructor
  · intro hs
    have hn := (nativeGrid_seam_eq_inner hω hph hp 0 0).1 hs
    have hn1 := (nativeGrid_seam_eq_inner hω hph hp 1 1).1 hs
    rcases hfl with hf | hf
    · have h1 := (hf ⟨0, hi⟩).1
      have h2 := (hZ ⟨0, hi⟩).1
      simp only [Nat.cast_zero] at h1 h2
      rw [hn] at h2
      rcases hXb with hb | hb <;> rcases hXe with he | he <;> simp_all
    · have h1 := (hf ⟨0, hi⟩).1
      have h2 := (hO ⟨0, hi⟩).1
      simp only [Nat.cast_zero] at h1 h2
      rw [hn1] at h2
      rcases hXb with hb | hb <;> rcases hXe with he | he <;> simp_all
  · intro hs
    have hn := (nativeGrid_seam_eq_inner hω hph hp 0 0).2 hs
    have hn1 := (nativeGrid_seam_eq_inner hω hph hp 1 1).2 hs
    rcases hfl with hf | hf
    · have h1 := (hf ⟨0, hi⟩).2
      have h2 := (hZ ⟨0, hi⟩).2
      simp only [Nat.cast_zero] at h1 h2
      rw [hn] at h2
      rcases hYb with hb | hb <;> rcases hYe with he | he <;> simp_all
    · have h1 := (hf ⟨0, hi⟩).2
      have h2 := (hO ⟨0, hi⟩).2
      simp only [Nat.cast_zero] at h1 h2
      rw [hn1] at h2
      rcases hYb with hb | hb <;> rcases hYe with he | he <;> simp_all

/-- A high interior component of `H` shares the first and last `w + 1` diagonals of the chart's
inner. -/
def CarriedWin1 (χ : Chart) (H : Diagram) : Prop :=
  ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
    χ.ω.period.toNat ≤ span Y ∧
    MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E) χ.ω.width

/-- A high interior component of `H` shares them with the half-turned inner. -/
def CarriedWin2 (χ : Chart) (H : Diagram) : Prop :=
  ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
    χ.ω.period.toNat ≤ span Y ∧
    MarkWindows (SkewGluing.normalize (rotate χ.ω.E)) (SkewGluing.normalize Y) 0
      (span (rotate χ.ω.E)) χ.ω.width

/-- **The two frames of a carried mark, with the end windows of the mate's component.**  As
`carried_frame`, with the window statement that the frame's native data of the mate needs: in the first
frame the inner of the carried mark, a component of `H`, shares the end windows of the chart's inner, in
the second those of its half-turn (`windows_rotate`). -/
theorem carried_frame_windows {H : Diagram} {χ : Chart} {ω : MarkedInner}
    (hdata : CellsMarkData H χ ω) (hH : IsConnectedSkew H) (hcn : CellsCarriedNative χ ω)
    (hw1 : 1 ≤ χ.ω.width) (hχ : χ.ω.IsLegalNonempty) {s t s0 t0 : ℤ}
    (h0 : χ.ω.IsPhases s0 t0) (hph : ω.IsPhases s t) :
    ω.IsLegalNonempty ∧
      ((s = s0 ∧ t = t0 ∧ ω.case = χ.ω.case ∧
        (∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.width → Xw ω.W x = Xw χ.ω.W x ∧ Yw ω.W x = Yw χ.ω.W x) ∧
        CarriedWin1 χ H) ∨
      (s = χ.ω.widthZ - t0 ∧ t = χ.ω.widthZ - s0 ∧ ω.case = χ.ω.rotate.case ∧
        (∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.width →
          Xw ω.W x = Xw χ.ω.rotate.W x ∧ Yw ω.W x = Yw χ.ω.rotate.W x) ∧
        CarriedWin2 χ H)) := by
  obtain ⟨γ, hγ, hcase, hv, hwid, hphγ, hW, hM, hω⟩ := hcn hw1
  obtain ⟨-, -, -, Y, hY, hYs, hωE⟩ := hdata
  have hYc : IsConnectedSkew Y := isConnectedSkew_component
    (CornerGluing.IsSkew.interior hH.1) hY
  have hEc := hχ.isConnectedSkew_E
  have hspY : span Y = span χ.ω.E := span_eq_of_cellSchur_eq hYc hEc hYs
  have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hχ.span_eq
  have hpc : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hχ.1.period_pos.le
  have hpY : χ.ω.period.toNat ≤ span Y := by
    rw [hspY]
    have : (0 : ℤ) ≤ χ.ω.width := Int.natCast_nonneg _
    omega
  rcases hω with rfl | rfl
  · refine ⟨hγ, Or.inl ?_⟩
    have := isPhases_unique ((hphγ s t).mp hph) h0
    refine ⟨this.1, this.2, hcase, hW, Y, hY, hYc, hpY, ?_⟩
    rw [← hωE]; exact hM
  · refine ⟨hγ.rotate, Or.inr ?_⟩
    have hr := hγ.isPhases_rotate ((hphγ s0 t0).mpr h0)
    have hwz : γ.widthZ = χ.ω.widthZ := by
      unfold MarkedInner.widthZ; rw [hwid]
    rw [hwz] at hr
    have := isPhases_unique hph hr
    refine ⟨this.1, this.2, ?_, rotate_overlap_words hγ hχ hwid hW, Y, hY, hYc, hpY, ?_⟩
    · change γ.case.rotate = χ.ω.case.rotate
      rw [hcase]
    · have h2 := windows_rotate hM
      rw [span_rotate] at *
      have hY' : SkewGluing.rotate γ.E = Y := hωE
      rw [← hY']
      simpa [span_rotate] using h2

end SkewRestorationBash
