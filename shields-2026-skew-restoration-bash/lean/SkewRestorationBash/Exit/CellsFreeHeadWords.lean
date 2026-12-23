import SkewRestorationBash.Exit.CellsSourceHeadWords
import SkewRestorationBash.Exit.CellsRotateWords
import SkewRestorationBash.Exit.CellsZeroWords
import SkewRestorationBash.CentralOriginalGrid
import SkewRestorationBash.Exit.CellsFreeCuts

/-!
# Free singly-free heads: the `FreeAt` producer and the passage from native tables to head words

`freeAt_of_no_start` produces `FreeAt` at a grid from the absence of placed children at the two grids
(`original_pure_cell_all_grid_boundaries` supplies both boundary returns).  `cellsHeadWordsAt_of_tables`
turns the closed words of a head that are the rows and columns of the zero or of the one table of a
native read into `CellsHeadWordsAt`: both tables agree with the words of the inner off the holes.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- Off the holes the native row word does not depend on the ports. -/
theorem nativeGridRowWord_off_holes (ω : MarkedInner) (s t r a b a' b' : ℤ)
    (h : r ∉ holesB ω.case s t) :
    nativeGridRowWord ω s t r a b = nativeGridRowWord ω s t r a' b' := by
  cases hc : ω.case <;> simp_all [nativeGridRowWord, holesB]

/-- Off the holes the native column word does not depend on the ports. -/
theorem nativeGridColWord_off_holes (ω : MarkedInner) (s t r a b a' b' : ℤ)
    (h : r ∉ holesA ω.case s t) :
    nativeGridColWord ω s t r a b = nativeGridColWord ω s t r a' b' := by
  cases hc : ω.case <;> simp_all [nativeGridColWord, holesA]

/-- Off the holes the native words at any ports are the words of the inner. -/
theorem nativeGrid_words_eq_inner {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hp : 2 ≤ ω.period) (a b : ℤ) {r : ℤ} (hr0 : 0 < r)
    (hrw : r ≤ ω.widthZ) :
    (r ∉ holesB ω.case s t → nativeGridRowWord ω s t r a b = Xw ω.E r) ∧
    (r ∉ holesA ω.case s t → nativeGridColWord ω s t r a b = Yw ω.E r) := by
  have hU : IsConnectedSkew ({(0, 0)} : Diagram) := isConnectedSkew_singleton _
  have hs : (0 : ℕ) < span ({(0, 0)} : Diagram) := by
    have := span_pos hU; omega
  have h1 := source_head_words hω.1 (Or.inr ⟨hω.2, hph⟩) hp hU hs hr0 hrw
  have h2 := native_grid_all_closed_words hω hph hp hU (j := 0) (x := r) le_rfl
    (by have := span_pos hU; omega) hr0.le hrw
  simp only [Nat.cast_zero, zero_mul, zero_add] at h1 h2
  rw [compose_zero_cell] at h1 h2
  constructor
  · intro hh
    rw [nativeGridRowWord_off_holes ω s t r a b _ _ hh, ← h2.1]
  · intro hh
    rw [nativeGridColWord_off_holes ω s t r a b _ _ hh, ← h2.2]

/-- A legal mark of positive width has nonempty overlap, and its phases are middle phases. -/
theorem hasPhases_nonempty {ω : MarkedInner} (hω : ω.IsLegal) (hw : 0 < ω.widthZ) {s t : ℤ}
    (hph : ω.HasPhases s t) : ω.IsLegalNonempty ∧ ω.IsPhases s t := by
  rcases hph with ⟨hW, -, -⟩ | ⟨hne, hp⟩
  · exfalso
    have := MarkedInner.width_eq_zero_of_eq_empty hW
    have h0 : ω.widthZ = 0 := by unfold MarkedInner.widthZ; rw [this]; rfl
    omega
  · exact ⟨⟨hω, hne⟩, hp⟩

/-- **`CellsHeadWordsAt` from a native table.**  If the closed words of the mate at the positions
`g p + i` are the rows and columns of the zero table, or of the one table, of a native read, the mate
has the head words of the mark at the grid `g`.  Both tables agree with the inner's words off the
holes of the mark. -/
theorem cellsHeadWordsAt_of_tables {H : Diagram} (hH : IsConnectedSkew H) {ω : MarkedInner}
    (hω : ω.IsLegalNonempty) {s t : ℤ} (hph : ω.IsPhases s t) (hp : 2 ≤ ω.period)
    {L : H8NativeRead ω.width} (hZ : NativeZeroTable ω s t L) (hO : NativeOneTable ω s t L)
    {g : ℕ} (hg : g * ω.period.toNat + ω.width ≤ span H)
    (hfl : (∀ i : Fin (ω.width + 1), (i ∈ L.zero.rows ↔ Xw H ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (i ∈ L.zero.cols ↔ Yw H ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1)) ∨
      (∀ i : Fin (ω.width + 1), (i ∈ L.one.rows ↔ Xw H ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (i ∈ L.one.cols ↔ Yw H ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1))) :
    CellsHeadWordsAt H ω s t g := by
  intro r hr0 hrw
  have hpZ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hω.1.period_pos.le
  obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' := ⟨r.toNat, (Int.toNat_of_nonneg hr0.le).symm⟩
  have hrw' : r' ≤ ω.width := by unfold MarkedInner.widthZ at hrw; exact_mod_cast hrw
  have hr1 : 1 ≤ r' := by exact_mod_cast hr0
  have hi : r' < ω.width + 1 := by omega
  have hpos : ((g : ℤ) * ω.period + (r' : ℤ)) = ((g * ω.period.toNat + 0 + r' : ℕ) : ℤ) := by
    push_cast; rw [hpZ]; ring
  rw [hpos]
  have hEs : (span ω.E : ℤ) = ω.period + ω.width := hω.span_eq
  have hEc := hω.isConnectedSkew_E
  have hXb := Xw_bit hH (k := ((g * ω.period.toNat + 0 + r' : ℕ) : ℤ)) (by positivity)
    (by push_cast; have : (span H : ℤ) ≥ g * ω.period.toNat + ω.width := by exact_mod_cast hg
        have : (r' : ℤ) ≤ ω.width := by exact_mod_cast hrw'
        omega)
  have hYb := Yw_bit hH (k := ((g * ω.period.toNat + 0 + r' : ℕ) : ℤ)) (by positivity)
    (by push_cast; have : (span H : ℤ) ≥ g * ω.period.toNat + ω.width := by exact_mod_cast hg
        have : (r' : ℤ) ≤ ω.width := by exact_mod_cast hrw'
        omega)
  have hXe := Xw_bit hEc (k := (r' : ℤ)) (by positivity)
    (by have : (ω.period : ℤ) ≥ 1 := hω.1.period_pos
        omega)
  have hYe := Yw_bit hEc (k := (r' : ℤ)) (by positivity)
    (by have : (ω.period : ℤ) ≥ 1 := hω.1.period_pos
        omega)
  constructor
  · intro hs
    have hn := (nativeGrid_words_eq_inner hω hph hp 0 0 hr0 hrw).1 hs
    have hn1 := (nativeGrid_words_eq_inner hω hph hp 1 1 hr0 hrw).1 hs
    rcases hfl with hf | hf
    · have h1 := (hf ⟨r', hi⟩).1
      have h2 := (hZ ⟨r', hi⟩).1
      simp only at h1 h2
      rw [hn] at h2
      rcases hXb with hb | hb <;> rcases hXe with he | he <;> simp_all
    · have h1 := (hf ⟨r', hi⟩).1
      have h2 := (hO ⟨r', hi⟩).1
      simp only at h1 h2
      rw [hn1] at h2
      rcases hXb with hb | hb <;> rcases hXe with he | he <;> simp_all
  · intro hs
    have hn := (nativeGrid_words_eq_inner hω hph hp 0 0 hr0 hrw).2 hs
    have hn1 := (nativeGrid_words_eq_inner hω hph hp 1 1 hr0 hrw).2 hs
    rcases hfl with hf | hf
    · have h1 := (hf ⟨r', hi⟩).2
      have h2 := (hZ ⟨r', hi⟩).2
      simp only at h1 h2
      rw [hn] at h2
      rcases hYb with hb | hb <;> rcases hYe with he | he <;> simp_all
    · have h1 := (hf ⟨r', hi⟩).2
      have h2 := (hO ⟨r', hi⟩).2
      simp only at h1 h2
      rw [hn1] at h2
      rcases hYb with hb | hb <;> rcases hYe with he | he <;> simp_all



/-- **`FreeAt` from the absence of children.**  At the grid `g`, with `1 ≤ g < span C`, each of the four
reads `F`, `rotate F`, `H`, `rotate H` of the original setting that has no placed child starting at
`(g - 1) p` or at `g p` is free: both grid-boundary returns come from
`original_pure_cell_all_grid_boundaries`. -/
theorem freeAt_of_no_start {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    {g : ℕ} (hg1 : 1 ≤ g) (hg : g < span C)
    {D : Diagram} (hD : D = η.compose C ∨ D = rotate (η.compose C) ∨ D = H ∨ D = rotate H)
    (h1 : ¬ PlacedPositiveComponent (chartBeta D) ((g - 1) * η.period.toNat)
      ((g - 1) * η.period.toNat + (η.period.toNat + η.width)))
    (h2 : ¬ PlacedPositiveComponent (chartBeta D) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width))) :
    FreeAt D η.period.toNat η.width g := by
  have hA := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole
    (j := g - 1) (l := η.period.toNat) (by omega) (Or.inr rfl)
  have hB := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole
    (j := g) (l := η.width + 1) hg (Or.inl rfl)
  have e : (g - 1) * η.period.toNat + η.period.toNat = g * η.period.toNat := by
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    simp [Nat.succ_mul]
  have pick : ∀ {j l : ℕ} (hh : (GridBoundaryReturn (η.compose C) (j * η.period.toNat)
        (η.period.toNat + η.width) l ∧ GridBoundaryReturn (rotate (η.compose C))
        (j * η.period.toNat) (η.period.toNat + η.width) l) ∧
        GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) l ∧
        GridBoundaryReturn (rotate H) (j * η.period.toNat) (η.period.toNat + η.width) l),
      GridBoundaryReturn D (j * η.period.toNat) (η.period.toNat + η.width) l := by
    intro j l hh
    rcases hD with rfl | rfl | rfl | rfl
    · exact hh.1.1
    · exact hh.1.2
    · exact hh.2.1
    · exact hh.2.2
  refine ⟨⟨h1, by rw [e]; exact h2⟩, pick hA, ?_⟩
  rw [e]
  exact pick hB


end SkewRestorationBash
