/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CellWideGapEnds.lean (cited tensor)
import SkewRestorationTensor.IncidentWindows
import SkewRestorationClock.Grid.BorderEnds
import SkewRestorationClock.Windows.BordersWinProf

/-!
# The incident ends of a border are the end inputs of the component profiles

Formalizes the identification used in `sec:transfer` and `lem:cell`
(`shields-2026-skew-restoration-tensor.tex`): "On the mate divide the first border product by
`U_H` to get the opposite input of the first component".

For a prime occurrence structure `O` of a profile, the board of the `k`th occurrence is the padded
inverse of the Toeplitz square selected by the flags of the window `[a_{k+1}, e_k]`
(`IsChildBoard`).  The profile `compProfile` of that positive component selects the same rows and
columns after the shift, so the two padded inverses agree by uniqueness (`child_board_eq_proper`).
Consequently the forward and turned incident inputs of a child end are the proper inputs of the
component profile (`child_forward_input_eq`, `child_turned_input_eq`), and the first mate border
has the parent input and the turned input of the first component profile
(`first_border_inputs`).  `border_inputs_cases` splits a border of the source into the first,
interior and last cases with their end inputs.

Sorry-free.
-/

namespace SkewRestorationTensor.CellWideGap

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Ribbon PowerSeries Matrix

/-- Transport of a padded inverse along an equality of spans. -/
theorem isPaddedInverse_cast {m n : ℕ} (hmn : m = n)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (h : IsPaddedInverse (mulMat m jtSeries) L C I) (C' I' : Finset (Fin (n + 1)))
    (hC : ∀ x : Fin (n + 1), x ∈ C' ↔ ∃ y ∈ C, (y : ℕ) = x)
    (hI : ∀ x : Fin (n + 1), x ∈ I' ↔ ∃ y ∈ I, (y : ℕ) = x) :
    IsPaddedInverse (mulMat n jtSeries) (hmn ▸ L) C' I' := by
  subst hmn
  have hC' : C' = C := by
    ext x
    rw [hC]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rwa [← Fin.ext hyx]
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hI' : I' = I := by
    ext x
    rw [hI]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rwa [← Fin.ext hyx]
    · intro hx
      exact ⟨x, hx, rfl⟩
  subst hC' hI'
  exact h

theorem unitU_cast' {m n : ℕ} (h : m = n) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    unitU n (h ▸ L) jtSeries = unitU m L jtSeries := by
  cases h
  rfl

theorem antiT_cast {m n : ℕ} (h : m = n) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    antiT (h ▸ L) = h ▸ antiT L := by
  cases h
  rfl

section Windows

variable {Pr Pc : Finset ℕ} {N r : ℕ} {a e : ℕ → ℕ} (D : OccFlags Pr Pc N r a e)

include D

/-- The columns of the `k`th window outside the eliminated openings are the nonzero columns of
the component. -/
theorem qc_window_iff {k : ℕ} (hk : k < r) (x : ℕ) :
    a (k + 1) + x ∈ window (OccFlags.Qc Pc r a) (a (k + 1)) (e k + 1) ↔
      x ∈ compSet Pc (a (k + 1)) (e k) ∧ x ≠ 0 := by
  simp only [window, above, OccFlags.Qc, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image,
    Finset.mem_range, mem_compSet_iff]
  constructor
  · rintro ⟨⟨⟨hPc, hnot⟩, -⟩, hlt⟩
    refine ⟨⟨by omega, hPc⟩, ?_⟩
    rintro rfl
    exact hnot ⟨k, hk, rfl⟩
  · rintro ⟨⟨hle, hPc⟩, hne⟩
    refine ⟨⟨⟨hPc, ?_⟩, by omega⟩, by omega⟩
    rintro ⟨j, hj, hjx⟩
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · have := D.a_lt (i := j + 1) (j := k + 1) (by omega) (by omega)
      omega
    · exact hne (by omega)
    · have h1 := D.a_le (i := k + 2) (j := j + 1) (by omega) (by omega)
      have h2 := D.e_lt_a (i := k) (by omega)
      omega

/-- The rows of the `k`th window outside the eliminated closes are the nontop rows of the
component. -/
theorem qr_window_iff {k : ℕ} (hk : k < r) (x : ℕ) :
    a (k + 1) + x ∈ window (OccFlags.Qr Pr r e) (a (k + 1)) (e k + 1) ↔
      x ∈ compSet Pr (a (k + 1)) (e k) ∧ x ≠ e k - a (k + 1) := by
  have hlt := (D.comp k hk).1
  simp only [window, above, OccFlags.Qr, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image,
    Finset.mem_range, mem_compSet_iff]
  constructor
  · rintro ⟨⟨⟨hPr, hnot⟩, -⟩, hlt'⟩
    refine ⟨⟨by omega, hPr⟩, ?_⟩
    intro hx
    exact hnot ⟨k, hk, by omega⟩
  · rintro ⟨⟨hle, hPr⟩, hne⟩
    refine ⟨⟨⟨hPr, ?_⟩, by omega⟩, by omega⟩
    rintro ⟨j, hj, hjx⟩
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · have h1 := D.e_lt_a (i := j) (by omega)
      have h2 := D.a_le (i := j + 2) (j := k + 1) (by omega) (by omega)
      omega
    · exact hne (by omega)
    · have := D.e_lt (i := k) (j := j) (by omega) (by omega)
      omega

end Windows

variable {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)

/-- **The board of an occurrence is the proper padded inverse of its component profile.** -/
theorem child_board_eq_proper {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard O.mate k LY CY IY) :
    ∃ hm : Prof.span (compProfile (O.flags.comp k hk)) = s,
      LY = hm ▸ Prof.properPaddedInverse (compProfile (O.flags.comp k hk)) := by
  have h := O.flags.comp k hk
  have hspan : Prof.span (compProfile (O.flags.comp k hk)) = s := by
    rw [span_compProfile (O.flags.comp k hk)]
    have := O.e_eq k hk
    omega
  refine ⟨hspan, ?_⟩
  have hL := Prof.isPaddedInverse_properPaddedInverse (compProfile (O.flags.comp k hk))
  refine hY.1.unique (isPaddedInverse_cast hspan hL CY IY ?_ ?_)
  · intro x
    have hx := hY.2.1 (x : ℕ) x.2
    rw [Fin.eta] at hx
    rw [hx]
    change O.a (k + 1) + (x : ℕ) ∈ window (OccFlags.Qc (profCols P) O.r O.a) (O.a (k + 1))
      (O.e k + 1) ↔ _
    rw [qc_window_iff O.flags hk]
    constructor
    · intro hx'
      have hx2 : (x : ℕ) < Prof.span (compProfile (O.flags.comp k hk)) + 1 := by
        have := x.2; omega
      refine ⟨⟨(x : ℕ), hx2⟩, Finset.mem_image.mpr ?_, rfl⟩
      obtain ⟨j, hj⟩ := (properCol_iff (O.flags.comp k hk) ⟨(x : ℕ), hx2⟩).mpr hx'
      exact ⟨j, Finset.mem_univ _, hj⟩
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hy
      have := (properCol_iff (O.flags.comp k hk) y).mp ⟨j, hj⟩
      rwa [hyx] at this
  · intro x
    have hx := hY.2.2 (x : ℕ) x.2
    rw [Fin.eta] at hx
    rw [hx]
    change O.a (k + 1) + (x : ℕ) ∈ window (OccFlags.Qr (profRows P) O.r O.e) (O.a (k + 1))
      (O.e k + 1) ↔ _
    rw [qr_window_iff O.flags hk]
    have hb : O.e k - O.a (k + 1) = Prof.span (compProfile (O.flags.comp k hk)) :=
      (span_compProfile (O.flags.comp k hk)).symm
    constructor
    · intro hx'
      have hx2 : (x : ℕ) < Prof.span (compProfile (O.flags.comp k hk)) + 1 := by
        have := x.2; omega
      refine ⟨⟨(x : ℕ), hx2⟩, Finset.mem_image.mpr ?_, rfl⟩
      obtain ⟨j, hj⟩ := (properRow_iff (O.flags.comp k hk) ⟨(x : ℕ), hx2⟩).mpr hx'
      exact ⟨j, Finset.mem_univ _, hj⟩
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hy
      have := (properRow_iff (O.flags.comp k hk) y).mp ⟨j, hj⟩
      rwa [hyx] at this

/-- **The forward end of a child border is the proper input of the component profile.** -/
theorem child_forward_input_eq {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard O.mate k LY CY IY) :
    ∃ hm : Prof.span (compProfile (O.flags.comp k hk)) = s,
      unitU s LY jtSeries = unitU (Prof.span (compProfile (O.flags.comp k hk)))
        (Prof.properPaddedInverse (compProfile (O.flags.comp k hk))) jtSeries := by
  obtain ⟨hm, rfl⟩ := child_board_eq_proper O hk hY
  exact ⟨hm, unitU_cast' hm _⟩

/-- **The turned end of a child border is the turned proper input of the component profile.** -/
theorem child_turned_input_eq {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard O.mate k LY CY IY) :
    ∃ hm : Prof.span (compProfile (O.flags.comp k hk)) = s,
      unitU s (antiT LY) jtSeries = unitU (Prof.span (compProfile (O.flags.comp k hk)))
        (antiT (Prof.properPaddedInverse (compProfile (O.flags.comp k hk)))) jtSeries := by
  obtain ⟨hm, rfl⟩ := child_board_eq_proper O hk hY
  refine ⟨hm, ?_⟩
  rw [antiT_cast, unitU_cast']

/-- **The first mate border.**  The forward end is the parent input and the turned end is the
turned proper input of the first component profile `compProfile (O.flags.comp 0 _)`. -/
theorem first_border_inputs {U V : LambdaField⟦X⟧} (hU : EndForwardIdx O 0 U) (hV : EndTurnedIdx O 0 V) :
    U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries ∧
      ∃ hm : Prof.span (compProfile (O.flags.comp 0 O.r_pos)) = s,
        V = unitU (Prof.span (compProfile (O.flags.comp 0 O.r_pos)))
          (antiT (Prof.properPaddedInverse (compProfile (O.flags.comp 0 O.r_pos)))) jtSeries := by
  refine ⟨?_, ?_⟩
  · rcases hU with ⟨-, h⟩ | ⟨k, hk, -⟩
    · exact h
    · omega
  · rcases hV with ⟨h0, -⟩ | ⟨-, LY, CY, IY, hY, rfl⟩
    · exact absurd h0.symm (Nat.pos_iff_ne_zero.mp O.r_pos)
    · obtain ⟨hm, h⟩ := child_turned_input_eq O O.r_pos hY
      exact ⟨hm, h⟩

/-- **The three source border cases.**  A border of an occurrence structure is the first, an
interior or the last border; in each case its two end inputs are the parent and component
profile inputs.  At an interior border both ends are component inputs; at the first border the
forward end is the parent input; at the last border the turned end is the turned parent input. -/
theorem border_inputs_cases {U V : LambdaField⟦X⟧} {i : ℕ} (hi : i ≤ O.r)
    (hU : EndForwardIdx O i U) (hV : EndTurnedIdx O i V) :
    (i = 0 ∧ U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries ∧
      ∃ hm : Prof.span (compProfile (O.flags.comp 0 O.r_pos)) = s,
        V = unitU (Prof.span (compProfile (O.flags.comp 0 O.r_pos)))
          (antiT (Prof.properPaddedInverse (compProfile (O.flags.comp 0 O.r_pos)))) jtSeries) ∨
    (0 < i ∧ i < O.r ∧
      (∃ (hk : i - 1 < O.r) (hm : Prof.span (compProfile (O.flags.comp (i - 1) hk)) = s),
        U = unitU (Prof.span (compProfile (O.flags.comp (i - 1) hk)))
          (Prof.properPaddedInverse (compProfile (O.flags.comp (i - 1) hk))) jtSeries) ∧
      (∃ (hk : i < O.r) (hm : Prof.span (compProfile (O.flags.comp i hk)) = s),
        V = unitU (Prof.span (compProfile (O.flags.comp i hk)))
          (antiT (Prof.properPaddedInverse (compProfile (O.flags.comp i hk)))) jtSeries)) ∨
    (i = O.r ∧
      (∃ (hk : O.r - 1 < O.r) (hm : Prof.span (compProfile (O.flags.comp (O.r - 1) hk)) = s),
        U = unitU (Prof.span (compProfile (O.flags.comp (O.r - 1) hk)))
          (Prof.properPaddedInverse (compProfile (O.flags.comp (O.r - 1) hk))) jtSeries) ∧
      V = unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) := by
  have hr := O.r_pos
  rcases hU with ⟨h0, hUe⟩ | ⟨k, hik, hkr, LY, CY, IY, hY, hUe⟩
  · subst h0
    left
    obtain ⟨-, hm, hVe⟩ := first_border_inputs O (Or.inl ⟨rfl, hUe⟩) hV
    exact ⟨rfl, hUe, hm, hVe⟩
  · have hk' : k = i - 1 := by omega
    subst hk'
    subst hUe
    have hk : i - 1 < O.r := hkr
    obtain ⟨hm, h⟩ := child_forward_input_eq O hk hY
    rcases hV with ⟨hir, hVe⟩ | ⟨hlt, LZ, CZ, IZ, hZ, hVe⟩
    · right; right
      subst hir
      exact ⟨rfl, ⟨hk, hm, h⟩, hVe⟩
    · right; left
      obtain ⟨hm', h'⟩ := child_turned_input_eq O hlt hZ
      exact ⟨by omega, hlt, ⟨hk, hm, h⟩, ⟨hlt, hm', hVe ▸ h'⟩⟩

end SkewRestorationTensor.CellWideGap
