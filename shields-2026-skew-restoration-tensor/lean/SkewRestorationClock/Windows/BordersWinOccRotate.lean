/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinOccRotate.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinReflect
import SkewRestorationClock.Windows.BordersMatch
import SkewRestorationClock.Windows.BordersWinChild
import SkewRestorationClock.Grid.PosCompReflect

/-!
# The occurrences of the half-turn

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`, `lem:windows`): the half-turn of a profile with the occurrences of a prime is a
profile with the reflected occurrences.

For `O : ProfileOcc P f s` of span `N`, `O.rotate : ProfileOcc P.rotate f s` has the openings
`a'_j = N - e_{r-j}` and closings `e'_j = N - a_{r-j}`.  The flags are the reflected positive
components (`isPosComp_reflect`); the minors of `occ_eq`, `q_ne` and `inner_ne` are the reflected
minors, equal to the originals (`bd_toep_reflect`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators Finset

variable {n : ℕ} {f : Lambda} {s : ℕ}

theorem mem_of_mem_window {S : Finset ℕ} {lo hi x : ℕ} (h : x ∈ window S lo hi) : x ∈ S := by
  simp only [window, above, Finset.mem_filter] at h
  exact h.1.1

theorem window_reflect {S : Finset ℕ} {N : ℕ} (hS : ∀ x ∈ S, x ≤ N) {A B : ℕ} (hAB : A ≤ B)
    (hB : B ≤ N) :
    window (S.image (fun x => N - x)) A (B + 1) =
      (window S (N - B) (N - A + 1)).image (fun x => N - x) := by
  ext x
  simp only [window, above, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨y, hy, rfl⟩, h1⟩, h2⟩
    have := hS y hy
    exact ⟨y, ⟨⟨hy, by omega⟩, by omega⟩, rfl⟩
  · rintro ⟨y, ⟨⟨hy, h1⟩, h2⟩, rfl⟩
    have := hS y hy
    exact ⟨⟨⟨y, hy, rfl⟩, by omega⟩, by omega⟩

namespace ProfileOcc

variable {P : Profile n} (O : ProfileOcc P f s)

/-- The openings of the half-turn: `a'_j = N - e_{r-j}`. -/
def rotA (j : ℕ) : ℕ := Prof.span P - O.e (O.r - j)

/-- The closings of the half-turn: `e'_j = N - a_{r-j}`. -/
def rotE (j : ℕ) : ℕ := Prof.span P - O.a (O.r - j)

theorem e_le_span {j : ℕ} (hj : j ≤ O.r) : O.e j ≤ Prof.span P := by
  have h := O.flags.e_last
  rcases hj.lt_or_eq with hlt | rfl
  · exact (O.flags.e_lt hlt le_rfl).le.trans h.le
  · exact h.le

theorem a_le_span {j : ℕ} (hj : j ≤ O.r) : O.a j ≤ Prof.span P := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [O.flags.a_zero]; exact Nat.zero_le _
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact (O.flags.a_lt_e (by omega : i < O.r)).le.trans (O.e_le_span (by omega))

/-- **The reflected flags.** -/
theorem rotFlags : OccFlags (profRows P.rotate) (profCols P.rotate) (Prof.span P.rotate) O.r
    O.rotA O.rotE where
  N_pos := by rw [Domino.span_rotate_eq]; exact O.flags.N_pos
  rows_lt := fun x hx => rows_lt_span P.rotate hx
  cols_pos := fun x hx => cols_pos P.rotate hx
  cols_lt := fun x hx => cols_lt_span P.rotate hx
  card := by rw [profRows_card, profCols_card]
  comp := by
    intro i hi
    have h := Grid.isPosComp_reflect P (O.flags.comp (O.r - 1 - i) (by omega))
    have e1 : O.r - (i + 1) = O.r - 1 - i := by omega
    have e2 : O.r - 1 - i + 1 = O.r - i := by omega
    rw [e2] at h
    unfold rotA rotE
    rw [e1]
    exact h
  a_inc := by
    intro i hi
    unfold rotA
    have h1 := O.flags.e_lt (i := O.r - (i + 2)) (j := O.r - (i + 1)) (by omega) (by omega)
    have h2 := O.e_le_span (j := O.r - (i + 1)) (by omega)
    have e1 : i + 1 + 1 = i + 2 := rfl
    rw [e1]
    omega
  a_zero := by
    unfold rotA
    rw [Nat.sub_zero, O.flags.e_last]; omega
  e_last := by
    unfold rotE
    rw [Nat.sub_self, O.flags.a_zero, Domino.span_rotate_eq]; omega

theorem Qr_rotate : OccFlags.Qr (profRows P.rotate) O.r O.rotE =
    (OccFlags.Qc (profCols P) O.r O.a).image (fun x => Prof.span P - x) := by
  have hN := Domino.span_rotate_eq P
  ext x
  simp only [OccFlags.Qr, OccFlags.Qc, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range,
    profRows_rotate]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
    have hy' := cols_lt_span P hy
    refine ⟨y, ⟨hy, fun ⟨j, hj, hja⟩ => hnot ⟨O.r - (j + 1), by omega, ?_⟩⟩, rfl⟩
    unfold rotE
    have : O.r - (O.r - (j + 1)) = j + 1 := by omega
    rw [this, hja]
  · rintro ⟨y, ⟨hy, hnot⟩, rfl⟩
    have hy' := cols_lt_span P hy
    refine ⟨⟨y, hy, rfl⟩, fun ⟨j, hj, hje⟩ => hnot ⟨O.r - j - 1, by omega, ?_⟩⟩
    unfold rotE at hje
    have h1 := O.a_le_span (j := O.r - j) (by omega)
    have : O.r - j - 1 + 1 = O.r - j := by omega
    rw [this]
    omega

theorem Qc_rotate : OccFlags.Qc (profCols P.rotate) O.r O.rotA =
    (OccFlags.Qr (profRows P) O.r O.e).image (fun x => Prof.span P - x) := by
  ext x
  simp only [OccFlags.Qr, OccFlags.Qc, Finset.mem_sdiff, Finset.mem_image, Finset.mem_range,
    profCols_rotate]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
    have hy' := rows_lt_span P hy
    refine ⟨y, ⟨hy, fun ⟨j, hj, hje⟩ => hnot ⟨O.r - 1 - j, by omega, ?_⟩⟩, rfl⟩
    unfold rotA
    have : O.r - (O.r - 1 - j + 1) = j := by omega
    rw [this, hje]
  · rintro ⟨y, ⟨hy, hnot⟩, rfl⟩
    have hy' := rows_lt_span P hy
    refine ⟨⟨y, hy, rfl⟩, fun ⟨j, hj, hja⟩ => hnot ⟨O.r - (j + 1), by omega, ?_⟩⟩
    unfold rotA at hja
    have h1 := O.e_le_span (j := O.r - (j + 1)) (by omega)
    have : O.r - (j + 1) = O.r - (j + 1) := rfl
    omega

theorem rotate_e_eq {i : ℕ} (hi : i < O.r) : O.rotE i = O.rotA (i + 1) + s := by
  unfold rotE rotA
  have h1 := O.e_eq (O.r - (i + 1)) (by omega)
  have e : O.r - (i + 1) + 1 = O.r - i := by omega
  rw [e] at h1
  have h2 := O.a_le_span (j := O.r - i) (by omega)
  have h3 := O.e_le_span (j := O.r - (i + 1)) (by omega)
  omega

theorem rotate_occ_eq {i : ℕ} (hi : i < O.r) :
    ∃ ε : ℤˣ, bd toep (window (profRows P.rotate) (O.rotA (i + 1)) (O.rotE i + 1))
      (window (profCols P.rotate) (O.rotA (i + 1)) (O.rotE i + 1)) = ((ε : ℤ) : Lambda) * f := by
  set j := O.r - 1 - i with hj
  have hjr : j < O.r := by omega
  obtain ⟨ε, h⟩ := O.occ_eq j hjr
  refine ⟨ε, ?_⟩
  have hA : O.rotA (i + 1) = Prof.span P - O.e j := by
    unfold rotA; rw [hj]; congr 2; omega
  have hB : O.rotE i = Prof.span P - O.a (j + 1) := by
    unfold rotE; rw [hj]; congr 2; omega
  have hlt := O.flags.a_lt_e hjr
  have h1 := O.e_le_span (j := j) (by omega)
  have h2 := O.a_le_span (j := j + 1) (by omega)
  rw [profRows_rotate, profCols_rotate, hA, hB,
    window_reflect (fun x hx => (cols_lt_span P hx).le) (by omega) (by omega),
    window_reflect (fun x hx => (rows_lt_span P hx).le) (by omega) (by omega),
    show Prof.span P - (Prof.span P - O.a (j + 1)) = O.a (j + 1) by omega,
    show Prof.span P - (Prof.span P - O.e j) + 1 = O.e j + 1 by omega,
    bd_toep_reflect (window (profRows P) (O.a (j + 1)) (O.e j + 1))
      (window (profCols P) (O.a (j + 1)) (O.e j + 1))
      (fun x hx => (rows_lt_span P (mem_of_mem_window hx)).le)
      (fun x hx => (cols_lt_span P (mem_of_mem_window hx)).le)]
  exact h

theorem a_le_e {j : ℕ} (hj : j ≤ O.r) : O.a j ≤ O.e j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [O.flags.a_zero]; exact Nat.zero_le _
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h1 := O.flags.a_lt_e (by omega : i < O.r)
    rcases (by omega : i + 1 = O.r ∨ i + 1 < O.r) with h | h
    · rw [h, O.flags.e_last]; rw [← h]; exact O.a_le_span (by omega)
    · exact h1.le.trans (O.flags.e_lt (by omega : i < i + 1) hj).le

theorem rotate_q_ne : bd toep (OccFlags.Qr (profRows P.rotate) O.r O.rotE)
    (OccFlags.Qc (profCols P.rotate) O.r O.rotA) ∉ Ideal.span {f} := by
  rw [Qr_rotate, Qc_rotate,
    bd_toep_reflect (OccFlags.Qr (profRows P) O.r O.e) (OccFlags.Qc (profCols P) O.r O.a)
      (fun x hx => (rows_lt_span P (Finset.mem_sdiff.1 hx).1).le)
      (fun x hx => (cols_lt_span P (Finset.mem_sdiff.1 hx).1).le)]
  exact O.q_ne

theorem rotate_inner_ne {i : ℕ} (hi : i ≤ O.r) :
    innerMinor toep (OccFlags.Qr (profRows P.rotate) O.r O.rotE)
      (OccFlags.Qc (profCols P.rotate) O.r O.rotA) O.rotA O.rotE i ∉ Ideal.span {f} := by
  have hae := O.a_le_e (j := O.r - i) (by omega)
  have h1 := O.e_le_span (j := O.r - i) (by omega)
  have h2 := O.a_le_span (j := O.r - i) (by omega)
  have hQc : ∀ x ∈ OccFlags.Qc (profCols P) O.r O.a, x ≤ Prof.span P := fun x hx =>
    (cols_lt_span P (Finset.mem_sdiff.1 hx).1).le
  have hQr : ∀ x ∈ OccFlags.Qr (profRows P) O.r O.e, x ≤ Prof.span P := fun x hx =>
    (rows_lt_span P (Finset.mem_sdiff.1 hx).1).le
  unfold innerMinor
  rw [Qr_rotate, Qc_rotate]
  have hA : O.rotA i = Prof.span P - O.e (O.r - i) := rfl
  have hB : O.rotE i = Prof.span P - O.a (O.r - i) := rfl
  rw [hA, hB, window_reflect hQc (by omega) (by omega), window_reflect hQr (by omega) (by omega),
    show Prof.span P - (Prof.span P - O.a (O.r - i)) = O.a (O.r - i) by omega,
    show Prof.span P - (Prof.span P - O.e (O.r - i)) + 1 = O.e (O.r - i) + 1 by omega,
    bd_toep_reflect (window (OccFlags.Qr (profRows P) O.r O.e) (O.a (O.r - i)) (O.e (O.r - i) + 1))
      (window (OccFlags.Qc (profCols P) O.r O.a) (O.a (O.r - i)) (O.e (O.r - i) + 1))
      (fun x hx => hQr x (mem_of_mem_window hx)) (fun x hx => hQc x (mem_of_mem_window hx))]
  exact O.inner_ne (O.r - i) (by omega)

/-- **The occurrences of the half-turn.** -/
noncomputable def rotate : ProfileOcc P.rotate f s where
  r := O.r
  a := O.rotA
  e := O.rotE
  flags := O.rotFlags
  r_pos := O.r_pos
  e_eq := fun i hi => O.rotate_e_eq hi
  occ_eq := fun i hi => O.rotate_occ_eq hi
  q_ne := O.rotate_q_ne
  inner_ne := fun i hi => O.rotate_inner_ne hi

end ProfileOcc

end SkewRestorationClock.Windows
