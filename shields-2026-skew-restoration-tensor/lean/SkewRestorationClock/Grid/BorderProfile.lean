/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderProfile.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.BorderParentTurned
import SkewRestorationClock.Grid.BorderForward

/-!
# The parent ends of the border boards of a profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) for the parent end of a profile `P` with occurrences of a prime `f`:

* `forward_parent_agree_profile`: the forward input of the border board `Z_0` (window
  `[a_0, e_0]`, from `border_board_sel`) agrees with the input of the proper padded inverse of `P`
  below `a_1`;
* `turned_parent_agree_profile`: the turned input of the border board `Z_r` (window `[a_r, e_r]`)
  agrees with the turned input of the proper padded inverse of `P` below `N - e_{r-1}`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries

/-- **Forward parent end of a profile, for a given border board.** -/
theorem forward_parent_agree_profile {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ}
    (O : ProfileOcc P f s) (hs : 0 < s)
    {LZ : Matrix (Fin (O.mate.e 0 + 1)) (Fin (O.mate.e 0 + 1)) LambdaField}
    {CZ IZ : Finset (Fin (O.mate.e 0 + 1))}
    (hZ : IsPaddedInverse (mulMat (O.mate.e 0) jtSeries) LZ CZ IZ)
    (hCZ : ∀ x (hx : x < O.mate.e 0 + 1), (⟨x, hx⟩ : Fin (O.mate.e 0 + 1)) ∈ CZ ↔
      O.mate.a 0 + x ∈ window O.mate.Qc (O.mate.a 0) (O.mate.e 0 + 1))
    (hIZ : ∀ x (hx : x < O.mate.e 0 + 1), (⟨x, hx⟩ : Fin (O.mate.e 0 + 1)) ∈ IZ ↔
      O.mate.a 0 + x ∈ window O.mate.Qr (O.mate.a 0) (O.mate.e 0 + 1)) :
    AgreeBelow (O.a 1) (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
      (unitU (O.mate.e 0) LZ jtSeries) := by
  have hr' : 1 ≤ O.r := O.r_pos
  have hr : 1 ≤ O.mate.r := hr'
  have hfl := O.flags
  have ha1 : ∀ j, j < O.r → O.a 1 ≤ O.a (j + 1) := fun j hj => hfl.a_le (by omega) (by omega)
  have hQr : ∀ ρ < O.mate.a 1, ρ ∈ O.mate.Qr ↔ ρ ∈ profRows P := by
    intro ρ hρ
    change ρ ∈ OccFlags.Qr (profRows P) O.r O.e ↔ _
    unfold OccFlags.Qr
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro ⟨j, hj, hjρ⟩
      have := O.e_eq j hj
      have := ha1 j hj
      change ρ < O.a 1 at hρ
      omega
  have hQc : ∀ c < O.mate.a 1, c ∈ O.mate.Qc ↔ c ∈ profCols P := by
    intro c hc
    change c ∈ OccFlags.Qc (profCols P) O.r O.a ↔ _
    unfold OccFlags.Qc
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro ⟨j, hj, hjc⟩
      have := ha1 j hj
      change c < O.a 1 at hc
      omega
  have hPc0 : 0 ∉ profCols P := fun h => by have := cols_pos P h; omega
  have hbal : Bal (profRows P) (profCols P) (O.mate.a 1) := by
    rw [bal_iff_hAt]
    exact hfl.hAt_a (by omega)
  have hP : bd toep (profRows P) (profCols P) ≠ 0 := by
    rw [bd_profile_proper]
    exact det_jtMatrix_ne_zero (P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ))
      (P.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc)
      (fun i => P.zeta_le_xi_succ i)
  have hn : O.mate.a 1 ≤ Prof.span P + 1 := by
    have h2 := O.e_eq 0 (by omega)
    rw [zero_add] at h2
    have h3 := hfl.e_lt (i := 0) (j := O.r) (by omega) le_rfl
    have h4 := hfl.e_last
    change O.a 1 ≤ _
    omega
  exact forward_parent_agree O.mate hs hr hfl.a_zero hQr hQc hPc0 hfl.card hbal hP
    (Prof.isPaddedInverse_properPaddedInverse P) (mem_posSet_properCol P) (mem_posSet_properRow P)
    hn hZ hCZ hIZ

/-- **Turned parent end of a profile, for a given border board.** -/
theorem turned_parent_agree_profile {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ}
    (O : ProfileOcc P f s) {m : ℕ} (hm : O.mate.e O.mate.r - O.mate.a O.mate.r = m)
    {LZ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CZ IZ : Finset (Fin (m + 1))}
    (hZ : IsPaddedInverse (mulMat m jtSeries) LZ CZ IZ)
    (hCZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ CZ ↔
      O.mate.a O.mate.r + x ∈ window O.mate.Qc (O.mate.a O.mate.r) (O.mate.e O.mate.r + 1))
    (hIZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ IZ ↔
      O.mate.a O.mate.r + x ∈ window O.mate.Qr (O.mate.a O.mate.r) (O.mate.e O.mate.r + 1)) :
    AgreeBelow (Prof.span P - O.e (O.r - 1))
      (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
      (unitU m (antiT LZ) jtSeries) := by
  have hr' : 1 ≤ O.r := O.r_pos
  have hr : 1 ≤ O.mate.r := hr'
  have hfl := O.flags
  have hNe : O.e O.r = Prof.span P := hfl.e_last
  have hTN : O.e (O.r - 1) < O.e O.r := hfl.e_lt (by omega) le_rfl
  have hej : ∀ j, j < O.r → O.e j ≤ O.e (O.r - 1) := fun j hj => by
    rcases lt_or_eq_of_le (show j ≤ O.r - 1 by omega) with h | h
    · exact (hfl.e_lt h (by omega)).le
    · rw [h]
  have haj : ∀ j, j < O.r → O.a (j + 1) ≤ O.e (O.r - 1) := fun j hj => by
    have := (hfl.comp j hj).1
    have := hej j hj
    omega
  have hQr : ∀ x, O.mate.e (O.mate.r - 1) < x → (x ∈ O.mate.Qr ↔ x ∈ profRows P) := by
    intro x hx
    change x ∈ OccFlags.Qr (profRows P) O.r O.e ↔ _
    unfold OccFlags.Qr
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro ⟨j, hj, hjx⟩
      have := hej j hj
      change O.e (O.r - 1) < x at hx
      omega
  have hQc : ∀ x, O.mate.e (O.mate.r - 1) < x → (x ∈ O.mate.Qc ↔ x ∈ profCols P) := by
    intro x hx
    change x ∈ OccFlags.Qc (profCols P) O.r O.a ↔ _
    unfold OccFlags.Qc
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_range]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro ⟨j, hj, hjx⟩
      have := haj j hj
      change O.e (O.r - 1) < x at hx
      omega
  have hbalP : Bal (profRows P) (profCols P) (O.mate.e (O.mate.r - 1) + 1) := by
    rw [bal_iff_hAt]
    exact hfl.hAt_e (i := O.r - 1) (by omega)
  have hPrN : O.mate.e O.mate.r ∉ profRows P := fun h => by
    change O.e O.r ∈ profRows P at h
    have := rows_lt_span P h
    omega
  have har : O.mate.a O.mate.r ≤ O.mate.e (O.mate.r - 1) + 1 := by
    have := (hfl.comp (O.r - 1) (by omega)).1
    have h2 : O.r - 1 + 1 = O.r := by omega
    rw [h2] at this
    change O.a O.r ≤ O.e (O.r - 1) + 1
    omega
  have := turned_parent_agree O.mate hr hQr hQc hbalP hfl.card hPrN har (mH := Prof.span P)
    (by change Prof.span P = O.e O.r; omega)
    (Prof.isPaddedInverse_properPaddedInverse P) (mem_posSet_properCol P) (mem_posSet_properRow P)
    hm hZ hCZ hIZ
  exact this

end SkewRestorationClock.Grid
