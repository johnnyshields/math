/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderForward.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.BorderWindow
import SkewRestorationClock.Grid.BorderIdentify

/-!
# The forward input of the first border agrees with the parent's

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`, `lem:windows`) as used in «Calibration on the pitch grid» (`lem:calibration`): "At a
parent end the solve before the first selected opening retains all intervening blocks."

For a mate `D` (`Windows.MateData`) with parent board `L_H` (selection `Pc`, `Pr`, the proper
columns and rows), the first border `Z_1` is the board of the window `[a_0, e_0]` of `D.Qr`,
`D.Qc` (`window_board_sel`).  Below the first opening `a_1` the selections of `Z_1` and of the
parent agree (the eliminated rows `e_j` and columns `a_{j+1}` are all at or beyond `a_1`), and the
prefix system has only the trivial solution because the prefix minor divides the nonzero proper
determinant (`hker_of_prefix`, `bd_below_ne_zero`).  Hence `U_H` and `U_{Z_1}` agree in the degrees
below `a_1` (`forward_border_agree`), the forward half of `border_G_identify`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries

/-- **The forward input of the first border agrees with that of the parent below `a_1`.** -/
theorem forward_border_agree {f : Lambda} {s : ℕ} (D : MateData f s) (hs : 0 < s) (hr : 1 ≤ D.r)
    (ha0 : D.a 0 = 0) {Pr Pc : Finset ℕ}
    (hQr : ∀ ρ < D.a 1, ρ ∈ D.Qr ↔ ρ ∈ Pr) (hQc : ∀ c < D.a 1, c ∈ D.Qc ↔ c ∈ Pc)
    (hPc0 : 0 ∉ Pc) (hcardP : Pr.card = Pc.card) (hbal : Bal Pr Pc (D.a 1))
    (hP : bd toep Pr Pc ≠ 0)
    {mH : ℕ} {LH : Matrix (Fin (mH + 1)) (Fin (mH + 1)) LambdaField} {CH IH : Finset (Fin (mH + 1))}
    (hH : IsPaddedInverse (mulMat mH jtSeries) LH CH IH)
    (hCH : ∀ c, c ∈ posSet CH ↔ c ∈ Pc) (hIH : ∀ ρ, ρ ∈ posSet IH ↔ ρ ∈ Pr)
    (hn : D.a 1 ≤ mH + 1) :
    ∃ (LZ : Matrix (Fin (D.e 0 + 1)) (Fin (D.e 0 + 1)) LambdaField) (CZ IZ : Finset (Fin (D.e 0 + 1))),
      IsPaddedInverse (mulMat (D.e 0) jtSeries) LZ CZ IZ ∧
      (∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ CZ ↔
        x ∈ window D.Qc 0 (D.e 0 + 1)) ∧
      (∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ IZ ↔
        x ∈ window D.Qr 0 (D.e 0 + 1)) ∧
      AgreeBelow (D.a 1) (unitU mH LH jtSeries) (unitU (D.e 0) LZ jtSeries) := by
  classical
  have hlt0 : D.a 0 < D.e 0 := D.a_lt_e (by omega)
  have hlt1 : D.a 1 < D.e 0 := by
    have h := D.data.a_lt (i := 0) (j := 1) (by omega) hr
    have := D.e_eq 0 (by omega)
    rw [zero_add] at this
    omega
  have hapos : 0 < D.a 1 := by
    have h := D.data.a_lt (i := 0) (j := 1) (by omega) hr
    omega
  have hinner : innerMinor toep D.Qr D.Qc D.a D.e 0 ≠ 0 := fun h =>
    D.inner_ne 0 (by omega) (h ▸ Ideal.zero_mem _)
  have hei : D.e 0 ∉ D.Qr := D.data.e_not_mem 0 (by omega)
  have hW : ∀ w ∈ window D.Qr (D.a 0) (D.e 0 + 1), D.a 0 ≤ w ∧ w - D.a 0 ≤ D.e 0 := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    exact ⟨hw.1.2, by omega⟩
  have hW' : ∀ w ∈ window D.Qc (D.a 0) (D.e 0 + 1), D.a 0 ≤ w ∧ w - D.a 0 ≤ D.e 0 := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    exact ⟨hw.1.2, by omega⟩
  obtain ⟨LZ, CZ, IZ, hZ, hCZ, hIZ⟩ := window_board_sel (n := (window D.Qr (D.a 0) (D.e 0 + 1)).card)
    (m := D.e 0) (a := D.a 0) rfl (D.window_card_eq (by omega)).symm hW hW' hinner
  rw [ha0] at hCZ hIZ
  refine ⟨LZ, CZ, IZ, hZ, fun x hx => by simpa using hCZ x hx, fun x hx => by simpa using hIZ x hx,
    ?_⟩
  -- positions below `a 1`
  have hmemC : ∀ c < D.a 1, c ∈ posSet CZ ↔ c ∈ Pc := by
    intro c hc
    constructor
    · rintro ⟨hx, hm⟩
      have := (hCZ c hx).1 hm
      simp only [zero_add, window, above, Finset.mem_filter] at this
      exact (hQc c hc).1 this.1.1
    · intro h
      refine ⟨by omega, (hCZ c (by omega)).2 ?_⟩
      simp only [zero_add, window, above, Finset.mem_filter]
      exact ⟨⟨(hQc c hc).2 h, Nat.zero_le _⟩, by omega⟩
  have hmemR : ∀ ρ < D.a 1, ρ ∈ posSet IZ ↔ ρ ∈ Pr := by
    intro ρ hρ
    constructor
    · rintro ⟨hx, hm⟩
      have := (hIZ ρ hx).1 hm
      simp only [zero_add, window, above, Finset.mem_filter] at this
      exact (hQr ρ hρ).1 this.1.1
    · intro h
      refine ⟨by omega, (hIZ ρ (by omega)).2 ?_⟩
      simp only [zero_add, window, above, Finset.mem_filter]
      exact ⟨⟨(hQr ρ hρ).2 h, Nat.zero_le _⟩, by omega⟩
  have h0H : (0 : Fin (mH + 1)) ∉ CH := fun h => hPc0 ((hCH 0).1 ⟨by omega, h⟩)
  have h0Z : (0 : Fin (D.e 0 + 1)) ∉ CZ := fun h => hPc0 ((hmemC 0 hapos).1 ⟨by omega, h⟩)
  have hne : bd toep (below Pr (D.a 1)) (below Pc (D.a 1)) ≠ 0 :=
    bd_below_ne_zero hcardP hbal hP
  have hker : ∀ z : ℕ → LambdaField, (∀ c < D.a 1, c ∉ posSet CH → z c = 0) →
      (∀ ρ < D.a 1, ρ ∈ posSet IH →
        ∑ c ∈ Finset.range (D.a 1), (if c ≤ ρ then coeff (ρ - c) jtSeries else 0) * z c = 0) →
      ∀ c < D.a 1, z c = 0 :=
    hker_of_prefix (C := CH) (I := IH) (R := below Pr (D.a 1)) (Cc := below Pc (D.a 1))
      hbal (fun c hc => (Finset.mem_filter.1 hc).2) (fun ρ hρ => (Finset.mem_filter.1 hρ).2)
      (fun c hc => by rw [hCH]; simp [below, hc])
      (fun ρ hρ => by rw [hIH]; simp [below, hρ]) hne
  exact unitU_prefix hH hZ h0H h0Z hn (by omega)
    (fun c hc => by rw [hCH, hmemC c hc]) (fun ρ hρ => by rw [hIH, hmemR ρ hρ]) hker

/-- The columns of the proper padded inverse of a profile, as positions. -/
theorem mem_posSet_properCol {n : ℕ} (P : Profile n) (c : ℕ) :
    c ∈ posSet (Finset.univ.image (Prof.properCol P)) ↔ c ∈ profCols P := by
  simp only [posSet, Set.mem_setOf_eq, Finset.mem_image, Finset.mem_univ, true_and, profCols]
  constructor
  · rintro ⟨h, j, hj⟩
    exact ⟨j, by have := congrArg Fin.val hj; simpa [Prof.properCol, Prof.colIdx] using this⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(Prof.colIdx P j.castSucc).2, j, rfl⟩

/-- The rows of the proper padded inverse of a profile, as positions. -/
theorem mem_posSet_properRow {n : ℕ} (P : Profile n) (c : ℕ) :
    c ∈ posSet (Finset.univ.image (Prof.properRow P)) ↔ c ∈ profRows P := by
  simp only [posSet, Set.mem_setOf_eq, Finset.mem_image, Finset.mem_univ, true_and, profRows]
  constructor
  · rintro ⟨h, j, hj⟩
    exact ⟨j, by have := congrArg Fin.val hj; simpa [Prof.properRow, Prof.rowIdx] using this⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(Prof.rowIdx P j.succ).2, j, rfl⟩

/-- **The forward input of the first border of a profile agrees with the parent's below the first
opening.**  For a profile `P` with occurrences of a prime `f` of span `s > 0`, the board `Z_1` of
the first border has `U_{Z_1}` equal to `U_P` (the input of the proper padded inverse of `P`) in
the degrees below `a_1`. -/
theorem forward_border_agree_profile {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ}
    (O : ProfileOcc P f s) (hs : 0 < s) :
    ∃ (LZ : Matrix (Fin (O.mate.e 0 + 1)) (Fin (O.mate.e 0 + 1)) LambdaField)
      (CZ IZ : Finset (Fin (O.mate.e 0 + 1))),
      IsPaddedInverse (mulMat (O.mate.e 0) jtSeries) LZ CZ IZ ∧
      (∀ x (hx : x < O.mate.e 0 + 1), (⟨x, hx⟩ : Fin (O.mate.e 0 + 1)) ∈ CZ ↔
        x ∈ window O.mate.Qc 0 (O.mate.e 0 + 1)) ∧
      (∀ x (hx : x < O.mate.e 0 + 1), (⟨x, hx⟩ : Fin (O.mate.e 0 + 1)) ∈ IZ ↔
        x ∈ window O.mate.Qr 0 (O.mate.e 0 + 1)) ∧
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
  exact forward_border_agree O.mate hs hr hfl.a_zero hQr hQc hPc0 hfl.card hbal hP
    (Prof.isPaddedInverse_properPaddedInverse P) (mem_posSet_properCol P) (mem_posSet_properRow P) hn

end SkewRestorationClock.Grid
