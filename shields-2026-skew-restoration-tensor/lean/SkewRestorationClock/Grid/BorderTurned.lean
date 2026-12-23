/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderTurned.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.BorderForward
import SkewRestorationClock.Windows.BordersOcc
import SkewRestorationClock.Windows.BordersMonic
import SkewRestorationClock.Domino.PeriodMotion

/-!
# The turned input of the first border agrees with the incident child's

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`, `lem:windows`) as used in «Calibration on the pitch grid» (`lem:calibration`): "At an
incident child end it uses the child's proper square; even at `d = s` the terminal input is
absent."

For the first border board `Z_1` of a mate `D` (window `[a_0, e_0]`, `e_0 = a_1 + s`) and the
child `Y`, the board of the occurrence `[a_1, e_0]` of the first prime occurrence (rows `Qr` in
`[a_1, e_0]`, columns `Qc` in `[a_1, e_0]`), the turned inputs agree through degree `s`
(`turned_border_agree`).  The proof is at board level: the reversed selections of `Z_1` and `Y`
agree in the positions `≤ s` of the top (the eliminated rows `e_j` and columns `a_{j+1}` lie outside
`[a_1, e_0 - 1]` resp. `(a_1, e_0]`), and the prefix system of the turned child board of full length
`s + 1` is the square system of an invertible board (`hker_full`), so the kernel is trivial.  The
sorted minor of the child is `±` the corner coefficient `∂f/∂h_s`, nonzero for a prime `f`
with `∂_s f ∉ (f)` (`child_minor_ne_zero`).

Combined with `forward_border_agree`, `first_border_G_agree` gives the border product
`G(Z_1) = U_{Z_1}^* U_{Z_1}` equal to `U_H U_{Y^*}` through degree `min (a_1 - 1) s`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino PowerSeries MvPolynomial Matrix

/-- **The full prefix system of a board has only the trivial solution.** -/
theorem hker_full {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) :
    ∀ z : ℕ → LambdaField, (∀ c < m + 1, c ∉ posSet C → z c = 0) →
      (∀ ρ < m + 1, ρ ∈ posSet I →
        ∑ c ∈ Finset.range (m + 1), (if c ≤ ρ then coeff (ρ - c) jtSeries else 0) * z c = 0) →
      ∀ c < m + 1, z c = 0 := by
  intro z hz heq c hc
  set w : Fin (m + 1) → LambdaField := fun c => z c with hw
  have hwC : ∀ c ∉ C, w c = 0 := fun c hcC => hz c c.2 (fun h => by
    obtain ⟨hh, hh'⟩ := h
    exact hcC hh')
  have h1 := mulVec_eq_of_supp hL hwC
  have h2 : (mulMat m jtSeries *ᵥ w) = fun i => if i ∈ I then 0 else (mulMat m jtSeries *ᵥ w) i := by
    funext i
    split_ifs with hi
    · have := heq i i.2 ⟨i.2, hi⟩
      have e := sum_mulMat_prefix (H := jtSeries) w i i.2 (le_refl _)
      simp only [Matrix.mulVec, dotProduct]
      rw [e]
      refine (Finset.sum_congr rfl fun x hx => ?_).trans this
      simp [extVec, Finset.mem_range.1 hx, hw]
    · rfl
  have h3 : L *ᵥ (mulMat m jtSeries *ᵥ w) = 0 := by
    refine mulVec_eq_zero_of_vanish (I := I) hL.col_eq_zero fun i hi => ?_
    rw [h2]; simp [hi]
  rw [h3] at h1
  have := congrFun h1 ⟨c, hc⟩
  simpa [hw] using this.symm

/-- **The proper part of the occurrence has nonzero minor.**  If the first occurrence block
`[a_1, e_0]` has determinant `ε f` with `ε = ±1` and `∂_s f ∉ (f)`, the sorted minor of its proper
rows `Qr ∩ [a_1, e_0]` and columns `Qc ∩ [a_1, e_0]` is nonzero. -/
theorem child_minor_ne_zero {f : Lambda} {s : ℕ} (D : MateData f s) (hs : 0 < s) (hr : 1 ≤ D.r)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e 0 = ((ε : ℤ) : Lambda) * f) :
    bd toep (window D.Qr (D.a 1) (D.e 0 + 1)) (window D.Qc (D.a 1) (D.e 0 + 1)) ≠ 0 := by
  obtain ⟨ε, hε⟩ := hε
  have hea := D.e_eq 0 (by omega)
  rw [zero_add] at hea
  have hlt : D.a 1 < D.e 0 := by omega
  have hei : D.e 0 ∉ D.Qr := D.data.e_not_mem 0 (by omega)
  have hai : D.a 1 ∉ D.Qc := D.data.a_not_mem 1 hr
  have hcard : (window D.Qr (D.a 1) (D.e 0 + 1)).card = (window D.Qc (D.a 1) (D.e 0 + 1)).card :=
    D.occ_window_card (k := 0) (by omega)
  have hrows : ∀ w ∈ window D.Qr (D.a 1) (D.e 0 + 1), w < D.e 0 := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hw.2) with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hei
  have hcols : ∀ w ∈ window D.Qc (D.a 1) (D.e 0 + 1), D.a 1 < w := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    rcases lt_or_eq_of_le hw.1.2 with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hai
  have hocc : bd toep (insert (D.e 0) (window D.Qr (D.a 1) (D.e 0 + 1)))
      (insert (D.a 1) (window D.Qc (D.a 1) (D.e 0 + 1))) =
      (((ε : ℤ) : Lambda)) * f := by
    rw [← hε]
    unfold occMinor
    rw [window_insert_row hlt.le, window_insert_col hlt.le]
  have hℓ : ((s.toPNat' : ℕ+) : ℕ) = D.e 0 - D.a 1 := by
    rw [Nat.toPNat'_coe, if_pos hs]; omega
  have hu : s.toPNat' ∉ ((((ε : ℤ) : Lambda)) : Lambda).vars := by
    exact free_unit _ ε
  have key := corner_coeff rfl hcard.symm hrows hcols hlt s.toPNat' hℓ hu hocc
  intro h0
  rw [h0, mul_zero] at key
  have hd0 : pderiv s.toPNat' f ≠ 0 := fun h => hd (h ▸ Ideal.zero_mem _)
  have hε0 : (((ε : ℤ) : Lambda)) ≠ 0 := by
    have := ε.ne_zero
    exact_mod_cast this
  exact mul_ne_zero hε0 hd0 key.symm

theorem mem_posSet_rev {m : ℕ} (S : Finset (Fin (m + 1))) (c : ℕ) :
    c ∈ posSet (S.map Fin.revPerm.toEmbedding) ↔
      ∃ h : c < m + 1, (⟨m - c, by omega⟩ : Fin (m + 1)) ∈ S := by
  constructor
  · rintro ⟨h, hmem⟩
    refine ⟨h, ?_⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply] at hmem
    obtain ⟨x, hx, hxc⟩ := hmem
    have : x = ⟨m - c, by omega⟩ := by
      apply Fin.ext
      have := congrArg Fin.val hxc
      have hx2 := x.2
      simp only [Fin.val_rev] at this
      simp only
      omega
    rwa [← this]
  · rintro ⟨h, hmem⟩
    refine ⟨h, ?_⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply]
    exact ⟨⟨m - c, by omega⟩, hmem, Fin.ext (by simp only [Fin.val_rev]; omega)⟩

/-- **The turned input of the first border agrees with the incident child's through degree `s`.**
`Z` is the first border board of the mate with the selections of `forward_border_agree`; `Y` the
child board of the occurrence `[a_1, e_0]`. -/
theorem turned_border_agree {f : Lambda} {s : ℕ} (D : MateData f s) (hs : 0 < s) (hr : 1 ≤ D.r)
    (ha0 : D.a 0 = 0) (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e 0 = ((ε : ℤ) : Lambda) * f)
    {LZ : Matrix (Fin (D.e 0 + 1)) (Fin (D.e 0 + 1)) LambdaField} {CZ IZ : Finset (Fin (D.e 0 + 1))}
    (hZ : IsPaddedInverse (mulMat (D.e 0) jtSeries) LZ CZ IZ)
    (hCZ : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ CZ ↔
      x ∈ window D.Qc 0 (D.e 0 + 1))
    (hIZ : ∀ x (hx : x < D.e 0 + 1), (⟨x, hx⟩ : Fin (D.e 0 + 1)) ∈ IZ ↔
      x ∈ window D.Qr 0 (D.e 0 + 1)) :
    ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsPaddedInverse (mulMat s jtSeries) LY CY IY ∧
      AgreeBelow (s + 1) (unitU s (antiT LY) jtSeries) (unitU (D.e 0) (antiT LZ) jtSeries) := by
  classical
  have hea := D.e_eq 0 (by omega)
  rw [zero_add] at hea
  have hlt : D.a 1 < D.e 0 := by omega
  have hei : D.e 0 ∉ D.Qr := D.data.e_not_mem 0 (by omega)
  have hai : D.a 1 ∉ D.Qc := D.data.a_not_mem 1 hr
  have hcard : (window D.Qr (D.a 1) (D.e 0 + 1)).card = (window D.Qc (D.a 1) (D.e 0 + 1)).card :=
    D.occ_window_card (k := 0) (by omega)
  have hne := child_minor_ne_zero D hs hr hd hε
  have hb1 : ∀ w ∈ window D.Qr (D.a 1) (D.e 0 + 1), D.a 1 ≤ w ∧ w - D.a 1 ≤ s := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    exact ⟨hw.1.2, by omega⟩
  have hb2 : ∀ w ∈ window D.Qc (D.a 1) (D.e 0 + 1), D.a 1 ≤ w ∧ w - D.a 1 ≤ s := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    exact ⟨hw.1.2, by omega⟩
  obtain ⟨LY, CY, IY, hY, hCY, hIY⟩ := window_board_sel
    (n := (window D.Qr (D.a 1) (D.e 0 + 1)).card) (m := s) (a := D.a 1) rfl hcard.symm hb1 hb2 hne
  refine ⟨LY, CY, IY, hY, ?_⟩
  have hlY : Fin.last s ∉ IY := by
    intro h
    have := (hIY s (by omega)).1 h
    simp only [window, above, Finset.mem_filter] at this
    exact hei (by have h' : D.a 1 + s = D.e 0 := by omega
                  rw [← h']; exact this.1.1)
  have hlZ : Fin.last (D.e 0) ∉ IZ := by
    intro h
    have := (hIZ (D.e 0) (by omega)).1 h
    simp only [window, above, Finset.mem_filter] at this
    exact hei this.1.1
  have hsel : ∀ (Q : Finset ℕ) (c : ℕ), c ≤ s →
      (D.a 1 + (s - c) ∈ window Q (D.a 1) (D.e 0 + 1) ↔ D.e 0 - c ∈ window Q 0 (D.e 0 + 1)) := by
    intro Q c hc
    have e1 : D.a 1 + (s - c) = D.e 0 - c := by omega
    rw [e1]
    simp only [window, above, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, Nat.zero_le _⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  have hC' : ∀ c < s + 1, c ∈ posSet (IY.map Fin.revPerm.toEmbedding) ↔
      c ∈ posSet (IZ.map Fin.revPerm.toEmbedding) := by
    intro c hc
    rw [mem_posSet_rev, mem_posSet_rev]
    constructor
    · rintro ⟨h, hm⟩
      refine ⟨by omega, (hIZ _ (by omega)).2 ?_⟩
      exact (hsel D.Qr c (by omega)).1 ((hIY _ (by omega)).1 hm)
    · rintro ⟨h, hm⟩
      refine ⟨by omega, (hIY _ (by omega)).2 ?_⟩
      exact (hsel D.Qr c (by omega)).2 ((hIZ _ (by omega)).1 hm)
  have hI' : ∀ ρ < s + 1, ρ ∈ posSet (CY.map Fin.revPerm.toEmbedding) ↔
      ρ ∈ posSet (CZ.map Fin.revPerm.toEmbedding) := by
    intro c hc
    rw [mem_posSet_rev, mem_posSet_rev]
    constructor
    · rintro ⟨h, hm⟩
      refine ⟨by omega, (hCZ _ (by omega)).2 ?_⟩
      exact (hsel D.Qc c (by omega)).1 ((hCY _ (by omega)).1 hm)
    · rintro ⟨h, hm⟩
      refine ⟨by omega, (hCY _ (by omega)).2 ?_⟩
      exact (hsel D.Qc c (by omega)).2 ((hCZ _ (by omega)).1 hm)
  have hker := hker_full (isPaddedInverse_antiT hY)
  intro j hj
  exact unitU_antiT_prefix hY hZ hlY hlZ (le_refl _) (by omega) hC' hI' hker hj

/-- **The border product of the first border of a profile is `U_H U_{Y^*}` through degree
`min (a_1, s + 1) - 1`.**  For a profile `P` with occurrences of a prime `f` of span `s > 0`,
`∂_s f ∉ (f)`: the first border board `Z_1` and the child board `Y` of the occurrence `[a_1, e_0]`
have `G(Z_1) = U_{Z_1}^* U_{Z_1}` equal to `U_P · U_{Y^*}` below `min (a_1) (s + 1)`, with `U_P` the
input of the proper padded inverse of `P`. -/
theorem first_border_G_agree_profile {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ}
    (O : ProfileOcc P f s) (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) :
    ∃ (LZ : Matrix (Fin (O.mate.e 0 + 1)) (Fin (O.mate.e 0 + 1)) LambdaField)
      (CZ IZ : Finset (Fin (O.mate.e 0 + 1)))
      (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsPaddedInverse (mulMat (O.mate.e 0) jtSeries) LZ CZ IZ ∧
      IsPaddedInverse (mulMat s jtSeries) LY CY IY ∧
      AgreeBelow (min (O.a 1) (s + 1))
        (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries * unitU s (antiT LY) jtSeries)
        (gOf (O.mate.e 0) jtSeries LZ) := by
  obtain ⟨LZ, CZ, IZ, hZ, hCZ, hIZ, hfwd⟩ := forward_border_agree_profile O hs
  obtain ⟨LY, CY, IY, hY, htur⟩ := turned_border_agree O.mate hs O.r_pos O.flags.a_zero hd
    ⟨_, (O.mate_occ_eq (by have := O.r_pos; omega)).choose_spec⟩ hZ hCZ hIZ
  refine ⟨LZ, CZ, IZ, LY, CY, IY, hZ, hY, ?_⟩
  exact agreeBelow_G_of_factors (hfwd.mono (min_le_left _ _)) (htur.mono (min_le_right _ _))

end SkewRestorationClock.Grid
