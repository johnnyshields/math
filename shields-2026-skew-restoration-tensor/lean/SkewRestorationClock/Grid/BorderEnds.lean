/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderEnds.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.BorderMate
import SkewRestorationClock.Grid.BorderTurned

/-!
# The two ends of a border board against its incident children

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, proof: "Starting with the forward parent input, division of the first border
product by that input fixes the opposite input of the first child.  Division of the child's
intrinsic product fixes its forward input.  Continue along the chain").

For a mate `D` with occurrences `k < r` (the occurrence `k` is the block `[a_{k+1}, e_k]`, of span
`s`) and the border boards `Z_i` of `border_board_sel` (window `[a_i, e_i]`):

* `child_board_sel`: the board `Y_k` of the occurrence `k` (span `s`, selections shifted by
  `a_{k+1}`), with nonzero minor;
* `forward_prev_agree` (`1 ≤ i ≤ r`): the forward input of `Z_i` agrees with that of `Y_{i-1}`
  through degree `s`;
* `turned_next_agree` (`i < r`): the turned input of `Z_i` agrees with that of `Y_i` through
  degree `s`.

Both use the full prefix `s + 1` of the child, where the prefix system is the square system of the
invertible child board (`hker_full`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries MvPolynomial

variable {f : Lambda} {s : ℕ}

/-- `LY` is the board of the occurrence `k` of the mate `D`: a padded inverse of `M_H` of span `s`
with the selection of `child_board_sel`. -/
def IsChildBoard (D : MateData f s) (k : ℕ) (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
    (CY IY : Finset (Fin (s + 1))) : Prop :=
  IsPaddedInverse (mulMat s jtSeries) LY CY IY ∧
    (∀ x (hx : x < s + 1), (⟨x, hx⟩ : Fin (s + 1)) ∈ CY ↔
      D.a (k + 1) + x ∈ window D.Qc (D.a (k + 1)) (D.e k + 1)) ∧
    (∀ x (hx : x < s + 1), (⟨x, hx⟩ : Fin (s + 1)) ∈ IY ↔
      D.a (k + 1) + x ∈ window D.Qr (D.a (k + 1)) (D.e k + 1))

/-- **The occurrence `k` has nonzero proper minor.** -/
theorem child_minor_ne_zero_at (D : MateData f s) (hs : 0 < s) {k : ℕ} (hk : k < D.r)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e k = ((ε : ℤ) : Lambda) * f) :
    bd toep (window D.Qr (D.a (k + 1)) (D.e k + 1)) (window D.Qc (D.a (k + 1)) (D.e k + 1)) ≠ 0 := by
  obtain ⟨ε, hε⟩ := hε
  have hea := D.e_eq k hk
  have hlt : D.a (k + 1) < D.e k := by omega
  have hei : D.e k ∉ D.Qr := D.data.e_not_mem k (by omega)
  have hai : D.a (k + 1) ∉ D.Qc := D.data.a_not_mem (k + 1) hk
  have hcard : (window D.Qr (D.a (k + 1)) (D.e k + 1)).card =
      (window D.Qc (D.a (k + 1)) (D.e k + 1)).card := D.occ_window_card hk
  have hrows : ∀ w ∈ window D.Qr (D.a (k + 1)) (D.e k + 1), w < D.e k := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hw.2) with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hei
  have hcols : ∀ w ∈ window D.Qc (D.a (k + 1)) (D.e k + 1), D.a (k + 1) < w := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    rcases lt_or_eq_of_le hw.1.2 with h | h
    · exact h
    · exact absurd (h ▸ hw.1.1) hai
  have hocc : bd toep (insert (D.e k) (window D.Qr (D.a (k + 1)) (D.e k + 1)))
      (insert (D.a (k + 1)) (window D.Qc (D.a (k + 1)) (D.e k + 1))) =
      (((ε : ℤ) : Lambda)) * f := by
    rw [← hε]
    unfold occMinor
    rw [window_insert_row hlt.le, window_insert_col hlt.le]
  have hℓ : ((s.toPNat' : ℕ+) : ℕ) = D.e k - D.a (k + 1) := by
    rw [Nat.toPNat'_coe, if_pos hs]; omega
  have hu : s.toPNat' ∉ ((((ε : ℤ) : Lambda)) : Lambda).vars := free_unit _ ε
  have key := corner_coeff rfl hcard.symm hrows hcols hlt s.toPNat' hℓ hu hocc
  intro h0
  rw [h0, mul_zero] at key
  have hd0 : pderiv s.toPNat' f ≠ 0 := fun h => hd (h ▸ Ideal.zero_mem _)
  have hε0 : (((ε : ℤ) : Lambda)) ≠ 0 := by
    have := ε.ne_zero
    exact_mod_cast this
  exact mul_ne_zero hε0 hd0 key.symm

/-- **The board of the occurrence `k`**, of span `s`, with its selection shifted by `a_{k+1}`. -/
theorem child_board_sel (D : MateData f s) (hs : 0 < s) {k : ℕ} (hk : k < D.r)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e k = ((ε : ℤ) : Lambda) * f) :
    ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsPaddedInverse (mulMat s jtSeries) LY CY IY ∧
      (∀ x (hx : x < s + 1), (⟨x, hx⟩ : Fin (s + 1)) ∈ CY ↔
        D.a (k + 1) + x ∈ window D.Qc (D.a (k + 1)) (D.e k + 1)) ∧
      (∀ x (hx : x < s + 1), (⟨x, hx⟩ : Fin (s + 1)) ∈ IY ↔
        D.a (k + 1) + x ∈ window D.Qr (D.a (k + 1)) (D.e k + 1)) := by
  have hea := D.e_eq k hk
  have hne := child_minor_ne_zero_at D hs hk hd hε
  have hcard : (window D.Qr (D.a (k + 1)) (D.e k + 1)).card =
      (window D.Qc (D.a (k + 1)) (D.e k + 1)).card := D.occ_window_card hk
  have hb1 : ∀ w ∈ window D.Qr (D.a (k + 1)) (D.e k + 1), D.a (k + 1) ≤ w ∧ w - D.a (k + 1) ≤ s := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    exact ⟨hw.1.2, by omega⟩
  have hb2 : ∀ w ∈ window D.Qc (D.a (k + 1)) (D.e k + 1), D.a (k + 1) ≤ w ∧ w - D.a (k + 1) ≤ s := by
    intro w hw
    simp only [window, above, Finset.mem_filter] at hw
    exact ⟨hw.1.2, by omega⟩
  obtain ⟨LY, CY, IY, hY, hCY, hIY⟩ := window_board_sel
    (n := (window D.Qr (D.a (k + 1)) (D.e k + 1)).card) (m := s) (a := D.a (k + 1)) rfl hcard.symm
    hb1 hb2 hne
  exact ⟨LY, CY, IY, hY, hCY, hIY⟩

/-- **The forward input of `Z_i` agrees with that of the previous child `Y_{i-1}` through degree
`s`** (`1 ≤ i ≤ r`). -/
theorem forward_prev_agree (D : MateData f s) (hs : 0 < s) {i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ D.r)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e (i - 1) = ((ε : ℤ) : Lambda) * f)
    {m : ℕ} (hm : D.e i - D.a i = m)
    {LZ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CZ IZ : Finset (Fin (m + 1))}
    (hZ : IsPaddedInverse (mulMat m jtSeries) LZ CZ IZ)
    (hCZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ CZ ↔
      D.a i + x ∈ window D.Qc (D.a i) (D.e i + 1))
    (hIZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ IZ ↔
      D.a i + x ∈ window D.Qr (D.a i) (D.e i + 1)) :
    ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard D (i - 1) LY CY IY ∧
      AgreeBelow (s + 1) (unitU s LY jtSeries) (unitU m LZ jtSeries) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hk : k < D.r := by omega
  have hε' : ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e k = ((ε : ℤ) : Lambda) * f := by
    simpa using hε
  obtain ⟨LY, CY, IY, hY, hCY, hIY⟩ := child_board_sel D hs hk hd hε'
  refine ⟨LY, CY, IY, ⟨hY, hCY, hIY⟩, ?_⟩
  have hea := D.e_eq k hk
  have hlt : D.e k < D.e (k + 1) := D.data.e_lt (by omega) hir
  have h0Y : (0 : Fin (s + 1)) ∉ CY := by
    intro h
    have := (hCY 0 (by omega)).1 h
    simp only [window, above, Finset.mem_filter, add_zero] at this
    exact D.data.a_not_mem (k + 1) hk this.1.1
  have h0Z : (0 : Fin (m + 1)) ∉ CZ := by
    intro h
    have := (hCZ 0 (by omega)).1 h
    simp only [window, above, Finset.mem_filter, add_zero] at this
    exact D.data.a_not_mem (k + 1) hir this.1.1
  have hC : ∀ c < s + 1, c ∈ posSet CY ↔ c ∈ posSet CZ := by
    intro c hc
    constructor
    · rintro ⟨h, hm'⟩
      refine ⟨by omega, (hCZ c (by omega)).2 ?_⟩
      have := (hCY c h).1 hm'
      simp only [window, above, Finset.mem_filter] at this ⊢
      exact ⟨⟨this.1.1, this.1.2⟩, by omega⟩
    · rintro ⟨h, hm'⟩
      refine ⟨hc, (hCY c hc).2 ?_⟩
      have := (hCZ c h).1 hm'
      simp only [window, above, Finset.mem_filter] at this ⊢
      exact ⟨⟨this.1.1, this.1.2⟩, by omega⟩
  have hI : ∀ ρ < s + 1, ρ ∈ posSet IY ↔ ρ ∈ posSet IZ := by
    intro c hc
    constructor
    · rintro ⟨h, hm'⟩
      refine ⟨by omega, (hIZ c (by omega)).2 ?_⟩
      have := (hIY c h).1 hm'
      simp only [window, above, Finset.mem_filter] at this ⊢
      exact ⟨⟨this.1.1, this.1.2⟩, by omega⟩
    · rintro ⟨h, hm'⟩
      refine ⟨hc, (hIY c hc).2 ?_⟩
      have := (hIZ c h).1 hm'
      simp only [window, above, Finset.mem_filter] at this ⊢
      exact ⟨⟨this.1.1, this.1.2⟩, by omega⟩
  exact unitU_prefix hY hZ h0Y h0Z (le_refl _) (by omega) hC hI (hker_full hY)

/-- **The turned input of `Z_i` agrees with that of the next child `Y_i` through degree `s`**
(`i < r`). -/
theorem turned_next_agree (D : MateData f s) (hs : 0 < s) {i : ℕ} (hir : i < D.r)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e i = ((ε : ℤ) : Lambda) * f)
    {m : ℕ} (hm : D.e i - D.a i = m)
    {LZ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CZ IZ : Finset (Fin (m + 1))}
    (hZ : IsPaddedInverse (mulMat m jtSeries) LZ CZ IZ)
    (hCZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ CZ ↔
      D.a i + x ∈ window D.Qc (D.a i) (D.e i + 1))
    (hIZ : ∀ x (hx : x < m + 1), (⟨x, hx⟩ : Fin (m + 1)) ∈ IZ ↔
      D.a i + x ∈ window D.Qr (D.a i) (D.e i + 1)) :
    ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard D i LY CY IY ∧
      AgreeBelow (s + 1) (unitU s (antiT LY) jtSeries) (unitU m (antiT LZ) jtSeries) := by
  classical
  obtain ⟨LY, CY, IY, hY, hCY, hIY⟩ := child_board_sel D hs hir hd hε
  refine ⟨LY, CY, IY, ⟨hY, hCY, hIY⟩, ?_⟩
  have hea := D.e_eq i hir
  have hai : D.a i ≤ D.a (i + 1) := (D.data.a_lt (by omega) (by omega : i + 1 ≤ D.r)).le
  have hei : D.e i ∉ D.Qr := D.data.e_not_mem i (by omega)
  have hm' : m = D.e i - D.a i := hm.symm
  have hlY : Fin.last s ∉ IY := by
    intro h
    have := (hIY s (by omega)).1 h
    simp only [window, above, Finset.mem_filter] at this
    exact hei (by have h' : D.a (i + 1) + s = D.e i := by omega
                  rw [← h']; exact this.1.1)
  have hlZ : Fin.last m ∉ IZ := by
    intro h
    have := (hIZ m (by omega)).1 h
    simp only [window, above, Finset.mem_filter] at this
    exact hei (by have h' : D.a i + m = D.e i := by omega
                  rw [← h']; exact this.1.1)
  have hsel : ∀ (Q : Finset ℕ) (c : ℕ), c ≤ s →
      (D.a (i + 1) + (s - c) ∈ window Q (D.a (i + 1)) (D.e i + 1) ↔
        D.a i + (m - c) ∈ window Q (D.a i) (D.e i + 1)) := by
    intro Q c hc
    have e1 : D.a (i + 1) + (s - c) = D.a i + (m - c) := by omega
    rw [e1]
    simp only [window, above, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  have hC' : ∀ c < s + 1, c ∈ posSet (IY.map Fin.revPerm.toEmbedding) ↔
      c ∈ posSet (IZ.map Fin.revPerm.toEmbedding) := by
    intro c hc
    rw [mem_posSet_rev, mem_posSet_rev]
    constructor
    · rintro ⟨h, hmem⟩
      refine ⟨by omega, (hIZ _ (by omega)).2 ?_⟩
      exact (hsel D.Qr c (by omega)).1 ((hIY _ (by omega)).1 hmem)
    · rintro ⟨h, hmem⟩
      refine ⟨by omega, (hIY _ (by omega)).2 ?_⟩
      exact (hsel D.Qr c (by omega)).2 ((hIZ _ (by omega)).1 hmem)
  have hI' : ∀ ρ < s + 1, ρ ∈ posSet (CY.map Fin.revPerm.toEmbedding) ↔
      ρ ∈ posSet (CZ.map Fin.revPerm.toEmbedding) := by
    intro c hc
    rw [mem_posSet_rev, mem_posSet_rev]
    constructor
    · rintro ⟨h, hmem⟩
      refine ⟨by omega, (hCZ _ (by omega)).2 ?_⟩
      exact (hsel D.Qc c (by omega)).1 ((hCY _ (by omega)).1 hmem)
    · rintro ⟨h, hmem⟩
      refine ⟨by omega, (hCY _ (by omega)).2 ?_⟩
      exact (hsel D.Qc c (by omega)).2 ((hCZ _ (by omega)).1 hmem)
  intro j hj
  exact unitU_antiT_prefix hY hZ hlY hlZ (le_refl _) (by omega) hC' hI'
    (hker_full (isPaddedInverse_antiT hY)) hj

end SkewRestorationClock.Grid
