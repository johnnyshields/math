/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Chronological.Bridge
import SkewCoframeRigidity.Chronological.PeriodicAlphabet
import SkewCoframeRigidity.Periods.PeriodicIff
import SkewCoframeRigidity.Chronological.Example
import SkewCoframeRigidity.Exchange.Setting
import SkewCoframeRigidity.Exchange.Natural

/-!
# Chronological departure colors

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Chronological departure colors»
(`thm:chronological-periods`).

In the particle model of the parity-word criterion, the two normalized connected diagrams of a
comparison are the flag pairs `pairOf S S.A`, `pairOf S S.B` of the frame `{0, …, M}`, and each hop
is colored by its departure slot modulo `2d`.  `colorCount d F w` counts the complete histories of
the target of `F` with chronological word of colors `w`.

* `chronological_periods`: the colored counts of the two diagrams agree for every finite word
  of colors if and only if `d` divides `g = gcd Σ`.
* `colorCount_forward`: the forward direction, from `eq:exchange-minors` (`thm:finite-exchange`).
* `colorCount_converse`: the converse, from the minors of the complete periodic alphabet.

The forward direction uses the proved finite exchange theorem.  Sorry-free.
-/

namespace SkewCoframeRigidity.Chronological

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange
  SkewParityWord

variable {n : ℕ}

/-- The target of a normalized diagram is not the ground state: the target has the odd slot
`2M + 1` unless `M ∈ Y_D`, and `M ∈ Y_D` would give a row flag above `M`. -/
theorem target_ne_ground (M : ℕ) (D : BetaDiagram (n + 1)) (hD : DiagFrame D M) :
    (pairOf' M D hD).target ≠ ground M := by
  intro h
  have hY : M ∈ (pairOf' M D hD).Y := by
    by_contra hM
    have h1 : 2 * M + 1 ∈ (pairOf' M D hD).target := by
      rw [FlagPair.mem_target]
      right
      refine ⟨by omega, by omega, ?_⟩
      rw [show (2 * M + 1) / 2 = M by omega]
      exact hM
    rw [h] at h1
    simp only [ground, Finset.mem_image, Finset.mem_range] at h1
    obtain ⟨i, -, hi⟩ := h1
    omega
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hY
  have h2 := col_lt_row D i
  have h3 := row_le_M M D hD i
  have h4 := col_nonneg M D hD i
  have h5 : (D.col i).toNat = M := hi
  omega

/-- For `d = 0` every colored count vanishes: the only word is empty and the target is not the
ground state. -/
theorem colorCount_zero (M : ℕ) (D : BetaDiagram (n + 1)) (hD : DiagFrame D M)
    (w : List (Fin (2 * 0))) : colorCount 0 (pairOf' M D hD) w = 0 := by
  cases w with
  | nil =>
    simp only [colorCount, List.map_nil, histCountB]
    rw [ite_eq_right]
    exact fun h ↦ target_ne_ground M D hD h.symm
  | cons a _ => exact absurd a.2 (by omega)

/-- **`thm:chronological-periods`, forward direction, at every point of the graph.**  If `d`
divides `g = gcd Σ`, the colored word counts of the two diagrams agree for every word.  The input
`eq:exchange-minors` is `SkewCoframeRigidity.Exchange.finite_exchange_minors`.  For `d = 0` the
conclusion holds without the hypothesis, as every colored count vanishes. -/
theorem colorCount_forward (S : Setting n) {E : Type*} [Field E] [CharZero E] (p : Point S E)
    {d : ℕ} (hg : d ∣ p.sigma.gcd id) (w : List (Fin (2 * d))) :
    colorCount d (pairOf S S.A (memA S)) w = colorCount d (pairOf S S.B (memB S)) w := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [colorCount_zero S.M S.A (diagFrameOf (memA S)),
      colorCount_zero S.M S.B (diagFrameOf (memB S))]
  have hex := exchangeInput_of_generic S p.sigma (finite_exchange_minors p)
  exact colorCount_eq_of_exchange hd (fun j hj ↦ hg.trans (Finset.gcd_dvd hj)) hex w

/-- For a literal comparison `A = B` the set `Σ` is empty at every point: `β = U_B / U_A = 1`. -/
theorem sigma_eq_empty_of_eq (S : Setting n) {E : Type*} [Field E] [CharZero E] (p : Point S E)
    (hAB : S.A = S.B) : p.sigma = ∅ := by
  classical
  have h1 := p.beta_mul_U
  rw [← hAB] at h1
  have hne : (p.U S.A : PowerSeries E) ≠ 0 := fun h ↦
    p.constantCoeff_ne_zero_U S.A (by rw [h]; simp)
  have h2 : p.beta = 1 := mul_right_cancel₀ hne (by rw [h1, one_mul])
  ext j
  simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false,
    not_and, not_not, h2]
  intro hj
  rw [PowerSeries.coeff_one, ite_eq_right (by omega)]

/-- **`thm:chronological-periods`, converse direction, at every point of the graph.**  If the
colored word counts of the two diagrams agree for every word, then `d` divides `g = gcd Σ`.  The
converse half of `thm:periodic-gcd` is `Periods.dvd_gcd_of_periodicMinor_eq`.  The hypothesis
`0 < d` is needed: for `d = 0` the counts agree for every comparison (`colorCount_zero`), while
`0 ∣ g` means `Σ = ∅`. -/
theorem colorCount_converse (S : Setting n) {E : Type*} [Field E] [CharZero E] (p : Point S E)
    {d : ℕ} (hd : 0 < d)
    (hC : ∀ w : List (Fin (2 * d)),
      colorCount d (pairOf S S.A (memA S)) w = colorCount d (pairOf S S.B (memB S)) w) :
    d ∣ p.sigma.gcd id :=
  Periods.dvd_gcd_of_periodicMinor_eq p hd (periodicMinor_eq_of_colorCount_eq S hd hC)

/-- **`thm:chronological-periods`.**  Color each hop of the particle model by its departure slot
modulo `2d`.  The colored counts `C_A^{(d)}(w)`, `C_B^{(d)}(w)` of the two diagrams of a
comparison agree for every finite word `w` of colors if and only if `d` divides
`g = gcd Σ`, at every point `p` of the graph (`Σ` does not depend on the point:
`Point.sigma_eq_generic`).  The case of the paper's `E = ℚ(h₁, …, h_{M-1})` is
`p = genericPoint S`. -/
theorem chronological_periods (S : Setting n) {E : Type*} [Field E] [CharZero E] (p : Point S E)
    {d : ℕ} (hd : 0 < d) :
    (∀ w : List (Fin (2 * d)),
      colorCount d (pairOf S S.A (memA S)) w = colorCount d (pairOf S S.B (memB S)) w) ↔
      d ∣ p.sigma.gcd id :=
  ⟨colorCount_converse S p hd, fun hg w ↦ colorCount_forward S p hg w⟩

/-- **The converse without `schur_eq`.**  Two normalized diagrams `A`, `B` of the same span and row
count, `A` connected, whose colored word counts agree for every word of colors modulo `2d`, have
the same skew Schur function, and `d` divides `g = gcd Σ` of the resulting comparison.  The equality
of the Schur functions is derived (`s_eq_of_colorCount_eq`), not assumed. -/
theorem colorCount_converse_of_flags (A B : BetaDiagram (n + 1)) (hA : A.Connected)
    (nA : A.col (Fin.last n) = 0) (nB : B.col (Fin.last n) = 0) (hspan : span A = span B)
    {d : ℕ} (hd : 0 < d)
    (hC : ∀ w : List (Fin (2 * d)),
      colorCount d (pairOf' (span A) A ⟨nA, rfl⟩) w =
        colorCount d (pairOf' (span A) B ⟨nB, hspan.symm⟩) w) :
    ∃ h : A.schur = B.schur,
      d ∣ (genericPoint (Setting.ofSchurEq A B hA nA nB h)).sigma.gcd id := by
  have hs := s_eq_of_colorCount_eq hd hC
  rw [pairOf'_s (span A) A ⟨nA, rfl⟩, pairOf'_s (span A) B ⟨nB, hspan.symm⟩] at hs
  have h : A.schur = B.schur := completeToLam_injective hs
  exact ⟨h, colorCount_converse (Setting.ofSchurEq A B hA nA nB h)
    (genericPoint (Setting.ofSchurEq A B hA nA nB h)) hd hC⟩

/-- For `d = 1` all colored word counts of the two diagrams agree: the two departure residues give
the original parity-word counts, which agree because the skew determinants do.  This is the case
`d = 1` of `chronological_periods` without the exchange. -/
theorem colorCount_one_eq (S : Setting n) (w : List (Fin (2 * 1))) :
    colorCount 1 (pairOf S S.A (memA S)) w = colorCount 1 (pairOf S S.B (memB S)) w :=
  (colorCount_one_iff _ _).2 (fun w ↦ parity_forward _ _ (pairOf_s_eq S) w) w

/-- The hypothesis `0 < d` of the converse is needed: on the comparison `exSetting` the colored
counts for `d = 0` agree for every word, while `0 ∣ g` fails because `2 ∤ g` (`exCount_two_ne`).

**No consumer here:** the refuting instance for dropping `0 < d` from `chronological_periods`. -/
theorem chronological_periods_zero_fails :
    ¬ ((∀ w : List (Fin (2 * 0)),
        colorCount 0 (pairOf exSetting exSetting.A (memA _)) w =
          colorCount 0 (pairOf exSetting exSetting.B (memB _)) w) ↔
      0 ∣ (genericPoint exSetting).sigma.gcd id) := by
  intro h
  have hL : ∀ w : List (Fin (2 * 0)),
      colorCount 0 (pairOf exSetting exSetting.A (memA _)) w =
        colorCount 0 (pairOf exSetting exSetting.B (memB _)) w := fun w ↦ by
    rw [colorCount_zero _ _ (diagFrameOf (memA exSetting)),
      colorCount_zero _ _ (diagFrameOf (memB exSetting))]
  have h0 := zero_dvd_iff.1 (h.1 hL)
  have h2 : ¬ 2 ∣ (genericPoint exSetting).sigma.gcd id := fun h2 ↦
    exCount_two_ne ((chronological_periods exSetting (genericPoint exSetting) (by norm_num)).2 h2)
  exact h2 (by rw [h0]; exact dvd_zero 2)

end SkewCoframeRigidity.Chronological
