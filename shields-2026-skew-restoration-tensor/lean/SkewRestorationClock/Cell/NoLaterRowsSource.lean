/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/NoLaterRowsSource.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopFamStart
import SkewRestorationClock.Cell.TwoStartsChart

/-!
# The positive rows of a chart source see no later input at a head window

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`):
"Every nongrid row of `P` below `m p` agrees with the corresponding strip row and sees no input
beyond its band."

* `composite_noLaterRows`: for a composite `B = ω ∘ A` with the strip formula below `M p`, the rows
  `1, …, w` of the window `j p`, `j < M`, of the projection of the proper board of `B` and of its turn
  have no input beyond the window (`Strip.rowP_plus`, `Strip.rowP_minus`: the band end of a head row is
  the head end).
* `chart_source_noLaterRows`: the same for the proper board of a chart source of a proper legal chart,
  both reads, `NoLaterRows` at every head window `j p`, `j < M` (`lem_strip` with the row outer).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Ribbon SkewRestorationClock.Domino Matrix PowerSeries

/-- **Rows `1, …, w` of a head window from the band-end bound.** -/
theorem noLaterRows_of_bandEnd {m p w j : ℕ} {P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hp0 : 0 < p) (hw : w < p) {M : ℕ} (hjM : j < M)
    (h : ∀ i, i < M * p → ¬ p ∣ i → ∀ k, bandEnd p w i ≤ k → Operators.ext P i k = 0) :
    ∀ i l, j * p + 1 ≤ i → i < j * p + (w + 1) → j * p + (w + 1) ≤ l → Operators.ext P i l = 0 := by
  intro i l h1 h2 h3
  obtain ⟨r, rfl⟩ : ∃ r, i = j * p + r := ⟨i - j * p, by omega⟩
  have hrp : r < p := by omega
  have hlt : j * p + r < M * p := by
    have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hjM
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hnd : ¬ p ∣ j * p + r := by
    intro hd
    have := (Nat.dvd_add_right (dvd_mul_left p j)).1 hd
    have := Nat.le_of_dvd (by omega) this
    omega
  refine h _ hlt hnd l ?_
  rw [bandEnd_of hp0 j r hrp, if_pos (by omega)]
  omega

/-- **`composite_noLaterRows`.** -/
theorem composite_noLaterRows {ω : MarkedInner} {p : ℕ} {A R : Diagram} {M N : ℕ}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspA : span A = M) (hspR : span R = N)
    (hMN : M ≤ N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l l' : LambdaField⟦X⟧}
    (hl0 : coeff 0 l = 1) (hl0' : coeff 0 l' = 1)
    (hstrip : ∀ n, n < M * p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < M * p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l'))
    {j : ℕ} (hjM : j < M) :
    NoLaterRows (Prof.span (cellProfile (ω.compose A)).2) ω.width (j * p)
        (bdL (ω.compose A)) ∧
      NoLaterRows (Prof.span (cellProfile (ω.compose A)).2) ω.width (j * p)
        (antiT (bdL (ω.compose A))) := by
  have hw := width_lt_of_legal hω hp
  have hp0 : 0 < p := by omega
  exact ⟨noLaterRows_of_bandEnd hp0 hw hjM
      (rowP_plus hω hp hf hA hR hspA hspR hMN hRrow hl0 hstrip),
    noLaterRows_of_bandEnd hp0 hw hjM
      (rowP_minus hω hp hf hA hR hspA hspR hMN hRrow hl0' hstrip')⟩


/-- **The rows `1, …, w` of every head window `j p`, `j < M`, of a chart source see no later input,
in both reads.** -/
theorem chart_source_noLaterRows {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF : Profile (r + 1))
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) {j : ℕ} (hjM : j < span χ.D) :
    NoLaterRows (Prof.span PF) χ.ω.width (j * p) (Prof.properPaddedInverse PF) ∧
      NoLaterRows (Prof.span PF) χ.ω.width (j * p) (antiT (Prof.properPaddedInverse PF)) := by
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hχ.span_data hF
  obtain ⟨⟨hD, hc, hcE, hω⟩, hper⟩ := hχ
  have hper' : χ.ω.period = p := by
    have : (χ.ω.period : ℤ) = p := hper
    exact_mod_cast this
  have e : cellProfile (χ.ω.compose χ.D) = ⟨r + 1, PF⟩ := by
    obtain ⟨t, ht⟩ := hF
    have hB : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
    have h1 : cellProfile (χ.ω.compose χ.D) = cellProfile F := by
      rw [ht]; exact (cellProfile_translate hB t).symm
    rw [h1, hFeq]; exact cellProfile_translate_cells PF v
  have hMpos : 0 < span χ.D + 1 := by omega
  have hstrip := lem_strip (ω := χ.ω) (R := rowOuter (span χ.D + 1) hMpos) (A := χ.D) (p := p)
    (M := span χ.D) (N := span χ.D + 1) hω hper' (by omega) hD (rowOuter_connected _ _) rfl
    (span_rowOuter _ _) (Nat.lt_succ_self _) (fun i h1 _ => wordY_rowOuter _ _ i h1)
  obtain ⟨l, l', c, hl0, hl0', hstripP, hstripT, -, -, -, -, ⟨s, t, hph, -⟩⟩ := hstrip
  have h := composite_noLaterRows (ω := χ.ω) (p := p) (R := rowOuter (span χ.D + 1) hMpos)
    (M := span χ.D) (N := span χ.D + 1) hω hper' (by omega) hD (rowOuter_connected _ _) rfl
    (span_rowOuter _ _) (Nat.le_succ _) (fun i h1 _ => wordY_rowOuter _ _ i h1) hl0 hl0'
    hstripP hstripT hjM
  unfold bdL at h
  generalize cellProfile (χ.ω.compose χ.D) = Q at h e
  subst e
  exact h

end SkewRestorationClock.Cell
