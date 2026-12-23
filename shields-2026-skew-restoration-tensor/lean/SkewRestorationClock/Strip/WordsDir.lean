/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsDir.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsFree
import SkewRestorationClock.Compensation.Comp2Direction

/-!
# Producers for the gauge, the turned end and the directions of `free_action_final_strip`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `eq:lifts`): "Its projection is then the corresponding neutral projection with
the actual low gauges", the turned end `B' = (A')^*`, and the directions `f°_{a,v}`.

* `W_low_eq`: for a board `L` of span `m` whose selection in the first and in the last window
  agrees with that of the proper board of a composite `ω ∘ A`, the series `W = H U U'` of `L`
  agrees through degree `w` with `H Γ`, `Γ = gammaPair (ω ∘ A)` (`unitU_low_eq`,
  `turned_low_iff`).  This gives `hWL`, `hWK` of `free_action_final_strip`.
* `EndData.turn`: the turned end data of `E`, given a padded inverse of the coarse board of the
  half-turned outer at `c'`; its mark, row outer and outer are the half-turns (`hERω`, `hERR`,
  `hERA` hold by `rfl`).
* `gammaPair_rotate`: `Γ` of the half-turn is `Γ`.
* `endDir_fcirc`: the direction `f° = z^{ap} b_v / (𝓗 Γ)` of a strip satisfies `EndData.Dir`
  with `ρ = 1`, given the variation on the board of the strip.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Grid PowerSeries Matrix

variable {ω : MarkedInner} {p : ℕ}

/-- **The actual low gauges.**  See the module docstring. -/
theorem W_low_eq {m : ℕ} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH : Finset (Fin (m + 1))} (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0H : (0 : Fin (m + 1)) ∉ CH) (lH : Fin.last m ∉ IH) (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A)
    (hw : ω.width ≤ m)
    (hlowC : ∀ c < ω.width + 1, c ∈ posSet CH ↔
      c ∈ posSet (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)))
    (hlowI : ∀ c < ω.width + 1, c ∈ posSet IH ↔
      c ∈ posSet (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)))
    (h₁ : (m - ω.width) + (ω.width + 1) ≤ m + 1)
    (h₂ : span A * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1)
    (tC : winSel (m - ω.width) ω.width h₁ CH =
      winSel (span A * p) ω.width h₂
        (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)))
    (tI : winSel (m - ω.width) ω.width h₁ IH =
      winSel (span A * p) ω.width h₂
        (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2))) :
    ∀ n ≤ ω.width, coeff n (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) =
      coeff n (jtSeries * gammaPair (ω.compose A)) := by
  obtain ⟨hL₂, h0₂, hl₂⟩ := bdL_facts (ω.compose A)
  have hsp := strip_span hω hp hA
  have hw₂ : 0 + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1 := by omega
  have hb₁ : (m - ω.width) + (ω.width + 1) + 0 = m + 1 := by omega
  have hb₂ : span A * p + (ω.width + 1) + 0 = Prof.span (cellProfile (ω.compose A)).2 + 1 := by
    rw [hsp]; omega
  have hw₁₀ : 0 + (ω.width + 1) ≤ m + 1 := by omega
  have h0H' : (0 : Fin (m + 1)) ∉ IH.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using lH
  have h0₂' : (0 : Fin (Prof.span (cellProfile (ω.compose A)).2 + 1)) ∉
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
        Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using hl₂
  have k2 : IsCut (antiT (bdL (ω.compose A))) (0 + (ω.width + 1)) := by
    refine isCut_antiT_of _ (by omega) ?_
    have e : Prof.span (cellProfile (ω.compose A)).2 + 1 - (0 + (ω.width + 1)) = span A * p := by
      rw [hsp]; omega
    rw [e]; exact isCut_head_last hω hp hf hA
  have gU : ∀ n ≤ ω.width, coeff n (unitU m LH jtSeries) =
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A)) jtSeries) :=
    unitU_low_eq hLH h0H hL₂ h0₂ hw hw₂ (isCut_head_zero hω hp hf hA) hlowC hlowI
  have gU' : ∀ n ≤ ω.width, coeff n (unitU m (antiT LH) jtSeries) =
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) :=
    unitU_low_eq (isPaddedInverse_antiT hLH) h0H' (isPaddedInverse_antiT hL₂) h0₂' hw hw₂ k2
      (turned_low_iff hb₁ hb₂ hw₁₀ hw₂ h₁ h₂ tI) (turned_low_iff hb₁ hb₂ hw₁₀ hw₂ h₁ h₂ tC)
  have eW : jtSeries * gammaPair (ω.compose A) =
      jtSeries * diagU (ω.compose A) *
        unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries := by
    unfold gammaPair; ring
  rw [eW]
  intro n hn
  exact coeff_mul_low_eq (coeff_mul_low_eq (fun _ _ => rfl) gU) gU' n hn

/-- **`Γ` of the half-turn is `Γ`.** -/
theorem gammaPair_rotate {B : Diagram} (hB : IsConnectedSkew B) :
    gammaPair (rotate B) = gammaPair B := by
  have h1 := diagU_rotate (D := rotate B) (SkewGluing.isConnectedSkew_rotate hB)
  rw [SkewGluing.rotate_rotate] at h1
  unfold gammaPair
  rw [← h1, diagU_rotate hB, mul_comm]

/-- **The turned end data.**  Given a padded inverse of the coarse board of the half-turned outer at
`c'`, the end data through `(ω*, A*, R*)` with the roles of the two phases and of the two coarse
series exchanged. -/
noncomputable def _root_.SkewRestorationClock.Compensation.EndData.turn {p a : ℕ} (E : EndData p a)
    {Lc' : Matrix (Fin (Prof.span (cellProfile (rotate E.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate E.A)).2 + 1)) LambdaField}
    (hLc' : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate E.A)).2) E.c') Lc'
      (Finset.univ.image (Prof.properCol (cellProfile (rotate E.A)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (rotate E.A)).2))) : EndData p a where
  ω := E.ω.rotate
  s := E.s'
  t := E.t'
  s' := E.s
  t' := E.t
  A := rotate E.A
  R := rotate E.R
  M := E.M
  N := E.N
  c := E.c'
  c' := E.c
  hω := MarkedInner.isLegal_rotate E.hω
  hp := (MarkedInner.period_rotate E.ω).trans E.hp
  hf2 := E.hf2
  hph := E.hph'
  hph' := by rw [MarkedInner.rotate_rotate]; exact E.hph
  hA := SkewGluing.isConnectedSkew_rotate E.hA
  hR := SkewGluing.isConnectedSkew_rotate E.hR
  hspA := by rw [SkewGluing.span_rotate]; exact E.hspA
  hspR := by rw [SkewGluing.span_rotate]; exact E.hspR
  hMN := E.hMN
  hRrow := wordY_rotate_row E.hR E.hspR E.hRrow
  hσ := E.hσ'
  hHc := E.hHc'
  hσ' := by
    simp only [MarkedInner.rotate_rotate, SkewGluing.rotate_rotate]; exact E.hσ
  hHc' := by
    simp only [MarkedInner.rotate_rotate, SkewGluing.rotate_rotate]; exact E.hHc
  Lc := Lc'
  hLc := hLc'
  ha := E.ha
  haM := E.haM

theorem isVariation_mono {D : DerOn LambdaField} {m m' : ℕ}
    {f : LambdaField⟦X⟧} (h : IsVariation D m jtSeries f) (hm : m' ≤ m) :
    IsVariation D m' jtSeries f := fun n hn => h n (by omega)

theorem constantCoeff_HG (B : Diagram) :
    constantCoeff (jtSeries * gammaPair B) ≠ 0 := by
  rw [map_mul, constantCoeff_jtSeries, constantCoeff_gammaPair]; simp

/-- **The direction `f°` of a strip satisfies `EndData.Dir` with `ρ = 1`.** -/
theorem endDir_fcirc {a : ℕ} (E : EndData p a) {W : LambdaField⟦X⟧}
    (x : Fin (E.ω.width + 1) → LambdaField) (hx : rhoRow E.ω.width W ⬝ᵥ x = 0)
    {D : DerOn LambdaField}
    (hvar : IsVariation D (Prof.span (cellProfile (E.ω.compose E.R)).2) jtSeries
      (fcirc (jtSeries * gammaPair (E.ω.compose E.R)) W E.ω.width a p x)) :
    E.Dir D (fcirc (jtSeries * gammaPair (E.ω.compose E.R)) W E.ω.width a p x) := by
  have hw := width_lt_of_legal E.hω E.hp
  have hp0 : 0 < p := by have := E.hf2; omega
  refine ⟨bSeries W E.ω.width x, 1, fun n hn => coeff_bSeries_of_gt W _ x hn,
    coeff_bSeries_w_zero W _ x hx, fun n hn => coeff_fcirc_lt _ W _ a p x hn, hvar, ?_⟩
  intro n hn
  rw [gridExpand_one hp0, mul_one, show gammaPair (E.ω.compose E.R) *
      (jtSeries * fcirc (jtSeries * gammaPair (E.ω.compose E.R)) W E.ω.width a p x) =
      (jtSeries * gammaPair (E.ω.compose E.R)) *
        fcirc (jtSeries * gammaPair (E.ω.compose E.R)) W E.ω.width a p x by ring,
    mul_fcirc (constantCoeff_HG _)]

/-- The strip hypotheses of the turned end data follow from those of the end data. -/
theorem EndData.Dir_turn {a : ℕ} (E : EndData p a)
    {Lc' : Matrix (Fin (Prof.span (cellProfile (rotate E.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate E.A)).2 + 1)) LambdaField}
    (hLc' : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate E.A)).2) E.c') Lc'
      (Finset.univ.image (Prof.properCol (cellProfile (rotate E.A)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (rotate E.A)).2)))
    {D : DerOn LambdaField} {f : LambdaField⟦X⟧} (h : E.Dir D f) : (E.turn hLc').Dir D f := by
  obtain ⟨b, ρ, h1, h2, h3, hv, hΓ⟩ := h
  have hS := E.hω.isConnectedSkew_compose E.hR
  have e : (E.turn hLc').ω.compose (E.turn hLc').R = rotate (E.ω.compose E.R) :=
    MarkedInner.rotate_compose E.hR.2.1 E.ω
  have hspan : Prof.span (cellProfile ((E.turn hLc').ω.compose (E.turn hLc').R)).2 =
      Prof.span (cellProfile (E.ω.compose E.R)).2 := by
    rw [e, span_bd (SkewGluing.isConnectedSkew_rotate hS), SkewGluing.span_rotate, span_bd hS]
  have hwid : (E.turn hLc').ω.width = E.ω.width := MarkedInner.width_rotate E.ω
  refine ⟨b, ρ, fun n hn => h1 n (by rw [← hwid]; exact hn), by rw [hwid]; exact h2, h3, ?_, ?_⟩
  · rw [hspan]; exact hv
  · intro n hn
    have hn' : n < E.N * p + E.ω.width := by
      have : n < (E.turn hLc').N * p + (E.turn hLc').ω.width := hn
      rw [hwid] at this; exact this
    rw [e, gammaPair_rotate hS]
    exact hΓ n hn'

/-- **The directions of `lem:free-action` for the strip setting.**  For `x ∈ R_0` over `Λ` a
direction of `eq:lifts` is given by `hD` with the driver `f° = z^{ap} b_x / (𝓗 Γ_E)`.  The
variation of `f°` on the board gives the strip hypotheses of the left source end and of the turned
end (`endDir_fcirc`, `EndData.Dir_turn`); the strip hypotheses of the child are `hY`. -/
theorem hdir_of_variation {fpr : Lambda} {a m : ℕ} (hf : Prime fpr) (EL : EndData p a)
    (EY : EndData p a ⊕ TermData fpr p a) {W : LambdaField⟦X⟧}
    {Lc' : Matrix (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate EL.A)).2 + 1)) LambdaField}
    (hLc' : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate EL.A)).2) EL.c') Lc'
      (Finset.univ.image (Prof.properCol (cellProfile (rotate EL.A)).2))
      (Finset.univ.image (Prof.properRow (cellProfile (rotate EL.A)).2)))
    (hspan : Prof.span (cellProfile (EL.ω.compose EL.R)).2 ≤ m)
    (hD : ∀ x : Fin (EL.ω.width + 1) → Lambda, rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∃ D : DerOn LambdaField, Direction fpr m (a * p) (lamVec x) D
        (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p (lamVec x)))
    (hY : ∀ x : Fin (EL.ω.width + 1) → Lambda, rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField,
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p (lamVec x)) →
        (childOf hf EY).Dir D
          (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p (lamVec x))) :
    ∀ x : Fin (EL.ω.width + 1) → Lambda, rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m (a * p) (lamVec x) D f ∧ EL.Dir D f ∧
          (childOf hf EY).Dir D f ∧ (EL.turn hLc').Dir D f := by
  intro x hx
  obtain ⟨D, hdir⟩ := hD x hx
  have hvar := hdir.2.2.1
  exact ⟨D, _, hdir, endDir_fcirc EL (lamVec x) hx (isVariation_mono hvar hspan),
    hY x hx D hvar,
    EndData.Dir_turn EL hLc' (endDir_fcirc EL (lamVec x) hx (isVariation_mono hvar hspan))⟩

/-- **The board has the ends of the strip.**  The selection of the board `(CH, IH)` of span `m` in
the first window `[0, w]` and in the last window `[m - w, m]` is that of the proper board of the
composite `ω ∘ A` (the lists of `eq:cap-table` at the blocks `0` and `span A`). -/
def LowEnds {m : ℕ} (CH IH : Finset (Fin (m + 1))) (ω : MarkedInner) (p : ℕ) (A : Diagram) :
    Prop :=
  (∀ c < ω.width + 1, c ∈ posSet CH ↔
      c ∈ posSet (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2))) ∧
    (∀ c < ω.width + 1, c ∈ posSet IH ↔
      c ∈ posSet (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2))) ∧
    ∃ (h₁ : (m - ω.width) + (ω.width + 1) ≤ m + 1)
      (h₂ : span A * p + (ω.width + 1) ≤ Prof.span (cellProfile (ω.compose A)).2 + 1),
      winSel (m - ω.width) ω.width h₁ CH =
        winSel (span A * p) ω.width h₂
          (Finset.univ.image (Prof.properCol (cellProfile (ω.compose A)).2)) ∧
      winSel (m - ω.width) ω.width h₁ IH =
        winSel (span A * p) ω.width h₂
          (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2))

/-- `W_low_eq` for a board with the ends of the strip. -/
theorem W_low_eq_of_lowEnds {m : ℕ} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH : Finset (Fin (m + 1))} (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0H : (0 : Fin (m + 1)) ∉ CH) (lH : Fin.last m ∉ IH) (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A)
    (hw : ω.width ≤ m) (hl : LowEnds CH IH ω p A) :
    ∀ n ≤ ω.width, coeff n (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) =
      coeff n (jtSeries * gammaPair (ω.compose A)) := by
  obtain ⟨c1, c2, h₁, h₂, tC, tI⟩ := hl
  exact W_low_eq hLH h0H lH hω hp hf hA hw c1 c2 h₁ h₂ tC tI

end SkewRestorationClock.Strip
