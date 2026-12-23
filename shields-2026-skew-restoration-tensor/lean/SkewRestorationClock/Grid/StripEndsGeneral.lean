/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/StripEndsGeneral.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Windows.BordersWinStripEndsComposite
import SkewRestorationClock.Windows.BordersWinSrc
import SkewRestorationClock.Windows.BordersWinStripEndsN
import SkewRestorationClock.Strip.WordsStripBelow

/-!
# The strip shape of the ends of a composite source below `n`, from `lem:strip`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "The two source ends give `Γ_E` times a grid unit ... by `lem:strip`."

`Windows.Setting.stripEnds_of_composite` proves the strip shape of the source ends below `p` with
trivial coarse inputs.  `stripEndsBelow_of_composite` proves it below `n ≤ m p`, where `m` is the
span of the outer of each end, by `Strip.lem_strip`: the parent end and every end of a component of
an occurrence is `U_{ω ∘ D}` (forward) or its turned form, for a connected outer `D`.
`childTurned_of_composite` is the same for the turned input of a child board of the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Windows PowerSeries

variable {ω : MarkedInner} {p : ℕ}

/-- The forward end of a profile that is a composite is `U_{ω ∘ A}`. -/
theorem forwardEnd_eq {n : ℕ} {Q : Profile n} {A : Diagram} {v : ℤ × ℤ}
    (hcells : Q.cells = translate v (ω.compose A)) :
    unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries = diagU (ω.compose A) := by
  have hcp : cellProfile (ω.compose A) = ⟨n, Q⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm hcells)
  unfold diagU
  rw [hcp]

/-- The turned end of a profile that is a composite is the turned input of `ω ∘ A`. -/
theorem turnedEnd_eq {n : ℕ} {Q : Profile n} {A : Diagram} {v : ℤ × ℤ}
    (hcells : Q.cells = translate v (ω.compose A)) :
    unitU (Prof.span Q) (antiT (Prof.properPaddedInverse Q)) jtSeries =
      unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries := by
  have hcp : cellProfile (ω.compose A) = ⟨n, Q⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm hcells)
  rw [turnedU_of_cellProfile hcp]

theorem stripEndsBelow_of_composite {n₁ n₂ : ℕ} {w s : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (S : Setting p w s f P₁ P₂) (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) {A R : Diagram} {v : ℤ × ℤ} {n N MA : ℕ} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspA : span A = MA) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hMA : MA < N) (hnA : n ≤ MA * p)
    (hcells : P₁.cells = translate v (ω.compose A))
    (hocc : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ) (MD : ℕ), IsConnectedSkew D ∧
      span D = MD ∧ MD < N ∧ n ≤ MD * p ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (ω.compose D)) :
    S.StripEndsBelow n (ω.compose R) := by
  refine ⟨hω.isConnectedSkew_compose hR, fun UL UR hUL hUR => ?_⟩
  have hfwd : ∀ (D : Diagram) (MD : ℕ), IsConnectedSkew D → span D = MD → MD < N → n ≤ MD * p →
      ∃ l : LambdaField⟦X⟧, coeff 0 l = 1 ∧ ∀ k, k < n →
        coeff k (diagU (ω.compose D)) = coeff k (diagU (ω.compose R) * gridExpand p l) := by
    intro D MD hD hsD hMD hnD
    obtain ⟨l, l', -, hl, hl', sF, sF', -⟩ := lem_strip hω hp hf hD hR hsD hspR hMD hRrow
    exact ⟨l, hl, fun k hk => sF k (by omega)⟩
  have htur : ∀ (D : Diagram) (MD : ℕ), IsConnectedSkew D → span D = MD → MD < N → n ≤ MD * p →
      ∃ l : LambdaField⟦X⟧, coeff 0 l = 1 ∧ ∀ k, k < n →
        coeff k (unitU (Prof.span (cellProfile (ω.compose D)).2) (antiT (bdL (ω.compose D)))
          jtSeries) = coeff k (unitU (Prof.span (cellProfile (ω.compose R)).2)
            (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l) := by
    intro D MD hD hsD hMD hnD
    obtain ⟨l, l', -, hl, hl', sF, sF', -⟩ := lem_strip hω hp hf hD hR hsD hspR hMD hRrow
    exact ⟨l', hl', fun k hk => sF' k (by omega)⟩
  have hL : ∃ lL : LambdaField⟦X⟧, coeff 0 lL = 1 ∧
      ∀ k, k < n → coeff k UL = coeff k (diagU (ω.compose R) * gridExpand p lL) := by
    rcases hUL with rfl | ⟨j, hj, LY, CY, IY, hY, rfl⟩
    · rw [forwardEnd_eq hcells]
      exact hfwd A MA hA hspA hMA hnA
    · obtain ⟨D, u, MD, hD, hsD, hMD, hnD, hu⟩ := hocc j hj
      rw [(childBoard_unitU S.O₁ hj hY).1, forwardEnd_eq hu]
      exact hfwd D MD hD hsD hMD hnD
  have hRr : ∃ lR : LambdaField⟦X⟧, coeff 0 lR = 1 ∧ ∀ k, k < n → coeff k UR =
      coeff k (unitU (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R)))
        jtSeries * gridExpand p lR) := by
    rcases hUR with rfl | ⟨j, hj, LY, CY, IY, hY, rfl⟩
    · rw [turnedEnd_eq hcells]
      exact htur A MA hA hspA hMA hnA
    · obtain ⟨D, u, MD, hD, hsD, hMD, hnD, hu⟩ := hocc j hj
      rw [(childBoard_unitU S.O₁ hj hY).2, Domino.unitU_rotate (compProfile (S.O₁.flags.comp j hj)),
        turnedEnd_eq hu]
      exact htur D MD hD hsD hMD hnD
  obtain ⟨lL, hlL, hL⟩ := hL
  obtain ⟨lR, hlR, hR'⟩ := hRr
  exact ⟨lL, lR, hlL, hlR, hL, hR'⟩

/-- **The turned input of a child of the mate has the strip shape below `n`** (the hypothesis
`hchild` of `borderData_of_strips`), for a child component that is a composite `ω ∘ D`. -/
theorem childTurned_of_composite {n₁ n₂ : ℕ} {w s : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (S : Setting p w s f P₁ P₂) (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) {D R : Diagram} {u : ℤ × ℤ} {k n N MD : ℕ} (hk : k < S.O₂.r)
    (hD : IsConnectedSkew D) (hR : IsConnectedSkew R) (hspD : span D = MD) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hMD : MD < N) (hnD : n ≤ MD * p)
    (hu : (compProfile (S.O₂.flags.comp k hk)).cells = translate u (ω.compose D)) :
    ∃ l' : LambdaField⟦X⟧, coeff 0 l' = 1 ∧
      ∀ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard S.O₂.mate k LY CY IY → ∀ j, j < n →
          coeff j (unitU s (antiT LY) jtSeries) =
            coeff j (unitU (Prof.span (cellProfile (ω.compose R)).2)
              (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l') := by
  obtain ⟨l, l', -, hl, hl', sF, sF', -⟩ := lem_strip hω hp hf hD hR hspD hspR hMD hRrow
  refine ⟨l', hl', fun LY CY IY hY j hj => ?_⟩
  rw [(childBoard_unitU S.O₂ hk hY).2, Domino.unitU_rotate (compProfile (S.O₂.flags.comp k hk)),
    turnedEnd_eq hu]
  exact sF' j (by omega)

end SkewRestorationClock.Grid
