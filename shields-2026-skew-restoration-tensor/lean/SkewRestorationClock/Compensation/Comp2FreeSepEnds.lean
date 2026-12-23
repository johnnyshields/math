/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2FreeSepEnds.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2BorderAt
import SkewRestorationClock.Strip.WordsPrivP3Src
import SkewRestorationClock.Windows.BordersWinIdent
import SkewRestorationClock.Windows.BordersWinSrc

/-!
# `eq:normal-border` with the two source ends as strip signals

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, proof): "The two source ends give \(-(A'+B')v\) on this shifted head", with
«Calibration on the pitch grid» (`eq:normal-border`): "The two source ends may belong to an
internal link."

For a source whose profile is a translate of the composite `ω ∘ D` and whose occurrences of the
prime are translates of composites `ω ∘ D_k` (`hocc`), the ends of the matched border are strip
signals: `unitU_cells_fwd`, `unitU_cells_turn` identify the forward and turned inputs of a profile
with `diagU B` and `diagU (ω* ∘ rot D)`.

`border_small_ends`: the congruence `U_H U_{Y*} ≡ U_L U_R` of `Grid.border_small`, through degree
`m < min (s, a_1)`, with `U_L = diagU (ω ∘ D_L)` and `U_R = diagU (ω* ∘ rot D_R)`; the left outer
`D_L` is `D` (the parent) when the matched border is `0` and the outer of the occurrence `i - 1`
otherwise, the right outer `D_R` is the outer of the occurrence `i` when `i < r` and `D` when
`i = r`.
In general `D_L ≠ D_R`: the two ends are the forward end of one component and the turned end of the
next, not an end and its half-turn.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Grid PowerSeries MvPolynomial

/-- **The forward input of a profile that is a translate of `B` is `diagU B`.** -/
theorem unitU_cells_fwd {n : ℕ} {P : Profile n} {B : Diagram} (hB : IsConnectedSkew B)
    {v : ℤ × ℤ} (h : P.cells = translate v B) :
    unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries = diagU B := by
  have h1 : cellProfile B = ⟨n, P⟩ := by
    rw [← cellProfile_translate hB v, ← h]
    exact cellProfile_of_eq_translate (v := 0) (by ext x; simp [mem_translate])
  exact (Windows.diagU_of_cellProfile h1).symm

/-- **The turned input of a profile that is a translate of `ω ∘ D` is `diagU (ω* ∘ rot D)`.** -/
theorem unitU_cells_turn {n : ℕ} {P : Profile n} {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegal) (hD : IsConnectedSkew D) {v : ℤ × ℤ}
    (h : P.cells = translate v (ω.compose D)) :
    unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries =
      diagU (ω.rotate.compose (rotate D)) := by
  have hB := hω.isConnectedSkew_compose hD
  have h1 : cellProfile (ω.compose D) = ⟨n, P⟩ := by
    rw [← cellProfile_translate hB v, ← h]
    exact cellProfile_of_eq_translate (v := 0) (by ext x; simp [mem_translate])
  rw [Strip.diagU_rotate_compose_gen hω hD]
  exact (Windows.turnedU_of_cellProfile h1).symm


/-- **`Grid.border_small` with the two source ends as strip signals.**  `hpar`: the source
profile is a translate of `ω ∘ D`; `hocc₁`: every occurrence of the source is a translate of some
`ω ∘ D_k`; `hocc₂`: the first occurrence of the mate is a translate of `ω_K ∘ A_K` (so its turned
input is `diagU (ω_K* ∘ rot A_K)`). -/
theorem border_small_ends {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda} {s : ℕ}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hε₁ : ∀ k, k < O₁.r → ∃ ε : ℤˣ, occMinor O₁.mate.Qr O₁.mate.Qc O₁.mate.a O₁.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    (hε₂ : ∀ k, k < O₂.r → ∃ ε : ℤˣ, occMinor O₂.mate.Qr O₂.mate.Qc O₂.mate.a O₂.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    {m : ℕ} (hms : m ≤ s) (hma : m < O₂.a 1)
    {ω : MarkedInner} {D : Diagram} (hω : ω.IsLegal) (hD : IsConnectedSkew D) {v : ℤ × ℤ}
    (hpar : P₁.cells = translate v (ω.compose D))
    (hocc₁ : ∀ (k : ℕ) (hk : k < O₁.r), ∃ (Dk : Diagram) (u : ℤ × ℤ), IsConnectedSkew Dk ∧
      (compProfile (O₁.flags.comp k hk)).cells = translate u (ω.compose Dk))
    {ωK : MarkedInner} {AK : Diagram} (hωK : ωK.IsLegal) (hAK : IsConnectedSkew AK) {u₀ : ℤ × ℤ}
    (hocc₂ : (compProfile (O₂.flags.comp 0 O₂.r_pos)).cells = translate u₀ (ωK.compose AK)) :
    ∃ (i : ℕ) (DL DR : Diagram), i ≤ O₁.r ∧ IsConnectedSkew DL ∧ IsConnectedSkew DR ∧
      (i = 0 ∧ DL = D ∨ ∃ (k : ℕ) (hk : k < O₁.r), i = k + 1 ∧ ∃ u : ℤ × ℤ,
        (compProfile (O₁.flags.comp k hk)).cells = translate u (ω.compose DL)) ∧
      (i = O₁.r ∧ DR = D ∨ ∃ (k : ℕ) (hk : k < O₁.r), i = k ∧ ∃ u : ℤ × ℤ,
        (compProfile (O₁.flags.comp k hk)).cells = translate u (ω.compose DR)) ∧
      SmallSeries f m
        (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
            diagU (ωK.rotate.compose (rotate AK)) -
          diagU (ω.compose DL) * diagU (ω.rotate.compose (rotate DR))) := by
  obtain ⟨i, UL, UR, UY, hi, hUL, hUR, ⟨LY, CY, IY, hY, hUY⟩, hsm⟩ :=
    border_small_at hf hfs hs hd O₁ O₂ hM hMne hP hε₁ hε₂ hms hma
  have hUY' : UY = diagU (ωK.rotate.compose (rotate AK)) := by
    rw [hUY]
    obtain ⟨-, h2⟩ := Windows.childBoard_unitU O₂ O₂.r_pos hY
    rw [h2, Domino.unitU_rotate]
    exact unitU_cells_turn hωK hAK hocc₂
  -- the left end
  have hL : ∃ DL : Diagram, IsConnectedSkew DL ∧ UL = diagU (ω.compose DL) ∧
      (i = 0 ∧ DL = D ∨ ∃ (k : ℕ) (hk : k < O₁.r), i = k + 1 ∧ ∃ u : ℤ × ℤ,
        (compProfile (O₁.flags.comp k hk)).cells = translate u (ω.compose DL)) := by
    rcases hUL with ⟨hi0, hU⟩ | ⟨hi0, LY', CY', IY', hY', hU⟩
    · exact ⟨D, hD, by rw [hU]; exact unitU_cells_fwd (hω.isConnectedSkew_compose hD) hpar,
        Or.inl ⟨hi0, rfl⟩⟩
    · have hk : i - 1 < O₁.r := by omega
      obtain ⟨Dk, u, hDk, hcell⟩ := hocc₁ (i - 1) hk
      refine ⟨Dk, hDk, ?_, Or.inr ⟨i - 1, hk, by omega, u, hcell⟩⟩
      rw [hU]
      obtain ⟨h1, -⟩ := Windows.childBoard_unitU O₁ hk hY'
      rw [h1]
      exact unitU_cells_fwd (hω.isConnectedSkew_compose hDk) hcell
  have hR : ∃ DR : Diagram, IsConnectedSkew DR ∧ UR = diagU (ω.rotate.compose (rotate DR)) ∧
      (i = O₁.r ∧ DR = D ∨ ∃ (k : ℕ) (hk : k < O₁.r), i = k ∧ ∃ u : ℤ × ℤ,
        (compProfile (O₁.flags.comp k hk)).cells = translate u (ω.compose DR)) := by
    rcases hUR with ⟨hlt, LY', CY', IY', hY', hU⟩ | ⟨hir, hU⟩
    · obtain ⟨Dk, u, hDk, hcell⟩ := hocc₁ i hlt
      refine ⟨Dk, hDk, ?_, Or.inr ⟨i, hlt, rfl, u, hcell⟩⟩
      rw [hU]
      obtain ⟨-, h2⟩ := Windows.childBoard_unitU O₁ hlt hY'
      rw [h2, Domino.unitU_rotate]
      exact unitU_cells_turn hω hDk hcell
    · exact ⟨D, hD, by rw [hU]; exact unitU_cells_turn hω hD hpar, Or.inl ⟨hir, rfl⟩⟩
  obtain ⟨DL, hDL, hULe, hLc⟩ := hL
  obtain ⟨DR, hDR, hURe, hRc⟩ := hR
  refine ⟨i, DL, DR, hi, hDL, hDR, hLc, hRc, ?_⟩
  rw [← hUY', ← hULe, ← hURe]
  exact hsm

end SkewRestorationClock.Compensation
