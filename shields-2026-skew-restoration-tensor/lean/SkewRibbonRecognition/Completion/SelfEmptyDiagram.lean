-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyDiagram.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyDiagram.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyDiagram.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyCorner

/-!
# The native chart of a connected diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer"
(`rt:self-empty-coordinates`): for a connected diagram `J` of span `r` with beta lists
`ξ = (r, I)`, `ζ = (C, 0)`, the native chart `H P = Q`, `P = 1 - ∑ g_{c,j} z^{c + jr}`
(`c ∈ C`), `Q = 1 + ∑ φ_j z^{jr} + ∑_{d ∈ D} q_{d,j} z^{d + jr}`, `D = (0, r) ∖ I`, exists to every
finite cutoff, and its coordinates are algebraically independent over `ℚ`.

* `diagram_chart`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

/-- The rows `I = ξ ∖ {r}` of a connected diagram, as natural numbers. -/
noncomputable def chartI (J : Diagram) : Finset ℕ :=
  Finset.univ.image fun a : Fin (cellProfile J).1 => ((cellProfile J).2.xi a.succ).toNat

/-- The columns `C = ζ ∖ {0}` of a connected diagram, as natural numbers. -/
noncomputable def chartC (J : Diagram) : Finset ℕ :=
  Finset.univ.image fun b : Fin (cellProfile J).1 => ((cellProfile J).2.zeta b.castSucc).toNat

/-- The residues `D = (0, r) ∖ I` carrying the free coordinates `q`. -/
noncomputable def chartD (J : Diagram) : Finset ℕ := Finset.Ioo 0 (span J) \ chartI J

theorem diagram_chart {J : Diagram} (hJ : IsConnectedSkew J) (L : ℕ) :
    ∃ (g : ℕ → ℕ → FractionRing Lambda) (φ : ℕ → FractionRing Lambda)
      (q : ℕ → ℕ → FractionRing Lambda),
      ChartRecurrence (span J) L (chartC J) (chartD J) (fun m => hΛK m) φ g q ∧
        AlgebraicIndependent ℚ (chartCoords L (chartC J) (chartD J) φ g q) := by
  classical
  set p := (cellProfile J).2 with hp
  have hspan : (span J : ℤ) = p.xi 0 := EndpointRec.span_eq hJ
  have hadm := EndpointRec.adm p
  have hz : p.zeta (Fin.last _) = 0 := p.zeta_last
  have hxi_pos : ∀ a : Fin (cellProfile J).1, 0 < p.xi a.succ := by
    intro a
    have h1 := hadm.lt a.succ
    have h2 : p.zeta (Fin.last _) ≤ p.zeta a.succ := hp ▸ p.zeta_strictAnti.antitone (Fin.le_last _)
    omega
  have hxi_lt : ∀ a : Fin (cellProfile J).1, p.xi a.succ < p.xi 0 := fun a =>
    p.xi_strictAnti (Fin.succ_pos a)
  have hze_pos : ∀ b : Fin (cellProfile J).1, 0 < p.zeta b.castSucc := by
    intro b
    have := p.zeta_strictAnti (Fin.castSucc_lt_last b)
    omega
  have hr : 0 < span J := by
    have := hadm.lt 0
    have h2 : p.zeta (Fin.last _) ≤ p.zeta 0 := hp ▸ p.zeta_strictAnti.antitone (Fin.zero_le _)
    omega
  have hρ : ∀ a : Fin (cellProfile J).1, (((p.xi a.succ).toNat : ℕ) : ℤ) = p.xi a.succ :=
    fun a => Int.toNat_of_nonneg (hxi_pos a).le
  have hκ : ∀ b : Fin (cellProfile J).1, (((p.zeta b.castSucc).toNat : ℕ) : ℤ) = p.zeta b.castSucc :=
    fun b => Int.toNat_of_nonneg (hze_pos b).le
  have hκinj : Function.Injective fun b : Fin (cellProfile J).1 => (p.zeta b.castSucc).toNat := by
    intro a b hab
    have := congrArg (fun n : ℕ => (n : ℤ)) hab
    simp only [hκ] at this
    exact Fin.castSucc_injective _ (p.zeta_strictAnti.injective this)
  have hρinj : Function.Injective fun a : Fin (cellProfile J).1 => (p.xi a.succ).toNat := by
    intro a b hab
    have := congrArg (fun n : ℕ => (n : ℤ)) hab
    simp only [hρ] at this
    exact Fin.succ_injective _ (p.xi_strictAnti.injective this)
  have hdet := low_det_ne_zero hJ
  have hsol : ∀ b : ℕ → FractionRing Lambda, ∃ x : ℕ → FractionRing Lambda,
      ∀ i ∈ chartI J, chartLow (chartC J) (fun m => hΛK m) x i = b i := by
    intro b
    refine chartLow_onto (fun m : ℕ => hΛK m) hΛK (fun n => rfl) (fun n hn => hΛK_neg hn)
      (fun a : Fin (cellProfile J).1 => (p.xi a.succ).toNat)
      (fun b : Fin (cellProfile J).1 => (p.zeta b.castSucc).toNat) hκinj ?_ b
    have hM : (Matrix.of fun a b : Fin (cellProfile J).1 =>
        hΛK ((((p.xi a.succ).toNat : ℕ) : ℤ) - (((p.zeta b.castSucc).toNat : ℕ) : ℤ))) =
        Matrix.of fun a b : Fin (cellProfile J).1 => hΛK (p.xi a.succ - p.zeta b.castSucc) := by
      ext a b; simp only [Matrix.of_apply, hρ, hκ]
    rw [hM]; exact hdet
  have hIr : ∀ i ∈ chartI J, i < span J := by
    intro i hi
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
    have := hxi_lt a
    show (p.xi a.succ).toNat < span J
    omega
  have hIpos : ∀ i ∈ chartI J, 0 < i := by
    intro i hi
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
    have := hxi_pos a
    show 0 < (p.xi a.succ).toNat
    omega
  have hcard : (chartC J).card + (chartD J).card + 1 = span J := by
    have h1 : (chartC J).card = (cellProfile J).1 := by
      rw [chartC, Finset.card_image_of_injective _ hκinj]; simp
    have h2 : (chartI J).card = (cellProfile J).1 := by
      rw [chartI, Finset.card_image_of_injective _ hρinj]; simp
    have h3 : chartI J ⊆ Finset.Ioo 0 (span J) := fun i hi =>
      Finset.mem_Ioo.mpr ⟨hIpos i hi, hIr i hi⟩
    rw [chartD, Finset.card_sdiff_of_subset h3, Nat.card_Ioo, h1, ← h2]
    have := Finset.card_le_card h3
    rw [Nat.card_Ioo] at this
    omega
  obtain ⟨g, φ, q, hrec⟩ := exists_chart (r := span J) hr (I := chartI J) (C := chartC J)
    (D := chartD J) (h := fun m => hΛK m) hIr
    (fun m hm hmr => by
      by_cases hmI : m ∈ chartI J
      · exact Or.inl hmI
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_Ioo.mpr ⟨hm, hmr⟩, hmI⟩)) 
    (Finset.disjoint_left.mpr fun i hi hD => (Finset.mem_sdiff.mp hD).2 hi) hsol L
  refine ⟨g, φ, q, hrec, lambdaChart_independent hr ?_ hcard hrec⟩
  intro c hc
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hc
  have := hze_pos b
  show 0 < (p.zeta b.castSucc).toNat
  omega

end SkewRibbonRecognition
