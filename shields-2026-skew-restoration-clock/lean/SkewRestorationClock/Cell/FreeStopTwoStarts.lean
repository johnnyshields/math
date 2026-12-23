/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.TwoStartFinal
import SkewRestorationClock.Cell.AdmissionCases

/-!
# `StartVariation` for the zero derivation: `TwoStartsCase` is the conclusion of `lem:two-starts`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:two-starts`).

The structure `StartVariation E u` asks for a derivation `D` of the field with the fixedness
conditions and the three vector identities; `D` is not tied to the heat series.  For `D = 0` the
fixedness conditions and `const` are trivial, and the remaining fields (`dot_b`, `sum_AQ`) are
linear conditions on `b_±` that are solvable exactly when `π Δ_+|_{R_0} = 0`.

* `startVariation_zero`: if `π Δ_+ x ∈ 𝕂 e` for every `x ∈ R_0`, there is a `StartVariation E u` for
  every driver `u ∈ R_0` (with `D = 0`, `χ = 1`, `ℓ = 0`).
* `twoStartsCase_iff`: `TwoStartsCase E` holds iff `π Δ_+|_{R_0} = 0`; the forward direction is
  `lem_two_starts`.
* `tsE_twoStartsCase`: `TwoStartsCase tsE` at the pair `tsA`.

So `TwoStartsCase E` is not false at `tsA`; as a hypothesis it equals the conclusion of the lemma it
feeds, so the two-start input of `admission_of_start_cases` is no independent input.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

section General

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}

theorem bilG_e0 (a : Fin (w + 1) → K) : bilG W a (e0 w) = rhoRow w W ⬝ᵥ a := by
  unfold bilG
  rw [Operators.gram_mulVec_e0, dotProduct_comm]

/-- The paired sum `Δ_+ + Δ_-` is antisymmetric for the form of `W`. -/
theorem bilG_paired_antisymm (hW : constantCoeff W ≠ 0) (E : EndHeads K w W)
    (a b : Fin (w + 1) → K) :
    bilG W a ((E.Δ 1 + E.Δ (-1)) *ᵥ b) = - bilG W b ((E.Δ 1 + E.Δ (-1)) *ᵥ a) := by
  have h := E.adj_Δ hW
  have hm : E.Δ (-1) = - adj (Operators.gram w W) (E.Δ 1) := by rw [h, neg_neg]
  rw [hm]
  simp only [Matrix.add_mulVec, Matrix.neg_mulVec, bilG_add_right, bilG_sub_right]
  have h1 : ∀ x y, bilG W x (adj (Operators.gram w W) (E.Δ 1) *ᵥ y) = bilG W y (E.Δ 1 *ᵥ x) := by
    intro x y
    rw [bilG_comm, bilG_adj hW]
  have e1 : bilG W a (-(adj (Operators.gram w W) (E.Δ 1) *ᵥ b)) =
      - bilG W a (adj (Operators.gram w W) (E.Δ 1) *ᵥ b) := by
    unfold bilG; rw [Matrix.mulVec_neg, dotProduct_neg]
  have e2 : bilG W b (-(adj (Operators.gram w W) (E.Δ 1) *ᵥ a)) =
      - bilG W b (adj (Operators.gram w W) (E.Δ 1) *ᵥ a) := by
    unfold bilG; rw [Matrix.mulVec_neg, dotProduct_neg]
  rw [e1, e2, h1 a b, h1 b a]
  ring

/-- **`StartVariation` for the zero derivation.** -/
theorem startVariation_zero (hW : constantCoeff W ≠ 0) (E : EndHeads K w W)
    (hconc : ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (E.Δ 1 *ᵥ x)) {u : Fin (w + 1) → K}
    (hu : rhoRow w W ⬝ᵥ u = 0) : Nonempty (StartVariation E u) := by
  classical
  set S : Matrix (Fin (w + 1)) (Fin (w + 1)) K := E.Δ 1 + E.Δ (-1) with hS
  have hSx : ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (S *ᵥ x) := fun x hx => E.paired x hx
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  -- a vector with `ρ = 1`
  set x0 : Fin (w + 1) → K := (constantCoeff W)⁻¹ • mono w w with hx0
  have hρx0 : rhoRow w W ⬝ᵥ x0 = 1 := by
    rw [hx0, dotProduct_smul, rhoRow_mono_top, smul_eq_mul, inv_mul_cancel₀ hW]
  set s' : Fin (w + 1) → K := S *ᵥ x0 with hs'
  have key : ∀ x, InKe w (S *ᵥ x - (rhoRow w W ⬝ᵥ x) • s') := by
    intro x
    have hr : rhoRow w W ⬝ᵥ (x - (rhoRow w W ⬝ᵥ x) • x0) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, hρx0, smul_eq_mul, mul_one, sub_self]
    obtain ⟨c, hc⟩ := hSx _ hr
    refine ⟨c, ?_⟩
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul] at hc
    exact hc
  -- the constants
  obtain ⟨cp, hcp⟩ := hconc u hu
  obtain ⟨cs, hcs⟩ := hSx u hu
  have hΔm : E.Δ (-1) *ᵥ u = (cs - cp) • e0 w := by
    have : E.Δ (-1) *ᵥ u = S *ᵥ u - E.Δ 1 *ᵥ u := by
      rw [hS, Matrix.add_mulVec]; abel
    rw [this, hcs, hcp, sub_smul]
  have hbil : bilG W u s' = - cs := by
    have h1 := bilG_paired_antisymm hW E u x0
    rw [← hS] at h1
    rw [hs', h1, hcs, bilG_smul_right, bilG_e0, hρx0]
    ring
  -- the vectors `b_±`
  have hexists : u ≠ 0 → ∀ t : K, ∃ b : Fin (w + 1) → K, bilG W u b = t := by
    intro hu0 t
    have hG := isUnit_det_gram (w := w) hW
    have hGu : Operators.gram w W *ᵥ u ≠ 0 := by
      intro h
      apply hu0
      have := congrArg (fun v => (Operators.gram w W)⁻¹ *ᵥ v) h
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    obtain ⟨k, hk⟩ : ∃ k, (Operators.gram w W *ᵥ u) k ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hGu (funext hcon)
    refine ⟨(t / (Operators.gram w W *ᵥ u) k) • Pi.single k 1, ?_⟩
    unfold bilG
    rw [Matrix.mulVec_smul, dotProduct_smul]
    have : u ⬝ᵥ (Operators.gram w W *ᵥ (Pi.single k (1 : K))) = (Operators.gram w W *ᵥ u) k := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, gram_symm W, dotProduct_single_one]
    rw [this, smul_eq_mul, div_mul_cancel₀ _ hk]
  obtain ⟨bp, bm, hsum, hbm, hbp⟩ : ∃ bp bm : Fin (w + 1) → K, bp + bm = s' ∧
      bilG W u bm = -cp ∧ bilG W u bp = -(cs - cp) := by
    by_cases hu0 : u = 0
    · have hcp0 : cp = 0 := by
        have := congrFun hcp 0
        simp [hu0, e0] at this
        exact this.symm
      have hcs0 : cs = 0 := by
        have := congrFun hcs 0
        simp [hu0, e0] at this
        exact this.symm
      refine ⟨s', 0, by simp, ?_, ?_⟩
      · simp [bilG, hu0, hcp0]
      · simp [bilG, hu0, hcp0, hcs0]
    · obtain ⟨bp, hbp⟩ := hexists hu0 (-(cs - cp))
      refine ⟨bp, s' - bp, by abel, ?_, hbp⟩
      rw [bilG_sub_right, hbil, hbp]; ring
  have hr : ∀ b' : Fin (w + 1) → K, rowOf (Operators.gram w W) 0 b' ⬝ᵥ u = bilG W u b' := by
    intro b'
    unfold rowOf bilG
    rw [zero_add, dotProduct_comm]
  have hb1 : (fun σ : ℤˣ => if σ = 1 then bp else bm) 1 = bp := by simp
  have hb2 : (fun σ : ℤˣ => if σ = 1 then bp else bm) (-1) = bm := by simp [hne]
  have hdv : ∀ v : Fin (w + 1) → K, dv (0 : Derivation ℤ K K) v = 0 := fun v => by
    funext i; simp [dv]
  refine ⟨⟨0, 1, 0, (fun σ : ℤˣ => if σ = 1 then bp else bm), one_ne_zero, by simp,
    (fun i => by simp), (fun σ i j => by simp), (fun σ i j => by simp), (fun i => by simp),
    (fun i j => by simp), ?_, ?_, ?_⟩⟩
  · intro σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [hdv]
      simp only [readRow, neg_eq_iff_eq_neg, inv_one, one_smul]
      have h1m : ¬ ((1 : ℤˣ) = -1) := fun h => hne h.symm
      rw [if_neg h1m, hr, hbm, hcp, ← add_smul]
      simp
    · rw [hdv]
      simp only [readRow, inv_one, one_smul, neg_neg]
      rw [ite_true, hr, hbp, hΔm, ← add_smul]
      simp
  · intro x
    have : (E.Δ 1 *ᵥ x - (rhoRow w W ⬝ᵥ x) • (fun σ : ℤˣ => if σ = 1 then bp else bm) 1) +
        (E.Δ (-1) *ᵥ x - (rhoRow w W ⬝ᵥ x) • (fun σ : ℤˣ => if σ = 1 then bp else bm) (-1)) =
        S *ᵥ x - (rhoRow w W ⬝ᵥ x) • s' := by
      rw [hb1, hb2, ← hsum, hS, Matrix.add_mulVec, smul_add]
      abel
    rw [this]
    exact key x
  · intro x _
    rw [hdv]
    exact inKe_zero

end General

/-- **`TwoStartsCase E` from the conclusion of `lem:two-starts`.** -/
theorem twoStartsCase_of_conclusion {w : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W)
    (hconc : ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (E.Δ 1 *ᵥ x)) : TwoStartsCase E :=
  fun _ hu => startVariation_zero hW E hconc hu

/-- **`TwoStartsCase E` is the conclusion of `lem:two-starts`.** -/
theorem twoStartsCase_iff {w : ℕ} {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) :
    TwoStartsCase E ↔ ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (E.Δ 1 *ᵥ x) :=
  ⟨fun h => lem_two_starts hW E h, twoStartsCase_of_conclusion hW E⟩

end SkewRestorationClock.Cell

namespace SkewRestorationClock.Strip

open SkewRestorationClock.Cell

/-- **`TwoStartsCase` at the pair `tsA`**: it holds. -/
theorem tsE_twoStartsCase : TwoStartsCase tsE :=
  twoStartsCase_of_conclusion
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, tsW_coeffs.1]; exact one_ne_zero)
    tsE tsA_two_starts

end SkewRestorationClock.Strip
