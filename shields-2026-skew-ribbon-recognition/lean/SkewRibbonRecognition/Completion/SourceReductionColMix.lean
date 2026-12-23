/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionChannelBudget
import SkewRibbonRecognition.Completion.SourceReductionJet

/-!
# A jet-weighted combination of port columns against the selector row

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): in the native-left channel the cleared port columns `ũ_y` meet the
coarse coefficients `c_y`, and `c_y ũ_y` has the same weight for every port `y`.  The combination
`Σ_y c_y ũ_y` is then again a column (`ColVec.mix`), and the mask budget of the native-left channel
holds for the whole combination (`mask_budget_selRow_mix`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section colMix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {r v : ℤ} {M : ℕ} {tg : ℕ+} {lam c0 : ℤ} {N : Matrix ι ι Lambda} {P : Matrix κ ι Lambda}
  {Q0 : Matrix ι κ Lambda} {Kr : Matrix (ι ⊕ κ) (ι ⊕ κ) Lambda} {ρ : ι → ℤ} {πr πc : κ → ℤ}

/-- **A combination of columns with jet coefficients of complementary weights is a column.** -/
theorem ColVec.mix (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc) {cw : κ → Lambda}
    {wt : κ → ℤ} {β' δ : ℤ} (hδ : lam + 1 ≤ δ) (hcw : ∀ y, Jet (pivW r v) (dh tg) (wt y) δ (cw y))
    {cvy : κ → ι ⊕ κ → Lambda} {βy : κ → ℤ} (hwt : ∀ y, βy y - wt y = β')
    (hcv : ∀ y, ColVec G (cvy y) (βy y)) :
    ColVec G (fun b => ∑ y, cw y * cvy y b) β' := by
  refine ⟨fun b => ?_, fun b => ?_⟩
  · refine ZDeg.sum _ _ fun y _ => ?_
    have := (hcw y).1.mul ((hcv y).bound b)
    exact this.mono (by have := hwt y; omega)
  · simp only [map_sum]
    refine ZDeg.sum _ _ fun y _ => ?_
    have key : dh tg (cw y * cvy y b) = cw y * dh tg (cvy y b) + dh tg (cw y) * cvy y b := by
      rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring
    rw [key]
    refine ZDeg.add ?_ ?_
    · have := (hcw y).1.mul ((hcv y).dstrict b)
      exact this.mono (by have := hwt y; omega)
    · have := (hcw y).2.mul ((hcv y).bound b)
      exact this.mono (by have := hwt y; omega)

variable [CharZero (FractionRing Lambda)]

/-- **Native-left channel with jet coefficients on the port columns.** -/
theorem mask_budget_selRow_mix
    (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc) (L0 : ℤ) (hlam : lam = 2 * L0)
    (Cd : Lambda) (e : ℕ)
    (hadj : ∀ c i : ι, ∃ E : Lambda, ρ c % 2 = 0 → ρ i % 2 = 0 →
      ztop (pivW r v) (ρ c - ρ i) ((Matrix.adjugate N) c i) = Cd ^ e * E)
    (hdet : ∃ E : Lambda, ztop (pivW r v) 0 N.det = Cd ^ e * E)
    {cw : κ → Lambda} {wt : κ → ℤ} {β' δ : ℤ} (hδ : lam + 1 ≤ δ)
    (hcw : ∀ y, Jet (pivW r v) (dh tg) (wt y) δ (cw y)) (hwt : ∀ y, πc y - wt y = β')
    {p : ι} (hp : ρ p % 2 = 0)
    (hCd : ZDeg (pivW r v) 0 Cd)
    {O : Subring (FractionRing Lambda)} {A : FractionRing Lambda}
    (hQ : ∀ x : ℚ, (x : FractionRing Lambda) ∈ O)
    (hsp : ∀ n : ℕ+, pivW r v n = 0 →
      algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n) ∈ O)
    (qq : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ j : Fin M, WDeg (wPiv (M := M)) (wPiv j) (qq j))
    (hqt : ∀ j : Fin M, ZDeg (wPiv (M := M)) ((wPiv j : ℤ) - 2 * L0 - 2) (dD tg (qq j)))
    (hnpiv : ∀ j : Fin M, pivIdx r v j ≠ tg)
    (hZ : ∀ j : Fin M, GoodAt O A (algebraMap Lambda (FractionRing Lambda) Cd)
      ((j : ℕ) + 1) (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
        (ztop (wPiv (M := M)) (wPiv j) (qq j))))
    (Kq : ℕ) (hKq : ((2 * Kq : ℕ) : ℤ) = c0 + ρ p - β' - lam) :
    ∃ W : MvPolynomial (Fin M) (FractionRing Lambda),
      ztop (wPiv (M := M)) ((2 * Kq : ℕ) : ℤ)
          (dD tg (substΨ (fun j : Fin M => pivIdx r v j) qq
            (∑ y, cw y * ∑ a, ∑ b, selectorRow N p a * Kr a b * uNum N Q0 N.det y b))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (Cd ^ (e + e))) * W ∧
      GoodAt O A (algebraMap Lambda (FractionRing Lambda) Cd) Kq
        (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1) W) := by
  have hcol := ColVec.mix G hδ hcw hwt (cvy := fun y => uNum N Q0 N.det y)
    (βy := πc) (fun y => colVec_uNum G y)
  have hS : (∑ y, cw y * ∑ a, ∑ b, selectorRow N p a * Kr a b * uNum N Q0 N.det y b) =
      ∑ a, ∑ b, selectorRow N p a * Kr a b * (∑ y, cw y * uNum N Q0 N.det y b) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hS]
  refine mask_budget_bilinear hr hv0 hv G L0 hlam (selectorRow_rowVec G hp) hcol Cd e e
    (fun a => selectorRow_top_div G Cd e hadj hp a) (fun b => ?_) hCd hQ hsp qq hqw hqt hnpiv hZ Kq
    hKq
  have hpx : ∀ y, ztop (pivW r v) (Sum.elim ρ πc b - β') (cw y * uNum N Q0 N.det y b) =
      ztop (pivW r v) (wt y) (cw y) *
        ztop (pivW r v) (Sum.elim ρ πc b - πc y) (uNum N Q0 N.det y b) := fun y => by
    have := ztop_mul (hcw y).1 ((colVec_uNum G y).bound b)
    have e' : wt y + (Sum.elim ρ πc b - πc y) = Sum.elim ρ πc b - β' := by
      have := hwt y; omega
    rwa [e'] at this
  choose E hE using fun y => uNum_top_div G Cd e hadj hdet y b
  refine ⟨∑ y, ztop (pivW r v) (wt y) (cw y) * E y, ?_⟩
  rw [ztop_sum]
  simp only [hpx, hE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

end colMix

end SkewRibbonRecognition
