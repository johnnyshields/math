-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionRowMix.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionRowMix.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionRowMix.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionChannelBudget
import SkewRibbonRecognition.Completion.SourceReductionJet

/-!
# A jet-weighted combination of port rows against the selector column

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): in the native-right channel the cleared port rows `ℓ̃_x` meet the
coarse coefficients `c_x`, and `c_x ℓ̃_x` has the same weight `β` for every port `x`.  The
combination `Σ_x c_x ℓ̃_x` is then again a row of weight `β` (`RowVec.mix`), and the mask budget
of the native-right channel holds for the whole combination (`mask_budget_mix_selCol`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section rowMix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {r v : ℤ} {M : ℕ} {tg : ℕ+} {lam c0 : ℤ} {N : Matrix ι ι Lambda} {P : Matrix κ ι Lambda}
  {Q0 : Matrix ι κ Lambda} {Kr : Matrix (ι ⊕ κ) (ι ⊕ κ) Lambda} {ρ : ι → ℤ} {πr πc : κ → ℤ}

/-- **A combination of rows with jet coefficients of complementary weights is a row.** -/
theorem RowVec.mix (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc) {cw : κ → Lambda}
    {wt : κ → ℤ} {β δ : ℤ} (hδ : lam + 1 ≤ δ) (hcw : ∀ x, Jet (pivW r v) (dh tg) (wt x) δ (cw x))
    {rvx : κ → ι ⊕ κ → Lambda} {βx : κ → ℤ} (hwt : ∀ x, wt x + βx x = β)
    (hrv : ∀ x, RowVec G (rvx x) (βx x)) :
    RowVec G (fun a => ∑ x, cw x * rvx x a) β := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine ZDeg.sum _ _ fun x _ => ?_
    have := (hcw x).1.mul ((hrv x).bound a)
    exact this.mono (by have := hwt x; omega)
  · simp only [map_sum]
    refine ZDeg.sum _ _ fun x _ => ?_
    have key : dh tg (cw x * rvx x a) = cw x * dh tg (rvx x a) + dh tg (cw x) * rvx x a := by
      rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring
    rw [key]
    refine ZDeg.add ?_ ?_
    · have := (hcw x).1.mul ((hrv x).dstrict a)
      exact this.mono (by have := hwt x; omega)
    · have := (hcw x).2.mul ((hrv x).bound a)
      exact this.mono (by have := hwt x; omega)

variable [CharZero (FractionRing Lambda)]

/-- **Native-right channel with jet coefficients on the port rows.** -/
theorem mask_budget_mix_selCol
    (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc) (L0 : ℤ) (hlam : lam = 2 * L0)
    (Cd : Lambda) (e : ℕ)
    (hadj : ∀ c i : ι, ∃ E : Lambda, ρ c % 2 = 0 → ρ i % 2 = 0 →
      ztop (pivW r v) (ρ c - ρ i) ((Matrix.adjugate N) c i) = Cd ^ e * E)
    (hdet : ∃ E : Lambda, ztop (pivW r v) 0 N.det = Cd ^ e * E)
    {cw : κ → Lambda} {wt : κ → ℤ} {β δ : ℤ} (hδ : lam + 1 ≤ δ)
    (hcw : ∀ x, Jet (pivW r v) (dh tg) (wt x) δ (cw x)) (hwt : ∀ x, wt x + πr x = β)
    {q : ι} (hq : ρ q % 2 = 0)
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
    (Kq : ℕ) (hKq : ((2 * Kq : ℕ) : ℤ) = c0 + β - ρ q - lam) :
    ∃ W : MvPolynomial (Fin M) (FractionRing Lambda),
      ztop (wPiv (M := M)) ((2 * Kq : ℕ) : ℤ)
          (dD tg (substΨ (fun j : Fin M => pivIdx r v j) qq
            (∑ x, cw x * ∑ a, ∑ b, ellNum N P N.det x a * Kr a b * selectorCol N q b))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (Cd ^ (e + e))) * W ∧
      GoodAt O A (algebraMap Lambda (FractionRing Lambda) Cd) Kq
        (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1) W) := by
  have hrow := RowVec.mix G hδ hcw hwt (rvx := fun x => ellNum N P N.det x)
    (βx := πr) (fun x => rowVec_ellNum G x)
  have hS : (∑ x, cw x * ∑ a, ∑ b, ellNum N P N.det x a * Kr a b * selectorCol N q b) =
      ∑ a, ∑ b, (∑ x, cw x * ellNum N P N.det x a) * Kr a b * selectorCol N q b := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hS]
  refine mask_budget_bilinear hr hv0 hv G L0 hlam hrow (selectorCol_colVec G hq) Cd e e
    (fun a => ?_) (fun b => selectorCol_top_div G Cd e hadj hq b) hCd hQ hsp qq hqw hqt hnpiv hZ Kq
    hKq
  have hz : ∀ x, ZDeg (pivW r v) (β - Sum.elim ρ πr a) (cw x * ellNum N P N.det x a) := fun x => by
    have := (hcw x).1.mul ((rowVec_ellNum G x).bound a)
    exact this.mono (by have := hwt x; omega)
  have hpx : ∀ x, ztop (pivW r v) (β - Sum.elim ρ πr a) (cw x * ellNum N P N.det x a) =
      ztop (pivW r v) (wt x) (cw x) *
        ztop (pivW r v) (πr x - Sum.elim ρ πr a) (ellNum N P N.det x a) := fun x => by
    have := ztop_mul (hcw x).1 ((rowVec_ellNum G x).bound a)
    have e' : wt x + (πr x - Sum.elim ρ πr a) = β - Sum.elim ρ πr a := by
      have := hwt x; omega
    rwa [e'] at this
  choose E hE using fun x => ellNum_top_div G Cd e hadj hdet x a
  refine ⟨∑ x, ztop (pivW r v) (wt x) (cw x) * E x, ?_⟩
  rw [ztop_sum]
  simp only [hpx, hE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

end rowMix

end SkewRibbonRecognition
