-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionChannelBudget.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionChannelBudget.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionChannelBudget.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionSelectors
import SkewRibbonRecognition.Completion.SourceReductionKernelDiv

/-!
# The mask budget of the three native channels

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "All four channels and
the tail observation"): "Otherwise the same marked-path argument, with a local native selector in
place of one port, gives total depth `d` in each channel."  The native-right channel pairs a
cleared port row with the cleared selector column, the native-left channel pairs the cleared
selector row with a cleared port column, and the native/native channel pairs the two selectors.
Each pair is a `RowVec` and a `ColVec` of a `GradedKernel` whose leading forms are divisible by
`C^e` (`ellNum_top_div`, `uNum_top_div`, `selectorRow_top_div`, `selectorCol_top_div`), so
`mask_budget_bilinear` gives the budget with the factor `C^(e + e)`: `mask_budget_ell_selCol`,
`mask_budget_selRow_u`, `mask_budget_selRow_selCol`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section channelbudget

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {r v : ℤ} {M : ℕ} {tg : ℕ+} {lam c0 : ℤ} {N : Matrix ι ι Lambda} {P : Matrix κ ι Lambda}
  {Q0 : Matrix ι κ Lambda} {Kr : Matrix (ι ⊕ κ) (ι ⊕ κ) Lambda} {ρ : ι → ℤ} {πr πc : κ → ℤ}

/-- **Native-right channel:** a cleared port row against the cleared selector column. -/
theorem mask_budget_ell_selCol [CharZero (FractionRing Lambda)]
    (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc) (L0 : ℤ) (hlam : lam = 2 * L0)
    (Cd : Lambda) (e : ℕ)
    (hadj : ∀ c i : ι, ∃ E : Lambda, ρ c % 2 = 0 → ρ i % 2 = 0 →
      ztop (pivW r v) (ρ c - ρ i) ((Matrix.adjugate N) c i) = Cd ^ e * E)
    (hdet : ∃ E : Lambda, ztop (pivW r v) 0 N.det = Cd ^ e * E)
    (x : κ) {q : ι} (hq : ρ q % 2 = 0)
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
    (Kq : ℕ) (hKq : ((2 * Kq : ℕ) : ℤ) = c0 + πr x - ρ q - lam) :
    ∃ W : MvPolynomial (Fin M) (FractionRing Lambda),
      ztop (wPiv (M := M)) ((2 * Kq : ℕ) : ℤ)
          (dD tg (substΨ (fun j : Fin M => pivIdx r v j) qq
            (∑ a, ∑ b, ellNum N P N.det x a * Kr a b * selectorCol N q b))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (Cd ^ (e + e))) * W ∧
      GoodAt O A (algebraMap Lambda (FractionRing Lambda) Cd) Kq
        (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1) W) :=
  mask_budget_bilinear hr hv0 hv G L0 hlam (rowVec_ellNum G x) (selectorCol_colVec G hq) Cd e e
    (fun a => ellNum_top_div G Cd e hadj hdet x a) (fun b => selectorCol_top_div G Cd e hadj hq b)
    hCd hQ hsp qq hqw hqt hnpiv hZ Kq hKq

/-- **Native-left channel:** the cleared selector row against a cleared port column. -/
theorem mask_budget_selRow_u [CharZero (FractionRing Lambda)]
    (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc) (L0 : ℤ) (hlam : lam = 2 * L0)
    (Cd : Lambda) (e : ℕ)
    (hadj : ∀ c i : ι, ∃ E : Lambda, ρ c % 2 = 0 → ρ i % 2 = 0 →
      ztop (pivW r v) (ρ c - ρ i) ((Matrix.adjugate N) c i) = Cd ^ e * E)
    (hdet : ∃ E : Lambda, ztop (pivW r v) 0 N.det = Cd ^ e * E)
    {p : ι} (hp : ρ p % 2 = 0) (y : κ)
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
    (Kq : ℕ) (hKq : ((2 * Kq : ℕ) : ℤ) = c0 + ρ p - πc y - lam) :
    ∃ W : MvPolynomial (Fin M) (FractionRing Lambda),
      ztop (wPiv (M := M)) ((2 * Kq : ℕ) : ℤ)
          (dD tg (substΨ (fun j : Fin M => pivIdx r v j) qq
            (∑ a, ∑ b, selectorRow N p a * Kr a b * uNum N Q0 N.det y b))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (Cd ^ (e + e))) * W ∧
      GoodAt O A (algebraMap Lambda (FractionRing Lambda) Cd) Kq
        (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1) W) :=
  mask_budget_bilinear hr hv0 hv G L0 hlam (selectorRow_rowVec G hp) (colVec_uNum G y) Cd e e
    (fun a => selectorRow_top_div G Cd e hadj hp a) (fun b => uNum_top_div G Cd e hadj hdet y b)
    hCd hQ hsp qq hqw hqt hnpiv hZ Kq hKq

/-- **Native/native channel:** the cleared selector row against the cleared selector column. -/
theorem mask_budget_selRow_selCol [CharZero (FractionRing Lambda)]
    (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc) (L0 : ℤ) (hlam : lam = 2 * L0)
    (Cd : Lambda) (e : ℕ)
    (hadj : ∀ c i : ι, ∃ E : Lambda, ρ c % 2 = 0 → ρ i % 2 = 0 →
      ztop (pivW r v) (ρ c - ρ i) ((Matrix.adjugate N) c i) = Cd ^ e * E)
    {p q : ι} (hp : ρ p % 2 = 0) (hq : ρ q % 2 = 0)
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
    (Kq : ℕ) (hKq : ((2 * Kq : ℕ) : ℤ) = c0 + ρ p - ρ q - lam) :
    ∃ W : MvPolynomial (Fin M) (FractionRing Lambda),
      ztop (wPiv (M := M)) ((2 * Kq : ℕ) : ℤ)
          (dD tg (substΨ (fun j : Fin M => pivIdx r v j) qq
            (∑ a, ∑ b, selectorRow N p a * Kr a b * selectorCol N q b))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (Cd ^ (e + e))) * W ∧
      GoodAt O A (algebraMap Lambda (FractionRing Lambda) Cd) Kq
        (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1) W) :=
  mask_budget_bilinear hr hv0 hv G L0 hlam (selectorRow_rowVec G hp) (selectorCol_colVec G hq)
    Cd e e (fun a => selectorRow_top_div G Cd e hadj hp a)
    (fun b => selectorCol_top_div G Cd e hadj hq b) hCd hQ hsp qq hqw hqt hnpiv hZ Kq hKq

end channelbudget

end SkewRibbonRecognition
