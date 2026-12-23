-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBilinear.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBilinear.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBilinear.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskBudget3

/-!
# The budget of a bilinear form against a row and a column of the inverse

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "All four channels and
the tail observation"): "Otherwise the same marked-path argument, with a local native selector in
place of one port, gives total depth `d` in each channel."  A cleared row `r` and a cleared column
`c` over the vertices of the bordered matrix, with weights `β - ρ' a` and `ρ' b - β'`, parities of
the vertices, and derivatives losing `λ + 1`, are `RowVec` and `ColVec` of a `GradedKernel`.  For
such a pair the part of weight `c₀ + β - β' - λ` of `∂_{t_*}(r K c)` is the sum of the products of
the leading forms (`ztop_dh_bilinear`), and when the leading forms are divisible by `C^{e₁}` and
`C^{e₂}` the budget of `rt:principal-mask-budget` holds with the factor `C^{e₁+e₂}`
(`mask_budget_bilinear`).  The cleared ports `ℓ̃_x`, `ũ_y` are the basic instances; the native
selectors of the other three channels are the others.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section bilinear

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {r v : ℤ} {tg : ℕ+} {lam c0 : ℤ} {N : Matrix ι ι Lambda} {P : Matrix κ ι Lambda}
  {Q0 : Matrix ι κ Lambda} {Kr : Matrix (ι ⊕ κ) (ι ⊕ κ) Lambda} {ρ : ι → ℤ} {πr πc : κ → ℤ}

/-- A cleared row over the vertices: weights `β - ρ' a`, even, derivative losing `λ + 1`. -/
structure RowVec (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc) (rv : ι ⊕ κ → Lambda)
    (β : ℤ) : Prop where
  bound : ∀ a, ZDeg (pivW r v) (β - Sum.elim ρ πr a) (rv a)
  dstrict : ∀ a, ZDeg (pivW r v) (β - Sum.elim ρ πr a - lam - 1) (dh tg (rv a))

/-- A cleared column over the vertices: weights `ρ' b - β'`, derivative losing `λ + 1`. -/
structure ColVec (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc) (cv : ι ⊕ κ → Lambda)
    (β : ℤ) : Prop where
  bound : ∀ b, ZDeg (pivW r v) (Sum.elim ρ πc b - β) (cv b)
  dstrict : ∀ b, ZDeg (pivW r v) (Sum.elim ρ πc b - β - lam - 1) (dh tg (cv b))

variable (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc)

include G in
/-- **Only the direct restoration of the tag survives, for a general row and column.** -/
theorem ztop_dh_bilinear {rv cv : ι ⊕ κ → Lambda} {β β' : ℤ} (hr : RowVec G rv β)
    (hc : ColVec G cv β') :
    ztop (pivW r v) (c0 + β - β' - lam) (dh tg (∑ a, ∑ b, rv a * Kr a b * cv b)) =
      ∑ a, ∑ b, ztop (pivW r v) (β - Sum.elim ρ πr a) (rv a) *
        ztop (pivW r v) (c0 + Sum.elim ρ πr a - Sum.elim ρ πc b - lam) (dh tg (Kr a b)) *
        ztop (pivW r v) (Sum.elim ρ πc b - β') (cv b) := by
  rw [map_sum, ztop_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, ztop_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hl := hr.bound a
  have hu := hc.bound b
  have hdl := hr.dstrict a
  have hdu := hc.dstrict b
  have key : dh tg (rv a * Kr a b * cv b) =
      rv a * Kr a b * dh tg (cv b) + rv a * dh tg (Kr a b) * cv b +
      dh tg (rv a) * Kr a b * cv b := by
    rw [Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  rw [key, ztop_add, ztop_add]
  have z1 : ztop (pivW r v) (c0 + β - β' - lam) (rv a * Kr a b * dh tg (cv b)) = 0 := by
    refine ztop_eq_zero_of_zdeg_lt ((hl.mul (G.hK a b)).mul hdu) ?_
    omega
  have z3 : ztop (pivW r v) (c0 + β - β' - lam) (dh tg (rv a) * Kr a b * cv b) = 0 := by
    refine ztop_eq_zero_of_zdeg_lt ((hdl.mul (G.hK a b)).mul hu) ?_
    omega
  rw [z1, z3, zero_add, add_zero]
  have e : c0 + β - β' - lam = (β - Sum.elim ρ πr a) +
      (c0 + Sum.elim ρ πr a - Sum.elim ρ πc b - lam) + (Sum.elim ρ πc b - β') := by ring
  rw [e, ztop_mul (hl.mul (G.dK a b)) hu, ztop_mul hl (G.dK a b)]

include G in
/-- The cleared port rows are rows. -/
theorem rowVec_ellNum (x : κ) : RowVec G (ellNum N P N.det x) (πr x) :=
  ⟨fun a => ellNum_zdeg N P N.det ρ ρ πr G.hN rfl G.hP G.hd0 x a,
   fun a => G.dh_ellNum_strict x a⟩

include G in
/-- The cleared port columns are columns. -/
theorem colVec_uNum (y : κ) : ColVec G (uNum N Q0 N.det y) (πc y) :=
  ⟨fun b => uNum_zdeg N Q0 N.det ρ ρ πc G.hN rfl G.hQ G.hd0 y b,
   fun b => G.dh_uNum_strict y b⟩

end bilinear

section bilinearBudget

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {r v : ℤ} {M : ℕ} {tg : ℕ+} {lam c0 : ℤ} {N : Matrix ι ι Lambda} {P : Matrix κ ι Lambda}
  {Q0 : Matrix ι κ Lambda} {Kr : Matrix (ι ⊕ κ) (ι ⊕ κ) Lambda} {ρ : ι → ℤ} {πr πc : κ → ℤ}

/-- The bilinear form has weight at most `c₀ + β - β'`, and its derivative at most `λ` less. -/
theorem bilinear_zdeg (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc)
    {rv cv : ι ⊕ κ → Lambda} {β β' : ℤ} (hr : RowVec G rv β) (hc : ColVec G cv β') :
    ZDeg (pivW r v) (c0 + β - β') (∑ a, ∑ b, rv a * Kr a b * cv b) ∧
      ZDeg (pivW r v) (c0 + β - β' - lam) (dh tg (∑ a, ∑ b, rv a * Kr a b * cv b)) := by
  constructor
  · refine ZDeg.sum _ _ fun a _ => ZDeg.sum _ _ fun b _ => ?_
    have := ((hr.bound a).mul (G.hK a b)).mul (hc.bound b)
    refine this.mono (le_of_eq ?_)
    ring
  · rw [map_sum]
    refine ZDeg.sum _ _ fun a _ => ?_
    rw [map_sum]
    refine ZDeg.sum _ _ fun b _ => ?_
    have key : dh tg (rv a * Kr a b * cv b) =
        rv a * Kr a b * dh tg (cv b) + rv a * dh tg (Kr a b) * cv b +
        dh tg (rv a) * Kr a b * cv b := by
      rw [Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
    rw [key]
    refine ZDeg.add (ZDeg.add ?_ ?_) ?_
    · have := ((hr.bound a).mul (G.hK a b)).mul (hc.dstrict b)
      exact this.mono (by omega)
    · have := ((hr.bound a).mul (G.dK a b)).mul (hc.bound b)
      exact this.mono (by omega)
    · have := ((hr.dstrict a).mul (G.hK a b)).mul (hc.bound b)
      exact this.mono (by omega)

/-- **The mask budget for a general row and column.** -/
theorem mask_budget_bilinear [CharZero (FractionRing Lambda)]
    (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc) (L0 : ℤ) (hlam : lam = 2 * L0)
    {rv cv : ι ⊕ κ → Lambda} {β β' : ℤ} (hrv : RowVec G rv β) (hcv : ColVec G cv β')
    (Cd : Lambda) (e1 e2 : ℕ)
    (hrow : ∀ a, ∃ E : Lambda,
      ztop (pivW r v) (β - Sum.elim ρ πr a) (rv a) = Cd ^ e1 * E)
    (hcol : ∀ b, ∃ E : Lambda,
      ztop (pivW r v) (Sum.elim ρ πc b - β') (cv b) = Cd ^ e2 * E)
    (hCd : ZDeg (pivW r v) 0 Cd)
    {O : Subring (FractionRing Lambda)} {A : FractionRing Lambda}
    (hQ : ∀ x : ℚ, (x : FractionRing Lambda) ∈ O)
    (hsp : ∀ n : ℕ+, pivW r v n = 0 →
      algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n) ∈ O)
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ j : Fin M, WDeg (wPiv (M := M)) (wPiv j) (q j))
    (hqt : ∀ j : Fin M, ZDeg (wPiv (M := M)) ((wPiv j : ℤ) - 2 * L0 - 2) (dD tg (q j)))
    (hnpiv : ∀ j : Fin M, pivIdx r v j ≠ tg)
    (hZ : ∀ j : Fin M, GoodAt O A (algebraMap Lambda (FractionRing Lambda) Cd)
      ((j : ℕ) + 1) (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
        (ztop (wPiv (M := M)) (wPiv j) (q j))))
    (Kq : ℕ) (hKq : ((2 * Kq : ℕ) : ℤ) = c0 + β - β' - lam) :
    ∃ W : MvPolynomial (Fin M) (FractionRing Lambda),
      ztop (wPiv (M := M)) ((2 * Kq : ℕ) : ℤ)
          (dD tg (substΨ (fun j : Fin M => pivIdx r v j) q
            (∑ a, ∑ b, rv a * Kr a b * cv b))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (Cd ^ (e1 + e2))) * W ∧
      GoodAt O A (algebraMap Lambda (FractionRing Lambda) Cd) Kq
        (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1) W) := by
  classical
  obtain ⟨hp, hdp⟩ := bilinear_zdeg G hrv hcv
  have hmain : Cd ^ (e1 + e2) ∣ ztop (pivW r v) ((2 * Kq : ℕ) : ℤ)
      (dh tg (∑ a, ∑ b, rv a * Kr a b * cv b)) := by
    rw [hKq, ztop_dh_bilinear G hrv hcv]
    refine Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => ?_
    obtain ⟨E1, h1⟩ := hrow a
    obtain ⟨E2, h2⟩ := hcol b
    have := mul_dvd_mul (Dvd.intro _ h1.symm) (Dvd.intro _ h2.symm)
    rw [← pow_add] at this
    rw [mul_right_comm]
    exact this.mul_right _
  obtain ⟨W0, hW0⟩ := hmain
  have hpow : ZDeg (pivW r v) 0 (Cd ^ (e1 + e2)) := by
    simpa using hCd.pow_nat (e1 + e2)
  have hztop : ztop (pivW r v) ((2 * Kq : ℕ) : ℤ) (dh tg (∑ a, ∑ b, rv a * Kr a b * cv b)) =
      Cd ^ (e1 + e2) * ztop (pivW r v) ((2 * Kq : ℕ) : ℤ) W0 := by
    rw [← ztop_ztop, hW0]
    exact ztop_mul_weightZero _ hpow W0
  have step := ztop_dD_substΨ hr hv0 hv tg hnpiv L0 q hqw hqt (c := c0 + β - β') hp
    (2 * Kq) (by rw [hKq, hlam]) (by rw [hKq]; simpa [hlam] using hdp)
  refine ⟨MvPolynomial.aeval (qTop (r := r) (v := v) q)
    (ztop (pivW r v) ((2 * Kq : ℕ) : ℤ) W0), ?_, ?_⟩
  · rw [step, hztop, map_mul, aeval_qTop_zero hr hv0 hv q hpow]
  · refine good_aeval_qTop hr hv0 hv hQ hsp q hZ Kq _ fun d hd => ?_
    rw [MvPolynomial.mem_support_iff] at hd
    rw [coeff_ztop] at hd
    by_contra hne
    apply hd
    rw [if_neg]
    intro h2
    apply hne
    exact_mod_cast h2

end bilinearBudget

end SkewRibbonRecognition
