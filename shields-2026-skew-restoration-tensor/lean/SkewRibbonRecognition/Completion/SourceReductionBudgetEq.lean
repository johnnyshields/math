-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetEq.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetEq.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetEq.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBudgetSubst
import SkewRibbonRecognition.Completion.SourceReductionTopBridge
import SkewRibbonRecognition.Completion.SourceReductionWeightPivot

/-!
# The homogeneous equation for the top parts of the pivots

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): in the pivot coordinates `z_k(f)` solving `G_k = A f_k`, the top parts
`Z_k = Top_k z_k` satisfy `a_k Z_k + C^k Ψ_k^<(Z) = A f_k` (`budget_equation`), where the
polynomial `Ψ_k^<` is evaluated with the pivot letters sent to the `Z_j` and every spectator letter
to its constant.  The inputs are the shape of `Top G_k` (`top_insG`) and the weight bound on `G_k`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp SkewGluing

section eq

variable {r v : ℤ} {M : ℕ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)

include hr hv0 hv in
theorem pivW_pivIdx (k : Fin M) : pivW r v (pivIdx r v k) = wPiv k := by
  unfold pivW wPiv
  have hc := pivIdx_coe hr hv0 k
  have e1 : ((pivIdx r v k : ℕ+) : ℤ) % r = v := by
    rw [hc]
    exact (Int.ediv_emod_unique (a := r * ((k : ℤ) + 1) + v) (b := r) (r := v) (q := (k : ℤ) + 1)
      hr).2 ⟨by ring, hv0, hv⟩ |>.2
  have e2 : ((pivIdx r v k : ℕ+) : ℤ) / r = (k : ℤ) + 1 := by
    rw [hc]
    exact (Int.ediv_emod_unique (a := r * ((k : ℤ) + 1) + v) (b := r) (r := v) (q := (k : ℤ) + 1)
      hr).2 ⟨by ring, hv0, hv⟩ |>.1
  have e3 : v < ((pivIdx r v k : ℕ+) : ℤ) := by rw [hc]; nlinarith
  rw [if_pos ⟨e1, e3⟩, e2]
  simp

/-- The coordinates `q` pushed through the coordinate map: the image of the letter `h_n`. -/
noncomputable def qSub (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda)) (n : ℕ+) :
    MvPolynomial (Fin M) (FractionRing Lambda) :=
  MvPolynomial.aeval q (coordFun (fun j : Fin M => pivIdx r v j) n)

/-- The top part of `qSub` at the weight of the letter. -/
noncomputable def qTop (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda)) (n : ℕ+) :
    MvPolynomial (Fin M) (FractionRing Lambda) :=
  ztop (wPiv (M := M)) (pivW r v n) (qSub (r := r) (v := v) q n)

include hr hv0 hv in
theorem qSub_wdeg (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hq : ∀ k : Fin M, WDeg (wPiv (M := M)) (wPiv k) (q k)) (n : ℕ+) :
    WDeg (wPiv (M := M)) (pivW r v n) (qSub (r := r) (v := v) q n) := by
  unfold qSub
  by_cases h : ∃ j : Fin M, pivIdx r v j = n
  · have h1 : coordFun (fun j : Fin M => pivIdx r v j) n = MvPolynomial.X h.choose := by
      unfold coordFun; rw [dif_pos h]
    have h2 : pivW r v n = wPiv h.choose := by
      rw [← pivW_pivIdx hr hv0 hv, h.choose_spec]
    rw [h1, MvPolynomial.aeval_X, h2]
    exact hq _
  · have h1 : coordFun (fun j : Fin M => pivIdx r v j) n =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n)) := by
      unfold coordFun; rw [dif_neg h]
    rw [h1, MvPolynomial.aeval_C]
    have : (algebraMap (FractionRing Lambda) (MvPolynomial (Fin M) (FractionRing Lambda)) _) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n)) := rfl
    rw [this]
    exact (WDeg.const _).mono (Nat.zero_le _)

include hr hv0 hv in
theorem qTop_piv (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda)) (k : Fin M) :
    qTop (r := r) (v := v) q (pivIdx r v k) = ztop (wPiv (M := M)) (wPiv k) (q k) := by
  unfold qTop qSub
  rw [pivW_pivIdx hr hv0 hv, coordFun_pi _ (pivIdx_injective hr hv0 M), MvPolynomial.aeval_X]

include hr hv0 hv in
theorem qTop_zero (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda)) {n : ℕ+}
    (hn : pivW r v n = 0) :
    qTop (r := r) (v := v) q n =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n)) := by
  have h : ¬ ∃ j : Fin M, pivIdx r v j = n := by
    rintro ⟨j, rfl⟩
    rw [pivW_pivIdx hr hv0 hv] at hn
    unfold wPiv at hn; omega
  have h1 : coordFun (fun j : Fin M => pivIdx r v j) n =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n)) := by
    unfold coordFun; rw [dif_neg h]
  unfold qTop qSub
  rw [h1, MvPolynomial.aeval_C, hn]
  exact ztop_C _

include hr hv0 hv in
theorem qTop_pos (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda)) {n : ℕ+}
    (hn : pivW r v n ≠ 0) (hnp : ∀ j : Fin M, pivIdx r v j ≠ n) :
    qTop (r := r) (v := v) q n = 0 := by
  have h : ¬ ∃ j : Fin M, pivIdx r v j = n := fun ⟨j, hj⟩ => hnp j hj
  have h1 : coordFun (fun j : Fin M => pivIdx r v j) n =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n)) := by
    unfold coordFun; rw [dif_neg h]
  unfold qTop qSub
  rw [h1, MvPolynomial.aeval_C]
  refine ztop_eq_zero_of_zdeg_lt (k := 0) (ZDeg.of_wdeg (WDeg.const _)) ?_
  have : 0 < pivW r v n := Nat.pos_of_ne_zero hn
  exact_mod_cast this

omit hr hv0 hv in
theorem letters_of_zdeg_zero {p : Lambda} (hp : ZDeg (pivW r v) 0 p) {d : ℕ+ →₀ ℕ}
    (hd : d ∈ p.support) {n : ℕ+} (hn : n ∈ d.support) : pivW r v n = 0 := by
  have h1 := hp d hd
  have h2 : Finsupp.weight (pivW r v) d = 0 := by exact_mod_cast le_antisymm h1 (by positivity)
  rw [Finsupp.weight_apply, Finsupp.sum] at h2
  have := (Finset.sum_eq_zero_iff.1 h2) n hn
  have hdn : 0 < d n := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hn)
  simpa [Nat.pos_iff_ne_zero.1 hdn] using this

include hr hv0 hv in
theorem aeval_qTop_zero (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda)) {p : Lambda}
    (hp : ZDeg (pivW r v) 0 p) :
    MvPolynomial.aeval (qTop (r := r) (v := v) q) p =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) p) := by
  rw [← cst_apply]
  have hc : cst (M := M) = MvPolynomial.aeval (fun n => cst (M := M) (MvPolynomial.X n)) :=
    MvPolynomial.aeval_unique _
  conv_rhs => rw [hc]
  refine aeval_congr_support _ _ fun d hd n hn => ?_
  rw [qTop_zero hr hv0 hv q (letters_of_zdeg_zero hp hd hn), cst_apply]

include hr hv0 hv in
/-- **The homogeneous equation** `a_k Z_k + C^k Ψ_k^<(Z) = A f_k`. -/
theorem budget_equation (G a Ψ : Fin M → Lambda) (Cc Aa : Lambda)
    (hG : ∀ k : Fin M, ZDeg (pivW r v) (2 * (((k : ℕ) + 1 : ℕ) : ℤ)) (G k))
    (htop : ∀ k : Fin M, ztop (pivW r v) (2 * (((k : ℕ) + 1 : ℕ) : ℤ)) (G k) =
      a k * hh ((pivIdx r v k : ℕ+) : ℤ) + Cc ^ ((k : ℕ) + 1) * Ψ k)
    (ha0 : ∀ k, ZDeg (pivW r v) 0 (a k)) (hC0 : ZDeg (pivW r v) 0 Cc)
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ k : Fin M, WDeg (wPiv (M := M)) (wPiv k) (q k))
    (hqe : ∀ k : Fin M, MvPolynomial.aeval q
      (coord (fun j : Fin M => pivIdx r v j) (G k)) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) Aa) * MvPolynomial.X k)
    (k : Fin M) :
    MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (a k)) *
        ztop (wPiv (M := M)) (wPiv k) (q k) +
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) Cc) ^ ((k : ℕ) + 1) *
        MvPolynomial.aeval (qTop (r := r) (v := v) q) (Ψ k) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) Aa) * MvPolynomial.X k := by
  have hcoord : MvPolynomial.aeval q (coord (fun j : Fin M => pivIdx r v j) (G k)) =
      MvPolynomial.aeval (qSub (r := r) (v := v) q) (G k) := by
    have : ((MvPolynomial.aeval q).restrictScalars ℚ).comp
        (coord (fun j : Fin M => pivIdx r v j)) =
        MvPolynomial.aeval (qSub (r := r) (v := v) q) := by
      apply MvPolynomial.algHom_ext
      intro n
      simp [coord, qSub]
    exact congrArg (fun f => f (G k)) this
  have hG' : WDeg (pivW r v) (2 * ((k : ℕ) + 1)) (G k) := by
    intro d hd
    have := hG k d hd
    push_cast at this
    exact_mod_cast this
  have step := ztop_aeval_alg hG' (qSub (r := r) (v := v) q) (qSub_wdeg hr hv0 hv q hqw)
  rw [← hcoord, hqe k] at step
  have hK : (((2 * ((k : ℕ) + 1) : ℕ)) : ℤ) = 2 * (((k : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hK, htop k] at step
  have hX : ztop (wPiv (M := M)) (2 * (((k : ℕ) + 1 : ℕ) : ℤ))
      (MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) Aa) * MvPolynomial.X k :
        MvPolynomial (Fin M) (FractionRing Lambda)) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) Aa) * MvPolynomial.X k := by
    have h0 := ztop_mul (w := wPiv (M := M)) (ZDeg.of_wdeg (WDeg.const
      (algebraMap Lambda (FractionRing Lambda) Aa))) (ZDeg.of_wdeg (WDeg.var (w := wPiv (M := M))
      (K := FractionRing Lambda) k))
    simp only [Nat.cast_zero] at h0
    rw [ztop_C, ztop_X, zero_add] at h0
    have : ((wPiv k : ℕ) : ℤ) = 2 * (((k : ℕ) + 1 : ℕ) : ℤ) := by unfold wPiv; push_cast; ring
    rw [this, if_pos rfl] at h0
    have hz : ((wPiv k : ℕ) : ℤ) = 2 * (((k : ℕ) + 1 : ℕ) : ℤ) := this
    rw [← hz]
    exact h0
  rw [hX] at step
  have hfun : (fun i => ztop (wPiv (M := M)) ((pivW r v i : ℕ) : ℤ) (qSub (r := r) (v := v) q i)) =
      qTop (r := r) (v := v) q := rfl
  rw [hfun] at step
  rw [step, map_add, map_mul, map_mul, map_pow, hh_pnat, MvPolynomial.aeval_X,
    qTop_piv hr hv0 hv q k, aeval_qTop_zero hr hv0 hv q (ha0 k),
    aeval_qTop_zero hr hv0 hv q hC0]

end eq

end SkewRibbonRecognition
