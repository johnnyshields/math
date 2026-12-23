/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MarkedTraces
import SkewRestorationBash.Exit.BalancedPrivateExclusion

/-!
# The interior marked windows of the mate repeat on and above the diagonal

With the marked traces (`all_east_marked_traces`) the greatest-offset argument of the private
windows applies verbatim to the interior marked windows: if the outer-stride bias is a gradient
`grad` supported below `w`, and the change at the greatest nonzero index `B` of `grad` is excluded,
then every adjacent change of the false reading is strictly lower triangular, and so is that of the
true reading, whose changes are the negatives by the paired product.  This is the paper's
"Thus all adjacent internal differences are strictly lower triangular; undoing the common own
gauges and using the exact upper/diagonal inverse support returns their complete actual flag lists
(not a native allocation). Denote the actual common interior boards by \(Z_{H,\sigma}\)"
(`subsec:private-suffix-e31`).

**Conditional on** the bias at the two outer strides (`c_1 + c_{M-2} = 2·grad`, here over the
`M - 1` interior sites) and the exclusion of a change at the greatest index of `grad`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The greatest-offset argument, for a prescribed gradient.**  For adjacent windows `A j` with the
traces `obs` and the outer-stride bias `c 1 q + c (M - 1) q = 2 grad q`, `grad` zero above the
width, and the exclusion of a change at the greatest nonzero index of `grad`, every adjacent change
is strictly lower triangular. -/
theorem balanced_difference_zero_of_gradient {d M w : ℕ} (hM : 2 ≤ M)
    (A : ℕ → Matrix (Fin d) (Fin d) CohField) (c : ℕ → ℕ → CohField) (grad : ℕ → CohField)
    (obs : BalancedPrivateTraces A c M w)
    (hBias : ∀ q, c 1 q + c (M - 1) q = 2 * grad q) (hgz : ∀ q, w < q → grad q = 0)
    (hex : ∀ B, B ≤ w → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
      BalancedOffsetExcluded A M B) :
    ∀ j, j + 1 < M → ∀ i k : Fin d, i ≤ k → (A (j + 1) - A j) i k = 0 := by
  classical
  by_cases hall : ∀ q, q ≤ w → grad q = 0
  · refine balanced_private_difference_zero_of_constant hM A c obs ?_
    intro q
    have : grad q = 0 := by
      by_cases hq : q ≤ w
      · exact hall q hq
      · exact hgz q (by omega)
    rw [hBias q, this, mul_zero]
  · push Not at hall
    let S := (Finset.range (w + 1)).filter fun q => grad q ≠ 0
    obtain ⟨q₀, hq₀, hq₀ne⟩ := hall
    have hS : q₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq₀ne⟩
    let B := S.max' ⟨_, hS⟩
    have hBS := Finset.mem_filter.mp (Finset.max'_mem S ⟨_, hS⟩)
    have hBle : B ≤ w := by have := Finset.mem_range.mp hBS.1; omega
    have hAbove : ∀ q, B < q → grad q = 0 := by
      intro q hBq
      by_cases hq : q ≤ w
      · by_contra hne
        have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
        have := Finset.le_max' S q hqS
        omega
      · exact hgz q (by omega)
    exact balanced_private_difference_zero_of_exclusion hM A c grad obs hBias hBle hBS.2 hAbove
      (hex B hBle hBS.2 hAbove)

/-- An entry of a window is the entry of the whole at the shifted seats. -/
theorem noTailWindow_apply' {N : ℕ} (D : NoTailRead N) {a d : ℕ} (h : a + d ≤ N + 1)
    (x y : Fin d) :
    noTailWindow D a d x y = D.Q (strideWindow h x) (strideWindow h y) := by
  unfold noTailWindow
  rw [dif_pos h]
  rfl

/-- **The marked gradient of the all-east mate.**  At every all-east entrance there is a gradient
`grad`, zero above the width, such that the outer-stride bias of the interior marked sites holds and
a change of the marked windows at the greatest nonzero index of `grad` is excluded. -/
def AllEastMarkedGradient : Prop :=
  ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
    ∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1),
    ∃ grad : ℕ → CohField,
      (∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q) ∧
      (∀ q, χ.ω.width < q → grad q = 0) ∧
      ∀ B, B ≤ χ.ω.width → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
        BalancedOffsetExcluded
          (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) B

/-- **The interior marked stationarity of the mate, from the marked gradient.** -/
theorem allEastMarkedStationary_of_gradient (hG : AllEastMarkedGradient) :
    AllEastMarkedStationary := by
  classical
  intro H χ s₀ N hE hH hNH σ j k hj hjM hk hkM
  have hE' := hE
  obtain ⟨hχ, -, hEq, hI, hW, hHH, hph, hshort, hNF, -, -, hae⟩ := hE'
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  by_cases hM2 : span χ.D = 2
  · have hj1 : j = 1 := by omega
    have hk1 : k = 1 := by omega
    subst hj1; subst hk1; intro x y _; rfl
  have hM3 : 3 ≤ span χ.D := by omega
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  obtain ⟨grad, hBias, hgz, hex⟩ := hG H χ s₀ N hE hH hNH
  have obs := all_east_marked_traces hχ hW hHH hI hph hshort hF hNF hH hEq hNH hae
  have hdiff := balanced_difference_zero_of_gradient (by omega : 2 ≤ M - 1) _ _ grad obs hBias hgz
    hex
  -- the false windows are constant on and above the diagonal
  let E (τ : Bool) (j' : ℕ) := noTailWindow (oneTailOriginalRead H hH hNH τ) (p + j' * p) (w + 1)
  have hconst : ∀ j', j' < M - 1 → ∀ x y : Fin (w + 1), x ≤ y → E false j' x y = E false 0 x y := by
    intro j' hj'
    induction j' with
    | zero => intro x y _; rfl
    | succ j' ih =>
      intro x y hxy
      have h1 := hdiff j' hj' x y hxy
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      exact h1.trans (ih (by omega) x y hxy)
  -- the paired product makes the true windows opposite
  have hB : ∀ j' < M - 1, p + j' * p + (w + 1) ≤ N + 1 := by
    intro j' hj'
    have := Nat.mul_le_mul_right p (show j' + 2 ≤ M by omega)
    rw [Nat.add_mul] at this
    omega
  have hsrc := all_east_source_marked_const hχ hW hHH hI hph hshort hF hNF hH hEq hae
  have hQ : (oneTailOriginalRead H hH hNH false).Q + (oneTailOriginalRead H hH hNH true).Q =
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).Q +
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).Q :=
    no_tail_q_pair hF hH hEq _ _ _ _
  have hsum : ∀ j', j' < M - 1 → ∀ x y : Fin (w + 1),
      E false j' x y + E true j' x y =
        E false 0 x y + E true 0 x y := by
    intro j' hj' x y
    have key : ∀ j'', j'' < M - 1 →
        E false j'' x y + E true j'' x y =
          noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
            (p + j'' * p) (w + 1) x y +
          noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
            (p + j'' * p) (w + 1) x y := by
      intro j'' hj''
      change noTailWindow _ _ _ x y + noTailWindow _ _ _ x y = _
      rw [noTailWindow_apply' _ (hB j'' hj''), noTailWindow_apply' _ (hB j'' hj''),
        noTailWindow_apply' _ (hB j'' hj''), noTailWindow_apply' _ (hB j'' hj'')]
      have := congrFun (congrFun hQ (strideWindow (hB j'' hj'') x)) (strideWindow (hB j'' hj'') y)
      simpa only [Matrix.add_apply] using this
    rw [key j' hj', key 0 (by omega)]
    have f1 := congrFun (congrFun (hsrc false j' hj') x) y
    have f2 := congrFun (congrFun (hsrc true j' hj') x) y
    have f1' := congrFun (congrFun (hsrc false 0 (by omega)) x) y
    have f2' := congrFun (congrFun (hsrc true 0 (by omega)) x) y
    rw [f1, f2, f1', f2']
  have hEc : ∀ (τ : Bool) j', j' < M - 1 → ∀ x y : Fin (w + 1), x ≤ y →
      E τ j' x y = E τ 0 x y := by
    intro τ j' hj' x y hxy
    cases τ
    · exact hconst j' hj' x y hxy
    · have h1 := hsum j' hj' x y
      rw [hconst j' hj' x y hxy] at h1
      exact add_left_cancel h1
  have hband : ∀ (τ : Bool) j', oneTailBand (oneTailOriginalRead H hH hNH τ) p w (j' + 1) =
      E τ j' := by
    intro τ j'
    change noTailWindow _ _ _ = noTailWindow _ _ _
    rw [show (j' + 1) * p = p + j' * p by rw [Nat.add_mul, one_mul, add_comm]]
  intro x y hxy
  have hjj : j = (j - 1) + 1 := by omega
  have hkk : k = (k - 1) + 1 := by omega
  rw [hjj, hkk, hband, hband]
  exact (hEc σ (j - 1) (by omega) x y hxy).trans (hEc σ (k - 1) (by omega) x y hxy).symm

end SkewRestorationBash
