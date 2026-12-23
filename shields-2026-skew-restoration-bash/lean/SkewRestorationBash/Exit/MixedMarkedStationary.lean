/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedInteriorETO
import SkewRestorationBash.Exit.MarkedStationary
import SkewRestorationBash.Exit.MarkedTraces
import SkewRestorationBash.Exit.BandStationary
import SkewRestorationBash.Exit.MixedHupFinal

/-!
# The interior stationarity of the mixed (c) mate, from the marked gradient

The interior marked windows of the mixed (c) source are constant on the sites `1, …, M - 1` in both
readings, so the marked traces and the greatest-offset argument of the all-east chain apply to the
mate unchanged.  Conditional on a gradient `grad` of the outer-stride bias, zero above the width,
and the exclusion of a change at its greatest index, the interior bands are stationary on and above
the diagonal, hence equal (`mixed_c_stationary_inputs_of_gradient`).  With the three pivots of the
short commutant test this gives every cap-move input of the mixed chain
(`mixed_c_cap_move_inputs_of_gradient`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The source windows of the mixed (c) source are constant on the interior marked sites**, in
both readings. -/
theorem mixed_c_source_marked_const {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) :
    ∀ σ j, j < span χ.D - 1 →
      noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ)
          (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1) =
        noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) χ.ω.period.toNat
          (χ.ω.width + 1) := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF (H := χ.ω.compose χ.D) rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hp0 : 0 < χ.ω.period.toNat := by omega
  intro σ j hj
  have e1 : χ.ω.period.toNat + j * χ.ω.period.toNat = (j + 1) * χ.ω.period.toNat := by
    rw [Nat.add_mul, one_mul, add_comm]
  have e0 : χ.ω.period.toNat = 1 * χ.ω.period.toNat := (one_mul _).symm
  have hband : ∀ k, noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ)
      (k * χ.ω.period.toNat) (χ.ω.width + 1) =
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) χ.ω.period.toNat χ.ω.width k :=
    fun k => rfl
  rw [e1]
  conv_rhs => rw [e0]
  rw [hband, hband]
  cases σ
  · exact mixed_c_source_band_eq_of_bits hχ hW hc hI hph hF hNF hN cF (j := j + 1) (j' := 1)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [hAE (j + 1) (by omega) (by omega), hAE 1 (by omega) (by omega)])
  · have hFc := isConnectedSkew_rotate hF
    have hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := hFspan
    refine oneTailBand_eq_of_words (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) hFc cFr
      (by omega) (by omega) (by omega) (by omega) ?_ (fun i hi => by
        show i * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1
        have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
        rw [Nat.add_mul, one_mul] at this
        omega) hp0
    intro k hk
    have t2 := mixed_c_source_turned_words (χ := χ) (F := χ.ω.compose χ.D) hF hspF
      (j := j + 1) (k := k) (by omega) hk
    have t1 := mixed_c_source_turned_words (χ := χ) (F := χ.ω.compose χ.D) hF hspF
      (j := 1) (k := k) (by omega) hk
    have e := mixed_c_source_pin_words_eq hχ hW hc hI hph (j := span χ.D - (j + 1))
      (j' := span χ.D - 1) (by omega) (by omega) (by omega) (by omega)
      (by rw [hAE (span χ.D - (j + 1)) (by omega) (by omega), hAE (span χ.D - 1) (by omega) (by omega)])
      (χ.ω.width - k) (by omega)
    show Xw (rotate (χ.ω.compose χ.D)) (((j + 1) * χ.ω.period.toNat + k : ℕ) : ℤ) =
        Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ) ∧
      Yw (rotate (χ.ω.compose χ.D)) (((j + 1) * χ.ω.period.toNat + k : ℕ) : ℤ) =
        Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + k : ℕ) : ℤ)
    rw [t2.1, t2.2, t1.1, t1.2]
    exact ⟨e.2, e.1⟩

/-- **The marked traces of the mixed (c) mate.** -/
theorem mixed_c_marked_traces {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) :
    BalancedPrivateTraces
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))
      (fun u q => noTailConnection (oneTailOriginalRead H hH hNH false) (u * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (u * χ.ω.period.toNat) q 0)
      (span χ.D - 1) χ.ω.width := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hpos : 0 < p := by omega
  have hN₀ : 1 < N + 1 := by
    have hMp : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM
    omega
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  let h := oneTailOriginalRead H hH hNH
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hfit : ∀ k, k ≤ M - 1 → k * p + (w + 1) ≤ N + 1 := by
    intro k hk
    have := Nat.mul_le_mul_right p hk
    have h2 : (M - 1) * p + p = M * p := by
      have := Nat.add_mul (M - 1) 1 p
      rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
      exact this.symm
    omega
  have hB : ∀ j < M - 1, p + j * p + (w + 1) ≤ N + 1 := by
    intro j hj
    have := hfit (j + 1) (by omega)
    rwa [Nat.add_mul, one_mul, add_comm (j * p) p] at this
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram M p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hCuts : ∀ j < M - 1, ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (p + j * p) ∧
        HasPhysicalSquareCutBefore D.diagram (p + j * p + (w + 1)) := by
    intro j hj D hD
    have hG := hGrid D hD
    have e1 : p + j * p = (j + 1) * p := by rw [Nat.add_mul, one_mul, add_comm]
    constructor
    · rw [e1]; exact hG.1 (j + 1) (Nat.succ_pos _) (by omega)
    · have := hG.2 (j + 1) (by omega)
      rwa [← e1, Nat.add_assoc] at this
  have hDriver : ∀ s, 0 < s → s < M - 1 →
      ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
        HasPhysicalSquareCutBefore D.diagram (s * p) := fun s hs hsM D hD =>
    (hGrid D hD).1 s hs (by omega)
  have hSource := mixed_c_source_marked_const hχ hW hc hI hph hF hNF hAE
  exact ordinary_balanced_private_traces_of_original_windows (N := N) (M := M - 1) (p := p)
    (w := w) (a := p) (d := w + 1) h f hN₀ hpos hwp hEq hB hCuts hDriver hSource

set_option maxHeartbeats 3200000 in
/-- **The interior marked stationarity of the mixed (c) mate, from the marked gradient.**  The
greatest-offset argument of the private windows applies to the interior marked windows exactly as
at an all-east entrance, with the source windows constant on the interior sites
(`mixed_c_source_marked_const`).  Conditional on a gradient `grad`, zero above the width, with the
outer-stride bias of the two readings and the exclusion of a change at its greatest index. -/
theorem mixed_c_marked_stationary_of_gradient {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (grad : ℕ → CohField)
    (hBias : ∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q)
    (hgz : ∀ q, χ.ω.width < q → grad q = 0)
    (hex : ∀ B, B ≤ χ.ω.width → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
        BalancedOffsetExcluded
          (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) B) :
    ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y := by
  classical
  intro σ j k hj hjM hk hkM
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  by_cases hM2 : span χ.D = 2
  · have hj1 : j = 1 := by omega
    have hk1 : k = 1 := by omega
    subst hj1; subst hk1; intro x y _; rfl
  have hM3 : 3 ≤ span χ.D := by omega
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have obs := mixed_c_marked_traces hχ hW hc hI hph hF hNF hH hs hNH hAE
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
  have hsrc := mixed_c_source_marked_const hχ hW hc hI hph hF hNF hAE
  have hQ : (oneTailOriginalRead H hH hNH false).Q + (oneTailOriginalRead H hH hNH true).Q =
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).Q +
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).Q :=
    no_tail_q_pair hF hH hs _ _ _ _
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

/-- **The stationarity inputs `hZ` and `hstat` of the mixed (c) chain, from the marked gradient.**
The upper-triangle stationarity of the interior bands gives equality of the bands at the pins
`1` and `2` in each reading, and of the turned bands at the pins `1` and `M - 1`. -/
theorem mixed_c_stationary_inputs_of_gradient {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hM3 : 3 ≤ span χ.D)
    (grad : ℕ → CohField)
    (hBias : ∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q)
    (hgz : ∀ q, χ.ω.width < q → grad q = 0)
    (hex : ∀ B, B ≤ χ.ω.width → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
        BalancedOffsetExcluded
          (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) B) :
    (∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 =
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 2) ∧
    oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - 1) := by
  classical
  have hst := mixed_c_marked_stationary_of_gradient hχ hW hc hI hph hF hNF hH hs hNH hAE grad
    hBias hgz hex
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hHT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH false).top
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  refine ⟨fun σ => ?_, ?_⟩
  · cases σ
    · exact band_stationary_of_upper (D := H) hHT hN hwp cH (j₁ := 1) (j₂ := 2) (by omega)
        (by omega) (by omega) (by omega) (fun i k hik => hst false 1 2 (by omega) (by omega)
          (by omega) (by omega) i k hik)
    · exact band_stationary_of_upper (D := rotate H) hHrT hN hwp cHr (j₁ := 1) (j₂ := 2) (by omega)
        (by omega) (by omega) (by omega) (fun i k hik => hst true 1 2 (by omega) (by omega)
          (by omega) (by omega) i k hik)
  · exact band_stationary_of_upper (D := rotate H) hHrT hN hwp cHr (j₁ := 1)
      (j₂ := span χ.D - 1) (by omega) (by omega) (by omega) (by omega)
      (fun i k hik => hst true 1 (span χ.D - 1) (by omega) (by omega) (by omega) (by omega) i k hik)

/-- **The cap-move inputs of the mixed (c) mate from the marked gradient and the pivots.**  The
upper agreements `hup₁`, `hup₂` and the stationarities `hZ`, `hstat` are all derived; the premises
are the marked gradient (outer-stride bias, vanishing above the width, exclusion at its greatest
index) and the three pivots of the short commutant test. -/
theorem mixed_c_cap_move_inputs_of_gradient {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hM3 : 3 ≤ span χ.D)
    (grad : ℕ → CohField)
    (hBias : ∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q)
    (hgz : ∀ q, χ.ω.width < q → grad q = 0)
    (hex : ∀ B, B ≤ χ.ω.width → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
        BalancedOffsetExcluded
          (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) B)
    {c₀ d : ℕ} (hcd : c₀ ≤ d) (hcw : c₀ + d = χ.ω.width)
    (hD0d : (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0
        ⟨d, by omega⟩ ≠ 0)
    (hD0hi : ∀ b : Fin (χ.ω.width + 1), d < b.val →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 b = 0)
    (hDcw : (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1)
        ⟨c₀, by omega⟩ ⟨χ.ω.width, by omega⟩ ≠ 0) :
    ∃ (g₁ g₂ : (PowerSeries CohField)ˣ)
      (Z₁ Z₂ C₁ C₂ : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      ∃ X Y L I R C : Finset ℤ, X.card = Y.card ∧
          (∀ i ∈ X, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (∀ i ∈ Y, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧
          (∀ i ∈ C, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (0 : ℤ) ∉ C ∧
          MixedCapDeletes X Y L I ∧
          MixedCapKeepsRows (mixedReflectFlags (χ.ω.width : ℤ) Y)
            (mixedReflectFlags (χ.ω.width : ℤ) X) R C ∧
          (∀ k, 0 ≤ height X Y k) ∧ (∀ k, 0 ≤ height L I k) ∧ (∀ k, 0 ≤ height R C k) ∧
          mixedFlagWeight L I + mixedFlagWeight R C =
            mixedFlagWeight X Y +
              mixedFlagWeight (mixedReflectFlags (χ.ω.width : ℤ) Y)
                (mixedReflectFlags (χ.ω.width : ℤ) X) + (s - t - (χ.ω.width : ℤ)) := by
  obtain ⟨hZ, hstat⟩ := mixed_c_stationary_inputs_of_gradient hχ hW hc hI hph hF hNF hH hs hNH hAE
    hM3 grad hBias hgz hex
  exact mixed_c_cap_move_inputs_of_pivots hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE hM3 hZ hstat
    hcd hcw hD0d hD0hi hDcw

end SkewRestorationBash
