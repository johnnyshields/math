/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalNativeAssembly

/-!
# The specified mate's initial terminal multipliers

The four actual lifted cap products determine the two initial Toeplitz
factors of the unchanged mate. The source products have the same initial
coefficients in either order, so the conclusion does not select a cap match
in advance (`a20local:inclusive`, `a20local:terminal-spectrum`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix MvPolynomial
open scoped Matrix

noncomputable section

private abbrev InitialK (q w : ℕ) (hq : 0 < q) :=
  TerminalCoefficientField (terminalRawWindow q w hq)

private abbrev initialPast (D : Diagram) (q w : ℕ) (hq : 0 < q) : ℕ → InitialK q w hq :=
  terminalActualPreceding (profileBetaDiagram (cellProfile D).2) q w hq

private theorem initial_coeffs_eq_of_toeplitz {K : Type*} [CommRing K] {w : ℕ}
    {g c : ℕ → K} (h : Shields.toeplitzLower g (w + 1) = Shields.toeplitzLower c (w + 1))
    {k : ℕ} (hk : k ≤ w) : g k = c k := by
  let i : Fin (w + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have he := congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) K => M i 0) h
  simpa [Shields.toeplitzLower_apply, i] using he

private theorem initial_toeplitz_eq_of_coeffs {K : Type*} [CommRing K] {w : ℕ}
    {g c : ℕ → K} (h : ∀ k ≤ w, g k = c k) :
    Shields.toeplitzLower g (w + 1) = Shields.toeplitzLower c (w + 1) := by
  ext i j : 1
  simp only [Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · simp only [hij, ite_true]
    exact h _ (by have := i.isLt; omega)
  · simp only [hij, ite_false]

private theorem initial_conv_right_rewrite {K : Type*} [CommRing K] {a b c : ℕ → K}
    {w k : ℕ} (hk : k ≤ w) (h : ∀ i ≤ w, b i = c i) :
    Shields.convCoeff a b k = Shields.convCoeff a c k := by
  unfold Shields.convCoeff
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i ((Finset.mem_range_succ_iff.mp hi).trans hk)]

/-- From the literal original cap packet, recover both of the actual
specified mate's initial multipliers. The two native anchors may have
arbitrary different connected outer diagrams in the same carried mark. -/
theorem terminal_mate_toeplitz_of_original_cap_match {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {F₀ B₀ B₁ H : Diagram}
    (hF₀ : IsConnectedSkew F₀) (hB₀ : IsConnectedSkew B₀) (hB₁ : IsConnectedSkew B₁)
    {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {q : ℕ} (hq : 0 < q) (hwq : ω.width < q) (ht : (c.top : ℕ) = q + ω.width)
    (mCut : TerminalCapCuts H (ω.compose B₁) q ω.width)
    (sCut : TerminalCapCuts (ω.compose F₀) (ω.compose B₀) q ω.width)
    (ML MU SL SU : Polynomial c.RegularRing)
    (hReads : ∀ k ≤ q + ω.width,
      (ML.map c.regularEmbedding).coeff k =
        (terminalPhysicalLowerProduct H (ω.compose B₁)).coeff k ∧
      (MU.map c.regularEmbedding).coeff k =
        (terminalPhysicalUpperProduct H (ω.compose B₁)).coeff k ∧
      (SL.map c.regularEmbedding).coeff k =
        (terminalPhysicalLowerProduct (ω.compose F₀) (ω.compose B₀)).coeff k ∧
      (SU.map c.regularEmbedding).coeff k =
        (terminalPhysicalUpperProduct (ω.compose F₀) (ω.compose B₀)).coeff k)
    (hMatch :
      let f := algebraMap CornerGluing.Lambda c.RegularRing (CornerGluing.cellSchur Y hY.1)
      ((∀ k ≤ q + ω.width, f ∣ ML.coeff k - SL.coeff k) ∧
        (∀ k ≤ q + ω.width, f ∣ MU.coeff k - SU.coeff k)) ∨
       ((∀ k ≤ q + ω.width, f ∣ ML.coeff k - SU.coeff k) ∧
        (∀ k ≤ q + ω.width, f ∣ MU.coeff k - SL.coeff k))) :
    terminalCellToeplitz H q ω.width hq = terminalCellToeplitz (ω.compose F₀) q ω.width hq ∧
      terminalCellToeplitz (rotate H) q ω.width hq =
        terminalCellToeplitz (rotate (ω.compose F₀)) q ω.width hq := by
  let w := ω.width
  let F := ω.compose F₀
  let Y₀ := ω.compose B₀
  let Y₁ := ω.compose B₁
  let a := initialPast H q w hq
  let b := initialPast (rotate H) q w hq
  let g := initialPast F q w hq
  let v := initialPast (rotate F) q w hq
  have hY₀g := terminal_native_first_toeplitz_eq hω hp hB₀ hF₀ hq hwq
    sCut.core.1 sCut.core.2 sCut.whole.1 sCut.whole.2
  have hY₁g := terminal_native_first_toeplitz_eq hω hp hB₁ hF₀ hq hwq
    mCut.core.1 mCut.core.2 sCut.whole.1 sCut.whole.2
  have hY₀v := terminal_native_turned_toeplitz_eq hω hp hB₀ hF₀ hq hwq
    sCut.coreTurn.1 sCut.coreTurn.2 sCut.wholeTurn.1 sCut.wholeTurn.2
  have hY₁v := terminal_native_turned_toeplitz_eq hω hp hB₁ hF₀ hq hwq
    mCut.coreTurn.1 mCut.coreTurn.2 sCut.wholeTurn.1 sCut.wholeTurn.2
  have hg₀ : ∀ k ≤ w, initialPast Y₀ q w hq k = g k := fun _ hk =>
    initial_coeffs_eq_of_toeplitz hY₀g hk
  have hg₁ : ∀ k ≤ w, initialPast Y₁ q w hq k = g k := fun _ hk =>
    initial_coeffs_eq_of_toeplitz hY₁g hk
  have hv₀ : ∀ k ≤ w, initialPast (rotate Y₀) q w hq k = v k := fun _ hk =>
    initial_coeffs_eq_of_toeplitz hY₀v hk
  have hv₁ : ∀ k ≤ w, initialPast (rotate Y₁) q w hq k = v k := fun _ hk =>
    initial_coeffs_eq_of_toeplitz hY₁v hk
  let φ := terminalOriginalEval (terminalRawWindow q w hq)
  have hLift (k : ℕ) (hk : k ≤ q + w) :
      (c.regularEmbedding (ML.coeff k) = φ ((mCut.lower hq).coeff k) ∧
        c.regularEmbedding (MU.coeff k) = φ ((mCut.upper hq).coeff k)) ∧
      (c.regularEmbedding (SL.coeff k) = φ ((sCut.lower hq).coeff k) ∧
        c.regularEmbedding (SU.coeff k) = φ ((sCut.upper hq).coeff k)) := by
    obtain ⟨hML, hMU, hSL, hSU⟩ := hReads k hk
    exact ⟨terminal_original_polynomial_cap_lifts mCut hq c.regularEmbedding hwq
      ML MU hk hML hMU, terminal_original_polynomial_cap_lifts sCut hq c.regularEmbedding hwq
      SL SU hk hSL hSU⟩
  have hML' (k : ℕ) (hk : k ≤ w) : c.regularEmbedding (ML.coeff k) =
      φ (C (Shields.convCoeff a v k)) := by
    have he := (hLift k (by omega)).1.1
    rw [he, TerminalCapCuts.lower, mul_comm]
    rw [terminal_actual_product_below hq mCut.whole.1 mCut.whole.2
      mCut.coreTurn.1 mCut.coreTurn.2 (hk.trans_lt hwq)]
    rw [initial_conv_right_rewrite hk hv₁]
  have hMU' (k : ℕ) (hk : k ≤ w) : c.regularEmbedding (MU.coeff k) =
      φ (C (Shields.convCoeff b g k)) := by
    have he := (hLift k (by omega)).1.2
    rw [he, TerminalCapCuts.upper]
    rw [terminal_actual_product_below hq mCut.wholeTurn.1 mCut.wholeTurn.2
      mCut.core.1 mCut.core.2 (hk.trans_lt hwq)]
    rw [initial_conv_right_rewrite hk hg₁]
  have hSL' (k : ℕ) (hk : k ≤ w) : c.regularEmbedding (SL.coeff k) =
      φ (C (Shields.convCoeff g v k)) := by
    have he := (hLift k (by omega)).2.1
    rw [he, TerminalCapCuts.lower, mul_comm]
    rw [terminal_actual_product_below hq sCut.whole.1 sCut.whole.2
      sCut.coreTurn.1 sCut.coreTurn.2 (hk.trans_lt hwq)]
    rw [initial_conv_right_rewrite hk hv₀]
  have hSU' (k : ℕ) (hk : k ≤ w) : c.regularEmbedding (SU.coeff k) =
      φ (C (Shields.convCoeff v g k)) := by
    have he := (hLift k (by omega)).2.2
    rw [he, TerminalCapCuts.upper]
    rw [terminal_actual_product_below hq sCut.wholeTurn.1 sCut.wholeTurn.2
      sCut.core.1 sCut.core.2 (hk.trans_lt hwq)]
    rw [initial_conv_right_rewrite hk hg₀]
  have hSmall : ∀ k ≤ w, a k = g k ∧ b k = v k := by
    refine terminal_mate_initial_coframes_of_cap_match c hq ht ML MU SL SU a b g v
      (terminal_actual_preceding_unit (profileBetaDiagram (cellProfile F).2) q w hq)
      (terminal_actual_preceding_unit (profileBetaDiagram (cellProfile (rotate F)).2) q w hq)
      hML' hMU' hSL' hSU' ?_
    dsimp only at hMatch ⊢
    rcases hMatch with ho | hc
    · exact Or.inl ⟨fun k hk => ho.1 k (by omega), fun k hk => ho.2 k (by omega)⟩
    · exact Or.inr ⟨fun k hk => hc.1 k (by omega), fun k hk => hc.2 k (by omega)⟩
  exact ⟨initial_toeplitz_eq_of_coeffs (fun k hk => (hSmall k hk).1),
    initial_toeplitz_eq_of_coeffs (fun k hk => (hSmall k hk).2)⟩

end

end SkewRestorationBash
