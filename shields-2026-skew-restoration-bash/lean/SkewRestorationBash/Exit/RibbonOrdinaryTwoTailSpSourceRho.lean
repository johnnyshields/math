/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZeroCoframes
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZeroSupport
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpHeadSchur
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpHeadRead

/-!
# The source residue at a double-zero pin

At a pin where both source heads are occupied at the root of the spanning zero board, the residue
of each is minus `coframeTensor w 1 ρ` for one common row series `ρ`, and `ρ` has the coefficients
of the product of the coframe of the zero board and that of its rotation.  The live-minus-zero gaps
are multiples of one tensor supported on the first row, and the live heads are regular at the root.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction SkewCofactorIndependence
open SkewCoframeRigidity.Coframe (CohField topQuotientOf)

section SourceRho

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "inc" => positiveRawEmbedding
local notation "incl" => algebraMap Low PhysicalCoframeField

/-- The coefficients of the product of the two coframes of a connected read. -/
theorem tts_incl_coeff_mul {r : ℕ} {E : BetaDiagram (r + 1)} {g : (PowerSeries Low)ˣ} {α : Low}
    {Q : Matrix Seat Seat PhysicalCoframeField} (P : ConnectedMarkedPole (w := w) E g α Q)
    {k : ℕ} (hk : k ≤ w) :
    incl (PowerSeries.coeff k (P.right * P.left)) =
      (physicalCoframe E * physicalCoframe E.rotation).coeff k := by
  rw [PowerSeries.coeff_mul, Polynomial.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro ab hab
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have ha : ab.1 < w + 1 := by omega
  have hb : ab.2 < w + 1 := by omega
  rw [map_mul, P.right_coeff ⟨ab.1, ha⟩, P.left_coeff ⟨ab.2, hb⟩]

/-- **The residue of the two source heads at a double-zero pin.** -/
theorem tts_source_zero_rho {N M p : ℕ} (rdF : Bool → NoTailRead N)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cF : ∀ σ, OrdinaryRibbonGridCuts (rdF σ).diagram M p w)
    (capF : ∀ σ, OneTailActualCap (rdF σ).diagram w)
    (α : Low) (live : CohField) (hne : -(noTailTopEval w (X - C α))⁻¹ ≠ live)
    (hJ : ∀ k, 0 < k → k < M → k * p + (w + 1) ≤ N + 1)
    {j pf pt : ℕ} (hj : 0 < j) (hjM : j < M) (hpf : 0 < pf) (hpfM : pf < M)
    (hpt : 0 < pt) (hptM : pt < M)
    (hsf : oneTailBand (rdF false) p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹)
    (hst : oneTailBand (rdF true) p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹)
    (hlf : oneTailBand (rdF false) p w pf 0 (Fin.last w) = live)
    (hlt : oneTailBand (rdF true) p w pt 0 (Fin.last w) = live)
    (B : PowerSeries CohField) (c₁ c₂ : CohField)
    (hgap₁ : oneTailBand (rdF false) p w pf - oneTailBand (rdF false) p w j =
      c₁ • coframeTensor w 1 B)
    (hgap₂ : oneTailBand (rdF true) p w pt - oneTailBand (rdF true) p w j =
      c₂ • coframeTensor w 1 B)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hZw : SkewGluing.span Z = w)
    (hmZ : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile Z).2) :
    ∃ (Sf St : Matrix Seat Seat PhysicalCoframeField)
      (_ : Sf.map inc = oneTailBand (rdF false) p w j)
      (_ : St.map inc = oneTailBand (rdF true) p w j) (ρ : PowerSeries Low),
      PowerSeries.constantCoeff ρ = 1 ∧
      (∀ k ≤ w, incl (PowerSeries.coeff k ρ) =
        (cellPhysicalCoframe Z * cellPhysicalCoframe (rotate Z)).coeff k) ∧
      HasClearedLiveMatrix (markedCapRawEval w) α (Sf + St)
        (-(2 • coframeTensor w (1 : PowerSeries Low) ρ)) := by
  classical
  have he := marked_cap_raw_eval_injective hw
  obtain ⟨Pf, Vf, hPf, hVf, dVf⟩ := tts_head_read_root (rdF false) hN hw hp (cF false) hj hjM
    (capF false) α (hJ j hj hjM)
  obtain ⟨Pt, Vt, hPt, hVt, dVt⟩ := tts_head_read_root (rdF true) hN hw hp (cF true) hj hjM
    (capF true) α (hJ j hj hjM)
  obtain ⟨PF, VF, hPF, hVF, dVF⟩ := tts_head_read_root (rdF false) hN hw hp (cF false) hpf hpfM
    (capF false) α (hJ pf hpf hpfM)
  obtain ⟨PT, VT, hPT, hVT, dVT⟩ := tts_head_read_root (rdF true) hN hw hp (cF true) hpt hptM
    (capF true) α (hJ pt hpt hptM)
  -- the live heads are regular
  have hVF0 : VF = 0 := by
    rcases dVF with ⟨h, -⟩ | ⟨-, hc, -⟩
    · exact h
    · exact absurd (hlf.symm.trans hc).symm hne
  have hVT0 : VT = 0 := by
    rcases dVT with ⟨h, -⟩ | ⟨-, hc, -⟩
    · exact h
    · exact absurd (hlt.symm.trans hc).symm hne
  -- the zero heads are occupied
  obtain ⟨hcf, rf, Ef, hEf, ⟨Pole_f⟩, hmf, htf⟩ : Vf 0 (Fin.last w) = -1 ∧
      ∃ (r : ℕ) (E : BetaDiagram (r + 1)),
        (∀ x : Seat, (strideWindow (hJ j hj hjM) x ∈ Set.range
            (wholeProperRows (cellProfile (rdF false).diagram).2 (rdF false).top) ↔
          (x.val : ℤ) ∈ Set.range E.row) ∧
          (strideWindow (hJ j hj hjM) x ∈ Set.range
            (wholeProperCols (cellProfile (rdF false).diagram).2 (rdF false).top) ↔
          (x.val : ℤ) ∈ Set.range E.col)) ∧
        Nonempty (ConnectedMarkedPole (w := w) E
          (liveCapGaugeResidue α (capF false).lowerInverse (capF false).no_zero) α Pf) ∧
        (∀ (hn : SkewCoframeRigidity.IsNorm E) (hc : E.Connected),
          noTailPanelMonic (connectedBetaProfile E hn hc) = noTailTopEval w (X - C α)) ∧
        topQuotientOf physicalCoframeLetters E =
          physicalCoframeLetters w - algebraMap Low PhysicalCoframeField α := by
    rcases dVf with ⟨-, h⟩ | ⟨h1, -, r, E, hE, hP, hm, ht⟩
    · exact absurd hsf h
    · exact ⟨h1, r, E, hE, hP, hm, ht⟩
  obtain ⟨hct, rt, Et, hEt, ⟨Pole_t⟩, hmt, htt⟩ : Vt 0 (Fin.last w) = -1 ∧
      ∃ (r : ℕ) (E : BetaDiagram (r + 1)),
        (∀ x : Seat, (strideWindow (hJ j hj hjM) x ∈ Set.range
            (wholeProperRows (cellProfile (rdF true).diagram).2 (rdF true).top) ↔
          (x.val : ℤ) ∈ Set.range E.row) ∧
          (strideWindow (hJ j hj hjM) x ∈ Set.range
            (wholeProperCols (cellProfile (rdF true).diagram).2 (rdF true).top) ↔
          (x.val : ℤ) ∈ Set.range E.col)) ∧
        Nonempty (ConnectedMarkedPole (w := w) E
          (liveCapGaugeResidue α (capF true).lowerInverse (capF true).no_zero) α Pt) ∧
        (∀ (hn : SkewCoframeRigidity.IsNorm E) (hc : E.Connected),
          noTailPanelMonic (connectedBetaProfile E hn hc) = noTailTopEval w (X - C α)) ∧
        topQuotientOf physicalCoframeLetters E =
          physicalCoframeLetters w - algebraMap Low PhysicalCoframeField α := by
    rcases dVt with ⟨-, h⟩ | ⟨h1, -, r, E, hE, hP, hm, ht⟩
    · exact absurd hst h
    · exact ⟨h1, r, E, hE, hP, hm, ht⟩
  have hgf0 := tts_cap_gauge_one (capF false) α
  have hgt0 := tts_cap_gauge_one (capF true) α
  have hTrow : ∀ (i j : Seat), i ≠ 0 → (coframeTensor w (1 : PowerSeries CohField) B) i j = 0 := by
    intro i j hi
    simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, PowerSeries.coeff_one,
      Fin.val_eq_zero_iff, hi]
  -- gaps of the two readings
  have hg₁ : (PF - Pf).map inc = c₁ • coframeTensor w 1 B := by
    rw [Matrix.map_sub _ (fun a b => map_sub _ a b), hPF, hPf]; exact hgap₁
  have hg₂ : (PT - Pt).map inc = c₂ • coframeTensor w 1 B := by
    rw [Matrix.map_sub _ (fun a b => map_sub _ a b), hPT, hPt]; exact hgap₂
  rw [hVF0] at hVF
  rw [hVT0] at hVT
  have hF₁ : HasClearedLiveMatrix (markedCapRawEval w) α PF 0 := hVF
  have hF₂ : HasClearedLiveMatrix (markedCapRawEval w) α PT 0 := hVT
  have hrow₁ := tts_zero_residue_row_zero (markedCapRawEval w) he inc positiveRawEmbedding.injective α hF₁ hVf
    (coframeTensor w 1 B) c₁ hTrow hg₁
  have hrow₂ := tts_zero_residue_row_zero (markedCapRawEval w) he inc positiveRawEmbedding.injective α hF₂ hVt
    (coframeTensor w 1 B) c₂ hTrow hg₂
  have hVeq : Vf = Vt := tts_zero_residues_agree (markedCapRawEval w) he inc positiveRawEmbedding.injective α hF₁
    hVf hF₂ hVt 0 (Fin.last w) hcf hct (coframeTensor w 1 B) c₁ c₂ hg₁ hg₂
  have hVfT : Vf = -Pole_f.tensor :=
    cleared_live_matrix_unique (markedCapRawEval w) he α hVf Pole_f.residue
  have hVtT : Vt = -Pole_t.tensor :=
    cleared_live_matrix_unique (markedCapRawEval w) he α hVt Pole_t.residue
  have hcol (σ : Bool) {r : ℕ} {E : BetaDiagram (r + 1)} {g : (PowerSeries Low)ˣ}
      {Q : Matrix Seat Seat PhysicalCoframeField} (Pole : ConnectedMarkedPole (w := w) E g α Q)
      (hg : PowerSeries.constantCoeff (g : PowerSeries Low) = 1) (V : Matrix Seat Seat Low)
      (hV : V = -Pole.tensor) (hr : ∀ i j : Seat, i ≠ 0 → V i j = 0) :
      coframeColumn (R := Low) w (Pole.output (w := w)) = coframeColumn w (1 : PowerSeries Low) := by
    funext i
    by_cases hi : i = 0
    · subst hi
      rw [tts_column_unit Pole hg]
      simp [coframeColumn, PowerSeries.coeff_one]
    · have h0 := hr i (Fin.last w) hi
      rw [hV] at h0
      have h1 : Pole.tensor i (Fin.last w) = 0 := by simpa using h0
      have h2 : Pole.tensor i (Fin.last w) = coframeColumn (R := Low) w (Pole.output (w := w)) i := by
        change coframeColumn (R := Low) w (Pole.output (w := w)) i *
          coframeRow (R := Low) w (Pole.input (w := w)) (Fin.last w) = _
        rw [tts_row_unit Pole hg, mul_one]
      have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have h3 : coframeColumn (R := Low) w (1 : PowerSeries Low) i = 0 := by
        simp [coframeColumn, PowerSeries.coeff_one, hiv]
      rw [h3, ← h2]; exact h1
  have hcolf := hcol false Pole_f hgf0 Vf hVfT hrow₁
  have hcolt := hcol true Pole_t hgt0 Vt hVtT hrow₂
  have hTeq : Pole_f.tensor = Pole_t.tensor := by
    have := hVeq
    rw [hVfT, hVtT] at this
    exact neg_injective this
  let ρ : PowerSeries Low := Pole_f.input (w := w)
  have hρ0 : PowerSeries.constantCoeff ρ = 1 := by
    have := tts_row_unit Pole_f hgf0
    simpa [coframeRow, coframeColumn, PowerSeries.coeff_zero_eq_constantCoeff_apply] using this
  have hTf : Pole_f.tensor = coframeTensor w (1 : PowerSeries Low) ρ := by
    change Matrix.vecMulVec (coframeColumn (R := Low) w (Pole_f.output (w := w)))
        (coframeRow (R := Low) w (Pole_f.input (w := w))) =
      Matrix.vecMulVec (coframeColumn w (1 : PowerSeries Low)) (coframeRow (R := Low) w ρ)
    rw [hcolf]
  have hprodE := tts_head_product_identity hw Pole_f.connected Pole_f.normalized Pole_f.width
    (hmf Pole_f.normalized Pole_f.connected) hZ hZw hmZ
  have hρk : ∀ k ≤ w, incl (PowerSeries.coeff k ρ) =
      (cellPhysicalCoframe Z * cellPhysicalCoframe (rotate Z)).coeff k := by
    intro k hk
    have htr : PowerSeries.trunc (w + 1) (Pole_f.output (w := w)) = PowerSeries.trunc (w + 1) 1 :=
      tts_trunc_of_column_eq hcolf
    have hg : PowerSeries.trunc (w + 1) (((liveCapGaugeResidue α (capF false).lowerInverse
        (capF false).no_zero : (PowerSeries Low)ˣ) : PowerSeries Low)) =
        PowerSeries.trunc (w + 1) Pole_f.right :=
      trunc_unit_of_normalized (w + 1) Pole_f.right _ htr
    have h1 : PowerSeries.trunc (w + 1) ρ =
        PowerSeries.trunc (w + 1) (Pole_f.right * Pole_f.left) := by
      change PowerSeries.trunc (w + 1) (Pole_f.left * ((liveCapGaugeResidue α
        (capF false).lowerInverse (capF false).no_zero : (PowerSeries Low)ˣ) : PowerSeries Low)) = _
      rw [mul_comm Pole_f.left]
      exact tts_trunc_mul_congr (w + 1) hg Pole_f.left
    have h2 := congrArg (fun p : Polynomial Low => p.coeff k) h1
    simp only [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_of_le hk)] at h2
    rw [h2, tts_incl_coeff_mul Pole_f hk]
    exact hprodE k hk
  refine ⟨Pf, Pt, hPf, hPt, ρ, hρ0, hρk, ?_⟩
  have hsum := cleared_live_matrix_add (markedCapRawEval w) α Pole_f.residue Pole_t.residue
  have hT2 : -Pole_f.tensor + -Pole_t.tensor = -(2 • coframeTensor w (1 : PowerSeries Low) ρ) := by
    rw [← hTeq, ← hTf, ← neg_add, two_smul]
  have hsum' : HasClearedLiveMatrix (markedCapRawEval w) α (Pf + Pt)
      (-Pole_f.tensor + -Pole_t.tensor) := hsum
  rwa [hT2] at hsum'

end SourceRho

end SkewRestorationBash
