-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionChannelScalar.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionChannelScalar.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionChannelScalar.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionSandwichE
import SkewRibbonRecognition.Completion.SourceReductionBridgeERecords

/-!
# The global scalar of the actual source through the four records

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "All four channels and
the tail observation"): the global scalar `𝒢_Q` of the source `E = V ∘_μ J` is the sandwich of the
raised matrix `K_Q` between the row `b` and the column `a` of `adj 𝐌` at the extreme flags, and
those two vectors are the left and right records.  Hence
`𝒢_Q(E) = K₀² · (left record) K_Q (right record)` (`e_globalScalar_records`, and its selected
variants), with no inverse of `𝐌` taken.  The records are the explicit coarse expressions
`σ₀⁻¹ e_{y₀} (adj 𝖳) 𝖱⁻¹ V₀ + η det 𝖳 · e_p E_N` and
`U₀ 𝖲⁻¹ (adj 𝖳) ρ_M⁻¹ e_{x₀} + η det 𝖳 · E_N e_q`, whose pairing with `K_Q` splits into the main,
native-left, native-right and native/native channels.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section channelScalar

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW hV

/-- **The sandwich through two vectors.**  If the row `b` and the column `a` of `adj 𝐌` are `K₀`
times the vectors `Lv`, `Rv`, then `𝒢_Q(E) = K₀² Σ Lv_i (K_Q)_{ij} Rv_j`. -/
theorem e_globalScalar_vectors (Q : ℤ)
    (a b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
    (ha : eRows (μ := μ) (s := s) V a = (cellProfile (μ.compose V)).2.xi 0)
    (hb : eCols (μ := μ) (s := s) (t := t) V hl hc hph hW b =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _))
    (Lv Rv : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card → FractionRing Lambda)
    (hL : ∀ i, adjugate (eBordered hl hc hph hW V) b i = eK0 hl hc hph hW (V := V) * Lv i)
    (hR : ∀ j, adjugate (eBordered hl hc hph hW V) j a = eK0 hl hc hph hW (V := V) * Rv j) :
    algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      eK0 hl hc hph hW (V := V) ^ 2 *
        ∑ i, ∑ j, Lv i * eRaised hl hc hph hW (V := V) Q i j * Rv j := by
  rw [e_globalScalar_sandwich hl hc hph hW hV Q a b ha hb]
  simp only [Matrix.mul_apply, hL, hR]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The left record vector `σ₀⁻¹ e_{y₀} (adj 𝖳) 𝖱⁻¹ V₀ + η det 𝖳 · e_p E_N` (native flag). -/
noncomputable def eLeftVec (y0 : Fin (betaX V).card) (i0 : Fin (cutBp μ).card)
    (p : Fin (eIM μ V).card) (a : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    FractionRing Lambda :=
  ((Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
            if y = y0 then onePortU hΛ (ordinaryNativeData hl hc hph hW).hcp t i0 *
              (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0)⁻¹ else 0) *
            adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
            ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
              borderV (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V))
                (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V)
                  (portXs V) s)) +
          (eEta (μ := μ) (s := s) (t := t) *
              (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
                (portYs V) s t).det) •
            (rowSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl p) *
              borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V)) (Fin (betaX V).card))) () a

/-- The left record vector at a selected endpoint (`t = 0`). -/
noncomputable def eLeftVecSel (y0 : Fin (betaX V).card)
    (a : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) : FractionRing Lambda :=
  ((Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
            if y = y0 then
              (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0)⁻¹ else 0) *
            adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
            ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
              borderV (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V)) (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V)
                  (eCM_card hl hc hph hW V) (portXs V) s))) () a

/-- The right record vector `U₀ 𝖲⁻¹ (adj 𝖳) ρ_M⁻¹ e_{x₀} + η det 𝖳 · E_N e_q` (native flag). -/
noncomputable def eRightVec (x0 : Fin (betaX V).card) (q' : Fin (cutBp μ).card)
    (q : Fin (eIM μ V).card) (b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    FractionRing Lambda :=
  (borderU (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V))
            (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
            (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
            (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
              (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
                if x = x0 then onePortL hΛ (ordinaryNativeData hl hc hph hW).hcp s q' *
                  (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹ else 0)) +
          (eEta (μ := μ) (s := s) (t := t) * (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t)
              (cutCm μ) (portXs V) (portYs V) s t).det) •
            (borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V)) (Fin (betaX V).card) *
              colSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl q))) b ()

/-- The right record vector at a selected endpoint (`s = v`). -/
noncomputable def eRightVecSel (x0 : Fin (betaX V).card)
    (b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) : FractionRing Lambda :=
  (borderU (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_card hl hc hph hW V))
            (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
            (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
            (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
              (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
                if x = x0 then
                  (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹ else 0))) b ()

/-- Row `p` of `adj 𝐌` at a native flag is `K₀` times the left record vector. -/
theorem eLeft_adj (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (i0 : Fin (cutBp μ).card) (p : Fin (eIM μ V).card) (hp : (p : ℕ) = i0)
    (hflag : (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) p = 0)
    (a : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    adjugate (eBordered hl hc hph hW V) (Sum.inl p) a =
      eK0 hl hc hph hW (V := V) * eLeftVec hl hc hph hW y0 i0 p a := by
  have h := leftRecord_E hl hc hph hW hV y0 hy0 i0 p hp hflag a
  have hb := bordered_adjugate_eq_diagramAdj hl hc hph hW hV a (Sum.inl p)
  have hcols : eCols (μ := μ) (s := s) (t := t) V hl hc hph hW (Sum.inl p) = 0 := by
    simpa [eCols] using hflag
  rw [hcols] at hb
  rw [hb, h]
  rfl

/-- Row `y₀` of `adj 𝐌` at a selected endpoint is `K₀` times the left record vector. -/
theorem eLeft_adj_sel (hzero : t = 0) (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (a : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    adjugate (eBordered hl hc hph hW V) (Sum.inr y0) a =
      eK0 hl hc hph hW (V := V) * eLeftVecSel hl hc hph hW y0 a := by
  have h := leftRecord_E_selected hl hc hph hW hV hzero y0 hy0 a
  have hb := bordered_adjugate_eq_diagramAdj hl hc hph hW hV a (Sum.inr y0)
  have hcols : eCols (μ := μ) (s := s) (t := t) V hl hc hph hW (Sum.inr y0) = 0 := by
    simp [eCols, hy0, hzero]
  rw [hcols] at hb
  rw [hb, h]
  rfl

/-- Column `q` of `adj 𝐌` at a native flag is `K₀` times the right record vector. -/
theorem eRight_adj (x0 : Fin (betaX V).card) (hx0 : portXs V x0 = span V)
    (q' : Fin (cutBp μ).card) (q : Fin (eIM μ V).card)
    (hq : (q : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ)) (2 * span V)).card + q')
    (hflag : (eIM μ V).orderEmbOfFin rfl q = μ.period * (span V : ℤ) + μ.width)
    (b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    adjugate (eBordered hl hc hph hW V) b (Sum.inl q) =
      eK0 hl hc hph hW (V := V) * eRightVec hl hc hph hW x0 q' q b := by
  have h := rightRecord_E hl hc hph hW hV x0 hx0 q' q hq hflag b
  have hb := bordered_adjugate_eq_diagramAdj hl hc hph hW hV (Sum.inl q) b
  have hrows : eRows (μ := μ) (s := s) V (Sum.inl q) = μ.period * (span V : ℤ) + μ.width :=
    hflag
  rw [hrows] at hb
  rw [hb, h]
  rfl

/-- Column `x₀` of `adj 𝐌` at a selected endpoint is `K₀` times the right record vector. -/
theorem eRight_adj_sel (hs : s = μ.width) (x0 : Fin (betaX V).card)
    (hx0 : portXs V x0 = span V) (b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    adjugate (eBordered hl hc hph hW V) b (Sum.inr x0) =
      eK0 hl hc hph hW (V := V) * eRightVecSel hl hc hph hW x0 b := by
  have h := rightRecord_E_selected hl hc hph hW hV hs x0 hx0 b
  have hb := bordered_adjugate_eq_diagramAdj hl hc hph hW hV (Sum.inr x0) b
  have hrows : eRows (μ := μ) (s := s) V (Sum.inr x0) = μ.period * (span V : ℤ) + μ.width := by
    simp [eRows, hx0, hs]
  rw [hrows] at hb
  rw [hb, h]
  rfl

/-- **S1, native flags on both sides.**  `𝒢_Q(E) = K₀² · (left record) K_Q (right record)`. -/
theorem e_globalScalar_records (Q : ℤ)
    (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (i0 : Fin (cutBp μ).card) (p : Fin (eIM μ V).card) (hp : (p : ℕ) = i0)
    (hflag : (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) p = 0)
    (x0 : Fin (betaX V).card) (hx0 : portXs V x0 = span V)
    (q' : Fin (cutBp μ).card) (q : Fin (eIM μ V).card)
    (hq : (q : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ)) (2 * span V)).card + q')
    (hqflag : (eIM μ V).orderEmbOfFin rfl q = μ.period * (span V : ℤ) + μ.width)
    (ha : eRows (μ := μ) (s := s) V (Sum.inl q) = (cellProfile (μ.compose V)).2.xi 0)
    (hb : eCols (μ := μ) (s := s) (t := t) V hl hc hph hW (Sum.inl p) =
      (cellProfile (μ.compose V)).2.zeta (Fin.last _)) :
    algebraMap Lambda (FractionRing Lambda) (diagramGlobalScalar (μ.compose V) Q) =
      eK0 hl hc hph hW (V := V) ^ 2 *
        ∑ i, ∑ j, eLeftVec hl hc hph hW y0 i0 p i * eRaised hl hc hph hW (V := V) Q i j *
          eRightVec hl hc hph hW x0 q' q j :=
  e_globalScalar_vectors hl hc hph hW hV Q (Sum.inl q) (Sum.inl p) ha hb _ _
    (eLeft_adj hl hc hph hW hV y0 hy0 i0 p hp hflag)
    (fun j => eRight_adj hl hc hph hW hV x0 hx0 q' q hq hqflag j)

end channelScalar

end SkewRibbonRecognition
