-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeERecordsH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeERecordsH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBridgeERecordsH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBridgeELabelsH
import SkewRibbonRecognition.Completion.SourceReductionBridgeERecords
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Completion.SourceReductionEndRecords

/-!
# The four records of the composed source

Formalizes `rt:four-records` of `shields-2026-skew-ribbon-recognition.tex` (`rt:principal-star`,
"The actual source blocks and endpoint records") for the actual source `E = V ∘_μ J` of an
ordinary finer, as unconditional theorems over the fraction field `K` of `Λ`.

The bordered matrix `𝐌 = [[N, Q₀], [P, H]]` built from the cuts of `J` and the ports of `V` is the
matrix of the labels of `E` (`bordered_eq_ofLabels`), its adjugate entries are the keyed adjugate
`diagramAdj E` times the global insertion sign `eSignH` (`bordered_adjugate_eq_diagramAdjH`), and the
hypotheses of the native endpoint records are discharged from the cuts: the nonzero minors
`A, B, C` (`ordinary_A_ne_zeroH`, `ordinary_B_ne_zeroH`, `ordinary_C_ne_zeroH`), the cut data
(`ordinaryNativeDataH`) and the ports.

* `leftRecord_EH`: for a native column position `p` of the first block, the row `p` of `adj 𝐌`;
* `leftRecord_E_selectedH`: the same at the port of coarse position `0` when `t = 0`;
* `rightRecord_EH`, `rightRecord_E_selectedH`: the mirrored statements for a column.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section Records

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.HasPhases s t)
  {V : Diagram} (hV : IsConnectedSkew V)

/-- The bordered matrix `𝐌 = [[N, Q₀], [P, H]]` of the source `E = V ∘_μ J`. -/
noncomputable def eBorderedH (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.HasPhases s t)
    (V : Diagram) :
    Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda) :=
  fromBlocks (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_cardH hl hc hph V))
    (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
    (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V) (portXs V) s)
    (natH hΛ μ.period (portXs V) (portYs V) s t)

theorem eBordered_eq_ofLabelsH :
    eBorderedH hl hc hph V =
      Matrix.of fun a b => hΛ (eRows (μ := μ) (s := s) V a - eColsH (μ := μ) (s := s) (t := t) V hl hc hph b) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [eBorderedH, eRows, eColsH, natN, natQ0, natP, natH, jtMat]

include hl hc hph hV

/-- The insertion sign of the bordered matrix of `E`. -/
noncomputable def eSignH : ℤˣ :=
  labelSign (cellProfile (μ.compose V)).2 (eRows (μ := μ) (s := s) V)
    (eColsH (μ := μ) (s := s) (t := t) V hl hc hph)
    (eRows_injectiveH hl hc hph hV) (eCols_injectiveH hl hc hph hV)
    (eRows_imageH hl hc hph hV) (eCols_imageH hl hc hph hV)

/-- **Bordered adjugate against keyed adjugate.**  Every adjugate entry of `𝐌` is the keyed
adjugate of `E` times the insertion sign. -/
theorem bordered_adjugate_eq_diagramAdjH (a b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    adjugate (eBorderedH hl hc hph V) b a =
      ((eSignH hl hc hph hV : ℤˣ) : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda)
          (diagramAdj (μ.compose V) (eRows (μ := μ) (s := s) V a)
            (eColsH (μ := μ) (s := s) (t := t) V hl hc hph b)) := by
  have h1 := adjugate_ofLabels_eq_keyedAdj (cellProfile (μ.compose V)).2
    (eRows (μ := μ) (s := s) V) (eColsH (μ := μ) (s := s) (t := t) V hl hc hph)
    (eRows_injectiveH hl hc hph hV) (eCols_injectiveH hl hc hph hV)
    (eRows_imageH hl hc hph hV) (eCols_imageH hl hc hph hV) a b
  have h2 := congrArg (algebraMap Lambda (FractionRing Lambda)) h1
  rw [map_mul, map_intCast] at h2
  rw [eBordered_eq_ofLabelsH hl hc hph]
  unfold eSignH diagramAdj
  refine Eq.trans ?_ h2
  exact (congrFun (congrFun (RingHom.map_adjugate (algebraMap Lambda (FractionRing Lambda))
    (Matrix.of fun a b => hh (eRows (μ := μ) (s := s) V a -
      eColsH (μ := μ) (s := s) (t := t) V hl hc hph b))) b) a).symm

/-! ### Hypotheses of the native records, discharged -/

omit hl hc hph hV in
theorem insG_zero_eqH (h : ℤ → FractionRing Lambda) (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (s t : ℤ) :
    insG h r Bp Bm Cp Cm s t 0 = jtDet h (insert s Bp) (insert t Cp) := by
  simp [insG, insDet, chainUnion, nativeBlock, shiftSet_zero]

omit hV in
theorem eHAH : insG hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0 ≠ 0 := by
  rw [insG_zero_eqH]
  exact ordinary_A_ne_zeroH hl hc hph


/-- The common scalar `K₀ = det N η^{m-1} det 𝖱 det 𝖲` of the four records. -/
noncomputable abbrev eK0H : FractionRing Lambda :=
  (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_cardH hl hc hph V)).det * eEta (μ := μ) (s := s) (t := t) ^
      (Fintype.card (Fin (betaX V).card) - 1) *
    (natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)).det *
    (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V)).det

omit hV in
theorem eHypsH : 0 ≤ s ∧ s ≤ (μ.width : ℤ) ∧ s ∉ cutBp μ ∧ 0 ≤ t ∧ t ≤ (μ.width : ℤ) ∧
    t ∉ cutCp μ t := by
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phasesH hl hc hph
  obtain ⟨hX1, -, -, -⟩ := ordinary_slotsH hl hc hph
  refine ⟨by omega, hsv, fun hm => ?_, ht0, by omega, fun hm => (Finset.mem_filter.1 hm).2.2 rfl⟩
  have := ((mem_betaX_iff_Xw hE s).1 (Finset.mem_filter.1 hm).1).2.2
  omega

omit hV in
theorem eHBH : jtDet hΛ (cutBp μ) (cutCp μ t) ≠ 0 := ordinary_B_ne_zeroH hl hc hph

omit hV in
theorem eHCH : jtDet hΛ (cutBm μ) (cutCm μ) ≠ 0 := ordinary_C_ne_zeroH hl hc hph

/-- **The left record of `E`, at a native flag** (`rt:four-records`, first line): for the native
column position `p` of the first block, whose column label is `0` (`t ≠ 0`), the row `p` of
the adjugate of the bordered matrix, read through the keyed adjugate of `E`, is the
five-term record `K₀ (R_W σ₀⁻¹ L E_L + η e p_N)`. -/
theorem leftRecord_EH (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (i0 : Fin (cutBp μ).card) (p : Fin (eIM μ V).card) (hp : (p : ℕ) = i0)
    (hflag : (eCM μ t V).orderEmbOfFin (eCM_cardH hl hc hph V) p = 0)
    (a : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    ((eSignH hl hc hph hV : ℤˣ) : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda)
          (diagramAdj (μ.compose V) (eRows (μ := μ) (s := s) V a) 0) =
      (eK0H hl hc hph (V := V) •
        ((Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
            if y = y0 then onePortU hΛ (ordinaryNativeDataH hl hc hph).hcp t i0 *
              (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0)⁻¹ else 0) *
            adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
            ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
              borderV (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_cardH hl hc hph V))
                (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V)
                  (portXs V) s)) +
          (eEta (μ := μ) (s := s) (t := t) *
              (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
                (portYs V) s t).det) •
            (rowSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl p) *
              borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_cardH hl hc hph V)) (Fin (betaX V).card)))) () a := by
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := eHypsH hl hc hph
  have hn := portXs_nonempty hV
  have key := nativeLeftRecord (ordinaryNativeDataH hl hc hph) hs0 hs hsp ht0 ht htp hΛ
    (fun _ hn => hΛ_of_neg hn) (span V) (portXs V) (portYs V) (portXs_le hV) (portYs_le hV) rfl
    (eCM_cardH hl hc hph V) (eHBH hl hc hph) (eHCH hl hc hph) (eHAH hl hc hph) hn y0 hy0
    (portYs_injective hV) i0 p hp
  have key2 := congrFun (congrFun key ()) a
  rw [rowSel_mul] at key2
  have hb := bordered_adjugate_eq_diagramAdjH hl hc hph hV a (Sum.inl p)
  have hcols : eColsH (μ := μ) (s := s) (t := t) V hl hc hph (Sum.inl p) = 0 := by
    simpa [eColsH] using hflag
  rw [hcols] at hb
  rw [← hb]
  exact key2

/-- **The left record of `E` at a selected endpoint** (`t = 0`): the flag `e₀` is the port
`y₀` itself, the one-port value is `1` and the native seed vanishes. -/
theorem leftRecord_E_selectedH (hzero : t = 0) (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (a : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    ((eSignH hl hc hph hV : ℤˣ) : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda)
          (diagramAdj (μ.compose V) (eRows (μ := μ) (s := s) V a) 0) =
      (eK0H hl hc hph (V := V) •
        ((Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
            if y = y0 then
              (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0)⁻¹ else 0) *
            adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
            ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
              borderV (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_cardH hl hc hph V)) (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_cardH hl hc hph V)
                  (portXs V) s)))) () a := by
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := eHypsH hl hc hph
  have hn := portXs_nonempty hV
  have key := nativeLeftRecord_selected (ordinaryNativeDataH hl hc hph) hs0 hs hsp ht0 ht htp hΛ
    (fun _ hn => hΛ_of_neg hn) (span V) (portXs V) (portYs V) (portXs_le hV) (portYs_le hV) rfl
    (eCM_cardH hl hc hph V) (eHBH hl hc hph) (eHCH hl hc hph) (eHAH hl hc hph) hn y0 hy0
  have key2 := congrFun (congrFun key ()) a
  rw [rowSel_mul] at key2
  have hb := bordered_adjugate_eq_diagramAdjH hl hc hph hV a (Sum.inr y0)
  have hcols : eColsH (μ := μ) (s := s) (t := t) V hl hc hph (Sum.inr y0) = 0 := by
    simp [eColsH, hy0, hzero]
  rw [hcols] at hb
  rw [← hb]
  exact key2

/-- **The right record of `E`, at a native flag** (`rt:four-records`, second line): for the native
row position `q` of the last block whose row label is `M r + v` (`s ≠ v`), the column `q` of
`adj 𝐌`, read through the keyed adjugate of `E`. -/
theorem rightRecord_EH (x0 : Fin (betaX V).card) (hx0 : portXs V x0 = span V)
    (q' : Fin (cutBp μ).card) (q : Fin (eIM μ V).card)
    (hq : (q : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ)) (2 * span V)).card + q')
    (hflag : (eIM μ V).orderEmbOfFin rfl q = μ.period * (span V : ℤ) + μ.width)
    (b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    ((eSignH hl hc hph hV : ℤˣ) : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda)
          (diagramAdj (μ.compose V) (μ.period * (span V : ℤ) + μ.width)
            (eColsH (μ := μ) (s := s) (t := t) V hl hc hph b)) =
      (eK0H hl hc hph (V := V) •
        (borderU (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_cardH hl hc hph V))
            (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
            (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
            (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
              (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
                if x = x0 then onePortL hΛ (ordinaryNativeDataH hl hc hph).hcp s q' *
                  (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹ else 0)) +
          (eEta (μ := μ) (s := s) (t := t) * (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t).det) •
            (borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_cardH hl hc hph V)) (Fin (betaX V).card) *
              colSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl q)))) b () := by
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := eHypsH hl hc hph
  have hn := portXs_nonempty hV
  have key := nativeRightRecord (ordinaryNativeDataH hl hc hph) hs0 hs hsp ht0 ht htp hΛ
    (fun _ hn => hΛ_of_neg hn) (span V) (portXs V) (portYs V) (portXs_le hV) (portYs_le hV) rfl
    (eCM_cardH hl hc hph V) (eHBH hl hc hph) (eHCH hl hc hph) (eHAH hl hc hph) hn x0 hx0
    (portXs_injective hV) q' q hq
  have key2 := congrFun (congrFun key b) ()
  rw [mul_colSel] at key2
  have hb := bordered_adjugate_eq_diagramAdjH hl hc hph hV (Sum.inl q) b
  have hrows : eRows (μ := μ) (s := s) V (Sum.inl q) = μ.period * (span V : ℤ) + μ.width := hflag
  rw [hrows] at hb
  rw [← hb]
  exact key2

/-- **The right record of `E` at a selected endpoint** (`s = v`). -/
theorem rightRecord_E_selectedH (hs : s = μ.width) (x0 : Fin (betaX V).card)
    (hx0 : portXs V x0 = span V) (b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    ((eSignH hl hc hph hV : ℤˣ) : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda)
          (diagramAdj (μ.compose V) (μ.period * (span V : ℤ) + μ.width)
            (eColsH (μ := μ) (s := s) (t := t) V hl hc hph b)) =
      (eK0H hl hc hph (V := V) •
        (borderU (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (eCM_cardH hl hc hph V))
            (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
            (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
            (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
              (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
                if x = x0 then
                  (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹ else 0)))) b
        () := by
  obtain ⟨hs0, hs', hsp, ht0, ht, htp⟩ := eHypsH hl hc hph
  have hn := portXs_nonempty hV
  have key := nativeRightRecord_selected (ordinaryNativeDataH hl hc hph) hs0 hs' hsp ht0 ht htp hΛ
    (fun _ hn => hΛ_of_neg hn) (span V) (portXs V) (portYs V) (portXs_le hV) (portYs_le hV) rfl
    (eCM_cardH hl hc hph V) (eHBH hl hc hph) (eHCH hl hc hph) (eHAH hl hc hph) hn x0 hx0
  have key2 := congrFun (congrFun key b) ()
  rw [mul_colSel] at key2
  have hb := bordered_adjugate_eq_diagramAdjH hl hc hph hV (Sum.inr x0) b
  have hrows : eRows (μ := μ) (s := s) V (Sum.inr x0) = μ.period * (span V : ℤ) + μ.width := by
    simp [eRows, hx0, hs]
  rw [hrows] at hb
  rw [← hb]
  exact key2

/-- The sorted flag `e₀` at a native column of the first block when `t ≠ 0`. -/
theorem exists_flag_leftH (ht : t ≠ 0) :
    ∃ (i0 : Fin (cutBp μ).card) (p : Fin (eIM μ V).card), (p : ℕ) = i0 ∧
      (eCM μ t V).orderEmbOfFin (eCM_cardH hl hc hph V) p = 0 := by
  have hE := hl.1.1
  obtain ⟨hs0, hs, hsp, ht0, ht', htp⟩ := eHypsH hl hc hph
  have h0 : (0 : ℤ) ∈ cutCp μ t :=
    Finset.mem_filter.2 ⟨zero_mem_betaY μ.E, by omega, fun h => ht h.symm⟩
  obtain ⟨i0, p, hp, -, hflag⟩ := native_flag_left (ordinaryNativeDataH hl hc hph) (span V)
    rfl (eCM_cardH hl hc hph V) h0
  exact ⟨i0, p, hp, hflag⟩

/-- The sorted flag `e_{Mr+v}` at a native row of the last block when `s ≠ v`. -/
theorem exists_flag_rightH (hs : s ≠ μ.width) :
    ∃ (q' : Fin (cutBp μ).card) (q : Fin (eIM μ V).card),
      (q : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ)) (2 * span V)).card + q' ∧
        (eIM μ V).orderEmbOfFin rfl q = μ.period * (span V : ℤ) + μ.width := by
  have hE := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phasesH hl hc hph
  have eXv : s < μ.width → Xw μ.E μ.width = 1 := by
    rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, hp⟩
    · have := MarkedInner.width_eq_zero_of_eq_empty hW
      intro h; omega
    · exact (ordinary_ends hl hc hp hW).2.2.1
  have hv : (μ.width : ℤ) ∈ cutBp μ :=
    Finset.mem_filter.2 ⟨(mem_betaX_iff_Xw hE _).2 ⟨by omega, by omega, eXv (by omega)⟩, le_rfl⟩
  obtain ⟨q', q, hq, -, hflag⟩ := native_flag_right (ordinaryNativeDataH hl hc hph) (span V)
    rfl hv
  exact ⟨q', q, hq, hflag⟩

/-- The scalar `K₀` of the four records is nonzero. -/
theorem eK0_ne_zeroH : eK0H hl hc hph (V := V) ≠ 0 := by
  have d := ordinaryNativeDataH hl hc hph
  have hη : eEta (μ := μ) (s := s) (t := t) ≠ 0 := by
    unfold eEta nativeEta
    exact mul_ne_zero (pow_ne_zero _ (by simp))
      (div_ne_zero (eHAH hl hc hph) (eHBH hl hc hph))
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hη)) ?_) ?_
  · exact nat_det_ne d hΛ (fun _ hn => hΛ_of_neg hn) (span V) rfl (eCM_cardH hl hc hph V)
      (eHBH hl hc hph) (eHCH hl hc hph)
  · exact natR_det_ne d hΛ (eHBH hl hc hph) (eHCH hl hc hph) _
  · exact natS_det_ne d hΛ (eHBH hl hc hph) (eHCH hl hc hph) _

end Records

end SkewRibbonRecognition
