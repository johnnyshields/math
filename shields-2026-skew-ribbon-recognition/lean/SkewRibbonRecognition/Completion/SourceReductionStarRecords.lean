/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SourceReductionStarLabels
import SkewRibbonRecognition.Completion.SourceReductionEndRecords

/-!
# The four records of the composed source

Formalizes `rt:four-records` of `shields-2026-skew-ribbon-recognition.tex` (`rt:principal-star`,
"The actual source blocks and endpoint records") for the actual source `E = V ∘_μ J` of an
case-(a) finer, ordinary or empty, as unconditional theorems over the fraction field `K` of `Λ`.

The bordered matrix `𝐌 = [[N, Q₀], [P, H]]` built from the cuts of `J` and the ports of `V` is the
matrix of the labels of `E` (`cBordered_eq_ofLabels`), its adjugate entries are the keyed adjugate
`diagramAdj E` times the global insertion sign `cSign` (`cBordered_adjugate_eq_diagramAdj`), and the
hypotheses of the native endpoint records are discharged from the cuts: the nonzero minors
`A, B, C` (`caseA_A_ne_zero`, `caseA_B_ne_zero`, `caseA_C_ne_zero`), the cut data
(`caseANativeData`) and the ports.

* `leftRecord_c`: for a native column position `p` of the first block, the row `p` of `adj 𝐌`;
* `leftRecord_c_selected`: the same at the port of coarse position `0` when `t = 0`;
* `rightRecord_c`, `rightRecord_c_selected`: the mirrored statements for a column.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section Records

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.HasPhases s t) {V : Diagram} (hV : IsConnectedSkew V)

/-- The bordered matrix `𝐌 = [[N, Q₀], [P, H]]` of the source `E = V ∘_μ J`. -/
noncomputable def cBordered (hl : μ.IsLegal) (hc : μ.case = .a) (hph : μ.HasPhases s t)
    (V : Diagram) :
    Matrix ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card)
      ((Fin (eIM μ V).card) ⊕ Fin (betaX V).card) (FractionRing Lambda) :=
  fromBlocks (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (cCM_card hl hc hph V))
    (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
    (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (cCM_card hl hc hph V) (portXs V) s)
    (natH hΛ μ.period (portXs V) (portYs V) s t)

theorem cBordered_eq_ofLabels :
    cBordered hl hc hph V =
      Matrix.of fun a b => hΛ (eRows (μ := μ) (s := s) V a - cCols (μ := μ) (s := s) (t := t) V hl hc hph b) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [cBordered, eRows, cCols, natN, natQ0, natP, natH, jtMat]

include hl hc hph hV

/-- The insertion sign of the bordered matrix of `E`. -/
noncomputable def cSign : ℤˣ :=
  labelSign (cellProfile (μ.compose V)).2 (eRows (μ := μ) (s := s) V)
    (cCols (μ := μ) (s := s) (t := t) V hl hc hph)
    (cRows_injective hl hc hph hV) (cCols_injective hl hc hph hV)
    (cRows_image hl hc hph hV) (cCols_image hl hc hph hV)

/-- **Bordered adjugate against keyed adjugate.**  Every adjugate entry of `𝐌` is the keyed
adjugate of `E` times the insertion sign. -/
theorem cBordered_adjugate_eq_diagramAdj (a b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    adjugate (cBordered hl hc hph V) b a =
      ((cSign hl hc hph hV : ℤˣ) : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda)
          (diagramAdj (μ.compose V) (eRows (μ := μ) (s := s) V a)
            (cCols (μ := μ) (s := s) (t := t) V hl hc hph b)) := by
  have h1 := adjugate_ofLabels_eq_keyedAdj (cellProfile (μ.compose V)).2
    (eRows (μ := μ) (s := s) V) (cCols (μ := μ) (s := s) (t := t) V hl hc hph)
    (cRows_injective hl hc hph hV) (cCols_injective hl hc hph hV)
    (cRows_image hl hc hph hV) (cCols_image hl hc hph hV) a b
  have h2 := congrArg (algebraMap Lambda (FractionRing Lambda)) h1
  rw [map_mul, map_intCast] at h2
  rw [cBordered_eq_ofLabels hl hc hph]
  unfold cSign diagramAdj
  refine Eq.trans ?_ h2
  exact (congrFun (congrFun (RingHom.map_adjugate (algebraMap Lambda (FractionRing Lambda))
    (Matrix.of fun a b => hh (eRows (μ := μ) (s := s) V a -
      cCols (μ := μ) (s := s) (t := t) V hl hc hph b))) b) a).symm

/-! ### Hypotheses of the native records, discharged -/

omit hV in
theorem cHA : insG hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t 0 ≠ 0 := by
  rw [insG_zero_eq]
  exact caseA_A_ne_zero hl hc hph

/-- The common scalar `K₀ = det N η^{m-1} det 𝖱 det 𝖲` of the four records. -/
noncomputable abbrev cK0 : FractionRing Lambda :=
  (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (cCM_card hl hc hph V)).det * eEta (μ := μ) (s := s) (t := t) ^
      (Fintype.card (Fin (betaX V).card) - 1) *
    (natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)).det *
    (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V)).det

omit hV in
theorem cHyps : 0 ≤ s ∧ s ≤ (μ.width : ℤ) ∧ s ∉ cutBp μ ∧ 0 ≤ t ∧ t ≤ (μ.width : ℤ) ∧
    t ∉ cutCp μ t := by
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := caseA_phases hph
  obtain ⟨hX1, -, -, -⟩ := caseA_slots hl hc hph
  refine ⟨by omega, hsv, fun hm => ?_, ht0, by omega, fun hm => (Finset.mem_filter.1 hm).2.2 rfl⟩
  have := ((mem_betaX_iff_Xw hE s).1 (Finset.mem_filter.1 hm).1).2.2
  omega

omit hV in
theorem cHB : jtDet hΛ (cutBp μ) (cutCp μ t) ≠ 0 := caseA_B_ne_zero hl hc hph

omit hV in
theorem cHC : jtDet hΛ (cutBm μ) (cutCm μ) ≠ 0 := caseA_C_ne_zero hl hc hph

/-- **The left record of `E`, at a native flag** (`rt:four-records`, first line): for the native
column position `p` of the first block, whose column label is `0` (`t ≠ 0`), the row `p` of
the adjugate of the bordered matrix, read through the keyed adjugate of `E`, is the
five-term record `K₀ (R_W σ₀⁻¹ L E_L + η e p_N)`. -/
theorem leftRecord_c (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (i0 : Fin (cutBp μ).card) (p : Fin (eIM μ V).card) (hp : (p : ℕ) = i0)
    (hflag : (eCM μ t V).orderEmbOfFin (cCM_card hl hc hph V) p = 0)
    (a : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    ((cSign hl hc hph hV : ℤˣ) : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda)
          (diagramAdj (μ.compose V) (eRows (μ := μ) (s := s) V a) 0) =
      (cK0 hl hc hph (V := V) •
        ((Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
            if y = y0 then onePortU hΛ (caseANativeData hl hc hph).hcp t i0 *
              (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0)⁻¹ else 0) *
            adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
            ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
              borderV (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (cCM_card hl hc hph V))
                (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (cCM_card hl hc hph V)
                  (portXs V) s)) +
          (eEta (μ := μ) (s := s) (t := t) *
              (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
                (portYs V) s t).det) •
            (rowSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl p) *
              borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (cCM_card hl hc hph V)) (Fin (betaX V).card)))) () a := by
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := cHyps hl hc hph
  have hn := portXs_nonempty hV
  have key := nativeLeftRecord (caseANativeData hl hc hph) hs0 hs hsp ht0 ht htp hΛ
    (fun _ hn => hΛ_of_neg hn) (span V) (portXs V) (portYs V) (portXs_le hV) (portYs_le hV) rfl
    (cCM_card hl hc hph V) (cHB hl hc hph) (cHC hl hc hph) (cHA hl hc hph) hn y0 hy0
    (portYs_injective hV) i0 p hp
  have key2 := congrFun (congrFun key ()) a
  rw [rowSel_mul] at key2
  have hb := cBordered_adjugate_eq_diagramAdj hl hc hph hV a (Sum.inl p)
  have hcols : cCols (μ := μ) (s := s) (t := t) V hl hc hph (Sum.inl p) = 0 := by
    simpa [cCols] using hflag
  rw [hcols] at hb
  rw [← hb]
  exact key2

/-- **The left record of `E` at a selected endpoint** (`t = 0`): the flag `e₀` is the port
`y₀` itself, the one-port value is `1` and the native seed vanishes. -/
theorem leftRecord_c_selected (hzero : t = 0) (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0)
    (a : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    ((cSign hl hc hph hV : ℤˣ) : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda)
          (diagramAdj (μ.compose V) (eRows (μ := μ) (s := s) V a) 0) =
      (cK0 hl hc hph (V := V) •
        ((Matrix.of fun (_ : Unit) (y : Fin (betaX V).card) =>
            if y = y0 then
              (nativeSigma hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) 0)⁻¹ else 0) *
            adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
            ((natR hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V))⁻¹ *
              borderV (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (cCM_card hl hc hph V)) (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (cCM_card hl hc hph V)
                  (portXs V) s)))) () a := by
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := cHyps hl hc hph
  have hn := portXs_nonempty hV
  have key := nativeLeftRecord_selected (caseANativeData hl hc hph) hs0 hs hsp ht0 ht htp hΛ
    (fun _ hn => hΛ_of_neg hn) (span V) (portXs V) (portYs V) (portXs_le hV) (portYs_le hV) rfl
    (cCM_card hl hc hph V) (cHB hl hc hph) (cHC hl hc hph) (cHA hl hc hph) hn y0 hy0
  have key2 := congrFun (congrFun key ()) a
  rw [rowSel_mul] at key2
  have hb := cBordered_adjugate_eq_diagramAdj hl hc hph hV a (Sum.inr y0)
  have hcols : cCols (μ := μ) (s := s) (t := t) V hl hc hph (Sum.inr y0) = 0 := by
    simp [cCols, hy0, hzero]
  rw [hcols] at hb
  rw [← hb]
  exact key2

/-- **The right record of `E`, at a native flag** (`rt:four-records`, second line): for the native
row position `q` of the last block whose row label is `M r + v` (`s ≠ v`), the column `q` of
`adj 𝐌`, read through the keyed adjugate of `E`. -/
theorem rightRecord_c (x0 : Fin (betaX V).card) (hx0 : portXs V x0 = span V)
    (q' : Fin (cutBp μ).card) (q : Fin (eIM μ V).card)
    (hq : (q : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ)) (2 * span V)).card + q')
    (hflag : (eIM μ V).orderEmbOfFin rfl q = μ.period * (span V : ℤ) + μ.width)
    (b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    ((cSign hl hc hph hV : ℤˣ) : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda)
          (diagramAdj (μ.compose V) (μ.period * (span V : ℤ) + μ.width)
            (cCols (μ := μ) (s := s) (t := t) V hl hc hph b)) =
      (cK0 hl hc hph (V := V) •
        (borderU (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (cCM_card hl hc hph V))
            (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
            (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
            (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
              (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
                if x = x0 then onePortL hΛ (caseANativeData hl hc hph).hcp s q' *
                  (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹ else 0)) +
          (eEta (μ := μ) (s := s) (t := t) * (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t).det) •
            (borderE (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (cCM_card hl hc hph V)) (Fin (betaX V).card) *
              colSel (R := FractionRing Lambda) (n := Fin (betaX V).card) (Sum.inl q)))) b () := by
  obtain ⟨hs0, hs, hsp, ht0, ht, htp⟩ := cHyps hl hc hph
  have hn := portXs_nonempty hV
  have key := nativeRightRecord (caseANativeData hl hc hph) hs0 hs hsp ht0 ht htp hΛ
    (fun _ hn => hΛ_of_neg hn) (span V) (portXs V) (portYs V) (portXs_le hV) (portYs_le hV) rfl
    (cCM_card hl hc hph V) (cHB hl hc hph) (cHC hl hc hph) (cHA hl hc hph) hn x0 hx0
    (portXs_injective hV) q' q hq
  have key2 := congrFun (congrFun key b) ()
  rw [mul_colSel] at key2
  have hb := cBordered_adjugate_eq_diagramAdj hl hc hph hV (Sum.inl q) b
  have hrows : eRows (μ := μ) (s := s) V (Sum.inl q) = μ.period * (span V : ℤ) + μ.width := hflag
  rw [hrows] at hb
  rw [← hb]
  exact key2

/-- **The right record of `E` at a selected endpoint** (`s = v`). -/
theorem rightRecord_c_selected (hs : s = μ.width) (x0 : Fin (betaX V).card)
    (hx0 : portXs V x0 = span V) (b : (Fin (eIM μ V).card) ⊕ Fin (betaX V).card) :
    ((cSign hl hc hph hV : ℤˣ) : FractionRing Lambda) *
        algebraMap Lambda (FractionRing Lambda)
          (diagramAdj (μ.compose V) (μ.period * (span V : ℤ) + μ.width)
            (cCols (μ := μ) (s := s) (t := t) V hl hc hph b)) =
      (cK0 hl hc hph (V := V) •
        (borderU (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
                (cCM_card hl hc hph V))
            (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t) *
            (natS hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portYs V))⁻¹ *
            (adjugate (natT hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (portXs V)
              (portYs V) s t) *
              (Matrix.of fun (x : Fin (betaX V).card) (_ : Unit) =>
                if x = x0 then
                  (nativeRho hΛ (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V))⁻¹ else 0)))) b
        () := by
  obtain ⟨hs0, hs', hsp, ht0, ht, htp⟩ := cHyps hl hc hph
  have hn := portXs_nonempty hV
  have key := nativeRightRecord_selected (caseANativeData hl hc hph) hs0 hs' hsp ht0 ht htp hΛ
    (fun _ hn => hΛ_of_neg hn) (span V) (portXs V) (portYs V) (portXs_le hV) (portYs_le hV) rfl
    (cCM_card hl hc hph V) (cHB hl hc hph) (cHC hl hc hph) (cHA hl hc hph) hn x0 hx0
  have key2 := congrFun (congrFun key b) ()
  rw [mul_colSel] at key2
  have hb := cBordered_adjugate_eq_diagramAdj hl hc hph hV (Sum.inr x0) b
  have hrows : eRows (μ := μ) (s := s) V (Sum.inr x0) = μ.period * (span V : ℤ) + μ.width := by
    simp [eRows, hx0, hs]
  rw [hrows] at hb
  rw [← hb]
  exact key2

/-- The sorted flag `e₀` at a native column of the first block when `t ≠ 0`. -/
theorem cexists_flag_left (ht : t ≠ 0) :
    ∃ (i0 : Fin (cutBp μ).card) (p : Fin (eIM μ V).card), (p : ℕ) = i0 ∧
      (eCM μ t V).orderEmbOfFin (cCM_card hl hc hph V) p = 0 := by
  have hE := hl.1.1
  obtain ⟨hs0, hs, hsp, ht0, ht', htp⟩ := cHyps hl hc hph
  have h0 : (0 : ℤ) ∈ cutCp μ t :=
    Finset.mem_filter.2 ⟨zero_mem_betaY μ.E, by omega, fun h => ht h.symm⟩
  obtain ⟨i0, p, hp, -, hflag⟩ := native_flag_left (caseANativeData hl hc hph) (span V)
    rfl (cCM_card hl hc hph V) h0
  exact ⟨i0, p, hp, hflag⟩

/-- The sorted flag `e_{Mr+v}` at a native row of the last block when `s ≠ v`. -/
theorem cexists_flag_right (hs : s ≠ μ.width) :
    ∃ (q' : Fin (cutBp μ).card) (q : Fin (eIM μ V).card),
      (q : ℕ) = (chainUnion (nativeBlock μ.period (cutBp μ) (cutBm μ)) (2 * span V)).card + q' ∧
        (eIM μ V).orderEmbOfFin rfl q = μ.period * (span V : ℤ) + μ.width := by
  have hE := hl.1.1
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := caseA_phases hph
  have hv : (μ.width : ℤ) ∈ cutBp μ :=
    Finset.mem_filter.2 ⟨(mem_betaX_iff_Xw hE _).2 ⟨by omega, by omega, caseA_Xv hl hc hph (by omega)⟩, le_rfl⟩
  obtain ⟨q', q, hq, -, hflag⟩ := native_flag_right (caseANativeData hl hc hph) (span V)
    rfl hv
  exact ⟨q', q, hq, hflag⟩

/-- The scalar `K₀` of the four records is nonzero. -/
theorem cK0_ne_zero : cK0 hl hc hph (V := V) ≠ 0 := by
  have d := caseANativeData hl hc hph
  have hη : eEta (μ := μ) (s := s) (t := t) ≠ 0 := by
    unfold eEta nativeEta
    exact mul_ne_zero (pow_ne_zero _ (by simp))
      (div_ne_zero (cHA hl hc hph) (cHB hl hc hph))
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hη)) ?_) ?_
  · exact nat_det_ne d hΛ (fun _ hn => hΛ_of_neg hn) (span V) rfl (cCM_card hl hc hph V)
      (cHB hl hc hph) (cHC hl hc hph)
  · exact natR_det_ne d hΛ (cHB hl hc hph) (cHC hl hc hph) _
  · exact natS_det_ne d hΛ (cHB hl hc hph) (cHC hl hc hph) _

end Records

end SkewRibbonRecognition
