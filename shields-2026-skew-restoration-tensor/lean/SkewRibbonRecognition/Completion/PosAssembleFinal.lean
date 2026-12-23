-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosAssembleFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosAssembleFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosAssembleFinal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosAssembleCore
import SkewRibbonRecognition.Completion.PosAssembleTrans
import SkewRibbonRecognition.Completion.PosEndpoint

/-!
# The positive reader from the record identity

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": `SelfInnerReaderPositive` follows from `PosRecordIdentity` (the records in
chart language) and `PosLowValues` (the Cramer values of the level-zero coordinates), by the
reader pair (`pos_reader_pair`), the extractions (`pos_core`) and the endpoint product
(`endpointProductEq_of_psi`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison Finset

theorem selfInnerReaderPositive_of_records (hRec : PosRecordIdentity) (hLow : PosLowValues) :
    SelfInnerReaderPositive := by
  classical
  intro L hRef hW hc hvw hG hNR
  have hl := L.legal
  obtain ⟨s, t, hph⟩ := (show L.μ.IsLegalNonempty from ⟨hl, hW⟩).exists_phases
  have hNF : ¬ FullShift L s := fun h => hNR (Or.inr ⟨hW, s, t, hph, h⟩)
  obtain ⟨d, c0, hd, hdN, hcN, hdiv⟩ := pos_reader_pair L hRef hW hc hph hNF
  obtain ⟨hper, hsp⟩ := period_span hl
  have hrn : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hdN' := ordinaryNativeData hl hc hph hW
  obtain ⟨hBf, hCf, -⟩ := posB0_facts hl hc hph hW
  have hwr : (L.w : ℤ) < L.μ.period := L.w_lt
  have hWc := pivot_connected_W hl hc hph hW
  set M := span L.V with hM
  have hLv : 2 * M + 1 ≤ 2 * M + 1 := le_rfl
  obtain ⟨g, q, hrec, hπ, hind⟩ := pos_lambda_chart hl hc hph hW (2 * M + 1)
  obtain ⟨Nf, Df, ZN, hNf, hDf, hDf0, hZN, hZsupp, hrel⟩ :=
    hRec L hRef hW hc hvw hG hph (2 * M + 1) le_rfl g q hrec
  obtain ⟨⟨ρ0, hρ0, hq0⟩, hg0⟩ := hLow L hRef hW hc hph (2 * M + 1) g q hrec
  have htY : t ∈ betaY L.μ.W := by
    rw [pivot_betaY_W hl hc hph hW]; exact Finset.mem_insert_self _ _
  have hcof := pos_cofactor_ne_zero hl hc hph hW htY
  have hcap := pos_cap_ne_zero hl hc hph hW
  have hspan' : ∀ x y : ℤ, diagramAdj L.V' x y ∈ lowLetters M := fun x y => by
    have := diagramAdj_mem L.connV' x y
    rwa [← L.span_eq] at this
  have hspanV : ∀ x y : ℤ, diagramAdj L.V x y ∈ lowLetters M := fun x y =>
    diagramAdj_mem L.connV x y
  have hres := pos_core (r := L.μ.period.toNat) (v := L.μ.width) (t := t.toNat) (s := s.toNat)
    (w := L.w) (M := M) (Lv := 2 * M + 1) (B0 := posB0 L.μ) (C0 := posC0 L.μ t)
    (by omega) (by omega) hvw (by omega) (by omega) (by omega) (by omega)
    (pos_s_not_B0 hl hc hph hW) (pos_t_not_C0 hl hc hph hW) hCf hBf le_rfl hrec hπ hind
    (posDeltaAB L.V L.V') (posDeltaSum L.V L.V')
    (fun i j => (lowLetters M).sub_mem ((lowLetters M).mul_mem (hspanV _ _) (hspanV _ _))
      ((lowLetters M).mul_mem (hspan' _ _) (hspan' _ _)))
    (fun i => (lowLetters M).sub_mem ((lowLetters M).add_mem (hspanV _ _) (hspanV _ _))
      ((lowLetters M).add_mem (hspan' _ _) (hspan' _ _)))
    Nf Df hNf hDf hDf0 ZN hZN hZsupp (diagramAdj L.μ.W L.μ.width t)
    (diagramAdj_mem hWc _ _) hcap.1 hrel
    (cellSchur L.μ.W) (diagramAdj L.μ.W s t) (fun c => diagramAdj L.μ.W s (c : ℤ))
    (pos_A_prime hl hc hph hW) (cellSchur_mem_lowLetters hWc) (diagramAdj_mem hWc _ _)
    (fun c => diagramAdj_mem hWc _ _) hcof.1
    (fun c hcC hcv => (pos_cofactor_ne_zero hl hc hph hW
      (posC0_le_mem_betaY_W hl hc hph hW hcC (by exact_mod_cast hcv))).2)
    hcap.2 ⟨ρ0, hρ0, hq0⟩
    (fun c hcC hcv => hg0 c hcC (by exact_mod_cast hcv))
    d c0 (by omega)
    (fun h => hdN (posB0_sub_native hl hc hph hW h))
    (fun h => hdN (h ▸ Finset.mem_insert_self _ _))
    (native_col_cases hl hc hph hW hcN) (by rw [hrn]; exact hdiv)
  obtain ⟨hAI, hext⟩ := hres
  exact endpointProductEq_of_psi L.connV L.connV' L.span_eq (posPhi q s.toNat) hAI
    (fun K hK => hext K hK)

end SkewRibbonRecognition
