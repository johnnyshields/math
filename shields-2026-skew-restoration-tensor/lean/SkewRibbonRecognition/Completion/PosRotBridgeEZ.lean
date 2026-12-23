-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosRotBridgeEZ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosRotBridgeEZ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosRotBridgeEZ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosRotBridgeRefl
import SkewRibbonRecognition.Completion.PosRecordProp
import SkewRibbonRecognition.Completion.SelfEmptyInst
import SkewRibbonRecognition.Completion.SelfEmptyPsi
import SkewRibbonRecognition.Completion.SourceReductionBridgeENonzero

/-!
# The Schur complement of the source's bordered matrix is `Φ_0 · ψ(JT(X_V, Y_V))`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width" (`posEZ_eq_psi`, the positive analogue of `eZ_eq_psi`): with the chart `(g, q)`
of `H P = Q` over `Frac Λ`, `φ_j = q_{s,j} / q_{s,0}`, the Schur complement of the native block over
the ports `r x + s`, `r y + t` is `q_{s,0} · ψ(JT(X_V, Y_V))` reindexed by the ports.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix Finset

section EZ

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram}

include hl hc hph hW

set_option maxHeartbeats 3200000 in
theorem posEZ_eq_psi (hRef : μ.rotate.EquivTranslate μ) (hV : IsConnectedSkew V) {Lv : ℕ}
    (hLv : span V + 2 ≤ Lv) {g q : ℕ → ℕ → FractionRing Lambda}
    (hrec : ChartRecurrenceP μ.period.toNat Lv t.toNat (posC0 μ t) (posB0 μ)
      (fun n => hΛK n) g q) (hq0 : q s.toNat 0 ≠ 0) :
    schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
        (eCM_card hl hc hph hW V))
      (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
      (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V) (portXs V) s)
      (natH hΛ μ.period (portXs V) (portYs V) s t) =
    (posZmat (chartPhi (posPhi q s.toNat)) (q s.toNat 0) (cellProfile V).2).submatrix
      (portEquiv V) (portEquiv V) := by
  classical
  obtain ⟨u, hu⟩ := hRef
  have hEu : μ.E = translate u (rotate μ.E) := by
    have := congrArg MarkedInner.E hu
    rw [← MarkedInner.translate_eq_translateBy, MarkedInner.translate_E,
      MarkedInner.rotate_E] at this
    exact this
  obtain ⟨hr, hsp⟩ := period_span hl
  have hrn : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hst := pos_s_add_t hl hc hph hW hEu
  have hd := ordinaryNativeData hl hc hph hW
  obtain ⟨hBf, hCf, hcard⟩ := posB0_facts hl hc hph hW
  have hsn : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htn : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hvn : ((μ.width : ℕ) : ℤ) = μ.width := rfl
  have hst' : s.toNat + t.toNat = μ.width := by omega
  -- the native block in the `Hl` form
  have hNeq : natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V) =
      jtMat (Hl (fun n : ℕ => hΛK n)) (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V) := by
    unfold natN
    congr 1
    exact hΛ_eq_Hl
  have hdetne : (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
      (eCM_card hl hc hph hW V)).det ≠ 0 :=
    nat_det_ne (ordinaryNativeData hl hc hph hW) hΛ (fun _ hn => hΛ_of_neg hn) (span V) rfl
      (eCM_card hl hc hph hW V) (ordinary_B_ne_zero hl hc hph hW) (ordinary_C_ne_zero hl hc hph hW)
  have hN : IsUnit (jtMat (Hl (fun n : ℕ => hΛK n)) (eIM μ V) (eCM μ t V) rfl
      (eCM_card hl hc hph hW V)).det := by
    rw [← hNeq]; exact isUnit_iff_ne_zero.2 hdetne
  have hpt : ∀ m : ℤ, hΛ m = Hl (fun n : ℕ => hΛK (n : ℤ)) m := fun m => congrFun hΛ_eq_Hl m
  have hMr : span V ≤ span V := le_rfl
  -- the key entry identity
  have key := fun (x y : Fin (betaX V).card) => pos_schur_chart
    (r := μ.period.toNat) (M := span V) (k := (eIM μ V).card) (v := μ.width) (s := s.toNat)
    (t := t.toNat) (R := eIM μ V) (Cl := eCM μ t V) (B0 := posB0 μ) (C0 := posC0 μ t)
    (h := fun n : ℕ => hΛK (n : ℤ)) (g := g) (q := q) (K := μ.period.toNat * span V + μ.width + 1)
    (Ntop := μ.period.toNat * span V + μ.width) (by omega) (by have := hd.hv; omega) hst' hCf
    (fun b hb => (hBf b hb).2)
    (pos_hBC hl hc hph hW hEu) (pos_hCB hl hc hph hW hEu)
    (mem_eIM_pos hl hc hph hW V) (mem_eCM_pos hl hc hph hW V) rfl (eCM_card hl hc hph hW V)
    (xv := portXs V) (yv := portYs V) le_rfl le_rfl
    (fun N hN => by
      refine posZ_eq_qSz (L := Lv) (by omega) hrec ?_ ?_
      · have h1 : μ.period.toNat * (Lv + 1) ≥ μ.period.toNat * (span V + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : μ.period.toNat * (span V + 2) = μ.period.toNat * span V + 2 * μ.period.toNat := by
          ring
        have : μ.width < μ.period.toNat := by have := hd.hv; omega
        omega
      · have : N / μ.period.toNat ≤ N := Nat.div_le_self _ _
        omega)
    (by rw [← hNeq]; exact isUnit_iff_ne_zero.2 hdetne) x y (portXs_le hV x)
    (by have := hd.hv; omega) (pos_s_not_B0 hl hc hph hW)
  have hΦ : chartPhi (posPhi q s.toNat) 0 = 1 := by simp [chartPhi]
  have hL : schurZ (natN hΛ μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) (span V) rfl
        (eCM_card hl hc hph hW V))
      (natQ0 hΛ μ.period (cutBp μ) (cutBm μ) (span V) rfl (portYs V) t)
      (natP hΛ μ.period (cutCp μ t) (cutCm μ) (span V) (eCM_card hl hc hph hW V) (portXs V) s)
      (natH hΛ μ.period (portXs V) (portYs V) s t) =
      schurZ (jtMat (Hl (fun n : ℕ => hΛK (n : ℤ))) (eIM μ V) (eCM μ t V) rfl
          (eCM_card hl hc hph hW V))
        (Matrix.of fun (a : Fin (eIM μ V).card) (y : Fin (betaX V).card) =>
          Hl (fun n : ℕ => hΛK (n : ℤ)) ((eIM μ V).orderEmbOfFin rfl a -
            (μ.period * (portYs V y : ℤ) + t)))
        (Matrix.of fun (x : Fin (betaX V).card) (b : Fin (eIM μ V).card) =>
          Hl (fun n : ℕ => hΛK (n : ℤ)) (μ.period * (portXs V x : ℤ) + s -
            (eCM μ t V).orderEmbOfFin (eCM_card hl hc hph hW V) b))
        (Matrix.of fun (x y : Fin (betaX V).card) =>
          Hl (fun n : ℕ => hΛK (n : ℤ)) (μ.period * (portXs V x : ℤ) + s -
            (μ.period * (portYs V y : ℤ) + t))) := by
    rw [hNeq]
    unfold natQ0 natP natH
    simp only [hpt]
  rw [hL]
  ext x y
  have k := key x y
  rw [hrn, hsn, htn] at k
  rw [k]
  simp only [Matrix.submatrix_apply]
  rw [posZmat_apply _ hΦ]
  change _ = _ * Hl _ ((cellProfile V).2.xi (portPerm V x) - (cellProfile V).2.zeta (portPerm V y))
  rw [← portXs_eq_xi hV x, ← portYs_eq_zeta hV y]
  by_cases hyx : portYs V y ≤ portXs V x
  · rw [if_pos hyx]
    simp only [Hl]
    rw [if_neg (by omega)]
    have : (((portXs V x : ℤ) - portYs V y).toNat) = portXs V x - portYs V y := by omega
    rw [this]
    by_cases hz : portXs V x - portYs V y = 0
    · rw [hz]; simp [chartPhi, posPhi]
    · simp only [chartPhi, hz, if_false, posPhi]
      field_simp
  · rw [if_neg hyx]
    simp only [Hl]
    rw [if_pos (by omega), mul_zero]

end EZ

end SkewRibbonRecognition
