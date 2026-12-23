-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosCap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosCap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosCap.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosAssembleTrans
import SkewRibbonRecognition.Completion.PosRecordProp

/-!
# The cap column

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width" (`rt:self-global-records`): the cap `Z` of the actual cap
`JT(X_W ∖ {v}, Y_W ∖ {t})` is the column supported on `Y_W ∖ {t}` with `[H Z]_b = [b = s]` for
`b ∈ X_W ∖ {v}`, and `Z = 0` when `s = v`.  It has the form `Z_k = ZN_k / C_{vt}` with `ZN_k` in the
subring of the letters `h_1, …, h_{v-1}`, where `C_{vt}` is the cofactor of the marked part
(`pos_cap_exists`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset Matrix

section Cap

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

set_option maxHeartbeats 3200000 in
theorem pos_cap_exists :
    ∃ ZN : ℕ → Lambda, (∀ k, ZN k ∈ lowLetters (μ.width - 1)) ∧
      (∀ k, ZN k ≠ 0 → k ∈ posC0 μ t ∧ k < μ.width) ∧
      ∀ b ∈ (betaX μ.W).erase (μ.width : ℤ),
        ∑ k ∈ range μ.width, hΛ (b - k) * (algebraMap Lambda (FractionRing Lambda) (ZN k) /
          algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W μ.width t)) =
          if b = s then 1 else 0 := by
  classical
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  by_cases hsvv : s = μ.width
  · refine ⟨fun _ => 0, fun _ => Subalgebra.zero_mem _, fun k hk => absurd rfl hk, ?_⟩
    intro b hb
    have hbv := (Finset.mem_erase.1 hb).1
    rw [if_neg (by omega)]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp
  · have hsv' : s < μ.width := by omega
    have hWc := pivot_connected_W hl hc hph hW
    have hBX := pivot_betaX_W hl hc hph hW
    have hBY := pivot_betaY_W hl hc hph hW
    set P := (cellProfile μ.W).2 with hP
    have hxi0 : P.xi 0 = μ.width := by
      have h1 : (span μ.W : ℤ) = P.xi 0 := Comparison.span_eq_xi_zero hWc
      have hsp : (span μ.W : ℤ) = μ.width := rfl
      omega
    have hsX : s ∈ betaX μ.W := by rw [hBX]; exact Finset.mem_insert_self _ _
    have htY : t ∈ betaY μ.W := by rw [hBY]; exact Finset.mem_insert_self _ _
    obtain ⟨is, his⟩ := Endpoints.mem_betaX_iff.1 hsX
    obtain ⟨jt, hjt⟩ := Endpoints.mem_betaY_iff.1 htY
    have his0 : is ≠ 0 := by
      rintro rfl
      rw [hxi0] at his; omega
    obtain ⟨is', rfl⟩ := Fin.exists_succ_eq.2 his0
    let J : Matrix _ _ Lambda := Comparison.jtMatrix P 0
    let M' : Matrix _ _ Lambda := J.submatrix Fin.succ jt.succAbove
    have hent : ∀ a b, M' a b = hh (P.xi a.succ - P.zeta (jt.succAbove b)) := fun a b => by
      change hh (0 + P.xi a.succ - P.zeta (jt.succAbove b)) = _
      rw [zero_add]
    have hxlt : ∀ a : Fin _, P.xi a.succ ≤ μ.width - 1 := fun a => by
      have := P.xi_strictAnti (Fin.succ_pos a)
      omega
    have hz0 : ∀ j, 0 ≤ P.zeta j := fun j => by
      have := P.zeta_strictAnti.antitone (Fin.le_last j)
      rw [P.zeta_last] at this; exact this
    -- the cap cofactor is `± det M'`
    have hDadj : diagramAdj μ.W μ.width t =
        (-1) ^ (jt : ℕ) * M'.det := by
      have e1 : diagramAdj μ.W μ.width t = keyedAdj P (P.xi 0) (P.zeta jt) := by
        rw [hxi0, hjt]; rfl
      rw [e1, keyedAdj_xi_zeta, adjugate_fin_succ_eq_det_submatrix]
      simp only [Fin.val_zero, zero_add]
      rfl
    have hDne : diagramAdj μ.W μ.width t ≠ 0 := (pos_cap_ne_zero hl hc hph hW).1
    have hdet0 : M'.det ≠ 0 := fun h => hDne (by rw [hDadj, h, mul_zero])
    set ε : Lambda := (-1) ^ (jt : ℕ) with hε
    have hεε : ε * ε = 1 := by
      rw [hε, ← mul_pow]; simp
    have hεm : ε ∈ lowLetters (μ.width - 1) := (lowLetters _).pow_mem
      ((lowLetters _).neg_mem (Subalgebra.one_mem _)) _
    let e : Fin _ → Lambda := Pi.single is' 1
    let Nv : Fin _ → Lambda := (Matrix.adjugate M').mulVec e
    have hNvmem : ∀ j, Nv j ∈ lowLetters (μ.width - 1) := fun j => by
      have : Nv j = Matrix.adjugate M' j is' := by
        simp only [Nv, e, Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [Finset.sum_eq_single is']
        · simp
        · intro i _ hne; simp [hne]
        · intro hn; exact absurd (Finset.mem_univ _) hn
      rw [this]
      refine adjugate_entry_mem _ (fun a b => ?_) _ _
      rw [hent]
      exact hh_mem_lowLetters (by have := hxlt a; have := hz0 (jt.succAbove b); omega)
    have hzinj : Function.Injective (fun j => P.zeta (jt.succAbove j)) := fun a b hab =>
      Fin.succAbove_right_injective (P.zeta_strictAnti.injective hab)
    let ZN : ℕ → Lambda := fun k =>
      if h : ∃ j, P.zeta (jt.succAbove j) = (k : ℤ) then ε * Nv h.choose else 0
    have hZNat : ∀ j, ZN (P.zeta (jt.succAbove j)).toNat = ε * Nv j := by
      intro j
      have hex : ∃ j', P.zeta (jt.succAbove j') = ((P.zeta (jt.succAbove j)).toNat : ℤ) :=
        ⟨j, (Int.toNat_of_nonneg (hz0 _)).symm⟩
      simp only [ZN]
      rw [dif_pos hex]
      have := hzinj (hex.choose_spec.trans (Int.toNat_of_nonneg (hz0 _)))
      rw [this]
    have hZNnot : ∀ k : ℕ, ¬ (∃ j, P.zeta (jt.succAbove j) = (k : ℤ)) → ZN k = 0 := fun k h => by
      simp only [ZN]; rw [dif_neg h]
    refine ⟨ZN, fun k => ?_, fun k hk => ?_, fun b hb => ?_⟩
    · by_cases h : ∃ j, P.zeta (jt.succAbove j) = (k : ℤ)
      · simp only [ZN]; rw [dif_pos h]
        exact (lowLetters _).mul_mem hεm (hNvmem _)
      · rw [hZNnot k h]; exact Subalgebra.zero_mem _
    · by_cases h : ∃ j, P.zeta (jt.succAbove j) = (k : ℤ)
      · obtain ⟨j, hj⟩ := h
        have hkY : (k : ℤ) ∈ betaY μ.W := Endpoints.mem_betaY_iff.2 ⟨_, hj⟩
        have hkt : (k : ℤ) ≠ t := by
          rw [← hj, ← hjt]
          intro h'
          exact Fin.succAbove_ne jt j (P.zeta_strictAnti.injective h')
        have hkv : (k : ℤ) < μ.width := by
          have := ((mem_betaY_iff_Yw hWc _).1 hkY).2.1
          have hsp : (span μ.W : ℤ) = μ.width := rfl
          omega
        have hkcp : (k : ℤ) ∈ cutCp μ t := by
          rw [hBY] at hkY
          rcases Finset.mem_insert.1 hkY with h | h
          · exact absurd h hkt
          · exact h
        refine ⟨?_, by omega⟩
        exact Finset.mem_image.2 ⟨(k : ℤ), Finset.mem_union_left _ hkcp, by simp⟩
      · exact absurd (hZNnot k h) hk
    · obtain ⟨hbv, hbX⟩ := Finset.mem_erase.1 hb
      obtain ⟨a, ha⟩ := Endpoints.mem_betaX_iff.1 hbX
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [hxi0] at ha; exact hbv ha.symm
      obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.2 ha0
      have hY : ∀ j, (P.zeta (jt.succAbove j)).toNat < μ.width := fun j => by
        have hkY : P.zeta (jt.succAbove j) ∈ betaY μ.W := Endpoints.mem_betaY_iff.2 ⟨_, rfl⟩
        have := ((mem_betaY_iff_Yw hWc _).1 hkY).2.1
        have hsp : (span μ.W : ℤ) = μ.width := rfl
        have := hz0 (jt.succAbove j)
        omega
      have hinjN : Function.Injective (fun j => (P.zeta (jt.succAbove j)).toNat) := fun x y hxy => by
        apply hzinj
        have hxy' : (P.zeta (jt.succAbove x)).toNat = (P.zeta (jt.succAbove y)).toNat := hxy
        have := hz0 (jt.succAbove x); have := hz0 (jt.succAbove y)
        show P.zeta (jt.succAbove x) = P.zeta (jt.succAbove y)
        omega
      set F : ℕ → FractionRing Lambda := fun k => hΛ (P.xi a'.succ - k) *
        (algebraMap Lambda (FractionRing Lambda) (ZN k) /
          algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W μ.width t)) with hF
      have hsumT : ∑ k ∈ range μ.width, F k =
          ∑ j, F (P.zeta (jt.succAbove j)).toNat := by
        rw [← ha] at *
        rw [← Finset.sum_image (f := F) (fun x _ y _ hxy => hinjN hxy)]
        symm
        refine Finset.sum_subset ?_ ?_
        · intro k hk
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
          exact Finset.mem_range.2 (hY j)
        · intro k _ hkT
          have : ZN k = 0 := by
            apply hZNnot
            rintro ⟨j, hj⟩
            apply hkT
            refine Finset.mem_image.2 ⟨j, Finset.mem_univ _, ?_⟩
            have := hz0 (jt.succAbove j)
            omega
          simp [hF, this]
      have hterm : ∀ j, F (P.zeta (jt.succAbove j)).toNat =
          algebraMap Lambda (FractionRing Lambda) (M' a' j) *
            (algebraMap Lambda (FractionRing Lambda) (ε * Nv j) /
              algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W μ.width t)) := by
        intro j
        simp only [hF]
        rw [hZNat, hent, Int.toNat_of_nonneg (hz0 _)]
        rfl
      rw [← ha, hsumT]
      simp only [hterm]
      have hmv : (M'.mulVec Nv) a' = M'.det * e a' := by
        have h1 : M'.mulVec Nv = M'.det • e := by
          simp only [Nv, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
            Matrix.one_mulVec]
        rw [h1]; simp
      have hsum2 : ∑ j, algebraMap Lambda (FractionRing Lambda) (M' a' j) *
          (algebraMap Lambda (FractionRing Lambda) (ε * Nv j) /
            algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W μ.width t)) =
          algebraMap Lambda (FractionRing Lambda) (ε * ((M'.mulVec Nv) a')) /
            algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W μ.width t) := by
        simp only [Matrix.mulVec, dotProduct, map_mul, map_sum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum2, hmv]
      have hDK : algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W μ.width t) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).2 hDne
      by_cases hae : a' = is'
      · subst hae
        rw [if_pos (by rw [his]), show e a' = 1 by simp [e]]
        rw [mul_one, show ε * M'.det = diagramAdj μ.W μ.width t from by
          rw [hDadj]]
        exact div_self hDK
      · rw [if_neg (by
          intro h; apply hae
          exact Fin.succ_injective _ (P.xi_strictAnti.injective (h.trans his.symm))),
          show e a' = 0 by simp [e, hae]]
        simp

end Cap

end SkewRibbonRecognition
