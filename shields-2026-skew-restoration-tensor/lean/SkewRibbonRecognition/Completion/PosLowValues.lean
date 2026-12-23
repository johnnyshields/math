-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosLowValues.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosLowValues.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosLowValues.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosAssembleTrans
import SkewRibbonRecognition.Completion.PosRecordProp
import SkewRibbonRecognition.Completion.PosPiCoord
import SkewRibbonRecognition.Completion.SourceReductionBridgeEAdj

/-!
# The low values of the positive chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width" (`rt:self-low-values`): the level-zero equations of the chart say that the
column vector `u` of `P` over `Y_W` satisfies `J u = Φ_0 e_s`, where `J` is the Jacobi--Trudi matrix
of the marked part `W`, so Cramer's rule gives `Φ_0 = A / C_{st}` and `g_{c,0} = - C_{sc} / C_{st}`
(`posLowValues`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison Finset

/-- **The level-zero value of the series at a row `a < r`.** -/
theorem pos_row_value {K : Type} [Field K] [Algebra ℚ K] {r t : ℕ} {h : ℕ → K} (hl : ℤ → K)
    (hl_nat : ∀ n : ℕ, hl n = h n) (hl_neg : ∀ n : ℤ, n < 0 → hl n = 0) {C : Finset ℤ}
    (hC0 : ∀ y ∈ C, 0 ≤ y) {B0 : Finset ℕ} {g q : ℕ → ℕ → K}
    (hrec : ChartRecurrenceP r 0 t (C.image Int.toNat) B0 h g q) {a : ℤ} (ha0 : 0 ≤ a)
    (har : a < r) :
    hl (a - t) - ∑ e ∈ C, hl (a - e) * g e.toNat 0 =
      if a.toNat ∈ B0 then 0 else q a.toNat 0 := by
  classical
  have hn : a.toNat < r := by omega
  have hmod : a.toNat % r = a.toNat := Nat.mod_eq_of_lt hn
  have hdiv : a.toNat / r = 0 := Nat.div_eq_of_lt hn
  have := hrec a.toNat (by
    have : a.toNat ≤ r - 1 := by omega
    simpa using this)
  rw [hmod, hdiv] at this
  unfold posS at this
  rw [hdiv] at this
  simp only [zero_add, Finset.sum_range_one, zero_mul, add_zero] at this
  have hinj : Set.InjOn Int.toNat (C : Set ℤ) := fun x hx y hy hxy => by
    have := hC0 x hx; have := hC0 y hy; omega
  rw [Finset.sum_image hinj] at this
  have e1 : Hl h ((a.toNat : ℤ) - t) = hl (a - t) := by
    unfold Hl
    split_ifs with h1
    · rw [hl_neg _ (by omega)]
    · have : a - t = ((a.toNat - t : ℤ).toNat : ℤ) := by omega
      rw [this, hl_nat]
  rw [e1] at this
  have e2 : ∀ e ∈ C, (if e.toNat ≤ a.toNat then g e.toNat 0 * h (a.toNat - e.toNat) else 0)
      = hl (a - e) * g e.toNat 0 := by
    intro e he
    have := hC0 e he
    by_cases hle : e ≤ a
    · rw [if_pos (by omega), show a - e = (((a - e).toNat : ℕ) : ℤ) by omega, hl_nat]
      have : (a - e).toNat = a.toNat - e.toNat := by omega
      rw [this]; ring
    · rw [if_neg (by omega), hl_neg _ (by omega)]; ring
  rw [Finset.sum_congr rfl e2] at this
  exact this

section Low

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

set_option maxHeartbeats 3200000 in
/-- **Cramer on the level-zero system.** -/
theorem posLow_core {Lv : ℕ} {g q : ℕ → ℕ → FractionRing Lambda}
    (hrec : ChartRecurrenceP μ.period.toNat Lv t.toNat (posC0 μ t) (posB0 μ)
      (fun n => hΛK n) g q) :
    algebraMap Lambda (FractionRing Lambda) (cellSchur μ.W) =
        q s.toNat 0 * algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W s t) ∧
      ∀ c ∈ posC0 μ t, (c : ℤ) ≤ μ.width →
        algebraMap Lambda (FractionRing Lambda) (cellSchur μ.W) * (-g c 0) =
          q s.toNat 0 * algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W s c) := by
  classical
  obtain ⟨hper, hsp⟩ := period_span hl
  have hrn : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hd' := ordinaryNativeData hl hc hph hW
  have hE := hl.1.1
  have hWc := pivot_connected_W hl hc hph hW
  have hBX := pivot_betaX_W hl hc hph hW
  have hBY := pivot_betaY_W hl hc hph hW
  have hrec0 : ChartRecurrenceP μ.period.toNat 0 t.toNat (posC0 μ t) (posB0 μ)
      (fun n => hΛK n) g q := hrec.mono (Nat.zero_le Lv)
  set P := (cellProfile μ.W).2 with hP
  have hCnn : ∀ y ∈ cutCp μ t ∪ cutCm μ, 0 ≤ y := fun y hy => by
    rcases Finset.mem_union.1 hy with h | h <;>
      exact ((mem_betaY_iff_Yw hE y).1 (Finset.mem_filter.1 h).1).1
  have htnot : t ∉ cutCp μ t := fun h => (Finset.mem_filter.1 h).2.2 rfl
  -- the column vector of `P` over `Y_W`
  let u : Fin _ → FractionRing Lambda := fun j =>
    if P.zeta j = t then 1 else -g (P.zeta j).toNat 0
  have hrow : ∀ i, ∑ j, hΛ (P.xi i - P.zeta j) * u j =
      if P.xi i = s then q s.toNat 0 else 0 := by
    intro i
    have hxX : P.xi i ∈ betaX μ.W := Endpoints.mem_betaX_iff.2 ⟨i, rfl⟩
    have hx1 : 1 ≤ P.xi i := ((mem_betaX_iff_Xw hWc _).1 hxX).1
    have hxv : P.xi i ≤ μ.width := by
      rw [hBX] at hxX
      rcases Finset.mem_insert.1 hxX with h | h
      · omega
      · exact (hd'.hp _ h).2
    -- the sum over the columns of `Y_W`
    have hsumY : ∑ j, hΛ (P.xi i - P.zeta j) * u j =
        ∑ y ∈ betaY μ.W, hΛ (P.xi i - y) * (if y = t then 1 else -g y.toNat 0) := by
      have : betaY μ.W = Finset.univ.image P.zeta := rfl
      rw [this, Finset.sum_image (fun a _ b _ hab => P.zeta_strictAnti.injective hab)]
    rw [hsumY, hBY, Finset.sum_insert htnot, if_pos rfl, mul_one]
    have hcp : ∑ c ∈ cutCp μ t, hΛ (P.xi i - c) * (if c = t then 1 else -g c.toNat 0) =
        -∑ c ∈ cutCp μ t, hΛ (P.xi i - c) * g c.toNat 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c hc' => ?_
      rw [if_neg (fun h => (Finset.mem_filter.1 hc').2.2 h)]; ring
    rw [hcp]
    -- the chart value at the row
    have hval := pos_row_value (r := μ.period.toNat) (t := t.toNat) hΛ
      (fun n => by simp [hΛ, hΛK]) (fun n hn => hΛ_of_neg hn)
      (C := cutCp μ t ∪ cutCm μ) hCnn (B0 := posB0 μ) (h := fun n => hΛK n) hrec0
      (a := P.xi i) (by omega) (by have := hd'.hv; omega)
    have ht' : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
    rw [ht'] at hval
    have hcm0 : ∑ e ∈ cutCm μ, hΛ (P.xi i - e) * g e.toNat 0 = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      rw [hΛ_of_neg (by have := (hd'.hm' e he).1; omega), zero_mul]
    have hdisj : Disjoint (cutCp μ t) (cutCm μ) := Finset.disjoint_left.2 fun x hx hx' => by
      have := (hd'.hp' x hx).2; have := (hd'.hm' x hx').1; omega
    rw [Finset.sum_union hdisj, hcm0, add_zero] at hval
    have hcore : hΛ (P.xi i - t) + -∑ c ∈ cutCp μ t, hΛ (P.xi i - c) * g c.toNat 0 =
        if (P.xi i).toNat ∈ posB0 μ then 0 else q (P.xi i).toNat 0 := by
      rw [← hval]; ring
    rw [hcore]
    by_cases hxs : P.xi i = s
    · rw [if_pos hxs, if_neg]
      · rw [hxs]
      · rw [hxs]; exact pos_s_not_B0 hl hc hph hW
    · rw [if_neg hxs, if_pos]
      have hxB : P.xi i ∈ cutBp μ := by
        rw [hBX] at hxX
        rcases Finset.mem_insert.1 hxX with h | h
        · exact absurd h hxs
        · exact h
      exact (posB0_mem_iff hl hc hph hW _).2 ⟨P.xi i, Finset.mem_union_left _ hxB, rfl⟩
  -- Cramer's rule
  let JK : Matrix (Fin _) (Fin _) (FractionRing Lambda) :=
    (Comparison.jtMatrix P 0).map (algebraMap Lambda (FractionRing Lambda))
  have hJK : ∀ i j, JK i j = hΛ (P.xi i - P.zeta j) := fun i j => by
    show algebraMap Lambda (FractionRing Lambda) (hh (0 + P.xi i - P.zeta j)) =
      hΛ (P.xi i - P.zeta j)
    rw [zero_add]; rfl
  have hdet : JK.det = algebraMap Lambda (FractionRing Lambda) (cellSchur μ.W) := by
    rw [cellSchur_of_isConnectedSkew hWc]
    unfold Profile.schur
    have e3 : Comparison.jtMatrix P 0 = Matrix.of fun a b : Fin _ => hh (P.xi a - P.zeta b) := by
      funext a b; change hh (0 + P.xi a - P.zeta b) = hh (P.xi a - P.zeta b); rw [zero_add]
    simp only [JK, e3]
    rw [RingHom.map_det]; rfl
  have hsX : s ∈ betaX μ.W := by rw [hBX]; exact Finset.mem_insert_self _ _
  obtain ⟨is, his⟩ := Endpoints.mem_betaX_iff.1 hsX
  have hmv : JK.mulVec u = fun i => if P.xi i = s then q s.toNat 0 else 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, hJK]
    exact hrow i
  have hadj : ∀ j, JK.det * u j = q s.toNat 0 *
      algebraMap Lambda (FractionRing Lambda) (keyedAdj P s (P.zeta j)) := by
    intro j
    have h1 : (Matrix.adjugate JK).mulVec (JK.mulVec u) = JK.det • u := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h1 j
    rw [hmv] at h2
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2, Finset.sum_eq_single is]
    · rw [if_pos his, mul_comm]
      have : Matrix.adjugate JK j is = algebraMap Lambda (FractionRing Lambda)
          (Matrix.adjugate (Comparison.jtMatrix P 0) j is) := by
        have hm := RingHom.map_adjugate (algebraMap Lambda (FractionRing Lambda))
          (Comparison.jtMatrix P 0)
        exact (congrFun (congrFun hm j) is).symm
      rw [this, ← keyedAdj_xi_zeta, his]
    · intro i _ hne
      rw [if_neg, mul_zero]
      intro hxi
      exact hne (P.xi_strictAnti.injective (hxi.trans his.symm))
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have htY : t ∈ betaY μ.W := by rw [hBY]; exact Finset.mem_insert_self _ _
  obtain ⟨jt, hjt⟩ := Endpoints.mem_betaY_iff.1 htY
  refine ⟨?_, fun c hcC hcv => ?_⟩
  · have := hadj jt
    simp only [u] at this
    rw [if_pos hjt, mul_one, hdet, hjt] at this
    exact this
  · obtain ⟨jc, hjc⟩ := Endpoints.mem_betaY_iff.1 (posC0_le_mem_betaY_W hl hc hph hW hcC hcv)
    have hne : P.zeta jc ≠ t := by
      rw [hjc]
      intro h
      apply pos_t_not_C0 hl hc hph hW
      have : c = t.toNat := by omega
      rw [← this]; exact hcC
    have := hadj jc
    simp only [u, if_neg hne, hdet] at this
    rw [hjc] at this
    rw [mul_neg]
    simpa [diagramAdj] using this

end Low

/-- **The low values.** -/
theorem posLowValues : PosLowValues := by
  intro L _ hW hc s t hph Lv g q hrec
  have hl := L.legal
  obtain ⟨h1, h2⟩ := posLow_core hl hc hph hW hrec
  have htY : t ∈ betaY L.μ.W := by
    rw [pivot_betaY_W hl hc hph hW]; exact Finset.mem_insert_self _ _
  have hBne := (pos_cofactor_ne_zero hl hc hph hW htY).1
  have hAne : cellSchur L.μ.W ≠ 0 := (pos_A_prime hl hc hph hW).ne_zero
  have hBK : algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W s t) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).2 hBne
  have hAK : algebraMap Lambda (FractionRing Lambda) (cellSchur L.μ.W) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).2 hAne
  have hq : q s.toNat 0 = algebraMap Lambda (FractionRing Lambda) (cellSchur L.μ.W) /
      algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W s t) := by
    rw [eq_div_iff hBK, h1]
  refine ⟨⟨1, one_ne_zero, by rw [hq, map_one, one_mul]⟩, fun c hcC hcv => ⟨-1, by norm_num, ?_⟩⟩
  have h3 := h2 c hcC hcv
  rw [hq] at h3
  rw [map_neg, map_one, neg_one_mul, eq_neg_iff_add_eq_zero]
  have : algebraMap Lambda (FractionRing Lambda) (cellSchur L.μ.W) *
      (g c 0 + algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W s c) /
        algebraMap Lambda (FractionRing Lambda) (diagramAdj L.μ.W s t)) = 0 := by
    linear_combination (-1 : FractionRing Lambda) * h3
  exact (mul_eq_zero.1 this).resolve_left hAK

end SkewRibbonRecognition
