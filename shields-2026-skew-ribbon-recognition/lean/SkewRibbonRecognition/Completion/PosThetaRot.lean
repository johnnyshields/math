/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.PosCap
import SkewRibbonRecognition.Completion.PosLowValues
import SkewRibbonRecognition.Completion.PosPhaseSum
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolveStar

/-!
# The marked part of a self-reflecting finer is half-turn symmetric

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": if `μ* = μ` up to translation, the signed cofactors of the marked part satisfy
`C_{xy}(W) = C_{v-y, v-x}(W)` (`pos_adj_symm`); in particular `C_{s0} = C_{vt}` when `s + t = v`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem pos_adj_symm {μ : MarkedInner} (hl : μ.IsLegal) (hW : μ.W.Nonempty)
    (hRef : μ.rotate.EquivTranslate μ) (x y : ℤ) :
    diagramAdj μ.W x y = diagramAdj μ.W (μ.widthZ - y) (μ.widthZ - x) := by
  have hWc : IsConnectedSkew μ.W := (show μ.IsLegalNonempty from ⟨hl, hW⟩).nonemptyMark.2.1
  have hspanU : span μ.upper = μ.width := by
    change span (translate μ.v μ.W) = span μ.W
    exact span_translate _
  have hU : IsConnectedSkew μ.upper := isConnectedSkew_translate _ hWc
  have hcof : diagramAdj μ.rotate.W x y = diagramAdj μ.W (μ.widthZ - y) (μ.widthZ - x) := by
    change diagramAdj (rotate μ.upper) x y = _
    rw [diagramAdj_rotate hU, hspanU]
    change diagramAdj (translate μ.v μ.W) _ _ = _
    rw [diagramAdj_translate hWc]
    rfl
  obtain ⟨u, hu⟩ := hRef
  have hW' : μ.W = translate u μ.rotate.W := by
    have := congrArg MarkedInner.W hu
    rw [← MarkedInner.translate_eq_translateBy, MarkedInner.translate_W] at this
    exact this
  have hRc : IsConnectedSkew μ.rotate.W := isConnectedSkew_rotate hU
  rw [hW', diagramAdj_translate hRc, hcof]
  rw [← hW']

section Theta

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

set_option maxHeartbeats 3200000 in
/-- **`θ C_{vt} = - C_{st}`** for any column `Z` supported on `Y_W ∖ {t}` solving the cap system. -/
theorem pos_theta_cofactor (hsv' : s < μ.width) (Zf : ℕ → FractionRing Lambda)
    (hspec : ∀ b ∈ (betaX μ.W).erase (μ.width : ℤ),
      ∑ k ∈ Finset.range μ.width, hΛ (b - k) * Zf k = if b = s then 1 else 0)
    (hsupp : ∀ k, Zf k ≠ 0 → (k : ℤ) ∈ betaY μ.W ∧ (k : ℤ) ≠ t ∧ k < μ.width) :
    (∑ k ∈ Finset.range μ.width, hΛ (μ.width - k) * Zf k) *
        algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W μ.width t) =
      -algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W s t) := by
  classical
  have hWc := pivot_connected_W hl hc hph hW
  have hBX := pivot_betaX_W hl hc hph hW
  have hBY := pivot_betaY_W hl hc hph hW
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  set P := (cellProfile μ.W).2 with hP
  have hxi0 : P.xi 0 = μ.width := by
    have h1 : (span μ.W : ℤ) = P.xi 0 := Comparison.span_eq_xi_zero hWc
    have hsp : (span μ.W : ℤ) = μ.width := rfl
    omega
  have hsX : s ∈ betaX μ.W := by rw [hBX]; exact Finset.mem_insert_self _ _
  have htY : t ∈ betaY μ.W := by rw [hBY]; exact Finset.mem_insert_self _ _
  obtain ⟨is, his⟩ := Endpoints.mem_betaX_iff.1 hsX
  obtain ⟨jt, hjt⟩ := Endpoints.mem_betaY_iff.1 htY
  have hz0 : ∀ j, 0 ≤ P.zeta j := fun j => by
    have := P.zeta_strictAnti.antitone (Fin.le_last j)
    rw [P.zeta_last] at this; exact this
  have hzv : ∀ j, P.zeta j < μ.width := fun j => by
    have hY : P.zeta j ∈ betaY μ.W := Endpoints.mem_betaY_iff.2 ⟨j, rfl⟩
    have := ((mem_betaY_iff_Yw hWc _).1 hY).2.1
    have hsp : (span μ.W : ℤ) = μ.width := rfl
    omega
  let u : Fin _ → FractionRing Lambda := fun j => Zf (P.zeta j).toNat
  let θ : FractionRing Lambda := ∑ k ∈ Finset.range μ.width, hΛ (μ.width - k) * Zf k
  -- the row sums of `u`
  have hrowsum : ∀ i, ∑ j, hΛ (P.xi i - P.zeta j) * u j =
      ∑ k ∈ Finset.range μ.width, hΛ (P.xi i - k) * Zf k := by
    intro i
    have hinj : Function.Injective (fun j => (P.zeta j).toNat) := fun a b hab => by
      apply P.zeta_strictAnti.injective
      have := hz0 a; have := hz0 b
      simp only at hab
      omega
    have hrw : ∑ j, hΛ (P.xi i - P.zeta j) * u j =
        ∑ j, (fun k : ℕ => hΛ (P.xi i - k) * Zf k) (P.zeta j).toNat := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [u]
      rw [Int.toNat_of_nonneg (hz0 j)]
    rw [hrw, ← Finset.sum_image (f := fun k : ℕ => hΛ (P.xi i - k) * Zf k)
      (fun a _ b _ hab => hinj hab)]
    refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (by have := hzv j; have := hz0 j; omega)
    · have : Zf k = 0 := by
        by_contra hne
        obtain ⟨hkY, -, -⟩ := hsupp k hne
        obtain ⟨j, hj⟩ := Endpoints.mem_betaY_iff.1 hkY
        apply hk
        exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [hj]; simp⟩
      rw [this, mul_zero]
  have hmv : ∀ i, ∑ j, hΛ (P.xi i - P.zeta j) * u j =
      if i = 0 then θ else if P.xi i = s then 1 else 0 := by
    intro i
    rw [hrowsum]
    by_cases hi : i = 0
    · subst hi; rw [if_pos rfl, hxi0]
    · have hxX : P.xi i ∈ betaX μ.W := Endpoints.mem_betaX_iff.2 ⟨i, rfl⟩
      have hne : P.xi i ≠ μ.width := fun h => hi (P.xi_strictAnti.injective (h.trans hxi0.symm))
      rw [if_neg hi, hspec _ (Finset.mem_erase.2 ⟨hne, hxX⟩)]
  -- the row of the adjugate at `jt`
  let JK : Matrix (Fin _) (Fin _) (FractionRing Lambda) :=
    (Comparison.jtMatrix P 0).map (algebraMap Lambda (FractionRing Lambda))
  have hJK : ∀ i j, JK i j = hΛ (P.xi i - P.zeta j) := fun i j => by
    change algebraMap Lambda (FractionRing Lambda) (hh (0 + P.xi i - P.zeta j)) =
      hΛ (P.xi i - P.zeta j)
    rw [zero_add]; rfl
  have hmul : (Matrix.adjugate JK * JK) jt = fun j => if j = jt then JK.det else 0 := by
    rw [Matrix.adjugate_mul]
    funext j
    simp [Matrix.smul_apply, Matrix.one_apply, eq_comm]
  have hzt : u jt = 0 := by
    simp only [u, hjt]
    by_contra hne
    exact (hsupp _ hne).2.1 (by rw [Int.toNat_of_nonneg (hz0 jt), hjt])
  have hkey : ∑ i, Matrix.adjugate JK jt i * (∑ j, JK i j * u j) = 0 := by
    have h1 : ∑ i, Matrix.adjugate JK jt i * (∑ j, JK i j * u j) =
        ∑ j, (Matrix.adjugate JK * JK) jt j * u j := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, hmul]
    simp [hzt]
  simp only [hJK, hmv] at hkey
  have hadj : ∀ i, Matrix.adjugate JK jt i =
      algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W (P.xi i) (P.zeta jt)) := by
    intro i
    have hm := RingHom.map_adjugate (algebraMap Lambda (FractionRing Lambda))
      (Comparison.jtMatrix P 0)
    have e1 := congrFun (congrFun hm jt) i
    rw [show diagramAdj μ.W (P.xi i) (P.zeta jt) = keyedAdj P (P.xi i) (P.zeta jt) from rfl,
      keyedAdj_xi_zeta]
    exact e1.symm
  have his0 : is ≠ 0 := by
    rintro rfl
    rw [hxi0] at his; omega
  have hsplit : ∀ i, Matrix.adjugate JK jt i * (if i = 0 then θ else if P.xi i = s then 1 else 0) =
      (if i = 0 then Matrix.adjugate JK jt 0 * θ else 0) +
        (if i = is then Matrix.adjugate JK jt is else 0) := by
    intro i
    by_cases h0 : i = 0
    · subst h0
      have hne : P.xi 0 ≠ s := by rw [hxi0]; omega
      simp [his0.symm, hne]
    · by_cases hi : i = is
      · have hx : P.xi i = s := hi ▸ his
        rw [if_neg h0, if_pos hx, if_neg h0, if_pos hi, mul_one, zero_add, hi]
      · have : P.xi i ≠ s := fun h => hi (P.xi_strictAnti.injective (h.trans his.symm))
        simp [h0, hi, this]
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib] at hkey
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hkey
  rw [hadj 0, hadj is, hxi0, his, hjt] at hkey
  change θ * _ = _
  linear_combination hkey

set_option maxHeartbeats 3200000 in
/-- **`π θ = -1`.**  For `s < v`, with `θ = [H Z]_v` of the paper cap `Z = ZN / C_{vt}` and
`π = P(0)` of the actual chart. -/
theorem pos_pi_theta (hRef : μ.rotate.EquivTranslate μ) (hsv' : s < μ.width) {Lv : ℕ}
    {g q : ℕ → ℕ → FractionRing Lambda}
    (hrec : ChartRecurrenceP μ.period.toNat Lv t.toNat (posC0 μ t) (posB0 μ)
      (fun n => hΛK n) g q)
    (ZN : ℕ → Lambda)
    (hZs : ∀ k, ZN k ≠ 0 → k ∈ posC0 μ t ∧ k < μ.width)
    (hspec : ∀ b ∈ (betaX μ.W).erase (μ.width : ℤ),
      ∑ k ∈ Finset.range μ.width, hΛ (b - k) * (algebraMap Lambda (FractionRing Lambda) (ZN k) /
        algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W μ.width t)) =
          if b = s then 1 else 0) :
    posPi (posC0 μ t) t.toNat g *
      (∑ k ∈ Finset.range μ.width, hΛ (μ.width - k) *
        (algebraMap Lambda (FractionRing Lambda) (ZN k) /
          algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W μ.width t))) = -1 := by
  classical
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hE := hl.1.1
  obtain ⟨u, hu⟩ := hRef
  have hEu : μ.E = translate u (rotate μ.E) := by
    have := congrArg MarkedInner.E hu
    rw [← MarkedInner.translate_eq_translateBy, MarkedInner.translate_E,
      MarkedInner.rotate_E] at this
    exact this
  have hst := pos_s_add_t hl hc hph hW hEu
  have htpos : 0 < t := by omega
  have htn : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hWc := pivot_connected_W hl hc hph hW
  have htY : t ∈ betaY μ.W := by
    rw [pivot_betaY_W hl hc hph hW]; exact Finset.mem_insert_self _ _
  have hB := pos_cofactor_ne_zero hl hc hph hW htY
  have hBK : algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W s t) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).2 hB.1
  have hDne := (pos_cap_ne_zero hl hc hph hW).1
  obtain ⟨h1, h2⟩ := posLow_core hl hc hph hW hrec
  have h0C : 0 ∈ posC0 μ t := by
    have hd' := ordinaryNativeData hl hc hph hW
    refine Finset.mem_image.2 ⟨0, Finset.mem_union_left _ (Finset.mem_filter.2
      ⟨zero_mem_betaY _, by omega, by omega⟩), rfl⟩
  have hg := h2 0 h0C (by omega)
  have hY0 : (((0 : ℕ) : ℤ)) ∈ betaY μ.W := posC0_le_mem_betaY_W hl hc hph hW h0C (by omega)
  have hAne : algebraMap Lambda (FractionRing Lambda) (cellSchur μ.W) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).2 (pos_A_prime hl hc hph hW).ne_zero
  have hq0 : q s.toNat 0 ≠ 0 := fun h => hAne (by rw [h1, h, zero_mul])
  have hpi : posPi (posC0 μ t) t.toNat g = -g 0 0 := by
    unfold posPi
    rw [if_neg (by omega), if_pos h0C]; ring
  -- `π C_{st} = C_{s0}`
  have hpiC : posPi (posC0 μ t) t.toNat g *
      algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W s t) =
        algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W s ((0 : ℕ) : ℤ)) := by
    rw [hpi]
    have : q s.toNat 0 * ((-g 0 0) * algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W s t)) =
        q s.toNat 0 * algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W s ((0 : ℕ) : ℤ)) := by
      have e := hg
      rw [h1] at e
      linear_combination e
    exact mul_left_cancel₀ hq0 this
  have hsym := pos_adj_symm hl hW ⟨u, hu⟩ s ((0 : ℕ) : ℤ)
  have hvt : (μ.widthZ - ((0 : ℕ) : ℤ)) = μ.width ∧ (μ.widthZ - s) = t := by
    constructor
    · simp [MarkedInner.widthZ]
    · simp only [MarkedInner.widthZ]; omega
  rw [hvt.1, hvt.2] at hsym
  rw [hsym] at hpiC
  -- `θ C_{vt} = - C_{st}`
  have hsupp : ∀ k, (fun k => algebraMap Lambda (FractionRing Lambda) (ZN k) /
      algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W μ.width t)) k ≠ 0 →
      (k : ℤ) ∈ betaY μ.W ∧ (k : ℤ) ≠ t ∧ k < μ.width := by
    intro k hk
    have hZk : ZN k ≠ 0 := fun h => hk (by simp [h])
    obtain ⟨hkC, hkv⟩ := hZs k hZk
    refine ⟨posC0_le_mem_betaY_W hl hc hph hW hkC (by omega), ?_, hkv⟩
    intro h
    apply pos_t_not_C0 hl hc hph hW
    have : k = t.toNat := by omega
    rw [← this]; exact hkC
  have hθ := pos_theta_cofactor hl hc hph hW hsv' _ hspec hsupp
  have hDK : algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W μ.width t) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda _)).2 hDne
  apply mul_right_cancel₀ hBK
  linear_combination (∑ k ∈ Finset.range μ.width, hΛ (μ.width - k) *
        (algebraMap Lambda (FractionRing Lambda) (ZN k) /
          algebraMap Lambda (FractionRing Lambda) (diagramAdj μ.W μ.width t))) * hpiC + hθ

end Theta

end SkewRibbonRecognition
