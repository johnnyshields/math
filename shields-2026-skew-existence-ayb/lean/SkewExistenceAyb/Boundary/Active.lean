/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.CutWindowBridge
import SkewExistenceAyb.Boundary.Native

/-!
# An active first site

Formalizes `subsec:active-first` of `shields-2026-skew-existence-ayb.tex`: with `N = M p`,
`[X]` lower triangular, `supp k ⊆ p ℤ` and `k_p ≠ 0`, the lag is `p`, the positions `p` and
`N - p` are scalar switches with cuts on both sides, `k_p = ±1`, `R[p] = k_p χ_P`, the two end
caps are coequal, and `eq:cap-row` holds.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix MvPolynomial
open PowerSeries (coeff)

variable {N p : ℕ}

/-- **`∂_{h_ℓ} χ_A = [z^{N-ℓ}] U_A U_{A*}`.** -/
theorem dh_chi_eq_pairedW {A : Diagram} (hA : IsConnectedSkew A) (ℓ : ℕ+)
    (hℓ : (ℓ : ℕ) ≤ span A) : dh ℓ (chi hA) = pairedW hA (span A - ℓ) := by
  obtain ⟨S⟩ := nonempty_seats hA
  set D := pderiv (lastLetter hA) (cellSchur A) with hD
  have hD0 : D ≠ 0 := S.pderiv_cellSchur_ne_zero hA
  have h := sq_mul_pairedW hA ℓ hℓ
  simp only at h
  rw [← hD] at h
  have e : chi hA = algebraMap Lambda HField (cellSchur A) / algebraMap Lambda HField D := rfl
  have h0 : algebraMap Lambda HField D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr hD0
  rw [e, dh_div ℓ _ hD0, div_eq_iff (pow_ne_zero 2 h0), mul_comm (pairedW hA (span A - ℓ)), h,
    mul_comm (MvPolynomial.pderiv ℓ (cellSchur A))]

namespace Coequal

variable {F G : Diagram}

/-- The turned pair. -/
theorem rot (h : Coequal F G N) : Coequal (rotate F) (rotate G) N :=
  ⟨isConnectedSkew_rotate h.left, isConnectedSkew_rotate h.right,
    by rw [cellSchur_rotate, cellSchur_rotate, h.schur], h.span_leftT⟩

/-- `X` of the turned pair is `-X`. -/
theorem xM_rot (h : Coequal F G N) : h.rot.xM = -h.xM := by
  have e : h.rot.xM = h.xMᵀ := by
    unfold xM
    rw [transpose_sub, ← cM_rotate h.right h.span_right h.span_rightT,
      ← cM_rotate h.left h.span_left h.span_leftT]
  rw [e, h.xM_transpose]

theorem ent_rot (h : Coequal F G N) (i j : ℕ) : ent h.rot.xM i j = -ent h.xM i j := by
  unfold ent
  split_ifs
  · rw [h.xM_rot, Matrix.neg_apply]
  · rw [neg_zero]

theorem lower_rot {h : Coequal F G N} (hl : h.Lower) : h.rot.Lower := fun i j hij hj => by
  rw [h.ent_rot, hl i j hij hj, neg_zero]

theorem diagK_rot (h : Coequal F G N) (i : ℕ) : h.rot.diagK i = -h.diagK i := h.ent_rot _ _

/-- A lower triangular skew difference vanishes below total `N`. -/
theorem Lower.vanishesBelow {h : Coequal F G N} (hl : h.Lower) :
    VanishesBelow (ent h.xM) N N := fun i j _ _ hij => by
  have := hl i (N - j) (by omega) (Nat.sub_le _ _)
  rwa [show N - (N - j) = j by omega] at this

end Coequal

/-- The hypotheses of `subsec:active-first`, in the form the argument uses: `[X]` lower
triangular and `p` the least position with `k_p ≠ 0`.  The paper's setting `N = M p`, `M ≥ 3`,
`supp k ⊆ p ℤ`, `k_p ≠ 0` is a case (`ActiveFirst.of_grid`). -/
structure ActiveFirst {F G : Diagram} (h : Coequal F G N) (p : ℕ) : Prop where
  lower : h.Lower
  pos : 0 < p
  first : ∀ i < p, h.diagK i = 0
  active : h.diagK p ≠ 0

namespace ActiveFirst

variable {F G : Diagram} {h : Coequal F G N}

theorem of_grid (lower : h.Lower) (hp : 0 < p) (grid : ∀ i ≤ N, h.diagK i ≠ 0 → p ∣ i)
    (hpN : p ≤ N) (active : h.diagK p ≠ 0) : ActiveFirst h p := by
  refine ⟨lower, hp, fun i hi => ?_, active⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · unfold Coequal.diagK
    rw [ent_of_lt _ (Nat.succ_pos N) (by omega)]
    exact h.xM_zero_row _
  by_contra c
  exact absurd (Nat.le_of_dvd hi0 (grid i (by omega) c)) (by omega)

theorem rot (H : ActiveFirst h p) : ActiveFirst h.rot p :=
  ⟨Coequal.lower_rot H.lower, H.pos,
    fun i hi => by rw [h.diagK_rot, H.first i hi, neg_zero],
    by rw [h.diagK_rot, neg_ne_zero]; exact H.active⟩

theorem not_translate (H : ActiveFirst h p) : ¬ IsTranslate F G := by
  intro ht
  have hp := H.pos
  have hpN : p ≤ N := by
    by_contra c
    refine H.active ?_
    unfold Coequal.diagK ent
    exact dite_eq_right fun d => by omega
  have hspan : span F = span G := h.span_left.trans h.span_right.symm
  have hu : uA h.left = uA h.right :=
    uA_congr h.left h.right hspan fun k hk => words_of_isTranslate h.left ht hk
  have hz : coeff p (zlog h.right) = coeff p (zlog h.left) := by
    have : uS h.right = uS h.left := by rw [uS, uS, hu]
    rw [zlog, zlog, this]
  have := (h.row_eq_zero_iff hpN hp).mpr hz (N - p) (Nat.sub_le _ _)
  exact H.active this

/-- **The lag is `p`, and the first difference is a change of neutral letters with cuts at
`p - 1` and `p`.** -/
theorem lag (H : ActiveFirst h p) :
    2 * p < N ∧ (∀ i < p, uA h.left i = uA h.right i) ∧ uA h.left p ≠ uA h.right p ∧
      (∀ k < p, wordX G k = wordX F k ∧ wordY G k = wordY F k) ∧
      IsCut F (p - 1) ∧ IsCut F p ∧ IsCut G (p - 1) ∧ IsCut G p := by
  have hp := H.pos
  have hne := H.not_translate
  have vN := Coequal.Lower.vanishesBelow H.lower
  obtain ⟨D, hD0, hDN, hu, hune, hrows, j, hj, hjne⟩ := h.exists_pivot_row cutWindow hne
  -- the lag is `p`
  have hDp : D = p := by
    have h1 : D ≤ p := by
      by_contra hc
      exact H.active (hrows p (by omega) _ (Nat.sub_le _ _))
    have hjD : j = N - D := le_antisymm (by omega)
      (not_lt.mp fun c => hjne (vN D j (by omega) (by omega) (by omega)))
    have hk : h.diagK D ≠ 0 := by rw [Coequal.diagK, ← hjD]; exact hjne
    exact le_antisymm h1 (not_lt.mp fun c => hk (H.first D c))
  subst hDp
  obtain ⟨l, hl1, hlN, hcut, hw, hul, a, hal, hda, hstrict⟩ :=
    first_difference cutWindow h.left h.right h.span_left h.span_right hne
  have hdiff : uA h.left l ≠ uA h.right l := fun c => hda (by rw [c, sub_self, dh_zero])
  have hlD : l = D := by
    rcases lt_trichotomy l D with c | c | c
    · exact absurd (hu l c) hdiff
    · exact c
    · exact absurd (hul D c) hune
  subst hlD
  have hcutB : IsCut G (l - 1) := by
    refine ⟨by rw [h.span_right]; omega, ?_⟩
    have e : heightB G (l - 1) = heightB F (l - 1) := by
      unfold heightB wordHeight
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [(hw i (by omega)).1, (hw i (by omega)).2]
    rw [e]; exact hcut.2
  have heights : heightB F l = 1 ∧ heightB G l = 1 := by
    by_contra hc
    have hal' : l < (a : ℕ) := hstrict (by tauto)
    have := h.pivot_add_letter_le (D := l) (m := N) hlN hu vN a hda
    omega
  have half : 2 * l < N := h.span_left ▸ eq_half h.left h.right h.schur hne (by omega) hu hune
  exact ⟨half, hu, hune, hw, hcut, ⟨by rw [h.span_left]; exact hlN, heights.1⟩, hcutB,
    ⟨by rw [h.span_right]; exact hlN, heights.2⟩⟩

/-- **`k_p = ±1` and `R[p] = k_p χ_P`**, with `P` the closed prefix of span `p`. -/
theorem switch (H : ActiveFirst h p) {P : Diagram} (hP : IsConnectedSkew P)
    (hPs : span P = p) (hPu : ∀ i < p, uA hP i = uA h.left i) :
    (h.diagK p = 1 ∨ h.diagK p = -1) ∧
      uA h.right p - uA h.left p = h.diagK p * chi hP := by
  have hp := H.pos
  obtain ⟨hlt, hu, hune, -, hc1, hc2, hc3, hc4⟩ := H.lag
  have site : ∀ {E : Diagram} (hE : IsConnectedSkew E), span E = N → IsCut E (p - 1) →
      IsCut E p → (∀ i < p, uA hE i = uA h.left i) →
      (wordX E p = 0 ∧ wordY E p = 0 ∧ uA hE p = 0) ∨
        (wordX E p = 1 ∧ wordY E p = 1 ∧ uA hE p = -chi hP) := by
    intro E hE hEs c1 c2 hEu
    have hcw := closedWord_wordX_wordY hE
    have hbin := hcw.binary p (by omega) (by rw [hEs]; omega)
    have hstep : wordY E p = wordX E p := by
      have h1 := wordHeight_succ (wordX E) (wordY E) (p - 1)
      rw [show p - 1 + 1 = p by omega] at h1
      have e1 : wordHeight (wordX E) (wordY E) (p - 1) = 1 := c1.2
      have e2 : wordHeight (wordX E) (wordY E) p = 1 := c2.2
      omega
    rcases hbin.1 with hX | hX
    · refine Or.inl ⟨hX, hstep.trans hX, ?_⟩
      refine (isInput_uA hE).support p fun hm => ?_
      simp only [boundaryY, Finset.mem_filter, hstep, hX] at hm
      exact zero_ne_one hm.2
    · refine Or.inr ⟨hX, hstep.trans hX, ?_⟩
      have htest : heat (uA hE) p = 0 := by
        refine (isInput_uA hE).test p ?_ (by rw [hEs]; omega)
        simp only [boundaryX, Finset.mem_filter, Finset.mem_range]
        exact ⟨by rw [hEs]; omega, hX⟩
      have hchi : heat (uA hP) p = chi hP := by rw [← hPs]; exact vA_span hP
      have h0 : hK 0 = 1 := by simp [hK]
      have e : heat (uA hE) p = heat (uA hP) p + uA hE p := by
        unfold heat
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, h0, one_mul, one_mul,
          uA_of_le hP hPs.le, add_zero]
        exact congrArg (· + _) (Finset.sum_congr rfl fun j hj => by
          have := Finset.mem_range.mp hj
          rw [hPu j this, hEu j this])
      rw [e, hchi] at htest
      exact eq_neg_of_add_eq_zero_right htest
  have memY : ∀ (E : Diagram), span E = N → (p ∈ boundaryY E ↔ wordY E p = 1) := by
    intro E hE
    simp only [boundaryY, Finset.mem_filter, Finset.mem_range, hE]
    exact ⟨fun c => c.2, fun c => ⟨by omega, c⟩⟩
  have memX : ∀ (E : Diagram), span E = N → (p ∈ boundaryX E ↔ wordX E p = 1) := by
    intro E hE
    simp only [boundaryX, Finset.mem_filter, Finset.mem_range, hE]
    exact ⟨fun c => c.2, fun c => ⟨by omega, c⟩⟩
  rcases site h.left h.span_left hc1 hc2 (fun _ _ => rfl) with ⟨xF, yF, uF⟩ | ⟨xF, yF, uF⟩ <;>
    rcases site h.right h.span_right hc3 hc4 (fun i hi => (hu i hi).symm) with
      ⟨xG, yG, uG⟩ | ⟨xG, yG, uG⟩
  · exact absurd (uF.trans uG.symm) hune
  · have k : h.diagK p = -1 :=
      h.diagK_of_loss_output H.lower (by omega) (by omega)
        (fun c => zero_ne_one (xF.symm.trans ((memX F h.span_left).mp c)))
        ((memX G h.span_right).mpr xG)
    refine ⟨Or.inr k, ?_⟩
    rw [uF, uG, k]; ring
  · have k : h.diagK p = 1 :=
      h.diagK_of_loss_input H.lower (by omega) (by omega) ((memY F h.span_left).mpr yF)
        (fun c => zero_ne_one (yG.symm.trans ((memY G h.span_right).mp c)))
    refine ⟨Or.inl k, ?_⟩
    rw [uF, uG, k]; ring
  · exact absurd (uF.trans uG.symm) hune

/-- **The scalar switches at `N - p`**: cuts at `N - p - 1` and `N - p`. -/
theorem cuts_top (H : ActiveFirst h p) :
    heightB F (N - p - 1) = 1 ∧ heightB F (N - p) = 1 := by
  have hp := H.pos
  have hlt := H.lag.1
  obtain ⟨-, -, -, -, c1, c2, -, -⟩ := H.rot.lag
  have turn : ∀ i < N, heightB (rotate F) i = heightB F (N - 1 - i) := by
    intro i hi
    have hsp : span F = N := h.span_left
    have e : ∀ t ≤ i, wordY (rotate F) t - wordX (rotate F) t
        = -(wordY F (N - t) - wordX F (N - t)) := by
      intro t ht
      rw [wordY_rotate h.left (by omega), wordX_rotate h.left (by omega), hsp]
      ring
    have h1 : heightB (rotate F) i = -∑ t ∈ Finset.range (i + 1), (wordY F (N - t)
        - wordX F (N - t)) := by
      unfold heightB wordHeight
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t ht => e t (by
        have := Finset.mem_range.mp ht; omega)
    have h2 := sum_window (wordX F) (wordY F) (N - 1 - i) (i + 1)
    have h3 : wordHeight (wordX F) (wordY F) N = 0 := by
      have := (closedWord_wordX_wordY h.left).height_span
      rwa [hsp] at this
    have h4 : ∑ t ∈ Finset.range (i + 1), (wordY F (N - t) - wordX F (N - t))
        = ∑ t ∈ Finset.range (i + 1),
          (wordY F (N - 1 - i + 1 + t) - wordX F (N - 1 - i + 1 + t)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun t ht => ?_
      have := Finset.mem_range.mp ht
      rw [show N - (i + 1 - 1 - t) = N - 1 - i + 1 + t by omega]
    rw [h1, h4, h2, show N - 1 - i + (i + 1) = N by omega, h3]
    unfold heightB
    ring
  refine ⟨?_, ?_⟩
  · have := c2.2
    rw [turn p (by omega), show N - 1 - p = N - p - 1 by omega] at this
    exact this
  · have := c1.2
    rw [turn (p - 1) (by omega), show N - 1 - (p - 1) = N - p by omega] at this
    exact this

/-- **The two end caps are coequal, and `eq:cap-row`**: with `P` the closed prefix of span `p`
and `Z` the last cap read forward, `s_P = s_Z` and
`X_{p,N-p+s} = k_p [z^s] U_Z / U_P` for `0 ≤ s < p`. -/
theorem cap_row (H : ActiveFirst h p) {P Z : Diagram} (hP : IsConnectedSkew P)
    (hZ : IsConnectedSkew Z) (hPs : span P = p) (hZs : span Z = p)
    (hPu : ∀ i < p, uA hP i = uA h.left i)
    (hZu : ∀ i < p, uA (isConnectedSkew_rotate hZ) i = uA (isConnectedSkew_rotate h.left) i) :
    cellSchur P = cellSchur Z ∧
      ∀ s < p, ent h.xM p (N - p + s) = h.diagK p * coeff s (uS hZ * (uS hP)⁻¹) := by
  have hp := H.pos
  obtain ⟨hlt, hu, hune, -, hc1, hc2, -, -⟩ := H.lag
  have sw := (H.switch hP hPs hPu).2
  have swT := (H.rot.switch (isConnectedSkew_rotate hZ) (span_rotate.trans hZs) hZu).2
  -- the turned difference is the opposite one
  have huT := H.rot.lag.2.1
  have ratio : uA (isConnectedSkew_rotate h.right) p - uA (isConnectedSkew_rotate h.left) p
      = -(uA h.right p - uA h.left p) := by
    have low : ∀ {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
        (∀ i < p, uA hA i = uA hB i) →
          coeff p (uS hB * (uS hA)⁻¹) = uA hB p - uA hA p := by
      intro A B hA hB hlow
      have e : uS hB * (uS hA)⁻¹ = 1 + (uS hB - uS hA) * (uS hA)⁻¹ := by
        have := uS_mul_inv hA
        linear_combination this
      have dvd : (PowerSeries.X : PowerSeries HField) ^ p ∣ uS hB - uS hA := by
        refine PowerSeries.X_pow_dvd_iff.mpr fun d hd => ?_
        rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hlow d hd, sub_self]
      obtain ⟨q, hq⟩ := dvd
      have hq0 : PowerSeries.constantCoeff q = uA hB p - uA hA p := by
        have := congrArg (coeff p) hq
        rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, uS, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk] at this
        exact this.symm
      rw [e, map_add, PowerSeries.coeff_one, ite_eq_right (show p ≠ 0 by omega), zero_add, hq,
        mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hq0,
        PowerSeries.constantCoeff_inv, uS, PowerSeries.constantCoeff_mk, uA_zero, inv_one,
        mul_one]
    have r := paired_ratio h.left h.right h.schur (m := p) (by rw [h.span_left]; omega)
    change coeff p (uS h.right * (uS h.left)⁻¹)
      = coeff p (uS (isConnectedSkew_rotate h.left)
        * (uS (isConnectedSkew_rotate h.right))⁻¹) at r
    rw [low h.left h.right hu,
      low (isConnectedSkew_rotate h.right) (isConnectedSkew_rotate h.left)
        (fun i hi => (huT i hi).symm)] at r
    linear_combination r
  have hchi : chi (isConnectedSkew_rotate hZ) = chi hP := by
    have e := swT
    rw [h.diagK_rot, ratio, sw, neg_mul] at e
    exact (mul_left_cancel₀ H.active (neg_inj.mp e)).symm
  have hchiZ : chi hZ = chi hP := (chi_rotate hZ).symm.trans hchi
  have hsch : cellSchur P = cellSchur Z :=
    cellSchur_eq_of_chi_eq hP hZ (hPs.trans hZs.symm) hchiZ.symm
  refine ⟨hsch, fun s hs => ?_⟩
  -- the row `p` of `log R`
  set k := h.diagK p with hk
  have hk1 := (H.switch hP hPs hPu).1
  set x : PowerSeries HField := PowerSeries.mk fun s => ent h.xM p (N - p + s) with hx
  set w := wS h.left with hw
  have key : ∀ n < p, coeff n (x * w) = k * pairedW hP n := by
    intro n hn
    set ℓ : ℕ+ := ⟨p - n, by omega⟩ with hℓ
    have hℓv : (ℓ : ℕ) = p - n := rfl
    have e1 := h.log_row ℓ (by omega) (i := p) (by omega)
    have diff := coeff_qS_sub h.left h.right (D := p) hu ℓ
    rw [diff, sw] at e1
    have hkc : dh ℓ (k * chi hP) = k * pairedW hP n := by
      have dk : dh ℓ k = 0 := by
        rcases hk1 with c | c <;> rw [show k = _ from c]
        · exact dh_one ℓ
        · rw [dh_neg, dh_one, neg_zero]
      rw [dh_mul, dk, zero_mul, zero_add, dh_chi_eq_pairedW hP ℓ (by omega), hPs,
        show p - (ℓ : ℕ) = n by omega]
    rw [hkc] at e1
    rw [e1, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have split : Finset.range (N - (ℓ : ℕ) + 1)
        = Finset.range (N - p) ∪ (Finset.range (n + 1)).image (N - p + ·) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ha
        rcases Nat.lt_or_ge a (N - p) with c | c
        · exact Or.inl c
        · exact Or.inr ⟨a - (N - p), by omega, by omega⟩
      · rintro (c | ⟨t, ht, rfl⟩) <;> omega
    have disj : Disjoint (Finset.range (N - p)) ((Finset.range (n + 1)).image (N - p + ·)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hb
      have := Finset.mem_range.mp ha
      omega
    have low : ∑ a ∈ Finset.range (N - p), ent h.xM p a * coeff (N - (ℓ : ℕ) - a) w = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have := Finset.mem_range.mp ha
        rw [(Coequal.Lower.vanishesBelow H.lower) p a (by omega) (by omega) (by omega), zero_mul]
    rw [split, Finset.sum_union disj, low, zero_add,
      Finset.sum_image fun _ _ _ _ e => Nat.add_left_cancel e]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.mp ht
    rw [hx, PowerSeries.coeff_mk, show N - (ℓ : ℕ) - (N - p + t) = n - t by omega]
  -- divide by `W`
  have low : ∀ t < p, coeff t (uS h.left) = coeff t (uS hP) := fun t ht => by
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hPu t ht]
  have lowT : ∀ t < p, coeff t (uS (isConnectedSkew_rotate h.left))
      = coeff t (uS (isConnectedSkew_rotate hZ)) := fun t ht => by
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hZu t ht]
  have aw : Agree (p - 1) w (uS hP * uS (isConnectedSkew_rotate hZ)) := by
    rw [hw, wS]
    exact Agree.mul (fun t ht => low t (by omega)) (fun t ht => lowT t (by omega))
  have pz : ∀ t ≤ p - 1, coeff t (wS hP) = coeff t (wS hZ) := fun t ht => by
    rw [coeff_wS, coeff_wS]
    exact paired_input hP hZ hsch (by omega)
  have cP : PowerSeries.constantCoeff (uS hP) ≠ 0 := constantCoeff_uS _
  have cZr : PowerSeries.constantCoeff (uS (isConnectedSkew_rotate hZ)) ≠ 0 := constantCoeff_uS _
  have axw : Agree (p - 1) (x * w) (PowerSeries.C k * wS hZ) := by
    intro n hn
    rw [key n (by omega), PowerSeries.coeff_C_mul, ← pz n hn, coeff_wS]
  have cw : PowerSeries.constantCoeff w ≠ 0 := constantCoeff_wS _
  have cv : PowerSeries.constantCoeff (uS hP * uS (isConnectedSkew_rotate hZ)) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero cP cZr
  have final := axw.mul (aw.inv cw cv)
  have lhs : x * w * w⁻¹ = x := by
    rw [mul_assoc, PowerSeries.mul_inv_cancel _ cw, mul_one]
  have rhs : PowerSeries.C k * wS hZ * (uS hP * uS (isConnectedSkew_rotate hZ))⁻¹
      = PowerSeries.C k * (uS hZ * (uS hP)⁻¹) := by
    rw [wS, PowerSeries.mul_inv_rev]
    have := PowerSeries.mul_inv_cancel _ cZr
    linear_combination (PowerSeries.C k * uS hZ * (uS hP)⁻¹) * this
  rw [lhs, rhs] at final
  have := final s (by omega)
  rwa [hx, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul] at this

/-- The two end caps of `subsec:active-first` exist: `P` closes the first prefix of `F` by a
fall, and `Z` is the last cap read forward. -/
theorem exists_caps (H : ActiveFirst h p) :
    ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z), span P = p ∧
      span Z = p ∧ (∀ i < p, uA hP i = uA h.left i) ∧
      ∀ i < p, uA (isConnectedSkew_rotate hZ) i = uA (isConnectedSkew_rotate h.left) i := by
  have hp := H.pos
  have c1 := H.lag.2.2.2.2.1
  have c2 := H.rot.lag.2.2.2.2.1
  obtain ⟨P, hP, hPs, -, hPu⟩ := exists_prefix h.left c1
  obtain ⟨Q, hQ, hQs, -, hQu⟩ := exists_prefix (isConnectedSkew_rotate h.left) c2
  refine ⟨P, rotate Q, hP, isConnectedSkew_rotate hQ, by omega,
    span_rotate.trans (by omega), fun i hi => hPu i (by omega), fun i hi => ?_⟩
  have e : ∀ (B : Diagram) (hB : IsConnectedSkew B), B = Q → uA hB = uA hQ := by
    intro B hB c; subst c; rfl
  rw [e _ (isConnectedSkew_rotate (isConnectedSkew_rotate hQ)) (rotate_rotate (D := Q))]
  exact hQu i (by omega)

end ActiveFirst

end SkewExistenceAyb
