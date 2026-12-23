-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/AllJNeutral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/AllJNeutral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/AllJNeutral.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.AllJOneReturn

/-!
# The neutral identity of the cutoff family

Formalizes `shields-2026-skew-ribbon-recognition.tex`, the first paragraph of the proof of
`ph:all-J`: if every `J_a`, `2 ≤ a < M`, is divisible by the whole polynomial `e`, then
`G Q = G' Q'`, where `G` is the right coframe and `Q = [H C]_{<M}` the numerator of the left
coframe `C`, that is of the right coframe of the half-turn (`neutral_identity`).

Over the generic letters write `b_r = 𝒜(ξ_r, 0)` and `g_c = 𝒜(M, ζ_c)` for the two boundaries of the
adjugate, so that `g = κ G` and `b` is `κ C` read backwards.  The coefficient of `z^t` in `κ² G Q`
is `W_t = ∑_{r, c} [t - M < ζ_c] b_r g_c R_{ξ_r + t - M - ζ_c}` (`coeff_coframe_mul_numerator`).

* Below `M` it is `∑_d R_{d + t - M} ∑_{ξ_r - ζ_c = d} b_r g_c`, a combination of the coupled
  products `κ ∂_d e - e ∂_d κ`, which are class invariants (`wSum_lt`).
* From `M` on, with `a = t - M + 1`, the one-return identity gives `e ∣ κ Σ_a - W_t` for the cut
  sum `Σ_a` of the adjugate, and `J_a = -(Σ_a - Σ'_a)` (`allJ_eq_cutSum`).  At `a = 1` the cut
  sum is `n e` by Laplace expansion along each column but the last, past `M` it is empty, and in
  between it is the hypothesis.  As `W_t` is free of the top letter, `e ∣ W_t - W'_t` forces
  `W_t = W'_t` (`eq_zero_of_dvd_of_pderiv`).

**Differs from the paper's route.**  The paper shows degree `M` of each product vanishes from the
support of `G` and `Q`; here the degree-`M` coefficients are compared through the cut sum at
`a = 1`, which is `n e` on both sides.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe
  SkewRibbonRecognition.Comparison Finset Matrix MvPolynomial

section Neutral

variable {n : ℕ} (P : Profile n)

/-- The coefficient sums `W_t` of the product of the two boundary polynomials. -/
noncomputable def wSum (t : ℤ) : CohRing :=
  ∑ r, ∑ c, if t - P.xi 0 < P.zeta c then
    adjugate (fm (betaDiagramOf P)) (Fin.last n) r * adjugate (fm (betaDiagramOf P)) c 0 *
      letterOf (X : ℕ → CohRing) (P.xi r + t - P.xi 0 - P.zeta c) else 0

/-- The cut sums `Σ_a = ∑_{r, c} [a ≤ ζ_c] 𝒜(ξ_r, ζ_c) R_{ξ_r - ζ_c + a - 1}`. -/
noncomputable def cutSum (a : ℤ) : CohRing :=
  ∑ r, ∑ c, if a ≤ P.zeta c then
    adjugate (fm (betaDiagramOf P)) c r * letterOf (X : ℕ → CohRing) (P.xi r - P.zeta c + a - 1)
  else 0

theorem xi_nonneg (r : Fin (n + 1)) : 0 ≤ P.xi r := by
  have := P.xi_sub_zeta r; have := P.r_pos r; have := P.zeta_nonneg r; omega

theorem xi_le_top (r : Fin (n + 1)) : P.xi r ≤ P.xi 0 :=
  P.xi_strictAnti.antitone (Fin.zero_le r)

theorem zeta_lt_top (c : Fin (n + 1)) : P.zeta c < P.xi 0 := by
  have h1 : P.zeta c ≤ P.zeta 0 := P.zeta_strictAnti.antitone (Fin.zero_le c)
  have := P.xi_sub_zeta 0; have := P.r_pos 0; omega

/-- A function of the flags summed over the integer window is its sum over the flags. -/
theorem sum_Icc_flags {R : Type*} [AddCommMonoid R] (Φ : ℤ → ℤ → R)
    (hΦ : ∀ j k, (∀ r, P.xi r ≠ j) ∨ (∀ c, P.zeta c ≠ k) → Φ j k = 0) (a : ℤ) :
    ∑ k ∈ Icc a (P.xi 0), ∑ j ∈ Icc 0 (P.xi 0), Φ j k =
      ∑ r, ∑ c, if a ≤ P.zeta c then Φ (P.xi r) (P.zeta c) else 0 := by
  classical
  calc ∑ k ∈ Icc a (P.xi 0), ∑ j ∈ Icc 0 (P.xi 0), Φ j k
      = ∑ k ∈ Icc a (P.xi 0), ∑ j ∈ Icc 0 (P.xi 0), ∑ r, ∑ c,
          (if P.xi r = j ∧ P.zeta c = k then Φ (P.xi r) (P.zeta c) else 0) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => flag_expand P Φ hΦ j k
    _ = ∑ r, ∑ c, ∑ k ∈ Icc a (P.xi 0), ∑ j ∈ Icc 0 (P.xi 0),
          (if P.xi r = j ∧ P.zeta c = k then Φ (P.xi r) (P.zeta c) else 0) := by
        have inner : ∀ k, ∑ j ∈ Icc 0 (P.xi 0), ∑ r, ∑ c,
            (if P.xi r = j ∧ P.zeta c = k then Φ (P.xi r) (P.zeta c) else 0) =
            ∑ r, ∑ c, ∑ j ∈ Icc 0 (P.xi 0),
            (if P.xi r = j ∧ P.zeta c = k then Φ (P.xi r) (P.zeta c) else 0) := fun k => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
        simp only [inner]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        have h1 := xi_nonneg P r
        have h2 := xi_le_top P r
        have h3 := (zeta_lt_top P c).le
        by_cases ha : a ≤ P.zeta c
        · rw [if_pos ha, Finset.sum_eq_single (P.zeta c), Finset.sum_eq_single (P.xi r)]
          · simp
          · intro j _ hj; rw [if_neg]; rintro ⟨h, -⟩; exact hj h.symm
          · intro hj; exact absurd (mem_Icc.mpr ⟨h1, h2⟩) hj
          · intro k _ hk
            exact Finset.sum_eq_zero fun j _ => by rw [if_neg]; rintro ⟨-, h⟩; exact hk h.symm
          · intro hk; exact absurd (mem_Icc.mpr ⟨ha, h3⟩) hk
        · rw [if_neg ha]
          refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg]; rintro ⟨-, rfl⟩; exact ha (mem_Icc.mp hk).1

theorem keyAdj_flag (r c : Fin (n + 1)) :
    keyAdj (betaDiagramOf P) (P.xi r) (P.zeta c) = adjugate (fm (betaDiagramOf P)) c r :=
  keyAdj_apply (betaDiagramOf P) c r

theorem keyAdj_vanish :
    ∀ j k, (∀ r, P.xi r ≠ j) ∨ (∀ c, P.zeta c ≠ k) → keyAdj (betaDiagramOf P) j k = 0 := by
  rintro j k (h | h)
  · exact keyAdj_of_row _ h k
  · exact keyAdj_of_col _ j h

/-- The cut sum of the window form of `J_a`. -/
theorem window_eq_cutSum (a : ℤ) :
    ∑ k ∈ Icc a (P.xi 0), ∑ j ∈ Icc 0 (P.xi 0),
      keyAdj (betaDiagramOf P) j k * letterOf (X : ℕ → CohRing) (j - k + a - 1) = cutSum P a := by
  rw [sum_Icc_flags P (fun j k => keyAdj (betaDiagramOf P) j k *
    letterOf (X : ℕ → CohRing) (j - k + a - 1))]
  · simp only [keyAdj_flag]; rfl
  · intro j k h; rw [keyAdj_vanish P j k h, zero_mul]

/-- **`J_a` is minus the difference of the cut sums.** -/
theorem allJ_eq_cutSum (V V' : Profile n) (hM : V.xi 0 = V'.xi 0) (a : ℤ) :
    allJ V V' a = -(cutSum V a - cutSum V' a) := by
  unfold allJ adjDiff
  rw [← window_eq_cutSum V, ← window_eq_cutSum V', ← hM, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The cut sum at `a = 1` is `n e`: Laplace expansion along every column but the last. -/
theorem dvd_cutSum_one : cohSchur (betaDiagramOf P) ∣ cutSum P 1 := by
  unfold cutSum
  rw [Finset.sum_comm]
  refine Finset.dvd_sum fun c _ => ?_
  by_cases hc : 1 ≤ P.zeta c
  · have h : ∑ r, (if 1 ≤ P.zeta c then adjugate (fm (betaDiagramOf P)) c r *
        letterOf (X : ℕ → CohRing) (P.xi r - P.zeta c + 1 - 1) else 0) =
        (adjugate (fm (betaDiagramOf P)) * fm (betaDiagramOf P)) c c := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [if_pos hc]
      congr 2
      change _ = P.xi r - P.zeta c
      ring
    rw [h, adjugate_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact dvd_rfl
  · simp [hc]

theorem cutSum_of_top_le {a : ℤ} (ha : P.xi 0 ≤ a) : cutSum P a = 0 :=
  Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => by
    rw [if_neg]; have := zeta_lt_top P c; omega

/-- The one-return identity, summed: `e ∣ κ Σ_a - W_{a + M - 1}` for `a ≥ 1`. -/
theorem dvd_cutSum_wSum {a : ℤ} (ha : 1 ≤ a) :
    cohSchur (betaDiagramOf P) ∣
      cohCorner (betaDiagramOf P) * cutSum P a - wSum P (a + P.xi 0 - 1) := by
  unfold cutSum wSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun r _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun c _ => ?_
  by_cases hc : a ≤ P.zeta c
  · rw [if_pos hc, if_pos (by omega)]
    have hne : c ≠ Fin.last n := by rintro rfl; have := P.zeta_last; omega
    obtain ⟨c, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    have h := dvd_adjugate_oneReturn (betaDiagramOf P) (betaDiagramOf_connected P) c r
    have e : P.xi r + (a + P.xi 0 - 1) - P.xi 0 - P.zeta c.castSucc =
        P.xi r - P.zeta c.castSucc + a - 1 := by ring
    rw [e]
    exact Dvd.dvd.trans h ⟨letterOf (X : ℕ → CohRing) (P.xi r - P.zeta c.castSucc + a - 1),
      by ring⟩
  · rw [if_neg hc, if_neg (by omega), mul_zero, sub_zero]
    exact dvd_zero _

/-- `W_t` is free of the top letter `R_M`. -/
theorem pderiv_wSum (t : ℤ) :
    pderiv ((betaDiagramOf P).row 0).toNat (wSum P t) = 0 := by
  have hn : (betaDiagramOf P).col (Fin.last n) = 0 := P.zeta_last
  have hM : 0 < P.xi 0 := by have := P.zeta_nonneg 0; have := zeta_lt_top P 0; omega
  unfold wSum
  simp only [map_sum]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
  split_ifs with hc
  · rw [(pderiv _).leibniz, (pderiv _).leibniz, pderiv_adjugate_left _ hn,
      pderiv_adjugate_top _ hn, pderiv_letterOf (by change 0 < (P.xi 0).toNat; omega)]
    have := xi_le_top P r
    rw [if_neg (by change ¬ _ = ((P.xi 0).toNat : ℤ); omega)]
    simp
  · exact map_zero _

/-- Below `M`, `W_t` is a combination of the coupled products. -/
theorem wSum_lt {t : ℤ} (ht : t < P.xi 0) :
    wSum P t = ∑ d ∈ range ((P.xi 0).toNat + 1), letterOf (X : ℕ → CohRing) (d + t - P.xi 0) *
      ∑ r, ∑ c, if P.xi r - P.zeta c = (d : ℤ) then
        adjugate (fm (betaDiagramOf P)) (Fin.last n) r * adjugate (fm (betaDiagramOf P)) c 0
      else 0 := by
  unfold wSum
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  symm
  rw [if_pos (by have := P.zeta_nonneg c; omega)]
  have h1 := xi_le_top P r
  have h2 := P.zeta_nonneg c
  by_cases hd : 0 ≤ P.xi r - P.zeta c
  · rw [Finset.sum_eq_single (P.xi r - P.zeta c).toNat]
    · rw [if_pos (by omega)]
      rw [show (((P.xi r - P.zeta c).toNat : ℕ) : ℤ) + t - P.xi 0 =
        P.xi r + t - P.xi 0 - P.zeta c by omega]
      ring
    · intro d _ hd'; rw [if_neg (by omega), mul_zero]
    · intro hd'; exfalso; apply hd'; rw [mem_range]; omega
  · rw [letterOf, if_pos (by omega), mul_zero]
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [if_neg (by omega), mul_zero]

variable {P}

/-- **The neutral coefficients agree.** -/
theorem wSum_eq {V V' : Profile n} (hM : V.xi 0 = V'.xi 0) (h : V.schur = V'.schur)
    (hJ : ∀ a : ℤ, 2 ≤ a → a < V.xi 0 → cohSchur (betaDiagramOf V) ∣ allJ V V' a) (t : ℤ) :
    wSum V t = wSum V' t := by
  have he := cohSchur_eq_of_profile h
  have hκ := cohCorner_eq_of_profile h
  by_cases ht : t < V.xi 0
  · rw [wSum_lt V ht, wSum_lt V' (by rw [← hM]; exact ht), ← hM]
    refine Finset.sum_congr rfl fun d _ => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [letterOf, if_pos (by push_cast; omega), zero_mul, zero_mul]
    · congr 1
      have k1 := coupled_generic V hd
      have k2 := coupled_generic V' hd
      change _ = ∑ r, ∑ c, if V.xi r - V.zeta c = (d : ℤ) then
        adjugate (fm (betaDiagramOf V)) (Fin.last n) r * adjugate (fm (betaDiagramOf V)) c 0
          else 0 at k1
      change _ = ∑ r, ∑ c, if V'.xi r - V'.zeta c = (d : ℤ) then
        adjugate (fm (betaDiagramOf V')) (Fin.last n) r * adjugate (fm (betaDiagramOf V')) c 0
          else 0 at k2
      rw [← k1, ← k2, he, hκ]
  · push Not at ht
    set a := t - V.xi 0 + 1 with ha
    have hcut : cohSchur (betaDiagramOf V) ∣ cutSum V a - cutSum V' a := by
      by_cases ha1 : a = 1
      · rw [ha1]
        exact dvd_sub (dvd_cutSum_one V) (he ▸ dvd_cutSum_one V')
      by_cases haM : V.xi 0 ≤ a
      · rw [cutSum_of_top_le V haM, cutSum_of_top_le V' (by rw [← hM]; exact haM), sub_zero]
        exact dvd_zero _
      · have h2 := hJ a (by omega) (by omega)
        rw [allJ_eq_cutSum V V' hM] at h2
        exact (dvd_neg).mp h2
    have d1 := dvd_cutSum_wSum V (a := a) (by omega)
    have d2 := dvd_cutSum_wSum V' (a := a) (by omega)
    rw [show a + V.xi 0 - 1 = t by omega] at d1
    rw [show a + V'.xi 0 - 1 = t by omega, ← he, ← hκ] at d2
    have hdiv : cohSchur (betaDiagramOf V) ∣ wSum V t - wSum V' t := by
      have := dvd_add (dvd_sub (dvd_mul_of_dvd_right hcut (cohCorner (betaDiagramOf V))) d1) d2
      convert this using 1; ring
    have hpd : pderiv ((betaDiagramOf V).row 0).toNat (wSum V t - wSum V' t) = 0 := by
      rw [map_sub, pderiv_wSum V, show (betaDiagramOf V).row 0 = (betaDiagramOf V').row 0 from hM,
        pderiv_wSum V', sub_zero]
    exact sub_eq_zero.mp (eq_zero_of_dvd_of_pderiv (betaDiagramOf V) (betaDiagramOf_connected V)
      V.zeta_last hpd hdiv)

end Neutral

/-! ### The coframe form -/

section Coframes

variable {n : ℕ} (P : Profile n)

local notation "ι" => algebraMap CohRing CohField

theorem algebraMap_cohCorner_ne_zero : ι (cohCorner (betaDiagramOf P)) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective CohRing CohField)).mpr
    (cohCorner_ne_zero (betaDiagramOf_connected P))

theorem largestLabel_betaDiagramOf : (betaDiagramOf P).largestLabel = P.xi 0 := by
  unfold BetaDiagram.largestLabel
  change P.xi 0 - P.zeta (Fin.last n) = _
  rw [P.zeta_last, sub_zero]

/-- The right coframe, scaled by the corner, is the right boundary of the adjugate. -/
theorem smul_coframe_eq_sum :
    ι (cohCorner (betaDiagramOf P)) • coframe (betaDiagramOf P) =
      ∑ c, Polynomial.C (ι (adjugate (fm (betaDiagramOf P)) c 0)) *
        Polynomial.X ^ (P.zeta c).toNat := by
  ext i
  rw [Polynomial.coeff_smul, Polynomial.finset_sum_coeff, smul_eq_mul]
  simp only [Polynomial.coeff_C_mul_X_pow]
  have h := keyAdj_top (betaDiagramOf P) P.zeta_last (betaDiagramOf_connected P) i
  rw [keyAdj_top_zero _ P.zeta_last] at h
  rw [← h, keyAdj_row, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := P.zeta_nonneg c
  change ι (if P.zeta c = (i : ℤ) then _ else 0) = _
  by_cases hc : P.zeta c = i
  · rw [if_pos hc, if_pos (by omega)]
  · rw [if_neg hc, if_neg (by omega), map_zero]

/-- The numerator of the left coframe, scaled by the corner, read off the left boundary. -/
theorem smul_numerator_rotation_coeff (v : ℕ) :
    ι (cohCorner (betaDiagramOf P)) * (numerator (betaDiagramOf P).rotation).coeff v =
      if (v : ℤ) < P.xi 0 then ι (∑ r, adjugate (fm (betaDiagramOf P)) (Fin.last n) r *
        letterOf (X : ℕ → CohRing) (v - P.xi 0 + P.xi r)) else 0 := by
  set D := betaDiagramOf P
  have hspan : (span D.rotation : ℤ) = P.xi 0 := by
    rw [span_cast, BetaDiagram.rotation_largestLabel, largestLabel_betaDiagramOf]
  by_cases hv : (v : ℤ) < P.xi 0
  · rw [if_pos hv]
    have h := keyAdj_numerator D.rotation (BetaDiagram.rotation_col_last D P.zeta_last)
      (betaDiagramOf_connected P).rotation (z := v) (by omega)
    rw [keyAdj_top_zero _ (BetaDiagram.rotation_col_last D P.zeta_last), cohCorner, cornerOf_rotation] at h
    change _ = ι (cohCorner D) * _ at h
    rw [← h]
    congr 1
    refine Fintype.sum_equiv (Fin.revPerm (n := n + 1)) _ _ fun c => ?_
    rw [adjugate_rotation, Fin.rev_zero, Fin.revPerm_apply, BetaDiagram.rotation_col,
      largestLabel_betaDiagramOf]
    congr 2
    change (v : ℤ) - (P.xi 0 - P.xi c.rev) = (v : ℤ) - P.xi 0 + P.xi c.rev
    ring
  · rw [if_neg hv, show numerator D.rotation = numeratorOf cohLetters D.rotation from rfl,
      numeratorOf_coeff, if_neg (by omega), mul_zero]

/-- **The neutral coefficients are the coefficients of `κ² G Q`.** -/
theorem coeff_coframe_mul_numerator (t : ℕ) :
    ι (cohCorner (betaDiagramOf P)) ^ 2 *
        (coframe (betaDiagramOf P) * numerator (betaDiagramOf P).rotation).coeff t =
      ι (wSum P t) := by
  set D := betaDiagramOf P
  set κ := ι (cohCorner D)
  have e : κ ^ 2 * (coframe D * numerator D.rotation).coeff t =
      ((κ • coframe D) * numerator D.rotation).coeff t * κ := by
    rw [smul_mul_assoc, Polynomial.coeff_smul, smul_eq_mul]; ring
  rw [e, smul_coframe_eq_sum, Finset.sum_mul, Polynomial.finset_sum_coeff, Finset.sum_mul]
  unfold wSum
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', map_sum]
  have hc0 := P.zeta_nonneg c
  by_cases hct : (P.zeta c).toNat ≤ t
  · rw [if_pos hct, mul_assoc, mul_comm _ κ, smul_numerator_rotation_coeff P]
    by_cases hlt : (((t - (P.zeta c).toNat : ℕ)) : ℤ) < P.xi 0
    · rw [if_pos hlt, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [if_pos (by push_cast [hct] at hlt; omega), map_mul, map_mul]
      have : ((t - (P.zeta c).toNat : ℕ) : ℤ) - P.xi 0 + P.xi r =
          P.xi r + t - P.xi 0 - P.zeta c := by push_cast [hct]; omega
      rw [this, map_mul]; ring
    · rw [if_neg hlt, mul_zero]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg (by push_cast [hct] at hlt; omega), map_zero]
  · rw [if_neg hct, mul_zero, zero_mul]
    symm
    refine Finset.sum_eq_zero fun r _ => ?_
    have := xi_le_top P r
    split_ifs
    · rw [letterOf, if_pos (by omega), mul_zero, map_zero]
    · exact map_zero _

/-- **The neutral identity.**  If every `J_a`, `2 ≤ a < M`, is divisible by the whole
polynomial, then `G Q = G' Q'`. -/
theorem neutral_identity {V V' : Profile n} (hM : V.xi 0 = V'.xi 0) (h : V.schur = V'.schur)
    (hJ : ∀ a : ℤ, 2 ≤ a → a < V.xi 0 → cohSchur (betaDiagramOf V) ∣ allJ V V' a) :
    coframe (betaDiagramOf V) * numerator (betaDiagramOf V).rotation =
      coframe (betaDiagramOf V') * numerator (betaDiagramOf V').rotation := by
  ext t
  have h1 := coeff_coframe_mul_numerator V t
  have h2 := coeff_coframe_mul_numerator V' t
  rw [wSum_eq hM h hJ, ← h2, ← cohCorner_eq_of_profile h] at h1
  exact mul_left_cancel₀ (pow_ne_zero 2 (algebraMap_cohCorner_ne_zero V)) h1

end Coframes

end SkewRibbonRecognition.Endpoints
