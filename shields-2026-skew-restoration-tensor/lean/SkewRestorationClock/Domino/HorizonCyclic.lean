/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HorizonCyclic.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.LastHead
import SkewRestorationClock.Domino.HorizonPeriodSum
import SkewRestorationClock.Domino.InitialPeriod
import SkewRestorationClock.Domino.UnitSignal

/-!
# The cyclic products on the last head

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:lift-horizon`): "The phase-`w` column in `eq:period-sum` therefore gives equal
derivatives."

Notation: `U_i` the finite signals, `û_i` the cyclic ones, `a_i U^c`-scaled, `V_i = 𝓗 U_i`.

* `strip_projConst_row0`: the row `0` of the `t = 0` projection of a strip is
  `Σ_{i ≥ k} L(0, i) [z^{i - k}] V` (`a = û_0⁻¹`).
* `head_identity`: for the strips `S₁, S₂` with `L₂(a, b) = L₁(w - b, w - a)` on the head block and
  a cut after `w`, `Σ_b L₁(b, w) V₂(c - b) + Σ_b L₂(b, w) V₁(c - b)` is the sum of the entries
  `(0, w - c)` of the projections of `S₁` and `S₂`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem a_mul_uhat0 (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    S.a * coeff 0 S.û = 1 := by
  have h := AnyStrip.U_eq hp S 0 (by omega)
  rw [coeff_zero_anyU] at h
  exact h.symm

theorem coeff_HU_eq (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {n : ℕ} (hn : n < 2 * p) :
    coeff n (jtSeries * S.U) = S.a * coeff n (jtSeries * S.û) := by
  have h1 : ∀ m, m < 2 * p → coeff m S.U = coeff m (C S.a * S.û) := fun m hm => by
    rw [AnyStrip.U_eq hp S m hm, coeff_C_mul]
  have := coeff_mul_congr_lt (f := jtSeries) (f' := jtSeries) (N := 2 * p) (fun _ _ => rfl) h1 n hn
  rw [this, ← mul_assoc, mul_comm jtSeries (C S.a), mul_assoc, coeff_C_mul]

/-- **Row `0` of the `t = 0` projection of a strip.** -/
theorem strip_projConst_row0 (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) (k : Fin p) :
    projConst S ⟨0, hp⟩ k = ∑ i : Fin p, if (k : ℕ) ≤ i then
      constM S.L ⟨0, hp⟩ i * coeff ((i : ℕ) - k) (jtSeries * S.U) else 0 := by
  rw [projConst_eq_toep]
  simp only [Matrix.mul_apply]
  have hrow : ∀ x : Fin p, ∑ y : Fin p, toep p (S.û⁻¹) ⟨0, hp⟩ y * constM S.L y x =
      S.a * constM S.L ⟨0, hp⟩ x := by
    intro x
    rw [Finset.sum_eq_single ⟨0, hp⟩]
    · rw [toep, constM_phaseMat, if_pos le_rfl]
      have h1 : coeff 0 (S.û⁻¹) = S.a := by
        rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
        have := a_mul_uhat0 hp S
        rw [coeff_zero_eq_constantCoeff_apply] at this
        exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact this)
      simp [h1]
    · intro y _ hy
      rw [toep, constM_phaseMat, if_neg (by
        intro h; apply hy; apply Fin.ext; simp at h ⊢; omega), zero_mul]
    · intro h; exact absurd (mem_univ _) h
  simp only [hrow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toep, constM_phaseMat]
  by_cases hki : (k : ℕ) ≤ i
  · rw [if_pos hki, if_pos hki, coeff_HU_eq hp S (by have := i.2; omega)]; ring
  · rw [if_neg hki, if_neg hki]; ring

/-- The cut vanishing for a strip with head data: `L(c, i) = 0` for `c ≤ w < i`. -/
theorem strip_cut_zero {w : ℕ} (S : AnyStrip LambdaField p jtSeries) (h : HeadData w S)
    {c i : Fin p} (hc : (c : ℕ) ≤ w) (hi : w < (i : ℕ)) : constM S.L c i = 0 := by
  have hlow : ∀ i c : Fin p, i < c → toep p (jtSeries : LambdaField⟦X⟧) i c = 0 := by
    intro i c h
    rw [toep, constM_phaseMat, if_neg (by simp only [Fin.lt_def] at h; omega)]
  cases S with
  | inp S =>
    exact L_cut_zero (SkewRestorationClock.Domino.IsPaddedInverse.constM S.hL) hlow h.2.2.2 hc hi
  | out S =>
    exact L_cut_zero (SkewRestorationClock.Domino.IsPaddedInverse.constM S.hL) hlow h.2.2.2 hc hi

/-- The head block of the inverse of the turned strip is the reversed transpose of that of the
source strip. -/
def TurnHead (w : ℕ) (hw : w < p) (S S' : AnyStrip LambdaField p jtSeries) : Prop :=
  ∀ (a b : ℕ) (ha : a ≤ w) (hb : b ≤ w), constM S'.L ⟨a, by omega⟩ ⟨b, by omega⟩ =
    constM S.L ⟨w - b, by omega⟩ ⟨w - a, by omega⟩

theorem TurnHead.symm {w : ℕ} {hw : w < p} {S S' : AnyStrip LambdaField p jtSeries}
    (h : TurnHead w hw S S') : TurnHead w hw S' S := by
  intro a b ha hb
  have := h (w - b) (w - a) (by omega) (by omega)
  have e1 : w - (w - a) = a := by omega
  have e2 : w - (w - b) = b := by omega
  simp only [e1, e2] at this
  exact this.symm

/-- **The entry `(0, w - c)` of the projection of the turned strip.** -/
theorem proj_row0_eq (hp : 0 < p) {w : ℕ} (hw : w < p) {S S' : AnyStrip LambdaField p jtSeries}
    (hS' : HeadData w S') (h : TurnHead w hw S S') {c : ℕ} (hc : c ≤ w) :
    projConst S' ⟨0, hp⟩ ⟨w - c, by omega⟩ =
      ∑ j ∈ Finset.range (c + 1), constM S.L ⟨j % p, Nat.mod_lt _ hp⟩ ⟨w, hw⟩ *
        coeff (c - j) (jtSeries * S'.U) := by
  classical
  rw [strip_projConst_row0]
  set T : Finset (Fin p) := Finset.univ.filter (fun i : Fin p => w - c ≤ (i : ℕ) ∧ (i : ℕ) ≤ w)
    with hT
  have hsub : ∀ i : Fin p, i ∉ T → (if w - c ≤ (i : ℕ) then
      constM S'.L ⟨0, hp⟩ i * coeff ((i : ℕ) - (w - c)) (jtSeries * S'.U) else 0) = 0 := by
    intro i hi
    by_cases h1 : w - c ≤ (i : ℕ)
    · rw [if_pos h1]
      have h2 : w < (i : ℕ) := by
        by_contra h3; push Not at h3
        exact hi (by simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, h3⟩)
      rw [strip_cut_zero S' hS' (c := ⟨0, hp⟩) (by simp) h2, zero_mul]
    · rw [if_neg h1]
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => hsub i hi)]
  refine Finset.sum_nbij' (fun i : Fin p => w - (i : ℕ))
    (fun j : ℕ => (⟨(w - j) % p, Nat.mod_lt _ hp⟩ : Fin p)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_range]; omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro i hi
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    apply Fin.ext
    show (w - (w - (i : ℕ))) % p = i
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    show w - (w - j) % p = j
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro i hi
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [if_pos hi.1]
    have h1 := h 0 i (by omega) hi.2
    have e1 : (⟨0, by omega⟩ : Fin p) = ⟨0, hp⟩ := rfl
    simp only [e1] at h1
    rw [h1]
    have e2 : (⟨w - 0, by omega⟩ : Fin p) = ⟨w, hw⟩ := by apply Fin.ext; simp
    rw [e2]
    have e3 : (i : ℕ) - (w - c) = c - (w - (i : ℕ)) := by omega
    rw [e3]
    have e5 : (⟨(w - (i : ℕ)) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨w - (i : ℕ), by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [e5]

/-- The difference of the scaled cyclic signal and the finite signal. -/
noncomputable def sigDiff (S : AnyStrip LambdaField p jtSeries) : LambdaField⟦X⟧ :=
  C S.a * S.û - S.U

theorem coeff_sigDiff_lt (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {n : ℕ} (hn : n < 2 * p) :
    coeff n (sigDiff S) = 0 := by
  unfold sigDiff
  rw [map_sub, coeff_C_mul, AnyStrip.U_eq hp S n hn, sub_self]

theorem coeff_sigDiff_head (hp : 0 < p) {w : ℕ} (hw : w < p) (S : AnyStrip LambdaField p jtSeries)
    (h : HeadData w S) {b : ℕ} (hb : b ≤ w) :
    coeff (2 * p + b) (sigDiff S) =
      -(coeff (2 * p + w) (jtSeries * S.U) * constM S.L ⟨b, by omega⟩ ⟨w, hw⟩) := by
  unfold sigDiff
  rw [map_sub, coeff_C_mul]
  have := anyStrip_disc hp hw S h ⟨b, by omega⟩ hb
  simp only at this
  linear_combination -this

/-- The coefficient of a product with a series vanishing below `2p`, through the head. -/
theorem coeff_mul_sigDiff (hp : 0 < p) {w : ℕ} (hw : w < p) (S : AnyStrip LambdaField p jtSeries)
    (h : HeadData w S) (V : LambdaField⟦X⟧) {c : ℕ} (hc : c ≤ w) :
    coeff (2 * p + c) (sigDiff S * V) = -(coeff (2 * p + w) (jtSeries * S.U) *
      ∑ b ∈ Finset.range (c + 1), constM S.L ⟨b % p, Nat.mod_lt _ hp⟩ ⟨w, hw⟩ * coeff (c - b) V) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e : 2 * p + c + 1 = 2 * p + (c + 1) := by ring
  simp only [Nat.succ_eq_add_one]
  rw [e, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range (2 * p), coeff x (sigDiff S) * coeff (2 * p + c - x) V = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [coeff_sigDiff_lt hp S (Finset.mem_range.mp hx), zero_mul]
  rw [h0, zero_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' := Finset.mem_range.mp hb
  rw [coeff_sigDiff_head hp hw S h (by omega)]
  have e1 : (⟨b, by omega⟩ : Fin p) = ⟨b % p, Nat.mod_lt _ hp⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  have e2 : 2 * p + c - (2 * p + b) = c - b := by omega
  rw [e2, e1]; ring

theorem X_pow_dvd_sigDiff (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    (X : LambdaField⟦X⟧) ^ (2 * p) ∣ sigDiff S :=
  (PowerSeries.X_pow_dvd_iff).mpr fun n hn => coeff_sigDiff_lt hp S hn

theorem coeff_sigDiff_mul_lt (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (V : LambdaField⟦X⟧) {n : ℕ} (hn : n < 2 * p) : coeff n (sigDiff S * V) = 0 :=
  (PowerSeries.X_pow_dvd_iff).mp (Dvd.dvd.mul_right (X_pow_dvd_sigDiff hp S) V) n hn

/-- **Expansion of the cyclic product through degree `4p - 1`.** -/
theorem cyc_product_expand (hp : 0 < p) (S₁ S₂ : AnyStrip LambdaField p jtSeries) {n : ℕ}
    (hn : n < 4 * p) :
    coeff n (jtSeries * ((C S₁.a * S₁.û) * (C S₂.a * S₂.û))) =
      coeff n (jtSeries * (S₁.U * S₂.U)) + coeff n (sigDiff S₁ * (jtSeries * S₂.U)) +
        coeff n (sigDiff S₂ * (jtSeries * S₁.U)) := by
  have e1 : C S₁.a * S₁.û = sigDiff S₁ + S₁.U := by unfold sigDiff; ring
  have e2 : C S₂.a * S₂.û = sigDiff S₂ + S₂.U := by unfold sigDiff; ring
  have hD : (X : LambdaField⟦X⟧) ^ (4 * p) ∣ jtSeries * (sigDiff S₁ * sigDiff S₂) := by
    have : (X : LambdaField⟦X⟧) ^ (4 * p) = X ^ (2 * p) * X ^ (2 * p) := by
      rw [← pow_add]; ring_nf
    rw [this]
    exact Dvd.dvd.mul_left (mul_dvd_mul (X_pow_dvd_sigDiff hp S₁) (X_pow_dvd_sigDiff hp S₂)) _
  have h0 : coeff n (jtSeries * (sigDiff S₁ * sigDiff S₂)) = 0 :=
    (PowerSeries.X_pow_dvd_iff).mp hD n hn
  have : jtSeries * ((C S₁.a * S₁.û) * (C S₂.a * S₂.û)) =
      jtSeries * (S₁.U * S₂.U) + sigDiff S₁ * (jtSeries * S₂.U) +
        sigDiff S₂ * (jtSeries * S₁.U) + jtSeries * (sigDiff S₁ * sigDiff S₂) := by
    rw [e1, e2]; ring
  rw [this, map_add, map_add, map_add, h0, add_zero]

/-- The data of the last head for the four strips of a lift context. -/
structure HorizonData (w : ℕ) (hw : w < p) (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) :
    Prop where
  head₁ : HeadData w S₁
  head₂ : HeadData w S₂
  head₃ : HeadData w S₃
  head₄ : HeadData w S₄
  turn₁₂ : TurnHead w hw S₁ S₂
  turn₃₄ : TurnHead w hw S₃ S₄
  chi₂ : coeff (2 * p + w) (jtSeries * S₂.U) = coeff (2 * p + w) (jtSeries * S₁.U)
  chi₃ : coeff (2 * p + w) (jtSeries * S₃.U) = coeff (2 * p + w) (jtSeries * S₁.U)
  chi₄ : coeff (2 * p + w) (jtSeries * S₄.U) = coeff (2 * p + w) (jtSeries * S₁.U)

/-- **The cyclic products agree through degree `2p + w`.** -/
theorem cyc_products_head {r w q h b x : ℕ} {PF PH : Profile (r + 1)} {χ χ' : Chart}
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (hw : w < p)
    (hd : HorizonData w hw S₁ S₂ S₃ S₄) :
    ∀ n, n < 2 * p + w + 1 →
      coeff n (jtSeries * ((C S₁.a * S₁.û) * (C S₂.a * S₂.û))) =
        coeff n (jtSeries * ((C S₃.a * S₃.û) * (C S₄.a * S₄.û))) := by
  have hp : 0 < p := by have := ctx.setting.hp; omega
  intro n hn
  rw [cyc_product_expand hp S₁ S₂ (by omega), cyc_product_expand hp S₃ S₄ (by omega),
    horizonProducts p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx n (by omega)]
  by_cases hn2 : n < 2 * p
  · rw [coeff_sigDiff_mul_lt hp S₁ _ hn2, coeff_sigDiff_mul_lt hp S₂ _ hn2,
      coeff_sigDiff_mul_lt hp S₃ _ hn2, coeff_sigDiff_mul_lt hp S₄ _ hn2]
  · obtain ⟨c, rfl⟩ : ∃ c, n = 2 * p + c := ⟨n - 2 * p, by omega⟩
    have hc : c ≤ w := by omega
    rw [coeff_mul_sigDiff hp hw S₁ hd.head₁ _ hc, coeff_mul_sigDiff hp hw S₂ hd.head₂ _ hc,
      coeff_mul_sigDiff hp hw S₃ hd.head₃ _ hc, coeff_mul_sigDiff hp hw S₄ hd.head₄ _ hc]
    have p2 := proj_row0_eq hp hw hd.head₂ hd.turn₁₂ hc
    have p1 := proj_row0_eq hp hw hd.head₁ hd.turn₁₂.symm hc
    have p4 := proj_row0_eq hp hw hd.head₄ hd.turn₃₄ hc
    have p3 := proj_row0_eq hp hw hd.head₃ hd.turn₃₄.symm hc
    rw [← p2, ← p1, ← p4, ← p3, hd.chi₂, hd.chi₃, hd.chi₄]
    -- the period sum at output `0`, input `w - c`
    have hps := horizonPeriodSum_lt ctx (w - c) 0 (by omega)
    have hk : (w - c) < p := by omega
    have h0 := cycProj_const_apply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
      cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) ⟨0, hp⟩ ⟨w - c, hk⟩
    simp only at h0
    rw [hps] at h0
    simp only [Matrix.sub_apply, Matrix.add_apply, map_sub, map_add] at h0
    have e : ∀ S : AnyStrip LambdaField p jtSeries,
        constantCoeff (cycProj S.L jtSeries S.û ⟨0, hp⟩ ⟨w - c, hk⟩) =
          projConst S ⟨0, hp⟩ ⟨w - c, hk⟩ := fun S => rfl
    rw [e, e, e, e] at h0
    linear_combination (-(coeff (2 * p + w) (jtSeries * S₁.U))) * h0

/-- **The paired projection identity on positive inputs, from the cyclic products.** -/
theorem period_sum_any_cyc (hp : 0 < p) {N : ℕ} (hpN : p < N) (hN : N ≤ 3 * p)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hW' : ∀ n, n < N → coeff n (jtSeries * ((C S₁.a * S₁.û) * (C S₂.a * S₂.û))) =
      coeff n (jtSeries * ((C S₃.a * S₃.û) * (C S₄.a * S₄.û))))
    {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n < N) :
    coeff n ((cycApply (cycProj S₁.L jtSeries S₁.û) (X ^ k) +
        cycApply (cycProj S₂.L jtSeries S₂.û) (X ^ k)) -
      (cycApply (cycProj S₃.L jtSeries S₃.û) (X ^ k) +
        cycApply (cycProj S₄.L jtSeries S₄.û) (X ^ k))) = 0 :=
  cyc_period_sum_to hp (by simp [constantCoeff_jtSeries]) hpN hN
    (hder_jtSeries_to (3 * p)) S₁.isCycSignal S₂.isCycSignal S₃.isCycSignal S₄.isCycSignal
    (S₁.a_ne hp) (S₂.a_ne hp) (S₃.a_ne hp) (S₄.a_ne hp) (S₁.û_const_ne hp) (S₂.û_const_ne hp)
    (S₃.û_const_ne hp) (S₄.û_const_ne hp) hW' hk hn

/-- **The paired projection identity on every input, from the cyclic products.** -/
theorem period_sum_inputs_cyc (hp : 0 < p) {N : ℕ} (hpN : 2 * p ≤ N) (hN : N ≤ 3 * p)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hW' : ∀ n, n < N → coeff n (jtSeries * ((C S₁.a * S₁.û) * (C S₂.a * S₂.û))) =
      coeff n (jtSeries * ((C S₃.a * S₃.û) * (C S₄.a * S₄.û))))
    (k : ℕ) {n : ℕ} (hn : n < N) :
    coeff n ((cycApply (cycProj S₁.L jtSeries S₁.û) (X ^ k) +
        cycApply (cycProj S₂.L jtSeries S₂.û) (X ^ k)) -
      (cycApply (cycProj S₃.L jtSeries S₃.û) (X ^ k) +
        cycApply (cycProj S₄.L jtSeries S₄.û) (X ^ k))) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero]
    set Δ1 := (cycApply (cycProj S₁.L jtSeries S₁.û) 1 + cycApply (cycProj S₂.L jtSeries S₂.û) 1) -
      (cycApply (cycProj S₃.L jtSeries S₃.û) 1 + cycApply (cycProj S₄.L jtSeries S₄.û) 1) with hΔ
    by_cases hnp : n < p
    · have h := period_sum_any_cyc hp (by omega) hN S₁ S₂ S₃ S₄ hW' (k := p) hp (n := n + p)
        (by omega)
      rw [cycApply_X_pow_eq hp, cycApply_X_pow_eq hp, cycApply_X_pow_eq hp,
        cycApply_X_pow_eq hp] at h
      have h' : coeff (n + p) (X ^ p * Δ1 : LambdaField⟦X⟧) = 0 := by
        rw [hΔ]; simpa [mul_add, mul_sub] using h
      rw [coeff_X_pow_mul] at h'
      exact h'
    · rw [hΔ, S₁.cycApply_one hp, S₂.cycApply_one hp, S₃.cycApply_one hp, S₄.cycApply_one hp]
      have hn0 : n ≠ 0 := by omega
      cases S₁.isInp <;> cases S₂.isInp <;> cases S₃.isInp <;> cases S₄.isInp <;>
        simp [coeff_one, hn0]
  · exact period_sum_any_cyc hp (by omega) hN S₁ S₂ S₃ S₄ hW' hk hn

/-- **`HorizonPeriodSum` from the last-head data.**  If the four strips of every lift context have
the head data of `HorizonData`, the paired projection identity holds through degree `2p + w`. -/
theorem horizonPeriodSum_of_data
    (hG : ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
      (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
      (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄) (hw : w < p),
        HorizonData w hw S₁ S₂ S₃ S₄) : HorizonPeriodSum := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx k n hn
  have hp : 0 < p := by have := ctx.setting.hp; omega
  have hw := ctx.setting.hw
  have key := period_sum_inputs_cyc hp (N := 2 * p + w + 1) (by omega) (by omega) S₁ S₂ S₃ S₄
    (cyc_products_head ctx hw (hG p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hw)) k (n := n)
    (by omega)
  rw [cycApply_sub, cycApply_sub, cycApply_add]
  rw [← key]
  congr 1
  ring

end SkewRestorationClock.Domino
