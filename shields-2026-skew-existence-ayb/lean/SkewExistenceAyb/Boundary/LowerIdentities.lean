/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Width

/-!
# The identities of a lower triangular comparison

Formalizes `eq:lower-match`, `eq:proper-block` and `eq:proper-period` of
`shields-2026-skew-existence-ayb.tex` (`subsec:local-borders`).

`[X]_{ij} = X_{i,N-j}`.  This file proves `eq:proper-block` and `eq:proper-period` for the raw
rows `[Q_G - Q_F] = [X] M_W`, conjugating the intrinsic raw rows of the item.  The printed forms,
with `[X]` on both sides, are `proper_block_X` and `proper_period_X` in
`SkewExistenceAyb.EquationsLate.ProperBlock`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N a l : ℕ}

namespace Coequal

variable {F G : Diagram}

/-- `k_i = [X]_{ii}`. -/
noncomputable def diagK (h : Coequal F G N) (i : ℕ) : HField := ent h.xM i (N - i)

end Coequal

namespace Matched

variable {F G D D' : Diagram} {h : Coequal F G N}

/-- `β = U_{D'} / U_D`. -/
noncomputable def beta (M : Matched (D := D) (D' := D') h a l) : PowerSeries HField :=
  uS M.right.connected * (uS M.left.connected)⁻¹

/-- `R = U_G / U_F`. -/
noncomputable def _root_.SkewExistenceAyb.Coequal.ratio (h : Coequal F G N) :
    PowerSeries HField := uS h.right * (uS h.left)⁻¹

theorem lt_top (M : Matched (D := D) (D' := D') h a l) : a + l < N :=
  h.span_left ▸ M.left.lt_span

/-- The row of the opening. -/
theorem lower_row (M : Matched (D := D) (D' := D') h a l) {y : ℕ} (hy : y ≤ l) :
    ent h.xM a (N - (a + l - y))
      = (coeff y (M.left.mu h.left) - coeff y (M.right.mu h.right))
        * (chi M.left.connected)⁻¹ := by
  rw [h.ent_xM, M.right.opening_row h.right h.span_right hy,
    M.left.opening_row h.left h.span_left hy, M.chi_eq]
  ring

/-- **The multipliers agree below the width.** -/
theorem lower_mu (M : Matched (D := D) (D' := D') h a l) (hl : h.Lower) :
    ∀ y < l, coeff y (M.left.mu h.left) = coeff y (M.right.mu h.right) := by
  intro y hy
  have hN := M.lt_top
  have h0 : ent h.xM a (N - (a + l - y)) = 0 := hl _ _ (by omega) (by omega)
  rw [M.lower_row hy.le] at h0
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp h0).resolve_right (inv_ne_zero (chi_ne_zero _)))

theorem lower_nu (M : Matched (D := D) (D' := D') h a l) (hl : h.Lower) :
    ∀ k < l, coeff k (M.left.nu h.left) = coeff k (M.right.nu h.right) := by
  intro k hk
  have c1 : PowerSeries.constantCoeff (M.left.mu h.left) ≠ 0 := by
    rw [(constantCoeff_nu M.left h.left).2]; exact one_ne_zero
  have c2 : PowerSeries.constantCoeff (M.right.mu h.right) ≠ 0 := by
    rw [(constantCoeff_nu M.right h.right).2]; exact one_ne_zero
  have hμ : Agree (l - 1) (M.left.mu h.left) (M.right.mu h.right) := fun j hj =>
    M.lower_mu hl j (by omega)
  have hmul : Agree (l - 1) (M.left.nu h.left * M.left.mu h.left)
      (M.right.nu h.right * M.right.mu h.right) := fun j hj => M.nu_mul_mu j (by omega)
  have := hmul.mul (hμ.inv c1 c2)
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ c1, mul_one, mul_assoc,
    PowerSeries.mul_inv_cancel _ c2, mul_one] at this
  exact this k (by omega)

/-- `β = R (ν' / ν)`. -/
theorem beta_eq (M : Matched (D := D) (D' := D') h a l) :
    M.beta = h.ratio * (M.right.nu h.right * (M.left.nu h.left)⁻¹) := by
  have e : ∀ {A E : Diagram} (hE : ItemOf A a l E) (hA : IsConnectedSkew A),
      uS hE.connected = hE.nu hA * uS hA := by
    intro A E hE hA
    rw [ItemOf.nu, mul_assoc, mul_comm _ (uS hA), uS_mul_inv, mul_one]
  rw [beta, Coequal.ratio, e M.right h.right, e M.left h.left, PowerSeries.mul_inv_rev]
  ring

/-- **`eq:lower-match`, `β = R mod z^l` and `χ_D k_a = β[l] - R[l]`.** -/
theorem lower_beta (M : Matched (D := D) (D' := D') h a l) (hl : h.Lower) (hl0 : 0 < l) :
    (∀ k < l, coeff k M.beta = coeff k h.ratio) ∧
      chi M.left.connected * h.diagK a = coeff l M.beta - coeff l h.ratio := by
  have c1 := (constantCoeff_nu M.left h.left).1
  have c2 := (constantCoeff_nu M.right h.right).1
  have c10 : PowerSeries.constantCoeff (M.left.nu h.left) ≠ 0 := by rw [c1]; exact one_ne_zero
  have hR : PowerSeries.constantCoeff h.ratio = 1 := by
    rw [Coequal.ratio, map_mul, PowerSeries.constantCoeff_inv, uS, uS,
      PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one,
      mul_one]
  set δ := (M.right.nu h.right - M.left.nu h.left) * (M.left.nu h.left)⁻¹ with hδ
  have e : M.beta - h.ratio = h.ratio * δ := by
    have h1 := PowerSeries.mul_inv_cancel _ c10
    rw [M.beta_eq, hδ]
    linear_combination (h.ratio) * h1
  have hlow : ∀ k < l, coeff k (M.right.nu h.right - M.left.nu h.left) = 0 := fun k hk => by
    rw [map_sub, M.lower_nu hl k hk, sub_self]
  have hdvd : (PowerSeries.X : PowerSeries HField) ^ l ∣ h.ratio * δ := by
    refine Dvd.dvd.mul_left (Dvd.dvd.mul_right ?_ _) _
    exact PowerSeries.X_pow_dvd_iff.mpr hlow
  refine ⟨fun k hk => ?_, ?_⟩
  · have := PowerSeries.X_pow_dvd_iff.mp (e ▸ hdvd) k hk
    rwa [map_sub, sub_eq_zero] at this
  -- the coefficient `l`
  have htop : coeff l (h.ratio * δ)
      = coeff l (M.right.nu h.right) - coeff l (M.left.nu h.left) := by
    obtain ⟨q, hq⟩ := PowerSeries.X_pow_dvd_iff.mpr hlow
    have hq0 : PowerSeries.constantCoeff q
        = coeff l (M.right.nu h.right) - coeff l (M.left.nu h.left) := by
      have := congrArg (coeff l) hq
      rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
      exact this.symm
    have : h.ratio * δ = PowerSeries.X ^ l * (h.ratio * q * (M.left.nu h.left)⁻¹) := by
      rw [hδ, hq]; ring
    rw [this, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, hR,
      PowerSeries.constantCoeff_inv, c1, inv_one, one_mul, mul_one, hq0]
  have hμν : coeff l (M.right.nu h.right) - coeff l (M.left.nu h.left)
      = coeff l (M.left.mu h.left) - coeff l (M.right.mu h.right) := by
    have split : ∀ f g : PowerSeries HField, PowerSeries.constantCoeff f = 1 →
        PowerSeries.constantCoeff g = 1 → coeff l (f * g) = coeff l g
          + (∑ j ∈ Finset.range (l - 1), coeff (j + 1) f * coeff (l - (j + 1)) g)
          + coeff l f := by
      intro f g hf hg
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have : l.succ = (l - 1) + 1 + 1 := by omega
      rw [this, Finset.sum_range_succ, Finset.sum_range_succ']
      have e1 : l - 1 + 1 = l := by omega
      simp only [e1, Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        hf, hg, one_mul, mul_one]
      ring
    have h1 := M.nu_mul_mu l le_rfl
    rw [split _ _ c1 (constantCoeff_nu M.left h.left).2,
      split _ _ c2 (constantCoeff_nu M.right h.right).2] at h1
    have mid : ∑ j ∈ Finset.range (l - 1), coeff (j + 1) (M.left.nu h.left)
          * coeff (l - (j + 1)) (M.left.mu h.left)
        = ∑ j ∈ Finset.range (l - 1), coeff (j + 1) (M.right.nu h.right)
          * coeff (l - (j + 1)) (M.right.mu h.right) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [M.lower_nu hl (j + 1) (by omega), M.lower_mu hl (l - (j + 1)) (by omega)]
    rw [mid] at h1
    linear_combination -h1
  have hk : h.diagK a
      = (coeff l (M.left.mu h.left) - coeff l (M.right.mu h.right))
        * (chi M.left.connected)⁻¹ := by
    have := M.lower_row le_rfl
    rwa [Nat.add_sub_cancel] at this
  rw [← map_sub, e, htop, hμν, hk, mul_left_comm, mul_inv_cancel₀ (chi_ne_zero _), mul_one]

/-- The raw rows of the intrinsic comparison agree with the ambient ones below the width. -/
theorem lower_raw (M : Matched (D := D) (D' := D') h a l) (hl : h.Lower) {p : ℕ}
    (hp0 : 0 < p) (hp : p < l) (s : ℕ+) (_hs : (s : ℕ) ≤ l) :
    coeff p (qS M.right.connected s) - coeff p (qS M.left.connected s)
      = coeff p (qS h.right s) - coeff p (qS h.left s) := by
  have c1 : PowerSeries.constantCoeff (M.left.nu h.left) ≠ 0 := by
    rw [(constantCoeff_nu M.left h.left).1]; exact one_ne_zero
  have c2 : PowerSeries.constantCoeff (M.right.nu h.right) ≠ 0 := by
    rw [(constantCoeff_nu M.right h.right).1]; exact one_ne_zero
  have hν : Agree p (M.left.nu h.left) (M.right.nu h.right) := fun k hk =>
    M.lower_nu hl k (by omega)
  have e := congrArg (dh s) (M.zlog_diff p)
  rw [← hν.zl c1 c2 p le_rfl, sub_self, add_zero, dh_sub, dh_sub, dh_coeff_zlog, dh_coeff_zlog,
    dh_coeff_zlog, dh_coeff_zlog, ← mul_sub, ← mul_sub] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp0.ne') e

/-- **The intrinsic comparison is lower triangular too.** -/
theorem lower_intrinsic (M : Matched (D := D) (D' := D') h a l) (hl : h.Lower) :
    M.coequal.Lower := by
  intro i j hij hj
  have hN := M.lt_top
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [ent_of_lt _ (Nat.succ_pos l) (by omega)]
    exact M.coequal.xM_zero_row _
  have amb : ∀ s : ℕ+, i < s → (s : ℕ) ≤ l →
      coeff i (qS h.right s) - coeff i (qS h.left s) = 0 := by
    intro s hs hsl
    rw [h.log_row s (by omega) (by omega)]
    refine Finset.sum_eq_zero fun b hb => ?_
    have := Finset.mem_range.mp hb
    have h0 := hl i (N - b) (by omega) (by omega)
    rw [show N - (N - b) = b by omega] at h0
    rw [h0, zero_mul]
  refine row_zero_of_logs M.coequal (p := i) (q := l - i - 1) (by omega) (by omega)
    (fun s hs hsl => ?_) (l - j) (by omega)
  exact sub_eq_zero.mp
    ((M.lower_raw hl hi0 (by omega) s hsl).trans (amb s (by omega) hsl))

/-- **`eq:lower-match`, the interior diagonal** `k_{a+i} = k^D_i`. -/
theorem lower_diag (M : Matched (D := D) (D' := D') h a l) (hl : h.Lower) {i : ℕ} (hi0 : 0 < i)
    (hi : i < l) : h.diagK (a + i) = M.coequal.diagK i := by
  have hd := M.diff (x := i) (y := l - i) hi.le (Nat.sub_le _ _)
    (fun k hk => M.lower_nu hl k (by omega)) (fun k hk => M.lower_mu hl k (by omega))
  rw [show a + l - (l - i) = a + i by omega] at hd
  unfold Coequal.diagK
  have zlow : ∀ p ≤ i, ∀ q ≤ l - i, ¬ (p = i ∧ q = l - i) → ent M.coequal.xM p q = 0 := by
    intro p hp q hq hne
    have := M.lower_intrinsic hl p (l - q) (by
      rcases hp.lt_or_eq with h1 | h1
      · omega
      · rcases hq.lt_or_eq with h2 | h2
        · omega
        · exact absurd ⟨h1, h2⟩ hne) (Nat.sub_le _ _)
    rwa [show l - (l - q) = q by omega] at this
  rw [hd, Finset.sum_eq_single i, Finset.sum_eq_single (l - i)]
  · rw [Nat.sub_self, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, (constantCoeff_nu M.left h.left).1,
      (constantCoeff_nu M.left h.left).2, one_mul, one_mul]
  · intro q hq hne
    have := Finset.mem_range.mp hq
    rw [zlow i le_rfl q (by omega) (fun c => hne c.2), mul_zero]
  · simp
  · intro p hp hne
    have := Finset.mem_range.mp hp
    refine Finset.sum_eq_zero fun q hq => ?_
    have := Finset.mem_range.mp hq
    rw [zlow p (by omega) q (by omega) (fun c => hne c.1), mul_zero]
  · simp

/-- **`eq:lower-match`, the closing** `k_{a+l} = -k_a`. -/
theorem lower_end (M : Matched (D := D) (D' := D') h a l) (hl : h.Lower) (hl0 : 0 < l) :
    h.diagK (a + l) = -h.diagK a := by
  have e1 : h.diagK (a + l)
      = -((coeff l (M.right.nu h.right) - coeff l (M.left.nu h.left))
        * (chi M.left.connected)⁻¹) := by
    unfold Coequal.diagK
    rw [h.ent_xM, M.right.closing_col h.right h.span_right le_rfl,
      M.left.closing_col h.left h.span_left le_rfl, M.chi_eq]
    ring
  have e2 := (M.lower_beta hl hl0).2
  have e3 : coeff l M.beta - coeff l h.ratio
      = coeff l (M.right.nu h.right) - coeff l (M.left.nu h.left) := by
    have hR : PowerSeries.constantCoeff h.ratio = 1 := by
      rw [Coequal.ratio, map_mul, PowerSeries.constantCoeff_inv, uS, uS,
        PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one,
        mul_one]
    have c1 := (constantCoeff_nu M.left h.left).1
    have c10 : PowerSeries.constantCoeff (M.left.nu h.left) ≠ 0 := by
      rw [c1]; exact one_ne_zero
    have hlow : ∀ k < l, coeff k (M.right.nu h.right - M.left.nu h.left) = 0 := fun k hk => by
      rw [map_sub, M.lower_nu hl k hk, sub_self]
    obtain ⟨q, hq⟩ := PowerSeries.X_pow_dvd_iff.mpr hlow
    have hq0 : PowerSeries.constantCoeff q
        = coeff l (M.right.nu h.right) - coeff l (M.left.nu h.left) := by
      have := congrArg (coeff l) hq
      rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
      exact this.symm
    have e : M.beta - h.ratio
        = PowerSeries.X ^ l * (h.ratio * q * (M.left.nu h.left)⁻¹) := by
      have h1 := PowerSeries.mul_inv_cancel _ c10
      rw [M.beta_eq]
      linear_combination (h.ratio) * h1 + (h.ratio * (M.left.nu h.left)⁻¹) * hq
    rw [← map_sub, e, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, hR,
      PowerSeries.constantCoeff_inv, c1, inv_one, one_mul, mul_one, hq0]
  rw [e1, ← e3, ← e2, mul_comm (chi M.left.connected), mul_assoc,
    mul_inv_cancel₀ (chi_ne_zero _), mul_one]

/-! ## The raw rows -/

/-- The raw entries `[Q_G - Q_F]_{ij}` as derivatives of `log R`. -/
theorem _root_.SkewExistenceAyb.Coequal.ent_dQ (h : Coequal F G N) {p : ℕ} (hp : p ≤ N)
    (s : ℕ+) (hs : (s : ℕ) ≤ N) :
    ent h.dQ p s = coeff p (qS h.right s) - coeff p (qS h.left s) := by
  have hp' : p < N + 1 := by omega
  have hs' : (s : ℕ) < N + 1 := by omega
  have e : h.dQ *ᵥ eVec N s = vec N (qS h.right s) - vec N (qS h.left s) := by
    rw [Coequal.dQ, sub_mulVec, qM_mulVec_eVec, qM_mulVec_eVec]
  have := congrFun e ⟨p, hp'⟩
  rw [show eVec N s = Pi.single (⟨s, hs'⟩ : Fin (N + 1)) 1 from eVec_eq_single ⟨s, hs'⟩,
    mulVec_single_one, col_apply] at this
  rw [ent_of_lt _ hp' hs', this]
  rfl

/-- The raw rows of the intrinsic comparison are the ambient ones at the same indices. -/
theorem raw_agree (M : Matched (D := D) (D' := D') h a l) (hl : h.Lower) {p : ℕ} (hp0 : 0 < p)
    (hp : p < l) {j : ℕ} (hj0 : 0 < j) (hj : j ≤ l) :
    ent M.coequal.dQ p j = ent h.dQ p j := by
  have hN := M.lt_top
  set s : ℕ+ := ⟨j, hj0⟩ with hs
  change ent M.coequal.dQ p (s : ℕ) = ent h.dQ p (s : ℕ)
  rw [M.coequal.ent_dQ (by omega) s hj, h.ent_dQ (by omega) s (by change j ≤ N; omega)]
  exact M.lower_raw hl hp0 hp s hj

private theorem toep_lower {n : ℕ} (f : PowerSeries HField) :
    (toep n f).BlockTriangular OrderDual.toDual := fun i j hij => by
  have : i < j := hij
  simp only [toep, of_apply]
  exact ite_eq_right (not_le.mpr this)

/-- **`eq:proper-block`** on the raw rows: `[Q_G - Q_F]_{a+i,a+j} = (M_ν [Q^D] M_{1/ν})_{ij}` for
`0 < j ≤ i < l`. -/
theorem proper_block (M : Matched (D := D) (D' := D') h a l) (hl : h.Lower) {i j : ℕ}
    (hj : 0 < j) (hji : j ≤ i) (hi : i < l) :
    ent h.dQ (a + i) (a + j)
      = ent (toep l (M.left.nu h.left) * M.coequal.dQ * toep l (M.left.nu h.left)⁻¹) i j := by
  have hN := M.lt_top
  set ν := M.left.nu h.left with hν
  set μ := M.left.mu h.left with hμ
  set w := wS h.left with hw
  set wD := wS M.coequal.left with hwD
  set XD : Matrix (Fin (l + 1)) (Fin (l + 1)) HField :=
    M.coequal.xM.submatrix id Fin.rev with hXD
  have XDent : ∀ p r : Fin (l + 1), XD p r = ent M.coequal.xM p (l - r) := by
    intro p r
    have h1 : l - r.val < l + 1 := by omega
    rw [ent_of_lt _ p.isLt h1, hXD, submatrix_apply, id_eq]
    congr 1
    exact Fin.ext (by simp only [Fin.val_rev]; omega)
  have XDlow : XD.BlockTriangular OrderDual.toDual := by
    intro p r hpr
    have : p < r := hpr
    rw [XDent]
    exact M.lower_intrinsic hl p r this (by omega)
  have i' : i < l + 1 := by omega
  have j' : j < l + 1 := by omega
  -- the block of `[X]`
  have block : ∀ r : Fin (l + 1), 0 < r.val →
      ent h.xM (a + i) (N - (a + r.val)) = (toep l ν * XD * toep l μ) ⟨i, i'⟩ r := by
    intro r hr
    have hrl : r.val ≤ l := by omega
    have hd := M.diff (x := i) (y := l - r.val) (by omega) (Nat.sub_le _ _)
      (fun k hk => M.lower_nu hl k (by omega)) (fun k hk => M.lower_mu hl k (by omega))
    rw [show a + l - (l - r.val) = a + r.val by omega] at hd
    rw [hd, mul_apply]
    have inner : ∀ q : Fin (l + 1), (toep l ν * XD) ⟨i, i'⟩ q
        = ∑ p ∈ Finset.range (i + 1), coeff (i - p) ν * ent M.coequal.xM p (l - q.val) := by
      intro q
      rw [mul_apply]
      have : ∀ p : Fin (l + 1), toep l ν ⟨i, i'⟩ p * XD p q
          = if p.val ≤ i then coeff (i - p.val) ν * ent M.coequal.xM p.val (l - q.val) else 0 := by
        intro p
        simp only [toep, of_apply, Fin.le_def, XDent]
        split_ifs
        · rfl
        · rw [zero_mul]
      simp only [this]
      rw [Fin.sum_univ_eq_sum_range
        (fun p => if p ≤ i then coeff (i - p) ν * ent M.coequal.xM p (l - q.val) else 0),
        ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i'))]
      · refine Finset.sum_congr rfl fun p hp => ite_eq_left ?_
        have := Finset.mem_range.mp hp; omega
      · intro p _ hp
        rw [Finset.mem_range] at hp
        exact ite_eq_right (by omega)
    have outer : ∑ q, (toep l ν * XD) ⟨i, i'⟩ q * toep l μ q r
        = ∑ q ∈ Finset.range (l - r.val + 1),
            (∑ p ∈ Finset.range (i + 1), coeff (i - p) ν * ent M.coequal.xM p q)
              * coeff (l - r.val - q) μ := by
      have : ∀ q : Fin (l + 1), (toep l ν * XD) ⟨i, i'⟩ q * toep l μ q r
          = if r.val ≤ q.val then
              (∑ p ∈ Finset.range (i + 1), coeff (i - p) ν * ent M.coequal.xM p (l - q.val))
                * coeff (q.val - r.val) μ else 0 := by
        intro q
        rw [inner]
        simp only [toep, of_apply, Fin.le_def]
        split_ifs
        · rfl
        · rw [mul_zero]
      simp only [this]
      rw [← Equiv.sum_comp Fin.revPerm]
      have e : ∀ q : Fin (l + 1), (if r.val ≤ (Fin.revPerm q).val then
            (∑ p ∈ Finset.range (i + 1),
              coeff (i - p) ν * ent M.coequal.xM p (l - (Fin.revPerm q).val))
              * coeff ((Fin.revPerm q).val - r.val) μ else 0)
          = if q.val ≤ l - r.val then
            (∑ p ∈ Finset.range (i + 1), coeff (i - p) ν * ent M.coequal.xM p q.val)
              * coeff (l - r.val - q.val) μ else 0 := by
        intro q
        have hq : (Fin.revPerm q).val = l - q.val := by
          rw [Fin.revPerm_apply, Fin.val_rev]; omega
        rw [hq]
        have := q.isLt
        split_ifs with h1 h2 h2
        · rw [show l - (l - q.val) = q.val by omega,
            show l - q.val - r.val = l - r.val - q.val by omega]
        · omega
        · omega
        · rfl
      simp only [e]
      rw [Fin.sum_univ_eq_sum_range (fun q => if q ≤ l - r.val then
          (∑ p ∈ Finset.range (i + 1), coeff (i - p) ν * ent M.coequal.xM p q)
            * coeff (l - r.val - q) μ else 0),
        ← Finset.sum_subset (Finset.range_mono
          (show l - r.val + 1 ≤ l + 1 by omega))]
      · refine Finset.sum_congr rfl fun q hq => ite_eq_left ?_
        have := Finset.mem_range.mp hq; omega
      · intro q _ hq
        rw [Finset.mem_range] at hq
        exact ite_eq_right (by omega)
    rw [outer]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have prodlow : (toep l ν * XD * toep l μ).BlockTriangular OrderDual.toDual :=
    ((toep_lower ν).mul XDlow).mul (toep_lower μ)
  -- the raw row is `[X] M_W`
  have raw : ent h.dQ (a + i) (a + j)
      = (toep l ν * XD * toep l μ * toep l w) ⟨i, i'⟩ ⟨j, j'⟩ := by
    have hai : a + i < N + 1 := by omega
    have haj : a + j < N + 1 := by omega
    rw [ent_of_lt _ hai haj, ← h.xM_mul_hankelW, mul_apply, mul_apply,
      ← Equiv.sum_comp Fin.revPerm]
    have term : ∀ c : Fin (N + 1),
        h.xM ⟨a + i, hai⟩ (Fin.revPerm c) * hankelW N w (Fin.revPerm c) ⟨a + j, haj⟩
          = if a + j ≤ c.val ∧ c.val ≤ a + i then
              ent h.xM (a + i) (N - c.val) * coeff (c.val - (a + j)) w else 0 := by
      intro c
      have hc : (Fin.revPerm c).val = N - c.val := by
        rw [Fin.revPerm_apply, Fin.val_rev]; omega
      have hH : hankelW N w (Fin.revPerm c) ⟨a + j, haj⟩
          = if a + j ≤ c.val then coeff (c.val - (a + j)) w else 0 := by
        simp only [hankelW, submatrix_apply, id_eq, Fin.revPerm_apply, Fin.rev_rev, toep,
          of_apply, Fin.le_def]
      have hX : h.xM ⟨a + i, hai⟩ (Fin.revPerm c) = ent h.xM (a + i) (N - c.val) := by
        have h1 : N - c.val < N + 1 := by omega
        rw [ent_of_lt _ hai h1]
        congr 1
        exact Fin.ext hc
      rw [hH, hX]
      by_cases h1 : a + j ≤ c.val
      swap
      · rw [ite_eq_right h1, mul_zero, ite_eq_right fun c' => h1 c'.1]
      rw [ite_eq_left h1]
      by_cases h2 : c.val ≤ a + i
      · rw [ite_eq_left ⟨h1, h2⟩]
      · have := hl (a + i) c.val (by omega) (by omega)
        rw [this, zero_mul, ite_eq_right fun c' => h2 c'.2]
    simp only [← hw, term]
    have term2 : ∀ r : Fin (l + 1),
        (toep l ν * XD * toep l μ) ⟨i, i'⟩ r * toep l w r ⟨j, j'⟩
          = if j ≤ r.val ∧ r.val ≤ i then
              ent h.xM (a + i) (N - (a + r.val)) * coeff (r.val - j) w else 0 := by
      intro r
      by_cases h1 : j ≤ r.val
      swap
      · have : toep l w r ⟨j, j'⟩ = 0 := by
          simp only [toep, of_apply, Fin.le_def]
          exact ite_eq_right h1
        rw [this, mul_zero, ite_eq_right fun c => h1 c.1]
      have hw' : toep l w r ⟨j, j'⟩ = coeff (r.val - j) w := by
        simp only [toep, of_apply, Fin.le_def]
        exact ite_eq_left h1
      by_cases h2 : r.val ≤ i
      · rw [ite_eq_left ⟨h1, h2⟩, block r (by omega), hw']
      · have : (toep l ν * XD * toep l μ) ⟨i, i'⟩ r = 0 :=
          prodlow (i := ⟨i, i'⟩) (j := r) (show (⟨i, i'⟩ : Fin (l + 1)) < r from by
            rw [Fin.lt_def]; exact not_le.mp h2)
        rw [this, zero_mul, ite_eq_right fun c => h2 c.2]
    simp only [term2]
    rw [Fin.sum_univ_eq_sum_range (fun c => if a + j ≤ c ∧ c ≤ a + i then
        ent h.xM (a + i) (N - c) * coeff (c - (a + j)) w else 0),
      Fin.sum_univ_eq_sum_range (fun r => if j ≤ r ∧ r ≤ i then
        ent h.xM (a + i) (N - (a + r)) * coeff (r - j) w else 0),
      ← Finset.sum_filter, ← Finset.sum_filter]
    have s1 : (Finset.range (N + 1)).filter (fun c => a + j ≤ c ∧ c ≤ a + i)
        = (Finset.Icc j i).image (a + ·) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨c - a, by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩; omega
    have s2 : (Finset.range (l + 1)).filter (fun r => j ≤ r ∧ r ≤ i) = Finset.Icc j i := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [s1, s2, Finset.sum_image fun x _ y _ e => by omega]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.add_sub_add_left]
  have hμw : toep l μ * toep l w = toep l wD * toep l ν⁻¹ := by
    have c1 : PowerSeries.constantCoeff ν ≠ 0 := by
      rw [hν, (constantCoeff_nu M.left h.left).1]; exact one_ne_zero
    have e : μ * w = wD * ν⁻¹ := by
      have hνμ : ν * μ = wD * w⁻¹ := by
        rw [hν, hμ, hwD, hw, ItemOf.nu, ItemOf.mu, wS, wS, PowerSeries.mul_inv_rev]
        change _ = uS M.left.connected * uS (isConnectedSkew_rotate M.left.connected) * _
        ring
      have h1 := PowerSeries.inv_mul_cancel _ c1
      have h2 := PowerSeries.inv_mul_cancel _ (constantCoeff_wS h.left)
      rw [← hw] at h2
      linear_combination (w * ν⁻¹) * hνμ - (μ * w) * h1 + (wD * ν⁻¹) * h2
    rw [toep_mul, toep_mul, e]
  have dQD : XD * toep l wD = M.coequal.dQ := by
    rw [← M.coequal.xM_mul_hankelW, hXD, ← hwD]
    have := Matrix.submatrix_mul_equiv M.coequal.xM (hankelW l wD) id (Fin.revPerm (n := l + 1))
      id
    have e : (hankelW l wD).submatrix Fin.revPerm id = toep l wD := by
      ext p q
      simp [hankelW, Fin.revPerm_apply]
    rw [e, submatrix_id_id] at this
    exact this
  rw [raw, ent_of_lt _ i' j']
  have : toep l ν * XD * toep l μ * toep l w = toep l ν * M.coequal.dQ * toep l ν⁻¹ := by
    rw [Matrix.mul_assoc (toep l ν * XD), hμw, ← Matrix.mul_assoc, Matrix.mul_assoc (toep l ν),
      dQD]
  rw [this]

/-- **`eq:proper-period`** on the raw rows: with `F_v(j) = [Q_G - Q_F]_{j+v,j}`,
`∑_{s ≤ v} ν[s] (F_{v-s}(a+j+s) - F_{v-s}(j)) = 0` for `0 < j ≤ j + v < l`. -/
theorem proper_period (M : Matched (D := D) (D' := D') h a l) (hl : h.Lower) {j v : ℕ}
    (hj : 0 < j) (hv : j + v < l) :
    ∑ s ∈ Finset.range (v + 1), coeff s (M.left.nu h.left)
      * (ent h.dQ (a + j + v) (a + j + s) - ent h.dQ (j + v - s) j) = 0 := by
  have hN := M.lt_top
  set ν := M.left.nu h.left with hν
  set Q := M.coequal.dQ with hQ
  have c1 : PowerSeries.constantCoeff ν ≠ 0 := by
    rw [hν, (constantCoeff_nu M.left h.left).1]; exact one_ne_zero
  have i' : j + v < l + 1 := by omega
  have j' : j < l + 1 := by omega
  have key : (toep l ν * Q * toep l ν⁻¹ * toep l ν) ⟨j + v, i'⟩ ⟨j, j'⟩
      = (toep l ν * Q) ⟨j + v, i'⟩ ⟨j, j'⟩ := by
    rw [Matrix.mul_assoc, toep_mul, PowerSeries.inv_mul_cancel _ c1, toep_one, Matrix.mul_one]
  have lhs : (toep l ν * Q * toep l ν⁻¹ * toep l ν) ⟨j + v, i'⟩ ⟨j, j'⟩
      = ∑ s ∈ Finset.range (v + 1), coeff s ν * ent h.dQ (a + j + v) (a + j + s) := by
    rw [mul_apply]
    have term : ∀ r : Fin (l + 1),
        (toep l ν * Q * toep l ν⁻¹) ⟨j + v, i'⟩ r * toep l ν r ⟨j, j'⟩
          = if j ≤ r.val ∧ r.val ≤ j + v then
              coeff (r.val - j) ν * ent h.dQ (a + j + v) (a + r.val) else 0 := by
      intro r
      by_cases h1 : j ≤ r.val
      swap
      · have : toep l ν r ⟨j, j'⟩ = 0 := by
          simp only [toep, of_apply, Fin.le_def]
          exact ite_eq_right h1
        rw [this, mul_zero, ite_eq_right fun c => h1 c.1]
      have hν' : toep l ν r ⟨j, j'⟩ = coeff (r.val - j) ν := by
        simp only [toep, of_apply, Fin.le_def]
        exact ite_eq_left h1
      by_cases h2 : r.val ≤ j + v
      · have pb := M.proper_block hl (i := j + v) (j := r.val) (by omega) h2 hv
        rw [ent_of_lt _ i' r.isLt, ← Nat.add_assoc] at pb
        rw [ite_eq_left ⟨h1, h2⟩, hν', pb, mul_comm]
      · have low : (toep l ν * Q * toep l ν⁻¹).BlockTriangular OrderDual.toDual := by
          have Qlow : Q.BlockTriangular OrderDual.toDual := by
            intro p t hpt
            have hpt' : p < t := hpt
            rw [hQ, ← M.coequal.xM_mul_hankelW, mul_apply]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hk : t.val ≤ k.rev.val
            swap
            · have : hankelW l (wS M.coequal.left) k t = 0 := by
                simp only [hankelW, submatrix_apply, id_eq, toep, of_apply, Fin.le_def]
                exact ite_eq_right hk
              rw [this, mul_zero]
            have h1 : l - k.rev.val < l + 1 := by omega
            have e : M.coequal.xM p k = ent M.coequal.xM p (l - k.rev.val) := by
              have hk' : (k : ℕ) = l - k.rev.val := by
                have := k.isLt
                rw [Fin.val_rev]; omega
              rw [ent_of_lt _ p.isLt h1]
              congr 1
              exact Fin.ext hk'
            rw [e, M.lower_intrinsic hl p k.rev.val (lt_of_lt_of_le hpt' hk) (by omega),
              zero_mul]
          exact ((toep_lower ν).mul Qlow).mul (toep_lower ν⁻¹)
        have : (toep l ν * Q * toep l ν⁻¹) ⟨j + v, i'⟩ r = 0 :=
          low (i := ⟨j + v, i'⟩) (j := r) (show (⟨j + v, i'⟩ : Fin (l + 1)) < r from by
            rw [Fin.lt_def]; exact not_le.mp h2)
        rw [this, zero_mul, ite_eq_right fun c => h2 c.2]
    simp only [term]
    rw [Fin.sum_univ_eq_sum_range (fun r => if j ≤ r ∧ r ≤ j + v then
        coeff (r - j) ν * ent h.dQ (a + j + v) (a + r) else 0), ← Finset.sum_filter]
    have s1 : (Finset.range (l + 1)).filter (fun r => j ≤ r ∧ r ≤ j + v)
        = (Finset.range (v + 1)).image (j + ·) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨r - j, by omega, by omega⟩
      · rintro ⟨s, hs, rfl⟩; omega
    rw [s1, Finset.sum_image fun x _ y _ e => by omega]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_cancel_left, Nat.add_assoc a j s]
  have rhs : (toep l ν * Q) ⟨j + v, i'⟩ ⟨j, j'⟩
      = ∑ s ∈ Finset.range (v + 1), coeff s ν * ent h.dQ (j + v - s) j := by
    rw [mul_apply]
    have term : ∀ p : Fin (l + 1), toep l ν ⟨j + v, i'⟩ p * Q p ⟨j, j'⟩
        = if j ≤ p.val ∧ p.val ≤ j + v then
            coeff (j + v - p.val) ν * ent h.dQ p.val j else 0 := by
      intro p
      by_cases h2 : p.val ≤ j + v
      swap
      · have : toep l ν ⟨j + v, i'⟩ p = 0 := by
          simp only [toep, of_apply, Fin.le_def]
          exact ite_eq_right h2
        rw [this, zero_mul, ite_eq_right fun c => h2 c.2]
      have hν' : toep l ν ⟨j + v, i'⟩ p = coeff (j + v - p.val) ν := by
        simp only [toep, of_apply, Fin.le_def]
        exact ite_eq_left h2
      have hQe : Q p ⟨j, j'⟩ = ent Q p.val j := (ent_of_lt Q p.isLt j').symm
      by_cases h1 : j ≤ p.val
      · rw [ite_eq_left ⟨h1, h2⟩, hν', hQe, hQ,
          M.raw_agree hl (by omega) (by omega) hj (by omega)]
      · rw [ite_eq_right fun c => h1 c.1, hQe]
        have : ent Q p.val j = 0 := by
          rcases Nat.eq_zero_or_pos p.val with h0 | h0
          · rw [h0, ent_of_lt _ (Nat.succ_pos l) j', hQ, Coequal.dQ, Matrix.sub_apply]
            rw [show (⟨0, Nat.succ_pos l⟩ : Fin (l + 1)) = 0 from rfl, qM_zero_row, qM_zero_row,
              sub_self]
          set s : ℕ+ := ⟨j, hj⟩ with hs
          change ent Q p.val (s : ℕ) = 0
          rw [hQ, M.coequal.ent_dQ (by omega) s (by change j ≤ l; omega),
            M.lower_raw hl h0 (by omega) s (by change j ≤ l; omega),
            h.log_row s (by change j ≤ N; omega) (by omega)]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hbl := Finset.mem_range.mp hb
          have hsv : (s : ℕ) = j := rfl
          have h0' := hl p.val (N - b) (by omega) (by omega)
          rw [show N - (N - b) = b by omega] at h0'
          rw [h0', zero_mul]
        rw [this, mul_zero]
    simp only [term]
    rw [Fin.sum_univ_eq_sum_range (fun p => if j ≤ p ∧ p ≤ j + v then
        coeff (j + v - p) ν * ent h.dQ p j else 0), ← Finset.sum_filter]
    have s1 : (Finset.range (l + 1)).filter (fun p => j ≤ p ∧ p ≤ j + v)
        = (Finset.range (v + 1)).image (fun s => j + v - s) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨j + v - p, by omega, by omega⟩
      · rintro ⟨s, hs, rfl⟩; omega
    rw [s1, Finset.sum_image fun x hx y hy e => by
      have := Finset.mem_range.mp hx
      have := Finset.mem_range.mp hy
      omega]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := Finset.mem_range.mp hs
    rw [show j + v - (j + v - s) = s by omega]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← lhs, ← rhs, key, sub_self]

end Matched

end SkewExistenceAyb
