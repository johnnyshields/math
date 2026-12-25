/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Coefficient.SignalRow

/-!
# Simultaneous openings in the alternating layer

`subsec:alternating` of `shields-2026-skew-existence-ayb.tex`: row one of `[X]` with zero strict
part and diagonal `ε` gives the first logarithmic coefficient `ε h_1`; at a simultaneous opening
at `t`, of one width and one monic, whose row `t` also has zero strict part and diagonal `ε`,
width one is impossible and at larger width row `t + 1` again has zero strict part and diagonal
`ε`.
-/

namespace SkewExistenceAyb.Signal

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Coefficient
open PowerSeries (coeff X)

variable {F G : Diagram} {N : ℕ}

/-! ## Rows from logarithmic coefficients -/

/-- A log row whose derivatives in the letters from `i` on are `v` in `h_i` and zero above
determines the part of row `i` of `[X]` on and above the diagonal. -/
theorem row_of_dh (h : Coequal F G N) {i : ℕ} (hi : i ≤ N) (hi0 : 0 < i) {c v : HField}
    (e : coeff i (zlog h.right) - coeff i (zlog h.left) = i * c)
    (hd : ∀ a : ℕ+, i ≤ (a : ℕ) → (a : ℕ) ≤ N → dh a c = if (a : ℕ) = i then v else 0) :
    ∀ b ≤ N - i, ent h.xM i b = if b = N - i then v else 0 := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb
    have W0 : coeff 0 (wS h.left) = 1 := by rw [coeff_wS, pairedW]; simp [uA_zero]
    rcases Nat.eq_zero_or_pos (N - b) with z | z
    · omega
    set a : ℕ+ := ⟨N - b, z⟩ with ha
    have av : (a : ℕ) = N - b := rfl
    have row := dh_row h a (by omega) hi hi0 e
    rw [av, show N - (N - b) = b by omega, sum_range_succ, Nat.sub_self, W0, mul_one,
      sum_eq_zero, zero_add] at row
    · rw [← row, hd a (by omega) (by omega), av]
      congr 1
      exact propext (by omega)
    · intro b' hb'
      have := mem_range.mp hb'
      rw [ih b' this (by omega), ite_eq_right (by omega), zero_mul]

/-- The coefficient `1` of `z U' / U` is `U[1]`. -/
theorem coeff_one_zlog {A : Diagram} (hA : IsConnectedSkew A) : coeff 1 (zlog hA) = uA hA 1 := by
  rw [zlog, mul_assoc, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative, uS,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, uA_zero]
  simp

private theorem row_one_log (h : Coequal F G N) :
    coeff 1 (zlog h.right) - coeff 1 (zlog h.left)
      = ((1 : ℕ) : HField) * (uA h.right 1 - uA h.left 1) := by
  rw [coeff_one_zlog, coeff_one_zlog, Nat.cast_one, one_mul]

/-- **Row one with zero strict part and diagonal `ε`**: the derivatives of the first logarithmic
coefficient. -/
theorem dh_row_one (h : Coequal F G N) (N1 : 1 ≤ N) {ε : HField}
    (row : ∀ b ≤ N - 1, ent h.xM 1 b = if b = N - 1 then ε else 0) (a : ℕ+) :
    dh a (uA h.right 1 - uA h.left 1) = if (a : ℕ) = 1 then ε else 0 := by
  have a0 := a.pos
  by_cases aN : (a : ℕ) ≤ N
  swap
  · have e1 := h.span_left
    have e2 := h.span_right
    rw [dh_sub, dh_uA h.right (by omega), dh_uA h.left (by omega), sub_zero,
      ite_eq_right (by omega)]
  have W0 : coeff 0 (wS h.left) = 1 := by rw [coeff_wS, pairedW]; simp [uA_zero]
  rw [dh_row h a aN N1 one_pos (row_one_log h)]
  split_ifs with c
  · rw [c, sum_range_succ, sum_eq_zero, zero_add, row _ le_rfl, ite_eq_left rfl, Nat.sub_self,
      W0, mul_one]
    intro b hb
    have := mem_range.mp hb
    rw [row b (by omega), ite_eq_right (by omega), zero_mul]
  · refine sum_eq_zero fun b hb => ?_
    have := mem_range.mp hb
    rw [row b (by omega), ite_eq_right (by omega), zero_mul]

/-- The first logarithmic coefficient is `ε h_1`, by homogeneity. -/
theorem log_one_eq (h : Coequal F G N) (N1 : 1 ≤ N) {ε : HField}
    (row : ∀ b ≤ N - 1, ent h.xM 1 b = if b = N - 1 then ε else 0) :
    uA h.right 1 - uA h.left 1 = ε * hK 1 := by
  set c := uA h.right 1 - uA h.left 1 with hc
  have hom : eul N c = c := by
    have r := eul_uA h.right h.span_right 1
    have l := eul_uA h.left h.span_left 1
    rw [Nat.cast_one, one_mul] at r l
    have : eul N c + eul N (uA h.left 1) = eul N (uA h.right 1) := by
      rw [← eul_add, hc, sub_add_cancel]
    rw [r, l] at this
    rw [hc] at this ⊢
    linear_combination this
  have v : ((0 + 1).toPNat' : ℕ) = 1 := by simp
  rw [← hom, eul, sum_eq_single 0]
  · rw [hc, dh_row_one h N1 row, v, ite_eq_left rfl]
    push_cast
    ring
  · intro j _ j0
    have vj : ((j + 1).toPNat' : ℕ) = j + 1 := by simp
    rw [hc, dh_row_one h N1 row, vj, ite_eq_right (by omega), mul_zero]
  · exact fun c => absurd (mem_range.mpr (by omega)) c

/-! ## Truncated equalities of the series -/

private theorem cc_uS {A : Diagram} (hA : IsConnectedSkew A) :
    PowerSeries.constantCoeff (uS hA) = 1 := by
  rw [uS, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, uA_zero]

private theorem cc_wS {A : Diagram} (hA : IsConnectedSkew A) :
    PowerSeries.constantCoeff (wS hA) = 1 := by
  rw [wS, map_mul, cc_uS, cc_uS, mul_one]

private theorem coeff_one_uS {A : Diagram} (hA : IsConnectedSkew A) :
    coeff 1 (uS hA) = uA hA 1 := by rw [uS, PowerSeries.coeff_mk]

private theorem coeff_one_wS {A : Diagram} (hA : IsConnectedSkew A) :
    coeff 1 (wS hA) = uA hA 1 + uA (isConnectedSkew_rotate hA) 1 := by
  rw [wS, PowerSeries.coeff_one_mul, cc_uS, cc_uS, coeff_one_uS, coeff_one_uS, mul_one, mul_one]

private theorem cc_uS_inv {A : Diagram} (hA : IsConnectedSkew A) :
    PowerSeries.constantCoeff (uS hA)⁻¹ = 1 := by
  rw [PowerSeries.constantCoeff_inv, cc_uS, inv_one]

private theorem coeff_one_uS_inv {A : Diagram} (hA : IsConnectedSkew A) :
    coeff 1 (uS hA)⁻¹ = -uA hA 1 := by
  have e := congrArg (coeff 1)
    (PowerSeries.inv_mul_cancel (uS hA) (by rw [cc_uS]; exact one_ne_zero))
  rw [PowerSeries.coeff_one_mul, cc_uS, cc_uS_inv, coeff_one_uS, mul_one,
    PowerSeries.coeff_one, ite_eq_right one_ne_zero] at e
  linear_combination e

private theorem coeff_eq_of_dvd {f g : PowerSeries HField} {n k : ℕ} (d : X ^ n ∣ f - g)
    (hk : k < n) : coeff k f = coeff k g := by
  have := PowerSeries.X_pow_dvd_iff.mp d k hk
  rwa [map_sub, sub_eq_zero] at this

/-- The paired series of a coequal pair agree through the span. -/
theorem wS_dvd (h : Coequal F G N) : X ^ (N + 1) ∣ wS h.left - wS h.right := by
  have inv : X ^ (N + 1) ∣ (wS h.right)⁻¹ - (wS h.left)⁻¹ := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun k hk => ?_
    have e := congrFun (congrFun h.hankelInv_eq ⟨k, hk⟩) (Fin.last N)
    simp only [hankelInv, toep, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.rev_last,
      Fin.zero_le, ite_true, Fin.val_zero, Nat.sub_zero] at e
    rw [map_sub, e, sub_self]
  have l : wS h.left * (wS h.left)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [cc_wS]; exact one_ne_zero)
  have r : wS h.right * (wS h.right)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [cc_wS]; exact one_ne_zero)
  have e : wS h.left - wS h.right
      = wS h.left * wS h.right * ((wS h.right)⁻¹ - (wS h.left)⁻¹) := by
    linear_combination (-(wS h.left)) * r + wS h.right * l
  rw [e]
  exact dvd_mul_of_dvd_right inv _

/-! ## The two opening rows -/

/-- **Simultaneous openings.**  With row one and row `t` of `[X]` of zero strict part and
diagonal `ε ≠ 0`, items opened at `t` of one width and one monic have width at least two, and
row `t + 1` again has zero strict part and diagonal `ε`; the columns below the diagonal and the
earlier rows vanish on the same box. -/
theorem opening_box (h : Coequal F G N) {t l : ℕ} {I I' : Diagram} (hI : ItemOf F t l I)
    (hI' : ItemOf G t l I') (l0 : 0 < l) (monic : chi hI'.connected = chi hI.connected)
    {ε : HField} (ε0 : ε ≠ 0)
    (one : ∀ b ≤ N - 1, ent h.xM 1 b = if b = N - 1 then ε else 0)
    (row : ∀ b ≤ N - t, ent h.xM t b = if b = N - t then ε else 0) :
    ∀ p ≤ t + 1, ∀ q ≤ N - t - 1,
      ent h.xM p q = if p = t + 1 ∧ q = N - t - 1 then ε else 0 := by
  have sF := h.span_left
  have sG := h.span_right
  have t1 := hI.one_le
  have tl : t + l < N := sF ▸ hI.lt_span
  have N1 : 1 ≤ N := by omega
  have chi0 : chi hI.connected ≠ 0 := chi_ne_zero _
  have sIl : span I = l := hI.span_eq
  have sIl' : span I' = l := hI'.span_eq
  have schur : cellSchur I = cellSchur I' :=
    cellSchur_eq_of_chi_eq hI.connected hI'.connected (sIl.trans sIl'.symm) monic.symm
  have k : Coequal I I' l := ⟨hI.connected, hI'.connected, schur, sIl⟩
  set μF := hI.mu h.left with hμF
  set μG := hI'.mu h.right with hμG
  set νF := hI.nu h.left with hνF
  set νG := hI'.nu h.right with hνG
  -- the two blocks
  have blockF := fun {x y : ℕ} (hx : x ≤ l) (hy : y ≤ l) => hI.local_block h.left sF hx hy
  have blockG := fun {x y : ℕ} (hx : x ≤ l) (hy : y ≤ l) => hI'.local_block h.right sG hx hy
  have νF0 : coeff 0 νF = 1 := by
    rw [hνF, ItemOf.nu, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, cc_uS,
      cc_uS_inv, mul_one]
  have νG0 : coeff 0 νG = 1 := by
    rw [hνG, ItemOf.nu, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, cc_uS,
      cc_uS_inv, mul_one]
  have μF0 : coeff 0 μF = 1 := by
    rw [hμF, ItemOf.mu, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, cc_uS,
      cc_uS_inv, mul_one]
  -- row `t`
  have rowF : ∀ y ≤ l, ent h.xM t (N - (t + l - y))
      = (coeff y μF - coeff y μG) / chi hI.connected := by
    intro y hy
    have blk : ∀ (μ ν : PowerSeries HField) {D : Diagram} (hD : IsConnectedSkew D)
        (sD : span D = l) (c : HField), coeff 0 ν = 1 →
        ∑ p ∈ range (0 + 1), ∑ q ∈ range (y + 1), coeff (0 - p) ν * coeff (y - q) μ
            * (ent (cM hD sD) p q - if p = 0 ∧ q = 0 then c⁻¹ else 0)
          = -(coeff y μ / c) := by
      intro μ ν D hD sD c ν0
      rw [zero_add, sum_range_one, sum_eq_single 0]
      · rw [Nat.sub_zero, Nat.sub_zero, ν0, ent_cM_row_zero, ite_eq_left ⟨rfl, rfl⟩]
        ring
      · intro q _ q0
        rw [ent_cM_row_zero, ite_eq_right fun c => q0 c.2, sub_zero, mul_zero]
      · exact fun c => absurd (mem_range.mpr (Nat.succ_pos y)) c
    have eF := blockF (Nat.zero_le l) hy
    have eG := blockG (Nat.zero_le l) hy
    rw [Nat.add_zero, blk _ _ _ _ _ νF0] at eF
    rw [Nat.add_zero, blk _ _ _ _ _ νG0, monic] at eG
    rw [h.ent_xM, eF, eG]
    ring
  have μeq : ∀ y < l, coeff y μG = coeff y μF := by
    intro y hy
    have e := rowF y hy.le
    rw [row _ (by omega), ite_eq_right (by omega), eq_comm, div_eq_zero_iff,
      sub_eq_zero] at e
    exact (e.resolve_right chi0).symm
  have μtop : coeff l μF - coeff l μG = ε * chi hI.connected := by
    have e := rowF l le_rfl
    rw [Nat.add_sub_cancel, row _ le_rfl, ite_eq_left rfl, eq_div_iff chi0] at e
    exact e.symm
  have μ1F : coeff 1 μF
      = uA (isConnectedSkew_rotate hI.connected) 1 - uA (isConnectedSkew_rotate h.left) 1 := by
    rw [hμF, ItemOf.mu, PowerSeries.coeff_one_mul, cc_uS, cc_uS_inv, coeff_one_uS,
      coeff_one_uS_inv]
    ring
  have μ1G : coeff 1 μG
      = uA (isConnectedSkew_rotate hI'.connected) 1
        - uA (isConnectedSkew_rotate h.right) 1 := by
    rw [hμG, ItemOf.mu, PowerSeries.coeff_one_mul, cc_uS, cc_uS_inv, coeff_one_uS,
      coeff_one_uS_inv]
    ring
  have w1 : uA h.left 1 + uA (isConnectedSkew_rotate h.left) 1
      = uA h.right 1 + uA (isConnectedSkew_rotate h.right) 1 := by
    rw [← coeff_one_wS, ← coeff_one_wS]
    exact coeff_eq_of_dvd (wS_dvd h) (by omega)
  have c1 := log_one_eq h N1 one
  -- width one is impossible
  have l2 : 2 ≤ l := by
    by_contra c
    obtain rfl : l = 1 := by omega
    have z : ∀ {D : Diagram} (hD : IsConnectedSkew D), span D = 1 →
        uA (isConnectedSkew_rotate hD) 1 = 0 := fun hD s =>
      uA_of_le _ (by rw [span_rotate, s])
    have zI := z hI.connected sIl
    have zI' := z hI'.connected sIl'
    have chi1 : chi hI.connected = hK 1 := by
      have last : uA hI.connected 1 = 0 := uA_of_le _ sIl.le
      rw [← vA_span, sIl, vA, heat, sum_range_succ, sum_range_one, uA_zero, last, mul_zero,
        add_zero, mul_one]
    have h1 : hK 1 ≠ 0 := chi1 ▸ chi0
    rw [μ1F, μ1G, zI, zI', chi1] at μtop
    have : (2 : HField) * (ε * hK 1) = 0 := by linear_combination -μtop - c1 - w1
    exact mul_ne_zero two_ne_zero (mul_ne_zero ε0 h1) this
  -- the intrinsic first logarithmic coefficient
  have wI : uA hI.connected 1 + uA (isConnectedSkew_rotate hI.connected) 1
      = uA hI'.connected 1 + uA (isConnectedSkew_rotate hI'.connected) 1 := by
    rw [← coeff_one_wS, ← coeff_one_wS]
    exact coeff_eq_of_dvd (wS_dvd k) (by omega)
  have cint : uA hI'.connected 1 - uA hI.connected 1 = uA h.right 1 - uA h.left 1 := by
    have m := μeq 1 (by omega)
    rw [μ1F, μ1G] at m
    linear_combination -wI - m + w1
  have intr : ∀ b ≤ l - 1, ent k.xM 1 b = if b = l - 1 then ε else 0 := by
    refine row_of_dh k (by omega) one_pos (row_one_log k) fun a _ _ => ?_
    change dh a (uA hI'.connected 1 - uA hI.connected 1) = _
    rw [cint]
    exact dh_row_one h N1 one a
  -- the first gauge of the row
  have νeq : X ^ l ∣ νF - νG := by
    have dμ : X ^ l ∣ μF - μG := PowerSeries.X_pow_dvd_iff.mpr fun y hy => by
      rw [map_sub, μeq y hy, sub_self]
    have dw : X ^ l ∣ wS h.left - wS h.right :=
      (pow_dvd_pow X (by omega : l ≤ N + 1)).trans (wS_dvd h)
    have dk : X ^ l ∣ wS hI.connected - wS hI'.connected :=
      (pow_dvd_pow X (by omega : l ≤ l + 1)).trans (wS_dvd k)
    have key : ∀ {A D : Diagram} (hA : IsConnectedSkew A) (hD : IsConnectedSkew D),
        (uS hD * (uS hA)⁻¹)
            * (uS (isConnectedSkew_rotate hD) * (uS (isConnectedSkew_rotate hA))⁻¹) * wS hA
          = wS hD := by
      intro A D hA hD
      have a := PowerSeries.inv_mul_cancel (uS hA) (by rw [cc_uS]; exact one_ne_zero)
      have b := PowerSeries.inv_mul_cancel (uS (isConnectedSkew_rotate hA))
        (by rw [cc_uS]; exact one_ne_zero)
      unfold wS
      linear_combination (uS hD * uS (isConnectedSkew_rotate hD)
          * ((uS (isConnectedSkew_rotate hA))⁻¹ * uS (isConnectedSkew_rotate hA))) * a
        + (uS hD * uS (isConnectedSkew_rotate hD)) * b
    have kF : νF * μF * wS h.left = wS hI.connected := key h.left hI.connected
    have kG : νG * μG * wS h.right = wS hI'.connected := key h.right hI'.connected
    have prod : X ^ l ∣ (νF - νG) * (μF * wS h.left) := by
      have e : (νF - νG) * (μF * wS h.left)
          = (wS hI.connected - wS hI'.connected)
            - νG * ((μF - μG) * wS h.left + μG * (wS h.left - wS h.right)) := by
        linear_combination kF - kG
      rw [e]
      exact dvd_sub dk (dvd_mul_of_dvd_right
        (dvd_add (dvd_mul_of_dvd_left dμ _) (dvd_mul_of_dvd_right dw _)) _)
    have unit : IsUnit (μF * wS h.left) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, cc_wS, mul_one,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, μF0]
      exact isUnit_one
    exact unit.dvd_mul_right.mp prod
  have ν1 : coeff 1 νG = coeff 1 νF := (coeff_eq_of_dvd νeq (by omega)).symm
  -- row `t + 1` inside the item
  have rowS : ∀ y ≤ l - 1, ent h.xM (t + 1) (N - (t + l - y))
      = if y = l - 1 then ε else 0 := by
    intro y hy
    have blk : ∀ (μ ν : PowerSeries HField) {D : Diagram} (hD : IsConnectedSkew D)
        (sD : span D = l) (c : HField), coeff 0 ν = 1 →
        ∑ p ∈ range (1 + 1), ∑ q ∈ range (y + 1), coeff (1 - p) ν * coeff (y - q) μ
            * (ent (cM hD sD) p q - if p = 0 ∧ q = 0 then c⁻¹ else 0)
          = -(coeff 1 ν * coeff y μ / c)
            + ∑ q ∈ range (y + 1), coeff (y - q) μ * ent (cM hD sD) 1 q := by
      intro μ ν D hD sD c ν0
      rw [sum_range_succ, sum_range_one]
      congr 1
      · rw [sum_eq_single 0]
        · rw [Nat.sub_zero, Nat.sub_zero, ent_cM_row_zero, ite_eq_left ⟨rfl, rfl⟩]
          ring
        · intro q _ q0
          rw [ent_cM_row_zero, ite_eq_right fun c => q0 c.2, sub_zero, mul_zero]
        · exact fun c => absurd (mem_range.mpr (Nat.succ_pos y)) c
      · refine sum_congr rfl fun q _ => ?_
        rw [ite_eq_right fun c => one_ne_zero c.1, sub_zero, Nat.sub_self, ν0, one_mul]
    have eF := blockF (show 1 ≤ l by omega) (show y ≤ l by omega)
    have eG := blockG (show 1 ≤ l by omega) (show y ≤ l by omega)
    rw [blk _ _ _ _ _ νF0] at eF
    rw [blk _ _ _ _ _ νG0, monic, ν1, μeq y (by omega)] at eG
    have sums : ∑ q ∈ range (y + 1), coeff (y - q) μG * ent (cM hI'.connected hI'.span_eq) 1 q
          - ∑ q ∈ range (y + 1), coeff (y - q) μF * ent (cM hI.connected hI.span_eq) 1 q
        = ∑ q ∈ range (y + 1), coeff (y - q) μF * ent k.xM 1 q := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun q hq => ?_
      have := mem_range.mp hq
      rw [μeq (y - q) (by omega), k.ent_xM, mul_sub]
    have value : ∑ q ∈ range (y + 1), coeff (y - q) μF * ent k.xM 1 q
        = if y = l - 1 then ε else 0 := by
      split_ifs with c
      · rw [sum_range_succ, sum_eq_zero, zero_add, Nat.sub_self, μF0, one_mul, intr y hy,
          ite_eq_left c]
        intro q hq
        have := mem_range.mp hq
        rw [intr q (by omega), ite_eq_right (by omega), mul_zero]
      · refine sum_eq_zero fun q hq => ?_
        have := mem_range.mp hq
        rw [intr q (by omega), ite_eq_right (by omega), mul_zero]
    rw [h.ent_xM, eF, eG, ← value, ← sums]
    ring
  -- the box
  intro p hp q hq
  by_cases last : p = t + 1
  swap
  · rw [ite_eq_right fun c => last c.1]
    by_cases pt : p = t
    · rw [pt, row q (by omega), ite_eq_right (by omega)]
    obtain ⟨j, hj, jN, rfl⟩ : ∃ j, t - 1 < j ∧ j ≤ N ∧ q = N - j :=
      ⟨N - q, by omega, by omega, by omega⟩
    rw [h.ent_xM, cM_eq_zero_of_cut h.right sG hI'.cut_left (by omega) hj jN,
      cM_eq_zero_of_cut h.left sF hI.cut_left (by omega) hj jN, sub_zero]
  obtain ⟨j, hj, jN, rfl⟩ : ∃ j, t + 1 ≤ j ∧ j ≤ N ∧ q = N - j :=
    ⟨N - q, by omega, by omega, by omega⟩
  subst last
  by_cases out : t + l < j
  · rw [h.ent_xM, cM_eq_zero_of_cut h.right sG hI'.cut_right (by omega) out jN,
      cM_eq_zero_of_cut h.left sF hI.cut_right (by omega) out jN, sub_zero,
      ite_eq_right (by omega)]
  have e := rowS (t + l - j) (by omega)
  rw [show t + l - (t + l - j) = j by omega] at e
  rw [e]
  congr 1
  exact propext (by omega)

end SkewExistenceAyb.Signal
