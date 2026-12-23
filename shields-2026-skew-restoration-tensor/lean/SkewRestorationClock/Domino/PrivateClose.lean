/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateClose.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateRows
import SkewRestorationClock.Domino.PrivateLeast
import SkewRestorationClock.Domino.PrivateCommutator

/-!
# `prop:private-period`: the arithmetic of the closing case split, and the scan identity

Formalizes, in `shields-2026-skew-restoration-clock.tex`, the proof of `prop:private-period` that the
union at `eq:private-fixed` has one permanent rise:

* `scan_identity`: `eq:private-scan`, from the vanishing of the commutator `[M_b, P] e_j`
  (`strip_commutator_vanish`) and the entry form of the bracket.
* `closing_arith`: "Otherwise put `v_* = min{v : e(v) = d}`, `m = e(v_* - 1)`, `u_* = min{v : e(v) = m}`.
  Then `m ∣ d`, `m < d`, and `0 ≤ u_* < v_* < m - 1` ... Likewise `u_* < e(u_* - 1)` if `u_* > 0`."
  The fixed-point minimality of `eq:private-fixed` is the hypothesis `hmin`: "No proper divisor
  `g ∣ c ∣ d` can satisfy `e(c - 2) ∣ c`."

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- `e(v)`: the least joint period, a multiple of `g`, of the private levels `v' ≤ v`. -/
noncomputable def eN (g : ℕ) (P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (v : ℕ) : ℕ :=
  eLev g P (v : ℤ)

section Arith

variable {g d : ℕ} {P : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}

theorem eN_isJoint (hd : 0 < d) (hgd : g ∣ d) (hJ : PrivJoint g d P ((d : ℤ) - 2)) {v : ℕ}
    (hv : v + 2 ≤ d) : IsJoint g P (v : ℤ) (eN g P v) := by
  exact eLev_mem ⟨d, hd, hgd, privJoint_mono (by omega) hJ⟩

theorem eN_dvd_succ (hd : 0 < d) (hgd : g ∣ d) (hJ : PrivJoint g d P ((d : ℤ) - 2)) {v v' : ℕ}
    (h : v ≤ v') (hv' : v' + 2 ≤ d) : eN g P v ∣ eN g P v' := by
  have hj := eN_isJoint hd hgd hJ hv'
  exact eLev_dvd ⟨d, hd, hgd, privJoint_mono (by omega) hJ⟩
    ⟨hj.1, hj.2.1, privJoint_mono (by exact_mod_cast h) hj.2.2⟩

theorem eN_dvd_d (hd : 0 < d) (hgd : g ∣ d) (hJ : PrivJoint g d P ((d : ℤ) - 2)) {v : ℕ}
    (hv : v + 2 ≤ d) : eN g P v ∣ d :=
  eLev_dvd ⟨d, hd, hgd, privJoint_mono (by omega) hJ⟩ ⟨hd, hgd, privJoint_mono (by omega) hJ⟩

/-- **The arithmetic of the closing case split** (`prop:private-period`): `e(0) ≠ d`. -/
theorem closing_arith (hd : 0 < d) (hgd : g ∣ d) (hg2 : 2 ≤ g)
    (hJ : PrivJoint g d P ((d : ℤ) - 2)) (hfix : eN g P (d - 2) = d)
    (hmin : ∀ c : ℕ, g ∣ c → c ∣ d → c < d → ¬ eN g P (c - 2) ∣ c) (h0 : eN g P 0 ≠ d) :
    ∃ vs m us : ℕ, 1 ≤ vs ∧ eN g P vs = d ∧ (∀ v < vs, eN g P v ≠ d) ∧ m = eN g P (vs - 1) ∧
      m ∣ d ∧ m < d ∧ g ∣ m ∧ eN g P us = m ∧ (∀ v < us, eN g P v ≠ m) ∧ us < vs ∧
      vs + 1 < m ∧ (0 < us → us < eN g P (us - 1)) := by
  classical
  have hd2 : 2 ≤ d := le_trans hg2 (Nat.le_of_dvd hd hgd)
  have hex : ∃ v, eN g P v = d := ⟨d - 2, hfix⟩
  set vs := Nat.find hex with hvs
  have hvsd : eN g P vs = d := Nat.find_spec hex
  have hvsle : vs ≤ d - 2 := Nat.find_min' hex hfix
  have hvs1 : 1 ≤ vs := by
    by_contra h
    have : vs = 0 := by omega
    exact h0 (this ▸ hvsd)
  have hmin' : ∀ v < vs, eN g P v ≠ d := fun v hv => Nat.find_min hex hv
  set m := eN g P (vs - 1) with hm
  have hmj := eN_isJoint hd hgd hJ (show vs - 1 + 2 ≤ d by omega)
  have hmd : m ∣ d := eN_dvd_d hd hgd hJ (by omega)
  have hmlt : m < d := lt_of_le_of_ne (Nat.le_of_dvd hd hmd) (hmin' _ (by omega))
  have hgm : g ∣ m := hmj.2.1
  have hm0 : 0 < m := hmj.1
  have hex2 : ∃ v, eN g P v = m := ⟨vs - 1, rfl⟩
  set us := Nat.find hex2 with hus
  have husm : eN g P us = m := Nat.find_spec hex2
  have husle : us ≤ vs - 1 := Nat.find_min' hex2 rfl
  have hmin2 : ∀ v < us, eN g P v ≠ m := fun v hv => Nat.find_min hex2 hv
  have hg2m : 2 ≤ m := le_trans hg2 (Nat.le_of_dvd hm0 hgm)
  refine ⟨vs, m, us, hvs1, hvsd, hmin', hm, hmd, hmlt, hgm, husm, hmin2, by omega, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    have h1 : eN g P (m - 2) ∣ m :=
      eN_dvd_succ hd hgd hJ (show m - 2 ≤ vs - 1 by omega) (by omega)
    exact hmin m hgm hmd hmlt h1
  · intro hus0
    set c := eN g P (us - 1) with hc
    have hcj := eN_isJoint hd hgd hJ (show us - 1 + 2 ≤ d by omega)
    have hcm : c ∣ m := by
      have := eN_dvd_succ hd hgd hJ (show us - 1 ≤ us by omega) (show us + 2 ≤ d by omega)
      rwa [husm] at this
    have hclt : c < m := lt_of_le_of_ne (Nat.le_of_dvd hm0 hcm) (hmin2 _ (by omega))
    have hcd : c ∣ d := dvd_trans hcm hmd
    have hgc : g ∣ c := hcj.2.1
    have hc2 : 2 ≤ c := le_trans hg2 (Nat.le_of_dvd hcj.1 hgc)
    by_contra hcon
    push_neg at hcon
    have h1 : eN g P (c - 2) ∣ c :=
      eN_dvd_succ hd hgd hJ (show c - 2 ≤ us - 1 by omega) (show us - 1 + 2 ≤ d by omega)
    exact hmin c hgc hcd (by omega) h1

end Arith

/-- **`eq:private-scan`**.  For a solution `Xs = z^r f` of the repeated union with `g ∣ r`, `G = f / û`,
`0 ≤ y ≤ d - 2`, `g ∤ y` and every column `j`:
`∑_n G_n { P(y - n, j) - P(r + y, r + n + j) } = 0`
(negative rows zero; in the paper's notation `P(y - n, j) = p_{t+n}(y - n)` and
`P(r + y, r + n + j) = p_{t+n}(y + r)` for `j = y + t`). -/
theorem scan_identity (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g d r : ℕ}
    (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ p) (hrp : r ≤ p) (hgr : g ∣ r)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (f : LambdaField⟦X⟧)
    (hXA : ∀ k, coeff k (X ^ r * f) ≠ 0 → k % d ∈ (StripMasks S d).1)
    (hHB : ∀ k, coeff k ((jtSeries : LambdaField⟦X⟧) * (X ^ r * f)) ≠ 0 →
      k % d ∈ (StripMasks S d).2)
    (j : ℕ) {y : ℕ} (hy : ¬ g ∣ y) (hyd : y + 2 ≤ d) :
    ∑ n ∈ Finset.range (y + p), coeff n (f * S.û⁻¹) *
      ((if n ≤ y then coeff (y - n) (cycApply (cycProj S.L jtSeries S.û) (X ^ j)) else 0) -
        coeff (r + y) (cycApply (cycProj S.L jtSeries S.û) (X ^ (r + n + j)))) = 0 := by
  have hi : ¬ (g : ℤ) ∣ ((r + y : ℕ) : ℤ) := fun h => hy (by
    have h2 : g ∣ r + y := Int.natCast_dvd_natCast.1 h
    exact (Nat.dvd_add_right hgr).1 h2)
  have hc := strip_commutator_vanish hp S hd hgd hdp hrp hJ (X ^ r * f) f rfl hXA hHB j hi
    (by push_cast; omega)
  rw [show (X ^ r * f) * S.û⁻¹ = X ^ r * (f * S.û⁻¹) by ring] at hc
  rw [show cycApply (cycProj S.L jtSeries S.û) ((X ^ r * (f * S.û⁻¹)) * X ^ j) =
      cycApply (cycProj S.L jtSeries S.û) ((X ^ r * (f * S.û⁻¹)) * X ^ j) from rfl] at hc
  have hent := bracket_entry_form hp (cycProj S.L jtSeries S.û) (X ^ r * (f * S.û⁻¹)) j (r + y)
    (r + (y + p)) (by omega)
  rw [hc, Finset.sum_range_add] at hent
  have h0 : ∑ k ∈ Finset.range r, coeff k (X ^ r * (f * S.û⁻¹)) *
      ((if k ≤ r + y then coeff (r + y - k) (cycApply (cycProj S.L jtSeries S.û) (X ^ j)) else 0) -
        coeff (r + y) (cycApply (cycProj S.L jtSeries S.û) (X ^ (k + j)))) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [coeff_X_pow_mul', if_neg (by simpa using hk), zero_mul]
  rw [h0, zero_add] at hent
  symm at hent
  refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) hent
  rw [coeff_X_pow_mul', if_pos (Nat.le_add_right r n), Nat.add_sub_cancel_left]
  simp only [Nat.add_le_add_iff_left, Nat.add_sub_add_left]

end SkewRestorationClock.Domino
