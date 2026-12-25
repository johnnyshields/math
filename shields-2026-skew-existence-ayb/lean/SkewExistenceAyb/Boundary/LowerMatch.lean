/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.LocalBlock

/-!
# Matching the items when `[X]` is lower triangular

Formalizes the first assertion of the block of `eq:lower-match` in
`shields-2026-skew-existence-ayb.tex`: if every strict upper entry of `[X]` vanishes then every
positive item of `F` is a positive item of `G` with the same endpoints and the same monic.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N a l : ℕ}

/-- **The extreme of an item** is `-1/χ_D`: `[C_A]_{a,a+l} = -χ_D^{-1}`. -/
theorem ItemOf.extreme {A D : Diagram} (h : ItemOf A a l D) (hA : IsConnectedSkew A)
    (hN : span A = N) : ent (cM hA hN) a (N - (a + l)) = -(chi h.connected)⁻¹ := by
  have := h.local_block hA hN (x := 0) (y := 0) (Nat.zero_le _) (Nat.zero_le _)
  simp only [Nat.add_zero, Nat.sub_zero, Nat.zero_add, Finset.sum_range_one, and_self,
    ite_true] at this
  have h0 : ent (cM h.connected h.span_eq) 0 0 = 0 := by
    rw [ent_of_lt _ (Nat.succ_pos _) (Nat.succ_pos _), cM, mul_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [show (⟨0, Nat.succ_pos l⟩ : Fin (l + 1)) = 0 from rfl, qM_zero_row, zero_mul]
  have unit : ∀ {B B' : Diagram} (hB : IsConnectedSkew B) (hB' : IsConnectedSkew B'),
      coeff 0 (uS hB * (uS hB')⁻¹) = 1 := by
    intro B B' hB hB'
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_inv, uS, uS, PowerSeries.constantCoeff_mk,
      PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one, mul_one]
  rw [this, h0, ItemOf.nu, ItemOf.mu, unit, unit]
  ring

theorem ItemOf.extreme_ne_zero {A D : Diagram} (h : ItemOf A a l D) (hA : IsConnectedSkew A)
    (hN : span A = N) : ent (cM hA hN) a (N - (a + l)) ≠ 0 := by
  rw [h.extreme hA hN, neg_ne_zero]
  exact inv_ne_zero (chi_ne_zero _)

/-- A positive item between two cuts of `A` that contains a cut-to-cut interval is that
interval. -/
private theorem item_within {A : Diagram} {c d b e : ℕ} (hc : 1 ≤ c)
    (hcut : IsCut A (c - 1)) (hcut' : IsCut A d) (hcd : c < d)
    (h : IsPositiveItem (wordX A) (wordY A) b e) (hbc : b ≤ c) (hde : d ≤ e) :
    b = c ∧ e = d := by
  constructor
  · by_contra hne
    have := h.above (c - 1) (by omega) (by omega)
    have h2 : heightB A (c - 1) = 1 := hcut.2
    rw [heightB] at h2
    omega
  · by_contra hne
    have := h.above d (by omega) (by omega)
    have h2 : heightB A d = 1 := hcut'.2
    rw [heightB] at h2
    omega

/-- `[X]` is lower triangular. -/
def Coequal.Lower {F G : Diagram} (h : Coequal F G N) : Prop :=
  ∀ i j, i < j → j ≤ N → ent h.xM i (N - j) = 0

theorem Coequal.Lower.cM_eq {F G : Diagram} {h : Coequal F G N} (hl : h.Lower) {i j : ℕ}
    (hij : i < j) (hj : j ≤ N) :
    ent (cM h.right h.span_right) i (N - j) = ent (cM h.left h.span_left) i (N - j) := by
  have := hl i j hij hj
  have hi' : i < N + 1 := by omega
  have hj' : N - j < N + 1 := by omega
  rw [ent_of_lt _ hi' hj', Coequal.xM, Matrix.sub_apply, sub_eq_zero] at this
  rw [ent_of_lt _ hi' hj', ent_of_lt _ hi' hj']
  exact this

/-- **Items match under a lower triangular difference**, with the same monic. -/
theorem Coequal.lower_match_item {F G D : Diagram} (h : Coequal F G N) (hl : h.Lower)
    (hD : ItemOf F a l D) (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) :
    ∃ D', IsPositiveItem (wordX G) (wordY G) a (a + l) ∧ ∃ hD' : ItemOf G a l D',
      chi hD'.connected = chi hD.connected ∧ cellSchur D' = cellSchur D := by
  have ha := hpos.one_le
  have hl0 : 0 < l := by have := hpos.lt; omega
  have hN : a + l < N := h.span_left ▸ hD.lt_span
  -- the extreme of the item of `F` is a strict entry, so `G` covers it
  have hF := hD.extreme_ne_zero h.left h.span_left
  have hG : ent (cM h.right h.span_right) a (N - (a + l)) ≠ 0 := by
    rw [hl.cM_eq (by omega) hN.le]; exact hF
  obtain ⟨b, e, hb, he, hitem, heN⟩ :=
    exists_item_of_cM_ne_zero h.right h.span_right ha (by omega) hN hG
  -- the covering item of `G` is in turn covered on `F`, hence is the same interval
  obtain ⟨E, hE⟩ := exists_itemOf h.right hitem heN
  have hbe : b + (e - b) = e := by have := hitem.lt; omega
  have heN' : e < N := h.span_right ▸ heN
  have hG' := hE.extreme_ne_zero h.right h.span_right
  rw [hbe, hl.cM_eq hitem.lt heN'.le] at hG'
  obtain ⟨b', e', hb', he', hitem', -⟩ :=
    exists_item_of_cM_ne_zero h.left h.span_left hitem.one_le hitem.lt heN' hG'
  obtain ⟨rfl, rfl⟩ := item_within ha hD.cut_left hD.cut_right (by omega) hitem'
    (by omega) (by omega)
  have hbb : b = b' := by omega
  have hee : e = b' + l := by omega
  subst hbb hee
  rw [show b + l - b = l by omega] at hE
  refine ⟨E, hitem, hE, ?_⟩
  have h1 := hD.extreme h.left h.span_left
  have h2 := hE.extreme h.right h.span_right
  rw [hl.cM_eq (by omega) hN.le, h1, neg_inj, _root_.inv_inj] at h2
  exact ⟨h2.symm, cellSchur_eq_of_chi_eq hE.connected hD.connected
    (by rw [hE.span_eq, hD.span_eq]) h2.symm⟩

end SkewExistenceAyb
