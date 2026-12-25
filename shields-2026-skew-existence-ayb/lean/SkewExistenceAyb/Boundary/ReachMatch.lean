/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Width

/-!
# Matching the items wider than the reach

Formalizes the first step of the proof of `lem:proper-alignment` of
`shields-2026-skew-existence-ayb.tex` (`subsec:proper-alignment`): when `[X]` has reach at most
`e`, every positive item of width `l > e` is matched with its monic, the two borders agree below
`l - e`, and the comparison of its interior words again has reach at most `e`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N a l e : ℕ}

namespace Coequal

variable {F G D D' : Diagram}

/-- `[X]_{ij} = 0` whenever `j - i > e`: `X` vanishes below total `N - e`. -/
def ReachLE (h : Coequal F G N) (e : ℕ) : Prop := VanishesBelow (ent h.xM) N (N - e)

theorem ReachLE.entry {h : Coequal F G N} (r : h.ReachLE e) {i j : ℕ} (hij : i + e < j)
    (hj : j ≤ N) : ent h.xM i (N - j) = 0 :=
  r i (N - j) (by omega) (Nat.sub_le _ _) (by omega)

/-- **Items wider than the reach are matched**, with the same monic. -/
theorem reach_match_item (h : Coequal F G N) (r : h.ReachLE e) (hD : ItemOf F a l D)
    (hpos : IsPositiveItem (wordX F) (wordY F) a (a + l)) (hl : e < l) :
    ∃ D', ∃ _ : Matched (D := D) (D' := D') h a l,
      IsPositiveItem (wordX G) (wordY G) a (a + l) := by
  have ha := hpos.one_le
  have hN : a + l < N := h.span_left ▸ hD.lt_span
  have strict : ∀ {b c : ℕ}, e < c → b + c < N →
      ent (cM h.right h.span_right) b (N - (b + c))
        = ent (cM h.left h.span_left) b (N - (b + c)) := by
    intro b c hc hbc
    have := r.entry (i := b) (j := b + c) (by omega) hbc.le
    rwa [h.ent_xM, sub_eq_zero] at this
  have hF := hD.extreme_ne_zero h.left h.span_left
  have hG : ent (cM h.right h.span_right) a (N - (a + l)) ≠ 0 := by
    rw [strict hl hN]; exact hF
  obtain ⟨b, c, hb, hc, hitem, hcN⟩ :=
    exists_item_of_cM_ne_zero h.right h.span_right ha hpos.lt hN hG
  obtain ⟨E, hE⟩ := exists_itemOf h.right hitem hcN
  have hlt := hitem.lt
  have hcN' : c < N := h.span_right ▸ hcN
  have hbc : b + (c - b) = c := by omega
  have hG' := hE.extreme_ne_zero h.right h.span_right
  rw [hbc] at hG'
  have hF' : ent (cM h.left h.span_left) b (N - c) ≠ 0 := by
    have := strict (b := b) (c := c - b) (by omega) (by omega)
    rw [hbc] at this
    rwa [← this]
  obtain ⟨b', c', hb', hc', hitem', -⟩ :=
    exists_item_of_cM_ne_zero h.left h.span_left hitem.one_le hlt hcN' hF'
  -- the covering item of `F` is the original one
  have hbb : b' = a := by
    by_contra hne
    have := hitem'.above (a - 1) (by omega) (by omega)
    have h2 : heightB F (a - 1) = 1 := hD.cut_left.2
    rw [heightB] at h2
    omega
  have hcc : c' = a + l := by
    by_contra hne
    have := hitem'.above (a + l) (by omega) (by omega)
    have h2 : heightB F (a + l) = 1 := hD.cut_right.2
    rw [heightB] at h2
    omega
  obtain rfl : b = a := by omega
  obtain rfl : c = b + l := by omega
  rw [show b + l - b = l by omega] at hE
  have h1 := hD.extreme h.left h.span_left
  have h2 := hE.extreme h.right h.span_right
  rw [strict hl hN, h1, neg_inj, _root_.inv_inj] at h2
  exact ⟨E, ⟨hD, hE, h2.symm⟩, hitem⟩

end Coequal

namespace Matched

variable {F G D D' : Diagram} {h : Coequal F G N}

/-- The column borders agree below `l - e`. -/
theorem reach_mu (M : Matched (D := D) (D' := D') h a l) (r : h.ReachLE e) :
    ∀ y, y + e < l → coeff y (M.left.mu h.left) = coeff y (M.right.mu h.right) := by
  intro y hy
  have hN : a + l < N := h.span_left ▸ M.left.lt_span
  have h0 : ent h.xM a (N - (a + l - y)) = 0 := r.entry (by omega) (by omega)
  rw [h.ent_xM, M.right.opening_row h.right h.span_right (by omega),
    M.left.opening_row h.left h.span_left (by omega), M.chi_eq, sub_eq_zero, neg_inj] at h0
  exact (mul_right_cancel₀ (inv_ne_zero (chi_ne_zero _)) h0).symm

/-- The row borders agree below `l - e`. -/
theorem reach_nu (M : Matched (D := D) (D' := D') h a l) (r : h.ReachLE e) :
    ∀ k, k + e < l → coeff k (M.left.nu h.left) = coeff k (M.right.nu h.right) := by
  intro k hk
  have c1 : PowerSeries.constantCoeff (M.left.mu h.left) ≠ 0 := by
    rw [(constantCoeff_nu M.left h.left).2]; exact one_ne_zero
  have c2 : PowerSeries.constantCoeff (M.right.mu h.right) ≠ 0 := by
    rw [(constantCoeff_nu M.right h.right).2]; exact one_ne_zero
  have hμ : Agree k (M.left.mu h.left) (M.right.mu h.right) := fun j hj =>
    M.reach_mu r j (by omega)
  have hmul : Agree k (M.left.nu h.left * M.left.mu h.left)
      (M.right.nu h.right * M.right.mu h.right) := fun j hj => M.nu_mul_mu j (by omega)
  have := hmul.mul (hμ.inv c1 c2)
  rw [mul_assoc, PowerSeries.mul_inv_cancel _ c1, mul_one, mul_assoc,
    PowerSeries.mul_inv_cancel _ c2, mul_one] at this
  exact this k le_rfl

/-- The raw rows of the interior comparison are the ambient ones below `l - e`. -/
theorem reach_raw (M : Matched (D := D) (D' := D') h a l) (r : h.ReachLE e) {p : ℕ}
    (hp0 : 0 < p) (hp : p + e < l) (s : ℕ+) :
    coeff p (qS M.right.connected s) - coeff p (qS M.left.connected s)
      = coeff p (qS h.right s) - coeff p (qS h.left s) := by
  have c1 : PowerSeries.constantCoeff (M.left.nu h.left) ≠ 0 := by
    rw [(constantCoeff_nu M.left h.left).1]; exact one_ne_zero
  have c2 : PowerSeries.constantCoeff (M.right.nu h.right) ≠ 0 := by
    rw [(constantCoeff_nu M.right h.right).1]; exact one_ne_zero
  have hν : Agree p (M.left.nu h.left) (M.right.nu h.right) := fun k hk =>
    M.reach_nu r k (by omega)
  have e1 := congrArg (dh s) (M.zlog_diff p)
  rw [← hν.zl c1 c2 p le_rfl, sub_self, add_zero, dh_sub, dh_sub, dh_coeff_zlog, dh_coeff_zlog,
    dh_coeff_zlog, dh_coeff_zlog, ← mul_sub, ← mul_sub] at e1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp0.ne') e1

/-- **The interior comparison has reach at most `e`.** -/
theorem reach_interior (M : Matched (D := D) (D' := D') h a l) (r : h.ReachLE e) :
    M.coequal.ReachLE e := by
  intro p b hp hb hpb
  have hlN : a + l < N := h.span_left ▸ M.left.lt_span
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [ent_of_lt _ (Nat.succ_pos l) (by omega)]
    exact M.coequal.xM_zero_row _
  have logs : ∀ s : ℕ+, l - (l - p - e - 1) ≤ s → (s : ℕ) ≤ l →
      coeff p (qS M.coequal.right s) = coeff p (qS M.coequal.left s) := by
    intro s hs hsl
    have e0 : coeff p (qS h.right s) - coeff p (qS h.left s) = 0 :=
      h.reach_bound r s (by omega) (by omega) (by omega)
    exact sub_eq_zero.mp ((M.reach_raw r hp0 (by omega) s).trans e0)
  exact row_zero_of_logs M.coequal (p := p) (q := l - p - e - 1) hp (by omega) logs b (by omega)

end Matched

end SkewExistenceAyb
