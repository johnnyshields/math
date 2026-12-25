/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Reach.Alignment

/-!
# Local physical owner comparisons

An explicitly separated earlier board and live board provide the two actual
private closing-column tests. The earlier board may have arbitrarily large
reach: only its grid support is used. The live board has the fitted high
boundary, and its nonzero leading profile is retained at an actual private
position. No global reach bound for the sum is assumed.
-/

namespace SkewExistenceAyb.WiderPhysicalOwnerLocal

open PowerSeries SkewGluing SkewRestorationClock.Words

variable {F G D E : Diagram} {N A L b ε h : ℕ} {H : Coequal F G N}

/-- A physical decomposition, with the high boundary of the live reading and
its nonzero fitted leading value at an actual private proper pair. `old` is
supported on both older axes; no reach bound is imposed on it. -/
structure Separated (H : Coequal F G N) (h ε : ℕ)
    (old live : ℕ → ℕ → HField) where
  entries : ∀ i j, i ≤ N → j ≤ N → H.rx i j = old i j + live i j
  old_axes : ∀ i j, old i j ≠ 0 → h ∣ i ∧ h ∣ (N - j)
  live_high : ∀ i j, i ≤ j → j ≤ N → i + ε < j → live i j = 0
  lead_i : ℕ
  lead_positive : 0 < lead_i
  lead_fit : lead_i + ε < N
  lead_private : ¬ h ∣ lead_i
  lead_value : HField
  lead_nonzero : lead_value ≠ 0
  leading : live lead_i (lead_i + ε) = lead_value

/-- The supplied leading coefficient is the actual nonzero coefficient of the
physical comparison, not a formal completion at a grid point. -/
theorem actual_leading {old live : ℕ → ℕ → HField} (S : Separated H h ε old live) :
    H.rx S.lead_i (S.lead_i + ε) = S.lead_value ∧
      H.rx S.lead_i (S.lead_i + ε) ≠ 0 := by
  have oldzero : old S.lead_i (S.lead_i + ε) = 0 := by
    by_contra ne
    exact S.lead_private (S.old_axes _ _ ne).1
  have eq := S.entries S.lead_i (S.lead_i + ε) (by have := S.lead_fit; omega)
    (by have := S.lead_fit; omega)
  rw [oldzero, S.leading, zero_add] at eq
  exact ⟨eq, eq ▸ S.lead_nonzero⟩

/-- A proper high input at a private first exponent is zero on the actual
comparison. This is a local subtraction of the separated layers, not a reach
bound on the whole comparison. -/
theorem private_high {old live : ℕ → ℕ → HField} (S : Separated H h ε old live)
    {i j : ℕ} (ij : i ≤ j) (jN : j ≤ N) (high : i + ε < j)
    (off : ¬ h ∣ i) : H.rx i j = 0 := by
  have oz : old i j = 0 := by
    by_contra ne
    exact off (S.old_axes i j ne).1
  rw [S.entries i j (by omega) jN, oz, S.live_high i j ij jN high, add_zero]

/-- The two actual closing-column comparisons at a wide item: one at the
opening owner and one at the true turned closing owner. -/
theorem owner_closing_zeros {old live : ℕ → ℕ → HField}
    (M : Matched (D := D) (D' := E) H A L) (S : Separated H h ε old live)
    (hA : h ∣ A) (hZ : h ∣ N - (A + L)) (hb : b ≤ h)
    (wide : b + ε ≤ L) {k : ℕ} (k0 : 0 < k) (kb : k < b) :
    ent H.xM (A + k) (N - (A + L)) = 0 ∧
      ent H.rot.xM (N - (A + L) + k) (N - (N - (A + L) + L)) = 0 := by
  have top : A + L < N := H.span_left ▸ M.left.lt_span
  have off : ¬ h ∣ A + k := fun d =>
    (Nat.not_le_of_lt (show k < h by omega)) (Nat.le_of_dvd k0 ((Nat.dvd_add_right hA).mp d))
  have offR : ¬ h ∣ N - (A + L) + k := fun d =>
    (Nat.not_le_of_lt (show k < h by omega)) (Nat.le_of_dvd k0 ((Nat.dvd_add_right hZ).mp d))
  have left := private_high S (i := A + k) (j := A + L) (by omega) (by omega) (by omega) off
  have right := private_high S (i := N - (A + L) + k) (j := N - (A + L) + L)
    (by omega) (by omega) (by omega) offR
  constructor
  · exact left
  · rw [H.ent_rot, show ent H.xM (N - (A + L) + k) (N - (N - (A + L) + L)) = 0 from right,
      neg_zero]

/-- At either actual closing column the matched owners have the same near
coefficient, without a global reach assumption. -/
theorem owner_gauge_transfer {old live : ℕ → ℕ → HField}
    (M : Matched (D := D) (D' := E) H A L) (S : Separated H h ε old live)
    (hA : h ∣ A) (hZ : h ∣ N - (A + L)) (hb : b ≤ h)
    (wide : b + ε ≤ L) {k : ℕ} (k0 : 0 < k) (kb : k < b) :
    coeff k (M.left.nu H.left) = coeff k (M.right.nu H.right) ∧
      coeff k (M.left.mu H.left) = coeff k (M.right.mu H.right) := by
  have z := owner_closing_zeros M S hA hZ hb wide k0 kb
  have transfer : ∀ {F G D E : Diagram} {H : Coequal F G N} {a : ℕ}
      (T : Matched (D := D) (D' := E) H a L),
      ent H.xM (a + k) (N - (a + L)) = 0 →
      coeff k (T.left.nu H.left) = coeff k (T.right.nu H.right) := by
    intro F G D E H a T obs
    rw [H.ent_xM, T.right.closing_col H.right H.span_right (by omega),
      T.left.closing_col H.left H.span_left (by omega), T.chi_eq, sub_eq_zero, neg_inj] at obs
    exact (mul_right_cancel₀ (inv_ne_zero (chi_ne_zero T.left.connected)) obs).symm
  exact ⟨transfer M z.1, transfer M.turn z.2⟩

end SkewExistenceAyb.WiderPhysicalOwnerLocal
