/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.Subst
import SkewExistenceAyb.Layers.CapWords

/-!
# The physical stops in the signed calculation

`subsec:signed-stops` of `shields-2026-skew-existence-ayb.tex`.  With `A = N - w` and the
substituted entries `X'_{p,q} = substXY φ (ent h.xM) p q`, the lists of `eq:signed-data` are
`x_i^u = X'_{A-i, i+u}`.  The two inputs `eq:signed-inputs` give the two tests of
`lem:lag-marker`, hence `eq:signed-end-data` and, through `lem:cap-input`, the two end pieces of
span `D + w`, coequal with ratio one below `z^b`.

`eq:signed-inputs`, the visible zeros, the last input and the far border tests are hypotheses.
-/

namespace SkewExistenceAyb.Signed

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Caps
  SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

variable {F G : Diagram} {N D w : ℕ}

/-- The list `x_i^u = X'_{A-i, i+u}` of `eq:signed-data`, `A = N - w`. -/
noncomputable def xList (h : Coequal F G N) (φ : PowerSeries HField) (w i u : ℕ) : HField :=
  substXY φ (ent h.xM) (N - w - i) (i + u)

/-- The substituted entries are skew. -/
theorem substXY_skew (h : Coequal F G N) (φ : PowerSeries HField) (p q : ℕ) :
    substXY φ (ent h.xM) p q = -substXY φ (ent h.xM) q p := by
  unfold substXY
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [h.ent_skew a b]
  ring

/-- **The rows cleared during the measurement.**  When `x_D^u` and `x_{A-D}^u` vanish for
`0 < u ≤ s`, the two normalized tests of `lem:lag-marker` hold through `s`: the change of
variable is trivial through `s` and the whole rows `D + j`, `0 < j ≤ s`, vanish. -/
theorem signed_row_clear (h : Coequal F G N) {s : ℕ} (hD : 0 < D) (hw : w < D) (hs : s < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (visible : ∀ i c, D < i → i ≤ D + max w s → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0)
    (input : xList h φ w (N - w - D) 0 ≠ 0)
    (last : ∀ a < N - (D + w), substXY φ (ent h.xM) D a = 0)
    (far : ∀ y, D + w < y → y ≤ D + s → y + (D + w) ≤ N →
      substXY φ (ent h.xM) (y + D) (N - (y + (D + w))) = 0)
    (lower : ∀ u, 0 < u → u ≤ s → xList h φ w D u = 0)
    (upper : ∀ u, 0 < u → u ≤ s → xList h φ w (N - w - D) u = 0) :
    (∀ t, 2 ≤ t → t ≤ s + 1 → coeff t φ = 0) ∧
      ∀ j, 0 < j → j ≤ s →
        ent h.xM D (N - (D + w) + j) = 0 ∧ (∀ a ≤ N, ent h.xM (D + j) a = 0) ∧
          ∀ q ≤ N, substXY φ (ent h.xM) (D + j) q = 0 := by
  have mN : D + w < N := by
    by_contra c
    apply input
    have e : N - w - D = 0 := by omega
    unfold xList
    rw [e, Nat.add_zero]
    unfold substXY
    refine sum_eq_zero fun p _ => sum_eq_zero fun q hq => ?_
    have := mem_range.mp hq
    rw [show q = 0 by omega, ent_column_zero, mul_zero]
  have eA : N - w - (N - w - D) = D := by omega
  have eA' : N - w - D = N - (D + w) := by omega
  have input' : substXY φ (ent h.xM) D (N - (D + w)) ≠ 0 := by
    have i := input
    unfold xList at i
    rwa [eA, Nat.add_zero, eA'] at i
  refine lag_marker_tests_subst h hD hw hs low ne h0 h1 visible input' last far ?_ ?_
  · intro j j0 js
    have l := lower j j0 js
    unfold xList at l
    rw [eA'] at l
    rw [substXY_skew h, l, neg_zero]
  · intro j j0 js
    have u := upper j j0 js
    unfold xList at u
    rwa [eA, eA'] at u

/-- **`subsec:signed-stops`, `eq:signed-end-data`.**  `k ∣ b ∣ E ∣ G` enters through `b ∣ E ∣ G`
and `w < b`.  From `eq:signed-inputs` (`first`, `second`): `b ∣ D`, `D + b ≤ d`, the change of
variable is trivial through `b - 1`, `[X]_{D, D+w-j} = 0` for `0 < j < b` with the whole rows
`D + j`, and the two end pieces of `lem:cap-input` are connected coequal words of span `D + w`
with ratio one below `z^b`. -/
theorem signed_end_data (h : Coequal F G N) {b E G' d p : ℕ} (hD : 0 < D) (hG : G' ∣ D)
    (bE : b ∣ E) (EG : E ∣ G') (Dd : D + G' ≤ d) (dp : d ≤ 2 * p) (wb : w < b)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (visible : ∀ i c, D < i → i ≤ D + max w (b - 1) → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0)
    (input : xList h φ w (N - w - D) 0 ≠ 0)
    (last : ∀ a < N - (D + w), substXY φ (ent h.xM) D a = 0)
    (far : ∀ y, D + w < y → y ≤ D + (b - 1) → y + (D + w) ≤ N →
      substXY φ (ent h.xM) (y + D) (N - (y + (D + w))) = 0)
    (first : ∀ i u, 0 < u → u < G' → i ≤ 2 * p → xList h φ w i u ≠ 0 → E ∣ i + u)
    (second : ∀ u, 0 < u → u < E → xList h φ w (N - w - D) u = 0) :
    b ∣ D ∧ D + b ≤ d ∧ (∀ t, 2 ≤ t → t ≤ b → coeff t φ = 0) ∧
      (∀ j, 0 < j → j < b →
        ent h.xM D (N - (D + w) + j) = 0 ∧ ∀ a ≤ N, ent h.xM (D + j) a = 0) ∧
      EndData F G N D w ∧
      ∃ (P Zs : Diagram) (C : CapData F G P Zs N D w),
        Coequal P (rotate Zs) (D + w) ∧
        (∀ j < b, uA (isConnectedSkew_rotate C.right) j = uA C.left j) ∧
        labels P D w = labels F (N - w) w ∧ labels (rotate Zs) 0 w = labels F 0 w ∧
        labels F D w ∩ labels G D w = labels F (N - w) w ∧
        labels F (N - (D + w)) w ∪ labels G (N - (D + w)) w = labels F 0 w := by
  have G0 : 0 < G' := Nat.pos_of_dvd_of_pos hG hD
  have E0 : 0 < E := Nat.pos_of_dvd_of_pos EG G0
  have b0 : 0 < b := by omega
  have bG : b ≤ G' := Nat.le_of_dvd G0 (bE.trans EG)
  have EleG : E ≤ G' := Nat.le_of_dvd G0 EG
  have GD : G' ≤ D := Nat.le_of_dvd hD hG
  have bD : b ∣ D := bE.trans (EG.trans hG)
  have lower : ∀ u, 0 < u → u ≤ b - 1 → xList h φ w D u = 0 := by
    intro u u0 ub
    have bE' : b ≤ E := Nat.le_of_dvd E0 bE
    by_contra c
    have e := first D u u0 (by omega) (by omega) c
    have eu : E ∣ u := (Nat.dvd_add_right (EG.trans hG)).1 e
    exact absurd (Nat.le_of_dvd u0 eu) (by omega)
  have upper : ∀ u, 0 < u → u ≤ b - 1 → xList h φ w (N - w - D) u = 0 := by
    intro u u0 ub
    have bE' : b ≤ E := Nat.le_of_dvd E0 bE
    exact second u u0 (by omega)
  have wD : w < D := by omega
  obtain ⟨flat, rows⟩ := signed_row_clear h hD wD (s := b - 1) (by omega) low ne h0 h1 visible
    input last far lower upper
  have mN : D + w < N := by
    by_contra c
    apply input
    have e : N - w - D = 0 := by omega
    unfold xList
    rw [e, Nat.add_zero]
    unfold substXY
    refine sum_eq_zero fun p _ => sum_eq_zero fun q hq => ?_
    have := mem_range.mp hq
    rw [show q = 0 by omega, ent_column_zero, mul_zero]
  have input' : substXY φ (ent h.xM) D (N - (D + w)) ≠ 0 := by
    have i := input
    unfold xList at i
    rwa [show N - w - (N - w - D) = D by omega, Nat.add_zero,
      show N - w - D = N - (D + w) by omega] at i
  obtain ⟨Ed, -⟩ := head_of_subst h hD (m := D + w) (by omega) (by omega) low ne h0 h1
    (fun i c a a' e f => visible i c a (by omega) e f) input' last
  rw [show D + w - D = w by omega] at Ed
  obtain ⟨P, Zs, C, ratio, l1, l2, l3, l4⟩ := end_pieces Ed wb (show b ≤ D by omega)
    (fun j j0 jb => (rows j j0 (by omega)).1)
  refine ⟨bD, by omega, fun t a c => flat t a (by omega), fun j j0 jb => ?_, Ed,
    P, Zs, C, (cap_input C).1, ratio, l1, l2, l3, l4⟩
  exact ⟨(rows j j0 (by omega)).1, (rows j j0 (by omega)).2.1⟩

end SkewExistenceAyb.Signed
