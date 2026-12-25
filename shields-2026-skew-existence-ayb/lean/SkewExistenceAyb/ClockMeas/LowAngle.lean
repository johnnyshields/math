/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.LagMarker.Subst

/-!
# The low angle at a small offset

"Clearance at the measured step" of `subsec:clock-angle` of
`shields-2026-skew-existence-ayb.tex`, in the case `Ω < b`.  The pivot of the lag row `D` has
second exponent `N - D - Ω`, and the normalized entries are gridded on `b` through the relative
cost `b - 1` above it, that is at all totals below `N - Ω + b`.  Then every hypothesis of
`lem:lag-marker` holds through `b - 1`: the change of variable is trivial below `b`, the whole
rows `D + j` vanish, and the two ends exchange their heads.
-/

namespace SkewExistenceAyb.ClockMeas

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Caps
  SkewExistenceAyb.LagMarker

variable {F G : Diagram} {N D : ℕ}

/-- **The clearance below `b` at `Ω < b`.** -/
theorem low_angle_clearance (h : Coequal F G N) {b Ω : ℕ} (hD : 0 < D) (bD : b ∣ D) (Ωb : Ω < b)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (grid : ∀ p q, p + q < N - Ω + b → substXY φ (ent h.xM) p q ≠ 0 → b ∣ p ∧ b ∣ q)
    (input : substXY φ (ent h.xM) D (N - (D + Ω)) ≠ 0)
    (last : ∀ a < N - (D + Ω), substXY φ (ent h.xM) D a = 0) :
    (∀ t, 2 ≤ t → t ≤ b → PowerSeries.coeff t φ = 0) ∧
      (∀ j, 0 < j → j < b →
        ent h.xM D (N - (D + Ω) + j) = 0 ∧ (∀ a ≤ N, ent h.xM (D + j) a = 0) ∧
          ∀ q ≤ N, substXY φ (ent h.xM) (D + j) q = 0) ∧
      labels F D Ω ∪ labels G D Ω = labels F 0 Ω ∧
      labels F D Ω ∩ labels G D Ω = labels F (N - Ω) Ω ∧
      labels F (N - (D + Ω)) Ω = labels G D Ω ∧
      labels G (N - (D + Ω)) Ω = labels F D Ω := by
  have bD' : b ≤ D := Nat.le_of_dvd hD bD
  have ΩD : Ω < D := by omega
  have mN : D + Ω < N := by
    by_contra c
    apply input
    rw [show N - (D + Ω) = 0 by omega]
    unfold substXY
    refine sum_eq_zero fun p _ => sum_eq_zero fun q hq => ?_
    have := mem_range.mp hq
    rw [show q = 0 by omega, ent_column_zero, mul_zero]
  have bm : b ∣ N - (D + Ω) := (grid D _ (by omega) input).2
  have zero : ∀ p q, p + q < N - Ω + b → ¬b ∣ p → substXY φ (ent h.xM) p q = 0 :=
    fun p q c np => by
      by_contra ne0
      exact np (grid p q c ne0).1
  have zero' : ∀ p q, p + q < N - Ω + b → ¬b ∣ q → substXY φ (ent h.xM) p q = 0 :=
    fun p q c nq => by
      by_contra ne0
      exact nq (grid p q c ne0).2
  have nd : ∀ j, 0 < j → j < b → ¬b ∣ D + j := fun j j0 jb d =>
    absurd (Nat.le_of_dvd j0 ((Nat.dvd_add_right bD).1 d)) (by omega)
  have visible : ∀ i c, D < i → i ≤ D + max Ω (b - 1) → i ≤ c → c ≤ N →
      substXY φ (ent h.xM) i (N - c) = 0 := by
    intro i c Di ib ic cN
    refine zero _ _ (by omega) fun d => ?_
    have := nd (i - D) (by omega) (by omega)
    rw [show D + (i - D) = i by omega] at this
    exact this d
  have far : ∀ y, D + Ω < y → y ≤ D + (b - 1) → y + (D + Ω) ≤ N →
      substXY φ (ent h.xM) (y + D) (N - (y + (D + Ω))) = 0 := by
    intro y a c d
    refine zero _ _ (by omega) fun q => ?_
    have := nd (y - D) (by omega) (by omega)
    rw [show D + (y - D) = y by omega] at this
    exact this ((Nat.dvd_add_left bD).1 q)
  have vertical : ∀ j, 0 < j → j ≤ b - 1 →
      substXY φ (ent h.xM) (D + j) (N - (D + Ω)) = 0 := fun j j0 jb =>
    zero _ _ (by omega) (nd j j0 (by omega))
  have transverse : ∀ j, 0 < j → j ≤ b - 1 →
      substXY φ (ent h.xM) D (N - (D + Ω) + j) = 0 := fun j j0 jb => by
    refine zero' _ _ (by omega) fun d => ?_
    exact absurd (Nat.le_of_dvd j0 ((Nat.dvd_add_right bm).1 d)) (by omega)
  obtain ⟨flat, rows⟩ := lag_marker_tests_subst h hD ΩD (s := b - 1) (by omega) low ne h0 h1
    visible input last far vertical transverse
  obtain ⟨u1, u2, -, -, u5, u6⟩ := lag_marker_unions_subst h hD (J₀ := Ω) (s := b - 1) (by omega)
    (by omega) low ne h0 h1
    (fun i c a a' e f => visible i c a (by omega) e f) input last far vertical transverse
  exact ⟨fun t a c => flat t a (by omega), fun j j0 jb => rows j j0 (by omega),
    u1, u2, u5, u6⟩

end SkewExistenceAyb.ClockMeas
