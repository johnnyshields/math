/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/BorderEndsG.lean (adapted: the forward and turned ends carry the border index; renamed EndForwardIdx, EndTurnedIdx, border_ends_idx)
import SkewRestorationClock.Grid.BorderProfile

/-!
# The product of a border board is the product of its two end inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, proof): "`G_{Z_i} = U_{c_{i-1}} U^*_{c_i}`", and «Calibration on the pitch grid»
(`lem:calibration`, proof): "The two source ends may belong to an internal link."

For a profile `P` with occurrences of a prime `f` of span `s > 0` (`ProfileOcc`) and any border
`i ≤ r` with board `Z_i` of span `mb` (the selection of `border_board_sel`), `border_ends_idx` gives the
forward end `UL` and the turned end `UR` of the border: the input of the parent (`i = 0`) or of the
previous child, and the turned input of the next child or of the parent end (`i = r`).  Their
product is the border product `G(Z_i) = U^* U` below `min (mb - s) (s + 1)`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries MvPolynomial

/-- The forward ends of the borders of a profile: the input of the parent board, or of the board of
a coarse child of span `s`. -/
def EndForwardIdx {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
    (i : ℕ) (U : LambdaField⟦X⟧) : Prop :=
  (i = 0 ∧ U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ∨
    ∃ k, i = k + 1 ∧ k < O.r ∧ ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (CY IY : Finset (Fin (s + 1))), IsChildBoard O.mate k LY CY IY ∧ U = unitU s LY jtSeries

/-- The turned ends of the borders of a profile: the turned input of the parent board, or of the
board of a coarse child of span `s`. -/
def EndTurnedIdx {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
    (i : ℕ) (U : LambdaField⟦X⟧) : Prop :=
  (i = O.r ∧ U = unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries) ∨
    (i < O.r ∧ ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (CY IY : Finset (Fin (s + 1))), IsChildBoard O.mate i LY CY IY ∧
        U = unitU s (antiT LY) jtSeries)

/-- **The border product is the product of the end inputs.** -/
theorem border_ends_idx {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
    (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hε : ∀ k, k < O.r → ∃ ε : ℤˣ, occMinor O.mate.Qr O.mate.Qc O.mate.a O.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    {i : ℕ} (hi : i ≤ O.r) {mb : ℕ} (hm : O.mate.e i - O.mate.a i = mb)
    {LZ : Matrix (Fin (mb + 1)) (Fin (mb + 1)) LambdaField} {CZ IZ : Finset (Fin (mb + 1))}
    (hZ : IsPaddedInverse (mulMat mb jtSeries) LZ CZ IZ)
    (hCZ : ∀ x (hx : x < mb + 1), (⟨x, hx⟩ : Fin (mb + 1)) ∈ CZ ↔
      O.mate.a i + x ∈ window O.mate.Qc (O.mate.a i) (O.mate.e i + 1))
    (hIZ : ∀ x (hx : x < mb + 1), (⟨x, hx⟩ : Fin (mb + 1)) ∈ IZ ↔
      O.mate.a i + x ∈ window O.mate.Qr (O.mate.a i) (O.mate.e i + 1)) :
    ∃ UL UR : LambdaField⟦X⟧, EndForwardIdx O i UL ∧ EndTurnedIdx O i UR ∧
      AgreeBelow (min (mb - s) (s + 1)) (UL * UR) (gOf mb jtSeries LZ) := by
  classical
  have hr' : 1 ≤ O.r := O.r_pos
  have hfl := O.flags
  have hD := O.mate
  -- the length of the gaps
  have hea : ∀ k, k < O.r → O.e k = O.a (k + 1) + s := fun k hk => O.e_eq k hk
  -- forward end
  have hF : ∃ UL, EndForwardIdx O i UL ∧
      AgreeBelow (min (mb - s) (s + 1)) UL (unitU mb LZ jtSeries) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · have hmb : mb = O.e 0 := by
        have := hfl.a_zero
        change O.a 0 = 0 at this
        change O.e 0 - O.a 0 = mb at hm
        omega
      subst hmb
      refine ⟨_, Or.inl ⟨rfl, rfl⟩, ?_⟩
      have := forward_parent_agree_profile O hs hZ hCZ hIZ
      refine this.mono ?_
      have h1 := hea 0 hr'
      have h2 : O.a 1 = O.e 0 - s := by rw [zero_add] at h1; omega
      omega
    · have hk : 0 < O.r := hr'
      obtain ⟨LY, CY, IY, hY, hag⟩ := forward_prev_agree O.mate hs hi1 hi hd
        (by simpa using hε (i - 1) (by omega)) hm hZ hCZ hIZ
      exact ⟨_, Or.inr ⟨i - 1, by omega, by omega, LY, CY, IY, hY, rfl⟩, hag.mono (by omega)⟩
  have hT : ∃ UR, EndTurnedIdx O i UR ∧
      AgreeBelow (min (mb - s) (s + 1)) UR (unitU mb (antiT LZ) jtSeries) := by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · obtain ⟨LY, CY, IY, hY, hag⟩ := turned_next_agree O.mate hs hlt hd (hε i hlt) hm hZ hCZ hIZ
      exact ⟨_, Or.inr ⟨hlt, LY, CY, IY, hY, rfl⟩, hag.mono (by omega)⟩
    · have := turned_parent_agree_profile O hm hZ hCZ hIZ
      refine ⟨_, Or.inl ⟨rfl, rfl⟩, this.mono ?_⟩
      have h1 := hea (O.r - 1) (by omega)
      have h2 : O.r - 1 + 1 = O.r := by omega
      rw [h2] at h1
      have h3 : O.e O.r = Prof.span P := hfl.e_last
      change O.e O.r - O.a O.r = mb at hm
      omega
  obtain ⟨UL, hUL, hagL⟩ := hF
  obtain ⟨UR, hUR, hagR⟩ := hT
  refine ⟨UL, UR, hUL, hUR, ?_⟩
  unfold gOf
  rw [mul_comm UL UR]
  exact hagR.mul hagL

end SkewRestorationClock.Grid
