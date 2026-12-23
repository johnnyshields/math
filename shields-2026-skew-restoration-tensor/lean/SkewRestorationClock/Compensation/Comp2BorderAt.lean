/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2BorderAt.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.BorderAssembly

/-!
# The matched border of the source, with its index

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof, `eq:normal-border`): "The two source ends may belong to an internal
link."

`Grid.border_small` returns the two source ends `U_L`, `U_R` of the matched border without saying
which border.  `border_small_at` returns the index `i ≤ r`: the forward end `U_L` is the forward
input of the parent when `i = 0` and of the board of the occurrence `i - 1` otherwise
(`EndForwardAt`), and the turned end `U_R` is the turned input of the board of the occurrence `i`
when `i < r` and of the parent when `i = r` (`EndTurnedAt`).  The proofs are those of
`border_ends_G` and `border_small` with the index kept.  The congruence is stated through degree
`m ≤ s`, the terminal degree included: the two border products agree below `min (a₁, s + 1)` and
their difference is small at `f` in degrees `d < a₁`, so `m < a₁` and `m ≤ s` suffice.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon PowerSeries MvPolynomial

/-- The forward end of the border `i`. -/
def EndForwardAt {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s) (i : ℕ)
    (U : LambdaField⟦X⟧) : Prop :=
  (i = 0 ∧ U = unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ∨
    (0 < i ∧ ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard O.mate (i - 1) LY CY IY ∧ U = unitU s LY jtSeries)

/-- The turned end of the border `i`. -/
def EndTurnedAt {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s) (i : ℕ)
    (U : LambdaField⟦X⟧) : Prop :=
  (i < O.r ∧ ∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard O.mate i LY CY IY ∧ U = unitU s (antiT LY) jtSeries) ∨
    (i = O.r ∧ U = unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)

/-- **The border product is the product of the end inputs.** -/
theorem border_ends_G_at {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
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
    ∃ UL UR : LambdaField⟦X⟧, EndForwardAt O i UL ∧ EndTurnedAt O i UR ∧
      AgreeBelow (min (mb - s) (s + 1)) (UL * UR) (gOf mb jtSeries LZ) := by
  classical
  have hr' : 1 ≤ O.r := O.r_pos
  have hfl := O.flags
  have hD := O.mate
  -- the length of the gaps
  have hea : ∀ k, k < O.r → O.e k = O.a (k + 1) + s := fun k hk => O.e_eq k hk
  -- forward end
  have hF : ∃ UL, EndForwardAt O i UL ∧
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
      exact ⟨_, Or.inr ⟨hi1, LY, CY, IY, hY, rfl⟩, hag.mono (by omega)⟩
  have hT : ∃ UR, EndTurnedAt O i UR ∧
      AgreeBelow (min (mb - s) (s + 1)) UR (unitU mb (antiT LZ) jtSeries) := by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · obtain ⟨LY, CY, IY, hY, hag⟩ := turned_next_agree O.mate hs hlt hd (hε i hlt) hm hZ hCZ hIZ
      exact ⟨_, Or.inl ⟨hlt, LY, CY, IY, hY, rfl⟩, hag.mono (by omega)⟩
    · have := turned_parent_agree_profile O hm hZ hCZ hIZ
      refine ⟨_, Or.inr ⟨rfl, rfl⟩, this.mono ?_⟩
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


/-- **The first border of the mate against the matched border of the source.** -/
theorem border_small_at {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda} {s : ℕ}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hε₁ : ∀ k, k < O₁.r → ∃ ε : ℤˣ, occMinor O₁.mate.Qr O₁.mate.Qc O₁.mate.a O₁.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    (hε₂ : ∀ k, k < O₂.r → ∃ ε : ℤˣ, occMinor O₂.mate.Qr O₂.mate.Qc O₂.mate.a O₂.mate.e k =
      ((ε : ℤ) : Lambda) * f)
    {m : ℕ} (hms : m ≤ s) (hma : m < O₂.a 1) :
    ∃ (i : ℕ) (UL UR UY : LambdaField⟦X⟧), i ≤ O₁.r ∧ EndForwardAt O₁ i UL ∧ EndTurnedAt O₁ i UR ∧
      (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard O₂.mate 0 LY CY IY ∧ UY = unitU s (antiT LY) jtSeries) ∧
      SmallSeries f m
        (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * UY - UL * UR) := by
  classical
  have hr₂ : 1 ≤ O₂.r := O₂.r_pos
  obtain ⟨-, hrel⟩ := profiles_match hf hfs hs hd O₁ O₂ hM hMne hP
  obtain ⟨i, hi₁, mb, hm1, hm2, L₁, L₂, C₁, I₁, C₂, I₂, hZ₁, hZ₂, hC₁, hI₁, hC₂, hI₂, hG⟩ :=
    mates_G_small_sel hf hfs O₁.mate O₂.mate hrel (j := 0) (by omega)
  have ha0 : O₂.a 0 = 0 := O₂.flags.a_zero
  have hea0 := O₂.e_eq 0 hr₂
  rw [zero_add] at hea0
  have hmb : mb = O₂.mate.e 0 := by
    change O₂.e 0 - O₂.a 0 = mb at hm2
    change mb = O₂.e 0
    omega
  subst hmb
  -- the mate side: `U_H U_{Y*}` is the border product of the first border
  have hfwd := forward_parent_agree_profile O₂ hs hZ₂ hC₂ hI₂
  obtain ⟨LY, CY, IY, hY, htur⟩ := turned_next_agree O₂.mate hs hr₂ hd (hε₂ 0 hr₂) hm2 hZ₂ hC₂ hI₂
  have hmate : AgreeBelow (min (O₂.a 1) (s + 1))
      (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries * unitU s (antiT LY) jtSeries)
      (gOf (O₂.mate.e 0) jtSeries L₂) :=
    agreeBelow_G_of_factors (hfwd.mono (min_le_left _ _)) (htur.mono (min_le_right _ _))
  -- the source side: the border product is `U_L U_R`
  obtain ⟨UL, UR, hUL, hUR, hsrc⟩ := border_ends_G_at O₁ hs hd hε₁ hi₁ hm1 hZ₁ hC₁ hI₁
  have hmbs : O₂.mate.e 0 - s = O₂.a 1 := by
    change O₂.e 0 - s = O₂.a 1
    omega
  rw [hmbs] at hsrc
  refine ⟨i, UL, UR, unitU s (antiT LY) jtSeries, hi₁, hUL, hUR, ⟨LY, CY, IY, hY, rfl⟩, ?_⟩
  have hmb : m + s < O₂.mate.e 0 := by
    change m + s < O₂.e 0
    omega
  refine smallSeries_border_of_G hf hmb (L₁ := L₂) (L₂ := L₁) ?_ ?_ ?_
  · intro d hd' hds
    have := FSmall.sub hf (FSmall.zero hf) (hG d hd' hds)
    rwa [zero_sub, neg_sub] at this
  · exact hmate.mono (by omega)
  · exact hsrc.mono (by omega)


end SkewRestorationClock.Grid
