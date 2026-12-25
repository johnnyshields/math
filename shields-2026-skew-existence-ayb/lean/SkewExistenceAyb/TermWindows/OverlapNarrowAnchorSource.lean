/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapShortAnchor
import SkewExistenceAyb.TermWindows.OverlapNarrowCompensated

/-! # The old anchor at a genuinely short cost -/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]
variable {X Y : ℕ → ℕ → K} {n e δ d t p L Q w s : ℕ}
  {f : ZMod d → K} {F : ZMod L → K}

/-- At the actual probe `j=t`, `k=n-w-Q-t`, the old projected comparison equates
its current `Q`-step to the pre-change anchor defect. No post-change row is used. -/
theorem Cycle.short_old_anchor_balance [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ))) :
    X (n - d - Q) Q * (tabC Y n w t - tabC Y n w ((t : ℤ) + Q)) +
      tabC Y n 0 t * (tabX X n d w (d + Q) - tabX X n d w d) = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have width := S.band.width
  have δd' := S.band.δ_le
  have Qbig := T.big
  have band0 := E.ih 0 (by omega)
  have tdL := S.lag_add_le band0
  have tp : t < p := by omega
  have w0 : 0 < w := by omega
  have pos : (0 : ℤ) < t - d := by omega
  have offj : ¬(p : ℤ) ∣ (t : ℤ) - d := fun h => by
    have le := Int.le_of_dvd pos h
    omega
  have pm : (p : ℤ) ∣ (n : ℤ) - d := by
    have h := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at h
  have pq : (p : ℤ) ∣ Q := Int.natCast_dvd_natCast.2 T.p_Q
  have offk : ¬(p : ℤ) ∣ (n : ℤ) - w - Q - t - d := fun h => by
    have h' := (pm.sub pq).sub h
    have h'' : (p : ℤ) ∣ (t : ℤ) + w := by
      convert h' using 1
      omega
    have le := Int.le_of_dvd (by omega : (0 : ℤ) < t + w) h''
    omega
  have blank : tabC Y n 0 ((t : ℤ) + w) = 0 := by
    by_contra h
    have grid := (band0.1 (by omega) _ h).1
    have dw := grid.sub (Int.natCast_dvd_natCast.2 dt)
    have dw' : (d : ℤ) ∣ w := by
      convert dw using 1
      omega
    have le := Int.le_of_dvd (by omega : (0 : ℤ) < w) dw'
    omega
  have lead : tabX X n d 0 (d + Q) = X (n - d - Q) Q := by
    unfold tabX zent
    rw [ite_eq_left (by omega)]
    congr 1 <;> omega
  have eq := S.singular (s := w) (γ := w - (d - δ)) (by omega) (by omega) (by omega) E
    T.Q_pos T.p_Q (j := (t : ℤ)) (k := (n : ℤ) - w - Q - t)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) offj offk
  rw [lead, blank, sub_zero] at eq
  exact eq

/-- The old anchor exists exactly when the actual current list has the `Q`-step at `t`.
This is a condition on the pre-change table, not a period obtained from the anchored table. -/
theorem Cycle.short_old_anchor_iff [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ))) :
    tabX X n d w (d + Q) = tabX X n d w d ↔
      tabC Y n w (t : ℤ) = tabC Y n w ((t : ℤ) + Q) := by
  have eq := S.short_old_anchor_balance T wR wd E
  constructor
  · intro anchor
    rw [anchor, sub_self, mul_zero, add_zero] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left T.lead)
  · intro step
    rw [step, sub_self, mul_zero, zero_add] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left S.pivot)

/-- The actual anchor-setting gauge is nontrivial exactly when that physical pre-change
`Q`-test fails. -/
theorem Cycle.short_gauge_nonzero_iff_old_test [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (θ : K) (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (anchor : tabX (substXY (shift θ w) X) n d w (d + Q) =
      tabX (substXY (shift θ w) X) n d w d) :
    θ ≠ 0 ↔ tabC Y n w (t : ℤ) ≠ tabC Y n w ((t : ℤ) + Q) := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have w0 : 0 < w := by omega
  have wp : w < p := by omega
  have gauge := short_anchor_gauge_iff S T θ w0 wp anchor
  have old := S.short_old_anchor_iff T wR wd E
  constructor
  · intro θ0 step
    exact θ0 (gauge.2 (old.2 step))
  · intro step θzero
    exact step (old.1 (gauge.1 θzero))

/-- An independently established pre-change `p`-period also pays the old anchor, because
the first older site `Q` is a multiple of `p`. The period is an input, not transferred
backwards from the post-change table. -/
theorem Cycle.short_old_anchor_of_current_period [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (current : CPeriod Y n e d p w) :
    tabX X n d w (d + Q) = tabX X n d w d := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have Qbig := T.big
  have tdL := S.lag_add_le (E.ih 0 (by omega))
  have noSim : ¬p ∣ d + w := fun h => by
    have le := Nat.le_of_dvd (by omega : 0 < d + w) h
    omega
  obtain ⟨k, hQ⟩ := T.p_Q
  have room : t + k * p + w ≤ n + e := by
    have eqQ : k * p = Q := by rw [hQ, Nat.mul_comm]
    omega
  have loop : ∀ m, m ≤ k →
      tabC Y n w ((t : ℤ) + (m : ℤ) * p) = tabC Y n w t := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro mk
      have hp : (m + 1) * p ≤ k * p := Nat.mul_le_mul_right p mk
      rw [Nat.add_mul, one_mul] at hp
      have need : (t : ℤ) + (m : ℤ) * p + p + w ≤ (n : ℤ) + e := by
        have hn : t + m * p + p + w ≤ n + e := by omega
        exact_mod_cast hn
      have mp0 : (0 : ℤ) ≤ (m : ℤ) * p := by positivity
      have h := current ((t : ℤ) + (m : ℤ) * p) (by omega) need (fun c => noSim c.1)
      have prev := ih (by omega)
      simpa [Nat.cast_succ, add_mul, add_assoc] using h.trans prev
  apply (S.short_old_anchor_iff T wR wd E).2
  have h := loop k le_rfl
  rw [hQ, Nat.cast_mul]
  simpa [mul_comm] using h.symm

/-- If the physical support at the current short cost is already established, that entire
cost is zero: the two required grid indices differ by the nonzero residue `w`. -/
theorem short_current_band_zero {Y : ℕ → ℕ → K}
    (band : BandAt Y n d t w) (wt : w ≤ t) (w0 : 0 < w) (wd : w < d) :
    ∀ x : ℤ, tabC Y n w x = 0 := by
  intro x
  by_contra nz
  have both := band.1 wt x nz
  have dw : (d : ℤ) ∣ w := by
    have h := both.2.sub both.1
    convert h using 1
    omega
  have le := Int.le_of_dvd (by omega : (0 : ℤ) < w) dw
  omega

/-- One sufficient pre-change route to the short anchor. Its current-cost band hypothesis
is precisely the support not supplied by the preceding-cost part of `Stage`. -/
theorem Cycle.short_old_anchor_of_current_band [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (wR : d - δ < w) (wd : w < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (band : BandAt Y n d t w) :
    tabX X n d w (d + Q) = tabX X n d w d := by
  have Ht := S.Ht
  have R := S.R_gt
  have zero := short_current_band_zero band (by omega) (by omega) wd
  exact (S.short_old_anchor_iff T wR wd E).2 (by rw [zero, zero])

/-- On the actual induction table just before cost `w`, the fitted test still holds.
The contract supplies the earlier costs, not `BandAt` at the current cost. -/
theorem Stage.short_old_anchor_test [CharZero K] {X' Y' : ℕ → ℕ → K} {N : ℕ}
    (G : Stage X Y X' Y' n e d δ d t p L Q N f F w)
    (NT : N ≤ t + e) (wR : d - δ < w) (wN : w ≤ N) (wd : w < d) :
    tabX X' n d w (d + Q) = tabX X' n d w d ↔
      tabC Y' n w (t : ℤ) = tabC Y' n w ((t : ℤ) + Q) := by
  have E := G.earlier le_rfl NT (by omega) wN
  exact G.cycle.short_old_anchor_iff G.sites wR wd E

/-- Conditional physical incompatibility: if the fitted old anchor really has a defect and the
actual anchor-setting gauge is used, then the compensated first test remains zero but the
ordinary first test and its `BandAt` conclusion fail under the singleton-pivot gates.
No existence of these simultaneous physical inputs is asserted. -/
theorem Cycle.short_defect_forces_uncompensated_failure [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (θ : K) {i : ℕ} (idef : i = d - e - 1) (row : i + s = t + w)
    (wR : d - δ < w) (shortWindow : w + (d - δ) < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (defect : tabX X n d w (d + Q) ≠ tabX X n d w d)
    (anchor : tabX (substXY (shift θ w) X) n d w (d + Q) =
      tabX (substXY (shift θ w) X) n d w d)
    (ih : ∀ v < s, BandAt Y n d t v) (pre : PostRowsUpTo Y n e d t s)
    (only : lagCandidates n d t w i = {n - t})
    (weight : (n - i - (n - t)) / w ≤ n - t) :
    (tabC Y n w (t : ℤ) ≠ tabC Y n w ((t : ℤ) + Q)) ∧
    (tabC (substXY (shift θ w) Y) n s i + lagImpulse Y θ n d t w i = 0) ∧
    tabC (substXY (shift θ w) Y) n s i ≠ 0 ∧
    ¬BandAt (substXY (shift θ w) Y) n d t s := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have width := S.band.width
  obtain ⟨i0, id, ilow, large, small, sn⟩ :=
    first_read_geometry width rfl (by omega) wR shortWindow idef row
  have dw : w < d := by omega
  have w0 : 0 < w := by omega
  have wp : w < p := by omega
  have θ0 : θ ≠ 0 := fun h =>
    defect ((short_anchor_gauge_iff S T θ w0 wp anchor).1 h)
  have sep := S.first_read_tabC_separation θ θ0 idef row wR shortWindow ih pre only weight
  refine ⟨fun step => defect ((S.short_old_anchor_iff T wR dw E).2 step), sep.1, sep.2, ?_⟩
  intro band
  have grid := ((band.1 (by omega)) i sep.2).1
  have di : d ∣ i := Int.natCast_dvd_natCast.1 grid
  have le := Nat.le_of_dvd i0 di
  omega

/-- Even if all lower post-change bands were separately established, the ordinary post-row
contract cannot hold at this first read under the conditional obstruction. -/
theorem Cycle.short_defect_excludes_postRows [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (T : Sites X n d p Q)
    (θ : K) {i : ℕ} (idef : i = d - e - 1) (row : i + s = t + w)
    (wR : d - δ < w) (shortWindow : w + (d - δ) < d)
    (E : Earlier X Y n e d δ d t p w (w - (d - δ)))
    (defect : tabX X n d w (d + Q) ≠ tabX X n d w d)
    (anchor : tabX (substXY (shift θ w) X) n d w (d + Q) =
      tabX (substXY (shift θ w) X) n d w d)
    (ih : ∀ v < s, BandAt Y n d t v) (pre : PostRowsUpTo Y n e d t s)
    (only : lagCandidates n d t w i = {n - t})
    (weight : (n - i - (n - t)) / w ≤ n - t)
    (ihNew : ∀ v < s, BandAt (substXY (shift θ w) Y) n d t v) :
    ¬PostRowsUpTo (substXY (shift θ w) Y) n e d t s := by
  have failure := S.short_defect_forces_uncompensated_failure T θ idef row wR shortWindow E
    defect anchor ih pre only weight
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have width := S.band.width
  obtain ⟨i0, id, ilow, large, small, sn⟩ :=
    first_read_geometry width rfl (by omega) wR shortWindow idef row
  have offi : ¬(d : ℤ) ∣ (i : ℤ) := fun h => by
    have le := Nat.le_of_dvd i0 (Int.natCast_dvd_natCast.1 h)
    omega
  have offis : ¬(d : ℤ) ∣ (i : ℤ) + s := fun h => by
    have h' : (d : ℤ) ∣ (w : ℤ) := by
      have dt' := Int.natCast_dvd_natCast.2 dt
      have h'' := h.sub dt'
      convert h'' using 1
      omega
    have le := Int.le_of_dvd (by omega : (0 : ℤ) < w) h'
    omega
  intro post
  exact failure.2.2.1 (post s le_rfl ihNew i offi offis (by omega))

end SkewExistenceAyb.TermWindows
