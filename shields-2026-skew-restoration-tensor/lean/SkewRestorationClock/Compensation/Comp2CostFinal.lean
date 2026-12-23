/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2CostFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2CostStep

/-!
# `CostStep` from the Fourier tensor

`lem:two-input`, case `b_* ≥ 2m - 2 + T` of `eq:private-square`: the reduced bracket equations at
cost `C` on the full square `j, l < m`, with the induction hypothesis at smaller costs, give the
real-space identity of `Comp2CostData` (the mean-zero entry change does not alter it), and
`real_invariance_lambda` shows that each retained nonzero `Λ(k, j)` of cost `C` preserves the level
it tests.

* `costStep_fourier`: the hypothesis `CostStep` of the cost induction, proved.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators PowerSeries SkewGluing

open Classical

variable {p : ℕ}

theorem jj_mk {g n : ℕ} [NeZero n] (hg : 0 < g) {j : ℕ} (hj : j < g * n) :
    jj g n ⟨j % g, Nat.mod_lt _ hg⟩ ((j / g : ℕ) : ZMod n) = j := by
  unfold jj
  have h1 : (j / g) < n := by rwa [Nat.div_lt_iff_lt_mul hg, mul_comm]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1]
  simp only
  rw [add_comm, Nat.div_add_mod]

theorem rm_support {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g n b : ℕ} [NeZero n]
    (c : Fin g) (a : ℤ) (x : ZMod n) (h : Rm P Q g n b c a x ≠ 0) :
    a ∈ Finset.Icc (-((g * n : ℕ) : ℤ)) (b : ℤ) := by
  have key : ∃ x' : ZMod n, R0 P Q g n b c a x' ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply h
    unfold Rm
    rw [hcon x]
    have : ∑ x', R0 P Q g n b c a x' = 0 := Finset.sum_eq_zero fun x' _ => hcon x'
    simp [this]
  obtain ⟨x', hx'⟩ := key
  obtain ⟨-, h1, h2, -⟩ := R0_ne hx'
  have := jj_lt c x'
  have h3 : (jj g n c x' : ℤ) < ((g * n : ℕ) : ℤ) := by exact_mod_cast this
  exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

theorem rm_mean {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g n b : ℕ} [NeZero n]
    (c : Fin g) (a : ℤ) : ∑ x : ZMod n, Rm P Q g n b c a x = 0 := by
  unfold Rm
  rw [Finset.sum_sub_distrib]
  have : ∑ x : ZMod n, (if x = -(sh g n c a) then ∑ x', R0 P Q g n b c a x' else 0) =
      ∑ x', R0 P Q g n b c a x' := by
    rw [Finset.sum_ite_eq']
    simp
  rw [this, sub_self]

/-- **`CostStep`**: the Fourier tensor step of `lem:two-input`, case `b_* ≥ 2m - 2 + T`. -/
theorem costStep_fourier (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {g m T b : ℕ} (hL : LeastJoint g m T P) : CostStep P Q g m T b := by
  obtain ⟨hm0, ⟨n, hn⟩, hJ, -⟩ := hL
  subst hn
  haveI : NeZero n := ⟨by rintro rfl; simp at hm0⟩
  have hg0 : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at hm0)
  have hgm : g ∣ g * n := dvd_mul_right _ _
  intro C hC hIH hrow k j v hgk hkb hjm hΛ hvT hcost i hi
  set c : Fin g := ⟨j % g, Nat.mod_lt _ hg0⟩ with hc
  set x : ZMod n := ((j / g : ℕ) : ZMod n) with hxdef
  have hjj : jj g n c x = j := jj_mk hg0 hjm
  set b' : Fin g := ⟨i % g, Nat.mod_lt _ hg0⟩ with hb'
  set y : ZMod n := ((i / g : ℕ) : ZMod n) with hydef
  set σ : ℤ := ((i % g : ℕ) : ℤ) + v with hσdef
  have hσ : ¬ (g : ℤ) ∣ σ := by
    intro h
    apply hi
    have h1 : ((i % g : ℕ) : ℤ) + (g : ℤ) * ((i / g : ℕ) : ℤ) = i := by
      exact_mod_cast Nat.mod_add_div i g
    have h2 : (g : ℤ) ∣ (g : ℤ) * ((i / g : ℕ) : ℤ) := dvd_mul_right _ _
    have := dvd_add h h2
    convert this using 1
    rw [hσdef]
    linarith
  have hmod_i : i ≡ (b' : ℕ) + g * y.val [MOD g * n] := by
    have hv : y.val = (i / g) % n := ZMod.val_natCast _ _
    have h1 : g * ((i / g) % n) ≡ g * (i / g) [MOD g * n] :=
      Nat.ModEq.mul_left' g (Nat.mod_modEq _ _)
    have h2 : (b' : ℕ) + g * (i / g) = i := by
      change i % g + g * (i / g) = i
      exact Nat.mod_add_div i g
    rw [hv]
    calc i = (b' : ℕ) + g * (i / g) := h2.symm
      _ ≡ (b' : ℕ) + g * ((i / g) % n) [MOD g * n] := (Nat.ModEq.add_left _ h1).symm
  have hgk' : (g : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.2 hgk
  have hk0 : (g : ℤ) ∣ ((c : ℕ) : ℤ) + ((k : ℤ) - jj g n c x) := by
    unfold jj
    have h2 : (g : ℤ) ∣ (g : ℤ) * (x.val : ℤ) := dvd_mul_right _ _
    have := dvd_sub hgk' h2
    convert this using 1; push_cast; ring
  have hme := shift_modEq c b' x y hk0 (by rw [hjj]; omega)
  have h5 : (((jj g n c x : ℤ) + ((k : ℤ) - jj g n c x)).toNat) = k := by omega
  rw [h5] at hme
  have hp_i : ∀ z : ℕ, ¬ (g : ℤ) ∣ (((b' : ℕ) + g * z : ℕ) : ℤ) + v :=
    priv_of_cong hσ b' v (by rw [hσdef]; simp [hb']) 
  by_cases hx : x = -(sh g n c ((k : ℤ) - jj g n c x))
  · -- the shift is a multiple of `m`
    have hxs : y + x + sh g n c ((k : ℤ) - jj g n c x) = y := by
      rw [add_assoc, add_eq_zero_iff_eq_neg.2 hx, add_zero]
    rw [hxs] at hme
    have hk00 : k ≡ 0 [MOD g * n] := by
      have := hme.symm
      have h6 : (b' : ℕ) + g * y.val + 0 ≡ (b' : ℕ) + g * y.val + k [MOD g * n] := by
        simpa using hme
      exact (Nat.ModEq.add_left_cancel' _ h6).symm
    have hii : i + k ≡ i [MOD g * n] := by
      have := Nat.ModEq.add_left i hk00
      simpa using this
    have hpi : ¬ (g : ℤ) ∣ ((i + k : ℕ) : ℤ) + v := by
      intro h
      apply hi
      have := dvd_sub h hgk'
      convert this using 1; push_cast; ring
    exact sLevel_mod_eq hgm hJ hvT hii hpi
  · have hRm : Rm P Q g n b c ((k : ℤ) - jj g n c x) x ≠ 0 := by
      unfold Rm
      rw [if_neg hx, sub_zero]
      unfold R0
      rw [if_pos ⟨hk0, by omega, by omega⟩, h5, hjj]
      exact hΛ
    have hVb : ∀ (b'' : Fin g) (e : ℤ) (y' : ZMod n), Vv P g n T σ b'' e y' ≠ 0 →
        e ∈ Finset.Icc (2 - ((g * n : ℕ) : ℤ)) (T : ℤ) ∧
          (g : ℤ) ∣ ((b'' : ℕ) : ℤ) + (e - σ) := by
      intro b'' e y' h
      unfold Vv at h
      by_cases hc : 2 - ((g * n : ℕ) : ℤ) ≤ e ∧ e ≤ T ∧ (g : ℤ) ∣ ((b'' : ℕ) : ℤ) + (e - σ)
      · exact ⟨Finset.mem_Icc.2 ⟨hc.1, hc.2.1⟩, hc.2.2⟩
      · rw [if_neg hc] at h; exact absurd rfl h
    have hinv := real_invariance_lambda (n := n) (g := g) σ C (-((g * n : ℕ) : ℤ)) (b : ℤ)
      (2 - ((g * n : ℕ) : ℤ)) (T : ℤ) (sh g n) (Rm P Q g n b) (Vv P g n T σ)
      (fun c a x h => rm_support c a x h) hVb (fun c a => rm_mean c a)
      (fun x y c b' E hE => hB_fourier hp hJ hσ hIH hrow x y c b' E hE)
    have h1 := hinv c ((k : ℤ) - jj g n c x) x b' v y (by omega) hRm
    have hpi : ¬ (g : ℤ) ∣ ((i + k : ℕ) : ℤ) + v := by
      intro h
      apply hi
      have := dvd_sub h hgk'
      convert this using 1; push_cast; ring
    by_cases hlow : 2 - ((g * n : ℕ) : ℤ) ≤ v
    · have hcong : (g : ℤ) ∣ ((b' : ℕ) : ℤ) + (v - σ) := by
        rw [hσdef]; simp [hb']
      unfold Vv at h1
      rw [if_pos ⟨hlow, hvT, hcong⟩, if_pos ⟨hlow, hvT, hcong⟩] at h1
      rw [← add_assoc] at h1
      have e1 : sLevel P v (i + k) = sLevel P v ((b' : ℕ) + g * (y + x + sh g n c ((k : ℤ) - jj g n c x)).val) :=
        sLevel_mod_eq hgm hJ hvT ((hmod_i.add_right k).trans hme.symm) hpi
      have e2 : sLevel P v i = sLevel P v ((b' : ℕ) + g * y.val) :=
        sLevel_mod_eq hgm hJ hvT hmod_i hi
      rw [e1, e2]
      exact h1
    · have hmpos : 0 < g * n := Nat.mul_pos hg0 (Nat.pos_of_ne_zero (NeZero.ne n))
      have hv1 : v ≤ 1 - ((g * n : ℕ) : ℤ) := by omega
      rw [priv_reach_zero hgm hmpos hJ hv1 hvT i hi,
        priv_reach_zero hgm hmpos hJ hv1 hvT (i + k) hpi]

end SkewRestorationClock.Compensation
