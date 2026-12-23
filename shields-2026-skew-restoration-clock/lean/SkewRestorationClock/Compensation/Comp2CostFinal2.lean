/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2CostStep2

/-!
# The cost conclusion from the real-space identity

`costConcl_of_hB`: the real-space identity of `Comp2CostData` through the cost `C`, for every class
`σ` off the `g`-grid, gives the conclusion of the cost step: every retained nonzero `Λ(k, j)` of cost
`C` preserves the level it tests (`real_invariance_lambda`).

* `CostStep2`, `costStep2_fourier`: case 2 of `eq:private-square`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators PowerSeries SkewGluing

open Classical

variable {p : ℕ}

theorem costConcl_of_hB (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {g n T b : ℕ} [NeZero n] (hg0 : 0 < g) (hJ : PrivJoint g (g * n) P (T : ℤ)) {C : ℤ}
    (hBall : ∀ σ : ℤ, ¬ (g : ℤ) ∣ σ → ∀ (x y : ZMod n) (c b' : Fin g) (E : ℤ), E ≤ C →
      ∑ a ∈ Finset.Icc (-((g * n : ℕ) : ℤ)) (b : ℤ),
        (Rm P Q g n b c a x * (Vv P g n T σ b' (E - a) y -
            Vv P g n T σ b' (E - a) (y + x + sh g n c a)) +
          Rm P Q g n b b' a y * (Vv P g n T σ c (E - a) x -
            Vv P g n T σ c (E - a) (x + y + sh g n b' a))) = 0) :
    CostConcl P Q g (g * n) T b C := by
  have hgm : g ∣ g * n := dvd_mul_right _ _
  intro k j v hgk hkb hjm hΛ hvT hcost i hi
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
      (fun x y c b' E hE => hBall σ hσ x y c b' E hE)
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


/-- **The tensor step, second case**: the reduced bracket equations are available on the rows
`i = C + j + l ≤ b`. -/
def CostStep2 (P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (g m T b : ℕ) : Prop :=
  ∀ C : ℤ, C ≤ T → CostIH P Q g m T b C →
    (∀ j l i : ℕ, j < m → l < m → (i : ℤ) = C + j + l → ¬ g ∣ i → i ≤ b →
      ReducedRow P Q g b T C j l i) → CostConcl P Q g m T b C

/-- **`CostStep2`** for `eq:private-square`, second case: `T > 0`, `f = e(T - 1) < m`, `T < f`,
`b ≥ 2m - 2`. -/
theorem costStep2_fourier (hp : 0 < p) {P Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {g m T b f : ℕ} (hT : 1 ≤ T) (hne : ∃ c, IsJoint g P (T : ℤ) c)
    (hm : m = eLev g P (T : ℤ)) (hf : f = eLev g P ((T : ℤ) - 1)) (hfm : f < m) (hTf : T < f)
    (hb : 2 * m - 2 ≤ b) : CostStep2 P Q g m T b := by
  have hne1 : ∃ c, IsJoint g P ((T : ℤ) - 1) c := by
    obtain ⟨c, hc⟩ := hne
    exact ⟨c, hc.1, hc.2.1, privJoint_mono (by omega) hc.2.2⟩
  have hLm : LeastJoint g m T P := hm ▸ leastJoint_of_eLev hne
  have hfdvd : f ∣ m := by
    rw [hf, hm]
    exact eLev_dvd_eLev (by omega) hne1 hne
  obtain ⟨hf0, hgf, hJf⟩ := hf ▸ eLev_mem hne1
  have hdvd : ∀ k, 0 < k → g ∣ k → PrivJoint g k P ((T : ℤ) - 1) → f ∣ k := fun k hk0 hgk hJk =>
    hf ▸ eLev_dvd hne1 ⟨hk0, hgk, hJk⟩
  obtain ⟨hm0, ⟨n, hn⟩, hJ, -⟩ := hLm
  subst hn
  haveI : NeZero n := ⟨by rintro rfl; simp at hm0⟩
  have hg0 : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at hm0)
  have h2f : 2 * f ≤ g * n := by
    obtain ⟨t, ht⟩ := hfdvd
    have : 2 ≤ t := by
      by_contra hcon
      push_neg at hcon
      interval_cases t <;> omega
    nlinarith
  intro C hC hIH hrow
  refine costConcl_of_hB hp hg0 hJ ?_
  intro σ hσ x y c b' E hE
  rw [sum_S1]
  rcases lt_or_eq_of_le hE with hlt | rfl
  · rw [S1_lt hp hJ hσ hIH c x b' y hlt, S1_lt hp hJ hσ hIH b' y c x hlt, add_zero]
  · by_cases hav : E + (jj g n c x : ℤ) + (jj g n b' y : ℤ) ≤ b
    · exact Bc_zero_avail hp hJ hσ hrow c b' x y hav
    · exact Bc_zero_missing hp hJ hJf hgf hfdvd hTf hdvd hσ hIH hC h2f hb hrow c b' x y
        (by omega)

end SkewRestorationClock.Compensation
