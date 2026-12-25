/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapProjectedFinish

/-! # The skipped lag cost in the projected overlap

In `eq:projected-private`, the earlier charge at `t` can be paid at the two leading
probes separately. This uses actual private steps at the small partner grade, not a
period of `C^t` or a value inserted at an omitted simultaneous site.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal

variable {K : Type*} [Field K] {X Y : ℕ → ℕ → K}
  {n e H δ d t p L : ℕ} {f : ZMod d → K} {F : ZMod L → K}

/-- Every older term is genuinely absent at a site off the old carrier class, or at the
literal site `H` where the older column has its zero exponent. -/
private theorem Cycle.older_zero_at_probe (S : Cycle X Y n e H δ d t p L f F)
    {a : ℤ} (an : a ≤ n) (off : ¬(p : ℤ) ∣ a - H ∨ a = H) {y : ℕ} (yR : y < H - δ) :
    tabX X n H y a = 0 := by
  rcases Nat.eq_zero_or_pos y with rfl | y0
  · rcases off with off | rfl
    · exact S.col_zero an off
    unfold tabX zent
    split_ifs
    · rw [show ((H : ℤ) + (0 : ℕ) - H).toNat = 0 by omega]
      exact S.X_zero _
    · rfl
  · exact S.older_zero y0 yR a

/-- The actual individual private shift of `eq:projected-private` at a gridded leading
probe off the old carrier class. The full current small grade is already settled. -/
private theorem Cycle.small_private_shift [CharZero K]
    (S : Cycle X Y n e H δ d t p L f F)
    (through : ∀ u ≤ t, BandAt Y n d t u)
    (pulse : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    {w : ℕ} (w0 : 0 < w) (we : w ≤ e) {a j : ℤ}
    (ad : (d : ℤ) ∣ a) (aδ : (δ : ℤ) < a) (an : a ≤ n)
    (off : ¬(p : ℤ) ∣ a - H) (active : tabC Y n 0 a ≠ 0)
    (j0 : 0 ≤ j) (fit : j + a + w ≤ (n : ℤ) + δ)
    (ja : (j : ZMod d) ≠ 0) (jb : (j : ZMod d) ≠ δ - w) :
    tabX X n δ w (j + a) = tabX X n δ w j := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have B := S.band
  have zero : ∀ u, 0 < u → u ≤ w → ∀ i : ℤ, tabC Y n u i = 0 :=
    fun u u0 uw => short_current_band_zero (through u (by omega)) (by omega) u0 (by omega)
  have lower := B.lower_of_bandAt (s := w) (fun u hu => through u (by omega))
  have eq := B.gridded_eq (fun _ => pulse) lower (fun i _ _ => zero w w0 le_rfl i)
    ad (by omega) an j0 (by omega) (by omega) (by omega) ja jb
  have old : ∀ y ∈ range (H - δ), tabX X n H y a = 0 :=
    fun y hy => S.older_zero_at_probe an (Or.inl off) (mem_range.mp hy)
  unfold Band.residual at eq
  rw [zero w w0 le_rfl, zero_mul, zero_add, sum_eq_zero (s := range (H - δ)), add_zero] at eq
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr w0), Nat.sub_zero] at eq
    · have reflect := B.Z_skew w ((n : ℤ) + δ - w - a - j)
      rw [show (n : ℤ) + δ - w - (n + δ - w - a - j) = j + a by ring] at reflect
      rw [reflect, ← sub_eq_add_neg] at eq
      exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left active)).symm
    · intro u hu une
      rw [zero u (by omega) (by have := mem_range.mp hu; omega), zero_mul]
  · intro y hy
    rw [old y hy, zero_mul]

/-- The fitted factors multiplying `C^t_t` and `C^t_{t+p}` are separately zero in the
comparison of the two actual above-lag probes. The common landing at grade `w` is
reflected to `j+2t+p`; no equality of the two lag coefficients is used. -/
theorem Cycle.skipped_lag_factors_zero_signed [CharZero K]
    (S : Cycle X Y n e H δ d t p L f F) (dp : d ∣ p)
    (through : ∀ u ≤ t, BandAt Y n d t u)
    (pulse : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    {w : ℕ} (w0 : 0 < w) (we : w ≤ e) {j : ℤ} (j0 : 0 ≤ j)
    (fit : j + 2 * t + p + w ≤ (n : ℤ) + δ)
    (ja : (j : ZMod d) ≠ 0) (jb : (j : ZMod d) ≠ δ - w) :
    let k := (n : ℤ) + δ - w - 2 * t - p - j
    (tabX X n δ w j + tabX X n δ w k = 0) ∧
      (tabX X n δ w (j + p) + tabX X n δ w k = 0) := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have dt' := Int.natCast_dvd_natCast.2 dt
  have dp' := Int.natCast_dvd_natCast.2 dp
  have ct : (t : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff t d).2 dt
  have cp : (p : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff p d).2 dp
  have off : ¬(p : ℤ) ∣ (t : ℤ) - H := fun c => by
    have := Int.le_of_dvd (show (0 : ℤ) < t - H by omega) c
    omega
  have offp : ¬(p : ℤ) ∣ (t : ℤ) + p - H := fun c => off <| by
    convert c.sub (dvd_refl (p : ℤ)) using 1
    ring
  have leadp : tabC Y n 0 ((t : ℤ) + p) ≠ 0 := by
    rw [S.C_period t (by omega) (by omega)]
    exact S.pivot
  have step : ∀ x : ℤ, 0 ≤ x → x + t + w ≤ (n : ℤ) + δ →
      (x : ZMod d) ≠ 0 → (x : ZMod d) ≠ δ - w →
      tabX X n δ w (x + t) = tabX X n δ w x :=
    fun x => S.small_private_shift through pulse w0 we (j := x) dt'
      (by omega) (by omega) off S.pivot
  have jt : ((j + t : ℤ) : ZMod d) = j := by rw [Int.cast_add, Int.cast_natCast, ct, add_zero]
  have jp : ((j + p : ℤ) : ZMod d) = j := by rw [Int.cast_add, Int.cast_natCast, cp, add_zero]
  have jpt : ((j + p + t : ℤ) : ZMod d) = j := by
    rw [Int.cast_add, Int.cast_natCast, ct, add_zero, jp]
  have first := S.small_private_shift through pulse w0 we (ad := dt'.add dp')
    (aδ := by omega) (an := by omega) offp leadp (j := j + t) (by omega) (by omega)
    (by rwa [jt]) (by rwa [jt])
  have second := step (j + p + t) (by omega) (by omega) (by rwa [jpt]) (by rwa [jpt])
  rw [step j j0 (by omega) ja jb] at first
  rw [step (j + p) (by omega) (by omega) (by rwa [jp]) (by rwa [jp])] at second
  dsimp
  rw [S.band.Z_skew w ((n : ℤ) + δ - w - 2 * t - p - j)]
  have r₁ : (n : ℤ) + δ - w - (n + δ - w - 2 * t - p - j) = j + t + (t + p) := by ring
  have r₂ : j + t + ((t : ℤ) + p) = j + p + t + t := by ring
  exact ⟨by rw [r₁, first, add_neg_cancel], by rw [r₁, r₂, second, add_neg_cancel]⟩

/-- If a previous above-lag grade has only its admitted pair, its term on a nonnegative
fitted triple vanishes by true padding, not by any convention on a simultaneous class. -/
theorem earlier_cap_product_zero
    {s u : ℕ} (ts : t < u) (us : u < s) (cap : BandAt Y n d t u)
    {i j k : ℤ} (i0 : 0 ≤ i) (j0 : 0 ≤ j) (k0 : 0 ≤ k)
    (fit : i + j + k = (n : ℤ) + δ - s) :
    tabC Y n u i * (tabX X n δ (s - u) j + tabX X n δ (s - u) k) = 0 := by
  by_cases nz : tabC Y n u i ≠ 0
  · obtain hi | hi := cap.2 ts i nz
    · have jneg : j + ((s - u : ℕ) : ℤ) - δ < 0 := by omega
      have kneg : k + ((s - u : ℕ) : ℤ) - δ < 0 := by omega
      unfold tabX
      rw [zent_neg_right _ jneg, zent_neg_right _ kneg, add_zero, mul_zero]
    · omega
  · rw [not_ne_iff.mp nz, zero_mul]

section Stage

variable {X₀ Y₀ : ℕ → ℕ → K} {Q N s : ℕ}

/-- Foreign grades below the lag are wholly zero. -/
private theorem band_foreign_zero {u : ℕ} (band : BandAt Y n d t u) (ut : u ≤ t)
    (off : ¬d ∣ u) (i : ℤ) : tabC Y n u i = 0 := by
  by_contra nz
  have h := band.1 ut i nz
  exact off (Int.natCast_dvd_natCast.1 (by simpa using h.2.sub h.1))

/-- At either leading probe, the final `Stage` supplies the actual step of any retained
`C` grade other than the skipped cost `t`. -/
private theorem Stage.leading_probe_step [CharZero K]
    (G : Stage X₀ Y₀ X Y n e H δ d t p L Q N f F (N + 1))
    (st : t < s) (se : s ≤ t + e) (sN : s ≤ N)
    (ih : ∀ u < s, BandAt Y n d t u)
    {u : ℕ} (us : u ≤ s) (ut : u ≠ t) : tabC Y n u ((t : ℤ) + p) = tabC Y n u t := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := G.cycle.sizes
  rcases Nat.eq_zero_or_pos u with rfl | u0
  · exact G.cycle.C_period t (by omega) (by omega)
  rcases le_or_gt u e with ue | eu
  · have zero := short_current_band_zero (ih u (by omega)) (by omega) u0 (by omega)
    rw [zero, zero]
  apply G.Cper u (by omega) eu (by omega) ut t (by omega) (by omega)
  rintro ⟨_, div⟩
  have := Int.le_of_dvd (show (0 : ℤ) < t - H by omega) div
  omega

/-- Comparing the two actual leading probes gives the fitted `p`-step for the private
list at each foreign charge through the current cost. The `t` summands are annihilated
separately by their true short partner steps. -/
theorem Stage.projected_private_step_signed [CharZero K]
    (G : Stage X₀ Y₀ X Y n e H δ d t p L Q N f F (N + 1))
    (st : t < s) (se : s ≤ t + e) (sN : s ≤ N) (dp : d ∣ p)
    (pulse : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (post : PostRows Y n e d t) (ih : ∀ u < s, BandAt Y n d t u) :
    ∀ r ≤ s, ¬d ∣ r → ∀ j : ℤ, 0 ≤ j → j + p + r ≤ (n : ℤ) + δ →
      (j : ZMod d) ≠ 0 → (j : ZMod d) ≠ δ - r →
      tabX X n δ r (j + p) = tabX X n δ r j := by
  let S := G.cycle
  let B := S.band
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨a, _, ta, at', _⟩ := S.exists_moved (a := (1 : ZMod L)) one_ne_zero
  have dp' := Int.natCast_dvd_natCast.2 dp
  have dt' := Int.natCast_dvd_natCast.2 dt
  have cp := (ZMod.natCast_eq_zero_iff p d).2 dp
  have cn := (ZMod.natCast_eq_zero_iff n d).2 B.d_n
  have off : ¬(p : ℤ) ∣ (t : ℤ) - H := fun h => by
    have := Int.le_of_dvd (show (0 : ℤ) < t - H by omega) h
    omega
  have offp : ¬(p : ℤ) ∣ (t : ℤ) + p - H := fun h => off <| by
    convert h.sub (dvd_refl (p : ℤ)) using 1
    ring
  have old (a : ℤ) (an : a ≤ n) (offa : ¬(p : ℤ) ∣ a - H) (j k : ℤ) (r : ℕ) :
      (∑ y ∈ range (H - δ), tabX X n H y a *
        (tabC Y n (H - δ + r - y) j + tabC Y n (H - δ + r - y) k)) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    rw [S.older_zero_at_probe an (Or.inl offa) (mem_range.mp hy), zero_mul]
  intro r
  induction r using Nat.strong_induction_on with
  | _ r earlier =>
    intro rs offr
    have r0 : 0 < r := Nat.pos_of_ne_zero fun h => offr (h ▸ dvd_zero d)
    have rt : r ≠ t := fun h => offr (h ▸ dt)
    have low : ∀ u < r, BandAt Y n d t u := fun u hu => ih u (by omega)
    have lower := B.lower_of_bandAt low
    have reg := B.regular lower (post r (by omega) low)
    have direct : ∀ j : ℤ, 0 ≤ j → j + p + t + r ≤ (n : ℤ) + δ →
        (j : ZMod d) ≠ 0 → (j : ZMod d) ≠ δ - r →
        tabX X n δ r (j + p) = tabX X n δ r j := by
      intro j j0 jf ja jb
      have cjp : ((j + p : ℤ) : ZMod d) = j := by
        rw [Int.cast_add, Int.cast_natCast, cp, add_zero]
      let k := (n : ℤ) + δ - r - t - (j + p)
      have k₀ : 0 ≤ k := by dsimp [k]; omega
      have fit₁ : (n : ℤ) + δ - r - ((t : ℤ) + p) - j = k := by dsimp [k]; ring
      have E1 := B.gridded_eq (i := (t : ℤ) + p) (j := j) (fun _ => pulse) lower reg
        (dt'.add dp') (by omega) (by omega) j0 (by omega) (by omega) (by omega) ja jb
      have E2 := B.gridded_eq (i := (t : ℤ)) (j := j + p) (fun _ => pulse) lower reg
        dt' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rwa [cjp]) (by rwa [cjp])
      unfold Band.residual at E1 E2
      rw [fit₁, old _ (by omega) offp, add_zero, G.leading_probe_step st se sN ih rs rt] at E1
      change _ + ((∑ u ∈ range r, tabC Y n u t *
        (tabX X n δ (r - u) (j + p) + tabX X n δ (r - u) k))
        + (∑ y ∈ range (H - δ), tabX X n H y t *
          (tabC Y n (H - δ + r - y) (j + p) + tabC Y n (H - δ + r - y) k))) = 0 at E2
      rw [old _ (by omega) off, add_zero, cjp] at E2
      have split (g : ℕ → K) : ∑ u ∈ range r, g u = g 0 + ∑ u ∈ Ico 1 r, g u := by
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot r0]
      rw [split] at E1 E2
      have rest : (∑ u ∈ Ico 1 r, tabC Y n u ((t : ℤ) + p) *
            (tabX X n δ (r - u) j + tabX X n δ (r - u) k)) =
          ∑ u ∈ Ico 1 r, tabC Y n u t *
            (tabX X n δ (r - u) (j + p) + tabX X n δ (r - u) k) := by
        refine sum_congr rfl fun u hu => ?_
        obtain ⟨u₁, ur⟩ := mem_Ico.mp hu
        rcases lt_trichotomy u t with ut | eq | tu
        · by_cases du : d ∣ u
          · have cv : ((r - u : ℕ) : ZMod d) = r := by
              rw [Nat.cast_sub ur.le, (ZMod.natCast_eq_zero_iff u d).2 du, sub_zero]
            have vOff : ¬d ∣ r - u := fun h => offr <| by
              simpa only [Nat.sub_add_cancel ur.le] using dvd_add h du
            have h := earlier (r - u) (by omega) (by omega) vOff j j0 (by omega) ja
              (by rwa [cv])
            rw [G.leading_probe_step st se sN ih (show u ≤ s by omega) ut.ne, h]
          · rw [band_foreign_zero (ih u (by omega)) ut.le du,
              band_foreign_zero (ih u (by omega)) ut.le du, zero_mul, zero_mul]
        · subst u
          have cv : ((r - t : ℕ) : ZMod d) = r := by
            rw [Nat.cast_sub ur.le, (ZMod.natCast_eq_zero_iff t d).2 dt, sub_zero]
          have both := S.skipped_lag_factors_zero_signed dp (fun v vt => ih v (by omega)) pulse
            (w := r - t) (by omega) (by omega) j0 (by omega) ja (by rwa [cv])
          have place : (n : ℤ) + δ - (r - t : ℕ) - 2 * t - p - j = k := by
            dsimp [k]
            omega
          dsimp at both
          rw [place] at both
          rw [both.1, both.2, mul_zero, mul_zero]
        · have z₁ := earlier_cap_product_zero (X := X) (δ := δ) tu ur (ih u (by omega))
            (i := (t : ℤ) + p) (j := j) (k := k) (by omega) j0 k₀ (by dsimp [k]; omega)
          have z₂ := earlier_cap_product_zero (X := X) (δ := δ) tu ur (ih u (by omega))
            (i := (t : ℤ)) (j := j + p) (k := k) (by omega) (by omega) k₀ (by dsimp [k]; omega)
          rw [z₁, z₂]
      simp only [Nat.sub_zero, S.C_period t (by omega) (by omega)] at E1
      simp only [Nat.sub_zero] at E2
      refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left S.pivot)
      linear_combination E2 - E1 + rest
    intro j j0 jf ja jb
    by_cases hj : j + p + t + r ≤ (n : ℤ) + δ
    · exact direct j j0 hj ja jb
    let j' : ℤ := (n : ℤ) + δ - r - p - j
    have cj' : (j' : ZMod d) = δ - r - j := by
      dsimp [j']
      push_cast
      rw [cn, cp]
      ring
    have back := direct j' (by dsimp [j']; omega) (by dsimp [j']; omega) (fun h => jb (by
      rw [cj', sub_eq_zero] at h
      exact h.symm)) (fun h => ja (by
      rw [cj'] at h
      linear_combination -h))
    rw [B.Z_skew r (j + p), B.Z_skew r j,
      show (n : ℤ) + δ - r - (j + p) = j' by dsimp [j']; ring,
      show (n : ℤ) + δ - r - j = j' + p by dsimp [j']; ring, back]

/-- Translation of a finite mean uses only the fitting steps at its two ends. -/
private theorem sum_range_translate (h : ℕ → K) (M m : ℕ)
    (step : ∀ k < m, h (M + k) = h k) :
    (∑ k ∈ range M, h (k + m)) = ∑ k ∈ range M, h k := by
  have a := sum_range_add h M m
  have b := sum_range_add h m M
  have c : (∑ k ∈ range m, h (M + k)) = ∑ k ∈ range m, h k :=
    sum_congr rfl fun k hk => step k (mem_range.mp hk)
  rw [c] at a
  rw [Nat.add_comm m M, a] at b
  rw [add_comm (∑ k ∈ range M, h k)] at b
  simpa only [Nat.add_comm m] using (add_left_cancel b).symm

/-- At a small gridded start in the actual list, sum all fitted moving probes.
The literal zero is included by its own fitted comparison, not filled by periodicity. -/
private theorem Stage.projected_small_gridded_zero [CharZero K]
    (G : Stage X₀ Y₀ X Y n e H δ d t p L Q N f F (N + 1))
    (st : t < s) (se : s ≤ t + e) (sN : s ≤ N) (dp : d ∣ p)
    (pulse : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (post : PostRows Y n e d t) (ih : ∀ u < s, BandAt Y n d t u)
    (off : ¬d ∣ s) {i : ℤ} (di : (d : ℤ) ∣ i) (i0 : 0 ≤ i) (ip : i < p) :
    tabC Y n s i = 0 := by
  let S := G.cycle
  let B := S.band
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have : NeZero d := ⟨by omega⟩
  have older (iN : i ≤ n) : ∀ y < H - δ, tabX X n H y i = 0 := by
    intro y hy
    apply S.older_zero_at_probe iN _ hy
    by_cases h : i = H
    · exact Or.inr h
    · exact Or.inl fun div => h (by
        have eq := Int.eq_zero_of_abs_lt_dvd div (abs_lt.mpr ⟨by omega, by omega⟩)
        omega)
  obtain ⟨c, ca, cb, moving⟩ := B.probe off
  let M := p / d
  have Md : M * d = p := Nat.div_mul_cancel dp
  have MdZ : (M : ℤ) * d = p := by exact_mod_cast Md
  have M0 : 0 < M := Nat.div_pos (Nat.le_of_dvd (by omega) dp) (by omega)
  let g : ℕ → ℤ := fun k => (c.val : ℤ) + k * d
  have cg (k : ℕ) : (g k : ZMod d) = c := by
    dsimp [g]
    push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
  have g0 (k : ℕ) : 0 ≤ g k := by dsimp [g]; positivity
  have gp (k : ℕ) (hk : k < M) : g k < p := by
    have h := Nat.mul_le_mul_right d (show k + 1 ≤ M by omega)
    rw [Md, add_mul, one_mul] at h
    have := ZMod.val_lt c
    dsimp [g]
    exact_mod_cast (show c.val + k * d < p by omega)
  have ginj : Set.InjOn g (range M) := fun a _ b _ h => by
    have e := add_left_cancel (show (c.val : ℤ) + a * d = c.val + b * d from h)
    exact_mod_cast mul_right_cancel₀ (by omega : (d : ℤ) ≠ 0) e
  have lower := B.lower_of_bandAt ih
  have reg := B.regular lower (post s se ih)
  refine B.gridded_of_mean (fun _ => pulse) lower reg di i0 (by omega) ((range M).image g)
    (fun j hj => ?_) ?_ ?_
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    have h := gp k (mem_range.mp hk)
    have z := g0 k
    exact ⟨z, by omega, by omega, by omega, by rwa [cg], by rwa [cg]⟩
  swap
  · rw [sum_image ginj, sum_congr rfl fun k _ => by rw [cg], sum_const, card_range,
      nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr M0.ne') moving
  rw [sum_image ginj]
  unfold Band.residual
  have old (k : ℕ) : (∑ y ∈ range (H - δ), tabX X n H y i *
      (tabC Y n (H - δ + s - y) (g k) +
        tabC Y n (H - δ + s - y) (n + δ - s - i - g k))) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    rw [older (by omega) y (mem_range.mp hy), zero_mul]
  simp only [old, add_zero]
  rw [sum_comm]
  refine sum_eq_zero fun u hu => ?_
  rw [mem_range] at hu
  by_cases tu : t < u
  · refine sum_eq_zero fun k hk => ?_
    have h := gp k (mem_range.mp hk)
    have z := g0 k
    exact earlier_cap_product_zero tu hu (ih u hu) i0 z (by omega) (by ring)
  by_cases du : d ∣ u
  swap
  · rw [band_foreign_zero (ih u hu) (by omega) du]
    simp
  rw [← mul_sum]
  apply mul_eq_zero_of_right
  obtain ⟨a, ha⟩ := di.add (Int.natCast_dvd_natCast.2 du)
  have ha0 : 0 ≤ a := by
    by_contra! h
    have := mul_neg_of_pos_of_neg (by omega : (0 : ℤ) < d) h
    omega
  let m := a.toNat
  have hm : (m : ℤ) * d = i + u := by
    dsimp [m]
    rw [Int.toNat_of_nonneg ha0, mul_comm, ← ha]
  let r := s - u
  let h := fun k => tabX X n δ r (g k)
  have reflect (k : ℕ) : tabX X n δ r (n + δ - s - i - g k) = -h (k + m) := by
    rw [B.Z_skew r (n + δ - s - i - g k)]
    congr 2
    have gshift : g (k + m) = g k + (m : ℤ) * d := by dsimp [g]; ring
    rw [gshift, hm]
    dsimp [r]
    omega
  have step (k : ℕ) (hk : k < m) : h (M + k) = h k := by
    have gs : g (M + k) = g k + p := by dsimp [g]; rw [add_mul, MdZ]; ring
    have gk : g k < i + u := by
      have h₁ := Nat.mul_le_mul_right d (show k + 1 ≤ m by omega)
      have h₂ : (((k + 1) * d : ℕ) : ℤ) ≤ ((m * d : ℕ) : ℤ) := by exact_mod_cast h₁
      have cd := ZMod.val_lt c
      push_cast at h₂
      rw [hm, add_mul, one_mul] at h₂
      dsimp [g]
      omega
    have roff : ¬d ∣ r := fun h => off <| by
      simpa only [r, Nat.sub_add_cancel hu.le] using dvd_add h du
    have cr : (r : ZMod d) = s := by
      dsimp [r]
      rw [Nat.cast_sub hu.le, (ZMod.natCast_eq_zero_iff u d).2 du, sub_zero]
    change tabX X n δ r (g (M + k)) = tabX X n δ r (g k)
    rw [gs]
    exact G.projected_private_step_signed st se sN dp pulse post ih r (by dsimp [r]; omega)
      roff (g k) (g0 k) (by dsimp [r]; omega) (by rwa [cg]) (by rwa [cg, cr])
  rw [sum_add_distrib, sum_congr rfl (fun k _ => reflect k), sum_neg_distrib,
    sum_range_translate h M m step]
  exact add_neg_cancel _

/-- The current foreign grade has no surviving gridded position on this anchored table.
Only actual steps of its own cost are used in reducing to the small window. -/
theorem Stage.projected_gridded_zero_above_lag_signed [CharZero K]
    (G : Stage X₀ Y₀ X Y n e H δ d t p L Q N f F (N + 1))
    (st : t < s) (se : s ≤ t + e) (sN : s ≤ N) (dp : d ∣ p)
    (pulse : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (post : PostRows Y n e d t) (ih : ∀ u < s, BandAt Y n d t u)
    (off : ¬d ∣ s) (i : ℤ) (di : (d : ℤ) ∣ i) : tabC Y n s i = 0 := by
  let S := G.cycle
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have per := G.Cper s (by omega) (by omega) sN (by omega)
  have dH : d ∣ H := by
    have h := Nat.dvd_sub S.band.d_n (dp.trans S.p_m)
    rwa [show n - (n - H) = H by omega] at h
  by_cases neg : i < 0
  · have ilo : i ≤ -(d : ℤ) := by
      have := Int.le_of_dvd (show 0 < -i by omega) (dvd_neg.mpr di)
      omega
    unfold tabC zent
    split_ifs with h
    · rw [S.band.Y_skew, S.below _ (by omega), neg_zero]
    · rfl
  by_cases far : (n : ℤ) + e - s < i
  · unfold tabC zent
    split_ifs
    · exact S.below _ (by omega) _
    · rfl
  have red : ∀ k : ℕ, ∀ x : ℤ, 0 ≤ x → x + k * p ≤ (n : ℤ) + e - s →
      tabC Y n s (x + k * p) = tabC Y n s x := by
    intro k
    induction k with
    | zero => intro x _ _; simp
    | succ k earlier =>
      intro x x0 fit
      have ex : x + ((k + 1 : ℕ) : ℤ) * p = x + k * p + p := by push_cast; ring
      rw [ex] at fit ⊢
      have kn : 0 ≤ (k : ℤ) * p := by positivity
      rw [per _ (by omega) (by omega) (fun h => off ((Nat.dvd_add_right dH).mp
        (dp.trans h.1))), earlier x x0 (by omega)]
  let x : ℤ := i % p
  have x0 : 0 ≤ x := Int.emod_nonneg _ (by omega)
  have xp : x < p := Int.emod_lt_of_pos _ (by omega)
  have dx : (d : ℤ) ∣ x := by
    dsimp [x]
    rw [Int.emod_def]
    exact di.sub ((Int.natCast_dvd_natCast.2 dp).mul_right _)
  have eq : x + ((i / p).toNat : ℕ) * (p : ℤ) = i := by
    change i % (p : ℤ) + ((i / p).toNat : ℕ) * (p : ℤ) = i
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega)), Int.emod_add_ediv_mul]
  rw [← eq, red _ x x0 (by rw [eq]; omega)]
  exact G.projected_small_gridded_zero st se sN dp pulse post ih off dx x0 xp

/-- On the same reached table, full through-lag support and the actual short post tests
give the second line of `eq:projected-band`. No `C^t` period is required. -/
theorem Stage.projected_band_above_lag_signed [CharZero K]
    (G : Stage X₀ Y₀ X Y n e H δ d t p L Q N f F (N + 1))
    (range : t + e ≤ N) (dp : d ∣ p)
    (pulse : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (post : PostRows Y n e d t) (through : ∀ u ≤ t, BandAt Y n d t u) :
    ∀ s ≤ t + e, BandAt Y n d t s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s earlier =>
    intro se
    rcases le_or_gt s t with h | st
    · exact through s h
    have ih : ∀ u < s, BandAt Y n d t u := fun u hu => earlier u hu (by omega)
    have B := G.cycle.band
    exact bandAt_of_gridded B se (B.regular (B.lower_of_bandAt ih) (post s se ih))
      (fun off i di _ => G.projected_gridded_zero_above_lag_signed st se (by omega) dp pulse post
        ih off i di)

/-- At height `d`, the fitted factors at the skipped lag cost vanish separately. -/
theorem Cycle.skipped_lag_factors_zero [CharZero K]
    (S : Cycle X Y n e d δ d t p L f F) (dp : d ∣ p)
    (through : ∀ u ≤ t, BandAt Y n d t u)
    (pulse : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    {w : ℕ} (w0 : 0 < w) (we : w ≤ e) {j : ℤ} (j0 : 0 ≤ j)
    (fit : j + 2 * t + p + w ≤ (n : ℤ) + δ)
    (ja : (j : ZMod d) ≠ 0) (jb : (j : ZMod d) ≠ δ - w) :
    let k := (n : ℤ) + δ - w - 2 * t - p - j
    (tabX X n δ w j + tabX X n δ w k = 0) ∧
      (tabX X n δ w (j + p) + tabX X n δ w k = 0) :=
  S.skipped_lag_factors_zero_signed dp through pulse w0 we j0 fit ja jb

/-- Fitted private steps at overlap height `d`. -/
theorem Stage.projected_private_step [CharZero K]
    (G : Stage X₀ Y₀ X Y n e d δ d t p L Q N f F (N + 1))
    (st : t < s) (se : s ≤ t + e) (sN : s ≤ N) (dp : d ∣ p)
    (pulse : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (post : PostRows Y n e d t) (ih : ∀ u < s, BandAt Y n d t u) :
    ∀ r ≤ s, ¬d ∣ r → ∀ j : ℤ, 0 ≤ j → j + p + r ≤ (n : ℤ) + δ →
      (j : ZMod d) ≠ 0 → (j : ZMod d) ≠ δ - r →
      tabX X n δ r (j + p) = tabX X n δ r j :=
  G.projected_private_step_signed st se sN dp pulse post ih

/-- Gridded zeros above the lag at overlap height `d`. -/
theorem Stage.projected_gridded_zero_above_lag [CharZero K]
    (G : Stage X₀ Y₀ X Y n e d δ d t p L Q N f F (N + 1))
    (st : t < s) (se : s ≤ t + e) (sN : s ≤ N) (dp : d ∣ p)
    (pulse : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (post : PostRows Y n e d t) (ih : ∀ u < s, BandAt Y n d t u)
    (off : ¬d ∣ s) (i : ℤ) (di : (d : ℤ) ∣ i) : tabC Y n s i = 0 :=
  G.projected_gridded_zero_above_lag_signed st se sN dp pulse post ih off i di

/-- The continuation through the overrun at overlap height `d`. -/
theorem Stage.projected_band_above_lag [CharZero K]
    (G : Stage X₀ Y₀ X Y n e d δ d t p L Q N f F (N + 1))
    (range : t + e ≤ N) (dp : d ∣ p)
    (pulse : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (post : PostRows Y n e d t) (through : ∀ u ≤ t, BandAt Y n d t u) :
    ∀ s ≤ t + e, BandAt Y n d t s :=
  G.projected_band_above_lag_signed range dp pulse post through

end Stage

open SkewGluing PowerSeries

/-- `eq:projected-band` at `H<t` on the reached physical word table, with the
actual above-lag range and its two allowed positions. -/
theorem Cycle.projected_band_through_overrun_words_signed
    {A B : Diagram} (h : Coequal A B (n + e)) {φ : PowerSeries HField}
    {X : ℕ → ℕ → HField} {f : ZMod d → HField} {F : ZMod L → HField} {Q : ℕ}
    (S : Cycle X (substXY φ (ent h.turn.xM)) n e H δ d t p L f F)
    (T : Sites X n H p Q) (dp : d ∣ p)
    (gen : AddSubgroup.closure {v : ZMod ((n - H) / p) | ∃ a, a < (n - H) / p ∧
        X (n - H - a * p) (a * p) ≠ 0 ∧ (a : ZMod ((n - H) / p)) = v} = ⊤)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (band0 : BandAt (substXY φ (ent h.turn.xM)) n d t 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC (substXY φ (ent h.turn.xM)) n s i = 0)
    (lag_low : ∀ i < t, uA h.turn.left i = uA h.turn.right i)
    (lag_ne : uA h.turn.left t ≠ uA h.turn.right t)
    (constant : constantCoeff φ = 0) (linear : coeff 1 φ = 1) :
    ∃ X' Y' : ℕ → ℕ → HField,
      Stage X (substXY φ (ent h.turn.xM)) X' Y' n e H δ d t p L Q (t + e) f F (t + e + 1) ∧
        ∀ s ≤ t + e, BandAt Y' n d t s := by
  obtain ⟨X', Y', G, through⟩ := S.projected_band_through_lag_words_signed h T dp gen grid band0
    grades lag_low lag_ne constant linear
  have post := S.postRows_of_reached_physical_words_signed h G.reached band0 grades
    lag_low lag_ne constant linear
  have δH := S.band.δ_le
  have pulse : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X' n δ 0 k = 0 := by
    intro k k0 k1 dk
    have conv (M : ℕ → ℕ → HField) : tabX M n δ 0 k = tabX M n H (H - δ) k := by
      unfold tabX
      congr 1
      omega
    rw [conv, G.older _ le_rfl, ← conv, grid k k0 k1 dk]
  exact ⟨X', Y', G, G.projected_band_above_lag_signed le_rfl dp pulse post through⟩

/-- `eq:projected-band` on the reached word table at overlap height `d`. -/
theorem Cycle.projected_band_through_overrun_words
    {A B : Diagram} (h : Coequal A B (n + e)) {φ : PowerSeries HField}
    {X : ℕ → ℕ → HField} {f : ZMod d → HField} {F : ZMod L → HField} {Q : ℕ}
    (S : Cycle X (substXY φ (ent h.turn.xM)) n e d δ d t p L f F)
    (T : Sites X n d p Q) (dp : d ∣ p)
    (gen : AddSubgroup.closure {v : ZMod ((n - d) / p) | ∃ a, a < (n - d) / p ∧
        X (n - d - a * p) (a * p) ≠ 0 ∧ (a : ZMod ((n - d) / p)) = v} = ⊤)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (band0 : BandAt (substXY φ (ent h.turn.xM)) n d t 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC (substXY φ (ent h.turn.xM)) n s i = 0)
    (lag_low : ∀ i < t, uA h.turn.left i = uA h.turn.right i)
    (lag_ne : uA h.turn.left t ≠ uA h.turn.right t)
    (constant : constantCoeff φ = 0) (linear : coeff 1 φ = 1) :
    ∃ X' Y' : ℕ → ℕ → HField,
      Stage X (substXY φ (ent h.turn.xM)) X' Y' n e d δ d t p L Q (t + e) f F (t + e + 1) ∧
        ∀ s ≤ t + e, BandAt Y' n d t s :=
  S.projected_band_through_overrun_words_signed h T dp gen grid band0 grades lag_low lag_ne
    constant linear

end SkewExistenceAyb.TermWindows
