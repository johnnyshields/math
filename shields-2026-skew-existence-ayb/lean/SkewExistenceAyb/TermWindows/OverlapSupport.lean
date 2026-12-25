/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapEarlierInduction

/-!
# The band support inside the cost induction at `H < t`

The paragraph "The support induction" of `subsec:later-measure` at the costs `z ≤ N - R`,
`R = H - δ`.  These lie strictly below the lag, since `R > e`.  The regular positions vanish by the
post rows and the pulse (`Band.regular`).  At a cost off `d` the positions on `d` vanish through
`e` by hypothesis and above `e` by the two probes `t`, `t + p`: the current list has the full
period `p`, its simultaneous class being empty since `d ∣ H`, and no older coefficient meets either
probe.

* `Stage.support` : the band support at the current cost, from the post rows of the current table;
* `Cycle.stages_of_post` : the cost induction from the post rows in the reached tables;
* `Substituted.rows` : the rows `x < t + d`, `x ≠ t`, stay zero when `d ≤ R + 1`;
* `Cycle.stages_of_rows` : the cost induction from the rows of the input table, at `d ≤ R + 1`;
* `support_witness` : all premises, on the tables of `signed_witness`.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]

section

variable {X Y X' Y' : ℕ → ℕ → K} {n e H δ d t p L Q N R z : ℕ} {f : ZMod d → K}
  {F : ZMod L → K}

/-- The changes of variable of orders above `R` move no cost through `R`. -/
theorem Substituted.low_costs (G : Substituted R N X Y X' Y')
    (low : ∀ a b, a + b < n → Y a b = 0) :
    (∀ a b, a + b < n → Y' a b = 0) ∧ ∀ s ≤ R, ∀ i : ℤ, tabC Y' n s i = tabC Y n s i := by
  induction G with
  | refl => exact ⟨low, fun _ _ _ => rfl⟩
  | @step X₁ Y₁ θ w lo hi _ ih =>
    refine ⟨fun a b h => substXY_eq_zero ih.1 h, fun s sR i => ?_⟩
    rw [← ih.2 s sR i]
    unfold tabC zent
    split_ifs
    swap
    · rfl
    exact substXY_shift_below θ (by omega) ih.1 (by omega)

/-- **The post rows persist** when `d ≤ R + 1`: a row `x < t + d` other than `t` receives from the
rows `x - m w`, `w > R`, which for `m > 0` lie below the lag. -/
theorem Substituted.rows (G : Substituted R N X Y X' Y') (dR : d ≤ R + 1)
    (rows : ∀ x q, x < t + d → x ≠ t → Y x q = 0) :
    ∀ x q, x < t + d → x ≠ t → Y' x q = 0 := by
  induction G with
  | refl => exact rows
  | @step X₁ Y₁ θ w lo hi _ ih =>
    intro x q xd xt
    refine sum_eq_zero fun a ha => sum_eq_zero fun b _ => ?_
    rw [mem_range] at ha
    rcases lt_or_ge x (a + w) with h | h
    · rw [powC_shift θ w h]
      split_ifs with c
      · rw [← c, ih x b xd xt, mul_zero]
      · rw [zero_mul, zero_mul]
    · rw [ih a b (by omega) (by omega), mul_zero]

/-- The post rows of `Band.regular` from the rows of the second table. -/
theorem postRows_of_rows_lt (skew : ∀ i j, Y i j = -Y j i) (dt : d ∣ t)
    (rows : ∀ x q, x < t + d → x ≠ t → Y x q = 0) : PostRows Y n e d t := by
  intro s se _ i off off' low
  unfold tabC zent
  split_ifs with c
  swap
  · rfl
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le c.2
  have xt : x ≠ t := fun h => off' <| by
    rw [hx, h]
    exact Int.natCast_dvd_natCast.2 dt
  rw [hx, Int.toNat_natCast, skew, rows x _ (by omega) xt, neg_zero]

/-- The band below the lag from the settled lower support and the actual periods. -/
theorem Stage.support_below_lag [CharZero K] {r : ℕ}
    (G : Stage X Y X' Y' n e H δ d t p L Q N f F r) (z0 : 0 < z)
    (zt : z < t) (zr : z ≤ r) (zN : z ≤ N) (dp : d ∣ p) (low : ∀ a b, a + b < n → Y a b = 0)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC Y n s i = 0) (post : PostRowsUpTo Y' n e d t z)
    (ih : ∀ u < z, BandAt Y' n d t u) (per : e < z → CPeriod Y' n e H p z) : BandAt Y' n d t z := by
  have S := G.cycle
  have B := S.band
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have δH := B.δ_le
  refine bandAt_of_gridded B (by omega) (B.regular (B.lower_of_bandAt ih) (post z le_rfl ih))
    fun off i di _ => ?_
  rcases le_or_gt z e with ze | ez
  · rw [(G.reached.low_costs low).2 z (by omega) i, grades z ze off]
  have dH : d ∣ H := by
    have h := Nat.dvd_sub B.d_n (dp.trans S.p_m)
    rwa [show n - (n - H) = H by omega] at h
  have dp' : (d : ℤ) ∣ p := Int.natCast_dvd_natCast.2 dp
  have pZ : ∀ x : ℤ, -(p : ℤ) < x → x < p → x ≠ 0 → ¬(p : ℤ) ∣ x := fun x x1 x2 x0 c =>
    x0 (Int.eq_zero_of_abs_lt_dvd c (abs_lt.2 ⟨x1, x2⟩))
  -- the first active residue and its opposite
  have two : 2 * t ≤ L + H := by
    have : Fact (1 < L) := ⟨by omega⟩
    obtain ⟨j, _, tj, jt, _⟩ := S.exists_moved (a := (1 : ZMod L)) one_ne_zero
    omega
  -- no older coefficient meets a probe
  have older : ∀ y < H - δ, ∀ x : ℤ, x ≤ n → (¬(p : ℤ) ∣ x - H ∨ x = H) →
      tabX X' n H y x = 0 := by
    intro y yR x xn hx
    rcases Nat.eq_zero_or_pos y with rfl | y0
    swap
    · exact S.older_zero y0 yR x
    rcases hx with hx | rfl
    · exact S.col_zero xn hx
    unfold tabX zent
    split_ifs
    · rw [show ((H : ℤ) + (0 : ℕ) - H).toNat = 0 by omega]
      exact S.X_zero _
    · rfl
  have period := per ez
  have P : PureInputs X' Y' n e H δ d t z p t :=
    { p_pos := by omega
      d_p := dp
      i₀_pos := by omega
      i₀_le := by omega
      d_i₀ := dt
      room := by omega
      anchor_room := by omega
      lag_room := by omega
      anchor_ne := S.pivot
      anchor := fun u uz => by
        rcases Nat.eq_zero_or_pos u with rfl | u0
        · exact S.C_period t (by omega) (by omega)
        rcases le_or_gt u e with ue | eu
        · have zero : ∀ x : ℤ, tabC Y' n u x = 0 := fun x => by
            by_contra c
            have h := (ih u (by omega)).1 (by omega) x c
            have du : d ∣ u := Int.natCast_dvd_natCast.1 (by simpa using h.2.sub h.1)
            have := Nat.le_of_dvd u0 du
            omega
          rw [zero, zero]
        have simul : ¬(p ∣ H + u ∧ (p : ℤ) ∣ (t : ℤ) - H) := fun h =>
          pZ _ (by omega) (by omega) (by omega) h.2
        rcases uz.lt_or_eq with h | rfl
        · exact G.Cper u (by omega) eu (by omega) (by omega) t (by omega) (by omega) simul
        · exact period t (by omega) (by omega) simul
      old_anchor := fun r _ _ j _ _ _ _ => by
        have o1 : ¬(p : ℤ) ∣ (t : ℤ) + p - H := fun c => by
          have h := c.sub (dvd_refl (p : ℤ))
          rw [show (t : ℤ) + p - H - p = t - H by ring] at h
          exact pZ _ (by omega) (by omega) (by omega) h
        have o2 : ¬(p : ℤ) ∣ (t : ℤ) - H := pZ _ (by omega) (by omega) (by omega)
        rw [sum_eq_zero, sum_eq_zero]
        · exact fun y hy => by
            rw [older y (mem_range.1 hy) t (by omega) (Or.inl o2), zero_mul]
        · exact fun y hy => by
            rw [older y (mem_range.1 hy) (t + p) (by omega) (Or.inl o1), zero_mul]
      period := fun x x0 x1 => period x x0 (by omega) fun h => off <| by
        have h' := (dp.trans h.1)
        exact (Nat.dvd_add_right dH).1 h'
      old_mean := fun x _ x0 xp c _ _ _ => by
        refine sum_eq_zero fun k _ => sum_eq_zero fun y hy => ?_
        rw [older y (mem_range.1 hy) x (by omega) ?_, zero_mul]
        by_cases h : x = H
        · exact Or.inr h
        exact Or.inl (pZ _ (by omega) (by omega) (by omega))
      zero := by
        unfold tabC zent
        split_ifs
        swap
        · rfl
        rw [B.Y_skew, S.below _ (by omega), neg_zero] }
  refine B.gridded_of_pure_through post (fun _ k k0 k1 dk => ?_) S.below ez (by omega) off ih P i di
  have conv : ∀ M : ℕ → ℕ → K, tabX M n δ 0 k = tabX M n H (H - δ) k := fun M => by
    unfold tabX
    congr 1
    omega
  rw [conv, G.older _ le_rfl, ← conv, grid k k0 k1 dk]

/-- The overlap induction supplies the lower-band prefix automatically at `z + R ≤ N`. -/
theorem Stage.support_through [CharZero K]
    (G : Stage X Y X' Y' n e H δ d t p L Q N f F z) (z0 : 0 < z)
    (zN : z + (H - δ) ≤ N) (NT : N ≤ t + e) (dp : d ∣ p) (low : ∀ a b, a + b < n → Y a b = 0)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC Y n s i = 0) (post : PostRowsUpTo Y' n e d t z)
    (per : e < z → CPeriod Y' n e H p z) : BandAt Y' n d t z := by
  have R := G.cycle.R_gt
  exact G.support_below_lag z0 (by omega) le_rfl (by omega) dp low grid grades post
    (fun u hu => G.band u hu (by omega)) per

/-- The original all-cost interface projects to the exact prefix used by this stage. -/
theorem Stage.support [CharZero K] (G : Stage X Y X' Y' n e H δ d t p L Q N f F z) (z0 : 0 < z)
    (zN : z + (H - δ) ≤ N) (NT : N ≤ t + e) (dp : d ∣ p) (low : ∀ a b, a + b < n → Y a b = 0)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC Y n s i = 0) (post : PostRows Y' n e d t)
    (per : e < z → CPeriod Y' n e H p z) : BandAt Y' n d t z :=
  G.support_through z0 zN NT dp low grid grades (post.upTo (by omega)) per

/-- **The cost induction at `H < t`** from the grades through `e` and the post rows in the reached
tables. -/
theorem Cycle.stages_of_post [CharZero K] (S : Cycle X Y n e H δ d t p L f F)
    (T : Sites X n H p Q) (dp : d ∣ p)
    (gen : AddSubgroup.closure {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧
      X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod ((n - H) / p)) = z} = ⊤)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (band0 : BandAt Y n d t 0) (RN : H - δ ≤ N) (NT : N ≤ t + e)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC Y n s i = 0)
    (post : ∀ X' Y', Substituted (H - δ) N X Y X' Y' → PostRows Y' n e d t) :
    ∃ X' Y' : ℕ → ℕ → K, Stage X Y X' Y' n e H δ d t p L Q N f F (N + 1) :=
  S.stages T dp gen grid band0 RN NT fun X' Y' _ z0 zN G per _ =>
    G.support z0 zN NT dp S.band.Y_low grid grades (post X' Y' G.reached) per

/-- **The cost induction at `H < t`** from the rows of the input table, when `d ≤ R + 1`. -/
theorem Cycle.stages_of_rows [CharZero K] (S : Cycle X Y n e H δ d t p L f F)
    (T : Sites X n H p Q) (dp : d ∣ p)
    (gen : AddSubgroup.closure {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧
      X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod ((n - H) / p)) = z} = ⊤)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (band0 : BandAt Y n d t 0) (RN : H - δ ≤ N) (NT : N ≤ t + e)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC Y n s i = 0) (dR : d ≤ H - δ + 1)
    (rows : ∀ x q, x < t + d → x ≠ t → Y x q = 0) :
    ∃ X' Y' : ℕ → ℕ → K, Stage X Y X' Y' n e H δ d t p L Q N f F (N + 1) :=
  S.stages_of_post T dp gen grid band0 RN NT grades fun _ _ h => by
    have width := S.band.width
    refine postRows_of_rows_lt ?_ S.band.d_t (h.rows dR rows)
    induction h with
    | refl => exact S.band.Y_skew
    | step θ _ _ _ ih => exact Layers.substXY_skew _ _ ih

end

open SignedWitness in
/-- **Non-vacuity**: all premises of `Cycle.stages_of_rows` hold at `N = 10 = 2R` on the tables of
`signed_witness`. -/
theorem support_witness : ∃ X' Y' : ℕ → ℕ → ℚ,
    Stage X Y X' Y' 65 1 5 0 5 10 20 20 20 10 SkewExistenceAyb.Terminal.Witness.f
      (fun x : ZMod 20 => if x = 10 then 1 else if x = 15 then -1 else 0) 11 := by
  obtain ⟨grid, band0, -⟩ := base_witness
  have gen : AddSubgroup.closure {z : ZMod ((65 - 5) / 20) | ∃ i, i < (65 - 5) / 20 ∧
      SignedWitness.X (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod ((65 - 5) / 20)) = z} = ⊤ := by
    have gen3 : AddSubgroup.closure {z : ZMod 3 | ∃ i, i < 3 ∧
        SignedWitness.X (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod 3) = z} = ⊤ := by
      have one : (1 : ZMod 3) ∈ AddSubgroup.closure {z : ZMod 3 | ∃ i, i < 3 ∧
          SignedWitness.X (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod 3) = z} :=
        AddSubgroup.subset_closure ⟨1, by omega, sites_witness.lead, Nat.cast_one⟩
      refine eq_top_iff.2 fun z _ => ?_
      have e : z.val • (1 : ZMod 3) = z := by rw [nsmul_one, ZMod.natCast_zmod_val]
      exact e ▸ AddSubgroup.nsmul_mem _ one z.val
    exact gen3
  refine cycle_witness.stages_of_rows (N := 10) sites_witness (by omega) gen grid band0
    (by omega) (by omega) (fun s se ds i => ?_) (by omega) (fun x q xd xt => ?_)
  · have s1 : s = 1 := by
      have : s ≠ 0 := fun h => ds (h ▸ dvd_zero 5)
      omega
    subst s1
    unfold tabC zent
    split_ifs
    swap
    · rfl
    exact ite_eq_right (by omega)
  · unfold SignedWitness.Y LagWitness.tab
    split_ifs with k
    swap
    · rfl
    unfold SignedWitness.c
    split_ifs <;> first | omega | rfl

end SkewExistenceAyb.TermWindows
