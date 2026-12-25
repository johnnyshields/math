/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.LongPure
import SkewExistenceAyb.TermWindows.OverlapEndBlank

/-!
# The cost induction at `H < t`

The paragraphs "When `H < t`" and "The support induction" of `subsec:later-measure`, in the order
of the costs `s = 0, 1, …, N ≤ t + e`, with `R = H - δ`.

At cost `s` the order is:

1. if `R < s ≠ t`, one common change of variable of order `s` sets `B^s_{H+Q} = B^s_H`; it moves no
   coefficient of a cost below `s`;
2. the `p`-period of `C^s` on `[-e, n - s + e]`, for `e < s ≠ t`: the pure comparison below `R`,
   `Cycle.base_period` at `R`, `Cycle.period` above `R`;
3. the `p`-periodic completion of `B^s`, for `R ≤ s ≠ t`: `Cycle.base_completion` at `R`,
   `Cycle.padded_completion` above `R`;
4. if `s + R ≤ N`, the band support of `V^s`, the one input which is not produced here.

Steps 1–3 use only the earlier costs `z ≤ s - R < s` of steps 2–4, which is `Earlier`.

* `Stage` : the induction contract after the costs below `s`;
* `Stage.earlier` : `Earlier` at every cost of `[R, N]`;
* `Cycle.stages` : the induction, from the band support at the costs `z ≤ N - R`;
* `stages_witness` : all premises, on the tables of `signed_witness`.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]

section

/-- The tables reached from `X`, `Y` by common changes of variable `z + θ z^(w+1)`, `R < w ≤ N`,
applied to both. -/
inductive Substituted (R N : ℕ) (X Y : ℕ → ℕ → K) : (ℕ → ℕ → K) → (ℕ → ℕ → K) → Prop
  | refl : Substituted R N X Y X Y
  | step {X' Y' : ℕ → ℕ → K} (θ : K) {w : ℕ} (lo : R < w) (hi : w ≤ N) :
      Substituted R N X Y X' Y' →
        Substituted R N X Y (substXY (shift θ w) X') (substXY (shift θ w) Y')

/-- The `p`-period of `C^w` on `[-e, n - w + e]`, the simultaneous class `H ≡ -w` omitted. -/
def CPeriod (Y : ℕ → ℕ → K) (n e H p w : ℕ) : Prop :=
  ∀ x : ℤ, -(e : ℤ) ≤ x → x + p + w ≤ (n : ℤ) + e → ¬(p ∣ H + w ∧ (p : ℤ) ∣ x - H) →
    tabC Y n w (x + p) = tabC Y n w x

/-- A `p`-periodic completion of `B^w`, `R ≤ w`, on its genuine interval off the two axes. -/
def BCompletion (X : ℕ → ℕ → K) (n e H δ p w : ℕ) : Prop :=
  ∃ B : ℤ → K, Function.Periodic B p ∧ ∀ x : ℤ, -(e : ℤ) ≤ x → x ≤ n →
    x ≤ (n : ℤ) + δ - ((w : ℤ) - (H - δ : ℕ)) + e → x ≠ δ - ((w : ℤ) - (H - δ : ℕ)) → x ≠ n →
      B x = tabX X n H w x

/-- **The induction contract** on the tables `X'`, `Y'` reached from `X`, `Y` after the costs
below `s`. -/
structure Stage (X Y X' Y' : ℕ → ℕ → K) (n e H δ d t p L Q N : ℕ) (f : ZMod d → K)
    (F : ZMod L → K) (s : ℕ) : Prop where
  /-- Both tables are reached by common changes of variable of orders in `(R, N]`. -/
  reached : Substituted (H - δ) N X Y X' Y'
  cycle : Cycle X' Y' n e H δ d t p L f F
  sites : Sites X' n H p Q
  gen : AddSubgroup.closure {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧
    X' (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod ((n - H) / p)) = z} = ⊤
  /-- The older grades through `R` are those of the input table. -/
  older : ∀ y ≤ H - δ, ∀ i : ℤ, tabX X' n H y i = tabX X n H y i
  band0 : BandAt Y' n d t 0
  band : ∀ z < s, z + (H - δ) ≤ N → BandAt Y' n d t z
  anchor : ∀ w < s, H - δ ≤ w → w ≤ N → w ≠ t →
    tabX X' n H w (H + Q) = tabX X' n H w H
  Cper : ∀ w < s, e < w → w ≤ N → w ≠ t → CPeriod Y' n e H p w
  Bper : ∀ w < s, H - δ ≤ w → w ≤ N → w ≠ t → BCompletion X' n e H δ p w

variable {X Y X' Y' : ℕ → ℕ → K} {n e H δ d t p L Q N s : ℕ} {f : ZMod d → K} {F : ZMod L → K}

/-- The lag and the pivot force `d ∣ L`, hence `t + d ≤ L`. -/
theorem Cycle.lag_add_le (S : Cycle X Y n e H δ d t p L f F) (band0 : BandAt Y n d t 0) :
    t + d ≤ L := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have h : tabC Y n 0 ((t + L : ℕ) : ℤ) = tabC Y n 0 t := by
    rw [S.cycle (t + L) (by omega), S.cycle t (by omega), Nat.cast_add, ZMod.natCast_self,
      add_zero]
  have dtL := (band0.1 (Nat.zero_le _) _ (by rw [h]; exact S.pivot)).1
  have dL : d ∣ L := (Nat.dvd_add_right dt).1 (Int.natCast_dvd_natCast.1 dtL)
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub dL dt)
  omega

/-- **The earlier premises** at every cost of `[R, N]`: `C^z` has no simultaneous class, since
`H + z < L`, and `B^{s-z}` lies strictly below the lag. -/
theorem Stage.earlier {r : ℕ} (G : Stage X Y X' Y' n e H δ d t p L Q N f F r) (sr : s ≤ r)
    (NT : N ≤ t + e) (Rs : H - δ ≤ s) (sN : s ≤ N) :
    Earlier X' Y' n e H δ d t p s (s - (H - δ)) := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := G.cycle.sizes
  have tdL := G.cycle.lag_add_le G.band0
  have δH := G.cycle.band.δ_le
  have width := G.cycle.band.width
  have large : ∀ z, 0 < z → d ∣ z → e < z := fun z z0 dz => by
    have := Nat.le_of_dvd z0 dz
    omega
  refine ⟨fun z hz => G.band z (by omega) (by omega), fun z z0 hz dz x x0 x1 => ?_,
    fun z z0 hz dz => ?_⟩
  · intro _
    have ez := large z z0 dz
    refine G.Cper z (by omega) ez (by omega) (by omega) x x0 (by omega) fun h => ?_
    have := Nat.le_of_dvd (by omega) h.1
    omega
  · have ez := large z z0 dz
    have dz' := Nat.le_of_dvd z0 dz
    have below : s - z < t := by
      by_contra c
      have h := Nat.le_of_dvd (show 0 < z + t - s + (s - t) by omega)
        (show d ∣ z + t - s + (s - t) by
          have : z + t - s + (s - t) = z := by omega
          rwa [this])
      omega
    obtain ⟨B, per, agree⟩ := G.Bper (s - z) (by omega) (by omega) (by omega) below.ne
    have shift : ((s - z : ℕ) : ℤ) - (H - δ : ℕ) = ((s - (H - δ) : ℕ) : ℤ) - z := by omega
    refine ⟨B, per, fun x x0 x1 x2 a1 a2 => agree x x0 x1 ?_ ?_ a2⟩
    · rw [shift]
      omega
    · rw [shift]
      omega

/-- **The `p`-period of `C^w` below `R`**: only the original leading carrier enters. -/
theorem Cycle.pure_period [CharZero K] (S : Cycle X Y n e H δ d t p L f F)
    (T : Sites X n H p Q)
    (gen : AddSubgroup.closure {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧
      X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod ((n - H) / p)) = z} = ⊤)
    {w : ℕ} (ew : e < w) (wR : w < H - δ) : CPeriod Y n e H p w := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  intro x x0 x1 simul
  have pm : (p : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 S.p_m
    rwa [Nat.cast_sub (by omega)] at this
  refine S.band.long_pure_step (by omega) S.L_p S.p_m T.p_Q T.Q_pos T.big S.e_p S.X_zero S.old
    S.col_supp gen T.lead (by omega) wR x0 (by omega) x1 (by omega) fun h => simul ?_
  have xH : (p : ℤ) ∣ x - H := by
    have h' := pm.sub h.1
    rwa [show (n : ℤ) - H - (n - x) = x - H by ring] at h'
  refine ⟨Int.natCast_dvd_natCast.1 ?_, xH⟩
  have h' := h.2.sub xH
  rwa [show x + (w : ℤ) - (x - H) = ((H + w : ℕ) : ℤ) by push_cast; ring] at h'

/-- **The cost induction at `H < t`.**  From the carriers, the pulse on the older grid and the
band support at cost `0`, common changes of variable of the orders in `(R, N]` give tables on which
every cost through `N ≤ t + e` is anchored, `C^w` has the period `p` and `B^w` its completion.

The hypothesis `support` is the band support at a cost `z ≤ N - R`, in reached tables where the
costs below `z` are settled and `C^z` already has its period. -/
theorem Cycle.stages [CharZero K] (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (dp : d ∣ p)
    (gen : AddSubgroup.closure {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧
      X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod ((n - H) / p)) = z} = ⊤)
    (grid : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X n δ 0 k = 0)
    (band0 : BandAt Y n d t 0) (RN : H - δ ≤ N) (NT : N ≤ t + e)
    (support : ∀ (X' Y' : ℕ → ℕ → K) (z : ℕ), 0 < z → z + (H - δ) ≤ N →
      Stage X Y X' Y' n e H δ d t p L Q N f F z → (e < z → CPeriod Y' n e H p z) →
      (H - δ ≤ z → tabX X' n H z (H + Q) = tabX X' n H z H) → BandAt Y' n d t z) :
    ∃ X' Y' : ℕ → ℕ → K, Stage X Y X' Y' n e H δ d t p L Q N f F (N + 1) := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have δH := S.band.δ_le
  have main : ∀ s ≤ N + 1, ∃ X' Y' : ℕ → ℕ → K, Stage X Y X' Y' n e H δ d t p L Q N f F s := by
    intro s
    induction s with
    | zero =>
      exact fun _ => ⟨X, Y, .refl, S, T, gen, fun _ _ _ => rfl, band0, fun z h => by omega,
        fun w h => by omega, fun w h => by omega, fun w h => by omega⟩
    | succ s ih =>
      intro sN
      replace sN : s ≤ N := by omega
      obtain ⟨X₀, Y₀, G⟩ := ih (by omega)
      -- the change of variable, above `R` and off the lag
      have normalize : ∃ X₁ Y₁ : ℕ → ℕ → K, Stage X Y X₁ Y₁ n e H δ d t p L Q N f F s ∧
          (H - δ ≤ s → s ≠ t → tabX X₁ n H s (H + Q) = tabX X₁ n H s H) := by
        by_cases above : H - δ < s ∧ s ≠ t
        swap
        · refine ⟨X₀, Y₀, G, fun Rs st => ?_⟩
          have sR : s = H - δ := by omega
          subst sR
          have grid₀ : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X₀ n δ 0 k = 0 := by
            intro k k0 k1 dk
            have conv : ∀ M : ℕ → ℕ → K, tabX M n δ 0 k = tabX M n H (H - δ) k := fun M => by
              unfold tabX
              congr 1
              omega
            rw [conv, G.older _ le_rfl, ← conv, grid k k0 k1 dk]
          exact G.cycle.base_anchor G.sites dp grid₀
        obtain ⟨Rs, st⟩ := above
        have s1 : 1 ≤ s := by omega
        have B := G.cycle.band
        obtain ⟨θ, anchor⟩ := G.cycle.exists_anchor G.sites (s := s) (γ := s - (H - δ))
          (by omega) (by omega)
        have oX : ∀ y < s, ∀ i : ℤ, tabX (substXY (shift θ s) X₀) n H y i = tabX X₀ n H y i :=
          fun y ys i => tabX_subst B θ s1 ys i
        have oC : ∀ w < s, ∀ i : ℤ, tabC (substXY (shift θ s) Y₀) n w i = tabC Y₀ n w i :=
          fun w ws i => tabC_subst B θ s1 ws i
        have band : ∀ z < s, BandAt Y₀ n d t z → BandAt (substXY (shift θ s) Y₀) n d t z :=
          fun z zs h => by
            unfold BandAt at h ⊢
            simpa only [oC z zs] using h
        refine ⟨substXY (shift θ s) X₀, substXY (shift θ s) Y₀, ?_, fun _ _ => anchor⟩
        refine
          { reached := G.reached.step θ Rs sN
            cycle := G.cycle.subst θ (by omega)
            sites := G.sites.subst B θ s1
            gen := ?_
            older := fun y yR i => by rw [oX y (by omega), G.older y yR]
            band0 := band 0 s1 G.band0
            band := fun z zs zN => band z zs (G.band z zs zN)
            anchor := fun w ws Rw wN wt => by
              rw [oX w ws, oX w ws]
              exact G.anchor w ws Rw wN wt
            Cper := fun w ws ew wN wt x x0 x1 simul => by
              rw [oC w ws, oC w ws]
              exact G.Cper w ws ew wN wt x x0 x1 simul
            Bper := fun w ws Rw wN wt => by
              obtain ⟨b, per, agree⟩ := G.Bper w ws Rw wN wt
              exact ⟨b, per, fun x x0 x1 x2 a1 a2 => by
                rw [oX w ws]
                exact agree x x0 x1 x2 a1 a2⟩ }
        have col : ∀ i < (n - H) / p,
            substXY (shift θ s) X₀ (n - H - i * p) (i * p) = X₀ (n - H - i * p) (i * p) := by
          intro i hi
          have fit : i * p ≤ n - H :=
            (Nat.mul_le_mul_right p hi.le).trans (Nat.div_mul_le_self _ _)
          exact substXY_shift_below θ s1 B.X_low (by omega)
        refine top_le_iff.1 (G.gen ▸ AddSubgroup.closure_mono ?_)
        rintro z ⟨i, hi, ne, rfl⟩
        exact ⟨i, hi, by rwa [col i hi], rfl⟩
      obtain ⟨X₁, Y₁, G, anchor⟩ := normalize
      -- the period of `C^s` and the completion of `B^s`
      have periods : (e < s → s ≠ t → CPeriod Y₁ n e H p s) ∧
          (H - δ ≤ s → s ≠ t → BCompletion X₁ n e H δ p s) := by
        rcases lt_trichotomy s (H - δ) with low | rfl | high
        · exact ⟨fun es _ => G.cycle.pure_period G.sites G.gen es low, fun h => by omega⟩
        · have grid₁ : ∀ k : ℤ, 0 ≤ k → k ≤ n → (d : ℤ) ∣ k → tabX X₁ n δ 0 k = 0 := by
            intro k k0 k1 dk
            have conv : ∀ M : ℕ → ℕ → K, tabX M n δ 0 k = tabX M n H (H - δ) k := fun M => by
              unfold tabX
              congr 1
              omega
            rw [conv, G.older _ le_rfl, ← conv, grid k k0 k1 dk]
          refine ⟨fun es _ x x0 x1 simul => ?_, fun _ _ => ?_⟩
          · have pp : (p : ℤ) ∣ x + p - x := by simp
            refine G.cycle.base_period G.sites dp grid₁ G.band0 G.gen (y := x + p) (z := x)
              (by omega) (by omega) x0 (by omega) pp fun h => simul ⟨h.1, ?_⟩
            have h' := h.2.sub pp
            rwa [show x + (p : ℤ) - H - (x + p - x) = x - H by ring] at h'
          · obtain ⟨b, per, agree⟩ := G.cycle.base_completion dp grid₁ (X' := X₁)
              (fun _ => rfl) (s := H - δ) (z := 0) (by omega)
            exact ⟨b, per, fun x x0 x1 _ _ _ => agree x x0 x1⟩
        · have step : s ≠ t → ∃ γ, s = H - δ + γ ∧ s ≤ t + e ∧
              Earlier X₁ Y₁ n e H δ d t p s γ := fun _ =>
            ⟨s - (H - δ), by omega, by omega, G.earlier le_rfl NT high.le sN⟩
          refine ⟨fun es st x x0 x1 simul => ?_, fun _ st => ?_⟩
          · obtain ⟨γ, hs, se, E⟩ := step st
            have pp : (p : ℤ) ∣ x + p - x := by simp
            refine G.cycle.period G.sites hs se st E (anchor high.le st) G.gen (y := x + p)
              (z := x) (by omega) (by omega) x0 (by omega) pp fun h => simul ⟨h.1, ?_⟩
            have h' := h.2.sub pp
            rwa [show x + (p : ℤ) - H - (x + p - x) = x - H by ring] at h'
          · obtain ⟨γ, hs, se, E⟩ := step st
            obtain ⟨b, per, agree⟩ := G.cycle.padded_completion G.sites hs se st E
              (anchor high.le st)
            have shift : (s : ℤ) - (H - δ : ℕ) = γ := by omega
            refine ⟨b, per, fun x x0 _ x2 a1 a2 => agree x x0 ?_ ?_ a2⟩
            · rw [shift] at x2
              omega
            · rw [shift] at a1
              omega
      -- the band support at `s`
      have band : s + (H - δ) ≤ N → BandAt Y₁ n d t s := by
        intro sR
        rcases Nat.eq_zero_or_pos s with rfl | s0
        · exact G.band0
        have st : s ≠ t := by omega
        exact support X₁ Y₁ s s0 sR G (fun es => periods.1 es st) (fun Rs => anchor Rs st)
      have below : ∀ w < s + 1, w < s ∨ w = s := fun w h => by omega
      refine ⟨X₁, Y₁,
        { reached := G.reached
          cycle := G.cycle
          sites := G.sites
          gen := G.gen
          older := G.older
          band0 := G.band0
          band := fun z zs zN => ?_
          anchor := fun w ws Rw wN wt => ?_
          Cper := fun w ws ew wN wt => ?_
          Bper := fun w ws Rw wN wt => ?_ }⟩
      · rcases below z zs with h | rfl
        · exact G.band z h zN
        · exact band zN
      · rcases below w ws with h | rfl
        · exact G.anchor w h Rw wN wt
        · exact anchor Rw wt
      · rcases below w ws with h | rfl
        · exact G.Cper w h ew wN wt
        · exact periods.1 ew wt
      · rcases below w ws with h | rfl
        · exact G.Bper w h Rw wN wt
        · exact periods.2 Rw wt
  exact main (N + 1) le_rfl

end

open SignedWitness in
/-- **Non-vacuity**: all premises of `Cycle.stages` hold at `N = 10 = 2R` on the tables of
`signed_witness`; the band support through `R = 5` is that of the tables, which no change of
variable of order above `R` moves. -/
theorem stages_witness : ∃ X' Y' : ℕ → ℕ → ℚ,
    Stage X Y X' Y' 65 1 5 0 5 10 20 20 20 10 SkewExistenceAyb.Terminal.Witness.f
        (fun x : ZMod 20 => if x = 10 then 1 else if x = 15 then -1 else 0) 11 ∧
      Earlier X' Y' 65 1 5 0 5 10 20 9 4 := by
  obtain ⟨grid, band0, -⟩ := base_witness
  have gen : AddSubgroup.closure {z : ZMod ((65 - 5) / 20) | ∃ i, i < (65 - 5) / 20 ∧
      X (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod ((65 - 5) / 20)) = z} = ⊤ := by
    have gen3 : AddSubgroup.closure {z : ZMod 3 | ∃ i, i < 3 ∧
        X (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod 3) = z} = ⊤ := by
      have one : (1 : ZMod 3) ∈ AddSubgroup.closure {z : ZMod 3 | ∃ i, i < 3 ∧
          X (65 - 5 - i * 20) (i * 20) ≠ 0 ∧ (i : ZMod 3) = z} :=
        AddSubgroup.subset_closure ⟨1, by omega, sites_witness.lead, Nat.cast_one⟩
      refine eq_top_iff.2 fun z _ => ?_
      have e : z.val • (1 : ZMod 3) = z := by rw [nsmul_one, ZMod.natCast_zmod_val]
      exact e ▸ AddSubgroup.nsmul_mem _ one z.val
    exact gen3
  have low : ∀ z, 0 < z → z ≤ 5 → ∀ i : ℤ, tabC Y 65 z i = 0 := by
    intro z z0 z5 i
    unfold tabC zent
    split_ifs
    swap
    · rfl
    exact ite_eq_right (by omega)
  have same : ∀ X' Y' : ℕ → ℕ → ℚ, Substituted 5 10 X Y X' Y' → ∀ z ≤ 5, ∀ i : ℤ,
      (∀ a b, a + b < 65 → Y' a b = 0) ∧ tabC Y' 65 z i = tabC Y 65 z i := by
    intro X' Y' h
    induction h with
    | refl => exact fun _ _ _ => ⟨cycle_witness.band.Y_low, rfl⟩
    | @step X₁ Y₁ θ w lo hi _ ih =>
      intro z z5 i
      have low₁ := (ih z z5 i).1
      refine ⟨fun a b h => substXY_eq_zero low₁ h, ?_⟩
      rw [← (ih z z5 i).2]
      unfold tabC zent
      split_ifs
      swap
      · rfl
      exact substXY_shift_below θ (by omega) low₁ (by omega)
  obtain ⟨X', Y', G⟩ := cycle_witness.stages (N := 10) sites_witness (by omega) gen grid band0
    (by omega) (by omega) fun X' Y' z z0 zN G _ _ => by
      have zero : ∀ i : ℤ, tabC Y' 65 z i = 0 := fun i => by
        rw [(same X' Y' G.reached z (by omega) i).2, low z z0 (by omega)]
      exact ⟨fun _ i h => absurd (zero i) h, fun _ i h => absurd (zero i) h⟩
  exact ⟨X', Y', G, G.earlier (s := 9) (by omega) (by omega) (by omega) (by omega)⟩

end SkewExistenceAyb.TermWindows
