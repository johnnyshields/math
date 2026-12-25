/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.Data

/-!
# The older regular periods

`eq:old-regular` on the box of chronological age, below the grade `H + a`.  At a leading site
`H + I` of the first column, with the other two sites off their excluded classes, the test
`eq:polarized` becomes an exact difference equation on the carrier costs `y ∈ Lℤ`.  The column
`Q` gives the step `Q`, the other columns their own steps, and the column support the period `p`
of every list `C^w`, `w < H + a`, at the sites off `H` and `-w` modulo `L`.

No grid of `Y'` is used.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewExistenceAyb

variable {K : Type*} [Field K]

/-- A nonzero entry of the carrier below the age `a` has its site on `H` and its cost on `L`. -/
theorem old_entry_on_L {X : ℕ → ℕ → K} {n a H L y : ℕ} (L_m : (L : ℤ) ∣ (n : ℤ) - H)
    (old_on_L : ∀ u v, X u v ≠ 0 → u + v < n + a → L ∣ u ∧ L ∣ v) (hy : y < H + a) {s : ℤ}
    (c : tabX X n H y s ≠ 0) : (L : ℤ) ∣ s - H ∧ L ∣ y := by
  unfold tabX zent at c
  split_ifs at c with fit
  swap
  · exact absurd rfl c
  obtain ⟨f1, f2⟩ := fit
  obtain ⟨h1, h2⟩ := old_on_L _ _ c (by omega)
  have a1 := Int.natCast_dvd_natCast.2 h1
  have a2 := Int.natCast_dvd_natCast.2 h2
  rw [Int.toNat_of_nonneg f1] at a1
  rw [Int.toNat_of_nonneg f2] at a2
  have site : (L : ℤ) ∣ s - H := by
    have := dvd_sub L_m a1
    rwa [show (n : ℤ) - H - (n - s) = s - H by ring] at this
  refine ⟨site, Int.natCast_dvd_natCast.1 ?_⟩
  have := dvd_sub a2 site
  rwa [show s + y - H - (s - H) = y by ring] at this

/-- **`eq:old-regular`** at the leading site `H + I`: the exact difference equation over the
carrier costs, at a site `j` off `H` and `-w` modulo `L`. -/
theorem old_regular_identity {X Y : ℕ → ℕ → K} {n e a H L w I : ℕ}
    (X_skew : ∀ u v, X u v = -X v u) (Y_skew : ∀ u v, Y u v = -Y v u)
    (X_low : ∀ u v, u + v < n - H → X u v = 0) (Y_low : ∀ u v, u + v < n → Y u v = 0)
    (pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
      (∑ s ∈ range (β + 1), X α s * Y (β - s) γ + ∑ s ∈ range (α + 1), X s β * Y γ (α - s))
        + (∑ s ∈ range (γ + 1), X β s * Y (γ - s) α + ∑ s ∈ range (β + 1), X s γ * Y α (β - s))
        + (∑ s ∈ range (α + 1), X γ s * Y (α - s) β
          + ∑ s ∈ range (γ + 1), X s α * Y β (γ - s)) = 0)
    (H_le : H ≤ n) (L_m : (L : ℤ) ∣ (n : ℤ) - H)
    (old_on_L : ∀ u v, X u v ≠ 0 → u + v < n + a → L ∣ u ∧ L ∣ v) (w_R : w < H + a)
    (LI : L ∣ I) (Im : I ≤ n - H) (eI : e ≤ I) {j : ℤ} (j0 : -(e : ℤ) ≤ j) (j1 : j ≤ n)
    (jI : j + I + w ≤ n + e) (s1 : ¬(L : ℤ) ∣ j - H) (s2 : ¬(L : ℤ) ∣ w + j) :
    ∑ y ∈ range (w + 1), zent X ((n - H - I : ℕ) : ℤ) ((I + y : ℕ) : ℤ)
      * (tabC Y n (w - y) j - tabC Y n (w - y) (j + I + y)) = 0 := by
  have LIz : (L : ℤ) ∣ I := Int.natCast_dvd_natCast.2 LI
  set l : ℤ := n - w - I - j with hl
  have id := graded_identity (w := w) X_skew Y_skew X_low Y_low pol (i := (H : ℤ) + I) (j := j)
    (l := l) (by omega) (by omega) j0 j1 (by omega) (by omega) (by omega)
  dsimp only at id
  have vanish : ∀ y ≤ w, ∀ s : ℤ, ¬((L : ℤ) ∣ s - H ∧ L ∣ y) → tabX X n H y s = 0 := by
    intro y hy s bad
    by_contra c
    exact bad (old_entry_on_L L_m old_on_L (by omega) c)
  have ls : ¬(L : ℤ) ∣ l - H := fun c => s2 <| by
    have := dvd_sub (dvd_sub L_m LIz) c
    rwa [show (n : ℤ) - H - I - (l - H) = w + j by rw [hl]; ring] at this
  -- the pair `(H + I, j)` is empty
  have first : ∑ z ∈ range (w + 1), tabC Y n z ((H : ℤ) + I)
      * (tabX X n H (w - z) j - tabX X n H (w - z) (j + ((H : ℤ) + I) + z)) = 0 := by
    refine sum_eq_zero fun z hz => ?_
    have zw := Nat.lt_succ_iff.1 (mem_range.1 hz)
    rw [vanish _ (by omega) j fun c => s1 c.1, vanish _ (by omega) _ fun c => s2 ?_, sub_zero,
      mul_zero]
    have := dvd_sub (dvd_add c.1 (Int.natCast_dvd_natCast.2 c.2)) LIz
    rwa [show j + ((H : ℤ) + I) + z - H + ((w - z : ℕ) : ℤ) - I = w + j by
      push_cast [zw]; ring] at this
  have second : ∑ z ∈ range (w + 1), tabC Y n z j
        * (tabX X n H (w - z) l - tabX X n H (w - z) (l + j + z))
      = ∑ z ∈ range (w + 1),
        zent X ((n - H - I : ℕ) : ℤ) ((I + (w - z) : ℕ) : ℤ) * tabC Y n z j := by
    refine sum_congr rfl fun z hz => ?_
    have zw := Nat.lt_succ_iff.1 (mem_range.1 hz)
    have val : tabX X n H (w - z) (l + j + z) =
        -zent X ((n - H - I : ℕ) : ℤ) ((I + (w - z) : ℕ) : ℤ) := by
      unfold tabX
      rw [zent_skew X_skew]
      congr 2 <;> omega
    rw [vanish _ (by omega) l fun c => ls c.1, val]
    ring
  have third : ∑ z ∈ range (w + 1), tabC Y n z l
        * (tabX X n H (w - z) ((H : ℤ) + I)
          - tabX X n H (w - z) ((H : ℤ) + I + l + z))
      = ∑ z ∈ range (w + 1),
        -(zent X ((n - H - I : ℕ) : ℤ) ((I + (w - z) : ℕ) : ℤ)
          * tabC Y n z (j + I + (w - z : ℕ))) := by
    refine sum_congr rfl fun z hz => ?_
    have zw := Nat.lt_succ_iff.1 (mem_range.1 hz)
    have val : tabX X n H (w - z) ((H : ℤ) + I) =
        zent X ((n - H - I : ℕ) : ℤ) ((I + (w - z) : ℕ) : ℤ) := by
      unfold tabX
      congr 1 <;> omega
    have reflect : tabC Y n z l = -tabC Y n z (j + I + (w - z : ℕ)) := by
      unfold tabC
      rw [zent_skew Y_skew]
      congr 2 <;> omega
    rw [vanish _ (by omega) ((H : ℤ) + I + l + z) fun c => s1 ?_, sub_zero, val, reflect]
    · ring
    have := dvd_sub L_m (dvd_add c.1 (Int.natCast_dvd_natCast.2 c.2))
    rw [show (n : ℤ) - H - ((H : ℤ) + I + l + z - H + ((w - z : ℕ) : ℤ)) = j - H by
      rw [hl]; push_cast [zw]; ring] at this
    exact this
  rw [first, second, third, zero_add, ← sum_add_distrib] at id
  rw [← id, ← sum_range_reflect (fun y => zent X ((n - H - I : ℕ) : ℤ) ((I + y : ℕ) : ℤ)
    * (tabC Y n (w - y) j - tabC Y n (w - y) (j + I + y)))]
  refine sum_congr rfl fun z hz => ?_
  have zw := Nat.lt_succ_iff.1 (mem_range.1 hz)
  rw [show w + 1 - 1 - z = w - z by omega, Nat.sub_sub_self zw]
  ring

/-- **The older regular periods.**  Below the grade `H + a` the list `C^w` takes equal values at
positions of the box congruent modulo `p` and off `H` and `-w` modulo `L`. -/
theorem older_safe_period [CharZero K] {X Y : ℕ → ℕ → K} {n e a H Q L p : ℕ}
    (X_skew : ∀ u v, X u v = -X v u) (Y_skew : ∀ u v, Y u v = -Y v u)
    (X_low : ∀ u v, u + v < n - H → X u v = 0) (Y_low : ∀ u v, u + v < n → Y u v = 0)
    (pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
      (∑ s ∈ range (β + 1), X α s * Y (β - s) γ + ∑ s ∈ range (α + 1), X s β * Y γ (α - s))
        + (∑ s ∈ range (γ + 1), X β s * Y (γ - s) α + ∑ s ∈ range (β + 1), X s γ * Y α (β - s))
        + (∑ s ∈ range (α + 1), X γ s * Y (α - s) β
          + ∑ s ∈ range (γ + 1), X s α * Y β (γ - s)) = 0)
    (H_le : H ≤ n) (L_p : L ∣ p) (p_m : p ∣ n - H) (p_Q : p ∣ Q) (Q_pos : 0 < Q)
    (m_big : 2 * Q + p ≤ n - H) (a_le : a ≤ e) (e_lt : e < p)
    (old_on_L : ∀ u v, X u v ≠ 0 → u + v < n + a → L ∣ u ∧ L ∣ v)
    (col_low : ∀ u < Q, X (n - H - u) u = 0) (col_lead : X (n - H - Q) Q ≠ 0)
    (col_supp : ∀ u, X (n - H - u) u ≠ 0 → p ∣ u)
    (col_period : ∀ y, 0 < y → y < H + a → X (n - H - Q) (Q + y) ≠ 0 → p ∣ y)
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧ X (n - H - i * p) (i * p) ≠ 0 ∧
        (i : ZMod ((n - H) / p)) = z} = ⊤) :
    ∀ w < H + a, ∀ x y : ℤ, -(e : ℤ) ≤ x → x + w ≤ n + e → -(e : ℤ) ≤ y → y + w ≤ n + e →
      (p : ℤ) ∣ x - y → ¬(L : ℤ) ∣ x - H → ¬(L : ℤ) ∣ w + x → tabC Y n w x = tabC Y n w y := by
  have pQ : p ≤ Q := Nat.le_of_dvd Q_pos p_Q
  have QZ : (0 : ℤ) < Q := by exact_mod_cast Q_pos
  have L_m : (L : ℤ) ∣ (n : ℤ) - H := by
    have := Int.natCast_dvd_natCast.2 (L_p.trans p_m)
    rwa [Nat.cast_sub H_le] at this
  have Lp : (L : ℤ) ∣ p := Int.natCast_dvd_natCast.2 L_p
  have pQz : (p : ℤ) ∣ Q := Int.natCast_dvd_natCast.2 p_Q
  have pm : (p : ℤ) ∣ ((n - H : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 p_m
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro w_R
  -- the sites of the grade `w`
  set Good : ℤ → Prop := fun t => ¬(L : ℤ) ∣ t - H ∧ ¬(L : ℤ) ∣ w + t with hGood
  have good : ∀ s t : ℤ, (L : ℤ) ∣ s - t → (Good s ↔ Good t) := by
    intro s t dv
    refine and_congr (not_congr (dvd_iff_dvd_of_dvd_sub ?_))
      (not_congr (dvd_iff_dvd_of_dvd_sub ?_))
    · rwa [show s - H - (t - H) = s - t by ring]
    · rwa [show w + s - (w + t) = s - t by ring]
  -- a lower list, at a cost on `L`
  have lower : ∀ y, 0 < y → y ≤ w → L ∣ y → ∀ s t : ℤ, Good s → -(e : ℤ) ≤ s →
      s + (w - y : ℕ) ≤ n + e → -(e : ℤ) ≤ t → t + (w - y : ℕ) ≤ n + e → (p : ℤ) ∣ s - t →
      tabC Y n (w - y) s = tabC Y n (w - y) t := by
    intro y y0 yw Ly s t gs s0 s1 t0 t1 dv
    refine ih (w - y) (by omega) (by omega) s t s0 s1 t0 t1 dv gs.1 fun c => gs.2 ?_
    have := dvd_add c (Int.natCast_dvd_natCast.2 Ly)
    rwa [show ((w - y : ℕ) : ℤ) + s + y = w + s by push_cast [yw]; ring] at this
  -- an active column
  have column : ∀ I ≤ n - H, X (n - H - I) I ≠ 0 →
      p ∣ I ∧ Q ≤ I ∧ I + Q ≤ n - H ∧ X (n - H - (n - H - I)) (n - H - I) ≠ 0 := by
    intro I Im c
    have mate : X (n - H - (n - H - I)) (n - H - I) ≠ 0 := by
      rw [Nat.sub_sub_self Im, X_skew]
      exact neg_ne_zero.2 c
    refine ⟨col_supp I c, le_of_not_gt fun h => c (col_low I h), ?_, mate⟩
    have : Q ≤ n - H - I := le_of_not_gt fun h => mate (col_low _ h)
    omega
  -- the equation at a leading site, with the cost zero split off
  have entry : ∀ I y : ℕ, zent X ((n - H - I : ℕ) : ℤ) ((I + y : ℕ) : ℤ) = X (n - H - I) (I + y) :=
    fun I y => by
      unfold zent
      rw [ite_eq_left (by omega), Int.toNat_natCast, Int.toNat_natCast]
  have cost : ∀ I y : ℕ, L ∣ I → I ≤ n - H → y ≤ w → X (n - H - I) (I + y) ≠ 0 → L ∣ y := by
    intro I y LI Im yw c
    have c' : tabX X n H y ((H : ℤ) + I) ≠ 0 := by
      unfold tabX zent
      rw [ite_eq_left (by omega), show ((n : ℤ) - (H + I)).toNat = n - H - I by omega,
        show ((H : ℤ) + I + y - H).toNat = I + y by omega]
      exact c
    exact (old_entry_on_L L_m old_on_L (by omega) c').2
  have eqn : ∀ I, L ∣ I → e ≤ I → I ≤ n - H → ∀ j : ℤ, Good j → -(e : ℤ) ≤ j → j ≤ n →
      j + I + w ≤ n + e →
      X (n - H - I) I * (tabC Y n w j - tabC Y n w (j + I))
        + ∑ y ∈ range w, X (n - H - I) (I + (y + 1))
          * (tabC Y n (w - (y + 1)) j - tabC Y n (w - (y + 1)) (j + I + (y + 1 : ℕ))) = 0 := by
    intro I LI eI Im j gj j0 j1 jI
    have := old_regular_identity (Y := Y) X_skew Y_skew X_low Y_low pol H_le L_m old_on_L w_R LI Im eI
      j0 j1 jI gj.1 gj.2
    simp only [entry] at this
    rw [sum_range_succ'] at this
    rw [add_comm]
    simpa only [Nat.add_zero, Nat.sub_zero, Nat.cast_zero, add_zero] using this
  -- the step `Q`
  have Qstep : ∀ t : ℤ, -(e : ℤ) ≤ t → t + Q ≤ n + e - w → Good t →
      tabC Y n w (t + Q) = tabC Y n w t := by
    intro t t0 t1 gt
    have LQ : L ∣ Q := L_p.trans p_Q
    have := eqn Q LQ (by omega) (by omega) t gt t0 (by omega) (by omega)
    rw [sum_eq_zero, add_zero] at this
    · exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left col_lead)).symm
    intro y hy
    have yw : y + 1 ≤ w := mem_range.1 hy
    by_cases c : X (n - H - Q) (Q + (y + 1)) = 0
    · rw [c, zero_mul]
    have py := col_period (y + 1) (by omega) (by omega) c
    have Ly := L_p.trans py
    rw [lower (y + 1) (by omega) yw Ly t (t + Q + (y + 1 : ℕ)) gt t0 (by omega) (by omega)
      (by omega) (by
        rw [show t - (t + Q + (y + 1 : ℕ)) = -((Q : ℤ) + (y + 1 : ℕ)) by ring]
        exact (dvd_add pQz (Int.natCast_dvd_natCast.2 py)).neg_right), sub_self, mul_zero]
  -- the list on the cycle of length `Q`
  set F : ℤ → K := fun t => tabC Y n w (t % Q) with hF
  have rep0 : ∀ t : ℤ, 0 ≤ t % Q := fun t => Int.emod_nonneg t QZ.ne'
  have rep1 : ∀ t : ℤ, t % Q < Q := fun t => Int.emod_lt_of_pos t QZ
  have rep : ∀ t : ℤ, (Q : ℤ) ∣ t - t % Q := fun t => Int.dvd_self_sub_emod
  have pmod : ∀ t : ℤ, (p : ℤ) ∣ t - t % Q := fun t => pQz.trans (rep t)
  have rgood : ∀ t : ℤ, Good t → Good (t % Q) := fun t g =>
    (good t (t % Q) (Lp.trans (pmod t))).1 g
  have read : ∀ t : ℤ, -(e : ℤ) ≤ t → t + w ≤ n + e → Good t → tabC Y n w t = F t := by
    intro t t0 t1 gt
    have := rep0 t
    have := rep1 t
    exact eq_of_step QZ (tabC Y n w) (-(e : ℤ)) (n + e - w) Good
      (fun s t dv => good s t ((Lp.trans pQz).trans dv)) (fun s s0 s1 gs => Qstep s s0 s1 gs)
      t0 (by omega) (by omega) (by omega) (rep t) gt
  -- the step of each active column
  have colStep : ∀ I ≤ n - H, X (n - H - I) I ≠ 0 → ∀ z, Good z → F (z + I) = F z := by
    intro I Im cI
    obtain ⟨pI, QI, IQ, -⟩ := column I Im cI
    have LI := L_p.trans pI
    have pIz : (p : ℤ) ∣ I := Int.natCast_dvd_natCast.2 pI
    set d : ℤ → K := fun z => F z - F (z + I) with hd
    set E : ℤ → K := fun z => ∑ y ∈ range w, X (n - H - I) (I + (y + 1))
      * (tabC Y n (w - (y + 1)) (z % Q)
        - tabC Y n (w - (y + 1)) (z % Q + I + (y + 1 : ℕ))) with hE
    have site : ∀ z, Good z → X (n - H - I) I * d z + E z = 0 := by
      intro z gz
      have z0 := rep0 z
      have z1 := rep1 z
      have gj := rgood z gz
      have := eqn I LI (by omega) Im (z % Q) gj (by omega) (by omega) (by omega)
      have next : tabC Y n w (z % Q + I) = F (z + I) := by
        have g' : Good (z % Q + I) := (good (z % Q) (z % Q + I)
          (by simpa using (Int.natCast_dvd_natCast.2 LI))).1 gj
        rw [read _ (by omega) (by omega) g']
        simp only [hF, Int.emod_add_emod]
      rwa [next] at this
    have same : ∀ z, Good z → Good (z + I) := fun z gz =>
      (good z (z + I) (by simpa using (Int.natCast_dvd_natCast.2 LI))).1 gz
    have Eper : ∀ z, Good z → E (z + I) = E z := by
      intro z gz
      refine sum_congr rfl fun y hy => ?_
      have yw : y + 1 ≤ w := mem_range.1 hy
      by_cases c : X (n - H - I) (I + (y + 1)) = 0
      · rw [c, zero_mul, zero_mul]
      have Ly := cost I (y + 1) LI Im yw c
      have z0 := rep0 z
      have z1 := rep1 z
      have z0' := rep0 (z + I)
      have z1' := rep1 (z + I)
      have dv : (p : ℤ) ∣ (z + I) % Q - z % Q := by
        have := dvd_add (dvd_sub pIz (pmod (z + I))) (pmod z)
        rwa [show (I : ℤ) - (z + I - (z + I) % Q) + (z - z % Q) = (z + I) % Q - z % Q by ring]
          at this
      have gj := rgood (z + I) (same z gz)
      have gs : Good ((z + I) % Q + I + (y + 1 : ℕ)) :=
        (good ((z + I) % Q) _ (by
          rw [show (z + I) % Q - ((z + I) % Q + I + (y + 1 : ℕ)) = -((I : ℤ) + (y + 1 : ℕ)) by
            ring]
          exact (dvd_add (Int.natCast_dvd_natCast.2 LI)
            (Int.natCast_dvd_natCast.2 Ly)).neg_right)).1 gj
      rw [lower (y + 1) (by omega) yw Ly _ (z % Q) gj (by omega) (by omega) (by omega)
          (by omega) dv,
        lower (y + 1) (by omega) yw Ly _ (z % Q + I + (y + 1 : ℕ)) gs (by omega) (by omega)
          (by omega) (by omega) (by
            rw [show (z + I) % Q + I + (y + 1 : ℕ) - (z % Q + I + (y + 1 : ℕ))
              = (z + I) % Q - z % Q by ring]
            exact dv)]
    have dper : ∀ z, Good z → d (z + I) = d z := by
      intro z gz
      have a := site z gz
      have b := site (z + I) (same z gz)
      rw [Eper z gz] at b
      exact mul_left_cancel₀ cI (by linear_combination b - a)
    intro z gz
    have orbit : ∀ k : ℕ, Good (z + k * I) ∧ d (z + k * I) = d z := by
      intro k
      induction k with
      | zero => simpa using gz
      | succ k ihk =>
        rw [show z + ((k + 1 : ℕ) : ℤ) * I = z + k * I + I by push_cast; ring]
        exact ⟨same _ ihk.1, (dper _ ihk.1).trans ihk.2⟩
    have tele : ∑ k ∈ range Q, d (z + k * I) = 0 := by
      have := sum_range_sub' (fun k : ℕ => F (z + k * I)) Q
      rw [show F (z + (Q : ℕ) * I) = F (z + ((0 : ℕ) : ℤ) * I) by
        simp only [hF, Int.add_mul_emod_self_left, Nat.cast_zero, zero_mul, add_zero],
        sub_self] at this
      rw [← this]
      refine sum_congr rfl fun k _ => ?_
      simp only [hd]
      rw [show z + (k : ℤ) * I + I = z + ((k + 1 : ℕ) : ℤ) * I by push_cast; ring]
    rw [sum_congr rfl fun k _ => (orbit k).2, sum_const, card_range, nsmul_eq_mul] at tele
    have := (mul_eq_zero.1 tele).resolve_left (Nat.cast_ne_zero.2 Q_pos.ne')
    exact (sub_eq_zero.1 this).symm
  -- the periods on `L` of the list on the cycle
  set S : AddSubgroup ℤ :=
    { carrier := {t | (L : ℤ) ∣ t ∧ ∀ z, Good z → F (z + t) = F z}
      zero_mem' := ⟨dvd_zero _, fun z _ => by rw [add_zero]⟩
      add_mem' := fun {s t} hs ht => ⟨dvd_add hs.1 ht.1, fun z gz => by
        have g' : Good (z + s) := (good z (z + s) (by simpa using hs.1)).1 gz
        rw [← add_assoc, ht.2 _ g', hs.2 z gz]⟩
      neg_mem' := fun {s} hs => ⟨hs.1.neg_right, fun z gz => by
        have g' : Good (z + -s) := (good z (z + -s) (by simpa using hs.1)).1 gz
        have := hs.2 _ g'
        rwa [neg_add_cancel_right, eq_comm] at this⟩ }
  have inS : ∀ I ≤ n - H, X (n - H - I) I ≠ 0 → (I : ℤ) ∈ S := fun I Im c =>
    ⟨Int.natCast_dvd_natCast.2 (L_p.trans (column I Im c).1), colStep I Im c⟩
  have mS : ((n - H : ℕ) : ℤ) ∈ S := by
    have Qm : Q ≤ n - H := by omega
    have := S.add_mem (inS Q Qm col_lead) (inS _ (by omega) (column Q Qm col_lead).2.2.2)
    rwa [show (Q : ℤ) + ((n - H - Q : ℕ) : ℤ) = ((n - H : ℕ) : ℤ) by omega] at this
  have pS : (p : ℤ) ∈ S := by
    set M := (n - H) / p with hM
    have mM : M * p = n - H := Nat.div_mul_cancel p_m
    set T : AddSubgroup ℤ := S.comap (AddMonoidHom.mulRight (p : ℤ))
    have le : AddSubgroup.closure
        {z : ZMod M | ∃ i, i < M ∧ X (n - H - i * p) (i * p) ≠ 0 ∧ (i : ZMod M) = z} ≤
          T.map (Int.castAddHom (ZMod M)) := by
      rw [AddSubgroup.closure_le]
      rintro z ⟨i, iM, c, rfl⟩
      refine ⟨(i : ℤ), ?_, by simp⟩
      change (i : ℤ) * (p : ℤ) ∈ S
      rw [← Nat.cast_mul]
      exact inS _ (mM ▸ Nat.mul_le_mul_right p iM.le) c
    have one : (1 : ZMod M) ∈ T.map (Int.castAddHom (ZMod M)) :=
      le (col_gen.symm ▸ AddSubgroup.mem_top _)
    obtain ⟨k, hk, k1⟩ := one
    have : (M : ℤ) ∣ 1 - k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, sub_eq_zero]
      exact k1.symm
    obtain ⟨t, ht⟩ := this
    have key : (p : ℤ) = k * p + t • ((n - H : ℕ) : ℤ) := by
      rw [← mM, Nat.cast_mul, smul_eq_mul]
      linear_combination (p : ℤ) * ht
    rw [key]
    exact S.add_mem hk (S.zsmul_mem mS t)
  intro x y x0 x1 y0 y1 dv s1 s2
  have gx : Good x := ⟨s1, s2⟩
  have gy : Good y := (good x y (Lp.trans dv)).1 gx
  rw [read x x0 x1 gx, read y y0 y1 gy]
  have mem : x - y ∈ S := by
    obtain ⟨k, hk⟩ := dv
    rw [hk, mul_comm]
    exact S.zsmul_mem pS k
  have := mem.2 y gy
  rwa [add_sub_cancel] at this

/-- The older regular periods as the step `p` of `eq:first-lower-data`, off the class `-w`. -/
theorem older_safe_step [CharZero K] {X Y : ℕ → ℕ → K} {n e a H Q L p : ℕ}
    (X_skew : ∀ u v, X u v = -X v u) (Y_skew : ∀ u v, Y u v = -Y v u)
    (X_low : ∀ u v, u + v < n - H → X u v = 0) (Y_low : ∀ u v, u + v < n → Y u v = 0)
    (pol : ∀ α ≤ n + e, ∀ β ≤ n + e, ∀ γ ≤ n + e,
      (∑ s ∈ range (β + 1), X α s * Y (β - s) γ + ∑ s ∈ range (α + 1), X s β * Y γ (α - s))
        + (∑ s ∈ range (γ + 1), X β s * Y (γ - s) α + ∑ s ∈ range (β + 1), X s γ * Y α (β - s))
        + (∑ s ∈ range (α + 1), X γ s * Y (α - s) β
          + ∑ s ∈ range (γ + 1), X s α * Y β (γ - s)) = 0)
    (H_le : H ≤ n) (L_p : L ∣ p) (p_m : p ∣ n - H) (p_Q : p ∣ Q) (Q_pos : 0 < Q)
    (m_big : 2 * Q + p ≤ n - H) (a_le : a ≤ e) (e_lt : e < p)
    (old_on_L : ∀ u v, X u v ≠ 0 → u + v < n + a → L ∣ u ∧ L ∣ v)
    (col_low : ∀ u < Q, X (n - H - u) u = 0) (col_lead : X (n - H - Q) Q ≠ 0)
    (col_supp : ∀ u, X (n - H - u) u ≠ 0 → p ∣ u)
    (col_period : ∀ y, 0 < y → y < H + a → X (n - H - Q) (Q + y) ≠ 0 → p ∣ y)
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / p) | ∃ i, i < (n - H) / p ∧ X (n - H - i * p) (i * p) ≠ 0 ∧
        (i : ZMod ((n - H) / p)) = z} = ⊤) :
    ∀ w < H + a, ∀ s : ℤ, -(e : ℤ) ≤ s → s + p + w ≤ n + e → ¬(L : ℤ) ∣ s - H →
      ¬(L : ℤ) ∣ w + s → tabC Y n w (s + p) = tabC Y n w s := by
  intro w hw s s0 s1 ss sw
  exact (older_safe_period X_skew Y_skew X_low Y_low pol H_le L_p p_m p_Q Q_pos m_big a_le e_lt
    old_on_L col_low col_lead col_supp col_period col_gen w hw s (s + p) s0 (by omega) (by omega)
    (by omega) (by simp) ss sw).symm

end SkewExistenceAyb.OriginalStop
