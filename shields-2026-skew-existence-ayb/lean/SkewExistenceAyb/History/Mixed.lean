/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Age
import SkewExistenceAyb.Algebra.SkewSums
import SkewExistenceAyb.History.Linked

/-!
# `subsec:cutoff-selection`: the linked equations on the mixed lists

`A j y = A_{a+j, y}` and `V v` is the table `V_v` on the positive indices `[max 1 (v+H), R]`,
`H = H₀`, `R = a + W` with `W < P`.  From the mixed form of `eq:cutoff-sum` every table has period
`P` and every term of every equation vanishes on the whole `P`-cycle of its partner
(`mixed_lists`).  The value `V 0 0` of a zero landing is arbitrary: the two multipliers there are
skew mates.

The steps: the rows of the last `P` sites by `lem:skew-sums`; the other inactive rows; the active
rows off `P ℤ`; and on `P ℤ` the pure equations, by `lem:age`.
-/

namespace SkewExistenceAyb.History

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- A sum over `p` consecutive values of a `p`-periodic function is invariant under translation. -/
theorem sum_range_periodic_shift {M : Type*} [AddCommGroup M] (f : ℤ → M) (p : ℕ)
    (per : Function.Periodic f (p : ℤ)) (x c : ℤ) :
    ∑ m ∈ range p, f (x + m + c) = ∑ m ∈ range p, f (x + m) := by
  have one : ∀ t : ℤ, ∑ m ∈ range p, f (t + 1 + m) = ∑ m ∈ range p, f (t + m) := by
    intro t
    have l := sum_range_succ' (fun m : ℕ => f (t + m)) p
    have r := sum_range_succ (fun m : ℕ => f (t + m)) p
    rw [r, Nat.cast_zero, add_zero, per t] at l
    refine (sum_congr rfl fun m _ => ?_).trans (add_right_cancel l).symm
    rw [Nat.cast_add, Nat.cast_one]
    ring_nf
  have all : ∀ c : ℤ, ∑ m ∈ range p, f (x + c + m) = ∑ m ∈ range p, f (x + m) := by
    intro c
    induction c using Int.induction_on with
    | zero => rw [add_zero]
    | succ n ih => rw [← add_assoc, one, ih]
    | pred n ih =>
      rw [← ih, ← one (x + (-n - 1))]
      refine sum_congr rfl fun m _ => ?_
      ring_nf
  rw [← all c]
  exact sum_congr rfl fun m _ => by ring_nf

/-- **Products separate.**  `V v`, `v < w`, of period `P`, all of whose products at levels below
`w` vanish: if the sum of the later terms at `w` vanishes on a full cycle at the site `y`, every
such term vanishes. -/
theorem separate_terms {a P w : ℕ} (P0 : 0 < P) (A : ℕ → ℕ → K) (V : ℕ → ℤ → K)
    (per : ∀ v < w, Function.Periodic (V v) (P : ℤ))
    (terms : ∀ n < w, ∀ j, 0 < j → j ≤ n → ∀ (y : ℕ) (x : ℤ),
      A j y * (V (n - j) x - V (n - j) (x + y - a - j)) = 0) (y : ℕ)
    (sum : ∀ x : ℤ, ∑ j ∈ Ico 1 (w + 1),
      A j y * (V (w - j) x - V (w - j) (x + y - a - j)) = 0) :
    ∀ j, 0 < j → j ≤ w → ∀ x : ℤ, A j y * (V (w - j) x - V (w - j) (x + y - a - j)) = 0 := by
  intro j j0 jw x
  have : NeZero P := ⟨P0.ne'⟩
  have red : ∀ v < w, ∀ z : ℤ, V v (((z : ZMod P)).val : ℤ) = V v z := by
    intro v vw z
    have p := (per v vw).sub_int_mul_eq (x := z) (z / P)
    rw [Int.cast_id] at p
    rw [ZMod.val_intCast, ← p, Int.emod_def, mul_comm]
  set c : ℕ → K := fun j => if j = 0 then 0 else A j y with hc
  set s : ℕ → ZMod P := fun j => (((y : ℤ) - a - j : ℤ) : ZMod P) with hs
  set F : ℕ → ZMod P → K := fun v z => if v < w then V v (z.val : ℤ) else 0 with hF
  have term : ∀ j v, v < w → ∀ z : ℤ, F v ((z : ZMod P) + s j) - F v (z : ZMod P)
      = V v (z + y - a - j) - V v z := by
    intro j v vw z
    simp only [hF, hs, ite_eq_left vw]
    rw [← Int.cast_add, red v vw, red v vw, show z + ((y : ℤ) - a - j) = z + y - a - j by ring]
  have key := mul_diff_eq_zero c s F w (fun n nw => ⟨0, fun z => ?_⟩) (a := j) (b := w - j)
    (by omega) ((x : ℤ) : ZMod P)
  · rw [term j (w - j) (by omega), hc] at key
    simp only [ite_eq_right (show j ≠ 0 by omega)] at key
    linear_combination -key
  obtain ⟨z', rfl⟩ := ZMod.intCast_surjective z
  rcases eq_or_lt_of_le nw with rfl | nw
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, range_eq_Ico,
      sum_eq_sum_Ico_succ_bot (by omega), zero_add]
    simp only [hc, ite_true, zero_mul, zero_add]
    rw [← neg_eq_zero, ← sum_neg_distrib]
    refine Eq.trans (sum_congr rfl fun i hi => ?_) (sum z')
    have := mem_Ico.1 hi
    rw [ite_eq_right (show i ≠ 0 by omega), term i (n - i) (by omega)]
    ring
  refine sum_eq_zero fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  by_cases p0 : p.1 = 0
  · rw [hc]
    simp only [ite_eq_left p0, zero_mul]
  rw [term p.1 p.2 (by omega), hc]
  simp only [ite_eq_right p0]
  have e := terms n nw p.1 (by omega) (by omega) y z'
  rw [show n - p.1 = p.2 by omega] at e
  linear_combination -e

/-- The hypotheses of the linked equations on the mixed lists. -/
structure MixedLists (a q P R W H l : ℕ) (A : ℕ → ℕ → K) (V : ℕ → ℤ → K) : Prop where
  P_pos : 0 < P
  q_pos : 0 < q
  P_dvd : P ∣ q
  P_dvd_a : P ∣ a
  large : 2 * q + P ≤ a
  total : a + W = R
  W_lt : W < P
  H_le : H ≤ 1
  l_ge : R ≤ l + 1
  /-- A multiplier sits at a proper site of its score. -/
  sites : ∀ j y, A j y ≠ 0 → 0 < y ∧ y < a + j
  /-- Each score is skew. -/
  skew : ∀ j y, 0 < y → y < a + j → A j (a + j - y) = -A j y
  /-- The leading sites are on `P ℤ`. -/
  lead_dvd : ∀ y, A 0 y ≠ 0 → P ∣ y
  anchor : A 0 (a - q) ≠ 0
  anchor_only : ∀ j, 0 < j → j < P → A j (a - q) = 0
  repeats : ∀ y, 0 < y → y < q → A 0 y ≠ 0 → A 0 (y + q) ≠ 0
  generate : ∀ f : ℤ → K, Function.Periodic f (q : ℤ) →
    (∀ y, q ≤ y → A 0 y ≠ 0 → Function.Periodic f ((a : ℤ) - y)) → Function.Periodic f (P : ℤ)
  /-- The leading sites generate `ℤ / (a/P)` after division by `P`. -/
  generate_div : AddSubgroup.closure
    {z : ZMod (a / P) | ∃ i, i < a / P ∧ A 0 (i * P) ≠ 0 ∧ (i : ZMod (a / P)) = z} = ⊤
  /-- The mixed form of `eq:cutoff-sum` on its ranges. -/
  equation : ∀ w ≤ W, ∀ i y : ℕ, 1 ≤ i → i ≤ R → 1 ≤ y → y ≤ R → a + w + H ≤ i + y →
    i + y ≤ a + w + l →
    ∑ j ∈ range (w + 1),
      (A j y * (V (w - j) i - V (w - j) ((i : ℤ) + y - a - j))
        + A j i * (V (w - j) y - V (w - j) ((y : ℤ) + i - a - j))) = 0

/-- The `P`-periodic extension of the positive table `v`. -/
def mixedExt (V : ℕ → ℤ → K) (H P v : ℕ) (x : ℤ) : K :=
  V v ((max 1 (v + H) : ℕ) + (x - (max 1 (v + H) : ℕ)) % P)

omit [Field K] [CharZero K] in
theorem mixedExt_periodic (V : ℕ → ℤ → K) (H P v : ℕ) :
    Function.Periodic (mixedExt V H P v) (P : ℤ) := fun x => by
  unfold mixedExt
  rw [show x + P - (max 1 (v + H) : ℕ) = x - (max 1 (v + H) : ℕ) + P by ring,
    Int.add_emod_right]

private theorem mixed_step {a q P R W H l : ℕ} {A : ℕ → ℕ → K} {V : ℕ → ℤ → K}
    (h : MixedLists a q P R W H l A V) (w : ℕ) (wW : w ≤ W)
    (ih : ∀ v < w, (∀ i : ℕ, max 1 (v + H) ≤ i → i ≤ R → mixedExt V H P v i = V v i) ∧
      ∀ j ≤ v, ∀ (y : ℕ) (x : ℤ), A j y * (mixedExt V H P (v - j) x
        - mixedExt V H P (v - j) (x + y - a - j)) = 0) :
    (∀ i : ℕ, max 1 (w + H) ≤ i → i ≤ R → mixedExt V H P w i = V w i) ∧
      ∀ j ≤ w, ∀ (y : ℕ) (x : ℤ), A j y * (mixedExt V H P (w - j) x
        - mixedExt V H P (w - j) (x + y - a - j)) = 0 := by
  have P0 := h.P_pos
  have q0 := h.q_pos
  have large := h.large
  have total := h.total
  have WP := h.W_lt
  have H1 := h.H_le
  have lge := h.l_ge
  have Pq : P ≤ q := Nat.le_of_dvd q0 h.P_dvd
  have Pa := h.P_dvd_a
  obtain ⟨E, hE⟩ : ∃ E, E = mixedExt V H P := ⟨_, rfl⟩
  have EP : ∀ v, Function.Periodic (E v) (P : ℤ) := fun v => hE ▸ mixedExt_periodic V H P v
  have agree : ∀ v < w, ∀ i : ℤ, (max 1 (v + H) : ℕ) ≤ i → i ≤ R → E v i = V v i := by
    intro v vw i il iu
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    exact hE ▸ (ih v vw).1 n (by omega) (by omega)
  have terms : ∀ n < w, ∀ j ≤ n, ∀ (y : ℕ) (x : ℤ),
      A j y * (E (n - j) x - E (n - j) (x + y - a - j)) = 0 := fun n nw => hE ▸ (ih n nw).2
  rw [← hE]
  set T : ℕ → ℤ → K := fun y x =>
    ∑ j ∈ Ico 1 (w + 1), A j y * (E (w - j) x - E (w - j) (x + y - a - j)) with hT
  have TP : ∀ y, Function.Periodic (T y) (P : ℤ) := fun y x => by
    refine sum_congr rfl fun j hj => ?_
    rw [show x + P + y - a - j = x + y - a - j + P by ring, EP, EP]
  -- the equation with the earlier tables in the later terms
  have eqn : ∀ i y : ℕ, 1 ≤ i → i ≤ R → 1 ≤ y → y ≤ R → a + w + H ≤ i + y →
      i + y ≤ a + w + l →
      T y i + T i y + (A 0 y * (V w i - V w ((i : ℤ) + y - a))
        + A 0 i * (V w y - V w ((y : ℤ) + i - a))) = 0 := by
    intro i y i1 iR y1 yR lo hi
    have e := h.equation w wW i y i1 iR y1 yR lo hi
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), Nat.sub_zero, Nat.cast_zero,
      sub_zero, sub_zero] at e
    have later : ∑ j ∈ Ico 1 (w + 1),
        (A j y * (V (w - j) i - V (w - j) ((i : ℤ) + y - a - j))
          + A j i * (V (w - j) y - V (w - j) ((y : ℤ) + i - a - j))) = T y i + T i y := by
      simp only [hT]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have jw := mem_Ico.1 hj
      -- a multiplier puts the other argument in the table
      have inT : ∀ s t : ℕ, 1 ≤ t → t ≤ R → a + w + H ≤ s + t → A j s ≠ 0 →
          E (w - j) t = V (w - j) t := by
        intro s t t1 tR le z
        have := (h.sites j s z).2
        exact agree _ (by omega) _ (by omega) (by omega)
      by_cases land : (1 : ℤ) ≤ (i : ℤ) + y - a - j
      · have L : E (w - j) ((i : ℤ) + y - a - j) = V (w - j) ((i : ℤ) + y - a - j) → 
            E (w - j) ((y : ℤ) + i - a - j) = V (w - j) ((y : ℤ) + i - a - j) := fun e => by
          rwa [show (y : ℤ) + i = i + y by ring]
        have first : A j y * (V (w - j) i - V (w - j) ((i : ℤ) + y - a - j))
            = A j y * (E (w - j) i - E (w - j) ((i : ℤ) + y - a - j)) := by
          by_cases z : A j y = 0
          · rw [z, zero_mul, zero_mul]
          have := (h.sites j y z).2
          rw [inT y i i1 iR (by omega) z,
            agree (w - j) (by omega) ((i : ℤ) + y - a - j) (by omega) (by omega)]
        have second : A j i * (V (w - j) y - V (w - j) ((y : ℤ) + i - a - j))
            = A j i * (E (w - j) y - E (w - j) ((y : ℤ) + i - a - j)) := by
          by_cases z : A j i = 0
          · rw [z, zero_mul, zero_mul]
          have := (h.sites j i z).2
          rw [inT i y y1 yR (by omega) z,
            agree (w - j) (by omega) ((y : ℤ) + i - a - j) (by omega) (by omega)]
        rw [first, second]
      · -- zero landing: the two multipliers are skew mates
        have jw' : j = w := by omega
        have sum : i + y = a + j := by omega
        have mate : A j i = -A j y := by
          have := h.skew j y (by omega) (by omega)
          rwa [show a + j - y = i by omega] at this
        have z0 : (i : ℤ) + y - a - j = 0 := by omega
        have z1 : (y : ℤ) + i - a - j = 0 := by omega
        rw [z0, z1, mate]
        by_cases z : A j y = 0
        · rw [z]
          ring
        have := (h.sites j y z).2
        have z' : A j i ≠ 0 := by rw [mate]; exact neg_ne_zero.2 z
        have := (h.sites j i z').2
        rw [inT y i i1 iR (by omega) z, inT i y y1 yR (by omega) z']
        ring
    rw [later] at e
    linear_combination e
  have sep := fun y (Ty : ∀ x, T y x = 0) =>
    separate_terms (a := a) P0 A E (fun v _ => EP v) (fun n nw j _ jn => terms n nw j jn) y Ty
  -- the lead vanishes off `P ℤ`
  have inactive : ∀ y, ¬P ∣ y → A 0 y = 0 := fun y ny =>
    by_contra fun z => ny (h.lead_dvd y z)
  -- the last `P` sites of the current score
  set z₀ : ℕ := a + w + 1 - P with hz₀
  have blockA0 : ∀ y, z₀ ≤ y → y ≤ a + w → A 0 y = 0 := by
    intro y yl yu
    by_contra z
    have ya := (h.sites 0 y z).2
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub Pa (h.lead_dvd y z))
    omega
  have block : ∀ y, z₀ ≤ y → y ≤ a + w → ∀ j, 0 < j → j ≤ w → ∀ x : ℤ,
      A j y * (E (w - j) x - E (w - j) (x + y - a - j)) = 0 := by
    have : NeZero P := ⟨P0.ne'⟩
    set rp : ZMod P → ℕ := fun r => z₀ + (r - (z₀ : ZMod P)).val with hrp
    have rpr : ∀ r, z₀ ≤ rp r ∧ rp r ≤ a + w := fun r => by
      have := ZMod.val_lt (r - (z₀ : ZMod P))
      simp only [hrp]
      omega
    have rpc : ∀ r, ((rp r : ℕ) : ZMod P) = r := fun r => by
      simp only [hrp]
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have red : ∀ v, ∀ z : ℤ, E v (((z : ZMod P)).val : ℤ) = E v z := by
      intro v z
      have p := (EP v).sub_int_mul_eq (x := z) (z / P)
      rw [Int.cast_id] at p
      rw [ZMod.val_intCast, ← p, Int.emod_def, mul_comm]
    have redn : ∀ v (n : ℕ), E v (((n : ZMod P)).val : ℤ) = E v n := fun v n => by
      rw [← red v (n : ℤ), Int.cast_natCast]
    set α : Fin (w + 1) → ZMod P → K := fun j r => A j (rp r) with hα
    set F : Fin (w + 1) → ZMod P → K := fun j z => E (w - j) (z.val : ℤ) with hF
    set c : Fin (w + 1) → ZMod P := fun j => -(a : ZMod P) - (j.val : ℕ) with hc
    -- the difference matrices are the terms
    have D : ∀ (j : Fin (w + 1)) (r s : ZMod P), diffMatrix (α j) (F j) (c j) r s
        = -(A j (rp r) * (E (w - j) (rp s) - E (w - j) ((rp s : ℤ) + rp r - a - j))) := by
      intro j r s
      have e1 : s + r + c j = (((rp s : ℤ) + rp r - a - j.val : ℤ) : ZMod P) := by
        simp only [hc]
        push_cast
        rw [rpc, rpc]
        ring
      have e2 : F j s = E (w - j) (rp s) := by
        simp only [hF]
        rw [← redn (w - j) (rp s), rpc]
      have e3 : F j (s + r + c j) = E (w - j) ((rp s : ℤ) + rp r - a - j.val) := by
        simp only [hF]
        rw [e1, red]
      rw [diffMatrix, e2, e3]
      ring
    have full : ∀ y s : ℕ, A 0 y = 0 → ∑ j : Fin (w + 1),
        A j y * (E (w - j) s - E (w - j) ((s : ℤ) + y - a - j.val)) = T y s := by
      intro y s y0
      rw [Fin.sum_univ_eq_sum_range
        (fun j => A j y * (E (w - j) s - E (w - j) ((s : ℤ) + y - a - j))), range_eq_Ico,
        sum_eq_sum_Ico_succ_bot (by omega), y0, zero_mul, zero_add]
    set ε : ZMod P := ((a + w : ℕ) : ZMod P) with hε
    have hskew : ∀ r s, (r, s) ≠ (ε, ε) → ∑ j, (diffMatrix (α j) (F j) (c j) r s
        + diffMatrix (α j) (F j) (c j) s r) = 0 := by
      intro r s ne
      obtain ⟨rl, ru⟩ := rpr r
      obtain ⟨sl, su⟩ := rpr s
      have corner : rp r + rp s < 2 * (a + w) := by
        by_contra big
        have er : rp r = a + w := by omega
        have es : rp s = a + w := by omega
        refine ne (Prod.ext ?_ ?_)
        · change r = ε
          rw [← rpc r, er]
        · change s = ε
          rw [← rpc s, es]
      have e := eqn (rp s) (rp r) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      rw [blockA0 _ rl ru, blockA0 _ sl su, zero_mul, zero_mul, add_zero, add_zero] at e
      rw [sum_add_distrib]
      simp only [D]
      rw [sum_neg_distrib, sum_neg_distrib, full _ _ (blockA0 _ rl ru),
        full _ _ (blockA0 _ sl su), ← neg_add, e, neg_zero]
    have hinv : ∀ u v : Fin (w + 1), u < v → ∀ s ∈ shiftGroup (α u) (c u), ∀ i j,
        diffMatrix (α v) (F v) (c v) i (j + s) = diffMatrix (α v) (F v) (c v) i j := by
      intro u v uv s hs i j
      have uv' : u.val < v.val := uv
      have vlt := v.isLt
      have per : ∀ s ∈ shiftGroup (α u) (c u), ∀ z, F v (z + s) = F v z := by
        intro s hs
        induction hs using AddSubgroup.closure_induction with
        | mem s hs =>
          obtain ⟨r, hr, rfl⟩ := hs
          intro z
          have u0 : 0 < u.val := by
            rcases Nat.eq_zero_or_pos u.val with h0 | h0
            · obtain ⟨rl, ru⟩ := rpr r
              exact absurd (show α u r = 0 by
                simp only [hα, h0]; exact blockA0 _ rl ru) hr
            · exact h0
          obtain ⟨t, rfl⟩ := ZMod.intCast_surjective z
          have e := (mul_eq_zero.1 (terms (w - v + u) (by omega) u (by omega) (rp r)
            t)).resolve_left
            hr
          rw [show w - v.val + u.val - u.val = w - v.val by omega] at e
          have e1 : (t : ZMod P) + (r + c u)
              = ((t + rp r - a - u.val : ℤ) : ZMod P) := by
            simp only [hc]
            push_cast
            rw [rpc]
            ring
          simp only [hF]
          rw [e1, red, red]
          exact (sub_eq_zero.1 e).symm
        | zero => intro z; rw [add_zero]
        | add s t _ _ hs ht => intro z; rw [← add_assoc, ht, hs]
        | neg s _ hs => intro z; rw [← hs (z + -s), neg_add_cancel_right]
      rw [diffMatrix, diffMatrix,
        show j + s + i + c v = j + i + c v + s by ring, per s hs, per s hs]
    have zero := skew_sum_eq_zero α F c ε hskew hinv
    intro y yl yu j j0 jw x
    have ry : rp (y : ZMod P) = y := by
      simp only [hrp]
      rw [← Nat.cast_sub yl, ZMod.val_natCast_of_lt (by omega)]
      omega
    have e := zero ⟨j, by omega⟩ (y : ZMod P) (x : ZMod P)
    have e1 : (x : ZMod P) + (y : ZMod P) + c ⟨j, by omega⟩
        = ((x + y - a - j : ℤ) : ZMod P) := by
      simp only [hc]
      push_cast
      ring
    rw [diffMatrix, e1] at e
    simp only [hα, hF, ry, red] at e
    linear_combination -e
  -- the transposed later sum at a cleared site
  have cleared : ∀ i y : ℕ, (∀ j, 0 < j → j ≤ w → ∀ x : ℤ,
      A j i * (E (w - j) x - E (w - j) (x + i - a - j)) = 0) → T i y = 0 := fun i y c =>
    sum_eq_zero fun j hj => by
      have := mem_Ico.1 hj
      exact c j (by omega) (by omega) y
  -- the other inactive rows, from `P` on
  have large_inactive : ∀ y, A 0 y = 0 → P ≤ y → y < a + w → ∀ x, T y x = 0 := by
    intro y y0 Py yw
    have window : ∀ i : ℤ, (z₀ : ℤ) ≤ i → i < z₀ + P - 1 + 1 → T y i = 0 := by
      intro i il iu
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      have e := eqn n y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [y0, blockA0 n (by omega) (by omega), zero_mul, zero_mul, add_zero, add_zero,
        cleared n y (block n (by omega) (by omega)), add_zero] at e
      exact e
    intro x
    obtain ⟨m, m0, m1, em⟩ : ∃ m : ℤ, (z₀ : ℤ) ≤ m ∧ m < z₀ + P ∧ T y m = T y x := by
      have p0' : (0 : ℤ) < P := by exact_mod_cast P0
      have a0 := Int.emod_nonneg (x - z₀) p0'.ne'
      have a1 := Int.emod_lt_of_pos (x - z₀) p0'
      refine ⟨z₀ + (x - z₀) % P, by omega, by omega, ?_⟩
      have p := (TP y).sub_int_mul_eq (x := x) ((x - z₀) / P)
      rw [Int.cast_id] at p
      rw [← p]
      congr 1
      have := Int.emod_add_mul_ediv (x - z₀) P
      linear_combination this
    rw [← em]
    exact window m m0 (by omega)
  -- the small inactive rows
  have small_inactive : ∀ y, 0 < y → y < P → ∀ x, T y x = 0 := by
    intro y y0 yP
    have Ay : A 0 y = 0 := inactive y fun c => by
      have := Nat.le_of_dvd y0 c
      omega
    have each : ∀ j ∈ Ico 1 (w + 1), A j y ≠ 0 →
        (∀ x : ℤ, E (w - j) x - E (w - j) (x + y - a - j) = 0)
          ∨ Function.Periodic (E (w - j)) (y : ℤ) := by
      intro j hj z
      have jw := mem_Ico.1 hj
      by_cases yj : y = j
      · refine Or.inl fun x => sub_eq_zero.2 ?_
        obtain ⟨m, hm⟩ := Pa
        have p := (EP (w - j)).sub_int_mul_eq (x := x) m
        rw [Int.cast_id] at p
        rw [← p]
        congr 1
        rw [yj, hm]
        push_cast
        ring
      refine Or.inr fun t => ?_
      have sy := h.sites j y z
      have z' : A j (a + j - y) ≠ 0 := by
        rw [h.skew j y y0 sy.2]
        exact neg_ne_zero.2 z
      have ndvd : ¬P ∣ a + j - y := by
        intro c
        have d : (P : ℤ) ∣ (j : ℤ) - y := by
          have c' : (P : ℤ) ∣ ((a + j - y : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 c
          have := Int.dvd_sub c' (Int.natCast_dvd_natCast.2 Pa)
          rwa [Nat.cast_sub (by omega), Nat.cast_add,
            show (a : ℤ) + j - y - a = j - y by ring] at this
        have := Int.eq_zero_of_abs_lt_dvd d (by
          rw [abs_lt]
          omega)
        omega
      have T' := large_inactive (a + j - y) (inactive _ ndvd) (by omega) (by omega)
      have e := sep (a + j - y) T' j (by omega) (by omega) (t + y)
      rw [show t + y + ((a + j - y : ℕ) : ℤ) - a - j = t by
        rw [Nat.cast_sub (by omega)]; push_cast; ring] at e
      exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left z')
    -- `T y` has period `y` and zero sum over it
    have Ty : Function.Periodic (T y) (y : ℤ) := fun x => by
      refine sum_congr rfl fun j hj => ?_
      by_cases z : A j y = 0
      · rw [z, zero_mul, zero_mul]
      rcases each j hj z with e | e
      · rw [e, e]
      · rw [show x + y + y - a - j = x + y - a - j + y by ring, e, e]
    have Tsum : ∀ x : ℤ, ∑ m ∈ range y, T y (x + m) = 0 := fun x => by
      simp only [hT]
      rw [sum_comm]
      refine sum_eq_zero fun j hj => ?_
      rw [← mul_sum]
      by_cases z : A j y = 0
      · rw [z, zero_mul]
      rcases each j hj z with e | e
      · exact mul_eq_zero_of_right _ (sum_eq_zero fun m _ => e (x + m))
      rw [sum_sub_distrib,
        sum_congr rfl (fun m _ => by
          rw [show x + m + y - a - j = x + m + ((y : ℤ) - a - j) by ring] :
          ∀ m ∈ range y, E (w - j) (x + m + y - a - j)
            = E (w - j) (x + m + ((y : ℤ) - a - j))),
        sum_range_periodic_shift _ y e, sub_self, mul_zero]
    refine eq_zero_of_periodic_window (T y) y y0 Ty Tsum ((a : ℤ) + w + 1 - y)
      fun i il iu => ?_
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have e := eqn n y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [Ay, blockA0 n (by omega) (by omega), zero_mul, zero_mul, add_zero, add_zero,
      cleared n y (block n (by omega) (by omega)), add_zero] at e
    exact e
  have all_inactive : ∀ y, A 0 y = 0 → 0 < y → y < a + w → ∀ x, T y x = 0 := by
    intro y Ay y0 yw
    by_cases c : P ≤ y
    · exact large_inactive y Ay c yw
    · exact small_inactive y y0 (by omega)
  -- the transposed later sum at an inactive argument
  have trans : ∀ i y : ℕ, 0 < i → A 0 i = 0 → T i y = 0 := by
    intro i y i0 Ai
    by_cases c : i < a + w
    · exact all_inactive i Ai i0 c y
    refine sum_eq_zero fun j hj => ?_
    have := mem_Ico.1 hj
    have z : A j i = 0 := by_contra fun z => by
      have := (h.sites j i z).2
      omega
    rw [z, zero_mul]
  set lo : ℕ := max 1 (w + H) with hlo
  -- the anchor, off `P ℤ`
  have anchorT : ∀ x : ℤ, T (a - q) x = 0 := fun x => by
    refine sum_eq_zero fun j hj => ?_
    have := mem_Ico.1 hj
    rw [h.anchor_only j (by omega) (by omega), zero_mul]
  obtain ⟨f, hf⟩ : ∃ f : ℤ → K, f = fun x => if (P : ℤ) ∣ x then 0 else V w x := ⟨_, rfl⟩
  have Pqz : (P : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.2 h.P_dvd
  have qstep : ∀ i : ℤ, (lo : ℤ) + q ≤ i → i ≤ R → f i = f (i - q) := by
    intro i il iu
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    simp only [hf, dvd_sub_left Pqz]
    split_ifs with d
    · rfl
    have nd : ¬P ∣ n := fun c => d (Int.natCast_dvd_natCast.2 c)
    have e := eqn n (a - q) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [anchorT, trans n _ (by omega) (inactive n nd), inactive n nd, zero_mul, add_zero,
      zero_add,
      show (n : ℤ) + ((a - q : ℕ) : ℤ) - a = n - q by
        rw [Nat.cast_sub (by omega)]; ring] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 ((add_zero _).symm.trans e)).resolve_left h.anchor)
  obtain ⟨g, gq, gf⟩ := exists_periodic_extension f q q0 lo R qstep
  -- the equation of an active site, off `P ℤ`
  have active_eq : ∀ y, A 0 y ≠ 0 → ∀ n : ℕ, lo + (a - y) ≤ n → n ≤ R → ¬P ∣ n →
      A 0 y * (g n - g ((n : ℤ) - ((a : ℤ) - y))) + T y n = 0 := by
    intro y ay n nl nR nd
    obtain ⟨y0, ya⟩ := h.sites 0 y ay
    have Pc : (P : ℤ) ∣ (a : ℤ) - y :=
      Int.dvd_sub (Int.natCast_dvd_natCast.2 Pa) (Int.natCast_dvd_natCast.2 (h.lead_dvd y ay))
    have d : ¬(P : ℤ) ∣ n := fun c => nd (Int.natCast_dvd_natCast.1 c)
    have e := eqn n y (by omega) nR y0 (by omega) (by omega) (by omega)
    rw [trans n _ (by omega) (inactive n nd), inactive n nd, zero_mul, add_zero, add_zero,
      show (n : ℤ) + y - a = n - ((a : ℤ) - y) by ring] at e
    have d' : ¬(P : ℤ) ∣ (n : ℤ) - ((a : ℤ) - y) := by rwa [dvd_sub_left Pc]
    rw [gf n (by omega) (by omega), gf _ (by omega) (by omega), hf]
    simp only [ite_eq_right d, ite_eq_right d']
    linear_combination e
  have big : ∀ y, q ≤ y → A 0 y ≠ 0 → Function.Periodic g ((a : ℤ) - y) := by
    intro y qy ay
    obtain ⟨y0, ya⟩ := h.sites 0 y ay
    have Pc : (P : ℤ) ∣ (a : ℤ) - y :=
      Int.dvd_sub (Int.natCast_dvd_natCast.2 Pa) (Int.natCast_dvd_natCast.2 (h.lead_dvd y ay))
    set c : ℤ := (a : ℤ) - y with hc
    obtain ⟨T', hT'⟩ : ∃ T' : ℤ → K, T' = fun x => if (P : ℤ) ∣ x then 0 else T y x := ⟨_, rfl⟩
    have T'c : Function.Periodic T' c := fun x => by
      obtain ⟨m, hm⟩ := Pc
      have p := (TP y).int_mul m x
      rw [Int.cast_id, show m * (P : ℤ) = c by rw [hm, mul_comm]] at p
      simp only [hT', dvd_add_left (show (P : ℤ) ∣ c from ⟨m, hm⟩), p]
    set F : ℤ → K := fun x => A 0 y * (g x - g (x - c)) + T' x with hF
    have Fq : Function.Periodic F (q : ℤ) := fun x => by
      have T'q : T' (x + q) = T' x := by
        obtain ⟨m, hm⟩ := h.P_dvd
        have p := (TP y).nat_mul m x
        rw [show (m : ℤ) * P = q by rw [hm]; push_cast; ring] at p
        simp only [hT', dvd_add_left Pqz, p]
      simp only [hF]
      rw [show x + q - c = x - c + q by ring, gq, gq, T'q]
    have Fwin : ∀ i : ℤ, (lo : ℤ) + c ≤ i → i < lo + c + q → F i = 0 := by
      intro i il iu
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      simp only [hF, hT']
      split_ifs with d
      · have d' : (P : ℤ) ∣ (n : ℤ) - c := Int.dvd_sub d Pc
        rw [gf n (by omega) (by omega), gf _ (by omega) (by omega), hf]
        simp only [ite_eq_left d, ite_eq_left d', sub_self, mul_zero, add_zero]
      · have nd : ¬P ∣ n := fun c => d (Int.natCast_dvd_natCast.2 c)
        exact active_eq y ay n (by omega) (by omega) nd
    have F0 : ∀ x, F x = 0 := by
      intro x
      have q0' : (0 : ℤ) < q := by exact_mod_cast q0
      have a0 := Int.emod_nonneg (x - (lo + c)) q0'.ne'
      have a1 := Int.emod_lt_of_pos (x - (lo + c)) q0'
      have p := Fq.sub_int_mul_eq (x := x) ((x - (lo + c)) / q)
      rw [Int.cast_id, show x - (x - (lo + c)) / q * q = lo + c + (x - (lo + c)) % q by
        have := Int.emod_add_mul_ediv (x - (lo + c)) q
        linear_combination -this] at p
      rw [← p]
      exact Fwin _ (by omega) (by omega)
    have T'0 : ∀ x, T' x = 0 := by
      intro x
      have total : ∑ m ∈ range q, F (x + m * c) = 0 := sum_eq_zero fun m _ => F0 _
      have tel : ∑ m ∈ range q, (g (x + m * c) - g (x + m * c - c)) = 0 := by
        have s := sum_range_sub (fun m : ℕ => g (x + m * c - c)) q
        rw [Nat.cast_zero, zero_mul, add_zero] at s
        rw [show g (x + (q : ℤ) * c - c) = g (x - c) by
          have p := gq.int_mul c (x - c)
          rw [Int.cast_id] at p
          rw [← p]
          congr 1
          ring, sub_self] at s
        refine (sum_congr rfl fun m _ => ?_).trans s
        congr 2
        push_cast
        ring
      have con : ∑ m ∈ range q, T' (x + m * c) = q * T' x := by
        rw [sum_congr rfl fun m _ => T'c.nat_mul m x, sum_const, card_range, nsmul_eq_mul]
      simp only [hF] at total
      rw [sum_add_distrib, ← mul_sum, tel, mul_zero, zero_add, con] at total
      exact (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 q0.ne')
    intro x
    have e := F0 (x + c)
    simp only [hF] at e
    rw [T'0, add_zero, add_sub_cancel_right] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left ay)
  have gP : Function.Periodic g (P : ℤ) := h.generate g gq big
  -- the later sums of the active sites vanish
  have active : ∀ y, A 0 y ≠ 0 → ∀ x, T y x = 0 := by
    intro y ay
    obtain ⟨y0, ya⟩ := h.sites 0 y ay
    have Py : P ≤ y := Nat.le_of_dvd y0 (h.lead_dvd y ay)
    have Pc : (P : ℤ) ∣ (a : ℤ) - y :=
      Int.dvd_sub (Int.natCast_dvd_natCast.2 Pa) (Int.natCast_dvd_natCast.2 (h.lead_dvd y ay))
    have off : ∀ x : ℤ, ¬(P : ℤ) ∣ x → T y x = 0 := by
      intro x nd
      have p0' : (0 : ℤ) < P := by exact_mod_cast P0
      have a0 := Int.emod_nonneg (x - (lo + (a - y : ℕ))) p0'.ne'
      have a1 := Int.emod_lt_of_pos (x - (lo + (a - y : ℕ))) p0'
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = x - (x - (lo + (a - y : ℕ))) / P * P := by
        refine ⟨(x - (x - (lo + (a - y : ℕ))) / P * P).toNat, Int.toNat_of_nonneg ?_⟩
        have := Int.emod_add_mul_ediv (x - (lo + (a - y : ℕ))) P
        rw [mul_comm] at this
        omega
      have nm : (n : ℤ) = lo + (a - y : ℕ) + (x - (lo + (a - y : ℕ))) % P := by
        have := Int.emod_add_mul_ediv (x - (lo + (a - y : ℕ))) P
        linear_combination hn - this
      have nd' : ¬P ∣ n := fun c => nd (by
        have c' : (P : ℤ) ∣ n := Int.natCast_dvd_natCast.2 c
        rw [hn] at c'
        exact (dvd_sub_left (dvd_mul_left _ _)).1 c')
      have e := active_eq y ay n (by omega) (by omega) nd'
      have per : g ((n : ℤ) - ((a : ℤ) - y)) = g n := by
        obtain ⟨m, hm⟩ := Pc
        have p := gP.sub_int_mul_eq (x := (n : ℤ)) m
        rwa [Int.cast_id, show m * (P : ℤ) = (a : ℤ) - y by rw [hm, mul_comm]] at p
      rw [per, sub_self, mul_zero, zero_add] at e
      have p := (TP y).sub_int_mul_eq (x := x) ((x - (lo + (a - y : ℕ))) / P)
      rw [Int.cast_id, ← hn] at p
      rw [← p]
      exact e
    intro x
    by_cases d : (P : ℤ) ∣ x
    swap
    · exact off x d
    have sum : ∑ m ∈ range P, T y (x + m) = 0 := by
      simp only [hT]
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      rw [← mul_sum, sum_sub_distrib,
        sum_congr rfl (fun m _ => by
          rw [show x + m + y - a - j = x + m + ((y : ℤ) - a - j) by ring] :
          ∀ m ∈ range P, E (w - j) (x + m + y - a - j)
            = E (w - j) (x + m + ((y : ℤ) - a - j))),
        sum_range_periodic_shift _ P (EP _), sub_self, mul_zero]
    rw [sum_eq_single 0 (fun m hm m0 => off _ fun c => ?_)
      (fun c => absurd (mem_range.2 P0) c), Nat.cast_zero, add_zero] at sum
    · exact sum
    have c' : (P : ℤ) ∣ (m : ℤ) := (Int.dvd_add_right d).1 c
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 c')
    have := mem_range.1 hm
    omega
  have allT : ∀ y, 0 < y → y < a + w → ∀ x, T y x = 0 := by
    intro y y0 yw
    by_cases c : A 0 y = 0
    · exact all_inactive y c y0 yw
    · exact active y c
  have Tz : ∀ y i : ℕ, 0 < y → y < a + w → T y i = 0 := fun y i y0 yw => allT y y0 yw i
  have Tany : ∀ y i : ℕ, 0 < y → y < a + w ∨ w = 0 → T y i = 0 := fun y i y0 c => by
    rcases c with c | c
    · exact Tz y i y0 c
    exact sum_eq_zero fun j hj => by
      have := mem_Ico.1 hj
      omega
  -- the pure equations on `P ℤ`
  set M := a / P with hM
  have aM : a = M * P := (Nat.div_mul_cancel Pa).symm
  have M3 : 3 ≤ M := by
    rw [hM, Nat.le_div_iff_mul_le P0]
    omega
  set d : ℕ → K := fun i => V w ((i * P : ℕ) : ℤ) with hd
  set b : ℕ → K := fun k => A 0 (a - k * P) with hb
  have below : ∀ k, k < M → 0 < k → k * P < a ∧ 0 < k * P := fun k kM k0 => by
    refine ⟨?_, Nat.mul_pos k0 P0⟩
    rw [aM]
    exact Nat.mul_lt_mul_of_pos_right kM P0
  have b0 : b 0 = 0 := by
    simp only [hb, Nat.zero_mul, Nat.sub_zero]
    exact by_contra fun z => absurd (h.sites 0 a z).2 (by omega)
  have bA : ∀ k, k < M → 0 < k → b k = -A 0 (k * P) := fun k kM k0 => by
    have := below k kM k0
    have s := h.skew 0 (k * P) this.2 (by omega)
    rwa [Nat.add_zero] at s
  have bM : ∀ k, k < M → b (M - k) = A 0 (k * P) := fun k kM => by
    have : k * P ≤ M * P := Nat.mul_le_mul_right _ kM.le
    simp only [hb]
    rw [Nat.sub_mul, ← aM, Nat.sub_sub_self (by omega)]
  -- the test of an active site with the site `a`
  have act : ∀ j, j < M → 0 < j → b j * (d (M - j) - d M) = 0 := by
    intro j jM j0
    have lt := below (M - j) (by omega) (by omega)
    have jP : P ≤ (M - j) * P := Nat.le_mul_of_pos_left _ (by omega)
    have e := eqn ((M - j) * P) a (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    have Aa : A 0 a = 0 := by_contra fun z => absurd (h.sites 0 a z).2 (by omega)
    have Ta : T a ((M - j) * P : ℕ) = 0 := by
      rcases Nat.eq_zero_or_pos w with c | c
      · exact Tany a _ (by omega) (Or.inr c)
      · exact Tany a _ (by omega) (Or.inl (by omega))
    rw [Ta, Tany ((M - j) * P) a (by omega) (Or.inl (by omega)), Aa, zero_mul,
      zero_add, zero_add,
      show (a : ℤ) + (((M - j) * P : ℕ) : ℤ) - a = (((M - j) * P : ℕ) : ℤ) by ring] at e
    have bj : A 0 ((M - j) * P) = b j := by
      simp only [hb]
      congr 1
      have : (M - j) * P + j * P = a := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), ← aM]
      omega
    have dM : V w (a : ℤ) = d M := by
      simp only [hd]
      rw [← aM]
    rw [bj, dM] at e
    rw [zero_add] at e
    change b j * (d M - d (M - j)) = 0 at e
    linear_combination -e
  have age := age_eq_zero (K := K) (M := M) M3 (A := b) (W := fun k => d (M - k) - d M) b0
    (by simp) (fun i i0 iM bi => by
      rw [bM i iM]
      rw [bA i iM i0] at bi
      exact neg_ne_zero.1 bi) (by
      refine top_le_iff.1 (h.generate_div ▸ AddSubgroup.closure_mono ?_)
      rintro z ⟨i, iM, hi, rfl⟩
      refine ⟨i, iM, ?_, rfl⟩
      have i0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with c | c
        · rw [c, Nat.zero_mul] at hi
          exact absurd (h.sites 0 0 hi).1 (lt_irrefl 0)
        · exact c
      rw [bA i iM i0]
      exact neg_ne_zero.2 hi) (fun i j ij => by
      have W0 : d (M - 0) - d M = 0 := by rw [Nat.sub_zero, sub_self]
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · rcases Nat.eq_zero_or_pos j with rfl | j0
        · simp only [b0, add_zero, zero_mul]
        rw [b0, zero_add, zero_add, zero_mul, zero_add, act j (by omega) j0, W0, mul_zero]
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · rw [b0, add_zero, add_zero, zero_mul, add_zero, act i (by omega) i0, W0, mul_zero]
      have hi := below (M - i) (by omega) (by omega)
      have hk := below (M - j) (by omega) (by omega)
      have ei : (M - i) * P + i * P = a := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), ← aM]
      have ej : (M - j) * P + j * P = a := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), ← aM]
      have eij : (M - (i + j)) * P + (i * P + j * P) = a := by
        rw [← Nat.add_mul i, ← Nat.add_mul, Nat.sub_add_cancel (by omega), ← aM]
      have iP : P ≤ i * P := Nat.le_mul_of_pos_left _ i0
      have jP : P ≤ j * P := Nat.le_mul_of_pos_left _ j0
      have ijP : P ≤ (M - (i + j)) * P := Nat.le_mul_of_pos_left _ (by omega)
      have e := eqn ((M - i) * P) ((M - j) * P) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      rw [Tz _ _ (by omega) (by omega), Tz _ _ (by omega) (by omega), add_zero, zero_add] at e
      have land : (((M - i) * P : ℕ) : ℤ) + (((M - j) * P : ℕ) : ℤ) - a
          = (((M - (i + j)) * P : ℕ) : ℤ) := by omega
      have land' : (((M - j) * P : ℕ) : ℤ) + (((M - i) * P : ℕ) : ℤ) - a
          = (((M - (i + j)) * P : ℕ) : ℤ) := by omega
      rw [land, land'] at e
      have bj : b j = A 0 ((M - j) * P) := by
        simp only [hb]
        congr 1
        omega
      have bi : b i = A 0 ((M - i) * P) := by
        simp only [hb]
        congr 1
        omega
      rw [← bi, ← bj] at e
      change b j * (d (M - i) - d (M - (i + j))) + b i * (d (M - j) - d (M - (i + j))) = 0 at e
      linear_combination -e)
  have const : ∀ i, 0 < i → i ≤ M → d i = d M := by
    intro i i0 iM
    have e := age (M - i) (by omega)
    rw [Nat.sub_sub_self iM] at e
    exact sub_eq_zero.1 e
  -- the periodic table
  obtain ⟨U, hU⟩ : ∃ U : ℤ → K, U = fun x => if (P : ℤ) ∣ x then d M else g x := ⟨_, rfl⟩
  have UP : Function.Periodic U (P : ℤ) := fun x => by
    simp only [hU, dvd_add_left (dvd_refl (P : ℤ)), gP x]
  have UV : ∀ n : ℕ, lo ≤ n → n ≤ R → U n = V w n := by
    intro n nl nR
    simp only [hU]
    split_ifs with c
    · obtain ⟨m, rfl⟩ := Int.natCast_dvd_natCast.1 c
      have m0 : 0 < m := Nat.pos_of_ne_zero fun c => by
        rw [c, Nat.mul_zero] at nl
        omega
      have mM : m ≤ M := by
        by_contra big
        have := Nat.mul_le_mul_left P (show M + 1 ≤ m by omega)
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm P M, ← aM] at this
        omega
      rw [← const m m0 mM, hd, Nat.mul_comm]
    · rw [gf n (by omega) (by omega), hf]
      simp only [ite_eq_right c]
  have Ew : ∀ x, E w x = U x := by
    intro x
    have p0' : (0 : ℤ) < P := by exact_mod_cast P0
    have a0 := Int.emod_nonneg (x - lo) p0'.ne'
    have a1 := Int.emod_lt_of_pos (x - lo) p0'
    have red : U (lo + (x - lo) % P) = U x := by
      have p := UP.sub_int_mul_eq (x := x) ((x - lo) / P)
      rw [Int.cast_id] at p
      rw [← p]
      congr 1
      have := Int.emod_add_mul_ediv (x - lo) P
      linear_combination this
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = lo + (x - lo) % P :=
      ⟨(lo + (x - lo) % P).toNat, Int.toNat_of_nonneg (by omega)⟩
    rw [← red, ← hn, UV n (by omega) (by omega), hn, hE]
    rfl
  refine ⟨fun n nl nR => by rw [Ew, UV n nl nR], fun j jw y x => ?_⟩
  by_cases z : A j y = 0
  · rw [z, zero_mul]
  obtain ⟨y0, yj⟩ := h.sites j y z
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · rw [Nat.sub_zero, Nat.cast_zero, sub_zero, Ew, Ew]
    obtain ⟨m, hm⟩ : (P : ℤ) ∣ (a : ℤ) - y :=
      Int.dvd_sub (Int.natCast_dvd_natCast.2 Pa) (Int.natCast_dvd_natCast.2 (h.lead_dvd y z))
    have p := UP.sub_int_mul_eq (x := x) m
    rw [Int.cast_id, show x - m * (P : ℤ) = x + y - a by linear_combination hm] at p
    rw [p, sub_self, mul_zero]
  exact sep y (allT y y0 (by omega)) j j0 jw x

/-- **The linked equations on the mixed lists.**  Every table `V_w` has period `P`, and every term
of the equation of `w` vanishes on the whole `P`-cycle of its partner `V_{w-j}`. -/
theorem mixed_lists {a q P R W H l : ℕ} {A : ℕ → ℕ → K} {V : ℕ → ℤ → K}
    (h : MixedLists a q P R W H l A V) (w : ℕ) (wW : w ≤ W) :
    (∀ i : ℕ, max 1 (w + H) ≤ i → i ≤ R → mixedExt V H P w i = V w i) ∧
      ∀ j ≤ w, ∀ (y : ℕ) (x : ℤ), A j y * (mixedExt V H P (w - j) x
        - mixedExt V H P (w - j) (x + y - a - j)) = 0 := by
  induction w using Nat.strong_induction_on with
  | _ w ih => exact mixed_step h w wW fun v vw => ih v vw (by omega)

/-- **The periods of `V_0`.**  `V_0` has the period `y` for every counted score `a + j ≤ R` and
site `y` whose mirror carries a multiplier, besides the period `P`.  With the scores below `R` this
is the list before the terminal test; the score `R` adds the sites of the terminal test. -/
theorem mixed_V0_period {a q P R W H l : ℕ} {A : ℕ → ℕ → K} {V : ℕ → ℤ → K}
    (h : MixedLists a q P R W H l A V) (j : ℕ) (jW : j ≤ W) (y : ℕ)
    (mirror : A j (a + j - y) ≠ 0) : Function.Periodic (mixedExt V H P 0) (y : ℤ) := by
  intro x
  have pos := (h.sites j _ mirror).1
  have e := (mixed_lists h j jW).2 j le_rfl (a + j - y) (x + y)
  rw [Nat.sub_self, show x + y + ((a + j - y : ℕ) : ℤ) - a - j = x by
    rw [Nat.cast_sub (by omega)]; push_cast; ring] at e
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left mirror)

/-- The lists of the witness: the leading score has the sites `1`, `2`, with values `1`, `-1`. -/
def mixedWitness (j y : ℕ) : ℚ := if j = 0 ∧ y = 1 then 1 else if j = 0 ∧ y = 2 then -1 else 0

/-- The hypotheses are satisfiable with a nonzero leading list and a nonzero table. -/
theorem mixedLists_witness :
    MixedLists (K := ℚ) 3 1 1 3 0 0 2 mixedWitness (fun _ _ => 1) where
  P_pos := one_pos
  q_pos := one_pos
  P_dvd := dvd_rfl
  P_dvd_a := one_dvd _
  large := le_rfl
  total := rfl
  W_lt := one_pos
  H_le := zero_le_one
  l_ge := le_rfl
  sites j y h := by
    unfold mixedWitness at h
    split_ifs at h with c1 c2
    · omega
    · omega
    · exact absurd rfl h
  skew j y y0 yj := by
    rcases Nat.eq_zero_or_pos j with rfl | c
    · rcases (show y = 1 ∨ y = 2 by omega) with rfl | rfl <;> norm_num [mixedWitness]
    · simp [mixedWitness, c.ne']
  lead_dvd y _ := one_dvd _
  anchor := by norm_num [mixedWitness]
  anchor_only j j0 j1 := by omega
  repeats y y0 y1 _ := by omega
  generate _ h _ := h
  generate_div := by
    change AddSubgroup.closure {z : ZMod 3 | ∃ i : ℕ, i < 3 ∧ mixedWitness 0 (i * 1) ≠ 0 ∧
      (i : ZMod 3) = z} = ⊤
    refine top_le_iff.1 fun z _ => ?_
    have one : (1 : ZMod 3) ∈ AddSubgroup.closure {z : ZMod 3 | ∃ i : ℕ, i < 3 ∧
        mixedWitness 0 (i * 1) ≠ 0 ∧ (i : ZMod 3) = z} :=
      AddSubgroup.subset_closure ⟨1, by norm_num, by norm_num [mixedWitness], Nat.cast_one⟩
    have m := AddSubgroup.nsmul_mem _ one z.val
    rwa [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at m
  equation := by
    intro w _ i y _ _ _ _ _ _
    simp

end SkewExistenceAyb.History
