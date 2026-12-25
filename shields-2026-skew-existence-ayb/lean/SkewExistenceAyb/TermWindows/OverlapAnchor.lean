/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapSingular

/-!
# The postcomposition at `H < t`

The change of variable `z + θ z^(s+1)` of `subsec:later-measure` at a cost `s > R = H - δ`, and
the anchored `Q`-step on the table where it holds.

* `substXY_shift_total` : the coefficients at the first total which moves;
* `current_B`, `current_C` : the two current entries, recomputed;
* `Cycle.subst`, `Sites.subst`, `Earlier.subst` : the setting and the earlier periods persist;
* `Cycle.anchored` : the anchor, the `Q`-step and the interior constancy on one table;
* `anchored_witness` : all premises at `s = 6 > R = 5`.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]

/-- **The coefficient identity.**  On a table which vanishes below the total `N`, the change of
variable of order `s` moves nothing below the total `N + s`, and at `N + s` adds the two
neighbours. -/
theorem substXY_shift_total (θ : K) {s : ℕ} (s1 : 1 ≤ s) {M : ℕ → ℕ → K} {N i j : ℕ}
    (below : ∀ a b, a + b < N → M a b = 0) (ij : i + j ≤ N + s) :
    substXY (shift θ s) M i j
      = M i j + (if i + j = N + s then
          θ * ((if s ≤ i then ((i - s : ℕ) : K) * M (i - s) j else 0)
            + if s ≤ j then ((j - s : ℕ) : K) * M i (j - s) else 0) else 0) := by
  have h0 := constantCoeff_shift θ s
  have h1 := coeff_one_shift θ s1
  -- the first correction of a power
  have top : ∀ p : ℕ, powC (shift θ s) (p + s) p = p * θ := by
    intro p
    have key : ∀ p : ℕ, PowerSeries.coeff s
        ((1 + PowerSeries.C θ * PowerSeries.X ^ s) ^ p : PowerSeries K) = p * θ := by
      intro p
      have c0 : ∀ p : ℕ, PowerSeries.coeff 0
          ((1 + PowerSeries.C θ * PowerSeries.X ^ s) ^ p : PowerSeries K) = 1 := fun p => by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_add, map_one, map_mul,
          map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero, add_zero, one_pow]
      induction p with
      | zero =>
        rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega), Nat.cast_zero, zero_mul]
      | succ p ih =>
        rw [pow_succ, mul_add, mul_one, map_add, ih, mul_left_comm, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, c0, mul_one,
          Nat.cast_succ]
        ring
    rw [powC, shift_eq, mul_pow, add_comm p s, PowerSeries.coeff_X_pow_mul',
      ite_eq_left (by omega), Nat.add_sub_cancel]
    exact key p
  have split : ∀ x p : ℕ, x ≤ p + s → powC (shift θ s) x p
      = (if p = x then 1 else 0) + if p + s = x then (p : K) * θ else 0 := by
    intro x p hx
    rcases hx.lt_or_eq with h | h
    · rw [powC_shift θ s h, ite_eq_right (show p + s ≠ x by omega), add_zero]
      exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
    · rw [h, top, ite_eq_right (show p ≠ p + s by omega), ite_eq_left rfl, zero_add]
  have term : ∀ p ∈ range (i + 1), ∀ q ∈ range (j + 1),
      powC (shift θ s) i p * powC (shift θ s) j q * M p q
        = (if p = i then (if q = j then M i j else 0) else 0)
          + (if p + s = i then (if q = j then (p : K) * θ * M p j else 0) else 0)
          + (if p = i then (if q + s = j then (q : K) * θ * M i q else 0) else 0) := by
    intro p hp q hq
    rw [mem_range] at hp hq
    by_cases low : p + q < N
    · rw [below p q low, mul_zero]
      have z1 : (if p = i then (if q = j then M i j else 0) else 0) = 0 := by
        split_ifs with a b
        · subst a b
          exact below _ _ low
        all_goals rfl
      have z2 : (if p + s = i then (if q = j then (p : K) * θ * M p j else 0) else 0) = 0 := by
        split_ifs with a b
        · subst b
          rw [below _ _ low, mul_zero]
        all_goals rfl
      have z3 : (if p = i then (if q + s = j then (q : K) * θ * M i q else 0) else 0) = 0 := by
        split_ifs with a b
        · subst a
          rw [below _ _ low, mul_zero]
        all_goals rfl
      rw [z1, z2, z3, add_zero, add_zero]
    rw [split i p (by omega), split j q (by omega)]
    have cross : p + s = i → q + s ≠ j := by omega
    by_cases a : p = i
    · subst a
      rw [ite_eq_right (show p + s ≠ p by omega)]
      by_cases b : q = j
      · subst b
        simp [show ¬s = 0 by omega]
      · by_cases c : q + s = j
        · simp [b, c, show ¬s = 0 by omega]
        · simp [b, c]
    · by_cases c : p + s = i
      · by_cases b : q = j
        · subst b
          simp [a, c, show ¬s = 0 by omega]
        · simp [a, b, c, cross c]
      · simp [a, c]
  have pick : ∀ (x y : ℕ) (v : ℕ → ℕ → K), x ≤ i → y ≤ j →
      ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
        (if p = x then (if q = y then v p q else 0) else 0) = v x y := by
    intro x y v xi yj
    rw [sum_eq_single x, sum_eq_single y, ite_eq_left rfl, ite_eq_left rfl]
    · exact fun q _ ne => by rw [ite_eq_left rfl, ite_eq_right ne]
    · exact fun c => absurd (mem_range.2 (by omega)) c
    · exact fun p _ ne => sum_eq_zero fun q _ => ite_eq_right ne
    · exact fun c => absurd (mem_range.2 (by omega)) c
  have second : ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
      (if p + s = i then (if q = j then (p : K) * θ * M p j else 0) else 0)
        = if s ≤ i then ((i - s : ℕ) : K) * θ * M (i - s) j else 0 := by
    split_ifs with c
    · rw [← pick (i - s) j (fun p _ => (p : K) * θ * M p j) (Nat.sub_le _ _) le_rfl]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      exact ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl)
    · exact sum_eq_zero fun p _ => sum_eq_zero fun q _ => ite_eq_right (by omega)
  have third : ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
      (if p = i then (if q + s = j then (q : K) * θ * M i q else 0) else 0)
        = if s ≤ j then ((j - s : ℕ) : K) * θ * M i (j - s) else 0 := by
    split_ifs with c
    · rw [← pick i (j - s) (fun _ q => (q : K) * θ * M i q) le_rfl (Nat.sub_le _ _)]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      exact ite_congr rfl (fun _ => ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl))
        (fun _ => rfl)
    · exact sum_eq_zero fun p _ => sum_eq_zero fun q _ => by
        rw [ite_eq_right (show q + s ≠ j by omega), ite_self]
  rw [substXY, sum_congr rfl fun p hp => sum_congr rfl fun q hq => term p hp q hq]
  simp only [sum_add_distrib]
  rw [pick i j (fun _ _ => M i j) le_rfl le_rfl, second, third, add_assoc]
  congr 1
  split_ifs with t1 t2 t3 t3 t2 t3 t3
  all_goals first
    | ring1
    | (rw [below (i - s) j (by omega)]; rw [below i (j - s) (by omega)]; ring1)
    | (rw [below (i - s) j (by omega)]; ring1)
    | (rw [below i (j - s) (by omega)]; ring1)

/-- Below the total `N + s` nothing moves. -/
theorem substXY_shift_below (θ : K) {s : ℕ} (s1 : 1 ≤ s) {M : ℕ → ℕ → K} {N i j : ℕ}
    (below : ∀ a b, a + b < N → M a b = 0) (ij : i + j < N + s) :
    substXY (shift θ s) M i j = M i j := by
  rw [substXY_shift_total θ s1 below ij.le, ite_eq_right ij.ne, add_zero]

/-! ### The tables of the current cost -/

variable {X Y : ℕ → ℕ → K} {n e H δ d t p L Q s γ : ℕ} {f : ZMod d → K} {F : ZMod L → K}

/-- The older table is unchanged at every grade below `s`. -/
theorem tabX_subst (B : Band X Y n e H δ d t f) (θ : K) {y : ℕ} (s1 : 1 ≤ s) (ys : y < s)
    (i : ℤ) : tabX (substXY (shift θ s) X) n H y i = tabX X n H y i := by
  unfold tabX zent
  split_ifs with c
  swap
  · rfl
  exact substXY_shift_below θ s1 B.X_low (by omega)

/-- The second table is unchanged at every cost below `s`. -/
theorem tabC_subst (B : Band X Y n e H δ d t f) (θ : K) {z : ℕ} (s1 : 1 ≤ s) (zs : z < s)
    (i : ℤ) : tabC (substXY (shift θ s) Y) n z i = tabC Y n z i := by
  unfold tabC zent
  split_ifs with c
  swap
  · rfl
  exact substXY_shift_below θ s1 B.Y_low (by omega)

/-- **The current older entry** `B^β`, recomputed: the two neighbours on the leading column. -/
theorem current_B (B : Band X Y n e H δ d t f) (θ : K) (s1 : 1 ≤ s) {i : ℕ} (iH : H ≤ i)
    (fit : i + s ≤ n) :
    tabX (substXY (shift θ s) X) n H s i
      = tabX X n H s i + θ * (((n - i - s : ℕ) : K) * X (n - i - s) (i + s - H)
          + ((i - H : ℕ) : K) * X (n - i) (i - H)) := by
  have e1 : ∀ M : ℕ → ℕ → K, tabX M n H s i = M (n - i) (i + s - H) := by
    intro M
    unfold tabX zent
    rw [ite_eq_left (by omega)]
    congr 1 <;> omega
  have e2 : i + s - H - s = i - H := by omega
  have total : n - i + (i + s - H) = n - H + s := by omega
  rw [e1, e1, substXY_shift_total θ s1 B.X_low total.le, ite_eq_left total,
    ite_eq_left (show s ≤ n - i by omega), ite_eq_left (show s ≤ i + s - H by omega), e2]

/-- **The current mixed entry** `C^s`, recomputed. -/
theorem current_C (B : Band X Y n e H δ d t f) (θ : K) (s1 : 1 ≤ s) {i : ℕ} (fit : i + s ≤ n) :
    tabC (substXY (shift θ s) Y) n s i
      = tabC Y n s i + θ * (((n - i - s : ℕ) : K) * Y (n - i - s) (i + s)
          + (i : K) * Y (n - i) i) := by
  have e1 : ∀ M : ℕ → ℕ → K, tabC M n s i = M (n - i) (i + s) := by
    intro M
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  have total : n - i + (i + s) = n + s := by omega
  rw [e1, e1, substXY_shift_total θ s1 B.Y_low total.le, ite_eq_left total,
    ite_eq_left (show s ≤ n - i by omega), ite_eq_left (show s ≤ i + s by omega),
    Nat.add_sub_cancel]

/-! ### The setting persists -/

/-- **The band setting persists** under a change of variable of order `s > R`. -/
theorem _root_.SkewExistenceAyb.TermWindows.Band.subst_above (B : Band X Y n e H δ d t f) (θ : K)
    (above : H < s + δ) (s1 : 1 ≤ s) :
    Band (substXY (shift θ s) X) (substXY (shift θ s) Y) n e H δ d t f := by
  have h0 := constantCoeff_shift θ s
  have eqX : ∀ a b, a + b < n - H + s → substXY (shift θ s) X a b = X a b := fun a b h =>
    substXY_shift_below θ s1 B.X_low h
  have δH := B.δ_le
  refine
    { X_skew := Layers.substXY_skew _ _ B.X_skew
      Y_skew := Layers.substXY_skew _ _ B.Y_skew
      X_low := fun i j h => substXY_eq_zero B.X_low h
      Y_low := fun i j h => substXY_eq_zero B.Y_low h
      pol := fun a ha b hb c hc => polarized_subst h0 X Y B.pol ha hb hc
      δ_le := δH
      d_n := B.d_n
      d_t := B.d_t
      width := B.width
      odd := B.odd
      blank := B.blank
      least := B.least
      actual := fun j j0 j1 off => ?_
      old := fun a b ne h => ?_ }
  · rw [show tabX (substXY (shift θ s) X) n δ 0 j = tabX X n δ 0 j from ?_]
    · exact B.actual j j0 j1 off
    unfold tabX zent
    split_ifs with c
    swap
    · rfl
    exact eqX _ _ (by omega)
  · rw [eqX a b (by omega)] at ne
    exact B.old a b ne h

/-- **`Cycle` persists.**  Every field sits on the leading diagonals or below the total
`n - δ`. -/
theorem Cycle.subst (S : Cycle X Y n e H δ d t p L f F) (θ : K) (above : H < s + δ) :
    Cycle (substXY (shift θ s) X) (substXY (shift θ s) Y) n e H δ d t p L f F := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have s1 : 1 ≤ s := by omega
  have δH := S.band.δ_le
  have eqX : ∀ a b, a + b < n - H + s → substXY (shift θ s) X a b = X a b := fun a b h =>
    substXY_shift_below θ s1 S.band.X_low h
  have C0 : ∀ i : ℤ, tabC (substXY (shift θ s) Y) n 0 i = tabC Y n 0 i := fun i =>
    tabC_subst S.band θ s1 (by omega) i
  -- entries on the leading column, including the empty ones past its end
  have row : ∀ a, substXY (shift θ s) X a 0 = 0 := fun a => by
    rw [Layers.substXY_skew _ _ S.band.X_skew, Layers.substXY_row_zero _ _ (fun j => by
      rw [S.band.X_skew, S.X_zero, neg_zero]), neg_zero]
  have col : ∀ u, substXY (shift θ s) X (n - H - u) u = X (n - H - u) u := by
    intro u
    rcases le_or_gt u (n - H) with h | h
    · exact eqX _ _ (by omega)
    · rw [show n - H - u = 0 by omega, Layers.substXY_row_zero _ _ (fun j => by
        rw [S.band.X_skew, S.X_zero, neg_zero]), S.band.X_skew, S.X_zero, neg_zero]
  exact
    { toSigned :=
        { band := S.band.subst_above θ above s1
          HL := S.HL
          L_p := S.L_p
          p_m := S.p_m
          H_p := S.H_p
          e_p := S.e_p
          Ht := S.Ht
          R_gt := S.R_gt
          below := fun x xt y => by
            refine sum_eq_zero fun a ha => sum_eq_zero fun b _ => ?_
            rw [mem_range] at ha
            rw [S.below a (by omega), mul_zero]
          X_zero := row
          old := fun a b ne h => by
            rw [eqX a b (by omega)] at ne
            exact S.old a b ne h
          col_supp := fun u ne => S.col_supp u (by rwa [col] at ne)
          C_period := fun x x0 xn => by rw [C0, C0]; exact S.C_period x x0 xn }
      tL := S.tL
      big := S.big
      pivot := by rw [C0]; exact S.pivot
      cycle := fun x hx => by rw [C0]; exact S.cycle x hx
      least := S.least }

/-- **The sites persist**: they are on the leading diagonal. -/
theorem Sites.subst (T : Sites X n H p Q) (B : Band X Y n e H δ d t f) (θ : K) (s1 : 1 ≤ s) :
    Sites (substXY (shift θ s) X) n H p Q := by
  have big := T.big
  have Q0 := T.Q_pos
  have col : ∀ x, x ≤ n - H → substXY (shift θ s) X (n - H - x) x = X (n - H - x) x :=
    fun x hx => substXY_shift_below θ s1 B.X_low (by omega)
  exact
    { Q_pos := Q0
      p_Q := T.p_Q
      big := big
      lead := by rw [col Q (by omega)]; exact T.lead
      first := fun x x0 xQ => by rw [col x (by omega)]; exact T.first x x0 xQ }

/-- **The earlier periods persist**: they concern costs `z ≤ γ < s` and older grades
`s - z < s`. -/
theorem Earlier.subst (E : Earlier X Y n e H δ d t p s γ) (B : Band X Y n e H δ d t f) (θ : K)
    (γs : γ < s) :
    Earlier (substXY (shift θ s) X) (substXY (shift θ s) Y) n e H δ d t p s γ := by
  have s1 : 1 ≤ s := by omega
  have eC : ∀ z ≤ γ, ∀ i : ℤ, tabC (substXY (shift θ s) Y) n z i = tabC Y n z i := fun z hz i =>
    tabC_subst B θ s1 (by omega) i
  refine ⟨fun z hz => ?_, fun z z0 hz dz x x0 x1 => ?_, fun z z0 hz dz => ?_⟩
  · have h := E.ih z hz
    unfold BandAt at h ⊢
    simpa only [eC z hz] using h
  · intro x2
    rw [eC z hz, eC z hz]
    exact E.Cper z z0 hz dz x x0 x1 x2
  · obtain ⟨b, per, agree⟩ := E.Bper z z0 hz dz
    refine ⟨b, per, fun x x0 x1 x2 a1 a2 => ?_⟩
    rw [tabX_subst B θ s1 (by omega)]
    exact agree x x0 x1 x2 a1 a2

/-- **The anchored table.**  At `R < s ≤ t + e`, `s ≠ t`, a change of variable of order `s`
keeps the setting and the earlier periods, and on the new table `B^β_{H+Q} = B^β_H`, the
`Q`-step of `C^s` holds, and `B^β_{H+x} = B^β_H` on the interior of the class of `H`. -/
theorem Cycle.anchored [CharZero K] (S : Cycle X Y n e H δ d t p L f F) (T : Sites X n H p Q)
    (hs : s = H - δ + γ) (γ0 : 0 < γ) (st : s ≤ t + e) (ne : s ≠ t)
    (E : Earlier X Y n e H δ d t p s γ) :
    ∃ X' Y' : ℕ → ℕ → K, Cycle X' Y' n e H δ d t p L f F ∧ Sites X' n H p Q ∧
      Earlier X' Y' n e H δ d t p s γ ∧
      (∀ y < s, ∀ i : ℤ, tabX X' n H y i = tabX X n H y i) ∧
      (∀ z < s, ∀ i : ℤ, tabC Y' n z i = tabC Y n z i) ∧
      tabX X' n H s (H + Q) = tabX X' n H s H ∧
      (∀ y : ℤ, -(e : ℤ) ≤ y → y + Q ≤ (n : ℤ) - H - (γ - δ) + e → ¬(p : ℤ) ∣ y - H →
        ¬(p : ℤ) ∣ y + (s : ℤ) → tabC Y' n s (y + Q) = tabC Y' n s y) ∧
      ∀ x : ℕ, 0 < x → p ∣ x → x + p ≤ n - H → tabX X' n H s (H + x) = tabX X' n H s H := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have s1 : 1 ≤ s := by omega
  obtain ⟨θ, anchor⟩ := S.exists_anchor T hs st
  have S' := S.subst θ (s := s) (by omega)
  have T' := T.subst S.band θ s1
  have E' := E.subst S.band θ (by omega)
  exact ⟨_, _, S', T', E', fun y ys i => tabX_subst S.band θ s1 ys i,
    fun z zs i => tabC_subst S.band θ s1 zs i, anchor,
    fun y y0 y1 oH os => S'.Q_step T' hs st ne E' anchor y0 y1 oH os,
    fun x x0 px xm => S'.interior T' hs st ne E' anchor x0 px xm⟩

open SignedWitness in
/-- **Non-vacuity**: all premises of `Cycle.anchored` hold at `s = 6 > R = 5` on the tables of
`signed_witness`, with `Q = 20`. -/
theorem anchored_witness : ∃ X' Y' : ℕ → ℕ → ℚ,
    Cycle X' Y' 65 1 5 0 5 10 20 20 SkewExistenceAyb.Terminal.Witness.f
        (fun x : ZMod 20 => if x = 10 then 1 else if x = 15 then -1 else 0) ∧
      tabX X' 65 5 6 (5 + (20 : ℕ)) = tabX X' 65 5 6 5 := by
  obtain ⟨X', Y', S', -, -, -, -, anchor, -⟩ := cycle_witness.anchored sites_witness (s := 6)
    (γ := 1) (by omega) Nat.one_pos (by omega) (by omega) regular_witness.1
  exact ⟨X', Y', S', anchor⟩

end SkewExistenceAyb.TermWindows
