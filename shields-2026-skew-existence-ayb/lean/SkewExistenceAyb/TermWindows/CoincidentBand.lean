/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Terminal.Witness
import SkewExistenceAyb.TermWindows.CoincidentCosts

/-!
# `eq:projected-band` at `H = t`

The induction over the costs `s ≤ t + e`, with the changes of variable composed, and a nonzero
instance of the setting.

* `Normalizes` : the tables reached by the changes of variable of the orders off `d`;
* `LagSetting.bandAt_lag` : `eq:projected-band` in reached tables, from the post rows there;
* `lag_witness` : the setting with nonzero carriers and pulse, past the lag.
-/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]

/-- The second tables reached by the common changes of variable `z + θ z^(s+1)` with `d ∤ s` and
`R < s ≤ N`. -/
inductive Normalizes (d R N : ℕ) (Y : ℕ → ℕ → K) : (ℕ → ℕ → K) → Prop
  | refl : Normalizes d R N Y Y
  | step {Y' : ℕ → ℕ → K} (θ : K) {s : ℕ} (off : ¬d ∣ s) (lo : R < s) (hi : s ≤ N) :
      Normalizes d R N Y Y' → Normalizes d R N Y (substXY (shift θ s) Y')

/-- The support statement at one cost, from the regular positions and, off `d`, the gridded
ones. -/
theorem bandAt_of_gridded {X Y : ℕ → ℕ → K} {n e H δ d t s : ℕ} {f : ZMod d → K}
    (B : Band X Y n e H δ d t f) (se : s ≤ t + e)
    (reg : ∀ y : ℤ, ¬(d : ℤ) ∣ y → ¬(d : ℤ) ∣ y + s → tabC Y n s y = 0)
    (gridded : ¬d ∣ s → GriddedAt Y n d t s) : BandAt Y n d t s := by
  have width := B.width
  have dn : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.2 B.d_n
  have split : ∀ i : ℤ, tabC Y n s i ≠ 0 → (d : ℤ) ∣ i ∨ (d : ℤ) ∣ i + s := fun i h => by
    by_contra c
    rw [not_or] at c
    exact h (reg i c.1 c.2)
  have refl : ∀ i : ℤ, tabC Y n s i ≠ 0 → (d : ℤ) ∣ i + s →
      (d : ℤ) ∣ (n : ℤ) - s - i ∧ tabC Y n s ((n : ℤ) - s - i) ≠ 0 := by
    intro i h c
    refine ⟨?_, fun z => h (by rw [B.V_skew, z, neg_zero])⟩
    rw [sub_sub, add_comm (s : ℤ)]
    exact dn.sub c
  refine ⟨fun st i h => ?_, fun ts i h => ?_⟩
  · by_cases ds : d ∣ s
    · have ds' : (d : ℤ) ∣ s := Int.natCast_dvd_natCast.2 ds
      rcases split i h with c | c
      · exact ⟨c, c.add ds'⟩
      · refine ⟨?_, c⟩
        have := c.sub ds'
        rwa [add_sub_cancel_right] at this
    · exfalso
      have none : ∀ y : ℤ, (d : ℤ) ∣ y → tabC Y n s y = 0 := fun y hy =>
        gridded ds y hy fun c => absurd c (by omega)
      rcases split i h with c | c
      · exact h (none i c)
      · obtain ⟨c', h'⟩ := refl i h c
        exact h' (none _ c')
  · have ds : ¬d ∣ s := fun c => by
      have h1 := Nat.dvd_sub c B.d_t
      have := Nat.le_of_dvd (by omega) h1
      omega
    have only : ∀ y : ℤ, (d : ℤ) ∣ y → tabC Y n s y ≠ 0 → y = (n : ℤ) - t :=
      fun y hy h => by_contra fun c => h (gridded ds y hy fun _ => c)
    rcases split i h with c | c
    · exact Or.inl (only i c h)
    · obtain ⟨c', h'⟩ := refl i h c
      have := only _ c' h'
      exact Or.inr (by omega)

/-- **`eq:projected-band` at `H = t`.**  Through the cost `t + e` there are tables, reached by
changes of variable of orders off `d` in `(t - δ, t + e]`,
which keep the setting and have the band support at every
cost.  The one input not derived here is the post rows in the reached variables. -/
theorem LagSetting.bandAt_lag [CharZero K] {X Y : ℕ → ℕ → K} {n e δ d t p L Q : ℕ}
    {f : ZMod d → K} (S : LagSetting X Y n e δ d t p L Q f)
    (post : ∀ Y', Normalizes d (t - δ) (t + e) Y Y' → PostRows Y' n e d t) :
    ∃ X' Y' : ℕ → ℕ → K, LagSetting X' Y' n e δ d t p L Q f ∧ Normalizes d (t - δ) (t + e) Y Y' ∧
      ∀ s ≤ t + e, BandAt Y' n d t s := by
  have main : ∀ k ≤ t + e + 1, ∃ X' Y' : ℕ → ℕ → K,
      LagSetting X' Y' n e δ d t p L Q f ∧ Normalizes d (t - δ) (t + e) Y Y' ∧
        ∀ s < k, BandAt Y' n d t s := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨X, Y, S, .refl, fun s hs => absurd hs (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨X₁, Y₁, S₁, N₁, band⟩ := ih (by omega)
      have ke : k ≤ t + e := by omega
      have reg : ∀ y : ℤ, ¬(d : ℤ) ∣ y → ¬(d : ℤ) ∣ y + k → tabC Y₁ n k y = 0 :=
        S₁.band.regular (S₁.band.lower_of_bandAt band) (post Y₁ N₁ k ke band)
      by_cases dk : d ∣ k
      · refine ⟨X₁, Y₁, S₁, N₁, fun s hs => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
        · exact band s h
        · exact bandAt_of_gridded S₁.band ke reg fun c => absurd dk c
      have C : LagCarrier X₁ Y₁ n e δ d t k p L Q f :=
        { toLagSetting := S₁, upto := ke, foreign := dk, ih := band, regular := reg }
      obtain ⟨θ, anchor⟩ := C.exists_anchor
      -- through `R` nothing is changed; above it the change of order `k` is made
      rcases le_or_gt (k + δ) t with h | h
      · have g : GriddedAt Y₁ n d t k := by
          rcases h.lt_or_eq with h | h
          · exact C.griddedAt_below (by omega)
          · exact C.griddedAt_of_anchor h.ge (C.anchor_at_R h)
        refine ⟨X₁, Y₁, S₁, N₁, fun s hs => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
        · exact band s h
        · exact bandAt_of_gridded S₁.band ke reg fun _ => g
      obtain ⟨C', -, -⟩ := C.subst h θ
      have g := C'.griddedAt_of_anchor h.le anchor
      refine ⟨_, _, C'.toLagSetting,
        N₁.step θ dk (by have := S₁.band.δ_le; omega) ke, fun s hs => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
      · exact C'.ih s h
      · exact bandAt_of_gridded C'.band ke C'.regular fun _ => g
  obtain ⟨X', Y', S', N', band⟩ := main (t + e + 1) le_rfl
  exact ⟨X', Y', S', N', fun s hs => band s (by omega)⟩

/-! ### A nonzero instance past the lag -/

namespace LagWitness

local notation "pulse5" => SkewExistenceAyb.Terminal.Witness.f

/-- The column of the older carrier, on the total `30`. -/
def a (s : ℕ) : ℚ := if s = 10 then 1 else if s = 20 then -1 else 0

/-- The column of the pulse, on the total `35`. -/
def g (s : ℕ) : ℚ := if 0 < s ∧ s < 35 then pulse5 s else 0

/-- The column of the leading carrier of `Y`, on the total `35`. -/
def c (s : ℕ) : ℚ := if 0 < s ∧ s < 35 ∧ 5 ∣ s then (if s % 10 = 5 then 1 else -1) else 0

/-- The table on the total `N` with column `v`. -/
def tab (N : ℕ) (v : ℕ → ℚ) (i j : ℕ) : ℚ := if i + j = N then v j else 0

/-- The first table. -/
def X (i j : ℕ) : ℚ := tab 30 a i j + tab 35 g i j

/-- The second table. -/
def Y : ℕ → ℕ → ℚ := tab 35 c

theorem a_odd (s : ℕ) : a (30 - s) = -a s := by
  unfold a
  rcases eq_or_ne s 10 with h | h
  · subst h; norm_num
  rcases eq_or_ne s 20 with h' | h'
  · subst h'; norm_num
  rw [ite_eq_right h, ite_eq_right h', ite_eq_right (by omega : ¬30 - s = 10),
    ite_eq_right (by omega : ¬30 - s = 20), neg_zero]

theorem g_odd (s : ℕ) : g (35 - s) = -g s := by
  unfold g
  by_cases h : 0 < s ∧ s < 35
  · rw [ite_eq_left h, ite_eq_left (by omega), Nat.cast_sub h.2.le,
      show ((35 : ℕ) : ZMod 5) = 0 by decide, zero_sub, SkewExistenceAyb.Terminal.Witness.f_odd]
  · rw [ite_eq_right h, ite_eq_right (by omega), neg_zero]

theorem c_odd (s : ℕ) : c (35 - s) = -c s := by
  unfold c
  by_cases h : 0 < s ∧ s < 35 ∧ 5 ∣ s
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    rcases (by omega : s % 10 = 5 ∨ s % 10 = 0) with h5 | h5
    · rw [ite_eq_left h5, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega : ¬s % 10 = 5), ite_eq_left (by omega), neg_neg]
  · rw [ite_eq_right h, ite_eq_right (by omega), neg_zero]

theorem tab_skew {N : ℕ} {v : ℕ → ℚ} (odd : ∀ s, v (N - s) = -v s) (i j : ℕ) :
    tab N v i j = -tab N v j i := by
  unfold tab
  by_cases h : i + j = N
  · rw [ite_eq_left h, ite_eq_left (by omega), show i = N - j by omega, odd, neg_neg]
  · rw [ite_eq_right h, ite_eq_right (by omega), neg_zero]

/-- One cyclic term of the identity against the table of `w`, on its total degree. -/
theorem term {M : ℕ} {w : ℕ → ℚ} (wodd : ∀ s, w (M - s) = -w s) (w0 : w 0 = 0)
    (wM : ∀ s, M < s → w s = 0) {N : ℕ} {v : ℕ → ℚ} (odd : ∀ s, v (N - s) = -v s) (v0 : v 0 = 0)
    (vN : ∀ s, N < s → v s = 0) {α β γ : ℕ} (sum : α + β + γ = N + M) :
    ∑ p ∈ range (β + 1), tab N v α p * tab M w (β - p) γ
      + ∑ p ∈ range (α + 1), tab N v p β * tab M w γ (α - p) = -(w γ * (v α + v β)) := by
  have first : ∑ p ∈ range (β + 1), tab N v α p * tab M w (β - p) γ = -(w γ * v α) := by
    rw [sum_eq_single (N - α), show w γ * v α = -(v (N - α) * w γ) by rw [odd]; ring, neg_neg]
    · unfold tab
      by_cases h : α ≤ N
      · rw [ite_eq_left (by omega)]
        by_cases hγ : γ ≤ M
        · by_cases hp : N - α ≤ β
          · rw [ite_eq_left (by omega)]
          · omega
        · rw [wM γ (by omega), ite_self]
      · rw [ite_eq_right (by omega), show N - α = 0 by omega, v0, zero_mul, zero_mul]
    · intro p _ hp
      unfold tab
      rw [ite_eq_right (by omega), zero_mul]
    · intro h
      rw [mem_range] at h
      unfold tab
      rw [wM γ (by omega), ite_self, mul_zero]
  have second : ∑ p ∈ range (α + 1), tab N v p β * tab M w γ (α - p) = -(w γ * v β) := by
    rw [sum_eq_single (N - β), show w γ * v β = -(v β * w (M - γ)) by rw [wodd]; ring, neg_neg]
    · unfold tab
      by_cases h : β ≤ N
      · rw [ite_eq_left (by omega)]
        by_cases hγ : γ ≤ M
        · by_cases hp : N - β ≤ α
          · rw [ite_eq_left (by omega), show α - (N - β) = M - γ by omega]
          · omega
        · rw [ite_eq_right (by omega), show M - γ = 0 by omega, w0]
      · rw [ite_eq_right (by omega), vN β (by omega), zero_mul, zero_mul]
    · intro p _ hp
      unfold tab
      rw [ite_eq_right (by omega), zero_mul]
    · intro h
      rw [mem_range] at h
      rw [show α - (N - β) = 0 by omega]
      unfold tab
      rw [w0, ite_self, mul_zero]
  rw [first, second]
  ring

/-- Against the older carrier the cyclic sum vanishes: all three exponents are multiples of `5`,
which leaves a finite check. -/
theorem cyc_a {α β γ : ℕ} (hα : α ≤ 36) (hβ : β ≤ 36) (hγ : γ ≤ 36) (sum : α + β + γ = 65) :
    c γ * (a α + a β) + c α * (a β + a γ) + c β * (a γ + a α) = 0 := by
  have off : ∀ s, ¬5 ∣ s → a s = 0 ∧ c s = 0 := fun s h =>
    ⟨by unfold a; rw [ite_eq_right (by omega), ite_eq_right (by omega)],
      ite_eq_right fun k => h k.2.2⟩
  have grid : ∀ i < 8, ∀ j < 8, ∀ k < 8, i + j + k = 13 →
      c (5 * k) * (a (5 * i) + a (5 * j)) + c (5 * i) * (a (5 * j) + a (5 * k))
        + c (5 * j) * (a (5 * k) + a (5 * i)) = 0 := by
    decide +kernel
  by_cases h : 5 ∣ α ∧ 5 ∣ β ∧ 5 ∣ γ
  · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩ := h
    exact grid i (by omega) j (by omega) k (by omega) (by omega)
  have two : ∀ x y z : ℕ, x + y + z = 65 → ¬5 ∣ x →
      c z * (a x + a y) + c x * (a y + a z) + c y * (a z + a x) = 0 := by
    intro x y z s hx
    obtain ⟨ax, cx⟩ := off x hx
    rw [ax, cx]
    by_cases hy : 5 ∣ y
    · obtain ⟨az, cz⟩ := off z (by omega)
      rw [az, cz]
      ring
    · obtain ⟨ay, cy⟩ := off y hy
      rw [ay, cy]
      ring
  by_cases h1 : 5 ∣ α
  swap
  · exact two α β γ sum h1
  by_cases h2 : 5 ∣ β
  swap
  · linear_combination two β γ α (by omega) h2
  have h3 : ¬5 ∣ γ := fun k => h ⟨h1, h2, k⟩
  linear_combination two γ α β (by omega) h3

/-- Against the pulse each term vanishes. -/
theorem term_g {α β γ : ℕ} (hα : α ≤ 36) (hβ : β ≤ 36) (sum : α + β + γ = 70) :
    c γ * (g α + g β) = 0 := by
  by_cases h : 0 < γ ∧ γ < 35 ∧ 5 ∣ γ
  swap
  · rw [show c γ = 0 from ite_eq_right h, zero_mul]
  have big : ∀ x y : ℕ, 35 ≤ x → x ≤ 36 → y ≤ 36 → x + y + γ = 70 → g x + g y = 0 := by
    intro x y x35 x36 y36 s
    rw [show g x = 0 from ite_eq_right (by omega), zero_add]
    unfold g
    split_ifs with k
    · rcases (by omega : 5 ∣ y ∨ y % 5 = 4) with k5 | k5
      · exact SkewExistenceAyb.Terminal.Witness.f_five y k5
      · have : (y : ZMod 5) = 4 := by
          rw [← ZMod.natCast_mod, k5]
          rfl
        rw [this]
        decide
    · rfl
  suffices g α + g β = 0 by rw [this, mul_zero]
  by_cases a35 : 35 ≤ α
  · exact big α β a35 hα hβ sum
  by_cases b35 : 35 ≤ β
  · rw [add_comm]
    exact big β α b35 hβ hα (by omega)
  have : (α : ZMod 5) = -(β : ZMod 5) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    omega
  unfold g
  rw [ite_eq_left (by omega), ite_eq_left (by omega), this,
    SkewExistenceAyb.Terminal.Witness.f_odd, neg_add_cancel]

/-- `eq:polarized` for one of the two parts of the first table. -/
theorem part {M : ℕ} {w : ℕ → ℚ} (wodd : ∀ s, w (M - s) = -w s) (w0 : w 0 = 0)
    (wM : ∀ s, M < s → w s = 0) {N : ℕ} {v : ℕ → ℚ} (odd : ∀ s, v (N - s) = -v s) (v0 : v 0 = 0)
    (vN : ∀ s, N < s → v s = 0)
    (cyc : ∀ α ≤ M + 1, ∀ β ≤ M + 1, ∀ γ ≤ M + 1, α + β + γ = N + M →
      w γ * (v α + v β) + w α * (v β + v γ) + w β * (v γ + v α) = 0)
    {α β γ : ℕ} (hα : α ≤ M + 1) (hβ : β ≤ M + 1) (hγ : γ ≤ M + 1) :
    (∑ p ∈ range (β + 1), tab N v α p * tab M w (β - p) γ
        + ∑ p ∈ range (α + 1), tab N v p β * tab M w γ (α - p))
      + (∑ p ∈ range (γ + 1), tab N v β p * tab M w (γ - p) α
        + ∑ p ∈ range (β + 1), tab N v p γ * tab M w α (β - p))
      + (∑ p ∈ range (α + 1), tab N v γ p * tab M w (α - p) β
        + ∑ p ∈ range (γ + 1), tab N v p α * tab M w β (γ - p)) = 0 := by
  by_cases s : α + β + γ = N + M
  · rw [term wodd w0 wM odd v0 vN s,
      term wodd w0 wM odd v0 vN (α := β) (β := γ) (γ := α) (by omega),
      term wodd w0 wM odd v0 vN (α := γ) (β := α) (γ := β) (by omega)]
    linear_combination -cyc α hα β hβ γ hγ s
  · have prod : ∀ i j k l : ℕ, i + j + k + l ≠ N + M → tab N v i j * tab M w k l = 0 := by
      intro i j k l h
      unfold tab
      split_ifs <;> first | omega | simp
    have z : ∀ u m r : ℕ, u + m + r ≠ N + M →
        ∑ p ∈ range (m + 1), tab N v u p * tab M w (m - p) r = 0 := fun u m r h =>
      sum_eq_zero fun p hp => prod _ _ _ _ (by have := mem_range.1 hp; omega)
    have z' : ∀ u m r : ℕ, u + m + r ≠ N + M →
        ∑ p ∈ range (m + 1), tab N v p u * tab M w r (m - p) = 0 := fun u m r h =>
      sum_eq_zero fun p hp => prod _ _ _ _ (by have := mem_range.1 hp; omega)
    rw [z α β γ s, z' β α γ (by omega), z β γ α (by omega), z' γ β α (by omega),
      z γ α β (by omega), z' α γ β (by omega)]
    simp

theorem pol : ∀ α ≤ 35 + 1, ∀ β ≤ 35 + 1, ∀ γ ≤ 35 + 1,
    (∑ p ∈ range (β + 1), X α p * Y (β - p) γ + ∑ p ∈ range (α + 1), X p β * Y γ (α - p))
      + (∑ p ∈ range (γ + 1), X β p * Y (γ - p) α + ∑ p ∈ range (β + 1), X p γ * Y α (β - p))
      + (∑ p ∈ range (α + 1), X γ p * Y (α - p) β + ∑ p ∈ range (γ + 1), X p α * Y β (γ - p))
        = 0 := by
  intro α hα β hβ γ hγ
  have A := part c_odd rfl (fun s h => ite_eq_right (by omega)) (N := 30) (v := a) a_odd rfl
    (fun s h => by unfold a; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun _ h1 _ h2 _ h3 s => cyc_a h1 h2 h3 s) hα hβ hγ
  have G := part c_odd rfl (fun s h => ite_eq_right (by omega)) (N := 35) (v := g) g_odd rfl
    (fun s h => ite_eq_right (by omega))
    (fun α h1 β h2 γ h3 s => by
      rw [term_g h1 h2 (by omega), term_g h2 h3 (by omega), term_g h3 h1 (by omega),
        add_zero, add_zero]) hα hβ hγ
  simp only [X, Y, add_mul, sum_add_distrib] at A G ⊢
  linear_combination A + G

theorem X_skew (i j : ℕ) : X i j = -X j i := by
  unfold X
  rw [tab_skew a_odd i j, tab_skew g_odd i j, neg_add]

theorem X_low (i j : ℕ) (h : i + j < 30) : X i j = 0 := by
  unfold X tab
  rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- On the total `30` only the older carrier is present. -/
theorem X_col (u : ℕ) (h : u ≤ 30) : X (30 - u) u = a u := by
  unfold X tab
  rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero]

theorem band : Band X Y 35 1 5 0 5 5 pulse5 where
  X_skew := X_skew
  Y_skew := tab_skew c_odd
  X_low := X_low
  Y_low i j h := ite_eq_right (by omega)
  pol := pol
  δ_le := by omega
  d_n := by omega
  d_t := dvd_rfl
  width := by omega
  odd x := by rw [Nat.cast_zero, zero_sub, SkewExistenceAyb.Terminal.Witness.f_odd]
  blank x h1 h2 := by
    have : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  least i h := by
    have key : ∀ j : ZMod 5, (∀ x, pulse5 x = pulse5 (x - j)) → j = 0 := by decide +kernel
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd i 5).1 (key _ h)
  actual j j0 j1 off := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le j0
    have k5 : ¬5 ∣ k := fun h => off (by exact_mod_cast h)
    have kn : k ≤ 35 := by omega
    have k0 : k ≠ 0 := fun h => k5 (h ▸ dvd_zero 5)
    have k35 : k ≠ 35 := fun h => k5 (h ▸ by omega)
    have e : tabX X 35 0 0 k = X (35 - k) k := by
      unfold tabX zent
      rw [ite_eq_left (by omega)]
      congr 1
      omega
    have h30 : 35 - k + k = 35 := by omega
    rw [e, Int.cast_natCast]
    unfold X tab g
    rw [h30, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), zero_add]
  old i j ne h := by
    unfold X tab at ne
    rw [ite_eq_right (show i + j ≠ 35 by omega), add_zero] at ne
    split_ifs at ne with k
    · unfold a at ne
      split_ifs at ne <;> first | omega | exact absurd rfl ne
    · exact absurd rfl ne

end LagWitness

open LagWitness in
/-- **Non-vacuity past the lag**: every field of `LagCarrier` holds with `n = 35`, `e = 1`,
`δ = 0`, `d = t = 5`, `s = 6 > R = 5`, `p = L = Q = 10`, with nonzero carriers and pulse. -/
theorem lag_witness : LagCarrier X Y 35 1 0 5 5 6 10 10 10 SkewExistenceAyb.Terminal.Witness.f := by
  have C0 : ∀ i : ℕ, i ≤ 35 → tabC Y 35 0 (i : ℤ) = c i := by
    intro i hi
    unfold tabC zent
    rw [ite_eq_left (by omega), show ((35 : ℕ) - (i : ℤ)).toNat = 35 - i by omega,
      show ((i : ℤ) + (0 : ℕ)).toNat = i by omega]
    exact ite_eq_left (by omega)
  have zero : ∀ u, 0 < u → ∀ i : ℤ, tabC Y 35 u i = 0 := by
    intro u u0 i
    unfold tabC zent
    split_ifs with h
    swap
    · rfl
    exact ite_eq_right (by omega)
  have grid : ∀ i : ℤ, tabC Y 35 0 i ≠ 0 → (5 : ℤ) ∣ i := by
    intro i h
    unfold tabC zent at h
    split_ifs at h with k
    swap
    · exact absurd rfl h
    unfold Y tab at h
    split_ifs at h with k'
    swap
    · exact absurd rfl h
    unfold c at h
    split_ifs at h with k'' <;> first | omega | exact absurd rfl h
  exact
    { band := band
      d_L := by omega
      L_p := dvd_rfl
      p_m := by omega
      p_Q := dvd_rfl
      Q_pos := by omega
      big := by omega
      t_pos := by omega
      tL := by omega
      below := fun x hx y => by
        unfold Y tab
        split_ifs with h
        swap
        · rfl
        unfold c
        split_ifs <;> first | rfl | omega
      X_zero := fun i => by
        have a0 : a 0 = 0 := rfl
        have g0 : g 0 = 0 := rfl
        unfold X tab
        rw [a0, g0, ite_self, ite_self, add_zero]
      old := fun i j ne h => by
        unfold X tab at ne
        rw [ite_eq_right (show i + j ≠ 35 by omega), add_zero] at ne
        split_ifs at ne with k
        · unfold a at ne
          split_ifs at ne <;> first | omega | exact absurd rfl ne
        · exact absurd rfl ne
      col_supp := fun u ne => by
        rcases le_or_gt u 30 with h | h
        · rw [show 35 - 5 - u = 30 - u by omega, X_col u h] at ne
          unfold a at ne
          split_ifs at ne <;> first | omega | exact absurd rfl ne
        · rw [show 35 - 5 - u = 0 by omega, X_skew] at ne
          refine absurd ?_ ne
          have a0 : a 0 = 0 := rfl
          have g0 : g 0 = 0 := rfl
          unfold X tab
          rw [a0, g0, ite_self, ite_self, add_zero, neg_zero]
      col_gen := by
        have gen : AddSubgroup.closure
            {z : ZMod 3 | ∃ i, i < 3 ∧ X (30 - i * 10) (i * 10) ≠ 0 ∧ (i : ZMod 3) = z} = ⊤ := by
          have one : (1 : ZMod 3) ∈ AddSubgroup.closure
              {z : ZMod 3 | ∃ i, i < 3 ∧ X (30 - i * 10) (i * 10) ≠ 0 ∧ (i : ZMod 3) = z} := by
            refine AddSubgroup.subset_closure ⟨1, by omega, ?_, Nat.cast_one⟩
            rw [X_col _ (by omega)]
            decide
          refine eq_top_iff.2 fun z _ => ?_
          have e : z.val • (1 : ZMod 3) = z := by rw [nsmul_one, ZMod.natCast_zmod_val]
          exact e ▸ AddSubgroup.nsmul_mem _ one z.val
        exact gen
      lead := by
        rw [X_col _ (by omega)]
        decide
      pivot := by
        rw [C0 5 (by omega)]
        decide
      C_period := fun x x0 xn => by
        rw [C0 _ (by omega), C0 _ (by omega)]
        unfold c
        by_cases h : 5 ∣ x
        · have h1 : 0 < x + 10 ∧ x + 10 < 35 ∧ 5 ∣ x + 10 := by omega
          have h2 : 0 < x ∧ x < 35 ∧ 5 ∣ x := by omega
          rw [ite_eq_left h1, ite_eq_left h2, Nat.add_mod_right]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      pulse := fun h => absurd rfl h
      upto := by omega
      foreign := by omega
      ih := fun u _ => by
        refine ⟨fun _ i h => ?_, fun _ i h => ?_⟩
        · rcases Nat.eq_zero_or_pos u with rfl | u0
          · exact ⟨grid i h, by simpa using grid i h⟩
          · exact absurd (zero u u0 i) h
        · exact absurd (zero u (by omega) i) h
      regular := fun y _ _ => zero 6 (by omega) y }

end SkewExistenceAyb.TermWindows
