/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Coefficient.LagTests
import SkewExistenceAyb.Clocks.Support

/-!
# A shortest missing representative

The zero of `subsec:clock-lag` on each regular class of step `g`: a whole row of the gridded
reading below or just above the lag vanishes, so the list at every cost vanishes at a site of
that class.

The two inputs which the paper takes from `lem:holder-price` are hypotheses here: the rows of the
two words agree below the lag (`low`), and the common change of variable is tangent to the
identity below `K` (`flat`).  The remaining hypotheses are those of `lem:lag-marker` at cutoff
`K`, supplied by the visible `K`-grid; its vertical test is proved from the earlier grid.
-/

namespace SkewExistenceAyb

open Finset SkewGluing Coefficient
open PowerSeries (coeff)

variable {F G : Diagram} {N : ℕ}

/-- The data of the lag at a new cost.  `D` is the lag, `K` the divisor attained first at the
relative cost `U₀`, `Ω = C - γ` the through-span cost and `J₀ = Ω - U₀`. -/
structure LagData (h : Coequal F G N) (φ : PowerSeries HField) (M₀ γ g K D U₀ Ω c : ℕ) :
    Prop where
  unit : PowerSeries.constantCoeff φ = 0
  tangent : coeff 1 φ = 1
  base_le : M₀ ≤ N
  through : γ + Ω = N - M₀
  step_gt : 1 < g
  step_divisor : g ∣ K
  step_base : g ∣ M₀
  divisor_pos : 0 < K
  divisor_lag : K ∣ D
  lag_le : K ≤ D
  lag_base : D + g ≤ M₀
  first_le : U₀ ≤ Ω
  post_span : Ω < c
  before : c < U₀ + K
  /-- The grid at the smaller costs, through the span at `g`. -/
  earlier : ∀ v < c, ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ →
    chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ (γ + v : ℕ) w ≠ 0 → (g : ℤ) ∣ w ∧ g ∣ v
  /-- From `lem:holder-price`: the two words agree below the lag. -/
  low : ∀ i < D, uA h.left i = uA h.right i
  /-- From `lem:holder-price`: the change of variable is trivial below `K`. -/
  flat : ∀ t, 2 ≤ t → t ≤ g → coeff t φ = 0
  /-- The remaining hypotheses of `lem:lag-marker` when the lag is `K`. -/
  marker : D = K → uA h.left D ≠ uA h.right D ∧
    (∀ j, 0 < j → j < g → ∀ y, D + (Ω - U₀) < y → y ≤ D + j → y + (D + (Ω - U₀)) ≤ N →
      ent h.xM (y + D) (N - (y + (D + (Ω - U₀)))) = 0) ∧
    (∀ j, 0 < j → j < g → ∀ i c', D < i → i ≤ D + max (Ω - U₀) j → i ≤ c' → c' ≤ N →
      ent h.xM i (N - c') = 0) ∧
    ent h.xM D (N - (D + (Ω - U₀))) ≠ 0 ∧ ∀ a < N - (D + (Ω - U₀)), ent h.xM D a = 0

/-- A row of the substituted differences which vanishes on the box gives a zero of the list at
every cost. -/
private theorem list_zero_of_row {M₀ m : ℕ} {M : ℕ → ℕ → HField} (row : m ≤ N → ∀ q ≤ N, M m q =
    0) (u : ℤ) :
    chronTab (boxTab M N) M₀ u ((M₀ : ℤ) - m) = 0 := by
  unfold chronTab zent
  split_ifs with c
  · rw [show ((M₀ : ℤ) - (M₀ - m)).toNat = m by omega]
    unfold boxTab
    split_ifs with d
    · exact row d.1 _ d.2
    · rfl
  · rfl

/-- Rows below the lag vanish after the substitution too. -/
private theorem substXY_row_below {D m : ℕ} (h : Coequal F G N) (hD : 0 < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (hm : m < D) (hmN : m ≤ N)
    (φ : PowerSeries HField) (q : ℕ) : substXY φ (ent h.xM) m q = 0 := by
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun r _ => ?_
  rw [mem_range] at hp
  have : ent h.xM p r = 0 := by
    by_cases hr : r ≤ N
    · exact rows_below_lag h hD low (by omega) (by omega) r hr
    · unfold ent
      exact dite_eq_right fun c => by omega
  rw [this, mul_zero]

/-- **The zero of `subsec:clock-lag`**: on each nonzero class modulo `g` the list at cost `c`
vanishes at a fitted site. -/
theorem LagData.lag_zero {h : Coequal F G N} {φ : PowerSeries HField}
    {M₀ γ g K D U₀ Ω c : ℕ} (L : LagData h φ M₀ γ g K D U₀ Ω c) (z0 : ZMod g) (hz : z0 ≠ 0) :
    ∃ w : ℤ, -((γ + c : ℕ) : ℤ) < w ∧ w < M₀ ∧ w + (γ + c : ℕ) ≤ N ∧ (w : ZMod g) = z0 ∧
      chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ (γ + c : ℕ) w = 0 := by
  have g1 := L.step_gt
  have : NeZero g := ⟨by omega⟩
  -- the representative `d` of `-z0`
  set d : ℕ := (-z0).val with hd
  have d0 : 0 < d := Nat.pos_of_ne_zero fun e =>
    hz (neg_eq_zero.1 ((ZMod.val_eq_zero _).1 e))
  have dg : d < g := ZMod.val_lt _
  have dc : (d : ZMod g) = -z0 := ZMod.natCast_zmod_val _
  have gK : g ≤ K := Nat.le_of_dvd L.divisor_pos L.step_divisor
  have D0 : 0 < D := lt_of_lt_of_le L.divisor_pos L.lag_le
  have hK0 : (K : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 L.step_divisor
  have hM0 : (M₀ : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 L.step_base
  have t := L.through
  have bl := L.base_le
  have lb := L.lag_base
  have fl := L.first_le
  have ps := L.post_span
  have bf := L.before
  have KD := L.lag_le
  -- a vanishing row `m` in the class gives the zero
  have finish : ∀ m : ℕ, (m : ZMod g) = -z0 → 0 < m → c - Ω ≤ m → m ≤ D + g - 1 →
      (m ≤ N → ∀ q ≤ N, substXY φ (ent h.xM) m q = 0) →
      ∃ w : ℤ, -((γ + c : ℕ) : ℤ) < w ∧ w < M₀ ∧ w + (γ + c : ℕ) ≤ N ∧ (w : ZMod g) = z0 ∧
        chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ (γ + c : ℕ) w = 0 := by
    intro m mc m0 fit mD row
    refine ⟨(M₀ : ℤ) - m, by omega, by omega, by omega, ?_, list_zero_of_row row _⟩
    push_cast
    rw [hM0, mc]
    ring
  by_cases hDK : D = K
  swap
  · -- `D ≥ 2K`: the row `K + d` is below the lag
    have D2 : 2 * K ≤ D := by
      obtain ⟨k, hk⟩ := L.divisor_lag
      have : k ≠ 1 := fun e => hDK (by rw [hk, e, mul_one])
      have : k ≠ 0 := fun e => by rw [hk, e, mul_zero] at D0; omega
      rw [hk, mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    refine finish (K + d) (by rw [Nat.cast_add, hK0, zero_add, dc]) (by omega) (by omega)
      (by omega) fun mN q _ => substXY_row_below h D0 L.low (by omega) mN φ q
  by_cases fit : c - Ω ≤ K - g + d
  · -- the row `K - g + d` is fitted and below the lag
    refine finish (K - g + d) ?_ (by omega) fit (by omega)
      fun mN q _ => substXY_row_below h D0 L.low (by omega) mN φ q
    rw [Nat.cast_add, Nat.cast_sub gK, hK0, ZMod.natCast_self, sub_zero, zero_add, dc]
  -- the missing representative: the row `D + d` by the vertical test
  obtain ⟨ne, far, visible, input, last⟩ := L.marker hDK
  have hJ : Ω - U₀ < D := by omega
  have cost : U₀ + d < c := by omega
  have test : substXY φ (ent h.xM) (D + d) (N - (D + (Ω - U₀))) = 0 := by
    have off : ¬ (g : ℤ) ∣ (M₀ : ℤ) - (D + d : ℕ) := by
      intro e
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 e
      push_cast at this
      rw [hM0, hDK, hK0, dc, zero_add, zero_sub, neg_neg] at this
      exact hz this
    have z : chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ (γ + (U₀ + d) : ℕ)
        ((M₀ : ℤ) - (D + d : ℕ)) = 0 :=
      by_contra fun e => off (L.earlier _ cost _ (by omega) (by omega) e).1
    unfold chronTab zent at z
    rw [ite_eq_left (by omega)] at z
    rw [show ((M₀ : ℤ) - (M₀ - (D + d : ℕ))).toNat = D + d by omega,
      show ((M₀ : ℤ) - (D + d : ℕ) + (γ + (U₀ + d) : ℕ)).toNat = N - (D + (Ω - U₀)) by omega,
      boxTab_of_le _ (by omega) (by omega)] at z
    exact z
  have V := vertical_row h D0 (J₀ := Ω - U₀) (j := d) hJ d0 (by omega) L.low ne
    (far d d0 dg) (visible d d0 dg) input last L.unit L.tangent
    (fun t t2 td => L.flat t t2 (by omega)) test
  exact finish (D + d) (by rw [Nat.cast_add, hDK, hK0, zero_add, dc]) (by omega) (by omega)
    (by omega) fun _ q hq => V.2 q hq

/-- **Support before counting, from the lag.**  On actual words the zero on each regular class
is supplied by `subsec:clock-lag`, so the list at the new cost is gridded on `g`. -/
theorem LagData.grid_step {h : Coequal F G N} {φ : PowerSeries HField}
    {M₀ γ g K D U₀ Ω c a p h' R : ℕ} {hU hV : ℤ} {V : ℤ → ℤ → HField} {ψ : ZMod g → HField}
    [NeZero p] (L : LagData h φ M₀ γ g K D U₀ Ω c)
    (S : SupportData (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀) V M₀ N hU hV γ a c g p h' R
      ψ) :
    ∀ w : ℤ, (M₀ : ℤ) - N ≤ w → w ≤ M₀ →
      chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ (γ + c : ℕ) w ≠ 0 →
      (g : ℤ) ∣ w ∧ g ∣ c :=
  S.grid_step fun z0 hz _ => L.lag_zero z0 hz

end SkewExistenceAyb
