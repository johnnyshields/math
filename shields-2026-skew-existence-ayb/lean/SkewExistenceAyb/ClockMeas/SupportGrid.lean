/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.Support
import SkewExistenceAyb.ClockMeas.SignedGrid

/-!
# The `k`-grid through cost `G - 1` and the signed end data

`subsec:signed-measure` of `shields-2026-skew-existence-ayb.tex`: the measurement on `b₀ = k`.
With `A = N - w = M₀ + a`, the lists `x_i^v = U_{i-a}^{a+v}` of the gridded reading are
supported on `k` on both axes through every cost `v < G`, given at each cost `v > w` the support
paragraph and the zero below the lag on each regular class.  Then `k ∣ E` and
`eq:signed-end-data` holds with `b = k`.
-/

namespace SkewExistenceAyb.ClockMeas

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Caps
  SkewExistenceAyb.LagMarker

variable {F G : Diagram} {N D w M₀ a : ℕ}

private theorem low_row (h : Coequal F G N) (hD : 0 < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) (φ : PowerSeries HField) {p : ℕ} (hp : p < D)
    (hpN : D ≤ N) (q : ℕ) : substXY φ (ent h.xM) p q = 0 := by
  unfold substXY
  refine sum_eq_zero fun i hi => sum_eq_zero fun j _ => ?_
  have := mem_range.mp hi
  by_cases hj : j ≤ N
  · rw [rows_below_lag h hD low (by omega : i < D) (by omega) j hj, mul_zero]
  · rw [show ent h.xM i j = 0 from dite_eq_right (by omega), mul_zero]

/-- **`eq:signed-end-data` from the support paragraphs.**  `support` supplies, at each cost
`w < c < G'` and given the grid at smaller costs, the inputs of `SupportData.grid_step` at the
step `k`: the support data of the tables and the zero below the lag on each regular class. -/
theorem signed_end_data_of_support (h : Coequal F G N) {k G' d p : ℕ}
    (hD : 0 < D) (hG : G' ∣ D) (A_eq : N - w = M₀ + a) (GA : G' ∣ N - w)
    (kG : k ∣ G') (ka : k ∣ a) (wk : w < k) (Dd : D + G' ≤ d) (dp : d ≤ 2 * p)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : PowerSeries.coeff 1 φ = 1)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (grid : ∀ p q, p + q ≤ N → substXY φ (ent h.xM) p q ≠ 0 → G' ∣ p ∧ G' ∣ q)
    (input : substXY φ (ent h.xM) D (N - (D + w)) ≠ 0)
    (last : ∀ a < N - (D + w), substXY φ (ent h.xM) D a = 0)
    {p' h' R : ℕ}
    (support : ∀ c, w < c → c < G' →
      (∀ v < c, ∀ z : ℤ, (M₀ : ℤ) - N ≤ z → z ≤ M₀ →
        chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ (a + v : ℕ) z ≠ 0 →
        (k : ℤ) ∣ z ∧ k ∣ v) →
      ∃ (V : ℤ → ℤ → HField) (hU hV : ℤ) (β : ℕ) (ψ : ZMod k → HField),
        SupportData (chronTab (boxTab (substXY φ (ent h.xM)) N) M₀) V M₀ N hU hV
            a β c k p' h' R ψ ∧ NeZero p' ∧
          ∀ z0 : ZMod k, z0 ≠ 0 → z0 + (c : ZMod k) ≠ 0 →
            ∃ z : ℤ, -((a + c : ℕ) : ℤ) < z ∧ z < M₀ ∧ z + (a + c : ℕ) ≤ N ∧
              (z : ZMod k) = z0 ∧
              chronTab (boxTab (substXY φ (ent h.xM)) N) M₀ (a + c : ℕ) z = 0) :
    (∀ I J, N - w < I + J → I + J < N - w + G' → substXY φ (ent h.xM) I J ≠ 0 →
      k ∣ I ∧ k ∣ J) ∧
    k ∣ D ∧ D + k ≤ d ∧ (∀ t, 2 ≤ t → t ≤ k → PowerSeries.coeff t φ = 0) ∧
      (∀ j, 0 < j → j < k →
        ent h.xM D (N - (D + w) + j) = 0 ∧ ∀ a ≤ N, ent h.xM (D + j) a = 0) ∧
      EndData F G N D w ∧
      ∃ (P Zs : Diagram) (C : CapData F G P Zs N D w),
        Coequal P (rotate Zs) (D + w) ∧
        (∀ j < k, uA (isConnectedSkew_rotate C.right) j = uA C.left j) ∧
        labels P D w = labels F (N - w) w ∧ labels (rotate Zs) 0 w = labels F 0 w ∧
        labels F D w ∩ labels G D w = labels F (N - w) w ∧
        labels F (N - (D + w)) w ∪ labels G (N - (D + w)) w = labels F 0 w := by
  have G0 : 0 < G' := Nat.pos_of_dvd_of_pos hG hD
  have GD : G' ≤ D := Nat.le_of_dvd hD hG
  have kG' : k ≤ G' := Nat.le_of_dvd G0 kG
  have mN : D + w < N := by
    by_contra c
    apply input
    rw [show N - (D + w) = 0 by omega]
    unfold substXY
    refine sum_eq_zero fun a _ => sum_eq_zero fun q hq => ?_
    have := mem_range.mp hq
    rw [show q = 0 by omega, ent_column_zero, mul_zero]
  have kM : k ∣ M₀ := (Nat.dvd_add_left ka).1 (A_eq ▸ kG.trans GA)
  set X := substXY φ (ent h.xM) with hX
  have skew : ∀ I J, X I J = -X J I := Signed.substXY_skew h φ
  -- a nonzero entry has both exponents past the lag row
  have rows : ∀ I J, X I J ≠ 0 → D ≤ I ∧ D ≤ J := fun I J nz => by
    constructor
    · by_contra c
      exact nz (low_row h hD low φ (by omega) (by omega) J)
    · by_contra c
      have z : X J I = 0 := low_row h hD low φ (by omega : J < D) (by omega) I
      exact nz (by rw [skew, z, neg_zero])
  -- the grid through every cost below `G'`
  have through : ∀ v ≤ G' - 1, ∀ z : ℤ, (M₀ : ℤ) - N ≤ z → z ≤ M₀ →
      chronTab (boxTab X N) M₀ (a + v : ℕ) z ≠ 0 → (k : ℤ) ∣ z ∧ k ∣ v := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro hv z z0 z1 nz
      by_cases hw : v ≤ w
      · unfold chronTab zent at nz
        split_ifs at nz with c
        swap
        · exact absurd rfl nz
        unfold boxTab at nz
        split_ifs at nz with c'
        swap
        · exact absurd rfl nz
        have g := grid _ _ (by omega) nz
        have s : ((M₀ : ℤ) - z).toNat + (z + ((a + v : ℕ) : ℤ)).toNat = N - w + v := by omega
        have dv : G' ∣ v := (Nat.dvd_add_right GA).1 (s ▸ g.1.add g.2)
        have v0 : v = 0 := Nat.eq_zero_of_dvd_of_lt dv (by omega)
        have zd : (G' : ℤ) ∣ (M₀ : ℤ) - z := by
          have := Int.natCast_dvd_natCast.2 g.1
          rwa [Int.toNat_of_nonneg c.1] at this
        refine ⟨?_, v0 ▸ dvd_zero _⟩
        have := dvd_sub (Int.natCast_dvd_natCast.2 kM) ((Int.natCast_dvd_natCast.2 kG).trans zd)
        rwa [sub_sub_cancel] at this
      · obtain ⟨V, hU, hV, β, ψ, S, ne', lag⟩ :=
          support v (by omega) (by omega) fun u hu => ih u hu (by omega)
        exact S.grid_step lag z z0 z1 nz
  have kgrid : ∀ I J, N - w < I + J → I + J < N - w + G' → X I J ≠ 0 → k ∣ I ∧ k ∣ J := by
    intro I J lo hi nz
    obtain ⟨DI, DJ⟩ := rows I J nz
    have IA : I ≤ N - w := by omega
    have JA : J ≤ N - w := by omega
    have e : chronTab (boxTab X N) M₀ (a + (I + J - (N - w)) : ℕ) ((M₀ : ℤ) - I) = X I J := by
      unfold chronTab zent
      have c : 0 ≤ (M₀ : ℤ) - ((M₀ : ℤ) - I)
          ∧ 0 ≤ (M₀ : ℤ) - I + ((a + (I + J - (N - w)) : ℕ) : ℤ) := by omega
      rw [ite_eq_left c, show ((M₀ : ℤ) - ((M₀ : ℤ) - I)).toNat = I by omega,
        show ((M₀ : ℤ) - I + ((a + (I + J - (N - w)) : ℕ) : ℤ)).toNat = J by omega]
      exact boxTab_of_le _ (by omega) (by omega)
    have r := through (I + J - (N - w)) (by omega) ((M₀ : ℤ) - I) (by omega) (by omega)
      (by rwa [e])
    have kI : k ∣ I := by
      have := dvd_sub (Int.natCast_dvd_natCast.2 kM) r.1
      rw [sub_sub_cancel] at this
      exact Int.natCast_dvd_natCast.1 this
    refine ⟨kI, (Nat.dvd_add_right kI).1 ?_⟩
    rw [show I + J = N - w + (I + J - (N - w)) by omega]
    exact Nat.dvd_add (kG.trans GA) r.2
  exact ⟨kgrid, signed_end_data_of_grid h hD hG GA h0 h1 (dvd_foldDivisor kG kgrid) Dd dp wk low
    ne grid input last⟩

end SkewExistenceAyb.ClockMeas
