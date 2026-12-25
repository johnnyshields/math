/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.Marker
import SkewExistenceAyb.OriginalStop.Dates

/-!
# Grid support before the original stop

`lem:original-stop` uses one common normalized table. Beyond the visible costs, a grade
strictly between the first attaining date and that date plus its divisor is nonsimultaneous.
The marker step then extends the grid by induction; it is only applied where the actual
pivot clears every required row.
-/

namespace SkewExistenceAyb.OriginalStop

open SkewGluing SkewExistenceAyb PowerSeries

private theorem not_dvd_in_stop_gap {K U r : ℕ} (KU : K ∣ U) (Ur : U < r) (rUK : r < U + K) :
    ¬K ∣ r := by
  intro hr
  exact (not_le_of_gt (show r - U < K by omega))
    (Nat.le_of_dvd (by omega : 0 < r - U) (Nat.dvd_sub hr KU))

/-- The unchanged leading pulse supplies the grade-zero anchor. On the foreign grade both
anchor sites are measured; no claim about a simultaneous `d`-pair is needed. -/
theorem leading_anchor_of_profile {X : ℕ → ℕ → HField} {n a H Q d : ℕ}
    {P : ZMod d → HField} (dH : d ∣ H) (dQ : d ∣ Q) (Ha : 0 < H + a) (HQ : H + Q < n)
    (profile : ∀ s : ℤ, 0 < s + a → s < n → (¬(d : ℤ) ∣ s ∨ ¬(d : ℤ) ∣ s + a) →
      tabZ X n a 0 s = P s) (off : ¬d ∣ a) :
    tabZ X n a 0 (H + Q) = tabZ X n a 0 H := by
  have off' (s : ℤ) (ds : (d : ℤ) ∣ s) : ¬(d : ℤ) ∣ s + a := fun h =>
    off (Int.natCast_dvd_natCast.1 ((dvd_add_right ds).1 h))
  have dH' := Int.natCast_dvd_natCast.2 dH
  have dQ' := Int.natCast_dvd_natCast.2 dQ
  rw [profile _ (by omega) (by omega) (Or.inr (off' _ (dvd_add dH' dQ'))),
    profile _ (by omega) (by omega) (Or.inr (off' _ dH'))]
  simp only [Int.cast_add, Int.cast_natCast, (ZMod.natCast_eq_zero_iff Q d).2 dQ, add_zero]

/-- The grid induction in `lem:original-stop`. Above the first lag multiple all needed zero
rows are below the lag. At the first multiple, the actual pivot bounds the attaining date
and pays the marker fit. The constructor is used only for the previously proved grid. -/
theorem grid_before_original_stop {F G : Diagram} {n e a H Q J B K U₀ d ℓ N h j₀ lag J₀ : ℕ}
    {c : ZMod ℓ → HField} [NeZero ℓ] [NeZero N] [NeZero d] (co : Coequal F G (n + e))
    {ψ : PowerSeries HField} (ψ0 : constantCoeff ψ = 0) (ψ1 : coeff 1 ψ = 1)
    (Jbound : J ≤ U₀ + K) (Jℓ : J ≤ d * ℓ) (JR : J ≤ H + a)
    (Ue : U₀ ≤ e) (KU : K ∣ U₀) (KH : K ∣ H) (Kp : K ∣ d * (ℓ * N))
    (dB : d ∣ B) (Klag : K ∣ lag)
    (counted : countedDivisor (substXY ψ (ent co.turn.xM)) n e B (e + 1) = K)
    (first : ∀ u < U₀, countedDivisor (substXY ψ (ent co.turn.xM)) n e B (u + 1) ≠ K)
    (leadGrid : ∀ u v, substXY ψ (ent co.turn.xM) u v ≠ 0 → u + v = n → B ∣ u ∧ B ∣ v)
    (visible : ∀ u v, substXY ψ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + e → d ∣ u ∧ d ∣ v)
    (stages : ∀ r < J, (∀ u v, substXY ψ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r →
      d ∣ u ∧ d ∣ v) →
      StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q r d ℓ N h j₀ c)
    (P : ZMod d → HField) (odd : ∀ x, P (-(a : ZMod d) - x) = -P x)
    (least : ∀ s : ZMod d, (∀ x, P (x + s) = P x) → s = 0)
    (profile : ∀ s : ℤ, 0 < s + a → s < n → (¬(d : ℤ) ∣ s ∨ ¬(d : ℤ) ∣ s + a) →
      tabZ (substXY ψ (ent co.xM)) n a 0 s = P s)
    (col_supp : ∀ u, substXY ψ (ent co.xM) (n - H - u) u ≠ 0 → d * (ℓ * N) ∣ u)
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / (d * (ℓ * N))) | ∃ i, i < (n - H) / (d * (ℓ * N)) ∧
        substXY ψ (ent co.xM) (n - H - i * (d * (ℓ * N))) (i * (d * (ℓ * N))) ≠ 0 ∧
        (i : ZMod ((n - H) / (d * (ℓ * N)))) = z} = ⊤)
    (col_lead : substXY ψ (ent co.xM) (n - H - Q) Q ≠ 0)
    (lag0 : 0 < lag) (lagn : lag + d ≤ n) (J₀e : J₀ ≤ e)
    (below : ∀ u < lag, ∀ v, substXY ψ (ent co.turn.xM) u v = 0)
    (input : substXY ψ (ent co.turn.xM) lag (n + e - (lag + J₀)) ≠ 0)
    (last : ∀ z < n + e - (lag + J₀), substXY ψ (ent co.turn.xM) lag z = 0) :
    ∀ r < J, ∀ u v, substXY ψ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r → d ∣ u ∧ d ∣ v := by
  have ds := visible lag (n + e - (lag + J₀)) input (by omega)
  have dK : d ∣ K := counted ▸ (dvd_countedDivisor_of_grid dB (fun r hr u v ne fit =>
    visible u v ne (by omega)))
  have K0 := Nat.pos_of_dvd_of_pos Klag lag0
  have dKle := Nat.le_of_dvd K0 dK
  have Kle := Nat.le_of_dvd lag0 Klag
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro rJ
    by_cases re : r ≤ e
    · exact fun u v ne fit => visible u v ne (by omega)
    have D := stages (r - 1) (by omega) (ih (r - 1) (by omega) (by omega))
    have dU : d ∣ e - J₀ := by
      have dv := Nat.dvd_sub (dvd_add ds.1 ds.2) D.q_n
      rwa [show lag + (n + e - (lag + J₀)) - n = e - J₀ by omega] at dv
    have off : ¬d * (ℓ * N) ∣ H + r := by
      intro pr
      exact not_dvd_in_stop_gap KU (by omega) (by omega) ((Nat.dvd_add_right KH).1 (Kp.trans pr))
    have support_of_rows
        (rows : ∀ x, 0 < x → x < d → lag + x < r - e + d → ∀ v ≤ n + e,
          substXY ψ (ent co.turn.xM) (lag + x) v = 0) :=
      D.grid_step_lag (by omega : e < r) (by omega) (by omega) P odd least profile
        (D.period_above col_supp col_gen col_lead (by omega) (by omega) (by omega) off)
        ds.1 lag0 (by omega) lagn (fun u v hu => below u hu v) rows
    by_cases atFirst : lag = K
    · have firstU : U₀ ≤ e - J₀ := by
        apply first_attainment_le_pivot counted first leadGrid D.Y_skew J₀e (by omega)
        simpa only [← atFirst] using input
      exact grid_step_marker co ψ0 ψ1 D (by omega) (by omega) (by omega) P odd least profile
        col_supp col_gen col_lead off ds.1 lag0 lagn (by omega) J₀e dU below input last
    · have later : 2 * K ≤ lag := by
        obtain ⟨m, hm⟩ := Klag
        have hm0 : m ≠ 0 := by intro e; simp [hm, e] at lag0
        have hm1 : m ≠ 1 := by intro e; exact atFirst (by simp [hm, e])
        have h := Nat.mul_le_mul_left K (show 2 ≤ m by omega)
        rwa [← hm, Nat.mul_comm K 2] at h
      exact support_of_rows fun x x0 _ no _ _ => False.elim (by omega)

end SkewExistenceAyb.OriginalStop
