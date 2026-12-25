/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.PhysicalStages

/-!
# The step `q = E` of `lem:original-stop`

The stop `J` is selected from the first attaining date, and the grid on the trial divisor `d`
gives `d ∣ E`.  The data are then taken again at the trial divisor `E`, with the leading cycle
read on the coarser grid and one variable normalizing every grade with `E ∤ a + r`, so that
`eq:original-stop` holds.

Still assumed: the data of `eq:first-lower-data` and of the physical stop, including the anchor
at grade zero through the profile.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewGluing SkewExistenceAyb PowerSeries

/-- A cycle supported on the multiples of `m` is read on the coarser grid: it stays odd, with no
period. -/
private theorem coarse_cycle {K : Type*} [Field K] {ℓ ℓ' m h h' : ℕ} [NeZero ℓ] (m0 : 0 < m)
    (hℓ : ℓ = m * ℓ') (hh : h = m * h') (c : ZMod ℓ → K)
    (supp : ∀ y, c y ≠ 0 → m ∣ y.val) (odd : ∀ x, c ((h : ZMod ℓ) - x) = -c x)
    (least : ∀ s : ZMod ℓ, (∀ x, c (x + s) = c x) → s = 0) :
    ∃ c' : ZMod ℓ' → K, (∀ t : ℤ, c' t = c (((m : ℤ) * t : ℤ) : ZMod ℓ)) ∧
      (∀ x, c' ((h' : ZMod ℓ') - x) = -c' x) ∧
      (∀ s : ZMod ℓ', (∀ x, c' (x + s) = c' x) → s = 0) ∧
      ((h' : ZMod ℓ') = 0 ↔ (h : ZMod ℓ) = 0) := by
  have mZ : (m : ℤ) ≠ 0 := by exact_mod_cast m0.ne'
  set g : ℤ →+ ZMod ℓ := (Int.castAddHom (ZMod ℓ)).comp (AddMonoidHom.mulLeft (m : ℤ)) with hg
  have gℓ : g ℓ' = 0 := by
    change (((m : ℤ) * ℓ' : ℤ) : ZMod ℓ) = 0
    rw [← Nat.cast_mul, ← hℓ, Int.cast_natCast, ZMod.natCast_self]
  set f := ZMod.lift ℓ' ⟨g, gℓ⟩
  have fc : ∀ t : ℤ, f t = (((m : ℤ) * t : ℤ) : ZMod ℓ) := fun t => ZMod.lift_coe _ _ t
  have finj : ∀ x, f x = 0 → x = 0 := by
    intro x hx
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective x
    rw [fc, ZMod.intCast_zmod_eq_zero_iff_dvd, hℓ, Nat.cast_mul, mul_dvd_mul_iff_left mZ] at hx
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have fh : f (h' : ZMod ℓ') = (h : ZMod ℓ) := by
    have := fc h'
    rwa [Int.cast_natCast, ← Nat.cast_mul, ← hh, Int.cast_natCast] at this
  have range : ∀ y, c y ≠ 0 → ∃ x, f x = y := by
    intro y hy
    obtain ⟨k, hk⟩ := supp y hy
    refine ⟨((k : ℤ) : ZMod ℓ'), ?_⟩
    rw [fc, ← Nat.cast_mul, ← hk, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun x => c (f x), fun t => congrArg c (fc t), fun x => ?_, fun s per => finj s ?_, ?_⟩
  · simp only [map_sub, fh, odd]
  · refine least _ fun y => ?_
    by_cases hy : ∃ x, f x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [← map_add]
      exact per x
    have z1 : c y = 0 := by
      by_contra c1
      exact hy (range y c1)
    have z2 : c (y + f s) = 0 := by
      by_contra c1
      obtain ⟨x, hx⟩ := range _ c1
      exact hy ⟨x - s, by rw [map_sub, hx, add_sub_cancel_right]⟩
    rw [z1, z2]
  · constructor
    · intro h0
      rw [← fh, h0, map_zero]
    · intro h0
      exact finj _ (by rw [fh, h0])

/-- **`eq:original-stop` from a coequal pair.** At the selected stop `J` the counted divisor `E`
satisfies `d ∣ E ∣ K` and `E ∣ J`; one variable `ψ` then gives the data of `lem:original-stop` at
the trial divisor `E` through the grade `J - 1`, the `E`-grid of `Y'` below `J`, and the
`E`-period of every `Z^v`, `v < E`. -/
theorem ending_divisor_of_coequal_with_dates {F G : Diagram} {n e a H Q B K U₀ d ℓ N h j₀ lag J₀ : ℕ}
    {c : ZMod ℓ → HField} [NeZero ℓ] [NeZero N] [NeZero d] (co : Coequal F G (n + e))
    {φ : PowerSeries HField} (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (rawX : ∀ i j, i + j < n - H → ent co.xM i j = 0)
    (rawY : ∀ i j, i + j < n → ent co.turn.xM i j = 0)
    -- the sizes of `eq:first-lower-data`
    (H_pos : 0 < H) (H_le : H ≤ n) (H_eq : H = d * h)
    (p_m : d * (ℓ * N) ∣ n - H) (p_Q : d * (ℓ * N) ∣ Q) (Q_pos : 0 < Q)
    (m_big : 2 * Q + d * (ℓ * N) ≤ n - H)
    (a_le : a ≤ e) (e_lt : e < a + d) (e_lt_L : e < d * ℓ) (a_lt : a < d * ℓ)
    -- the first column
    (col_low : ∀ u < Q, substXY φ (ent co.xM) (n - H - u) u = 0)
    (col_lead : substXY φ (ent co.xM) (n - H - Q) Q ≠ 0)
    (col_supp : ∀ u, substXY φ (ent co.xM) (n - H - u) u ≠ 0 → d * (ℓ * N) ∣ u)
    (col_period : ∀ y, 0 < y → y < H + a → substXY φ (ent co.xM) (n - H - Q) (Q + y) ≠ 0 →
      d * (ℓ * N) ∣ y)
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / (d * (ℓ * N))) | ∃ i, i < (n - H) / (d * (ℓ * N)) ∧
        substXY φ (ent co.xM) (n - H - i * (d * (ℓ * N))) (i * (d * (ℓ * N))) ≠ 0 ∧
        (i : ZMod ((n - H) / (d * (ℓ * N)))) = z} = ⊤)
    -- the earlier support and the leading list
    (old_on_L : ∀ u v, substXY φ (ent co.xM) u v ≠ 0 → u + v < n + a → d * ℓ ∣ u ∧ d * ℓ ∣ v)
    (leading : ∀ s : ℤ, -(e : ℤ) ≤ s → s < n → s ≠ 0 → (d : ℤ) ∣ s →
      (¬((d * ℓ : ℕ) : ℤ) ∣ s - H ∨ (h : ZMod ℓ) ≠ 0) →
      tabC (substXY φ (ent co.turn.xM)) n 0 s = c ((s / d : ℤ) : ZMod ℓ))
    (odd : ∀ x, c ((h : ZMod ℓ) - x) = -c x)
    (least : ∀ s : ZMod ℓ, (∀ x, c (x + s) = c x) → s = 0)
    (d_j0 : d ∣ j₀) (c_j0 : c ((j₀ / d : ℕ) : ZMod ℓ) ≠ 0) (j0_zero : c 0 ≠ 0 → j₀ = 0)
    -- the proper `U^a`-profile, excepting only the simultaneous `L`-pairs at `L ∣ H + a`
    (P : ZMod d → HField) (Podd : ∀ x, P (-(a : ZMod d) - x) = -P x)
    (Pleast : ∀ s : ZMod d, (∀ x, P (x + s) = P x) → s = 0)
    (profile : ∀ s : ℤ, 0 < s + a → s < n →
      ¬(((d * ℓ : ℕ) : ℤ) ∣ (n : ℤ) - s ∧ ((d * ℓ : ℕ) : ℤ) ∣ s + a) →
      tabZ (substXY φ (ent co.xM)) n a 0 s = P s)
    -- the leading divisor
    (dB : d ∣ B) (BH : B ∣ H) (BL : B ∣ d * ℓ)
    (leadGrid : ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v = n → B ∣ u ∧ B ∣ v)
    (leadGen : AddSubgroup.closure
      (leadingShifts (substXY φ (ent co.turn.xM)) n (d * ℓ) (d * (ℓ * N))) =
        AddSubgroup.zmultiples (B : ℤ))
    -- the first attaining date and the size of `M = U₀ + K`
    (Ue : U₀ ≤ e) (KU : K ∣ U₀) (ML : U₀ + K ≤ d * ℓ) (MR : U₀ + K ≤ H + a)
    (j0M : j₀ + (U₀ + K) ≤ d * ℓ)
    (counted : countedDivisor (substXY φ (ent co.turn.xM)) n e B (e + 1) = K)
    (reached : countedDivisor (substXY φ (ent co.turn.xM)) n e B (U₀ + 1) = K)
    (first : ∀ u < U₀, countedDivisor (substXY φ (ent co.turn.xM)) n e B (u + 1) ≠ K)
    (visible : ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + e → d ∣ u ∧ d ∣ v)
    -- the actual lag
    (Klag : K ∣ lag) (lag0 : 0 < lag) (lagn : lag + d ≤ n) (J₀e : J₀ ≤ e)
    (below : ∀ u < lag, ∀ v, ent co.turn.xM u v = 0)
    (input : substXY φ (ent co.turn.xM) lag (n + e - (lag + J₀)) ≠ 0)
    (last : ∀ z < n + e - (lag + J₀), substXY φ (ent co.turn.xM) lag z = 0) :
    ∃ J E ℓ' h' : ℕ, ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
      ExactStopDates (substXY φ (ent co.turn.xM)) n e B K U₀ J ∧
      U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e B J ∧
      d ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = d * ℓ ∧ H = E * h' ∧
      constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ u v, u + v ≤ n + a → substXY ψ (ent co.xM) u v = substXY φ (ent co.xM) u v) ∧
      (∀ u v, u + v ≤ n + (H + a) →
        substXY ψ (ent co.turn.xM) u v = substXY φ (ent co.turn.xM) u v) ∧
      StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q (J - 1) E ℓ' N h'
        j₀ c' ∧
      (∀ r < J, ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r → E ∣ u ∧ E ∣ v) ∧
      (∀ v < E, ∀ y : ℤ, ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + v) → -(e : ℤ) ≤ y →
        y + E + a + v ≤ n + e → y ≠ n → y + E ≠ n → y + a + v ≠ 0 → y + E + a + v ≠ 0 →
        tabZ (substXY ψ (ent co.xM)) n a v (y + E) = tabZ (substXY ψ (ent co.xM)) n a v y) := by
  have d_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have K_pos : 0 < K := Nat.pos_of_dvd_of_pos Klag lag0
  have pQ : d * (ℓ * N) ≤ Q := Nat.le_of_dvd Q_pos p_Q
  have Lp : d * ℓ ∣ d * (ℓ * N) := mul_dvd_mul_left d (dvd_mul_right ℓ N)
  have Lle : d * ℓ ≤ d * (ℓ * N) :=
    Nat.le_of_dvd (Nat.mul_pos d_pos (Nat.mul_pos (NeZero.pos ℓ) (NeZero.pos N))) Lp
  -- off the simultaneous `d`-pairs the profile has no exception
  have dn : (d : ℤ) ∣ (n : ℤ) := by
    have h1 : d ∣ n - H + H :=
      dvd_add ((dvd_mul_right d (ℓ * N)).trans p_m) (H_eq ▸ dvd_mul_right d h)
    rw [Nat.sub_add_cancel H_le] at h1
    exact Int.natCast_dvd_natCast.2 h1
  have dL : (d : ℤ) ∣ ((d * ℓ : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (dvd_mul_right d ℓ)
  have dProfile : ∀ s : ℤ, 0 < s + a → s < n → (¬(d : ℤ) ∣ s ∨ ¬(d : ℤ) ∣ s + a) →
      tabZ (substXY φ (ent co.xM)) n a 0 s = P s := fun s s0 s1 off =>
    profile s s0 s1 fun bad => by
      have h1 : (d : ℤ) ∣ s := by simpa using dvd_sub dn (dL.trans bad.1)
      exact off.elim (fun x => x h1) (fun x => x (dL.trans bad.2))
  -- the stop
  obtain ⟨J, UJ, JM, -, stopJ, firstJ, shortJ⟩ :=
    exists_counted_stop (substXY φ (ent co.turn.xM)) n e K U₀ Ue K_pos KU
  have atStop := countedDivisor_at_stop reached counted UJ
  set E := countedDivisor (substXY φ (ent co.turn.xM)) n e B J with hE
  have EJ : E ∣ J := atStop ▸ stopJ
  have EK : E ∣ K := atStop ▸ stopDivisor_dvd ..
  have EB : E ∣ B := by
    rw [hE]
    exact stopDivisor_dvd ..
  have J_pos : 0 < J := by omega
  -- the grid on `d`, hence `d ∣ E`
  have KB : K ∣ B := counted ▸ stopDivisor_dvd ..
  obtain ⟨-, -, -, -, -, -, dgrid⟩ :=
    grid_of_coequal (J := J) (B := B) (K := K) (U₀ := U₀) (lag := lag) (J₀ := J₀) co φ0 φ1 rawX
      rawY H_pos H_le H_eq p_m p_Q Q_pos m_big a_le e_lt e_lt_L a_lt col_low col_lead col_supp
      col_period col_gen old_on_L leading odd least (by omega) d_j0 c_j0 j0_zero P Podd
      Pleast dProfile J_pos JM (by omega) (by omega) Ue KU BH (BL.trans Lp) dB Klag counted first
      leadGrid visible lag0 lagn J₀e below input last
  obtain ⟨dgrid, dE⟩ := dgrid
  rw [← hE] at dE
  have E_pos : 0 < E := Nat.pos_of_dvd_of_pos EJ J_pos
  have : NeZero E := ⟨E_pos.ne'⟩
  -- the coarser grid
  obtain ⟨m, hm⟩ := dE
  have m0 : 0 < m := Nat.pos_of_ne_zero fun m0 => by simp [hm, m0] at E_pos
  obtain ⟨ℓ', hℓ'⟩ := EB.trans BL
  obtain ⟨h', hh'⟩ := EB.trans BH
  have ℓm : ℓ = m * ℓ' := Nat.eq_of_mul_eq_mul_left d_pos (by rw [hℓ', hm, mul_assoc])
  have hm' : h = m * h' := Nat.eq_of_mul_eq_mul_left d_pos (by rw [← H_eq, hh', hm, mul_assoc])
  have : NeZero ℓ' := ⟨fun z => NeZero.ne ℓ (by rw [ℓm, z, mul_zero])⟩
  have supp : ∀ y : ZMod ℓ, c y ≠ 0 → m ∣ y.val := by
    intro y hy
    rcases Nat.eq_zero_or_pos y.val with y0 | y0
    · rw [y0]
      exact dvd_zero _
    have sL : d * y.val < d * ℓ := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) d_pos
    have s0 : 0 < d * y.val := Nat.mul_pos d_pos y0
    have safe : ¬((d * ℓ : ℕ) : ℤ) ∣ ((d * y.val : ℕ) : ℤ) - H ∨ (h : ZMod ℓ) ≠ 0 := by
      by_cases h0 : (h : ZMod ℓ) = 0
      swap
      · exact Or.inr h0
      refine Or.inl fun bad => ?_
      have LH : d * ℓ ∣ H := by
        rw [H_eq]
        exact mul_dvd_mul_left d ((ZMod.natCast_eq_zero_iff _ _).1 h0)
      have := dvd_add bad (Int.natCast_dvd_natCast.2 LH)
      rw [sub_add_cancel, Int.natCast_dvd_natCast] at this
      exact (not_le_of_gt sL) (Nat.le_of_dvd s0 this)
    have val := leading ((d * y.val : ℕ) : ℤ) (by omega) (by omega) (by omega)
      (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) safe
    rw [show (((d * y.val : ℕ) : ℤ) / d : ℤ) = (y.val : ℤ) by
      rw [Nat.cast_mul, Int.mul_ediv_cancel_left _ (by exact_mod_cast d_pos.ne')],
      Int.cast_natCast, ZMod.natCast_zmod_val] at val
    rw [← val] at hy
    unfold tabC zent at hy
    split_ifs at hy with fit
    swap
    · exact absurd rfl hy
    have B_s := (leadGrid _ _ hy (by omega)).2
    rw [show ((((d * y.val : ℕ) : ℤ)) + ((0 : ℕ) : ℤ)).toNat = d * y.val by omega] at B_s
    exact Nat.dvd_of_mul_dvd_mul_left d_pos (hm ▸ EB.trans B_s)
  obtain ⟨c', c'val, odd', least', h'zero⟩ := coarse_cycle m0 ℓm hm' c supp odd least
  -- the same values of `c`, at positions on `E`
  have reread : ∀ s : ℤ, (E : ℤ) ∣ s →
      c' ((s / E : ℤ) : ZMod ℓ') = c ((s / d : ℤ) : ZMod ℓ) := by
    rintro s ⟨t, rfl⟩
    rw [c'val, Int.mul_ediv_cancel_left _ (by exact_mod_cast E_pos.ne'), hm, Nat.cast_mul,
      mul_assoc, Int.mul_ediv_cancel_left _ (by exact_mod_cast d_pos.ne')]
  have j0L : j₀ / d < ℓ := Nat.div_lt_of_lt_mul (by omega)
  have E_j0 : E ∣ j₀ := by
    have := supp _ c_j0
    rw [ZMod.val_natCast_of_lt j0L] at this
    have := mul_dvd_mul_left d this
    rwa [← hm, Nat.mul_div_cancel' d_j0] at this
  have c_j0' : c' ((j₀ / E : ℕ) : ZMod ℓ') ≠ 0 := by
    have := reread j₀ (Int.natCast_dvd_natCast.2 E_j0)
    rw [← Int.natCast_ediv, ← Int.natCast_ediv, Int.cast_natCast, Int.cast_natCast] at this
    rwa [this]
  have c0 : c' 0 = c 0 := by simpa using c'val 0
  have pE : E * (ℓ' * N) = d * (ℓ * N) := by rw [← mul_assoc, ← hℓ', mul_assoc]
  have dleE : d ≤ E := Nat.le_of_dvd E_pos ⟨m, hm⟩
  -- the data at the trial divisor `E`
  obtain ⟨ψ, ψ0, ψ1, agree, eqX, -, stages⟩ :=
    stopData_of_coequal (R := J - 1) (q := E) (ℓ := ℓ') (P := N) (h := h') (j0 := j₀) (c := c')
      (a := a) (Q := Q) (H := H) co φ0 φ1 rawX rawY E_pos H_pos H_le hh' (pE ▸ p_m) (pE ▸ p_Q)
      Q_pos (by rw [pE]; exact m_big) col_low col_lead (by rw [pE]; exact col_supp)
      (by rw [pE]; exact col_period) a_le (by omega) (hℓ' ▸ e_lt_L) (hℓ' ▸ a_lt) (by omega)
      (by omega) (hℓ' ▸ old_on_L)
      (fun s s0 s1 sne Es safe => by
        rw [reread s Es]
        refine leading s s0 s1 sne ((Int.natCast_dvd_natCast.2 ⟨m, hm⟩).trans Es) ?_
        rw [hℓ']
        exact safe.imp_right fun x => mt h'zero.2 x)
      (by rw [pE]; exact col_gen)
      (fun off => by
        -- `E ∤ a` excludes the exception, and `d ∣ Q`
        have LHa : ¬d * ℓ ∣ H + a := fun bad => off <|
          (Nat.dvd_add_right (hh' ▸ dvd_mul_right E h')).1 ((hℓ' ▸ dvd_mul_right E ℓ').trans bad)
        have pm : ((d * ℓ : ℕ) : ℤ) ∣ (n : ℤ) - H := by
          have := Int.natCast_dvd_natCast.2 (Lp.trans p_m)
          rwa [Nat.cast_sub H_le] at this
        have LQ : ((d * ℓ : ℕ) : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.2 (Lp.trans p_Q)
        have value : ∀ s : ℤ, 0 < s + a → s < n → ((d * ℓ : ℕ) : ℤ) ∣ s - H →
            tabZ (substXY φ (ent co.xM)) n a 0 s = P s := fun s s0 s1 sH =>
          profile s s0 s1 fun bad => LHa <| Int.natCast_dvd_natCast.1 <| by
            have h1 := dvd_add (dvd_sub bad.2 sH) (dvd_zero ((d * ℓ : ℕ) : ℤ))
            rw [show s + a - (s - H) + 0 = ((H + a : ℕ) : ℤ) by push_cast; ring] at h1
            exact h1
        rw [value _ (by omega) (by omega) (by rwa [add_sub_cancel_left]),
          value _ (by omega) (by omega) (by rw [sub_self]; exact dvd_zero _)]
        have Qd : (Q : ZMod d) = 0 :=
          (ZMod.natCast_eq_zero_iff Q d).2 ((dvd_mul_right d (ℓ * N)).trans p_Q)
        rw [Int.cast_add, Int.cast_natCast Q, Qd, add_zero])
      odd' least' (by omega) E_j0 c_j0' (fun x => j0_zero (c0 ▸ x))
  have eqY : ∀ u v, u + v ≤ n + (H + a) →
      substXY ψ (ent co.turn.xM) u v = substXY φ (ent co.turn.xM) u v :=
    fun u v fit => substXY_congr ψ0 φ0 (k := H + a) agree rawY fit
  -- the grid on `E` below the stop
  have Egrid : ∀ r < J, ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r →
      E ∣ u ∧ E ∣ v := by
    intro r rJ u v ne fit
    have skew := substXY_skew φ co.turn.ent_skew
    have low : u + v < n → False := fun lt => ne (substXY_low φ rawY u v lt)
    rcases Nat.lt_trichotomy (u + v) n with lt | eq | gt
    · exact (low lt).elim
    · obtain ⟨x, y⟩ := leadGrid u v ne eq
      exact ⟨EB.trans x, EB.trans y⟩
    -- beyond the box the smaller index is below the lag
    have Klag' := Nat.le_of_dvd lag0 Klag
    have rows : ∀ i j, i < lag → substXY φ (ent co.turn.xM) i j = 0 := fun i j hi =>
      sum_eq_zero fun p hp => sum_eq_zero fun _ _ => by
        rw [below p (by have := mem_range.1 hp; omega), mul_zero]
    have box : u ≤ n + e ∧ v ≤ n + e := by
      constructor
      · by_contra big
        exact ne (by rw [skew, rows v u (by omega), neg_zero])
      · by_contra big
        exact ne (rows u v (by omega))
    have count : ∀ i j, substXY φ (ent co.turn.xM) i j ≠ 0 → i + j = u + v → i ≤ n + e →
        j ≤ n + e → E ∣ j := by
      intro i j x total hi hj
      rw [hE]
      exact stopDivisor_dvd_exponent (by omega : 0 < u + v - n) (by omega)
        (mem_costExponents.2 ⟨i, hi, hj, by omega, x⟩)
    exact ⟨count v u (by rw [skew]; exact neg_ne_zero.2 ne) (by omega) box.2 box.1,
      count u v ne rfl box.1 box.2⟩
  have D := stages (J - 1) le_rfl fun u v ne fit => by
    have := Nat.le_of_dvd J_pos EJ
    rw [eqY _ _ (by omega)] at ne
    exact Egrid (J - 1) (by omega) u v ne fit
  refine ⟨J, E, ℓ', h', c', ψ, ⟨reached, first, firstJ, shortJ⟩,
    UJ, JM, hE, ⟨m, hm⟩, EK, EJ, hℓ'.symm, hh', ψ0, ψ1, eqX, eqY, D,
    Egrid, fun v vE y pair y0 y1 yn zn ym zm => ?_⟩
  have count : countedDivisor (substXY ψ (ent co.turn.xM)) n e B J = E :=
    (countedDivisor_congr fun i j fit => eqY i j (by omega)).trans hE.symm
  have gen : AddSubgroup.closure
      (leadingShifts (substXY ψ (ent co.turn.xM)) n (E * ℓ') (E * (ℓ' * N))) =
        AddSubgroup.zmultiples (B : ℤ) := by
    have same : ∀ x : ℕ, tabC (substXY ψ (ent co.turn.xM)) n 0 x =
        tabC (substXY φ (ent co.turn.xM)) n 0 x := fun x => by
      unfold tabC zent
      split_ifs with fit
      · exact eqY _ _ (by omega)
      · rfl
    rw [pE, ← hℓ', ← leadGen]
    unfold leadingShifts
    simp only [same]
  exact D.period_of_stop_date count EJ J_pos (by omega) vE gen pair y0 y1 yn zn ym zm

/-- The original stop theorem, projecting the exact-date certificate. -/
theorem ending_divisor_of_coequal {F G : Diagram} {n e a H Q B K U₀ d ℓ N h j₀ lag J₀ : ℕ}
    {c : ZMod ℓ → HField} [NeZero ℓ] [NeZero N] [NeZero d] (co : Coequal F G (n + e))
    {φ : PowerSeries HField} (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (rawX : ∀ i j, i + j < n - H → ent co.xM i j = 0)
    (rawY : ∀ i j, i + j < n → ent co.turn.xM i j = 0)
    (H_pos : 0 < H) (H_le : H ≤ n) (H_eq : H = d * h)
    (p_m : d * (ℓ * N) ∣ n - H) (p_Q : d * (ℓ * N) ∣ Q) (Q_pos : 0 < Q)
    (m_big : 2 * Q + d * (ℓ * N) ≤ n - H)
    (a_le : a ≤ e) (e_lt : e < a + d) (e_lt_L : e < d * ℓ) (a_lt : a < d * ℓ)
    (col_low : ∀ u < Q, substXY φ (ent co.xM) (n - H - u) u = 0)
    (col_lead : substXY φ (ent co.xM) (n - H - Q) Q ≠ 0)
    (col_supp : ∀ u, substXY φ (ent co.xM) (n - H - u) u ≠ 0 → d * (ℓ * N) ∣ u)
    (col_period : ∀ y, 0 < y → y < H + a → substXY φ (ent co.xM) (n - H - Q) (Q + y) ≠ 0 →
      d * (ℓ * N) ∣ y)
    (col_gen : AddSubgroup.closure
      {z : ZMod ((n - H) / (d * (ℓ * N))) | ∃ i, i < (n - H) / (d * (ℓ * N)) ∧
        substXY φ (ent co.xM) (n - H - i * (d * (ℓ * N))) (i * (d * (ℓ * N))) ≠ 0 ∧
        (i : ZMod ((n - H) / (d * (ℓ * N)))) = z} = ⊤)
    (old_on_L : ∀ u v, substXY φ (ent co.xM) u v ≠ 0 → u + v < n + a → d * ℓ ∣ u ∧ d * ℓ ∣ v)
    (leading : ∀ s : ℤ, -(e : ℤ) ≤ s → s < n → s ≠ 0 → (d : ℤ) ∣ s →
      (¬((d * ℓ : ℕ) : ℤ) ∣ s - H ∨ (h : ZMod ℓ) ≠ 0) →
      tabC (substXY φ (ent co.turn.xM)) n 0 s = c ((s / d : ℤ) : ZMod ℓ))
    (odd : ∀ x, c ((h : ZMod ℓ) - x) = -c x)
    (least : ∀ s : ZMod ℓ, (∀ x, c (x + s) = c x) → s = 0)
    (d_j0 : d ∣ j₀) (c_j0 : c ((j₀ / d : ℕ) : ZMod ℓ) ≠ 0) (j0_zero : c 0 ≠ 0 → j₀ = 0)
    (P : ZMod d → HField) (Podd : ∀ x, P (-(a : ZMod d) - x) = -P x)
    (Pleast : ∀ s : ZMod d, (∀ x, P (x + s) = P x) → s = 0)
    (profile : ∀ s : ℤ, 0 < s + a → s < n →
      ¬(((d * ℓ : ℕ) : ℤ) ∣ (n : ℤ) - s ∧ ((d * ℓ : ℕ) : ℤ) ∣ s + a) →
      tabZ (substXY φ (ent co.xM)) n a 0 s = P s)
    (dB : d ∣ B) (BH : B ∣ H) (BL : B ∣ d * ℓ)
    (leadGrid : ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v = n → B ∣ u ∧ B ∣ v)
    (leadGen : AddSubgroup.closure
      (leadingShifts (substXY φ (ent co.turn.xM)) n (d * ℓ) (d * (ℓ * N))) =
        AddSubgroup.zmultiples (B : ℤ))
    (Ue : U₀ ≤ e) (KU : K ∣ U₀) (ML : U₀ + K ≤ d * ℓ) (MR : U₀ + K ≤ H + a)
    (j0M : j₀ + (U₀ + K) ≤ d * ℓ)
    (counted : countedDivisor (substXY φ (ent co.turn.xM)) n e B (e + 1) = K)
    (reached : countedDivisor (substXY φ (ent co.turn.xM)) n e B (U₀ + 1) = K)
    (first : ∀ u < U₀, countedDivisor (substXY φ (ent co.turn.xM)) n e B (u + 1) ≠ K)
    (visible : ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + e → d ∣ u ∧ d ∣ v)
    (Klag : K ∣ lag) (lag0 : 0 < lag) (lagn : lag + d ≤ n) (J₀e : J₀ ≤ e)
    (below : ∀ u < lag, ∀ v, ent co.turn.xM u v = 0)
    (input : substXY φ (ent co.turn.xM) lag (n + e - (lag + J₀)) ≠ 0)
    (last : ∀ z < n + e - (lag + J₀), substXY φ (ent co.turn.xM) lag z = 0) :
    ∃ J E ℓ' h' : ℕ, ∃ c' : ZMod ℓ' → HField, ∃ ψ : PowerSeries HField,
      U₀ < J ∧ J ≤ U₀ + K ∧ E = countedDivisor (substXY φ (ent co.turn.xM)) n e B J ∧
      d ∣ E ∧ E ∣ K ∧ E ∣ J ∧ E * ℓ' = d * ℓ ∧ H = E * h' ∧
      constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 ∧
      (∀ u v, u + v ≤ n + a → substXY ψ (ent co.xM) u v = substXY φ (ent co.xM) u v) ∧
      (∀ u v, u + v ≤ n + (H + a) →
        substXY ψ (ent co.turn.xM) u v = substXY φ (ent co.turn.xM) u v) ∧
      StopData (substXY ψ (ent co.xM)) (substXY ψ (ent co.turn.xM)) n e a H Q (J - 1) E ℓ' N h'
        j₀ c' ∧
      (∀ r < J, ∀ u v, substXY φ (ent co.turn.xM) u v ≠ 0 → u + v ≤ n + r → E ∣ u ∧ E ∣ v) ∧
      (∀ v < E, ∀ y : ℤ, ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + v) → -(e : ℤ) ≤ y →
        y + E + a + v ≤ n + e → y ≠ n → y + E ≠ n → y + a + v ≠ 0 → y + E + a + v ≠ 0 →
        tabZ (substXY ψ (ent co.xM)) n a v (y + E) = tabZ (substXY ψ (ent co.xM)) n a v y) := by
  obtain ⟨J, E, ℓ', h', c', ψ, _, tail⟩ :=
    ending_divisor_of_coequal_with_dates co φ0 φ1 rawX rawY H_pos H_le H_eq p_m p_Q Q_pos m_big
      a_le e_lt e_lt_L a_lt col_low col_lead col_supp col_period col_gen old_on_L leading odd least
      d_j0 c_j0 j0_zero P Podd Pleast profile dB BH BL leadGrid leadGen Ue KU ML MR j0M counted
      reached first visible Klag lag0 lagn J₀e below input last
  exact ⟨J, E, ℓ', h', c', ψ, tail⟩

end SkewExistenceAyb.OriginalStop
